//! Building a graph from an edge list in one pass.

mod halves;
#[cfg(feature = "parallel")]
mod plans;

use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::Room;
use crate::bucket::store::{BucketStore, BuildBuffers};
use crate::bucket::stored::Stored;
use crate::error::Error;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{Halves, NodeId, NodeState};
use crate::input::Edge;
use crate::node::label_bucket_list::{self, LabelBucketList, WholeList, filter_of_keys};
use crate::node::layout::{FilterOf, Layout, RecordLayout};
use crate::node::record::{self, RECORD_BYTES, Record};
use crate::node::store::RecordLines;
use crate::store::memory::Memory;
use crate::store::page_store::{HoldsPages, Journaled, PageStore};
use alloc::vec::Vec;
use halves::Half;

/// Single-bucket nodes whose label bucket lists are built in one batch.
const SINGLES_PER_BATCH: usize = 1024;

/// A load building its buckets and lists: its edges, and what building each node encodes into,
/// kept from one node to the next so that a load does not allocate for each node.
struct Building<'b, 'e> {
    edges: &'b [Edge<'e>],
    buckets: BuildBuffers,
    list: WholeList,
}

impl<'b, 'e> Building<'b, 'e> {
    fn new(edges: &'b [Edge<'e>], buckets: BuildBuffers) -> Self {
        Self {
            edges,
            buckets,
            list: WholeList::default(),
        }
    }
}

/// Nodes deleting or deleted, with their states.
type Retired = Vec<(NodeId, NodeState)>;

impl<S: GraphMemories, L: Layout> HoldsPages for Graph<S, L> {
    type Memory = S::Pages;

    fn page_store(&mut self) -> &mut PageStore<S::Pages> {
        &mut self.pages
    }
}

/// Nodes with one label bucket, waiting for their lists to be built in a batch.
type Singles = Vec<(NodeId, LabelBucketKey, Stored)>;

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Builds the graph from `edges` in one pass. The graph must have its nodes and width
    /// declarations already, and no edges; otherwise this returns [`Error::NotEmpty`].
    ///
    /// Within a bucket, edges get positions in input order: there are no holes to reuse.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::Deleting`], [`Error::Deleted`],
    /// [`Error::WrongValueLength`], [`Error::TooManyLabelBuckets`], [`Error::AddressSpaceExhausted`],
    /// [`Error::OutOfMemory`], or [`Error::NotEmpty`].
    pub fn bulk_load(&mut self, edges: &[Edge<'_>]) -> Result<Vec<Halves>, Error> {
        let Some(retired) = self.check_bulk(edges)? else {
            return Ok(Vec::new());
        };
        let (halves, positions) = halves::split(edges, self.node_count());
        let building = Building::new(edges, BuildBuffers::default());
        self.place_halves(alloc::vec![halves], &retired, building)?;
        Ok(halves::edge_halves(edges, &positions))
    }

    /// [`bulk_load`](Self::bulk_load) with the edges sorted into their buckets on `threads`
    /// threads: the same graph, byte for byte, and the same result. Sorting is most of a large
    /// load's time, as it scatters the edges' halves over every node; this deals them to ranges
    /// of nodes first, which is faster on one thread too, but costs a pass more where
    /// instructions are what counts (a canister).
    ///
    /// # Errors
    ///
    /// As [`bulk_load`](Self::bulk_load).
    #[cfg(feature = "parallel")]
    pub fn bulk_load_parallel(
        &mut self,
        edges: &[Edge<'_>],
        threads: core::num::NonZeroUsize,
    ) -> Result<Vec<Halves>, Error> {
        let Some(retired) = self.check_bulk(edges)? else {
            return Ok(Vec::new());
        };
        let (halves, dealt) = halves::parallel::split(edges, self.node_count(), threads);
        let plans = BuildBuffers::planned(plans::index_plans(&halves, threads));
        self.place_halves(halves, &retired, Building::new(edges, plans))?;
        Ok(halves::parallel::edge_halves(edges, &dealt, threads))
    }

    /// Checks a load of `edges`: the nodes deleting or deleted, or `None` when there are no
    /// edges to load.
    fn check_bulk(&self, edges: &[Edge<'_>]) -> Result<Option<Retired>, Error> {
        let (states, retired) = self.bulk_states()?;
        for edge in edges {
            self.check_bulk_edge(&states, edge)?;
        }
        Ok((!edges.is_empty()).then_some(retired))
    }

    /// Writes the buckets of `halves`, split from the `building` load's edges into runs of whole
    /// nodes in order, and every node's record.
    fn place_halves(
        &mut self,
        halves: Vec<Vec<Half>>,
        retired: &Retired,
        building: Building<'_, '_>,
    ) -> Result<(), Error> {
        // A load allocates for many nodes before it can fail; on failure it gives all of that
        // back, so that the graph is as it was.
        let mut journaled = Journaled::open(self);
        let records = journaled.build_lists(&halves, retired, building)?;
        journaled.keep();
        // Freed before the records are written, so that the heap's peak holds one of them at
        // most.
        drop(halves);
        self.nodes.write_all(&records);
        Ok(())
    }

    /// Every node's state, read in one pass over the records so that checking an edge reads
    /// no record, and the nodes deleting or deleted. Fails with [`Error::NotEmpty`] when any
    /// node or proxy has edges.
    ///
    /// The load writes every record again, and a node deleting or deleted, which has no edges,
    /// keeps its state. Those are kept apart, as there are usually none: the records are
    /// allocated only after the halves are split, which keeps the heap's peak lower.
    fn bulk_states(&self) -> Result<(Vec<NodeState>, Retired), Error> {
        let mut states = Vec::with_capacity(usize::try_from(self.node_count()).unwrap_or(0));
        let mut retired = Retired::new();
        // A line of records at a time: one read for eight nodes.
        let mut lines = RecordLines::default();
        for v in (0..self.node_count()).map(NodeId::new) {
            let bytes = self.line_record_bytes(&mut lines, v);
            if record::list_of::<L>(bytes).is_some() {
                return Err(Error::NotEmpty);
            }
            let state = record::state_of(bytes);
            if state != NodeState::Live {
                retired.push((v, state));
            }
            states.push(state);
        }
        for v in (0..self.proxy_count()).map(NodeId::proxy) {
            if self.label_bucket_list(v)?.is_some() {
                return Err(Error::NotEmpty);
            }
        }
        Ok((states, retired))
    }

    /// Checks that both ends of `edge` are live nodes, `states` holding each node's state, and
    /// that its value fits its label.
    fn check_bulk_edge(&self, states: &[NodeState], edge: &Edge<'_>) -> Result<(), Error> {
        let ends = [edge.from(), edge.to()];
        let state = |v: NodeId| states.get(usize::try_from(v.index()).unwrap_or(usize::MAX));
        for v in ends {
            if v.is_proxy() {
                self.check(v)?;
            } else if state(v).is_none() {
                return Err(Error::UnknownNode(v));
            }
        }
        if let Some(proxy) = ends.into_iter().find(|v| v.is_proxy()) {
            return Err(Error::Proxy(proxy));
        }
        for v in ends {
            match state(v) {
                Some(NodeState::Live) | None => {}
                Some(NodeState::Deleting) => return Err(Error::Deleting(v)),
                Some(NodeState::Deleted) => return Err(Error::Deleted(v)),
            }
        }
        self.value_schema(edge.label(), edge.bytes())?;
        Ok(())
    }

    /// Builds every node's buckets and label bucket list, returning the encoded node records:
    /// the `retired` nodes, which have no edges, keep their states.
    fn build_lists(
        &mut self,
        halves: &[Vec<Half>],
        retired: &Retired,
        mut building: Building<'_, '_>,
    ) -> Result<Vec<[u8; RECORD_BYTES]>, Error> {
        let mut records = new_records::<L>(self.node_count(), retired);
        let mut singles: Singles = Vec::with_capacity(SINGLES_PER_BATCH);
        let nodes = halves
            .iter()
            .flat_map(|run| run.chunk_by(|a, b| a.node == b.node));
        for node_halves in nodes {
            let (Some(head), Some(tail)) = (node_halves.first(), node_halves.last()) else {
                continue;
            };
            // Halves are sorted by key within a node, so equal ends mean one bucket.
            if head.key == tail.key {
                // A node's only bucket: a record that holds buckets has room for it packed.
                let room = match L::LAYOUT {
                    RecordLayout::Inline => Room::Packed,
                    RecordLayout::Compact => Room::Listed,
                };
                let stored = self.build_bucket(node_halves, room, &mut building)?;
                singles.push((head.node, head.key, stored));
                if singles.len() == SINGLES_PER_BATCH {
                    flush_singles::<_, L>(&mut self.pages.lists(), &mut singles, &mut records)?;
                }
            } else {
                let list = self.build_list(head.node, node_halves, &mut building)?;
                let keys = node_halves.iter().map(|half| half.key);
                set_record(&mut records, head.node, list, filter_of_keys::<L>(keys));
            }
        }
        flush_singles::<_, L>(&mut self.pages.lists(), &mut singles, &mut records)?;
        Ok(records)
    }

    /// Builds the buckets of a node with several, then its label bucket list, whole.
    fn build_list(
        &mut self,
        node: NodeId,
        node_halves: &[Half],
        building: &mut Building<'_, '_>,
    ) -> Result<Option<LabelBucketList<L>>, Error> {
        for bucket in node_halves.chunk_by(|a, b| a.key == b.key) {
            let Some(key) = bucket.first().map(|half| half.key) else {
                continue;
            };
            let stored = self.build_bucket(bucket, Room::Listed, building)?;
            building.list.push(key, stored);
        }
        // Built whole, the list's leaves are full: built one bucket at a time, sorted adds left
        // them half full, and a node with many buckets outgrew the list's top.
        let entries = building.list.len();
        let pages = (entries <= label_bucket_list::MOST_ENTRIES)
            .then(|| u32::try_from(label_bucket_list::whole_pages(entries)).ok())
            .flatten();
        let pages = pages.ok_or(Error::TooManyLabelBuckets(node))?;
        self.pages.lists().reserve(pages)?;
        Ok(Some(building.list.build(&mut self.pages.lists())?))
    }
}

/// The records of `count` nodes before a load writes their lists: empty, the `retired` ones
/// keeping their states.
fn new_records<L: Layout>(count: u32, retired: &Retired) -> Vec<[u8; RECORD_BYTES]> {
    let mut records = alloc::vec![[0u8; RECORD_BYTES]; usize::try_from(count).unwrap_or(0)];
    for &(node, state) in retired {
        if let Some(record) = records.get_mut(usize::try_from(node.index()).unwrap_or(usize::MAX)) {
            *record = Record::<L> {
                state,
                ..Record::new()
            }
            .encode();
        }
    }
    records
}

fn flush_singles<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    singles: &mut Singles,
    records: &mut [[u8; RECORD_BYTES]],
) -> Result<(), Error> {
    if singles.is_empty() {
        return Ok(());
    }
    let entries: Vec<(LabelBucketKey, Stored)> = singles
        .iter()
        .map(|&(_, key, stored)| (key, stored))
        .collect();
    let built = label_bucket_list::one_batch::<M, L>(store, &entries)?;
    for (&(node, key, _), list) in singles.iter().zip(built) {
        set_record::<L>(records, node, Some(list), filter_of_keys::<L>([key]));
    }
    singles.clear();
    Ok(())
}

/// Encodes `node`'s record with `list`; a node without a list keeps its empty record.
#[inline]
fn set_record<L: Layout>(
    records: &mut [[u8; RECORD_BYTES]],
    node: NodeId,
    list: Option<LabelBucketList<L>>,
    filter: FilterOf<L>,
) {
    if let Some(list) = list
        && let Some(record) = records.get_mut(usize::try_from(node.index()).unwrap_or(0))
    {
        *record = Record {
            list: Some(list),
            filter,
            ..Record::new()
        }
        .encode();
    }
}

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Writes the bucket of `halves`, one label's halves at one node, with their edges' values.
    #[expect(clippy::indexing_slicing, reason = "a bucket's group is non-empty")]
    fn build_bucket(
        &mut self,
        halves: &[Half],
        room: Room,
        building: &mut Building<'_, '_>,
    ) -> Result<Stored, Error> {
        let schema = self.widths.schema(halves[0].key.label);
        let edges = building.edges;
        let value = |half: &Half| {
            edges
                .get(usize::try_from(half.edge).unwrap_or(usize::MAX))
                .map_or(&[][..], Edge::bytes)
        };
        let buffers = &mut building.buckets;
        BucketStore::new(&mut self.pages).build_bucket(halves, (schema, room), value, buffers)
    }
}
