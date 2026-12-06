//! Building a graph from an edge list in one pass.

mod halves;

use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::{Room, Slot};
use crate::bucket::mixed::Image;
use crate::bucket::stored::Stored;
use crate::error::Error;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{Halves, NodeId, NodeState};
use crate::input::Edge;
use crate::node::label_bucket_list::{self, LabelBucketList, Lookup, filter_of_labels};
use crate::node::layout::{FilterOf, Layout, RecordLayout};
use crate::node::record::{RECORD_BYTES, Record};
use crate::store::memory::Memory;
use crate::store::page_store::PageStore;
use alloc::vec::Vec;
use halves::Half;

/// Single-bucket nodes whose label bucket lists are built in one batch.
const SINGLES_PER_BATCH: usize = 1024;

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
        let states = self.bulk_states()?;
        for edge in edges {
            self.check_bulk_edge(&states, edge)?;
        }
        if edges.is_empty() {
            return Ok(Vec::new());
        }
        let (halves, positions) = halves::split(edges, self.node_count());
        let records = self.build_lists(&halves, edges)?;
        self.nodes.write_all(&records);
        Ok(halves::edge_halves(edges, &positions))
    }

    /// Every node's state, read in one pass over the records so that checking an edge reads
    /// no record. Fails with [`Error::NotEmpty`] when any node or proxy has edges.
    fn bulk_states(&self) -> Result<Vec<NodeState>, Error> {
        let mut states = Vec::with_capacity(usize::try_from(self.node_count()).unwrap_or(0));
        for v in (0..self.node_count()).map(NodeId::new) {
            let record = self.record(v)?;
            if record.list.is_some() {
                return Err(Error::NotEmpty);
            }
            states.push(record.state);
        }
        for v in (0..self.proxy_count()).map(NodeId::proxy) {
            if self.label_bucket_list(v)?.is_some() {
                return Err(Error::NotEmpty);
            }
        }
        Ok(states)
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

    /// Builds every node's buckets and label bucket list, returning the encoded node records.
    fn build_lists(
        &mut self,
        halves: &[Half],
        edges: &[Edge<'_>],
    ) -> Result<Vec<[u8; RECORD_BYTES]>, Error> {
        let mut records =
            alloc::vec![[0u8; RECORD_BYTES]; usize::try_from(self.node_count()).unwrap_or(0)];
        let mut singles: Singles = Vec::with_capacity(SINGLES_PER_BATCH);
        for node_halves in halves.chunk_by(|a, b| a.node == b.node) {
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
                let stored = self.build_bucket(node_halves, edges, room)?;
                singles.push((head.node, head.key, stored));
                if singles.len() == SINGLES_PER_BATCH {
                    flush_singles::<_, L>(&mut self.edges.lists_mut(), &mut singles, &mut records)?;
                }
            } else {
                let list = self.build_list(head.node, node_halves, edges)?;
                let labels = node_halves.iter().map(|half| half.key.label);
                set_record(&mut records, head.node, list, filter_of_labels::<L>(labels));
            }
        }
        flush_singles::<_, L>(&mut self.edges.lists_mut(), &mut singles, &mut records)?;
        Ok(records)
    }

    /// Builds the buckets of a node with several, then its label bucket list: whole when it
    /// fits one leaf, else one bucket at a time.
    fn build_list(
        &mut self,
        node: NodeId,
        node_halves: &[Half],
        edges: &[Edge<'_>],
    ) -> Result<Option<LabelBucketList<L>>, Error> {
        let groups: Vec<(LabelBucketKey, usize)> = node_halves
            .chunk_by(|a, b| a.key == b.key)
            .filter_map(|bucket| Some((bucket.first()?.key, bucket.len())))
            .collect();
        let mixed = self.mixed_at_load(&groups);
        let mut image = Image::default();
        let mut entries: Vec<(LabelBucketKey, Stored)> = Vec::new();
        for bucket in node_halves.chunk_by(|a, b| a.key == b.key) {
            let Some(key) = bucket.first().map(|half| half.key) else {
                continue;
            };
            if mixed.contains(&key) {
                for half in bucket {
                    image.push(key, Slot::Live(half.target));
                }
            } else {
                entries.push((key, self.build_bucket(bucket, edges, Room::Listed)?));
            }
        }
        let list = self.build_entries(node, &entries)?;
        if mixed.is_empty() {
            return Ok(list);
        }
        let extent = image.write_new(self.edges.store_mut())?;
        self.edges
            .lists_mut()
            .reserve(label_bucket_list::PAGES_PER_ADD)?;
        Ok(Some(label_bucket_list::add_mixed(
            &mut self.edges.lists_mut(),
            list,
            node,
            extent,
        )?))
    }

    /// The label bucket list of `node`'s `entries`, sorted by key: whole when they fit one leaf,
    /// else one bucket at a time; none for no entries.
    fn build_entries(
        &mut self,
        node: NodeId,
        entries: &[(LabelBucketKey, Stored)],
    ) -> Result<Option<LabelBucketList<L>>, Error> {
        if entries.is_empty() {
            return Ok(None);
        }
        if entries.len() <= label_bucket_list::MOST_WHOLE {
            self.edges
                .lists_mut()
                .reserve(label_bucket_list::PAGES_PER_ADD)?;
            let list = label_bucket_list::whole(&mut self.edges.lists_mut(), entries)?;
            return Ok(Some(list));
        }
        let mut list: Option<LabelBucketList<L>> = None;
        for &(key, stored) in entries {
            let pages = self.edges.store().pages();
            let gap = match label_bucket_list::lookup(&pages, node, list, key) {
                Lookup::Present { .. } => return Err(Error::TooManyLabelBuckets(node)),
                Lookup::Absent { gap } | Lookup::Mixable { gap, .. } => gap,
            };
            self.edges
                .lists_mut()
                .reserve(label_bucket_list::PAGES_PER_ADD)?;
            list = Some(label_bucket_list::add(
                &mut self.edges.lists_mut(),
                list,
                gap,
                (key, &stored),
            )?);
        }
        Ok(list)
    }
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
        set_record::<L>(
            records,
            node,
            Some(list),
            filter_of_labels::<L>([key.label]),
        );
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
        edges: &[Edge<'_>],
        room: Room,
    ) -> Result<Stored, Error> {
        let schema = self.widths.schema(halves[0].key.label);
        self.edges
            .build_bucket(halves, (schema, room), |half: &Half| {
                edges
                    .get(usize::try_from(half.edge).unwrap_or(usize::MAX))
                    .map_or(&[], Edge::bytes)
            })
    }
}
