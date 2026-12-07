//! Batched reads over many nodes or halves, sharing one batch's buffers.

mod buffers;
mod halves;
mod node_labels;
mod node_values;
mod view;

use crate::bucket::LabelBucket;
use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::Descriptor;
use crate::bucket::stored::Stored;
use crate::error::Error;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::graph::locate::Found;
use crate::graph::locate::LastBucket;
use crate::graph::read::NeighborSet;
use crate::graph::read::sorted::first_past;
use crate::id::{Adjacency, Direction, EdgeLabel, Neighbor, NodeId, NodeState, Position};
use crate::input::Order;
use crate::node::label_bucket_list::Probe;
use crate::node::labels::CellLines;
use crate::node::layout::{Inline, Layout};
use crate::node::record::Lookup;
use crate::node::store::RecordLines;
use crate::store::memory::{Memory, Prefetch};
use alloc::vec::Vec;
use buffers::{ListPageCache, Mode, for_each_list, lookup, mode, probe, record, state, stored};
use core::ops::ControlFlow;
use view::BatchView;

/// Nodes a batch read takes a stage at a time: their records first, then their lists, then their
/// edges, so that the misses of one stage overlap rather than wait on each other.
const STAGE: usize = 16;

/// A read-only batch over a list of nodes. The node-record line and flat-list page buffers
/// live as long as the batch, so several reads in one query share them. Drop it before mutating
/// the graph.
///
/// As [`Graph`]'s reads, a batch read that gives a list replaces what `out` held, one entry per
/// input in its order, and checks every input before it writes, so that an error leaves `out` as
/// it was.
pub struct ReadBatch<'g, S: GraphMemories, L: Layout = Inline> {
    graph: &'g Graph<S, L>,
    records: RecordLines,
    label_cells: CellLines,
    list_page: ListPageCache,
    last_bucket: LastBucket<Option<Descriptor>>,
    last_found: LastBucket<Option<Found>>,
    last_theirs: LastBucket<Found>,
}

impl<'g, S: GraphMemories, L: Layout> ReadBatch<'g, S, L> {
    fn new(graph: &'g Graph<S, L>) -> Self {
        Self {
            graph,
            records: RecordLines::default(),
            label_cells: CellLines::default(),
            list_page: ListPageCache::new(),
            last_bucket: LastBucket::default(),
            last_found: LastBucket::default(),
            last_theirs: LastBucket::default(),
        }
    }

    /// Calls `f` with `(node, edge)` for every live edge of each node's `adjacency`
    /// bucket, in `nodes` order and `order` within each bucket, until `f` breaks.
    ///
    /// The batch keeps an eight-record line of node records and, when a run of flat lists shares
    /// a 4 KiB page, that page. All nodes are checked before the first callback, so an unknown
    /// node leaves the callbacks untouched.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any node at or past [`Graph::node_count`].
    pub fn visit_neighbors_each<B>(
        &mut self,
        nodes: &[NodeId],
        adjacency: Adjacency,
        order: Order,
        f: impl FnMut(NodeId, Neighbor) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        self.visit_each(nodes, LabelBucketKey { label, direction }, order, f)
    }

    #[inline]
    fn visit_each<B>(
        &mut self,
        nodes: &[NodeId],
        key: LabelBucketKey,
        order: Order,
        mut f: impl FnMut(NodeId, Neighbor) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let graph = self.graph;
        check_all(graph, nodes.iter().copied())?;
        let view = graph.view();
        Ok(self.each_stored(&view, nodes, key, |v, stored| {
            view.visit(&view.slots(stored?), order, |e| f(v, e))
        }))
    }

    /// Calls `f` with each node of `nodes` and the list entry of its `key` bucket, if it has one,
    /// in `nodes` order, until `f` gives a value.
    ///
    /// Reads [`STAGE`] nodes at a time, a step at a time: every record, then every list, then
    /// every bucket, each step hinting the next one's reads ([`crate::Memory::prefetch`]). One
    /// node after another, each read waits on the one before; staged, the misses of a stage's
    /// nodes overlap. A one-hop read of 100k random nodes of 10M edges took a third less time.
    /// A memory whose prefetch does nothing ([`Prefetch::Ignored`]) reads one node after another.
    #[inline]
    fn each_stored<B>(
        &mut self,
        view: &BatchView<'g, S>,
        nodes: &[NodeId],
        key: LabelBucketKey,
        mut f: impl FnMut(NodeId, Option<Stored>) -> Option<B>,
    ) -> Option<B> {
        let mode = mode(nodes);
        if <S::Pages as Memory>::PREFETCH == Prefetch::Ignored {
            // Without hints, a stage's reads would not overlap: one node after another costs
            // fewer instructions.
            return nodes
                .iter()
                .find_map(|&v| f(v, self.stored_at(view, v, key, mode)));
        }
        for chunk in nodes.chunks(STAGE) {
            let lists = self.lists_of(view, chunk, key, mode);
            let buckets = lists.map(|list| {
                list.and_then(|list| stored(view, &mut self.list_page, list, key, mode))
                    .inspect(|&stored| view.prefetch_bucket(stored))
            });
            for (&v, bucket) in chunk.iter().zip(buckets) {
                if let Some(found) = f(v, bucket) {
                    return Some(found);
                }
            }
        }
        None
    }

    /// The bucket lists of a stage of nodes for a lookup of `key`, the first two steps of
    /// [`Self::each_stored`]: every record hinted, then each read, with its list hinted unless
    /// the record's filter rules `key` out.
    #[inline]
    fn lists_of(
        &mut self,
        view: &BatchView<'g, S>,
        chunk: &[NodeId],
        key: LabelBucketKey,
        mode: Mode,
    ) -> [Option<Probe<L>>; STAGE] {
        let graph = self.graph;
        for &v in chunk {
            graph.prefetch_record(v);
        }
        let mut lists = [None; STAGE];
        for (list, &v) in lists.iter_mut().zip(chunk) {
            *list = probe(graph, &mut self.records, v, (mode, key))
                .inspect(|&probe| view.prefetch_list(probe));
        }
        lists
    }

    /// Calls `f` with `(node, label, edge)` for every live edge of each node on `direction`,
    /// whatever its label, in `nodes` order, until `f` breaks: [`Graph::visit_all_neighbors`]
    /// over many nodes, with the batch's record line and list page.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any node at or past [`Graph::node_count`].
    pub fn visit_all_neighbors_each<B>(
        &mut self,
        nodes: &[NodeId],
        direction: Direction,
        order: Order,
        mut f: impl FnMut(NodeId, EdgeLabel, Neighbor) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let graph = self.graph;
        check_all(graph, nodes.iter().copied())?;
        let mode = mode(nodes);
        let view = graph.view();
        let mut buckets: Vec<(EdgeLabel, Stored)> = Vec::new();
        for &v in nodes {
            self.buckets_on(&view, (v, direction), mode, &mut buckets);
            if order == Order::Descending {
                buckets.reverse();
            }
            let found = buckets.iter().find_map(|&(label, stored)| {
                view.visit(&view.slots(stored), order, |e| f(v, label, e))
            });
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// Replaces `out` with `v`'s buckets on `direction`, in list order, through the batch's record
    /// line and list page.
    fn buckets_on(
        &mut self,
        view: &BatchView<'g, S>,
        (v, direction): (NodeId, Direction),
        mode: Mode,
        out: &mut Vec<(EdgeLabel, Stored)>,
    ) {
        out.clear();
        let Some(list) = record(self.graph, &mut self.records, v, mode).list else {
            return;
        };
        for_each_list(view, &mut self.list_page, list, mode, &mut |key, listed| {
            if key.direction == direction {
                out.push((key.label, listed.stored()));
            }
            ControlFlow::<()>::Continue(())
        });
    }

    /// Calls `f` with `(node, edge, value)` for every live edge of each node's bucket, in
    /// `nodes` order and `order` within each bucket, until `f` breaks.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any node at or past [`Graph::node_count`].
    pub fn visit_neighbors_with_values_each<B>(
        &mut self,
        nodes: &[NodeId],
        adjacency: Adjacency,
        order: Order,
        mut f: impl FnMut(NodeId, Neighbor, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        let key = LabelBucketKey { label, direction };
        self.each_bucket(nodes, key, |v, view, bucket| {
            view.visit_with_values(bucket, label, order, &mut |e, value| f(v, e, value))
        })
    }

    /// Calls `f` with `(node, position, value)` for every value of each node's
    /// `adjacency` bucket, in `order`, until `f` breaks.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any node at or past [`Graph::node_count`].
    pub fn visit_values_each<B>(
        &mut self,
        nodes: &[NodeId],
        adjacency: Adjacency,
        order: Order,
        mut f: impl FnMut(NodeId, Position, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        let graph = self.graph;
        let key = LabelBucketKey { label, direction };
        self.each_bucket(nodes, key, |v, _, bucket| {
            graph.bucket_view().visit_values_in(
                bucket,
                || graph.widths.get(label),
                order,
                &mut |position, value| f(v, position, value),
            )
        })
    }

    /// Calls `f` with each node of `nodes` whose `adjacency` bucket shares neighbours with
    /// `set`, and those targets, ascending, each once, in `nodes` order, until `f` breaks:
    /// [`Graph::common_with`] over many nodes, through the batch's record line and list page, with
    /// one pair of buffers for all of them. `above` names, for each node, the target the shared
    /// ones must be past, if any: listing each triangle `u < w < x` once from `u`'s set passes
    /// `|w| Some(w)` over `u`'s targets past `u`.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any of `nodes`, before the first callback.
    pub fn common_with_each<B>(
        &mut self,
        set: &mut NeighborSet,
        nodes: &[NodeId],
        adjacency: Adjacency,
        mut above: impl FnMut(NodeId) -> Option<NodeId>,
        mut f: impl FnMut(NodeId, &[NodeId]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        let graph = self.graph;
        if set.is_empty() {
            check_all(graph, nodes.iter().copied())?;
            return Ok(None);
        }
        let mut found = Vec::new();
        let mut shared = Vec::new();
        self.each_bucket(
            nodes,
            LabelBucketKey { label, direction },
            |w, _, bucket| {
                found.clear();
                graph.intersect_from(set, bucket, first_past(above(w)), &mut found);
                if found.is_empty() {
                    return None;
                }
                shared.clear();
                shared.extend(found.iter().map(|&t| NodeId::new(t)));
                f(w, &shared).break_value()
            },
        )
    }

    /// Calls `f` with each node that has a `key` bucket, and the bucket, in `nodes` order, until
    /// `f` breaks.
    #[inline]
    fn each_bucket<B>(
        &mut self,
        nodes: &[NodeId],
        key: LabelBucketKey,
        mut f: impl FnMut(NodeId, &BatchView<'_, S>, &LabelBucket) -> Option<B>,
    ) -> Result<Option<B>, Error> {
        let graph = self.graph;
        check_all(graph, nodes.iter().copied())?;
        let view = graph.view();
        Ok(self.each_stored(&view, nodes, key, |v, stored| {
            f(v, &view, &view.resolve(stored?))
        }))
    }

    /// Replaces `out` with the live-edge counts of each node's `adjacency` bucket, one
    /// entry per input node and 0 when the node has no bucket. Validates all nodes before it
    /// writes `out`.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any node at or past [`Graph::node_count`].
    pub fn degree_each(
        &mut self,
        nodes: &[NodeId],
        adjacency: Adjacency,
        out: &mut Vec<u32>,
    ) -> Result<(), Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        let graph = self.graph;
        check_all(graph, nodes.iter().copied())?;
        out.clear();
        out.reserve(nodes.len());
        let key = LabelBucketKey { label, direction };
        let view = graph.view();
        self.each_stored(&view, nodes, key, |_, stored| {
            out.push(stored.map_or(0, |stored| view.slots(stored).live()));
            None::<()>
        });
        Ok(())
    }

    /// Calls `f` with `(node, label)` for the label of every bucket of each node on `direction`,
    /// in list order, until `f` breaks: [`Graph::edge_labels`] over many nodes.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any node at or past [`Graph::node_count`].
    pub fn edge_labels_each<B>(
        &mut self,
        nodes: &[NodeId],
        direction: Direction,
        mut f: impl FnMut(NodeId, EdgeLabel) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let graph = self.graph;
        check_all(graph, nodes.iter().copied())?;
        let mode = mode(nodes);
        let records = &mut self.records;
        let list_page = &mut self.list_page;
        let view = graph.view();
        for &v in nodes {
            let record = record(graph, records, v, mode);
            let Some(list) = record.list else { continue };
            if let Some(found) = for_each_list(&view, list_page, list, mode, &mut |key, _| {
                if key.direction == direction {
                    f(v, key.label)
                } else {
                    ControlFlow::<B>::Continue(())
                }
            }) {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// Replaces `out` with whether each node has a live edge under any label, on any side. Within
    /// a node, stops at the first live bucket. Validates all nodes before it writes `out`.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any node at or past [`Graph::node_count`].
    pub fn has_edges_each(&mut self, nodes: &[NodeId], out: &mut Vec<bool>) -> Result<(), Error> {
        let graph = self.graph;
        check_all(graph, nodes.iter().copied())?;
        out.clear();
        out.reserve(nodes.len());
        let mode = mode(nodes);
        let view = graph.view();
        for &v in nodes {
            let has = self.has_live(&view, v, mode);
            out.push(has);
        }
        Ok(())
    }

    /// Whether `v` has a bucket with a live edge; stops at the first.
    #[inline]
    fn has_live(&mut self, view: &BatchView<'_, S>, v: NodeId, mode: Mode) -> bool {
        let record = record(self.graph, &mut self.records, v, mode);
        let Some(list) = record.list else {
            return false;
        };
        for_each_list(view, &mut self.list_page, list, mode, &mut |_, listed| {
            if view.slots(listed.stored()).live() > 0 {
                ControlFlow::Break(())
            } else {
                ControlFlow::<()>::Continue(())
            }
        })
        .is_some()
    }

    /// Replaces `out` with the state of each input node. Validates all nodes before it writes
    /// `out`.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any node at or past [`Graph::node_count`].
    pub fn node_state_each(
        &mut self,
        nodes: &[NodeId],
        out: &mut Vec<NodeState>,
    ) -> Result<(), Error> {
        let graph = self.graph;
        check_all(graph, nodes.iter().copied())?;
        out.clear();
        out.reserve(nodes.len());
        let mode = mode(nodes);
        let records = &mut self.records;
        for &v in nodes {
            out.push(state(graph, records, v, mode));
        }
        Ok(())
    }

    /// The stored entry of `v`'s `key` bucket, read through the batch's buffers in `mode`.
    #[inline]
    fn stored_at(
        &mut self,
        view: &BatchView<'_, S>,
        v: NodeId,
        key: LabelBucketKey,
        mode: Mode,
    ) -> Option<Stored> {
        match lookup(self.graph, &mut self.records, v, (mode, key)) {
            Lookup::Answered(found) => found,
            Lookup::Probe(list) => stored(view, &mut self.list_page, list?, key, mode),
        }
    }
}

/// Checks every node of a batch before its first read.
#[inline]
fn check_all<S: GraphMemories, L: Layout>(
    graph: &Graph<S, L>,
    nodes: impl IntoIterator<Item = NodeId>,
) -> Result<(), Error> {
    for v in nodes {
        graph.check(v)?;
    }
    Ok(())
}

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// A read-only batch that keeps its node-record and list-page buffers across calls. Drop it
    /// before mutating the graph.
    #[must_use]
    pub fn read_batch(&self) -> ReadBatch<'_, S, L> {
        ReadBatch::new(self)
    }
}
