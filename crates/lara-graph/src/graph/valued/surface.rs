//! The graph's top layer: nodes and edges as a caller names them, with edges given as
//! `(a, b, label)` the way `petgraph` gives them and values of a type rather than bytes.
//!
//! A thin layer over the methods the proofs cover, which keep their own order of arguments
//! (source, label, target) and their bytes; it adds no state and nothing the proofs rely on. A
//! label's width and kind are its values' type's, registered at the first value written under it,
//! so a value of the wrong width, or of another kind as wide, cannot be written through it.

use super::edges::Edges;
#[cfg(verus_keep_ghost)]
use super::low_level::added;
use super::{Decoded, EdgeLabel, Form, Value, width_of};
use crate::bucket::read::lend::Adjacent;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::{numbers, ordered, targets};
use crate::edge::{Direction, Edge, Label, NodeId, ValueKind, Width};
use crate::error::{BatchError, Error};
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::adjacency::names;
use crate::graph::bulk::Plain;
use crate::graph::typed::{Put, Typed};
#[cfg(verus_keep_ghost)]
use crate::graph::{ascending, unjoined, without};
use crate::neighbors::Neighbors;
#[cfg(verus_keep_ghost)]
use crate::node::NodeState;
use crate::store::memory::{HeapMemory, Memory};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::vec::into_iter_elts;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NodeId {
    /// The node's number, as an index: nodes are numbered from 0 in the order they were added.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == if self.number() <= usize::MAX { self.number() as usize } else { usize::MAX },
    ))]
    #[must_use]
    pub fn index(self) -> usize {
        length(u64::from(self.id()))
    }
}

impl<M: Memory> fmt::Debug for Graph<M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Graph")
            .field("node_count", &self.node_count())
            .finish_non_exhaustive()
    }
}

/// A count the graph keeps as a `u64`, as a `usize`: `usize::MAX` where it does not fit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == if count <= usize::MAX { count as usize } else { usize::MAX },
))]
fn length(count: u64) -> usize {
    match usize::try_from(count) {
        Ok(length) => length,
        Err(_) => usize::MAX,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// An empty graph in `memory`, which it overwrites: the IC's stable memory, say, or a file's.
    /// [`Graph::init`] opens the graph a memory already holds instead.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] when the memory cannot grow to hold the graph's first pages.
    pub fn new_in(memory: M) -> Result<Self, Error> {
        Self::create_in(memory)
    }

    /// How many nodes there are, deleted ones too: a deleted node keeps its id, which
    /// [`Self::reuse_node`] alone takes into use again.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == if self.nodes() <= usize::MAX { self.nodes() as usize } else { usize::MAX },
    ))]
    #[must_use]
    pub fn node_count(&self) -> usize {
        length(self.node_count_inner())
    }

    /// How many nodes are live: neither deleted nor being deleted. The graph keeps the count
    /// as it keeps its edges', so this reads no node, but for a graph opened from a memory whose
    /// counts were not written back ([`LowLevelMut::sync`](crate::low_level::LowLevelMut::sync)): that one reads every node's record
    /// until [`LowLevelMut::recount`](crate::low_level::LowLevelMut::recount).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == if self.live_nodes() <= usize::MAX { self.live_nodes() as usize } else { usize::MAX },
    ))]
    #[must_use]
    pub fn live_node_count(&self) -> usize {
        length(self.live_node_count_inner())
    }

    /// Adds `count` nodes, returning their ids: from the range's start up to, not including, its
    /// end.
    ///
    /// # Errors
    ///
    /// [`Error::NodeIdsExhausted`] when there are not `count` ids left, [`Error::OutOfMemory`]
    /// when the memory cannot grow to hold them. No node is added when it fails.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            final(self).keeps_nodes(old(self)),
            r matches Ok(ids) ==> ids.start.number() == old(self).nodes() && ids.end.number() == old(self).nodes() + count
                && final(self).nodes() == old(self).nodes() + count
                && forall|v: NodeId| ids.start.number() <= v.number() < ids.end.number() ==> #[trigger] final(self).state(v) == NodeState::Live,
            r is Err ==> final(self).nodes() == old(self).nodes(),
    ))]
    pub fn add_nodes(&mut self, count: u32) -> Result<Range<NodeId>, Error> {
        let first = self.add_nodes_inner(count)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.store.lemma_most_nodes();
        }
        let end = first.id().saturating_add(count);
        Ok(first..NodeId::new(end))
    }

    /// Adds an edge from `a` to `b`. Edges are a multiset: adding one that exists adds another.
    ///
    /// ```
    /// use lara_graph::{EdgeLabel, Graph};
    ///
    /// const KNOWS: EdgeLabel = EdgeLabel::new(0);
    ///
    /// let mut graph = Graph::new();
    /// let a = graph.add_node()?;
    /// let b = graph.add_node()?;
    /// graph.add_edge(a, b, KNOWS)?;
    /// assert!(graph.contains_edge(a, b, KNOWS));
    /// assert_eq!(graph.neighbors(a, KNOWS).get(0), Some(b));
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when an end is not a node, [`Error::Deleted`] or
    /// [`Error::Deleting`] when an end is deleted or being deleted, [`Error::TooManyKeys`] or
    /// [`Error::BucketFull`] when a node holds as many edges as it can, [`Error::OutOfMemory`]
    /// when the memory cannot grow. The edges are as they were when it fails.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Ok ==> final(self).edges() == old(self).edges().insert((a.number(), label.named(), b.number(),
                Seq::new(old(self).width_of(label.named()).size() as nat, |i: int| 0u8))),
            r is Err ==> final(self).edges() == old(self).edges(),
            old(self).state(a) != NodeState::Live || old(self).state(b) != NodeState::Live ==> r is Err,
    ))]
    pub fn add_edge(&mut self, a: NodeId, b: NodeId, label: EdgeLabel) -> Result<(), Error> {
        self.add_edge_inner(a, label.label(), b)
    }

    /// Adds an undirected edge between `a` and `b`, seen from each end (once when `a` is `b`).
    /// Undirected and directed edges of one label are kept apart.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            final(self).edges() == old(self).edges(),
            r is Ok ==> {
                let z = Seq::new(old(self).width_of(label.named()).size() as nat, |i: int| 0u8);
                final(self).undirected() == if a == b {
                    old(self).undirected().insert((a.number(), label.named(), b.number(), z))
                } else {
                    old(self).undirected().insert((a.number(), label.named(), b.number(), z)).insert((b.number(), label.named(), a.number(), z))
                }
            },
            r is Err ==> final(self).undirected() == old(self).undirected(),
            old(self).state(a) != NodeState::Live || old(self).state(b) != NodeState::Live ==> r is Err,
    ))]
    pub fn add_undirected_edge(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel,
    ) -> Result<(), Error> {
        self.add_undirected_edge_inner(a, label.label(), b)
    }

    /// Adds an edge from `a` to `b` carrying `value`.
    ///
    /// ```
    /// use lara_graph::{EdgeLabel, Graph};
    ///
    /// const WEIGHT: EdgeLabel<f32> = EdgeLabel::new(1);
    ///
    /// let mut graph = Graph::new();
    /// let a = graph.add_node()?;
    /// let b = graph.add_node()?;
    /// graph.add_edge_with_value(a, b, WEIGHT, 0.5)?;
    /// assert_eq!(graph.edge_value(a, b, WEIGHT)?, Some(0.5));
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `label`'s values were written as another type, or `V` is wider
    /// than [`crate::MAX_WIDTH`]; [`Error::LabelInUse`] when edges of `label` were added without
    /// values; and [`Self::add_edge`]'s errors.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != label.named() ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            r is Ok ==> exists|v: Seq<u8>| #[trigger] added(final(self), old(self), (a, label.named(), b), v, true),
    ))]
    pub fn add_edge_with_value<V: Value>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: V,
    ) -> Result<(), Error> {
        let written = self.write((a, b, label, value), Put::Add);
        #[cfg(verus_keep_ghost)]
        proof! {
            if written is Ok {
                let v = choose|v: Seq<u8>| Put::Add.wrote(old(self), self, (a, label.named(), b), v, true);
                assert(added(self, old(self), (a, label.named(), b), v, true));
            }
        }
        match written {
            Ok(_) => Ok(()),
            Err(e) => Err(e),
        }
    }

    /// Adds an undirected edge between `a` and `b` carrying `value`.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with_value`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != label.named() ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            r is Ok ==> exists|v: Seq<u8>| #[trigger] final(self).undirected() == if a == b {
                old(self).undirected().insert((a.number(), label.named(), b.number(), v))
            } else {
                old(self).undirected().insert((a.number(), label.named(), b.number(), v)).insert((b.number(), label.named(), a.number(), v))
            },
            final(self).edges() == old(self).edges(),
    ))]
    pub fn add_undirected_edge_with_value<V: Value>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: V,
    ) -> Result<(), Error> {
        self.write((a, b, label, value), Put::AddUndirected)?;
        Ok(())
    }

    /// Adds each `(a, b, label)` edge in order, adding nodes first as `petgraph` does: as many as
    /// it takes for the largest id named to be a node.
    ///
    /// # Errors
    ///
    /// The index of the edge that failed and why, as [`Self::add_edge`] fails; the edges before
    /// it were added. When the nodes cannot be added, no edge is, and the error has the index of
    /// the first edge that names the highest of them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).nodes() >= old(self).nodes(),
            old(self).edges().subset_of(final(self).edges()),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_nodes(old(self)),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
    ))]
    pub fn extend_with_edges<I>(&mut self, edges: I) -> Result<(), BatchError>
    where
        I: IntoIterator<Item = (NodeId, NodeId, EdgeLabel)>,
    {
        let listed = listed(edges);
        self.add_nodes_for(&listed)?;
        let mut edges: Vec<Edge<'_>> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= listed@.len(),
            edges@.len() <= i,
            forall|k: int| 0 <= k < edges@.len() ==> (#[trigger] edges@[k]).direction_of() == Direction::Outgoing,
        decreases listed@.len() - i,
        ))]
        while i < listed.len() {
            let Some(edge) = listed.get(i) else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                edge.lemma_edge();
            }
            edges.push(edge.whole());
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_directed_added(edges@);
            assert forall|j: int| 0 <= j <= edges@.len() implies self.added_undirected(#[trigger] edges@.take(j))
                == Multiset::<(u32, Label, u32, Seq<u8>)>::empty() by {
                self.lemma_directed_added(edges@.take(j));
            }
        }
        self.add_edges(&edges)
    }

    /// Adds the nodes that `edges` name and the graph lacks: as many as it takes for the largest
    /// id named to be a node. When they cannot be added, the error names the first edge that
    /// names the highest of them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).nodes() >= old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            final(self).keeps_nodes(old(self)),
            r is Ok ==> forall|i: int| 0 <= i < edges@.len() ==> (#[trigger] edges@[i]).parts_of().0 < final(self).nodes()
                && edges@[i].parts_of().2 < final(self).nodes(),
            r matches Err(e) ==> e.spec_index() < edges@.len() && final(self).nodes() == old(self).nodes(),
    ))]
    pub(super) fn add_nodes_for(&mut self, edges: &[Plain]) -> Result<(), BatchError> {
        let top = highest(edges);
        let Some((top, index)) = top else {
            return Ok(());
        };
        let need = u64::from(top) + 1;
        let have = self.node_count_inner();
        if need <= have {
            return Ok(());
        }
        let more = need - have;
        if more > u64::from(u32::MAX) {
            return Err(BatchError::new(index, Error::NodeIdsExhausted));
        }
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "at most u32::MAX, as checked; Verus has no `u32::try_from`"
        )]
        let more = more as u32;
        match self.add_nodes_inner(more) {
            Ok(_) => Ok(()),
            Err(e) => Err(BatchError::new(index, e)),
        }
    }

    /// Removes one edge from `a` to `b`, returning whether there was one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
            r == old(self).linked(a, label.named(), b),
            r ==> exists|v: Seq<u8>| #[trigger] old(self).edges().count((a.number(), label.named(), b.number(), v)) > 0
                && final(self).edges() == old(self).edges().remove((a.number(), label.named(), b.number(), v)),
            !r ==> final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
    ))]
    pub fn remove_edge<V>(&mut self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> bool {
        self.remove_edge_inner(a, label.label(), b)
    }

    /// Removes one undirected edge between `a` and `b`, returning whether there was one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
            r == old(self).joins(a, label.named(), b),
            r ==> exists|v: Seq<u8>| #[trigger] old(self).undirected().count((a.number(), label.named(), b.number(), v)) > 0
                && final(self).undirected() == if a == b {
                    old(self).undirected().remove((a.number(), label.named(), b.number(), v))
                } else {
                    old(self).undirected().remove((a.number(), label.named(), b.number(), v)).remove((b.number(), label.named(), a.number(), v))
                },
            !r ==> final(self).undirected() == old(self).undirected(),
            final(self).edges() == old(self).edges(),
    ))]
    pub fn remove_undirected_edge<V>(&mut self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> bool {
        self.remove_undirected_edge_inner(a, label.label(), b)
    }

    /// Removes every edge of `label` from `a` to `b`, returning how many there were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
            without(final(self).edges(), old(self).edges(), (a, label.named(), b)),
            r == 0 <==> !old(self).linked(a, label.named(), b),
    ))]
    pub fn remove_edges_between<V>(&mut self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> u32 {
        self.remove_edges_between_inner(a, label.label(), b)
    }

    /// Removes every undirected edge of `label` between `a` and `b`, returning how many there
    /// were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
            unjoined(final(self).undirected(), old(self).undirected(), (a, label.named(), b)),
            r == 0 <==> !old(self).joins(a, label.named(), b),
            final(self).edges() == old(self).edges(),
    ))]
    pub fn remove_undirected_edges_between<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
    ) -> u32 {
        self.remove_undirected_edges_between_inner(a, label.label(), b)
    }

    /// Whether there is an edge of `label` from `a` to `b`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.linked(a, label.named(), b),
    ))]
    #[must_use]
    pub fn contains_edge<V>(&self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> bool {
        self.contains_edge_inner(a, label.label(), b)
    }

    /// Whether there is an undirected edge of `label` between `a` and `b`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.joins(a, label.named(), b),
    ))]
    #[must_use]
    pub fn contains_undirected_edge<V>(&self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> bool {
        self.contains_undirected_edge_inner(a, label.label(), b)
    }

    /// How many edges there are, each undirected edge once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == if self.edge_total() <= usize::MAX { self.edge_total() as usize } else { usize::MAX },
    ))]
    #[must_use]
    pub fn edge_count(&self) -> usize {
        length(self.edge_count_inner())
    }

    /// The nodes `a`'s edges of `label` lead to: [`Self::neighbors_directed`] outgoing.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r@ == targets(self.adjacent(a, label.named(), Direction::Outgoing)),
    ))]
    #[must_use]
    pub fn neighbors<V>(&self, a: NodeId, label: EdgeLabel<V>) -> Neighbors {
        self.neighbors_inner(a, label.label(), Direction::Outgoing)
    }

    /// The nodes at the other end of `a`'s edges of `label` in `direction`, once for each edge,
    /// in storage order: ascending, except within nodes with many edges, where recent edges
    /// follow. [`Self::sorted_neighbors`] sorts them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r@ == targets(self.adjacent(a, label.named(), direction)),
    ))]
    #[must_use]
    pub fn neighbors_directed<V>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> Neighbors {
        self.neighbors_inner(a, label.label(), direction)
    }

    /// The nodes at the other end of `a`'s edges of `label` in `direction`, as
    /// [`Self::neighbors_directed`] gives them, handed out one at a time as they are read:
    /// nothing is gathered first, and bytes the memory lends ([`Memory::slice`]) are read where
    /// they lie. Walked with `for_each`, `fold` or anything built on them, such as `sum`, a run of
    /// lent targets is walked as a slice is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r.ahead() == targets(self.adjacent(a, label.named(), direction))
                .map_values(|n: u32| NodeId::numbered(n)),
    ))]
    pub fn iter_neighbors<V>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> Adjacent<'_, M> {
        let r = self.lend(a, label.label(), direction);
        #[cfg(verus_keep_ghost)]
        proof! {
            r.lemma_ahead();
        }
        r
    }

    /// How many edges of `label` `a` has in `direction`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.adjacent(a, label.named(), direction).len(),
    ))]
    #[must_use]
    pub fn degree<V>(&self, a: NodeId, label: EdgeLabel<V>, direction: Direction) -> u32 {
        self.degree_inner(a, label.label(), direction)
    }

    /// Whether `a` has edges of `label` in `direction`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == (self.adjacent(a, label.named(), direction).len() > 0),
    ))]
    #[must_use]
    pub fn has_edges<V>(&self, a: NodeId, label: EdgeLabel<V>, direction: Direction) -> bool {
        self.has_edges_inner(a, label.label(), direction)
    }

    /// [`Self::neighbors_directed`] in ascending order.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            ordered(numbers(r@)),
            numbers(r@).to_multiset() == targets(self.adjacent(a, label.named(), direction)).to_multiset(),
    ))]
    #[must_use]
    pub fn sorted_neighbors<V>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> Vec<NodeId> {
        let mut out = Vec::new();
        self.sorted_neighbors_inner(a, label.label(), direction, &mut out);
        out
    }

    /// The nodes that both `a` and `b` have edges of `label` to in `direction`, each once, in
    /// ascending order. [`LowLevel::common_neighbors_along_into`] takes a label and a direction
    /// for each.
    ///
    /// [`LowLevel::common_neighbors_along_into`]: crate::low_level::LowLevel::common_neighbors_along_into
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            ascending(numbers(r@)),
            forall|t: u32| #[trigger] numbers(r@).contains(t) <==>
                targets(self.adjacent(a, label.named(), direction)).contains(t)
                && targets(self.adjacent(b, label.named(), direction)).contains(t),
    ))]
    #[must_use]
    pub fn common_neighbors<V>(
        &self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> Vec<NodeId> {
        let mut out = Vec::new();
        let label = label.label();
        self.common_neighbors_inner((a, label, direction), (b, label, direction), &mut out);
        out
    }

    /// The labels of `a`'s edges in `direction`, each once, in no set order.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            forall|i: int, j: int| 0 <= i < j < r@.len() ==> #[trigger] r@[i].named() != #[trigger] r@[j].named(),
            forall|i: int| 0 <= i < r@.len() ==> self.adjacent(a, #[trigger] r@[i].named(), direction).len() > 0,
            forall|l: Label| #[trigger] self.adjacent(a, l, direction).len() > 0
                ==> exists|i: int| 0 <= i < r@.len() && #[trigger] r@[i].named() == l,
    ))]
    #[must_use]
    pub fn edge_labels(&self, a: NodeId, direction: Direction) -> Vec<EdgeLabel> {
        let labels: Vec<EdgeLabel> = self.edge_labels_inner(a, direction);
        #[cfg(verus_keep_ghost)]
        proof! {
            let ns = names(labels@);
            assert forall|i: int, j: int| 0 <= i < j < labels@.len() implies #[trigger] labels@[i].named() != #[trigger] labels@[j].named() by {
                assert(ns[i] == labels@[i].named() && ns[j] == labels@[j].named());
            }
            assert forall|i: int| 0 <= i < labels@.len() implies self.adjacent(a, #[trigger] labels@[i].named(), direction).len() > 0 by {
                assert(ns[i] == labels@[i].named());
                assert(ns.contains(ns[i]));
            }
            assert forall|l: Label| #[trigger] self.adjacent(a, l, direction).len() > 0
                implies exists|i: int| 0 <= i < labels@.len() && #[trigger] labels@[i].named() == l by {
                assert(ns.contains(l));
                let i = choose|i: int| 0 <= i < ns.len() && ns[i] == l;
                assert(labels@[i].named() == l);
            }
        }
        labels
    }

    /// The value of an edge from `a` to `b`, if there is one; of the first found, where there
    /// are several.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `label`'s values were written as another type.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(Some(_)) ==> self.linked(a, label.named(), b),
            r matches Ok(None) ==> !self.linked(a, label.named(), b),
    ))]
    pub fn edge_value<V: Value>(
        &self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
    ) -> Result<Option<V>, Error> {
        self.read((a, b, label), Direction::Outgoing)
    }

    /// The value of an undirected edge between `a` and `b`, if there is one.
    ///
    /// # Errors
    ///
    /// As [`Self::edge_value`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(Some(_)) ==> self.joins(a, label.named(), b),
            r matches Ok(None) ==> !self.joins(a, label.named(), b),
    ))]
    pub fn undirected_edge_value<V: Value>(
        &self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
    ) -> Result<Option<V>, Error> {
        self.read((a, b, label), Direction::Undirected)
    }

    /// Sets the value of an edge from `a` to `b` (the first found, where there are several), at
    /// both ends, returning whether there is such an edge.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with_value`] for a value of the wrong type.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != label.named() ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            final(self).undirected() == old(self).undirected(),
            r matches Ok(found) ==> found == old(self).linked(a, label.named(), b),
            r == Ok::<bool, Error>(true) ==> exists|w: Seq<u8>, v: Seq<u8>|
                old(self).edges().count((a.number(), label.named(), b.number(), w)) > 0
                && final(self).edges() == #[trigger] old(self).edges().remove((a.number(), label.named(), b.number(), w)).insert((a.number(), label.named(), b.number(), v)),
            r != Ok::<bool, Error>(true) ==> final(self).edges() == old(self).edges(),
    ))]
    pub fn set_edge_value<V: Value>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: V,
    ) -> Result<bool, Error> {
        self.write((a, b, label, value), Put::Set)
    }

    /// Sets the value of an undirected edge between `a` and `b`, at both of its ends, returning
    /// whether there is such an edge.
    ///
    /// # Errors
    ///
    /// As [`Self::set_edge_value`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != label.named() ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            final(self).edges() == old(self).edges(),
            r matches Ok(found) ==> found == old(self).joins(a, label.named(), b),
            r == Ok::<bool, Error>(true) ==> exists|w: Seq<u8>, v: Seq<u8>|
                old(self).undirected().count((a.number(), label.named(), b.number(), w)) > 0
                && final(self).undirected() == if a == b {
                    #[trigger] old(self).undirected().remove((a.number(), label.named(), b.number(), w)).insert((a.number(), label.named(), b.number(), v))
                } else {
                    old(self).undirected().remove((a.number(), label.named(), b.number(), w)).insert((a.number(), label.named(), b.number(), v))
                        .remove((b.number(), label.named(), a.number(), w)).insert((b.number(), label.named(), a.number(), v))
                },
            r != Ok::<bool, Error>(true) ==> final(self).undirected() == old(self).undirected(),
    ))]
    pub fn set_undirected_edge_value<V: Value>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: V,
    ) -> Result<bool, Error> {
        self.write((a, b, label, value), Put::SetUndirected)
    }

    /// The nodes at the other end of `a`'s edges of `label` in `direction`, each with its edge's
    /// value, in storage order. Nothing when `label`'s values were written as another type.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            into_iter_elts(r).len() <= self.adjacent(a, label.named(), direction).len(),
            forall|i: int| 0 <= i < into_iter_elts(r).len()
                ==> #[trigger] targets(self.adjacent(a, label.named(), direction)).contains(into_iter_elts(r)[i].0.number()),
    ))]
    pub fn edges_directed<V: Value>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> vec::IntoIter<(NodeId, V)> {
        let mut found = Decoded::new(Form::Plain);
        if self.keeps(label) {
            self.visit_values_into(a, label.label(), direction, &mut found);
        }
        found.into_iter()
    }

    /// The nodes at the other end of `a`'s edges of `label` in `direction`, each with its
    /// edge's value, as [`Self::edges_directed`] gives them, handed out one at a time as they
    /// are read: nothing is gathered first, and bytes the memory lends ([`Memory::slice`]) are
    /// read where they lie.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn iter_edges<V: Value>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> Edges<'_, M, V> {
        if self.keeps(label) {
            Edges::new(self.lend_edges(a, label.label(), direction))
        } else {
            Edges::new(self.lend_edges_none())
        }
    }

    /// Declares that `label`'s edges carry values of type `V`, as the first value written
    /// under it does: for a label whose edges are then loaded as bytes
    /// ([`LowLevelMut::bulk_load`](crate::low_level::LowLevelMut::bulk_load) and the rest of
    /// the low-level interface), which keep the kind declared.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] or [`Error::WrongKind`] when `label`'s values are of another
    /// width or kind, [`Error::LabelInUse`] when edges of it were added without values, and
    /// [`Error::OutOfMemory`] when the label table needs a page the memory cannot hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != label.named() ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
    ))]
    pub fn declare_label<V: Value>(&mut self, label: EdgeLabel<V>) -> Result<(), Error> {
        let want = width_of::<V>().ok_or(Error::WrongWidth)?;
        self.declare_shape(label.label(), (want, V::KIND))
    }

    /// Declares that `label`'s edges carry values of `shape`'s width and kind, unless they are
    /// of another: what [`Self::declare_label`] and
    /// [`LowLevelMut::declare_kind`](crate::low_level::LowLevelMut::declare_kind) do.
    ///
    /// # Errors
    ///
    /// [`Self::declare_label`]'s.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != label ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
    ))]
    pub(crate) fn declare_shape(
        &mut self,
        label: Label,
        shape: (Width, ValueKind),
    ) -> Result<(), Error> {
        match self.typed(label, shape)? {
            Typed::Already => Ok(()),
            Typed::First => {
                self.declare_kind(label, shape.0, shape.1)?;
                if self.kind(label) == shape.1 {
                    Ok(())
                } else {
                    Err(Error::WrongKind)
                }
            }
        }
    }

    /// Declares that `label`'s edges carry values of `width` bytes (none until declared), as
    /// raw bytes: [`Self::declare_kind`], which keeps the kind of a label already as wide.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            r is Ok ==> final(self).width_of(label) == width,
            r is Err ==> final(self).width_of(label) == old(self).width_of(label),
    ))]
    pub(crate) fn declare_width(&mut self, label: Label, width: Width) -> Result<(), Error> {
        self.declare_kind(label, width, ValueKind::RawBytes)
    }

    /// The kind of `label`'s values.
    pub(crate) fn kind(&self, label: Label) -> ValueKind {
        self.labels.kind(label)
    }

    /// Whether `label`'s values are read as `V`s: they are of `V`'s kind, or `V` is raw bytes,
    /// which any kind is read as.
    pub(crate) fn keeps<V: Value>(&self, label: EdgeLabel<V>) -> bool {
        V::KIND == ValueKind::RawBytes || self.kind(label.label()) == V::KIND
    }

    /// Writes the value of the edges between `a` and `b` of `label` by `put`, as
    /// [`Graph::put_typed`], which the proofs cover, does: what [`Self::add_edge_with_value`],
    /// [`Self::set_edge_value`] and their undirected twins share.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != edge.2.named() ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            r matches Ok(found) ==> exists|v: Seq<u8>| put.wrote(old(self), final(self), (edge.0, edge.2.named(), edge.1), v, found),
    ))]
    fn write<V: Value>(
        &mut self,
        edge: (NodeId, NodeId, EdgeLabel<V>, V),
        put: Put,
    ) -> Result<bool, Error> {
        let (a, b, label, value) = edge;
        let want = width_of::<V>().ok_or(Error::WrongWidth)?;
        let bytes = value.to_bytes();
        self.put_typed((a, label.label(), b), bytes.as_ref(), (want, V::KIND), put)
    }

    /// Reads the value of the edge between `ends.0` and `ends.1` of label `ends.2`, undirected
    /// when `d` is: what [`Self::edge_value`] and
    /// [`Self::undirected_edge_value`] share.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(Some(_)) ==> self.has_edge((ends.0, ends.2.named(), ends.1), d),
            r matches Ok(None) ==> !self.has_edge((ends.0, ends.2.named(), ends.1), d),
    ))]
    fn read<V: Value>(
        &self,
        ends: (NodeId, NodeId, EdgeLabel<V>),
        d: Direction,
    ) -> Result<Option<V>, Error> {
        let (a, b, label) = ends;
        let want = width_of::<V>().ok_or(Error::WrongWidth)?;
        if self.unwritten((a, label.label(), b), (want, V::KIND), d)? {
            return Ok(None);
        }
        let mut bytes = V::Bytes::default();
        let found = if matches!(d, Direction::Undirected) {
            self.undirected_edge_value_inner(a, label.label(), b, bytes.as_mut())
        } else {
            self.edge_value_inner(a, label.label(), b, bytes.as_mut())
        }?;
        Ok(if found {
            Some(V::from_bytes(&bytes))
        } else {
            None
        })
    }
}

impl Graph<HeapMemory> {
    /// A graph on the heap with the `(a, b, label)` edges of `edges` and the nodes they name,
    /// as `petgraph`'s `Graph::from_edges` makes one: all at once, each node's edges of a label
    /// written sorted rather than edge by edge.
    ///
    /// ```
    /// use lara_graph::{Direction, EdgeLabel, Graph, NodeId};
    ///
    /// const FOLLOWS: EdgeLabel = EdgeLabel::new(0);
    ///
    /// let (a, b, c) = (NodeId::new(0), NodeId::new(1), NodeId::new(2));
    /// let graph = Graph::from_edges([(a, b, FOLLOWS), (a, c, FOLLOWS)])?;
    /// assert_eq!(graph.node_count(), 3);
    /// assert_eq!(graph.degree(a, FOLLOWS, Direction::Outgoing), 2);
    /// # Ok::<(), lara_graph::BatchError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// The index of the edge that failed and why: [`Error::TooManyKeys`] or
    /// [`Error::BucketFull`] when a node would hold more edges than it can, or an error of the
    /// whole, such as the memory failing to grow, at the index of the edges' count. When the
    /// nodes cannot be added, the error has the index of the first edge that names the highest
    /// of them.
    pub fn from_edges<I>(edges: I) -> Result<Self, BatchError>
    where
        I: IntoIterator<Item = (NodeId, NodeId, EdgeLabel)>,
    {
        let edges = listed(edges);
        let mut graph = Self::new();
        graph.add_nodes_for(&edges)?;
        if let Some(loaded) = graph.load_packed(&edges) {
            return Ok(loaded);
        }
        // Edges that do not pack, or one that cannot be added: this load says which.
        let mut graph = Self::new();
        graph.add_nodes_for(&edges)?;
        graph.load_plain(&edges)?;
        Ok(graph)
    }
}

/// The edges `edges` yields, in order, twelve bytes each. The proofs see none of them: the iterator is the
/// caller's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
fn listed<I>(edges: I) -> Vec<Plain>
where
    I: IntoIterator<Item = (NodeId, NodeId, EdgeLabel)>,
{
    edges
        .into_iter()
        .map(|(a, b, label)| Plain::new(a, label.label(), b))
        .collect()
}

/// The highest node either end of `edges` names, with the index of the first edge naming it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some((t, at)) ==> at < edges@.len(),
        forall|k: int| 0 <= k < edges@.len() ==> match r {
            Some((t, _)) => (#[trigger] edges@[k]).parts_of().0 <= t && edges@[k].parts_of().2 <= t,
            None => false,
        },
        edges@.len() > 0 ==> r is Some,
))]
fn highest(edges: &[Plain]) -> Option<(u32, usize)> {
    let mut top: Option<(u32, usize)> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        i <= edges@.len(),
        top matches Some((t, at)) ==> at < edges@.len(),
        forall|k: int| 0 <= k < i ==> match top {
            Some((t, _)) => (#[trigger] edges@[k]).parts_of().0 <= t && edges@[k].parts_of().2 <= t,
            None => false,
        },
        i > 0 ==> top is Some,
    ensures
        i == edges@.len(),
    decreases edges@.len() - i,
    ))]
    while i < edges.len() {
        let Some(edge) = edges.get(i) else {
            break;
        };
        let (a, _, b) = edge.parts();
        let high = if a > b { a } else { b };
        let higher = match top {
            Some((t, _)) => high > t,
            None => true,
        };
        if higher {
            top = Some((high, i));
        }
        i += 1;
    }
    top
}
