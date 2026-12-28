//! The graph's lower layer: values as bytes, the fast paths that reuse buffers or take
//! closures, batches of [`Edge`]s, and deleting a node in steps.
//!
//! [`LowLevel::new`] lends a graph to read through and [`LowLevelMut::new`] to write through.
//! Everything here is also reachable through the typed methods on [`Graph`] but for its speed or
//! its control: a canister that must stay under the IC's instruction limit deletes a node in steps,
//! and a traversal that reads millions of buckets reuses one buffer.
//!
//! A value here is the bytes its label's [`Width`] says, which [`LowLevelMut::declare_width`]
//! fixes; [`Graph`]'s typed methods fix it from the label's type at the first value written. A
//! node's property is likewise as wide as [`LowLevelMut::declare_column`] says, and kept as the
//! bytes [`Value::to_sortable_bytes`] gives when written through [`Graph::set_property`].

use super::{EdgeLabel, Property, Value, decoded};
#[cfg(verus_keep_ghost)]
use crate::bucket::{numbers, ordered, targets};
#[cfg(verus_keep_ghost)]
use crate::edge::Label;
pub use crate::edge::Order;
use crate::edge::{Direction, NodeId, ValueKind};
use crate::error::{BatchError, Error};
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::adjacency::triples;
#[cfg(verus_keep_ghost)]
use crate::graph::{all_wide, unjoined_carrying, values_in, without_carrying};
#[cfg(verus_keep_ghost)]
use crate::graph::{ascending, labels_of, within};
use crate::neighbors::Neighbors;
#[cfg(verus_keep_ghost)]
use crate::node::columns::Column;
use crate::node::label::NodeLabel;
#[cfg(verus_keep_ghost)]
use crate::node::label::label_numbers;
#[cfg(verus_keep_ghost)]
use crate::node::postings::visited;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::spell::be;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use core::ops::Bound;
use core::ops::{ControlFlow, RangeBounds};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub use super::edges::ValueBytes;
pub use crate::edge::{Edge, Width};
pub use crate::graph::LabelEdges;
pub use crate::node::{NodeState, Progress};

/// Writes `LowLevelMut::add_edge_among` and `LowLevelMut::add_undirected_edge_among`, which call
/// the core method of their own name and are the same otherwise: written out twice, the pair
/// reads as a copy to the gate's duplication check.
macro_rules! among {
    ($($(#[$doc:meta])* $name:ident by $added:ident;)*) => {$(
        $(#[$doc])*
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires
                old(self).graph().inv(),
            ensures
                final(self).graph().inv(),
                final(self).graph().nodes() == old(self).graph().nodes(),
                final(self).graph().keeps_nodes(&old(self).graph()),
                forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
                (match r { Ok(_) => true, Err(_) => final(out).view() == old(out).view() }),
                $added(&final(self).graph(), &old(self).graph(), (a, label.named(), b), value.view(), match r { Ok(_) => true, Err(_) => false }),
        ))]
        pub fn $name<V>(
            &mut self,
            a: NodeId,
            b: NodeId,
            label: EdgeLabel<V>,
            value: &[u8],
            out: &mut Vec<u8>,
        ) -> Result<usize, Error> {
            self.graph.$name(a, label.label(), b, value, out)
        }
    )*};
}

/// A graph lent to read through its lower layer ([`LowLevel::new`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
#[derive(Debug)]
pub struct LowLevel<'g, M: Memory> {
    graph: &'g Graph<M>,
}

/// A graph lent to write through its lower layer ([`LowLevelMut::new`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
#[derive(Debug)]
pub struct LowLevelMut<'g, M: Memory> {
    graph: &'g mut Graph<M>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> LowLevel<'_, M> {
    /// The graph lent.
    pub closed spec fn graph(self) -> Graph<M> {
        *self.graph
    }
}

/// `after` is `before` with an edge from `ends.0` to `ends.2` of label `ends.1` carrying `value`
/// added, when `added` says it was, and is `before` otherwise.
pub open spec fn added<M: Memory>(after: &Graph<M>, before: &Graph<M>, ends: (NodeId, Label, NodeId), value: Seq<u8>, added: bool) -> bool {
    &&& after.edges() == if added { before.edges().insert((ends.0.number(), ends.1, ends.2.number(), value)) } else { before.edges() }
    &&& after.undirected() == before.undirected()
}

/// `after` is `before` with an undirected edge between `ends.0` and `ends.2` of label `ends.1`
/// carrying `value` added, when `added` says it was, and is `before` otherwise.
pub open spec fn added_undirected<M: Memory>(after: &Graph<M>, before: &Graph<M>, ends: (NodeId, Label, NodeId), value: Seq<u8>, added: bool) -> bool {
    &&& after.edges() == before.edges()
    &&& after.undirected() == if !added {
        before.undirected()
    } else if ends.0 == ends.2 {
        before.undirected().insert((ends.0.number(), ends.1, ends.2.number(), value))
    } else {
        before.undirected().insert((ends.0.number(), ends.1, ends.2.number(), value)).insert((ends.2.number(), ends.1, ends.0.number(), value))
    }
}

impl<M: Memory> LowLevelMut<'_, M> {
    /// The graph lent.
    pub closed spec fn graph(self) -> Graph<M> {
        *self.graph
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Clone for LowLevel<'_, M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M: Memory> Copy for LowLevel<'_, M> {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'g, M: Memory> LowLevel<'g, M> {
    /// Lends `graph` to read through its lower layer: values as bytes, reads into reused
    /// buffers, reads by closure.
    #[must_use]
    pub const fn new(graph: &'g Graph<M>) -> Self {
        Self { graph }
    }

    /// The memory the graph lives in, to read: its size, say.
    #[must_use]
    pub const fn memory(self) -> &'g M {
        self.graph.memory()
    }

    /// The width of `label`'s values: none until a value is written under it or
    /// [`LowLevelMut::declare_width`] declares one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.graph().width_of(label.named()),
    ))]
    #[must_use]
    pub fn width<V>(self, label: EdgeLabel<V>) -> Width {
        self.graph.width(label.label())
    }

    /// The kind of `label`'s values: raw bytes until a value of a type is written under it or
    /// [`Graph::declare_label`] declares one.
    #[must_use]
    pub fn kind<V>(self, label: EdgeLabel<V>) -> ValueKind {
        self.graph.kind(label.label())
    }

    /// Checks that `label` takes values of `width` and `kind`, as
    /// [`LowLevelMut::declare_kind`] would, and declares nothing: for a caller that promises
    /// an edge before it adds it.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] or [`Error::WrongKind`] when `label`'s values are of another
    /// width or kind, [`Error::LabelInUse`] when edges of it were added without values.
    pub fn check_kind<V>(
        self,
        label: EdgeLabel<V>,
        width: Width,
        kind: ValueKind,
    ) -> Result<(), Error> {
        self.graph.check_shape(label.label(), (width, kind))
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction`, in
    /// storage order: ascending, except within large buckets, where recent edges follow.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn visit<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        f: impl FnMut(NodeId),
    ) {
        self.graph.visit(node, label.label(), direction, f);
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction` and
    /// the edge's value, in storage order.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn visit_values<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        f: impl FnMut(NodeId, &[u8]),
    ) {
        self.graph.visit_values(node, label.label(), direction, f);
    }

    /// The nodes at the other end of `node`'s edges of `label` in `direction`, each with the
    /// edge's value, handed out one at a time as they are read, as [`Self::visit_values`] calls
    /// its closure with them: each value is lent where it lies when the memory lends it.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    #[must_use]
    pub fn iter_values<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> ValueBytes<'g, M> {
        ValueBytes::new(self.graph.lend_edges(node, label.label(), direction))
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction` and
    /// the edge's value as a `V`, in storage order. A label whose width is not `V`'s calls
    /// nothing, nor one whose values are of another kind.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn visit_valued<V: Value>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        mut f: impl FnMut(NodeId, V),
    ) {
        if !self.graph.keeps(label) {
            return;
        }
        self.graph
            .visit_values(node, label.label(), direction, |other, bytes| {
                if let Some(value) = decoded(bytes) {
                    f(other, value);
                }
            });
    }

    /// Calls `f` with each node within `range` at the other end of `node`'s edges of `label` in
    /// `direction`, and the edge's value, in `order` of node (the edges to one node together,
    /// in storage order when ascending), until it breaks; returns the break value.
    ///
    /// The order is a value so that a caller that picks it when it runs, such as a query plan,
    /// needs one call; a caller that knows it can also take [`Graph::edges_in_range`] and its
    /// `.rev()`.
    ///
    /// Slower than [`Self::visit_values`] on large buckets: each leaf sorts its recent edges and
    /// merges them in, several times the cost per edge. Use it only where the order matters,
    /// such as to start from a node, to read the last few, or to meet parallel edges together.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn visit_range<V, B>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        range: impl RangeBounds<NodeId>,
        order: Order,
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Option<B> {
        let ends = NodeId::ends((range.start_bound().cloned(), range.end_bound().cloned()))?;
        self.graph
            .visit_ordered(node, (label.label(), direction), ends, order, f)
    }

    /// [`Graph::neighbors_directed`] into `out`, cleared first, so that a loop of reads
    /// allocates once.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.graph().inv(),
        ensures
            final(out)@ == targets(self.graph().adjacent(node, (label.named()), direction)),
    ))]
    pub fn neighbors_into<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Neighbors,
    ) {
        self.graph
            .neighbors_into(node, label.label(), direction, out);
    }

    /// [`Graph::sorted_neighbors`] into `out`, cleared first, so that a loop of reads allocates
    /// once.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.graph().inv(),
        ensures
            ordered(numbers(final(out)@)),
            numbers(final(out)@).to_multiset() == targets(self.graph().adjacent(node, (label.named()), direction)).to_multiset(),
    ))]
    pub fn sorted_neighbors_into<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        out.clear();
        self.graph
            .sorted_neighbors_inner(node, label.label(), direction, out);
    }

    /// [`Graph::neighbors_in_range`] into `out`, cleared first, so that a loop of reads
    /// allocates once.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.graph().inv(),
        ensures
            ordered(numbers(final(out)@)),
            exists|ends: (Bound<NodeId>, Bound<NodeId>)| #[trigger] numbers(final(out)@).to_multiset()
                == targets(within(self.graph().adjacent(node, (label.named()), direction), ends)).to_multiset(),
    ))]
    pub fn neighbors_in_range_into<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        range: impl RangeBounds<NodeId>,
        out: &mut Vec<NodeId>,
    ) {
        self.graph
            .neighbors_in_range_inner(node, label.label(), direction, &range, out);
    }

    /// [`Graph::common_neighbors`] into `out`, cleared first, so that a loop of reads allocates
    /// once.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.graph().inv(),
        ensures
            ascending(numbers(final(out)@)),
            forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
                targets(self.graph().adjacent(a, (label.named()), direction)).contains(t)
                && targets(self.graph().adjacent(b, (label.named()), direction)).contains(t),
    ))]
    pub fn common_neighbors_into<V>(
        self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        let label = label.label();
        self.graph
            .common_neighbors_inner((a, label, direction), (b, label, direction), out);
    }

    /// The nodes that both `one` and `other` lead to, each a node with the label and the direction
    /// of the edges to follow from it: each once, in ascending order, into `out`, cleared first.
    ///
    /// Closes a cycle in one step: with `a -> b` known, the nodes `c` of every `a -> b -> c -> a`
    /// are those that `(b, label, Outgoing)` and `(a, label, Incoming)` share. That is far less
    /// work than trying each node past `b` for an edge to `a`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.graph().inv(),
        ensures
            ascending(numbers(final(out)@)),
            forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
                targets(self.graph().adjacent(one.0, (one.1.named()), one.2)).contains(t)
                && targets(self.graph().adjacent(other.0, (other.1.named()), other.2)).contains(t),
    ))]
    pub fn common_neighbors_along_into<V, W>(
        self,
        one: (NodeId, EdgeLabel<V>, Direction),
        other: (NodeId, EdgeLabel<W>, Direction),
        out: &mut Vec<NodeId>,
    ) {
        self.graph.common_neighbors_inner(
            (one.0, one.1.label(), one.2),
            (other.0, other.1.label(), other.2),
            out,
        );
    }

    /// [`Self::neighbors_into`] for each of `nodes`, into one list: `out` gets the neighbours of
    /// each node after those of the one before, and `ends` the length of `out` after each node,
    /// so that node `i`'s are `out[ends[i - 1]..ends[i]]` (from 0 for the first). Both are cleared
    /// first.
    ///
    /// On a memory that prefetches ([`Memory::prefetch`]), the nodes are read a few at a time,
    /// each step hinting the next one's reads: their memory waits overlap, where a loop of
    /// [`Self::neighbors_into`] waits on each in turn. Nodes with many edges gain nothing: their
    /// reads are long enough to hide the wait, and the one list grows with all of them, so a
    /// caller reading hubs is better served by [`Self::neighbors_into`] or by short slices of
    /// `nodes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.graph().inv(),
        ensures
            final(out)@ == self.graph().adjacent_each(nodes@, (label.named()), direction),
            final(ends)@.len() == nodes@.len(),
            forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] final(ends)@[i]
                == self.graph().adjacent_each(nodes@.take(i + 1), (label.named()), direction).len(),
    ))]
    pub fn neighbors_each<V>(
        self,
        nodes: &[NodeId],
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Neighbors,
        ends: &mut Vec<usize>,
    ) {
        self.graph
            .neighbors_each(nodes, label.label(), direction, out, ends);
    }

    /// Calls `f` with each of `nodes`, in their order, and its edges of `label` in `direction`,
    /// each with its value, as [`Self::iter_values`] hands them out.
    ///
    /// On a memory that prefetches ([`Memory::prefetch`]), the memory waits of a few nodes at a
    /// time overlap, as in [`Self::neighbors_each`]. Nothing is gathered here: each value is lent
    /// where it lies when the memory lends it.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn edges_each<V>(
        self,
        nodes: &[NodeId],
        label: EdgeLabel<V>,
        direction: Direction,
        mut f: impl FnMut(NodeId, ValueBytes<'g, M>),
    ) {
        self.graph
            .edges_each(nodes, (label.label(), direction), |node, raw| {
                f(node, ValueBytes::new(raw));
            });
    }

    /// Every label and direction of `node`'s edges, each once with how many edges it has, in
    /// the order the node keeps them: one read of the node, where [`Graph::edge_labels`] and
    /// [`Graph::degree`] read it once per call.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.graph().inv(),
        ensures
            forall|i: int, j: int| 0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0.named() != (#[trigger] r@[j]).0.named()
                || r@[i].1 != r@[j].1 || r@[i].2 != r@[j].2,
            forall|i: int| 0 <= i < r@.len() ==> {
                let e = #[trigger] r@[i];
                e.2 > 0 && e.2 == self.graph().adjacent(node, e.0.named(), e.1).len()
            },
            forall|l: Label, d: Direction| #[trigger] self.graph().adjacent(node, l, d).len() > 0
                ==> exists|i: int| 0 <= i < r@.len() && #[trigger] r@[i].0.named() == l && r@[i].1 == d,
    ))]
    #[must_use]
    pub fn edge_degrees(self, node: NodeId) -> Vec<(EdgeLabel, Direction, u32)> {
        let found: Vec<(EdgeLabel, Direction, u32)> = self.graph.edge_degrees(node);
        #[cfg(verus_keep_ghost)]
        proof! {
            let ts = triples(found@);
            assert forall|i: int, j: int| 0 <= i < j < found@.len() implies (#[trigger] found@[i]).0.named() != (#[trigger] found@[j]).0.named()
                || found@[i].1 != found@[j].1 || found@[i].2 != found@[j].2 by {
                assert(ts[i] != ts[j]);
            }
            assert forall|i: int| 0 <= i < found@.len() implies {
                let e = #[trigger] found@[i];
                e.2 > 0 && e.2 == self.graph().adjacent(node, e.0.named(), e.1).len()
            } by {
                assert(ts.contains(ts[i]));
            }
            assert forall|l: Label, d: Direction| #[trigger] self.graph().adjacent(node, l, d).len() > 0
                implies exists|i: int| 0 <= i < found@.len() && #[trigger] found@[i].0.named() == l && found@[i].1 == d by {
                let c = choose|c: u32| #[trigger] ts.contains((l, d, c));
                let i = choose|i: int| 0 <= i < ts.len() && ts[i] == (l, d, c);
                assert(found@[i].0.named() == l);
            }
        }
        found
    }

    /// Each label of `node`'s edges in `direction`, once, with its edges, in ascending label,
    /// into `out` (cleared first): one walk of the node, where [`Graph::edge_labels`] and a
    /// [`Self::visit`] per label look each label up again.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.graph().inv(),
        ensures
            labels_of(final(out)@).no_duplicates(),
            forall|l: Label| #[trigger] labels_of(final(out)@).contains(l) <==> self.graph().adjacent(node, l, direction).len() > 0,
            forall|i: int| 0 <= i < final(out)@.len() ==> {
                let e = #[trigger] final(out)@[i];
                &&& e.wf()
                &&& e.edges() == self.graph().adjacent(node, e.label_of(), direction)
            },
    ))]
    pub fn label_edges(self, node: NodeId, direction: Direction, out: &mut Vec<LabelEdges<'g, M>>) {
        self.graph.label_edges(node, direction, out);
    }

    /// Appends the values of `node`'s edges of `label` in `direction` whose other end is `other`
    /// to `out`, one after another, returning how many there are: the parallel edges between the
    /// two, each with its value. The values are in storage order; edges with the same value
    /// cannot be told apart.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.graph().inv(),
        ensures
            exists|vs: Seq<Seq<u8>>| #![trigger vs.flatten()] {
                &&& r == vs.len()
                &&& final(out)@ == old(out)@ + vs.flatten()
                &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).len() == self.graph().width_of((label.named())).size()
                &&& forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v) == self.graph().times_between((node, (label.named()), other), direction, v)
            },
    ))]
    pub fn edges_between<V>(
        self,
        node: NodeId,
        other: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Vec<u8>,
    ) -> usize {
        self.graph
            .edges_between(node, label.label(), direction, other, out)
    }

    /// Reads the value of an edge from `a` to `b` into `out`, returning whether there is such
    /// an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.graph().inv(),
        ensures
            old(out)@.len() != self.graph().width_of((label.named())).size() ==> r == Err::<bool, Error>(Error::WrongWidth) && final(out)@ == old(out)@,
            old(out)@.len() == self.graph().width_of((label.named())).size() ==> r == Ok::<bool, Error>(self.graph().linked(a, (label.named()), b)),
            r == Ok::<bool, Error>(true) ==> self.graph().edges().count((a.number(), (label.named()), b.number(), final(out)@)) > 0,
            r != Ok::<bool, Error>(true) ==> final(out)@ == old(out)@,
    ))]
    pub fn edge_bytes<V>(
        self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.graph.edge_value_inner(a, label.label(), b, out)
    }

    /// Reads the value of an undirected edge between `a` and `b` into `out`, returning whether
    /// there is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.graph().inv(),
        ensures
            old(out)@.len() != self.graph().width_of((label.named())).size() ==> r == Err::<bool, Error>(Error::WrongWidth) && final(out)@ == old(out)@,
            old(out)@.len() == self.graph().width_of((label.named())).size() ==> r == Ok::<bool, Error>(self.graph().joins(a, (label.named()), b)),
            r == Ok::<bool, Error>(true) ==> self.graph().undirected().count((a.number(), (label.named()), b.number(), final(out)@)) > 0,
            r != Ok::<bool, Error>(true) ==> final(out)@ == old(out)@,
    ))]
    pub fn undirected_edge_bytes<V>(
        self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.graph
            .undirected_edge_value_inner(a, label.label(), b, out)
    }

    /// Where `v` is in its life: live, being deleted in steps, or deleted.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.graph().inv(),
        ensures
            r matches Ok(s) ==> v.number() < self.graph().nodes() && s == self.graph().state(v),
            r is Err ==> v.number() >= self.graph().nodes() && r == Err::<NodeState, Error>(Error::UnknownNode),
    ))]
    pub fn node_state(self, v: NodeId) -> Result<NodeState, Error> {
        self.graph.node_state(v)
    }

    /// The width of `property`'s values in bytes, 1 to 16, or `None` while it is not declared.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.graph().inv(),
        ensures
            r matches Some(w) ==> w as u32 == self.graph().column_width_of((property.named())) && w != 0,
            r is None ==> self.graph().column_width_of((property.named())) == 0,
    ))]
    pub fn column_width<V>(self, property: Property<V>) -> Option<u8> {
        self.graph.column_width(property.column())
    }

    /// The kind of `property`'s values: raw bytes unless a value of a type was written under it
    /// first or [`Graph::declare_property`] declared one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.graph().inv(),
        ensures
            r == if self.graph().column_width_of(property.named()) == 0 {
                ValueKind::RawBytes
            } else {
                self.graph().column_kind_of(property.named())
            },
    ))]
    #[must_use]
    pub fn column_kind<V>(self, property: Property<V>) -> ValueKind {
        match self.graph.column_shape(property.column()) {
            Some((_, kind)) => kind,
            None => ValueKind::RawBytes,
        }
    }

    /// The number of each property declared, ascending: for a caller that reads whatever a node
    /// has, without knowing under which properties. It reads up to the last one declared.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn columns(self) -> impl Iterator<Item = u16> + 'g {
        self.graph.declared_columns()
    }

    /// Fills `out` with `v`'s value of `property`, as bytes; whether it has one. `out` is
    /// unchanged when it has none.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::UndeclaredColumn`], or [`Error::WrongWidth`] when `out`
    /// is not as wide as the property.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.graph().inv(),
        ensures
            r matches Ok(has) ==> has == self.graph().value_of(v, (property.named())) is Some
                && (has ==> Some(final(out)@) == self.graph().value_of(v, (property.named()))),
            r matches Ok(has) ==> !has ==> final(out)@ == old(out)@,
            v.number() >= self.graph().nodes() ==> r == Err::<bool, Error>(Error::UnknownNode),
    ))]
    pub fn node_value<V>(
        self,
        v: NodeId,
        property: Property<V>,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.graph.node_value(v, property.column(), out)
    }

    /// Calls `f` with each node that has a value of `property`, and the value as bytes,
    /// ascending, after `after` (from the first node for `None`), until it breaks; returns the
    /// break value.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`].
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn visit_node_values<V, B>(
        self,
        property: Property<V>,
        after: Option<NodeId>,
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        self.graph.visit_node_values(property.column(), after, f)
    }

    /// As [`Self::visit_node_values`], for the values from `low` to `high`, both kept, compared
    /// byte by byte.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`], or [`Error::WrongWidth`] when a bound is not as wide as the
    /// property.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn visit_node_values_in<V, B>(
        self,
        property: Property<V>,
        after: Option<NodeId>,
        bounds: (&[u8], &[u8]),
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        self.graph
            .visit_node_values_in(property.column(), after, bounds, f)
    }

    /// Calls `f` with each node that has `label`, ascending, after `after` (from the first node
    /// for `None`), until it breaks; returns the break value. A node keeps its labels while it
    /// is being deleted and loses them once deleted.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn visit_nodes_with_label<B>(
        self,
        label: NodeLabel,
        after: Option<NodeId>,
        f: impl FnMut(NodeId) -> ControlFlow<B>,
    ) -> Option<B> {
        self.graph.visit_nodes_with_label(label, after, f)
    }

    /// `v`'s labels into `out`, cleared first, ascending, so that a loop of reads allocates
    /// once.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.graph().inv(),
        ensures
            r is Ok ==> v.number() < self.graph().nodes() && label_numbers(final(out)@) == self.graph().labels_of(v),
            r is Err ==> v.number() >= self.graph().nodes() && r == Err::<(), Error>(Error::UnknownNode),
    ))]
    pub fn node_labels_into(self, v: NodeId, out: &mut Vec<NodeLabel>) -> Result<(), Error> {
        self.graph.node_labels_into(v, out)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'g, M: Memory> LowLevelMut<'g, M> {
    /// Lends `graph` to write through its lower layer: values as bytes, batches, deleting in
    /// steps.
    #[must_use]
    pub const fn new(graph: &'g mut Graph<M>) -> Self {
        Self { graph }
    }

    /// Writes the counts of the edges and of the live nodes back to the memory, so that a graph
    /// opened from it knows them without walking every node. [`Graph::into_memory`] and
    /// [`Graph::save`] do so too; a graph kept in a memory it does not give back, such as a
    /// canister's stable memory, calls this before it stops (`pre_upgrade`). Without it the
    /// graph still opens right, and counts its edges once, at the first [`Graph::edge_count`].
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().inv(),
            final(self).graph().same_as(&old(self).graph()),
    ))]
    pub fn sync(&mut self) {
        self.graph.sync();
    }

    /// Counts the edges and the live nodes again by walking every node, and keeps the counts.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            final(self).graph().same_as(&old(self).graph()),
    ))]
    pub fn recount(&mut self) {
        self.graph.recount();
    }

    /// Declares that `label`'s edges carry values of `width` bytes (none until declared): raw
    /// bytes, unless the label's values are of that width already, whose kind it keeps.
    ///
    /// # Errors
    ///
    /// [`Error::LabelInUse`] when edges of `label` were added with another width,
    /// [`Error::OutOfMemory`] when the label table needs a page the memory cannot hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            final(self).graph().nodes() == old(self).graph().nodes(),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().edges() == old(self).graph().edges(),
            final(self).graph().undirected() == old(self).graph().undirected(),
            r is Ok ==> final(self).graph().width_of(label.named()) == width,
            r is Err ==> final(self).graph().width_of(label.named()) == old(self).graph().width_of(label.named()),
    ))]
    pub fn declare_width<V>(&mut self, label: EdgeLabel<V>, width: Width) -> Result<(), Error> {
        self.graph.declare_width(label.label(), width)
    }

    /// Declares that `label`'s edges carry values of `width` bytes and of `kind`, as
    /// [`Graph::declare_label`] does of a type: for a caller that knows a value's type only as
    /// it runs, such as one that applies writes sent to it.
    ///
    /// # Errors
    ///
    /// [`Graph::declare_label`]'s.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            forall|l: Label| l != label.named() ==> #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            final(self).graph().nodes() == old(self).graph().nodes(),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().edges() == old(self).graph().edges(),
            final(self).graph().undirected() == old(self).graph().undirected(),
    ))]
    pub fn declare_kind<V>(
        &mut self,
        label: EdgeLabel<V>,
        width: Width,
        kind: ValueKind,
    ) -> Result<(), Error> {
        self.graph.declare_shape(label.label(), (width, kind))
    }

    /// Adds an edge from `a` to `b` carrying `value`. The edges are as they were when it fails.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values,
    /// [`Error::UnknownNode`] when an end is not a node, and [`Graph::add_edge`]'s errors.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            final(self).graph().nodes() == old(self).graph().nodes(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            r is Ok ==> final(self).graph().edges() == old(self).graph().edges().insert((a.number(), (label.named()), b.number(), value@)),
            r is Err ==> final(self).graph().edges() == old(self).graph().edges(),
            final(self).graph().undirected() == old(self).graph().undirected(),
            value@.len() != old(self).graph().width_of((label.named())).size() ==> r == Err::<(), Error>(Error::WrongWidth),
            a.number() >= old(self).graph().nodes() || b.number() >= old(self).graph().nodes() ==> r is Err,
            final(self).graph().keeps_nodes(&old(self).graph()),
            old(self).graph().state(a) != NodeState::Live || old(self).graph().state(b) != NodeState::Live ==> r is Err,
    ))]
    pub fn add_edge_with<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<(), Error> {
        self.graph.add_edge_with(a, label.label(), b, value)
    }

    /// Adds an undirected edge between `a` and `b` carrying `value`, seen from each end (once
    /// when `a` is `b`). The edges are as they were when it fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            final(self).graph().nodes() == old(self).graph().nodes(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().edges() == old(self).graph().edges(),
            r is Ok ==> final(self).graph().undirected() == if a == b {
                old(self).graph().undirected().insert((a.number(), (label.named()), b.number(), value@))
            } else {
                old(self).graph().undirected().insert((a.number(), (label.named()), b.number(), value@)).insert((b.number(), (label.named()), a.number(), value@))
            },
            r is Err ==> final(self).graph().undirected() == old(self).graph().undirected(),
            value@.len() != old(self).graph().width_of((label.named())).size() ==> r == Err::<(), Error>(Error::WrongWidth),
            a.number() >= old(self).graph().nodes() || b.number() >= old(self).graph().nodes() ==> r is Err,
            final(self).graph().keeps_nodes(&old(self).graph()),
            old(self).graph().state(a) != NodeState::Live || old(self).graph().state(b) != NodeState::Live ==> r is Err,
    ))]
    pub fn add_undirected_edge_with<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<(), Error> {
        self.graph
            .add_undirected_edge_with(a, label.label(), b, value)
    }

    among! {
        /// Adds an edge from `a` to `b` carrying `value`, as [`Self::add_edge_with`] does, and
        /// appends the values of the edges of `label` from `a` to `b` there were before to
        /// `out`, returning how many: [`LowLevel::edges_between`] and the add in one step, which
        /// finds both ends once. `out` is as it was when it fails.
        ///
        /// # Errors
        ///
        /// As [`Self::add_edge_with`].
        add_edge_among by added;
        /// Adds an undirected edge between `a` and `b` carrying `value`, as
        /// [`Self::add_undirected_edge_with`] does, and appends the values of the undirected
        /// edges of `label` between them there were before to `out`, returning how many, as
        /// [`Self::add_edge_among`] does for a directed edge.
        ///
        /// # Errors
        ///
        /// As [`Self::add_edge_with`].
        add_undirected_edge_among by added_undirected;
    }

    /// Adds `edges` in order, each as [`Self::add_edge_with`] adds one, or with a value of zeros
    /// when it has none. An edge that fails leaves the edges before it added and none after it.
    ///
    /// A large batch, about two edges for each node or a quarter of that in a graph larger than
    /// the cache, or one of edges that share an end, is sorted first and merged into each node's
    /// edges at once: up to three times as fast as adding them one at a time. Sorting takes up to
    /// 64 bytes of heap for each edge while it lasts.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`], for the edge at the error's index.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            final(self).graph().nodes() == old(self).graph().nodes(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            match r {
                Ok(()) => final(self).graph().edges() == old(self).graph().edges().add(old(self).graph().added(edges@))
                    && final(self).graph().undirected() == old(self).graph().undirected().add(old(self).graph().added_undirected(edges@)),
                Err(e) => e.spec_index() < edges@.len()
                    && final(self).graph().edges() == old(self).graph().edges().add(old(self).graph().added(edges@.take(e.spec_index() as int)))
                    && final(self).graph().undirected() == old(self).graph().undirected().add(old(self).graph().added_undirected(edges@.take(e.spec_index() as int))),
            },
    ))]
    pub fn add_edges(&mut self, edges: &[Edge<'_>]) -> Result<(), BatchError> {
        self.graph.add_edges(edges)
    }

    /// Adds `edges` all at once, as [`Self::add_edges`] would, into nodes that have no edges of
    /// their labels and directions yet: each node's edges of a label are written at once,
    /// sorted, rather than edge by edge. Nothing changes when it fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edges`], for the edge at the error's index, and [`Error::NotEmpty`] when a
    /// node already has edges of an edge's label in its direction. An error of the load as a
    /// whole, such as the memory failing to grow, has the index `edges.len()`.
    /// [`Error::TooManyEdges`], at index `u32::MAX`, when there are that many edges or more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            final(self).graph().nodes() == old(self).graph().nodes(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            match r {
                Ok(()) => final(self).graph().edges() == old(self).graph().edges().add(old(self).graph().added(edges@))
                    && final(self).graph().undirected() == old(self).graph().undirected().add(old(self).graph().added_undirected(edges@)),
                Err(e) => e.spec_index() <= edges@.len()
                    && final(self).graph().edges() == old(self).graph().edges() && final(self).graph().undirected() == old(self).graph().undirected(),
            },
    ))]
    pub fn bulk_load(&mut self, edges: &[Edge<'_>]) -> Result<(), BatchError> {
        self.graph.bulk_load(edges)
    }

    /// Sets the value of an edge from `a` to `b`, at both ends, returning whether there is
    /// such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            value@.len() != old(self).graph().width_of((label.named())).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).graph().width_of((label.named())).size() ==> r == Ok::<bool, Error>(old(self).graph().linked(a, (label.named()), b)),
            r == Ok::<bool, Error>(true) ==> exists|v: Seq<u8>| #[trigger] old(self).graph().edges().count((a.number(), (label.named()), b.number(), v)) > 0
                && final(self).graph().edges() == old(self).graph().edges().remove((a.number(), (label.named()), b.number(), v))
                    .insert((a.number(), (label.named()), b.number(), value@)),
            r != Ok::<bool, Error>(true) ==> final(self).graph().edges() == old(self).graph().edges(),
            final(self).graph().undirected() == old(self).graph().undirected(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().nodes() == old(self).graph().nodes(),
    ))]
    pub fn set_edge_bytes<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<bool, Error> {
        self.graph.set_edge_value_inner(a, label.label(), b, value)
    }

    /// Sets the value of an undirected edge between `a` and `b`, at both of its ends, returning
    /// whether there is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            value@.len() != old(self).graph().width_of((label.named())).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).graph().width_of((label.named())).size() ==> r == Ok::<bool, Error>(old(self).graph().joins(a, (label.named()), b)),
            r == Ok::<bool, Error>(true) ==> exists|v: Seq<u8>| #[trigger] old(self).graph().undirected().count((a.number(), (label.named()), b.number(), v)) > 0
                && final(self).graph().undirected() == if a == b {
                    old(self).graph().undirected().remove((a.number(), (label.named()), b.number(), v)).insert((a.number(), (label.named()), b.number(), value@))
                } else {
                    old(self).graph().undirected().remove((a.number(), (label.named()), b.number(), v)).insert((a.number(), (label.named()), b.number(), value@))
                        .remove((b.number(), (label.named()), a.number(), v)).insert((b.number(), (label.named()), a.number(), value@))
                },
            r != Ok::<bool, Error>(true) ==> final(self).graph().undirected() == old(self).graph().undirected(),
            final(self).graph().edges() == old(self).graph().edges(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().nodes() == old(self).graph().nodes(),
    ))]
    pub fn set_undirected_edge_bytes<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<bool, Error> {
        self.graph
            .set_undirected_edge_value_inner(a, label.label(), b, value)
    }

    /// Removes one edge from `a` to `b` carrying `value`, at both ends, returning whether there
    /// was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            value@.len() != old(self).graph().width_of((label.named())).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).graph().width_of((label.named())).size()
                ==> r == Ok::<bool, Error>(old(self).graph().edges().count((a.number(), (label.named()), b.number(), value@)) > 0),
            r == Ok::<bool, Error>(true) ==> final(self).graph().edges() == old(self).graph().edges().remove((a.number(), (label.named()), b.number(), value@)),
            r != Ok::<bool, Error>(true) ==> final(self).graph().edges() == old(self).graph().edges(),
            final(self).graph().undirected() == old(self).graph().undirected(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().nodes() == old(self).graph().nodes(),
    ))]
    pub fn remove_edge_carrying<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<bool, Error> {
        self.graph.remove_edge_carrying(a, label.label(), b, value)
    }

    /// Removes one undirected edge between `a` and `b` carrying `value`, at both of its ends,
    /// returning whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            value@.len() != old(self).graph().width_of((label.named())).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).graph().width_of((label.named())).size()
                ==> r == Ok::<bool, Error>(old(self).graph().undirected().count((a.number(), (label.named()), b.number(), value@)) > 0),
            r == Ok::<bool, Error>(true) ==> final(self).graph().undirected() == if a == b {
                old(self).graph().undirected().remove((a.number(), (label.named()), b.number(), value@))
            } else {
                old(self).graph().undirected().remove((a.number(), (label.named()), b.number(), value@)).remove((b.number(), (label.named()), a.number(), value@))
            },
            r != Ok::<bool, Error>(true) ==> final(self).graph().undirected() == old(self).graph().undirected(),
            final(self).graph().edges() == old(self).graph().edges(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().nodes() == old(self).graph().nodes(),
    ))]
    pub fn remove_undirected_edge_carrying<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<bool, Error> {
        self.graph
            .remove_undirected_edge_carrying(a, label.label(), b, value)
    }

    /// Removes, for each of `values`, one edge from `a` to `b` carrying it, at both ends,
    /// returning how many there were. A value given twice removes two edges; one that no edge
    /// carries, none.
    ///
    /// As [`Self::remove_edge_carrying`] for each value, but the edges between the two are read
    /// once rather than once a value: of many parallel edges, many go at once in time that grows
    /// with their number, not its square.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when one of `values` is not as wide as `label`'s values; then no edge
    /// is removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            !all_wide(values@, old(self).graph().width_of(label.named()).size() as int)
                ==> r == Err::<u32, Error>(Error::WrongWidth) && final(self).graph().edges() == old(self).graph().edges(),
            all_wide(values@, old(self).graph().width_of(label.named()).size() as int) ==> r is Ok
                && r->Ok_0 + final(self).graph().edges().len() == old(self).graph().edges().len()
                && without_carrying(final(self).graph().edges(), old(self).graph().edges(), (a, label.named(), b), values_in(values@)),
            final(self).graph().undirected() == old(self).graph().undirected(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().nodes() == old(self).graph().nodes(),
    ))]
    pub fn remove_edges_carrying<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        values: &[&[u8]],
    ) -> Result<u32, Error> {
        self.graph
            .remove_edges_carrying_inner(a, label.label(), b, values)
    }

    /// Removes, for each of `values`, one undirected edge between `a` and `b` carrying it, at both
    /// of its ends, returning how many there were: [`Self::remove_edges_carrying`] for undirected
    /// edges.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when one of `values` is not as wide as `label`'s values; then no edge
    /// is removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            !all_wide(values@, old(self).graph().width_of(label.named()).size() as int)
                ==> r == Err::<u32, Error>(Error::WrongWidth) && final(self).graph().undirected() == old(self).graph().undirected(),
            all_wide(values@, old(self).graph().width_of(label.named()).size() as int) ==> r is Ok
                && (if a == b { 1int } else { 2 }) * r->Ok_0 + final(self).graph().undirected().len() == old(self).graph().undirected().len()
                && unjoined_carrying(final(self).graph().undirected(), old(self).graph().undirected(), (a, label.named(), b), values_in(values@)),
            final(self).graph().edges() == old(self).graph().edges(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().nodes() == old(self).graph().nodes(),
    ))]
    pub fn remove_undirected_edges_carrying<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        values: &[&[u8]],
    ) -> Result<u32, Error> {
        self.graph
            .remove_undirected_edges_carrying_inner(a, label.label(), b, values)
    }

    /// Sets the value of one edge from `a` to `b` carrying `values.0` to `values.1`, at both
    /// ends, returning whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when either value is not as wide as `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            values.0@.len() != old(self).graph().width_of((label.named())).size() || values.1@.len() != old(self).graph().width_of((label.named())).size()
                ==> r == Err::<bool, Error>(Error::WrongWidth),
            values.0@.len() == old(self).graph().width_of((label.named())).size() && values.1@.len() == old(self).graph().width_of((label.named())).size()
                ==> r == Ok::<bool, Error>(old(self).graph().edges().count((a.number(), (label.named()), b.number(), values.0@)) > 0),
            r == Ok::<bool, Error>(true) ==> final(self).graph().edges() == old(self).graph().edges().remove((a.number(), (label.named()), b.number(), values.0@))
                .insert((a.number(), (label.named()), b.number(), values.1@)),
            r != Ok::<bool, Error>(true) ==> final(self).graph().edges() == old(self).graph().edges(),
            final(self).graph().undirected() == old(self).graph().undirected(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().nodes() == old(self).graph().nodes(),
    ))]
    pub fn replace_edge_value<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        values: (&[u8], &[u8]),
    ) -> Result<bool, Error> {
        self.graph.replace_edge_value(a, label.label(), b, values)
    }

    /// Sets the value of one undirected edge between `a` and `b` carrying `values.0` to
    /// `values.1`, at both of its ends, returning whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when either value is not as wide as `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            values.0@.len() != old(self).graph().width_of((label.named())).size() || values.1@.len() != old(self).graph().width_of((label.named())).size()
                ==> r == Err::<bool, Error>(Error::WrongWidth),
            values.0@.len() == old(self).graph().width_of((label.named())).size() && values.1@.len() == old(self).graph().width_of((label.named())).size()
                ==> r == Ok::<bool, Error>(old(self).graph().undirected().count((a.number(), (label.named()), b.number(), values.0@)) > 0),
            r == Ok::<bool, Error>(true) ==> final(self).graph().undirected() == if a == b {
                old(self).graph().undirected().remove((a.number(), (label.named()), b.number(), values.0@)).insert((a.number(), (label.named()), b.number(), values.1@))
            } else {
                old(self).graph().undirected().remove((a.number(), (label.named()), b.number(), values.0@)).insert((a.number(), (label.named()), b.number(), values.1@))
                    .remove((b.number(), (label.named()), a.number(), values.0@)).insert((b.number(), (label.named()), a.number(), values.1@))
            },
            r != Ok::<bool, Error>(true) ==> final(self).graph().undirected() == old(self).graph().undirected(),
            final(self).graph().edges() == old(self).graph().edges(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().keeps_nodes(&old(self).graph()),
            final(self).graph().nodes() == old(self).graph().nodes(),
    ))]
    pub fn replace_undirected_edge_value<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        values: (&[u8], &[u8]),
    ) -> Result<bool, Error> {
        self.graph
            .replace_undirected_edge_value(a, label.label(), b, values)
    }

    /// Starts deleting `v` (DETACH DELETE): from now on it takes no new edges, and
    /// [`Self::delete_step`] removes its edges, then marks it deleted. Calling it again while it
    /// is deleting changes nothing. [`Graph::remove_node`] does both in one call.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            final(self).graph().nodes() == old(self).graph().nodes(),
            final(self).graph().edges() == old(self).graph().edges(),
            final(self).graph().undirected() == old(self).graph().undirected(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            forall|n: NodeId| n.number() < old(self).graph().nodes() && n.number() != v.number()
                ==> #[trigger] final(self).graph().state(n) == old(self).graph().state(n),
            r is Ok ==> v.number() < old(self).graph().nodes() && old(self).graph().state(v) != NodeState::Deleted
                && final(self).graph().state(v) == NodeState::Deleting,
            r is Err ==> final(self).graph().state(v) == old(self).graph().state(v),
            forall|n: NodeId| n.number() < old(self).graph().nodes() ==> #[trigger] final(self).graph().labels_of(n) == old(self).graph().labels_of(n),
            v.number() >= old(self).graph().nodes() ==> r == Err::<(), Error>(Error::UnknownNode),
            v.number() < old(self).graph().nodes() && old(self).graph().state(v) == NodeState::Deleted
                ==> r == Err::<(), Error>(Error::Deleted),
    ))]
    pub fn begin_delete(&mut self, v: NodeId) -> Result<(), Error> {
        self.graph.begin_delete(v)
    }

    /// Removes up to `budget` of a deleting node's edges, both halves of each. Between steps the
    /// graph is whole: every edge is at both ends or gone. When `v` has no edges left it is
    /// [`NodeState::Deleted`], without labels or property values, and the step is
    /// [`Progress::Done`], with any budget, 0 too.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::NotDeleting`] unless
    /// [`Self::begin_delete`] started deleting it. [`Error::Corrupt`] when a bucket that counts
    /// edges lists none, which only bytes the graph did not write (opened on trust) can bring
    /// about.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            forall|c: Column| #[trigger] final(self).graph().column_kind_of(c) == old(self).graph().column_kind_of(c),
            forall|c: Column| #[trigger] final(self).graph().column_width_of(c) == old(self).graph().column_width_of(c),
            final(self).graph().inv(),
            final(self).graph().nodes() == old(self).graph().nodes(),
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            forall|n: NodeId| n.number() < old(self).graph().nodes() && n.number() != v.number()
                ==> #[trigger] final(self).graph().state(n) == old(self).graph().state(n),
            final(self).graph().drained(&old(self).graph(), v),
            r is Ok ==> v.number() < old(self).graph().nodes() && old(self).graph().state(v) == NodeState::Deleting,
            r == Ok::<Progress, Error>(Progress::Done) ==> final(self).graph().state(v) == NodeState::Deleted
                && final(self).graph().labels_of(v).len() == 0 && final(self).graph().bare(v),
            r == Ok::<Progress, Error>(Progress::Done) ==> forall|c: Column| #[trigger] final(self).graph().value_of(v, c) is None,
            r != Ok::<Progress, Error>(Progress::Done) ==> final(self).graph().labels_of(v) == old(self).graph().labels_of(v),
            forall|n: NodeId| n.number() < old(self).graph().nodes() && n.number() != v.number()
                ==> #[trigger] final(self).graph().labels_of(n) == old(self).graph().labels_of(n),
            r == Ok::<Progress, Error>(Progress::Remaining) ==> final(self).graph().state(v) == NodeState::Deleting,
            r == Ok::<Progress, Error>(Progress::Remaining)
                ==> final(self).graph().held_halves() + budget <= old(self).graph().held_halves(),
            r is Err ==> final(self).graph().edges() == old(self).graph().edges() && final(self).graph().state(v) == old(self).graph().state(v),
            v.number() >= old(self).graph().nodes() ==> r == Err::<Progress, Error>(Error::UnknownNode),
            v.number() < old(self).graph().nodes() && old(self).graph().state(v) != NodeState::Deleting
                ==> r == Err::<Progress, Error>(Error::NotDeleting),
    ))]
    pub fn delete_step(&mut self, v: NodeId, budget: u32) -> Result<Progress, Error> {
        self.graph.delete_step(v, budget)
    }

    /// Declares `property` with values `width` bytes wide, 1 to 16 (none until declared), as raw
    /// bytes; declaring it again with the same width does nothing, and leaves its kind.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] for a width of 0 or past 16, [`Error::ColumnWidthConflict`] when it
    /// is declared with another width, [`Error::OutOfMemory`] when its page cannot be held.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            forall|c: Column| c != property.named() ==> #[trigger] final(self).graph().column_kind_of(c) == old(self).graph().column_kind_of(c),
            final(self).graph().inv(),
            final(self).graph().same_but_columns(&old(self).graph()),
            forall|c: Column, n: NodeId| #[trigger] final(self).graph().value_of(n, c) == old(self).graph().value_of(n, c),
            forall|c: Column| c != property.named() ==> #[trigger] final(self).graph().column_width_of(c) == old(self).graph().column_width_of(c),
            r is Ok ==> final(self).graph().column_width_of(property.named()) == width,
            r is Err ==> final(self).graph().column_width_of(property.named()) == old(self).graph().column_width_of(property.named()),
    ))]
    pub fn declare_column<V>(&mut self, property: Property<V>, width: u8) -> Result<(), Error> {
        self.graph.declare_column(property.column(), width)
    }

    /// Declares `property` with values `width` bytes wide and of `kind`, as
    /// [`Graph::declare_property`] does of a type: for a caller that knows a value's type only
    /// as it runs.
    ///
    /// # Errors
    ///
    /// [`Graph::declare_property`]'s.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            forall|c: Column| c != property.named() ==> #[trigger] final(self).graph().column_kind_of(c) == old(self).graph().column_kind_of(c),
            final(self).graph().inv(),
            final(self).graph().same_but_columns(&old(self).graph()),
            forall|c: Column, n: NodeId| #[trigger] final(self).graph().value_of(n, c) == old(self).graph().value_of(n, c),
            forall|c: Column| c != property.named() ==> #[trigger] final(self).graph().column_width_of(c) == old(self).graph().column_width_of(c),
            r is Ok ==> final(self).graph().column_width_of(property.named()) == width,
            r is Ok ==> kind == ValueKind::RawBytes || final(self).graph().column_kind_of(property.named()) == kind,
    ))]
    pub fn declare_column_kind<V>(
        &mut self,
        property: Property<V>,
        width: u8,
        kind: ValueKind,
    ) -> Result<(), Error> {
        self.graph
            .declare_column_shape(property.column(), (width, kind))
    }

    /// Gives `v` the value `value` of `property`, as bytes.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::Deleted`] when `v` is deleted, [`Error::UndeclaredColumn`], [`Error::WrongWidth`] when `value` is
    /// not as wide as the property, [`Error::OutOfMemory`], or [`Error::AddressSpaceExhausted`]
    /// when there is no room for it. Nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().inv(),
            final(self).graph().revalued(&old(self).graph(), v, (property.named())),
            r is Ok ==> final(self).graph().value_of(v, (property.named())) == Some(value@),
            r is Err ==> final(self).graph().value_of(v, (property.named())) == old(self).graph().value_of(v, (property.named())),
            r is Ok ==> old(self).graph().state(v) != NodeState::Deleted,
            v.number() >= old(self).graph().nodes() ==> r == Err::<(), Error>(Error::UnknownNode),
    ))]
    pub fn set_node_value<V>(
        &mut self,
        v: NodeId,
        property: Property<V>,
        value: &[u8],
    ) -> Result<(), Error> {
        self.graph.set_node_value(v, property.column(), value)
    }

    /// Takes away `v`'s value of `property`; whether it had one.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::UndeclaredColumn`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            final(self).graph().inv(),
            final(self).graph().revalued(&old(self).graph(), v, (property.named())),
            final(self).graph().value_of(v, (property.named())) is None || r is Err,
            r matches Ok(had) ==> had == old(self).graph().value_of(v, (property.named())) is Some,
            v.number() >= old(self).graph().nodes() ==> r == Err::<bool, Error>(Error::UnknownNode),
    ))]
    pub fn clear_node_value<V>(&mut self, v: NodeId, property: Property<V>) -> Result<bool, Error> {
        self.graph.clear_node_value(v, property.column())
    }

    /// Gives `v` exactly the labels in `labels`, in any order, repeats counted once.
    ///
    /// # Errors
    ///
    /// [`Graph::add_node_label`]'s errors. Nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).graph().inv(),
        ensures
            forall|l: Label| #[trigger] final(self).graph().width_of(l) == old(self).graph().width_of(l),
            final(self).graph().edges() == old(self).graph().edges() && final(self).graph().undirected() == old(self).graph().undirected(),
            final(self).graph().keeps_columns(&old(self).graph()),
            final(self).graph().inv(),
            final(self).graph().relabeled(&old(self).graph(), v),
            r is Ok ==> final(self).graph().labels_of(v).to_set() == label_numbers(labels@).to_set(),
            r is Err ==> final(self).graph().labels_of(v) == old(self).graph().labels_of(v),
            v.number() >= old(self).graph().nodes() ==> r == Err::<(), Error>(Error::UnknownNode),
            v.number() < old(self).graph().nodes() && old(self).graph().state(v) == NodeState::Deleted
                ==> r == Err::<(), Error>(Error::Deleted),
    ))]
    pub fn set_node_labels(&mut self, v: NodeId, labels: &[NodeLabel]) -> Result<(), Error> {
        self.graph.set_node_labels(v, labels)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Edge<'a> {
    /// An edge from `a` to `b`, with a value of zeros if `label` carries values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.source_of() == a,
            r.label_of() == label.named(),
            r.target_of() == b,
            r.value_of() is None,
            r.direction_of() == Direction::Outgoing,
    ))]
    #[must_use]
    pub const fn new<V>(a: NodeId, b: NodeId, label: EdgeLabel<V>) -> Self {
        Self::new_inner(a, label.label(), b)
    }

    /// An edge from `a` to `b` carrying `value`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.source_of() == a,
            r.label_of() == label.named(),
            r.target_of() == b,
            r.value_of() == Some(value@),
            r.direction_of() == Direction::Outgoing,
    ))]
    #[must_use]
    pub const fn with<V>(a: NodeId, b: NodeId, label: EdgeLabel<V>, value: &'a [u8]) -> Self {
        Self::with_inner(a, label.label(), b, value)
    }

    /// An undirected edge between `a` and `b`, with a value of zeros if `label` carries values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.source_of() == a,
            r.label_of() == label.named(),
            r.target_of() == b,
            r.value_of() is None,
            r.direction_of() == Direction::Undirected,
    ))]
    #[must_use]
    pub const fn undirected<V>(a: NodeId, b: NodeId, label: EdgeLabel<V>) -> Self {
        Self::undirected_inner(a, label.label(), b)
    }

    /// An undirected edge between `a` and `b` carrying `value`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.source_of() == a,
            r.label_of() == label.named(),
            r.target_of() == b,
            r.value_of() == Some(value@),
            r.direction_of() == Direction::Undirected,
    ))]
    #[must_use]
    pub const fn undirected_with<V>(
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &'a [u8],
    ) -> Self {
        Self::undirected_with_inner(a, label.label(), b, value)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> LabelEdges<'_, M> {
    /// The label of the edges.
    #[must_use]
    pub const fn label(&self) -> EdgeLabel {
        EdgeLabel::of(self.label_inner())
    }
}
