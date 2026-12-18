//! Reading a node's edges by a range of the other end: a bucket keeps its edges in ascending
//! order of the other end, so a range is read from its first node on and the read stops past its
//! last one.
//!
//! A thin layer over the verified ascending read, which hands out every edge from a first node to
//! a last one, in order, and stops past the last, and over the verified [`NodeId::ends`], which
//! turns a range into its first and last node. What the proofs take on trust is the range's own
//! [`RangeBounds`] impl: which bounds it names.

use super::{Decoded, EdgeLabel, Form, Value};
#[cfg(verus_keep_ghost)]
use crate::bucket::lemma_map_multiset;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::ascend::rising_within;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::sink::Seen;
use crate::bucket::read::sink::{Never, Until};
#[cfg(verus_keep_ghost)]
use crate::bucket::read::{numbers, ordered, targets};
use crate::edge::{Direction, Label, NodeId};
use crate::graph::Graph;
use crate::store::memory::Memory;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::{Bound, ControlFlow, RangeBounds};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::vec::into_iter_elts;

#[cfg(verus_keep_ghost)]
verus! {

/// The edges of `es` whose other end `ends` holds.
pub open spec fn within(es: Seq<(u32, Seq<u8>)>, ends: (Bound<NodeId>, Bound<NodeId>)) -> Seq<(u32, Seq<u8>)> {
    es.filter(|e: (u32, Seq<u8>)| NodeId::holds(ends, e.0))
}

/// The edges `p` keeps of `es` are each as often in them as in `es`.
proof fn lemma_filter_count(es: Seq<(u32, Seq<u8>)>, p: spec_fn((u32, Seq<u8>)) -> bool, e: (u32, Seq<u8>))
    ensures
        es.filter(p).to_multiset().count(e) == if p(e) { es.to_multiset().count(e) } else { 0 },
    decreases es.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    reveal_with_fuel(Seq::filter, 1);
    if es.len() > 0 {
        let rest = es.drop_last();
        lemma_filter_count(rest, p, e);
        assert(es =~= rest.push(es.last()));
    }
}

} // verus!

/// The bounds `range` names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bounds_of(range: &impl RangeBounds<NodeId>) -> (Bound<NodeId>, Bound<NodeId>) {
    (owned(range.start_bound()), owned(range.end_bound()))
}

/// `bound`, holding the node itself.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn owned(bound: Bound<&NodeId>) -> Bound<NodeId> {
    match bound {
        Bound::Included(n) => Bound::Included(*n),
        Bound::Excluded(n) => Bound::Excluded(*n),
        Bound::Unbounded => Bound::Unbounded,
    }
}

/// The other ends a read hands out, in turn.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Reached {
    found: Vec<NodeId>,
    /// Every edge taken.
    #[cfg(verus_keep_ghost)]
    taken: Ghost<Seq<(u32, Seq<u8>)>>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl View for Reached {
    type V = Seq<(u32, Seq<u8>)>;

    closed spec fn view(&self) -> Seq<(u32, Seq<u8>)> {
        self.taken@
    }
}

impl Seen for Reached {
    /// The nodes found are the other ends of the edges taken.
    closed spec fn ok(&self) -> bool {
        numbers(self.found@) == targets(self.taken@)
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Reached {
    /// A sink that took nothing, keeping the nodes in `found`, cleared first.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.ok(),
            r@.len() == 0,
    ))]
    fn new(mut found: Vec<NodeId>) -> Self {
        found.clear();
        #[cfg(verus_keep_ghost_body)]
        proof_with! {taken: Ghost(Seq::empty())}
        let r = Self {
            found,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            taken: erased!(Ghost),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(numbers(r.found@) =~= targets(r.taken@));
        }
        r
    }

    /// The nodes found, in the order taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.ok(),
        ensures
            numbers(r@) == targets(self@),
    ))]
    fn nodes(self) -> Vec<NodeId> {
        self.found
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Until<Never> for Reached {
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the value is the proof's")
    )]
    #[inline]
    fn meet(&mut self, other: NodeId, value: &[u8]) -> ControlFlow<Never> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        self.found.push(other);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.taken@ = before.taken@.push((other.number(), value@));
            assert(self.found@ =~= before.found@.push(other));
            assert(numbers(self.found@) =~= numbers(before.found@).push(other.number()));
            assert(targets(self.taken@) =~= targets(before.taken@).push(other.number()));
        }
        ControlFlow::Continue(())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Hands `sink` each node that `ends` holds at the other end of `a`'s edges of `label` in
    /// `direction`, and the edge's value, in ascending order of node, once for each edge, until
    /// it says to stop; returns why it stopped, if it did, and the sink.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            sink.ok(),
            sink@.len() == 0,
        ensures
            r.1.ok(),
            ordered(targets(r.1@)),
            forall|i: int| 0 <= i < r.1@.len() ==> NodeId::holds(ends, #[trigger] r.1@[i].0),
            forall|i: int| 0 <= i < r.1@.len() ==> self.adjacent(a, label, direction).contains(#[trigger] r.1@[i]),
            r.0 is None ==> r.1@.to_multiset() == within(self.adjacent(a, label, direction), ends).to_multiset(),
    ))]
    fn within_into<B, S: Until<B>>(
        &self,
        a: NodeId,
        label: Label,
        direction: Direction,
        ends: (Bound<NodeId>, Bound<NodeId>),
        sink: S,
    ) -> (Option<B>, S) {
        let Some((first, last)) = NodeId::ends(ends) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                let es = self.adjacent(a, label, direction);
                let p = |e: (u32, Seq<u8>)| NodeId::holds(ends, e.0);
                assert forall|e: (u32, Seq<u8>)| #[trigger] within(es, ends).to_multiset().count(e) == 0 by {
                    lemma_filter_count(es, p, e);
                }
                assert(within(es, ends).to_multiset() =~= vstd::multiset::Multiset::empty());
                assert(sink@.to_multiset() =~= vstd::multiset::Multiset::empty());
                assert(targets(sink@) =~= Seq::<u32>::empty());
            }
            return (None, sink);
        };
        let r = self.visit_ascending_into(a, label, direction, (first, last), sink);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            let es = self.adjacent(a, label, direction);
            let log = r.1@;
            let span = (first.number() as int, last.number() as int);
            assert(rising_within(log, es, span, r.0 is Some));
            let p = |e: (u32, Seq<u8>)| NodeId::holds(ends, e.0);
            assert forall|i: int| 0 <= i < log.len() implies #[trigger] es.contains(log[i]) by {
                assert(log.to_multiset().count(log[i]) > 0);
            }
            if r.0 is None {
                assert forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) == within(es, ends).to_multiset().count(e) by {
                    lemma_filter_count(es, p, e);
                }
                assert(log.to_multiset() =~= within(es, ends).to_multiset());
            }
        }
        r
    }

    /// The nodes in `range` at the other end of `a`'s edges of `label` in `direction`, once for
    /// each edge, in ascending order: [`Self::sorted_neighbors`] cut to `range`.
    ///
    /// A node keeps the edges of one label and direction in ascending order of the other end, so
    /// the read starts at the first node of `range` and stops past its last: the edges below the
    /// range are passed over by the fences of a large node's leaves, not read, and those above it
    /// are not read at all, but for the rest of the last leaf read.
    ///
    /// ```
    /// use lara_graph::{Direction, EdgeLabel, Graph, NodeId};
    ///
    /// const FOLLOWS: EdgeLabel = EdgeLabel::new(0);
    ///
    /// let mut graph = Graph::new();
    /// let nodes = graph.add_nodes(10)?;
    /// let alice = nodes.start;
    /// for b in [9, 2, 5, 7, 5] {
    ///     graph.add_edge(alice, NodeId::from(b), FOLLOWS)?;
    /// }
    /// let some = graph.neighbors_in_range(
    ///     alice,
    ///     FOLLOWS,
    ///     Direction::Outgoing,
    ///     NodeId::from(3)..NodeId::from(8),
    /// );
    /// assert_eq!(some, [5, 5, 7].map(NodeId::from));
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            ordered(numbers(r@)),
            exists|ends: (Bound<NodeId>, Bound<NodeId>)| #[trigger] numbers(r@).to_multiset()
                == targets(within(self.adjacent(a, label.named(), direction), ends)).to_multiset(),
    ))]
    #[must_use]
    pub fn neighbors_in_range<V>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        range: impl RangeBounds<NodeId>,
    ) -> Vec<NodeId> {
        let mut out = Vec::new();
        self.neighbors_in_range_inner(a, label.label(), direction, &range, &mut out);
        out
    }

    /// [`Self::neighbors_in_range`] into `out`, whatever it held before.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            ordered(numbers(final(out)@)),
            exists|ends: (Bound<NodeId>, Bound<NodeId>)| #[trigger] numbers(final(out)@).to_multiset()
                == targets(within(self.adjacent(a, label, direction), ends)).to_multiset(),
    ))]
    pub(super) fn neighbors_in_range_inner(
        &self,
        a: NodeId,
        label: Label,
        direction: Direction,
        range: &impl RangeBounds<NodeId>,
        out: &mut Vec<NodeId>,
    ) {
        let ends = bounds_of(range);
        let mut found = Vec::new();
        core::mem::swap(out, &mut found);
        let (stopped, reached) = self.within_into(a, label, direction, ends, Reached::new(found));
        if let Some(never) = stopped {
            never.absurd();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let es = within(self.adjacent(a, label, direction), ends);
            lemma_map_multiset(reached@, es, |e: (u32, Seq<u8>)| e.0);
        }
        *out = reached.nodes();
    }

    /// The nodes in `range` at the other end of `a`'s edges of `label` in `direction`, each with
    /// its edge's value, in ascending order of node: [`Self::edges_directed`] cut to `range` and
    /// sorted, read as [`Self::neighbors_in_range`] reads. Nothing when `label`'s values were
    /// written as another type.
    ///
    /// ```
    /// use lara_graph::{Direction, EdgeLabel, Graph, NodeId};
    ///
    /// const ROAD: EdgeLabel<u32> = EdgeLabel::new(0);
    ///
    /// let mut graph = Graph::new();
    /// let nodes = graph.add_nodes(4)?;
    /// let town = nodes.start;
    /// for (b, km) in [(3, 40), (1, 12), (2, 25)] {
    ///     graph.add_edge_with_value(town, NodeId::from(b), ROAD, km)?;
    /// }
    /// let far: Vec<_> = graph
    ///     .edges_in_range(town, ROAD, Direction::Outgoing, NodeId::from(2)..)
    ///     .collect();
    /// assert_eq!(far, [(NodeId::from(2), 25), (NodeId::from(3), 40)]);
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            into_iter_elts(r).len() <= self.adjacent(a, label.named(), direction).len(),
            forall|i: int| 0 <= i < into_iter_elts(r).len()
                ==> #[trigger] targets(self.adjacent(a, label.named(), direction)).contains(into_iter_elts(r)[i].0.number()),
    ))]
    pub fn edges_in_range<V: Value>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        range: impl RangeBounds<NodeId>,
    ) -> vec::IntoIter<(NodeId, V)> {
        if !self.keeps(label) {
            return Vec::new().into_iter();
        }
        let ends = bounds_of(&range);
        let (stopped, found) =
            self.within_into(a, label.label(), direction, ends, Decoded::new(Form::Plain));
        if let Some(never) = stopped {
            never.absurd();
        }
        let r = found.into_iter();
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            let es = self.adjacent(a, label.named(), direction);
            let log = found@;
            es.lemma_filter_len(|e: (u32, Seq<u8>)| NodeId::holds(ends, e.0));
            assert(log.len() == log.to_multiset().len());
            assert(within(es, ends).len() == within(es, ends).to_multiset().len());
            assert forall|i: int| 0 <= i < into_iter_elts(r).len()
                implies #[trigger] targets(es).contains(into_iter_elts(r)[i].0.number()) by {
                let n = into_iter_elts(r)[i].0.number();
                assert(targets(log).contains(n));
                let j = choose|j: int| 0 <= j < targets(log).len() && targets(log)[j] == n;
                assert(es.contains(log[j]));
                let k = choose|k: int| 0 <= k < es.len() && es[k] == log[j];
                assert(targets(es)[k] == n);
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use crate::edge::NodeId;
    use core::ops::{Bound, RangeBounds};

    /// The ends of `range` as the reads take them.
    fn ends(range: &impl RangeBounds<NodeId>) -> Option<(NodeId, NodeId)> {
        NodeId::ends((range.start_bound().cloned(), range.end_bound().cloned()))
    }

    fn n(v: u32) -> NodeId {
        NodeId::new(v)
    }

    #[test]
    fn ends_keep_both_ends() {
        assert_eq!(ends(&(n(2)..n(5))), Some((n(2), n(4))));
        assert_eq!(ends(&(n(2)..=n(5))), Some((n(2), n(5))));
        assert_eq!(ends(&(..n(1))), Some((n(0), n(0))));
        assert_eq!(ends(&(n(7)..)), Some((n(7), n(u32::MAX))));
        assert_eq!(ends(&(..)), Some((n(0), n(u32::MAX))));
        assert_eq!(
            ends(&(Bound::Excluded(n(3)), Bound::Included(n(4)))),
            Some((n(4), n(4)))
        );
    }

    #[test]
    fn ends_of_empty_ranges() {
        assert_eq!(ends(&(n(5)..n(5))), None);
        assert_eq!(ends(&(..n(0))), None);
        assert_eq!(ends(&(n(6)..=n(5))), None);
        assert_eq!(
            ends(&(Bound::Excluded(n(u32::MAX)), Bound::Unbounded)),
            None
        );
    }
}
