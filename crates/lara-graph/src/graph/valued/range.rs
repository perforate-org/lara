//! Reading a node's edges by a range of the other end: a bucket keeps its edges in ascending
//! order of the other end, so a range is read from its first node on and the read stops past its
//! last one.
//!
//! A thin layer over the verified ascending read, which starts at a node and hands out every edge
//! from it on, in order, until told to stop; this layer turns a range into that start and the
//! node to stop past.

use super::{EdgeLabel, Value, values_of};
use crate::edge::{Direction, Label, NodeId};
use crate::graph::Graph;
use crate::store::memory::Memory;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::{Bound, ControlFlow, RangeBounds};

/// The first and last node of `range`, both kept, or `None` when it holds no node.
fn ends(range: &impl RangeBounds<NodeId>) -> Option<(NodeId, NodeId)> {
    let first = match range.start_bound() {
        Bound::Included(v) => v.id(),
        Bound::Excluded(v) => v.id().checked_add(1)?,
        Bound::Unbounded => 0,
    };
    let last = match range.end_bound() {
        Bound::Included(v) => v.id(),
        Bound::Excluded(v) => v.id().checked_sub(1)?,
        Bound::Unbounded => u32::MAX,
    };
    (first <= last).then(|| (NodeId::new(first), NodeId::new(last)))
}

impl<M: Memory> Graph<M> {
    /// Calls `f` with each node in `range` at the other end of `a`'s edges of `label` in
    /// `direction`, and the edge's value as bytes, in ascending order of node, once for each
    /// edge: what [`Self::neighbors_in_range`], [`Self::edges_in_range`] and
    /// [`crate::low_level::LowLevel::neighbors_in_range_into`] share.
    pub(super) fn visit_in_range(
        &self,
        a: NodeId,
        label: Label,
        direction: Direction,
        range: &impl RangeBounds<NodeId>,
        mut f: impl FnMut(NodeId, &[u8]),
    ) {
        let Some((first, last)) = ends(range) else {
            return;
        };
        let _ = self.visit_ascending(a, label, direction, first, |other, bytes| {
            if other > last {
                return ControlFlow::Break(());
            }
            f(other, bytes);
            ControlFlow::Continue(())
        });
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
    #[must_use]
    pub fn neighbors_in_range<V>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        range: impl RangeBounds<NodeId>,
    ) -> Vec<NodeId> {
        let mut out = Vec::new();
        self.visit_in_range(a, label.label(), direction, &range, |other, _| {
            out.push(other);
        });
        out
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
        values_of(|f| self.visit_in_range(a, label.label(), direction, &range, f))
    }
}

#[cfg(test)]
mod tests {
    use super::ends;
    use crate::edge::NodeId;
    use core::ops::Bound;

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
