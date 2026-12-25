//! When sorting a batch of edges is worth it, and when looking ahead is: decided from their
//! number, the graph's size and what edges beside each other share, before anything is sorted,
//! since sorting only to add them one at a time would be lost.

use super::wide;
use crate::edge::Edge;
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::store::memory::{Memory, Prefetch};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The bytes of memory from which a batch looks ahead. A smaller graph is in the cache, where
/// looking ahead only costs its instructions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FAR: u64 = 8 << 20;

/// Edges at least that a batch sorts: sorting fewer saves little.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SORTED_FROM: usize = 64;

/// A batch sorts its edges from so many for each node on: from fewer, a bucket seldom takes
/// enough of them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PER_NODE: u64 = 2;

/// In a graph out of the cache one edge for so many nodes is enough: the popular nodes' buckets
/// are then waited for once, not once an edge.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PER_EDGE_FAR: u64 = 4;

/// Whether three of four of `edges` share their source or their target, and the label, with the
/// edge before: on one side they go to few buckets.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn gathered(edges: &[Edge<'_>]) -> bool {
    let mut shared: usize = 0;
    let mut i: usize = 1;
    // Bound: slice: `i` walks `edges`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            shared < i,
        decreases edges@.len() - i,
    ))]
    while i < edges.len() {
        let (Some(last), Some(next)) = (edges.get(i - 1), edges.get(i)) else {
            return false;
        };
        if last.label().id() == next.label().id()
            && (last.source().id() == next.source().id()
                || last.target().id() == next.target().id())
        {
            shared += 1;
        }
        i += 1;
    }
    shared >= edges.len() / 4 * 3
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Whether sorting `edges` and reading and writing each bucket once takes less than adding
    /// them one at a time: when there are many for the nodes there are, or most share an end and
    /// the label with the edge before.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(&self.store, &self.labels, self.heads@),
    ))]
    pub(super) fn sorts(&self, edges: &[Edge<'_>]) -> bool {
        if edges.len() < SORTED_FROM {
            return false;
        }
        let count = wide(edges.len());
        let nodes = self.store.node_count();
        let fewest = if self.far() {
            nodes / PER_EDGE_FAR
        } else {
            nodes.saturating_mul(PER_NODE)
        };
        count >= fewest || gathered(edges)
    }

    /// Whether the graph is too large for the cache, in a memory that takes hints: whether
    /// looking ahead pays. Where no memory takes hints all of this is compiled away.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(&self.store, &self.labels, self.heads@),
    ))]
    #[inline]
    pub(super) fn far(&self) -> bool {
        matches!(self.store.prefetch(0), Prefetch::Hinted) && self.store.backed_len() >= FAR
    }
}
