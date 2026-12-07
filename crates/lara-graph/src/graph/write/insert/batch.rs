//! [`Graph::add_edges`]: one path per kind of batch, each with the cache that suits it.

use super::held::Held;
use super::{insert_directed, insert_undirected};
use crate::error::BatchError;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::Halves;
use crate::input::{Edge, EdgeKind, Placement};
use crate::node::layout::Layout;
use alloc::vec::Vec;

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Adds every edge in `edges`, in order, placed as [`Self::add_edge`] places one. Each edge is all-or-none like [`Self::add_edge`],
    /// but the batch is not atomic: an error leaves the edges before it inserted.
    ///
    /// All endpoints are checked and every value length is validated before the first write.
    /// A hub bucket (one with a target index) that several directed edges go into has its header
    /// read and written once for the batch.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge`], for the edge that fails.
    pub fn add_edges(&mut self, edges: &[Edge<'_>]) -> Result<Vec<Halves>, BatchError> {
        add_edges_reusing_holes(self, edges)
    }

    /// [`Self::add_edges`], placing each half by `placement`.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge`], for the edge that fails.
    pub fn add_edges_with(
        &mut self,
        edges: &[Edge<'_>],
        placement: Placement,
    ) -> Result<Vec<Halves>, BatchError> {
        add_edges(self, edges, placement)
    }
}

/// [`Graph::add_edges`]: [`add_edges`] by the default placement.
fn add_edges_reusing_holes<S: GraphMemories, L: Layout>(
    graph: &mut Graph<S, L>,
    edges: &[Edge<'_>],
) -> Result<Vec<Halves>, BatchError> {
    add_edges(graph, edges, Placement::ReuseHoles)
}

/// [`Graph::add_edges`]: checks every edge, then takes the path that suits the batch.
fn add_edges<S: GraphMemories, L: Layout>(
    graph: &mut Graph<S, L>,
    edges: &[Edge<'_>],
    placement: Placement,
) -> Result<Vec<Halves>, BatchError> {
    for (index, edge) in edges.iter().enumerate() {
        graph
            .check(edge.from())
            .and_then(|()| graph.check(edge.to()))
            .and_then(|()| graph.value_schema(edge.label(), edge.bytes()))
            .map_err(|error| BatchError::unchanged(index, error))?;
    }
    add_each(graph, edges, placement)
}

/// Each edge as [`Graph::add_edge`] inserts it, a directed one by the short path first. The
/// short path reads each half's place afresh, so caching places between edges would only cost:
/// with caches, batches cost each edge up to a fifth more than `add_edge` did. The buckets with
/// a header that directed halves go into are [`Held`] instead, their headers read and written
/// once for the batch. An undirected half never goes into one: a held bucket is a directed one.
fn add_each<S: GraphMemories, L: Layout>(
    graph: &mut Graph<S, L>,
    edges: &[Edge<'_>],
    placement: Placement,
) -> Result<Vec<Halves>, BatchError> {
    let mut out = Vec::with_capacity(edges.len());
    let mut held = Held::default();
    let inserted = edges.iter().enumerate().try_for_each(|(index, edge)| {
        let halves = match edge.kind() {
            EdgeKind::Directed => insert_directed(graph, edge, placement, &mut held),
            EdgeKind::Undirected => insert_undirected(graph, edge, placement),
        };
        out.push(halves.map_err(|error| BatchError::after_prefix(index, error))?);
        Ok(())
    });
    graph.release_all(&mut held);
    inserted.map(|()| out)
}
