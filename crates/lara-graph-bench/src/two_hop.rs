//! A two-hop traversal from a hub, built in layouts that differ only in where the second hop's
//! data lands: the measure of locality across nodes.
//!
//! The hub has an edge to each of [`SATELLITES`] satellites; each satellite has [`FANOUT`] edges
//! of its own. The traversal visits the hub's neighbours, then each neighbour's.

use crate::{LABEL, Rng, directed, node};
use lara_graph::low_level::LowLevel;
use lara_graph::memory::Memory;
use lara_graph::{Direction, Graph, Neighbors, NodeId};

/// Satellites around the hub: the first hop.
pub(crate) const SATELLITES: u32 = 1024;
/// Edges of each satellite: the second hop.
pub(crate) const FANOUT: u32 = 8;
/// Nodes the scattered layout draws its satellites from.
const POOL: u32 = 65536;

/// Where the second hop's data lands relative to the order the traversal reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Layout {
    /// Satellites have consecutive ids, and their buckets are built in traversal order.
    Ordered,
    /// Satellites have consecutive ids, but their buckets are built in a shuffled order.
    Shuffled,
    /// Satellites are random ids among [`POOL`] nodes, built in a shuffled order.
    Scattered,
}

/// Builds the graph in `g` (empty) in `layout`; returns the hub.
pub(crate) fn build<M: Memory>(g: &mut Graph<M>, layout: Layout) -> NodeId {
    let mut rng = Rng(7);
    let hub = node(g);
    let pool = match layout {
        Layout::Ordered | Layout::Shuffled => SATELLITES,
        Layout::Scattered => POOL,
    };
    let mut satellites: Vec<NodeId> = (0..pool).map(|_| node(g)).collect();
    if layout == Layout::Scattered {
        rng.shuffle(&mut satellites);
    }
    satellites.truncate(usize::try_from(SATELLITES).unwrap_or(0));
    for &s in &satellites {
        directed(g, hub, s);
    }
    // The second hop's targets: fresh nodes, so only the satellites' out buckets are read.
    let targets: Vec<NodeId> = (0..FANOUT).map(|_| node(g)).collect();
    let mut build_order = satellites;
    if layout != Layout::Ordered {
        rng.shuffle(&mut build_order);
    }
    for &s in &build_order {
        for &t in &targets {
            directed(g, s, t);
        }
    }
    hub
}

/// Visits the hub's neighbours and each neighbour's; returns the second hop's edge count.
pub(crate) fn visit<M: Memory>(g: &Graph<M>, hub: NodeId) -> u64 {
    let mut seen = 0u64;
    LowLevel::new(g).visit(hub, LABEL, Direction::Outgoing, |s| {
        LowLevel::new(g).visit(s, LABEL, Direction::Outgoing, |_| seen += 1);
    });
    seen
}

/// The hub's neighbours: the satellites, in storage order.
pub(crate) fn satellites<M: Memory>(g: &Graph<M>, hub: NodeId) -> Vec<NodeId> {
    g.neighbors_directed(hub, LABEL, Direction::Outgoing)
        .iter()
        .collect()
}

/// Visits `v`'s edges in `direction`; returns how many it saw.
pub(crate) fn visit_one<M: Memory>(g: &Graph<M>, v: NodeId, direction: Direction) -> u64 {
    let mut seen = 0u64;
    LowLevel::new(g).visit(v, LABEL, direction, |_| seen += 1);
    seen
}

/// Reads the `direction` neighbours of every node in `nodes` in one call; returns the edge count.
pub(crate) fn visit_many<M: Memory>(g: &Graph<M>, nodes: &[NodeId], direction: Direction) -> u64 {
    let mut out = Neighbors::new();
    let mut ends = Vec::new();
    LowLevel::new(g).neighbors_each(nodes, LABEL, direction, &mut out, &mut ends);
    u64::try_from(out.len()).unwrap_or(u64::MAX)
}
