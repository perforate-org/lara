//! Building a large graph at once, and reading many nodes per call.
//!
//! `Graph::from_edges` sorts a whole edge list and writes each node's edges in one go, much
//! faster than adding them one by one. `LowLevel::neighbors_each` reads the neighbours of many
//! nodes in one call; on the heap it prefetches the next nodes while it reads the current ones,
//! so the waits on memory overlap. Here both build a graph and count, for every node, the nodes
//! two hops away.
//!
//! Run with `cargo run --release --example bulk`: the timings mean little in a debug build.

use std::time::Instant;

use lara_graph::low_level::LowLevel;
use lara_graph::neighbors::Neighbors;
use lara_graph::{BatchError, Direction, EdgeLabel, Graph, NodeId};

const LINKS: EdgeLabel = EdgeLabel::new(0);
const NODES: u32 = 100_000;
const EDGES: u32 = 1_000_000;
/// How many nodes `neighbors_each` reads per call.
const CHUNK: usize = 256;

fn main() -> Result<(), BatchError> {
    let edges = random_edges();

    let start = Instant::now();
    let graph = Graph::from_edges(edges.iter().copied())?;
    println!(
        "from_edges: {} edges among {} nodes in {:?}",
        graph.edge_count(),
        graph.node_count(),
        start.elapsed()
    );

    // Two hops from every node, one node per read.
    let start = Instant::now();
    let mut one_by_one = 0_usize;
    for a in nodes() {
        for b in &graph.neighbors(a, LINKS) {
            one_by_one += graph.neighbors(b, LINKS).len();
        }
    }
    println!(
        "2-hop paths, node by node: {one_by_one} in {:?}",
        start.elapsed()
    );

    // The same, reading the second hop's nodes in chunks.
    let start = Instant::now();
    let (mut out, mut ends) = (Neighbors::new(), Vec::new());
    let mut chunked = 0_usize;
    for a in nodes() {
        let first: Vec<NodeId> = graph.neighbors(a, LINKS).iter().collect();
        for chunk in first.chunks(CHUNK) {
            LowLevel::new(&graph).neighbors_each(
                chunk,
                LINKS,
                Direction::Outgoing,
                &mut out,
                &mut ends,
            );
            chunked += out.len();
        }
    }
    println!(
        "2-hop paths, {CHUNK} nodes a read: {chunked} in {:?}",
        start.elapsed()
    );
    assert_eq!(one_by_one, chunked);
    Ok(())
}

fn nodes() -> impl Iterator<Item = NodeId> {
    (0..NODES).map(NodeId::new)
}

/// `EDGES` edges between random nodes, the same on every run: a small xorshift generator.
fn random_edges() -> Vec<(NodeId, NodeId, EdgeLabel)> {
    let mut state = 0x2545_f491_4f6c_dd1d_u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        NodeId::new(u32::try_from(state % u64::from(NODES)).unwrap_or(0))
    };
    (0..EDGES).map(|_| (next(), next(), LINKS)).collect()
}
