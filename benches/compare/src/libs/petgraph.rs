//! petgraph 0.8: `StableDiGraph` for inserts and removals (its edge indexes stay valid across
//! removals), `Graph::from_edges` for the bulk build. It has no edge labels: the label is the
//! edge's weight, and reads keep the edges whose weight is 0.

use crate::graphs::Workload;
use crate::measure::{Latencies, memory, rss_mib, timed};
use crate::reads::{self, Adjacency};
use petgraph::Direction::Outgoing;
use petgraph::graph::{DiGraph, EdgeIndex};
use petgraph::stable_graph::{NodeIndex, StableDiGraph};
use petgraph::visit::EdgeRef;

type Stable = StableDiGraph<(), u16, u32>;

struct Read<'g>(&'g Stable);

impl Adjacency for Read<'_> {
    #[expect(
        clippy::cast_possible_truncation,
        reason = "petgraph's u32 index widened to usize"
    )]
    fn visit(&self, node: u32, mut f: impl FnMut(u32)) {
        for e in self
            .0
            .edges_directed(NodeIndex::new(node as usize), Outgoing)
        {
            if *e.weight() == 0 {
                f(e.target().index() as u32);
            }
        }
    }
}

fn fresh(nodes: u32) -> Stable {
    let mut graph = Stable::with_capacity(0, 0);
    for _ in 0..nodes {
        graph.add_node(());
    }
    graph
}

pub fn ops(workload: &Workload) {
    let before = rss_mib();
    let mut graph = timed("add nodes", workload.nodes as usize, || {
        fresh(workload.nodes)
    });
    let edges: Vec<EdgeIndex<u32>> = timed("add edge (one by one)", workload.edges.len(), || {
        let add = |e: &crate::graphs::Edge| {
            graph.add_edge(
                NodeIndex::new(e.source as usize),
                NodeIndex::new(e.target as usize),
                e.label,
            )
        };
        workload.edges.iter().map(add).collect()
    });
    memory(before, edges.capacity() * size_of::<EdgeIndex<u32>>());
    reads::run(&Read(&graph), workload);
    timed("remove edge", workload.removals.len(), || {
        for &i in &workload.removals {
            graph.remove_edge(edges[i]).expect("edge");
        }
    });
}

pub fn bulk(workload: &Workload) {
    let triples: Vec<(u32, u32, u16)> = workload
        .edges
        .iter()
        .map(|e| (e.source, e.target, e.label))
        .collect();
    let graph = timed("bulk load", triples.len(), || {
        DiGraph::<(), u16, u32>::from_edges(triples.iter().copied())
    });
    assert_eq!(graph.edge_count(), triples.len());
}

pub fn latency(workload: &Workload) {
    let mut latencies = Latencies::new(workload.edges.len());
    for _ in 0..Latencies::REPLAYS {
        let mut graph = fresh(workload.nodes);
        for (i, e) in workload.edges.iter().enumerate() {
            let (a, b) = (
                NodeIndex::new(e.source as usize),
                NodeIndex::new(e.target as usize),
            );
            latencies.time(i, || {
                graph.add_edge(a, b, e.label);
            });
        }
    }
    latencies.print("petgraph");
}
