//! `graph_builder` 0.4: `DirectedALGraph` keeps a locked `Vec` of targets per node and adds edges
//! through `&self`. Its node count is fixed when it is built, from the largest id in the edge
//! list, so the graph built one edge at a time starts from one placeholder self-loop on the last
//! node, with a label no read keeps. It removes no edges.

use crate::graphs::Workload;
use crate::measure::{Latencies, memory, rss_mib, timed};
use crate::reads::{self, Adjacency};
use graph_builder::prelude::*;

type Lists = DirectedALGraph<u32, (), u16>;

struct Read<'g>(&'g Lists);

impl Adjacency for Read<'_> {
    fn visit(&self, node: u32, mut f: impl FnMut(u32)) {
        for t in self.0.out_neighbors_with_values(node) {
            if t.value == 0 {
                f(t.target);
            }
        }
    }
}

fn fresh(nodes: u32) -> Lists {
    let last = nodes - 1;
    GraphBuilder::new()
        .csr_layout(CsrLayout::Unsorted)
        .edges_with_values([(last, last, u16::MAX)])
        .build()
}

pub fn ops(workload: &Workload) {
    let before = rss_mib();
    let graph = fresh(workload.nodes);
    timed("add edge (one by one)", workload.edges.len(), || {
        for e in &workload.edges {
            graph
                .add_edge_with_value(e.source, e.target, e.label)
                .expect("edge");
        }
    });
    memory(before, 0);
    reads::run(&Read(&graph), workload);
}

pub fn bulk(workload: &Workload) {
    let triples = workload.edges.iter().map(|e| (e.source, e.target, e.label));
    let graph: Lists = timed("bulk load", workload.edges.len(), || {
        GraphBuilder::new()
            .csr_layout(CsrLayout::Unsorted)
            .edges_with_values(triples)
            .build()
    });
    assert_eq!(graph.edge_count() as usize, workload.edges.len());
}

pub fn latency(workload: &Workload) {
    let mut latencies = Latencies::new(workload.edges.len());
    for _ in 0..Latencies::REPLAYS {
        let graph = fresh(workload.nodes);
        for (i, e) in workload.edges.iter().enumerate() {
            latencies.time(i, || {
                graph
                    .add_edge_with_value(e.source, e.target, e.label)
                    .expect("edge");
            });
        }
    }
    latencies.print("graph-builder");
}
