//! Reading each node's edges under every label on one direction: a visit per label that
//! `edge_labels` lists, or through one walk of the labels (`label_edges`). 1024 nodes with 8
//! labels of 4 out-edges each, or 1 label of 32.

use crate::{Bench, graph, nodes};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::low_level::LowLevel;
use lara_graph::{Direction, EdgeLabel, NodeId};

const NODES: u32 = 1024;
const EDGES_PER_NODE: u32 = 32;

/// 1024 nodes, each with `EDGES_PER_NODE` out-edges spread over `labels` labels.
fn build(labels: u16) -> (Bench, Vec<NodeId>) {
    let mut g = graph();
    let all = nodes(&mut g, NODES);
    for (i, &from) in all.iter().enumerate() {
        for k in 0..EDGES_PER_NODE {
            let at = (i + usize::try_from(k).unwrap_or(0) * 31 + 1) % all.len();
            let to = all.get(at).copied().unwrap_or(from);
            let label = EdgeLabel::new(u16::try_from(k % u32::from(labels)).unwrap_or(0));
            g.add_edge(from, to, label)
                .unwrap_or_else(|e| panic!("insert: {e}"));
        }
    }
    (g, all)
}

fn by_labels(labels: u16) -> BenchResult {
    let (g, all) = build(labels);
    bench_fn(|| {
        let mut count = 0u32;
        for &v in &all {
            for label in g.edge_labels(v, Direction::Outgoing) {
                LowLevel::new(&g).visit(v, label, Direction::Outgoing, |_| count += 1);
            }
        }
        black_box(count);
    })
}

/// The same reads through one walk of each node's labels.
fn by_walk(labels: u16) -> BenchResult {
    let (g, all) = build(labels);
    bench_fn(|| {
        let mut count = 0u32;
        let mut found = Vec::new();
        for &v in &all {
            LowLevel::new(&g).label_edges(v, Direction::Outgoing, &mut found);
            for edges in &found {
                edges.visit(|_| count += 1);
            }
        }
        black_box(count);
    })
}

#[bench(raw)]
fn all_labels_walk_8() -> BenchResult {
    by_walk(8)
}

#[bench(raw)]
fn all_labels_walk_1() -> BenchResult {
    by_walk(1)
}

#[bench(raw)]
fn all_labels_by_label_8() -> BenchResult {
    by_labels(8)
}

#[bench(raw)]
fn all_labels_by_label_1() -> BenchResult {
    by_labels(1)
}
