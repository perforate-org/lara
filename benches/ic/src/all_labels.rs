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

/// Lists the labels of `listed` nodes, each with one out-edge of each of `labels` labels.
fn list_labels(labels: u16, listed: u32) -> BenchResult {
    let mut g = graph();
    let all = spread(&mut g, labels, listed);
    bench_fn(|| {
        for &v in &all {
            black_box(g.edge_labels(v, Direction::Outgoing));
        }
    })
}

/// `count` nodes, each with one out-edge of each of `labels` labels.
fn spread(g: &mut Bench, labels: u16, count: u32) -> Vec<NodeId> {
    let all = nodes(g, count);
    let others = nodes(g, NODES);
    for &from in &all {
        for (label, &to) in (0..labels).zip(others.iter().cycle()) {
            g.add_edge(from, to, EdgeLabel::new(label))
                .unwrap_or_else(|e| panic!("insert: {e}"));
        }
    }
    all
}

/// Deletes `gone` nodes, each with one out-edge of each of `labels` labels.
fn delete_spread(labels: u16, gone: u32) -> BenchResult {
    let mut g = graph();
    let all = spread(&mut g, labels, gone);
    bench_fn(|| {
        for &v in &all {
            g.remove_node(v).unwrap_or_else(|e| panic!("delete: {e}"));
        }
    })
}

#[bench(raw)]
fn edge_labels_4() -> BenchResult {
    list_labels(4, 256)
}

#[bench(raw)]
fn edge_labels_64() -> BenchResult {
    list_labels(64, 16)
}

#[bench(raw)]
fn edge_labels_1024() -> BenchResult {
    list_labels(1024, 1)
}

#[bench(raw)]
fn detach_labels_4() -> BenchResult {
    delete_spread(4, 256)
}

#[bench(raw)]
fn detach_labels_64() -> BenchResult {
    delete_spread(64, 16)
}

#[bench(raw)]
fn detach_labels_1024() -> BenchResult {
    delete_spread(1024, 1)
}

/// 128 nodes in pairs, each node with 3 out-edges of each of `labels` labels, and an edge from the
/// first to the second of each pair, the only one of its label at both.
fn pairs(labels: u16) -> (Bench, Vec<(NodeId, NodeId, EdgeLabel)>) {
    let mut g = graph();
    let ends = nodes(&mut g, 128);
    let others = nodes(&mut g, NODES);
    for &from in &ends {
        let spread = (0..labels).flat_map(|label| [EdgeLabel::new(2 * label); 3]);
        for (label, &to) in spread.zip(&others) {
            g.add_edge(from, to, label)
                .unwrap_or_else(|e| panic!("insert: {e}"));
        }
    }
    let between = (0..labels).step_by(7).cycle();
    let only = ends
        .as_chunks()
        .0
        .iter()
        .zip(between)
        .map(|(&[from, to], label)| (from, to, EdgeLabel::new(2 * label + 1)))
        .collect();
    (g, only)
}

fn add_all(g: &mut Bench, edges: &[(NodeId, NodeId, EdgeLabel)]) {
    for &(from, to, label) in edges {
        g.add_edge(from, to, label)
            .unwrap_or_else(|e| panic!("insert: {e}"));
    }
}

/// Adds the first edge of a label at 128 nodes of `labels` labels.
fn first_of_label(labels: u16) -> BenchResult {
    let (mut g, only) = pairs(labels);
    bench_fn(|| add_all(&mut g, &only))
}

/// Removes the last edge of a label at 128 nodes of `labels` labels more.
fn last_of_label(labels: u16) -> BenchResult {
    let (mut g, only) = pairs(labels);
    add_all(&mut g, &only);
    bench_fn(|| {
        for &(from, to, label) in &only {
            g.remove_edge(from, to, label);
        }
    })
}

#[bench(raw)]
fn first_of_label_8() -> BenchResult {
    first_of_label(8)
}

#[bench(raw)]
fn first_of_label_64() -> BenchResult {
    first_of_label(64)
}

#[bench(raw)]
fn last_of_label_8() -> BenchResult {
    last_of_label(8)
}

#[bench(raw)]
fn last_of_label_64() -> BenchResult {
    last_of_label(64)
}
