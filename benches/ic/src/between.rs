//! Edges between two given nodes (`contains_edge`, `edges_between`): the cost follows the
//! smaller end's bucket, searched in its sorted targets.

use crate::{Bench, LABEL, directed, graph, node, nodes};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::low_level::LowLevel;
use lara_graph::{Direction, NodeId};

/// 1024 nodes with 8 edges each to the next 8: every bucket small.
fn ring() -> (Bench, Vec<NodeId>) {
    let mut g = graph();
    let all = nodes(&mut g, 1024);
    for (i, &a) in all.iter().enumerate() {
        for k in 1..=8 {
            let b = all.get((i + k) % all.len()).copied().unwrap_or(a);
            directed(&mut g, a, b);
        }
    }
    (g, all)
}

/// 1024 lookups between each node of [`ring`] and the node `ahead` of it.
fn ring_lookups(ahead: usize) -> BenchResult {
    let (g, all) = ring();
    let pairs: Vec<(NodeId, NodeId)> = all
        .iter()
        .copied()
        .zip(all.iter().copied().cycle().skip(ahead))
        .collect();
    bench_fn(|| {
        for &(u, v) in &pairs {
            black_box(g.contains_edge(u, v, LABEL));
        }
    })
}

/// 1024 lookups of an edge that exists, between two small buckets.
#[bench(raw)]
fn contains_edge_small_1024() -> BenchResult {
    ring_lookups(4)
}

/// 1024 lookups of an edge that does not exist, between two small buckets that both exist.
#[bench(raw)]
fn contains_edge_absent_1024() -> BenchResult {
    ring_lookups(500)
}

/// From a hub of 1024 edges to each of its satellites.
#[bench(raw)]
fn contains_edge_hub_to_satellite_1024() -> BenchResult {
    let mut g = graph();
    let hub = node(&mut g);
    let satellites = nodes(&mut g, 1024);
    for &s in &satellites {
        directed(&mut g, hub, s);
    }
    bench_fn(|| {
        for &s in &satellites {
            black_box(g.contains_edge(hub, s, LABEL));
        }
    })
}

/// The edges from `u` to `v`, counted.
fn count_between(g: &Bench, u: NodeId, v: NodeId) -> usize {
    let mut values = Vec::new();
    LowLevel::new(g).edges_between(u, v, LABEL, Direction::Outgoing, &mut values)
}

/// All 256 parallel edges between two nodes with no others: both buckets arrays.
#[bench(raw)]
fn edges_between_parallel_256() -> BenchResult {
    let mut g = graph();
    let (from, to) = (node(&mut g), node(&mut g));
    for _ in 0..256 {
        directed(&mut g, from, to);
    }
    bench_fn(|| black_box(count_between(&g, from, to)))
}

/// All 1024 parallel edges from a hub of 65536 (to 64 targets in turn) to one target.
#[bench(raw)]
fn edges_between_parallel_65536() -> BenchResult {
    let mut g = graph();
    let hub = node(&mut g);
    let targets = nodes(&mut g, 64);
    for &t in targets.iter().cycle().take(65536) {
        directed(&mut g, hub, t);
    }
    let target = targets.last().copied().unwrap_or(hub);
    bench_fn(|| black_box(count_between(&g, hub, target)))
}

/// Between two hubs: 4096 edges out of one, 256 of them to a node that takes in 65536.
#[bench(raw)]
fn edges_between_hubs_4096() -> BenchResult {
    let mut g = graph();
    let (sender, sink) = (node(&mut g), node(&mut g));
    let others = nodes(&mut g, 4096);
    for (i, &o) in others.iter().enumerate() {
        directed(&mut g, sender, if i % 16 == 0 { sink } else { o });
    }
    for i in 0..65536 - 256 {
        let from = others.get(i % others.len()).copied().unwrap_or(sender);
        directed(&mut g, from, sink);
    }
    bench_fn(|| black_box(count_between(&g, sender, sink)))
}
