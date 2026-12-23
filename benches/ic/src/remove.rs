//! Removing a hub's edges one at a time or batched by pair, and refilling a hub that lost half
//! its edges.

use crate::{Bench, LABEL, directed, graph, nodes, seed_hub, seed_parallel};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::NodeId;
use lara_graph::low_level::Edge;
use lara_graph::low_level::LowLevelMut;

/// Removes the edge from `hub` to each of `targets`, one call each.
fn remove_each(g: &mut Bench, hub: NodeId, targets: &[NodeId]) {
    for &t in targets {
        black_box(g.remove_edge(hub, black_box(t), LABEL));
    }
}

#[bench(raw)]
fn hub_remove_edges_4096_loop() -> BenchResult {
    let mut g = graph();
    let (hub, leaves) = seed_hub(&mut g, 4096);
    bench_fn(|| remove_each(&mut g, hub, &leaves))
}

#[bench(raw)]
fn hub_remove_edges_parallel_4096_loop() -> BenchResult {
    let mut g = graph();
    let (hub, target) = seed_parallel(&mut g, 4096);
    let targets = vec![target; 4096];
    bench_fn(|| remove_each(&mut g, hub, &targets))
}

/// All 4096 parallel edges of one pair through one `remove_edges_between`.
#[bench(raw)]
fn hub_remove_edges_parallel_4096_between() -> BenchResult {
    let mut g = graph();
    let (hub, target) = seed_parallel(&mut g, 4096);
    bench_fn(|| black_box(g.remove_edges_between(hub, target, LABEL)))
}

/// 1024 single edges, a `remove_edges_between` each, among 64 nodes each joined to the same 64
/// others: arrays at both ends.
#[bench(raw)]
fn array_remove_edges_between_1024() -> BenchResult {
    let mut g = graph();
    let (sources, targets) = (nodes(&mut g, 64), nodes(&mut g, 64));
    for &a in &sources {
        for &b in &targets {
            directed(&mut g, a, b);
        }
    }
    bench_fn(|| {
        for &a in &sources {
            for &b in targets.iter().step_by(4) {
                black_box(g.remove_edges_between(a, black_box(b), LABEL));
            }
        }
    })
}

/// Removes every other edge of a hub of `degree` edges.
fn remove_half(degree: u32) -> BenchResult {
    let mut g = graph();
    let (hub, leaves) = seed_hub(&mut g, degree);
    let gone: Vec<NodeId> = leaves.into_iter().step_by(2).collect();
    bench_fn(|| remove_each(&mut g, hub, &gone))
}

#[bench(raw)]
fn hub_remove_half_4096() -> BenchResult {
    remove_half(4096)
}

#[bench(raw)]
fn hub_remove_half_65536() -> BenchResult {
    remove_half(65536)
}

/// Whose edges refill a hub that lost half its edges.
#[derive(Clone, Copy)]
enum Refill {
    /// Fresh leaves.
    Fresh,
    /// A second edge to each remaining leaf.
    Parallel,
}

/// A hub of `degree` edges with every other one removed, and the targets that refill it.
fn halved_hub(degree: u32, to: Refill) -> (Bench, NodeId, Vec<NodeId>) {
    let mut g = graph();
    let (hub, leaves) = seed_hub(&mut g, degree);
    for &leaf in leaves.iter().step_by(2) {
        black_box(g.remove_edge(hub, leaf, LABEL));
    }
    let targets: Vec<NodeId> = match to {
        Refill::Fresh => nodes(&mut g, degree / 2),
        Refill::Parallel => leaves.into_iter().skip(1).step_by(2).collect(),
    };
    (g, hub, targets)
}

/// Refills a halved hub one insert at a time.
fn refill_hub(degree: u32, to: Refill) -> BenchResult {
    let (mut g, hub, targets) = halved_hub(degree, to);
    bench_fn(|| {
        for &leaf in &targets {
            directed(&mut g, hub, black_box(leaf));
        }
    })
}

/// Refills a halved hub through one `add_edges`.
fn refill_hub_batched(degree: u32, to: Refill) -> BenchResult {
    let (mut g, hub, targets) = halved_hub(degree, to);
    let refill: Vec<Edge<'_>> = targets
        .iter()
        .map(|&leaf| Edge::new(hub, leaf, LABEL))
        .collect();
    bench_fn(|| {
        LowLevelMut::new(&mut g)
            .add_edges(&refill)
            .unwrap_or_else(|e| panic!("batch: {e:?}"));
    })
}

#[bench(raw)]
fn hub_refill_holes_1000() -> BenchResult {
    refill_hub(1000, Refill::Fresh)
}

#[bench(raw)]
fn hub_refill_holes_65536() -> BenchResult {
    refill_hub(65536, Refill::Fresh)
}

#[bench(raw)]
fn hub_refill_holes_parallel_65536() -> BenchResult {
    refill_hub(65536, Refill::Parallel)
}

#[bench(raw)]
fn hub_refill_holes_65536_batched() -> BenchResult {
    refill_hub_batched(65536, Refill::Fresh)
}

#[bench(raw)]
fn hub_refill_holes_parallel_65536_batched() -> BenchResult {
    refill_hub_batched(65536, Refill::Parallel)
}

/// Removes one edge from the middle of a hub: both halves, the hub's inside its sorted leaves.
#[bench(raw)]
fn hub_remove_one_65536() -> BenchResult {
    let mut g = graph();
    let (hub, leaves) = seed_hub(&mut g, 65536);
    let middle = leaves.get(30_000).copied().unwrap_or(hub);
    bench_fn(|| black_box(g.remove_edge(hub, middle, LABEL)))
}
