//! Deleting nodes and taking them into use again: a hub whole or in steps, a satellite of a hub,
//! and many of a hub's neighbours one by one.

use crate::{Bench, directed, graph, node, nodes, seed_hub, seed_parallel};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::NodeId;
use lara_graph::low_level::LowLevelMut;
use lara_graph::low_level::Progress;

/// Deletes `v`, removing its edges in steps of `step` until it is gone.
fn delete(g: &mut Bench, v: NodeId, step: u32) {
    LowLevelMut::new(g)
        .begin_delete(v)
        .unwrap_or_else(|e| panic!("delete: {e}"));
    while LowLevelMut::new(g)
        .delete_step(v, step)
        .unwrap_or_else(|e| panic!("step: {e}"))
        == Progress::Remaining
    {}
}

/// A hub with 1024 parallel edges to one target: every step re-enters the same opposite bucket.
#[bench(raw)]
fn detach_parallel_1024() -> BenchResult {
    let mut g = graph();
    let (hub, _) = seed_parallel(&mut g, 1024);
    bench_fn(|| delete(&mut g, hub, u32::MAX))
}

/// Deletes a hub of `degree` leaves in steps of `step` edges (ic-stable-lara
/// `bench_l_s2_det_hub_<degree>` and its stepped variant).
fn detach_hub(degree: u32, step: u32) -> BenchResult {
    let mut g = graph();
    let (hub, _) = seed_hub(&mut g, degree);
    bench_fn(|| delete(&mut g, hub, step))
}

#[bench(raw)]
fn detach_hub_1024() -> BenchResult {
    detach_hub(1024, u32::MAX)
}

#[bench(raw)]
fn detach_hub_4096() -> BenchResult {
    detach_hub(4096, u32::MAX)
}

#[bench(raw)]
fn detach_hub_4096_step_64() -> BenchResult {
    detach_hub(4096, 64)
}

#[bench(raw)]
fn detach_hub_65536() -> BenchResult {
    detach_hub(65536, u32::MAX)
}

/// Deletes a satellite whose one edge is the last into a hub of in-degree `degree`: its other
/// half is found in the hub's sorted in bucket (ic-stable-lara `bench_l_s2_det_sat_<degree>`).
fn detach_satellite(degree: u32) -> BenchResult {
    let mut g = graph();
    let hub = node(&mut g);
    for source in nodes(&mut g, degree) {
        directed(&mut g, source, hub);
    }
    let satellite = node(&mut g);
    directed(&mut g, satellite, hub);
    bench_fn(|| delete(&mut g, black_box(satellite), u32::MAX))
}

#[bench(raw)]
fn detach_satellite_1024() -> BenchResult {
    detach_satellite(1024)
}

#[bench(raw)]
fn detach_satellite_4096() -> BenchResult {
    detach_satellite(4096)
}

#[bench(raw)]
fn detach_satellite_65536() -> BenchResult {
    detach_satellite(65536)
}

/// Takes 1024 deleted nodes, each once with an edge, into use again.
#[bench(raw)]
fn reuse_node_1024() -> BenchResult {
    let mut g = graph();
    let gone = nodes(&mut g, 1024);
    for (&a, &b) in gone.iter().zip(gone.iter().skip(1)) {
        directed(&mut g, a, b);
    }
    for &v in &gone {
        delete(&mut g, v, u32::MAX);
    }
    bench_fn(|| {
        for &v in &gone {
            g.reuse_node(black_box(v))
                .unwrap_or_else(|e| panic!("reuse: {e}"));
        }
    })
}

/// Deletes `n` of a hub's `degree` in-neighbours, spread evenly, one by one.
fn delete_many(n: u32, degree: u32) -> BenchResult {
    let mut g = graph();
    let hub = node(&mut g);
    let sources = nodes(&mut g, degree);
    for &s in &sources {
        directed(&mut g, s, hub);
    }
    let step = usize::try_from(degree / n).unwrap_or(1);
    let gone: Vec<NodeId> = sources.iter().step_by(step).copied().collect();
    bench_fn(|| {
        for &d in &gone {
            delete(&mut g, d, u32::MAX);
        }
    })
}

#[bench(raw)]
fn detach_256_of_hub_4096() -> BenchResult {
    delete_many(256, 4096)
}

#[bench(raw)]
fn detach_1024_of_hub_65536() -> BenchResult {
    delete_many(1024, 65536)
}

#[bench(raw)]
fn detach_4096_of_hub_65536() -> BenchResult {
    delete_many(4096, 65536)
}
