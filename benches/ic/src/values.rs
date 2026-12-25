//! Edges with 8-byte values: growing a valued hub, scanning values with their edges, one node at
//! a time, and reading or overwriting one edge's value.

use crate::{Bench, LABEL, graph, node, nodes};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::low_level::{Edge, Width};
use lara_graph::low_level::{LowLevel, LowLevelMut};
use lara_graph::{Direction, NodeId};

/// Declares `LABEL`'s values 8 bytes wide.
fn declare_width(g: &mut Bench) {
    LowLevelMut::new(g)
        .declare_width(LABEL, Width::new(8).unwrap_or_else(|| panic!("width")))
        .unwrap_or_else(|e| panic!("width: {e}"));
}

/// Inserts `from -[LABEL]-> to` carrying `value`.
fn valued(g: &mut Bench, from: NodeId, to: NodeId, value: &[u8]) {
    LowLevelMut::new(g)
        .add_edge_with(from, to, LABEL, value)
        .unwrap_or_else(|e| panic!("insert: {e}"));
}

/// The value the seeds give the edge to `leaf`.
fn value_of(leaf: NodeId) -> [u8; 8] {
    u64::from(crate::number(leaf)).to_le_bytes()
}

/// A hub whose label carries 8-byte values, each edge given one; returns the hub and leaves.
fn seed_valued_hub(g: &mut Bench, degree: u32) -> (NodeId, Vec<NodeId>) {
    declare_width(g);
    let hub = node(g);
    let leaves = nodes(g, degree);
    for &leaf in &leaves {
        valued(g, hub, leaf, &value_of(leaf));
    }
    (hub, leaves)
}

/// 1024 sources, each with one valued out-edge.
fn one_valued_edge_per_source() -> (Bench, Vec<NodeId>) {
    let mut g = graph();
    declare_width(&mut g);
    let sources: Vec<NodeId> = (0..1024)
        .map(|i| {
            let source = node(&mut g);
            let target = node(&mut g);
            let value = [u8::try_from(i % 251).unwrap_or_else(|_| panic!("byte")); 8];
            valued(&mut g, source, target, &value);
            source
        })
        .collect();
    (g, sources)
}

/// Growing a hub to 4096 edges with 8-byte values: both halves of each.
#[bench(raw)]
fn hub_insert_valued_4096() -> BenchResult {
    let mut g = graph();
    declare_width(&mut g);
    let hub = node(&mut g);
    let leaves = nodes(&mut g, 4096);
    bench_fn(|| {
        for &leaf in &leaves {
            valued(&mut g, hub, black_box(leaf), &value_of(leaf));
        }
    })
}

/// 51 scans of a valued hub's edges with their values.
fn visit_values_hub(degree: u32) -> BenchResult {
    let mut g = graph();
    let (hub, _) = seed_valued_hub(&mut g, degree);
    bench_fn(|| {
        for _ in 0..51 {
            let mut sum = 0u64;
            LowLevel::new(&g).visit_values(hub, LABEL, Direction::Outgoing, |_, v| {
                sum = sum.wrapping_add(u64::from(v.first().copied().unwrap_or(0)));
            });
            black_box(sum);
        }
    })
}

#[bench(raw)]
fn hub_visit_with_values_1024() -> BenchResult {
    visit_values_hub(1024)
}

#[bench(raw)]
fn hub_visit_values_65536() -> BenchResult {
    visit_values_hub(65536)
}

/// 1024 sources, each with one valued out-edge, one node at a time.
#[bench(raw)]
fn visit_values_many_1024_loop() -> BenchResult {
    let (g, sources) = one_valued_edge_per_source();
    bench_fn(|| {
        let mut count = 0u32;
        for &source in &sources {
            LowLevel::new(&g).visit_values(source, LABEL, Direction::Outgoing, |_, _| count += 1);
        }
        black_box(count)
    })
}

/// Overwriting one edge's value in both halves, in a 4096-edge hub.
#[bench(raw)]
fn set_value_4096() -> BenchResult {
    let mut g = graph();
    let (hub, leaves) = seed_valued_hub(&mut g, 4096);
    let leaf = leaves.get(4000).copied().unwrap_or(hub);
    bench_fn(|| black_box(LowLevelMut::new(&mut g).set_edge_bytes(hub, leaf, LABEL, &[7; 8])))
}

/// A valued hub of 65536 edges and its first 1024 leaves.
fn first_leaves() -> (Bench, NodeId, Vec<NodeId>) {
    let mut g = graph();
    let (hub, mut leaves) = seed_valued_hub(&mut g, 65536);
    leaves.truncate(1024);
    (g, hub, leaves)
}

/// 1024 edge values in one hub bucket, one call each.
#[bench(raw)]
fn edge_value_1024_loop() -> BenchResult {
    let (g, hub, leaves) = first_leaves();
    bench_fn(|| {
        let mut value = [0u8; 8];
        let mut found = 0u64;
        for &leaf in &leaves {
            found += u64::from(
                LowLevel::new(&g)
                    .edge_bytes(hub, leaf, LABEL, &mut value)
                    .unwrap_or_else(|err| panic!("value: {err}")),
            );
        }
        black_box(found)
    })
}

/// 1024 edge values overwritten in one hub bucket, one call each.
#[bench(raw)]
fn set_edge_value_1024_loop() -> BenchResult {
    let (mut g, hub, leaves) = first_leaves();
    let value = [7u8; 8];
    bench_fn(|| {
        for &leaf in &leaves {
            black_box(
                LowLevelMut::new(&mut g)
                    .set_edge_bytes(hub, leaf, LABEL, &value)
                    .unwrap_or_else(|err| panic!("value: {err}")),
            );
        }
    })
}

/// Loads a hub of 65,536 valued edges in one bulk load.
#[bench(raw)]
fn bulk_valued_hub_65536() -> BenchResult {
    let mut g = graph();
    declare_width(&mut g);
    let hub = node(&mut g);
    let leaves = nodes(&mut g, 65536);
    let values: Vec<[u8; 8]> = leaves.iter().map(|&leaf| value_of(leaf)).collect();
    let edges: Vec<Edge<'_>> = leaves
        .iter()
        .zip(&values)
        .map(|(&leaf, value)| Edge::with(hub, leaf, LABEL, value))
        .collect();
    bench_fn(|| {
        LowLevelMut::new(&mut g)
            .bulk_load(&edges)
            .unwrap_or_else(|e| panic!("bulk: {e:?}"));
    })
}

/// Half of the 4096 parallel edges of one pair, every other one added, removed at once by the
/// values they carry.
#[bench(raw)]
fn valued_remove_edges_carrying_2048() -> BenchResult {
    let mut g = graph();
    declare_width(&mut g);
    let (a, b) = (node(&mut g), node(&mut g));
    let values: Vec<[u8; 8]> = (0..4096_u64).map(u64::to_le_bytes).collect();
    for value in &values {
        valued(&mut g, a, b, value);
    }
    let gone: Vec<&[u8]> = values.iter().step_by(2).map(|v| &v[..]).collect();
    bench_fn(|| black_box(LowLevelMut::new(&mut g).remove_edges_carrying(a, b, LABEL, &gone)))
}
