//! Node columns: 8-byte values (big-endian, close together, as timestamps are) written in id
//! order or scattered, overwritten in place, read one at a time, visited, and visited by a range
//! of values.

use crate::{Bench, graph, nodes};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use core::ops::ControlFlow;
use lara_graph::low_level::{LowLevel, LowLevelMut};
use lara_graph::{NodeId, Property};

const COLUMN: Property<[u8; 8]> = Property::new(0);

/// A graph of `n` nodes with an 8-byte column declared.
fn columned(n: u32) -> (Bench, Vec<NodeId>) {
    let mut g = graph();
    LowLevelMut::new(&mut g)
        .declare_column(COLUMN, 8)
        .unwrap_or_else(|e| panic!("declare: {e}"));
    let ids = nodes(&mut g, n);
    (g, ids)
}

/// Node `v`'s value: a timestamp-like number a few seconds after the one before.
fn stamp(v: NodeId) -> [u8; 8] {
    (1_700_000_000_000_000u64 + u64::from(crate::number(v)) * 3_000).to_be_bytes()
}

/// `ids` in a scattered order: a stride coprime to their count.
fn scattered(ids: &[NodeId]) -> Vec<NodeId> {
    let n = ids.len();
    (0..n)
        .map(|i| {
            ids.get(i * 769 % n)
                .copied()
                .unwrap_or_else(|| panic!("id"))
        })
        .collect()
}

fn set_all(g: &mut Bench, ids: &[NodeId]) {
    for &v in ids {
        LowLevelMut::new(g)
            .set_node_value(v, COLUMN, &stamp(v))
            .unwrap_or_else(|e| panic!("set: {e}"));
    }
}

/// A graph of `n` nodes whose column holds every node's stamp.
fn filled(n: u32) -> (Bench, Vec<NodeId>) {
    let (mut g, ids) = columned(n);
    set_all(&mut g, &ids);
    (g, ids)
}

/// 4096 values written in id order: each appended to its block.
#[bench(raw)]
fn column_set_in_order_4096() -> BenchResult {
    let (mut g, ids) = columned(4096);
    bench_fn(|| set_all(&mut g, &ids))
}

/// 4096 values written in a scattered order.
#[bench(raw)]
fn column_set_scattered_4096() -> BenchResult {
    let (mut g, ids) = columned(4096);
    let order = scattered(&ids);
    bench_fn(|| set_all(&mut g, &order))
}

/// 4096 values overwritten in a scattered order.
#[bench(raw)]
fn column_overwrite_4096() -> BenchResult {
    let (mut g, ids) = filled(4096);
    let order = scattered(&ids);
    bench_fn(|| {
        for &v in &order {
            let n = u64::from_be_bytes(stamp(v)) + 1;
            LowLevelMut::new(&mut g)
                .set_node_value(v, COLUMN, &n.to_be_bytes())
                .unwrap_or_else(|e| panic!("set: {e}"));
        }
    })
}

/// 4096 values taken away one at a time, in a scattered order.
#[bench(raw)]
fn column_clear_4096() -> BenchResult {
    let (mut g, ids) = filled(4096);
    let order = scattered(&ids);
    bench_fn(|| {
        for &v in &order {
            black_box(
                LowLevelMut::new(&mut g)
                    .clear_node_value(v, COLUMN)
                    .unwrap_or_else(|e| panic!("clear: {e}")),
            );
        }
    })
}

/// 4096 values read one at a time, in a scattered order.
#[bench(raw)]
fn column_read_4096() -> BenchResult {
    let (g, ids) = filled(4096);
    let order = scattered(&ids);
    bench_fn(|| {
        let mut out = [0u8; 8];
        for &v in &order {
            black_box(
                LowLevel::new(&g)
                    .node_value(v, COLUMN, &mut out)
                    .unwrap_or_else(|e| panic!("{e}")),
            );
        }
    })
}

/// 65,536 values visited in id order.
#[bench(raw)]
fn column_visit_65536() -> BenchResult {
    let (g, _) = filled(65_536);
    bench_fn(|| {
        let mut sum = 0u64;
        LowLevel::new(&g)
            .visit_node_values(COLUMN, None, |_, value| {
                sum = sum.wrapping_add(u64::from(value.first().copied().unwrap_or(0)));
                ControlFlow::<()>::Continue(())
            })
            .unwrap_or_else(|e| panic!("visit: {e}"));
        black_box(sum);
    })
}

/// The values of 655 of 65,536 nodes visited by their range: the blocks whose smallest and
/// largest value leave them out are skipped.
#[bench(raw)]
fn column_visit_range_65536() -> BenchResult {
    let (g, _) = filled(65_536);
    let low = stamp(NodeId::new(30_000));
    let high = stamp(NodeId::new(30_654));
    bench_fn(|| {
        let mut count = 0u32;
        LowLevel::new(&g)
            .visit_node_values_in(COLUMN, None, (&low, &high), |_, _| {
                count += 1;
                ControlFlow::<()>::Continue(())
            })
            .unwrap_or_else(|e| panic!("visit: {e}"));
        assert_eq!(black_box(count), 655);
    })
}

/// The values of 655 of 65,536 nodes visited by their range, where the values are in no order: no
/// block's smallest and largest leave it out, and each value is compared.
#[bench(raw)]
fn column_visit_range_scattered_65536() -> BenchResult {
    let (mut g, ids) = columned(65_536);
    for (&v, of) in ids.iter().zip(scattered(&ids)) {
        LowLevelMut::new(&mut g)
            .set_node_value(v, COLUMN, &stamp(of))
            .unwrap_or_else(|e| panic!("set: {e}"));
    }
    let low = stamp(NodeId::new(30_000));
    let high = stamp(NodeId::new(30_654));
    bench_fn(|| {
        let mut count = 0u32;
        LowLevel::new(&g)
            .visit_node_values_in(COLUMN, None, (&low, &high), |_, _| {
                count += 1;
                ControlFlow::<()>::Continue(())
            })
            .unwrap_or_else(|e| panic!("visit: {e}"));
        assert_eq!(black_box(count), 655);
    })
}

/// 1024 nodes without edges deleted, each with a value: deleting a node takes its values away.
#[bench(raw)]
fn column_delete_nodes_1024() -> BenchResult {
    let (mut g, ids) = filled(1024);
    bench_fn(|| {
        for &v in &ids {
            let mut low = LowLevelMut::new(&mut g);
            low.begin_delete(v).unwrap_or_else(|e| panic!("begin: {e}"));
            low.delete_step(v, 0)
                .unwrap_or_else(|e| panic!("step: {e}"));
        }
    })
}
