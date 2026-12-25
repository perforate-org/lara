//! Opening a graph again on its memory, as a canister's upgrade does: the cost every
//! `post_upgrade` pays before its first call.

use crate::{Bench, graph, nodes};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::low_level::LowLevelMut;
use lara_graph::low_level::Width;
use lara_graph::{EdgeLabel, Graph, Property};

/// A graph of 1024 nodes with `labels` given 8-byte values, opened again.
fn open_with_widths(labels: &[EdgeLabel]) -> BenchResult {
    let mut g: Bench = graph();
    nodes(&mut g, 1024);
    let width = Width::new(8).unwrap_or_else(|| panic!("width"));
    for &label in labels {
        LowLevelMut::new(&mut g)
            .declare_width(label, width)
            .unwrap_or_else(|e| panic!("width: {e}"));
    }
    let memory = g.into_memory();
    bench_fn(|| black_box(Graph::open(memory).unwrap_or_else(|e| panic!("open: {e}"))))
}

/// No label has a width.
#[bench(raw)]
fn open_1024() -> BenchResult {
    open_with_widths(&[])
}

/// One low label has a width.
#[bench(raw)]
fn open_width_low_label_1024() -> BenchResult {
    open_with_widths(&[EdgeLabel::new(2)])
}

/// A low and a high label have widths.
#[bench(raw)]
fn open_width_high_label_1024() -> BenchResult {
    open_with_widths(&[EdgeLabel::new(2), EdgeLabel::new(60_000)])
}

/// 262,144 nodes: opening reads the list of their pages, which the graph keeps in the heap.
#[bench(raw)]
fn open_262144() -> BenchResult {
    let mut g: Bench = graph();
    nodes(&mut g, 262_144);
    let memory = g.into_memory();
    bench_fn(|| black_box(Graph::open(memory).unwrap_or_else(|e| panic!("open: {e}"))))
}

/// 262,144 nodes, each with a value in one property: opening reads where the values are, which
/// the graph keeps in the heap.
#[bench(raw)]
fn open_column_262144() -> BenchResult {
    const COLUMN: Property<u64> = Property::new(0);
    let mut g: Bench = graph();
    for (i, v) in (0..).zip(nodes(&mut g, 262_144)) {
        g.set_property(v, COLUMN, i)
            .unwrap_or_else(|e| panic!("property: {e}"));
    }
    let memory = g.into_memory();
    bench_fn(|| black_box(Graph::open(memory).unwrap_or_else(|e| panic!("open: {e}"))))
}
