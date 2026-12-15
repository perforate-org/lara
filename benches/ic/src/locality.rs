//! Locality across nodes and the parts of one node visit, over the two-hop graph of
//! [`crate::two_hop`].
//!
//! The `two_hop_*` benches traverse the same graph in three layouts. The others take one node
//! visit apart, each over the same 1024 satellites in stable memory: a raw read, then the node
//! record, a bucket held in the record, and a bucket of its own.

use crate::graph;
use crate::two_hop::{self, Layout};
use crate::{Bench, LABEL};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use ic_stable_structures::DefaultMemoryImpl;
use ic_stable_structures::memory_manager::{MemoryId, MemoryManager};
use lara_graph::low_level::LowLevel;
use lara_graph::memory::Memory;
use lara_graph::{Direction, EdgeLabel, NodeId};

/// Two hops from the hub, in `layout`.
fn two_hop(layout: Layout) -> BenchResult {
    let mut g = graph();
    let hub = two_hop::build(&mut g, layout);
    bench_fn(|| black_box(two_hop::visit(&g, hub)))
}

#[bench(raw)]
fn two_hop_ordered() -> BenchResult {
    two_hop(Layout::Ordered)
}

#[bench(raw)]
fn two_hop_shuffled() -> BenchResult {
    two_hop(Layout::Shuffled)
}

#[bench(raw)]
fn two_hop_scattered() -> BenchResult {
    two_hop(Layout::Scattered)
}

/// The two-hop graph in `layout` and its satellites.
fn satellites(layout: Layout) -> (Bench, Vec<NodeId>) {
    let mut g = graph();
    let hub = two_hop::build(&mut g, layout);
    let satellites = two_hop::satellites(&g, hub);
    (g, satellites)
}

/// Calls `f` on each satellite of the ordered two-hop graph in stable memory, inside the bench.
fn per_satellite<R>(f: impl Fn(&Bench, NodeId) -> R) -> BenchResult {
    let (g, satellites) = satellites(Layout::Ordered);
    bench_fn(|| {
        for &s in &satellites {
            black_box(f(&g, black_box(s)));
        }
    })
}

/// 1024 reads of 8 bytes from a virtual stable memory, `stride` bytes apart, over 4 buckets of
/// the memory manager (128 wasm pages each). A read in the bucket of the one before hits the
/// manager's cache of the last bucket; one in another bucket takes its slow path.
fn read_8_bytes(stride: u64) -> BenchResult {
    let manager = MemoryManager::init(DefaultMemoryImpl::default());
    let mut memory = manager.get(MemoryId::new(0));
    Memory::grow(&mut memory, 4 * 128).unwrap_or_else(|e| panic!("grow: {e}"));
    let span = 4 * 128 * 65536;
    let mut buf = [0u8; 8];
    bench_fn(|| {
        for i in 0..1024u64 {
            Memory::read(&memory, black_box(i * stride % span), &mut buf);
            black_box(&buf);
        }
    })
}

/// Every read in the same bucket: 4096 bytes apart.
#[bench(raw)]
fn read_8_bytes_1024() -> BenchResult {
    read_8_bytes(4096)
}

/// Every read in another bucket than the one before: one bucket (8 MiB) and 4096 bytes apart.
#[bench(raw)]
fn read_8_bytes_1024_other_bucket() -> BenchResult {
    read_8_bytes(128 * 65536 + 4096)
}

/// Reads each satellite's node record.
#[bench(raw)]
fn node_state_1024() -> BenchResult {
    per_satellite(|g, s| {
        LowLevel::new(g)
            .node_state(s)
            .unwrap_or_else(|e| panic!("{e}"))
    })
}

/// Reads each satellite's record and its out bucket's count (no targets).
#[bench(raw)]
fn degree_1024() -> BenchResult {
    per_satellite(|g, s| g.degree(s, LABEL, Direction::Outgoing))
}

/// A label no satellite has edges under: lookups of it miss.
const ABSENT: EdgeLabel = EdgeLabel::new(9);

/// Asks each satellite for its degree under a label it has no bucket for.
#[bench(raw)]
fn degree_absent_label_1024() -> BenchResult {
    per_satellite(|g, s| g.degree(s, ABSENT, Direction::Outgoing))
}

/// Visits each satellite's in bucket: one edge, held in its record.
#[bench(raw)]
fn visit_inline_1024() -> BenchResult {
    per_satellite(|g, s| two_hop::visit_one(g, s, Direction::Incoming))
}

/// Visits each satellite's out bucket: eight edges.
#[bench(raw)]
fn visit_run_1024() -> BenchResult {
    per_satellite(|g, s| two_hop::visit_one(g, s, Direction::Outgoing))
}

/// Reads the `direction` neighbours of every satellite in `layout` through one `neighbors_each`.
fn visit_many(layout: Layout, direction: Direction) -> BenchResult {
    let (g, satellites) = satellites(layout);
    bench_fn(|| black_box(two_hop::visit_many(&g, &satellites, direction)))
}

/// The out-bucket reads through one `neighbors_each`.
#[bench(raw)]
fn visit_run_1024_batched() -> BenchResult {
    visit_many(Layout::Ordered, Direction::Outgoing)
}

/// The in-bucket reads through one `neighbors_each`.
#[bench(raw)]
fn visit_inline_1024_batched() -> BenchResult {
    visit_many(Layout::Ordered, Direction::Incoming)
}

/// The out-bucket reads in the shuffled layout, where ids are dense but buckets are not.
#[bench(raw)]
fn visit_run_1024_batched_shuffled() -> BenchResult {
    visit_many(Layout::Shuffled, Direction::Outgoing)
}

/// The out-bucket reads in the scattered layout, where consecutive ids do not share a line.
#[bench(raw)]
fn visit_run_1024_batched_scattered() -> BenchResult {
    visit_many(Layout::Scattered, Direction::Outgoing)
}

/// Each satellite's out labels.
#[bench(raw)]
fn labels_1024() -> BenchResult {
    per_satellite(|g, s| g.edge_labels(s, Direction::Outgoing).len())
}

/// Whether each satellite has out edges of the bench label.
#[bench(raw)]
fn has_edges_1024() -> BenchResult {
    per_satellite(|g, s| g.has_edges(s, LABEL, Direction::Outgoing))
}
