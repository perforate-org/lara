//! Reading a hub's bucket whole: collected, visited, ascending by target, resumed from a
//! target, and cut to a range of targets.

use crate::{LABEL, graph, seed_hub};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use core::ops::ControlFlow;
use lara_graph::low_level::{LowLevel, Order};
use lara_graph::{Direction, Neighbors};

/// 51 full scans of a hub's bucket, collected (ic-stable-lara `bench_l_s2_h_scn_d_1024`).
fn scan_hub(degree: u32) -> BenchResult {
    let mut g = graph();
    let (hub, _) = seed_hub(&mut g, degree);
    let mut out = Neighbors::new();
    bench_fn(|| {
        for _ in 0..51 {
            LowLevel::new(&g).neighbors_into(hub, LABEL, Direction::Outgoing, &mut out);
            black_box(out.len());
        }
    })
}

/// The same scans through the visitor, counting edges without collecting them.
fn visit_hub(degree: u32) -> BenchResult {
    let mut g = graph();
    let (hub, _) = seed_hub(&mut g, degree);
    bench_fn(|| {
        for _ in 0..51 {
            let mut count = 0u32;
            LowLevel::new(&g).visit(hub, LABEL, Direction::Outgoing, |_| count += 1);
            black_box(count);
        }
    })
}

/// The same scans in ascending target order, as Gleaph reads (edge ids rank parallel edges).
fn ascend_hub(degree: u32) -> BenchResult {
    let mut g = graph();
    let (hub, leaves) = seed_hub(&mut g, degree);
    let from = leaves.first().copied().unwrap_or(hub);
    bench_fn(|| {
        for _ in 0..51 {
            let mut count = 0u32;
            black_box(LowLevel::new(&g).visit_range(
                hub,
                LABEL,
                Direction::Outgoing,
                from..,
                Order::Ascending,
                |_, _| {
                    count += 1;
                    ControlFlow::<()>::Continue(())
                },
            ));
            black_box(count);
        }
    })
}

#[bench(raw)]
fn hub_visit_1024() -> BenchResult {
    visit_hub(1024)
}

#[bench(raw)]
fn hub_visit_65536() -> BenchResult {
    visit_hub(65536)
}

#[bench(raw)]
fn hub_scan_1024() -> BenchResult {
    scan_hub(1024)
}

#[bench(raw)]
fn hub_scan_65536() -> BenchResult {
    scan_hub(65536)
}

#[bench(raw)]
fn hub_ascending_1024() -> BenchResult {
    ascend_hub(1024)
}

#[bench(raw)]
fn hub_ascending_65536() -> BenchResult {
    ascend_hub(65536)
}

/// GQL `OFFSET 60000`-style paging over a hub of 65536 edges: the last 5536 edges, resumed from
/// the 60,001st target.
#[bench(raw)]
fn ascending_from_60000_of_hub_65536() -> BenchResult {
    let mut g = graph();
    let (hub, leaves) = seed_hub(&mut g, 65536);
    let from = leaves.get(60_000).copied().unwrap_or(hub);
    bench_fn(|| {
        let mut count = 0u32;
        black_box(LowLevel::new(&g).visit_range(
            hub,
            LABEL,
            Direction::Outgoing,
            from..,
            Order::Ascending,
            |_, _| {
                count += 1;
                ControlFlow::<()>::Continue(())
            },
        ));
        black_box(count)
    })
}

/// A range read of `count` edges of a hub of `degree`, from its target `first` on.
fn range_of_hub(degree: u32, first: usize, count: usize) -> BenchResult {
    let mut g = graph();
    let (hub, leaves) = seed_hub(&mut g, degree);
    let from = leaves.get(first).copied().unwrap_or(hub);
    let past = leaves.get(first + count).copied().unwrap_or(hub);
    let mut out = Vec::new();
    bench_fn(|| {
        LowLevel::new(&g).neighbors_in_range_into(
            hub,
            LABEL,
            Direction::Outgoing,
            from..past,
            &mut out,
        );
        black_box(out.len())
    })
}

/// A range read in a hub of 700,000 edges, past its first directory: the 8 edges to its
/// 600,001st target and on. The read comes down from the root to the leaf it begins in.
#[bench(raw)]
fn range_8_of_hub_700000() -> BenchResult {
    range_of_hub(700_000, 600_000, 8)
}

/// A range read in the middle of a hub of 65536 edges: the 1,024 edges to its 30,001st target
/// and on, out of a bucket the read starts in the middle of and stops in the middle of.
#[bench(raw)]
fn range_1024_of_hub_65536() -> BenchResult {
    range_of_hub(65536, 30_000, 1024)
}

/// A timeline's newest ten over a hub of 65536 edges: down from the top, stopping after ten.
#[bench(raw)]
fn descending_ten_of_hub_65536() -> BenchResult {
    let mut g = graph();
    let (hub, _) = seed_hub(&mut g, 65536);
    bench_fn(|| {
        let mut count = 0u32;
        black_box(LowLevel::new(&g).visit_range(
            hub,
            LABEL,
            Direction::Outgoing,
            ..,
            Order::Descending,
            |_, _| {
                count += 1;
                if count == 10 {
                    ControlFlow::Break(())
                } else {
                    ControlFlow::Continue(())
                }
            },
        ));
        black_box(count)
    })
}
