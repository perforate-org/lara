//! Clocks, memory and the lines a run prints. `table.py` reads these lines: a change to their
//! form changes it too.

use std::time::{Duration, Instant};

/// Bytes per MiB.
const MIB: f64 = 1_048_576.0;

/// The process's resident memory in MiB, from `/proc/self/statm` (Linux), or 0 where it cannot
/// be read.
pub fn rss_mib() -> f64 {
    let pages = std::fs::read_to_string("/proc/self/statm")
        .ok()
        .and_then(|s| s.split_whitespace().nth(1)?.parse::<u32>().ok())
        .unwrap_or(0);
    f64::from(pages) * 4096.0 / MIB
}

/// `bytes` in MiB.
#[expect(clippy::cast_precision_loss, reason = "a byte count far below 2^52")]
pub fn mib(bytes: usize) -> f64 {
    bytes as f64 / MIB
}

#[expect(
    clippy::cast_precision_loss,
    reason = "an operation count far below 2^52"
)]
fn per(duration: Duration, ops: usize) -> f64 {
    duration.as_secs_f64() * 1e9 / ops.max(1) as f64
}

/// Prints `name`'s time per operation, over `ops` operations: `name  <seconds> s  <ns> ns/op`.
pub fn report(name: &str, ops: usize, duration: Duration) {
    println!(
        "{name:<28} {:>10.3} s {:>10.1} ns/op",
        duration.as_secs_f64(),
        per(duration, ops)
    );
}

/// Runs `f` over `ops` operations and reports it as `name`.
pub fn timed<T>(name: &str, ops: usize, f: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let out = f();
    report(name, ops, start.elapsed());
    out
}

/// Prints the memory a graph took: the growth of the resident memory since `before`, less
/// `kept` bytes the run holds beside the graph (edge handles kept for removals, say).
pub fn memory(before: f64, kept: usize) {
    println!(
        "{:<28} {:>10.1} MiB",
        "memory",
        rss_mib() - before - mib(kept)
    );
}

/// Prints the count of something a read found, so that a run can be checked against another.
pub fn found(what: &str, count: u64) {
    println!("  ({what}: {count})");
}

/// Prints a 3-hop read's time per path found.
#[expect(clippy::cast_precision_loss, reason = "a path count far below 2^52")]
pub fn per_path(duration: Duration, paths: u64) {
    println!(
        "  (3-hop paths: {paths}, {:.2} ns/path)",
        duration.as_secs_f64() * 1e9 / paths.max(1) as f64
    );
}

/// Each insert's time in nanoseconds, the least of `REPLAYS` replays of the same inserts into a
/// fresh graph, so that a one-off stall of the machine does not count as the library's.
pub struct Latencies(Vec<u32>);

impl Latencies {
    pub const REPLAYS: usize = 3;

    pub fn new(inserts: usize) -> Self {
        Self(vec![u32::MAX; inserts])
    }

    /// Times `insert`, keeping the time if it is the least yet for the `i`-th insert.
    pub fn time(&mut self, i: usize, insert: impl FnOnce()) {
        let start = Instant::now();
        insert();
        let ns = u32::try_from(start.elapsed().as_nanos()).unwrap_or(u32::MAX);
        if let Some(best) = self.0.get_mut(i) {
            *best = (*best).min(ns);
        }
    }

    /// Prints the distribution: `LAT mean .. p50 .. p99 .. p99.9 .. p99.99 .. max ..`, in ns.
    #[expect(
        clippy::cast_precision_loss,
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "percentile ranks of a list far shorter than 2^52"
    )]
    pub fn print(self, library: &str) {
        let mut ns = self.0;
        ns.sort_unstable();
        let total: u64 = ns.iter().map(|&x| u64::from(x)).sum();
        let last = ns.len().saturating_sub(1);
        let at = |p: f64| ns.get((last as f64 * p) as usize).copied().unwrap_or(0);
        println!(
            "LAT {library:<14} mean {:>6.0} p50 {:>6} p90 {:>6} p99 {:>6} p99.9 {:>7} p99.99 {:>8} max {:>10}",
            total as f64 / ns.len().max(1) as f64,
            at(0.5),
            at(0.9),
            at(0.99),
            at(0.999),
            at(0.9999),
            at(1.0),
        );
    }
}
