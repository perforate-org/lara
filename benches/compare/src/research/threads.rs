//! The reads over several threads that share the graph, no write running: lara's side of
//! `run_threads` in `../../../research/harness/threads.hpp`. Each figure is the least of
//! [`ROUNDS`] rounds, the thread counts taking turns within a round.

use super::{Carried, degrees, since, visit};
use lara_graph::Graph;
use std::ops::Range;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::time::Instant;

const ROUNDS: usize = 3;
/// How many nodes a thread takes at a time.
const CHUNK: usize = 1024;
const UNSEEN: u32 = u32::MAX;

/// Calls `work` over `0..len` in chunks that `threads` threads take in turn, each folding into a
/// state of its own, and returns the states.
fn share<S: Default + Send>(
    threads: usize,
    len: usize,
    work: impl Fn(&mut S, Range<usize>) + Sync,
) -> Vec<S> {
    let next = AtomicUsize::new(0);
    let one = || {
        let mut state = S::default();
        loop {
            let from = next.fetch_add(CHUNK, Ordering::Relaxed);
            if from >= len {
                return state;
            }
            work(&mut state, from..(from + CHUNK).min(len));
        }
    };
    std::thread::scope(|scope| {
        let others: Vec<_> = (1..threads).map(|_| scope.spawn(one)).collect();
        let mut states = vec![one()];
        states.extend(others.into_iter().map(|t| t.join().expect("a reader")));
        states
    })
}

/// The neighbours of every node of `probes`, summed.
fn hop<V: Carried>(graph: &Graph, threads: usize, probes: &[u32]) -> u64 {
    let sums = share(threads, probes.len(), |sum: &mut u64, range| {
        for &u in &probes[range] {
            visit::<V>(graph, u, |v| *sum = sum.wrapping_add(u64::from(v)));
        }
    });
    sums.into_iter().fold(0, u64::wrapping_add)
}

/// Breadth-first search from `source`, level by level; how many nodes it reaches.
fn bfs<V: Carried>(graph: &Graph, threads: usize, nodes: u32, source: u32) -> usize {
    let level: Vec<AtomicU32> = (0..nodes).map(|_| AtomicU32::new(UNSEEN)).collect();
    level[source as usize].store(0, Ordering::Relaxed);
    let (mut frontier, mut reached, mut depth) = (vec![source], 1, 0);
    while !frontier.is_empty() {
        depth += 1;
        let found = share(threads, frontier.len(), |found: &mut Vec<u32>, range| {
            for &u in &frontier[range] {
                visit::<V>(graph, u, |v| {
                    let at = &level[v as usize];
                    if at.load(Ordering::Relaxed) == UNSEEN
                        && at
                            .compare_exchange(UNSEEN, depth, Ordering::Relaxed, Ordering::Relaxed)
                            .is_ok()
                    {
                        found.push(v);
                    }
                });
            }
        });
        frontier = found.concat();
        reached += frontier.len();
    }
    reached
}

/// Ten pull iterations of `PageRank`; the ranks' sum.
#[expect(clippy::cast_precision_loss, reason = "a node count far below 2^52")]
fn pagerank<V: Carried>(graph: &Graph, threads: usize, degree: &[u32]) -> f64 {
    let n = degree.len();
    let mut rank = vec![1.0 / n as f64; n];
    for _ in 0..10 {
        let share_of: Vec<f64> = rank
            .iter()
            .zip(degree)
            .map(|(r, &d)| 0.85 * r / f64::from(d.max(1)))
            .collect();
        let parts = share(threads, n, |out: &mut Vec<(usize, Vec<f64>)>, range| {
            let from = range.start;
            let ranks = (0..).skip(from).take(range.len()).map(|u| {
                let mut sum = 0.15 / n as f64;
                visit::<V>(graph, u, |v| sum += share_of[v as usize]);
                sum
            });
            out.push((from, ranks.collect()));
        });
        for (from, ranks) in parts.into_iter().flatten() {
            rank[from..from + ranks.len()].copy_from_slice(&ranks);
        }
    }
    rank.iter().sum()
}

/// The time `read` takes, in seconds, kept in `least` if it is the least yet, and its result.
fn timed<T>(least: &mut f64, read: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let result = read();
    *least = least.min(since(start));
    result
}

/// The powers of two up to how many threads the machine runs at once.
fn counts() -> Vec<usize> {
    let most = std::thread::available_parallelism().map_or(1, usize::from);
    std::iter::successors(Some(1), |t| Some(t * 2))
        .take_while(|&t| t <= most)
        .collect()
}

#[expect(clippy::cast_precision_loss, reason = "counts far below 2^52")]
pub fn run<V: Carried>(graph: &Graph, nodes: u32, edges: usize, probes: &[u32]) {
    let (degree, _) = degrees::<V>(graph, nodes);
    let source = (0..nodes)
        .zip(&degree)
        .max_by_key(|&(u, &d)| (d, std::cmp::Reverse(u)))
        .map_or(0, |(u, _)| u);
    let counts = counts();
    let mut least = vec![[f64::INFINITY; 3]; counts.len()];
    for _ in 0..ROUNDS {
        for (&threads, [one, search, ranks]) in counts.iter().zip(&mut least) {
            let sum = timed(one, || hop::<V>(graph, threads, probes));
            let reached = timed(search, || bfs::<V>(graph, threads, nodes, source));
            let total = timed(ranks, || pagerank::<V>(graph, threads, &degree));
            eprintln!("{}: {threads} threads, {sum} {reached} {total:.6}", V::NAME);
        }
    }
    for (threads, [one, search, ranks]) in counts.iter().zip(least) {
        println!(
            "{{\"lib\":\"{}\",\"m\":{edges},\"threads\":{threads},\"hop1_ns\":{:.1},\
             \"bfs_ms\":{:.1},\"pr10_ms\":{:.1}}}",
            V::NAME,
            one / probes.len() as f64 * 1e9,
            search * 1e3,
            ranks * 1e3,
        );
    }
}
