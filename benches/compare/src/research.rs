//! lara's side of the comparison with research structures (`../research`): the same driver as
//! `../research/harness/bench.hpp`, over an undirected graph read from the edge file that
//! `gen.cpp` writes, printing one JSON line in the same form. The edges carry nothing, or a
//! 4-byte weight as several of those structures' edges do.

mod threads;

use crate::measure::rss_mib;
use lara_graph::low_level::LowLevel;
use lara_graph::{Direction, EdgeLabel, Error, Graph, Neighbors, NodeId};
use std::time::Instant;

const BOTH: Direction = Direction::Undirected;
/// Nodes per batched read in the second `PageRank`.
const BATCH: usize = 256;

/// What to measure once the graph is built.
#[derive(Clone, Copy)]
pub enum Measure {
    /// Everything, on one thread.
    Alone,
    /// The reads, over one thread and more.
    Threads,
}

/// What each edge carries.
pub trait Carried: Sized {
    const NAME: &'static str;
    const LABEL: EdgeLabel<Self> = EdgeLabel::new(0);
    fn add(graph: &mut Graph, a: NodeId, b: NodeId) -> Result<(), Error>;
}

impl Carried for () {
    const NAME: &'static str = "lara";
    fn add(graph: &mut Graph, a: NodeId, b: NodeId) -> Result<(), Error> {
        graph.add_undirected_edge(a, b, Self::LABEL)
    }
}

impl Carried for f32 {
    const NAME: &'static str = "lara (4-byte weights)";
    fn add(graph: &mut Graph, a: NodeId, b: NodeId) -> Result<(), Error> {
        graph.add_undirected_edge_with_value(a, b, Self::LABEL, 1.0)
    }
}

/// The edge file: `u32` node count, `u64` edge count, then each edge as two `u32`s, all little
/// endian.
fn load(path: &str) -> (u32, Vec<(u32, u32)>) {
    let bytes = std::fs::read(path).expect("edge file");
    let word = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4 bytes"));
    let nodes = word(0);
    let edges = (12..bytes.len())
        .step_by(8)
        .map(|at| (word(at), word(at + 4)))
        .collect();
    (nodes, edges)
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "a node's index is a u32 widened"
)]
fn number(node: NodeId) -> u32 {
    node.index() as u32
}

fn visit<V: Carried>(graph: &Graph, node: u32, mut f: impl FnMut(u32)) {
    LowLevel::new(graph).visit(NodeId::new(node), V::LABEL, BOTH, |x| f(number(x)));
}

/// The fraction `q` of the way through the sorted `samples`.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_precision_loss,
    reason = "a rank in a list far shorter than 2^52"
)]
fn quantile(samples: &[f64], q: f64) -> f64 {
    samples
        .get((samples.len() as f64 * q) as usize)
        .copied()
        .unwrap_or(0.0)
}

/// Seconds since `start`.
fn since(start: Instant) -> f64 {
    start.elapsed().as_secs_f64()
}

/// Inserts every edge, one at a time, timing one insert in 64 as bench.hpp does. Returns the
/// seconds it took and the sorted samples.
fn insert<V: Carried>(graph: &mut Graph, edges: &[(u32, u32)]) -> (f64, Vec<f64>) {
    let mut samples = Vec::with_capacity(edges.len() / 64 + 1);
    let start = Instant::now();
    for (i, &(u, v)) in edges.iter().enumerate() {
        let (a, b) = (NodeId::new(u), NodeId::new(v));
        let clock = (i % 64 == 0).then(Instant::now);
        V::add(graph, a, b).expect("edge");
        samples.extend(clock.map(since));
    }
    let seconds = since(start);
    samples.sort_by(f64::total_cmp);
    (seconds, samples)
}

/// A million random nodes, from an LCG of its own: C++'s mt19937 is not reproduced.
fn probes(nodes: u32) -> Vec<u32> {
    let mut x: u64 = 7;
    (0..1_000_000)
        .map(|_| {
            x = x
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            u32::try_from((x >> 33) % u64::from(nodes)).unwrap_or(0)
        })
        .collect()
}

/// Every node's degree, and the edges seen.
fn degrees<V: Carried>(graph: &Graph, nodes: u32) -> (Vec<u32>, u64) {
    let mut degree = vec![0u32; nodes as usize];
    for (u, d) in (0..nodes).zip(degree.iter_mut()) {
        visit::<V>(graph, u, |_| *d += 1);
    }
    let total = degree.iter().map(|&d| u64::from(d)).sum();
    (degree, total)
}

/// Breadth-first search from `source`; how many nodes it reaches.
fn bfs<V: Carried>(graph: &Graph, nodes: u32, source: u32) -> u64 {
    let mut seen = vec![false; nodes as usize];
    seen[source as usize] = true;
    let (mut frontier, mut next, mut reached) = (vec![source], Vec::new(), 1u64);
    while !frontier.is_empty() {
        next.clear();
        for &u in &frontier {
            visit::<V>(graph, u, |v| {
                if !std::mem::replace(&mut seen[v as usize], true) {
                    next.push(v);
                    reached += 1;
                }
            });
        }
        std::mem::swap(&mut frontier, &mut next);
    }
    reached
}

/// Ten push iterations of `PageRank`, each node's neighbours read by `read(rank, pushed)`.
#[expect(clippy::cast_precision_loss, reason = "a node count far below 2^52")]
fn pagerank(nodes: u32, mut read: impl FnMut(&[f64], &mut [f64])) {
    let n = nodes as usize;
    let mut rank = vec![1.0 / n as f64; n];
    let mut pushed = vec![0f64; n];
    for _ in 0..10 {
        pushed.fill(0.15 / n as f64);
        read(&rank, &mut pushed);
        std::mem::swap(&mut rank, &mut pushed);
    }
}

/// One step of `PageRank`, node by node.
fn push_by_node<V: Carried>(graph: &Graph, degree: &[u32], rank: &[f64], pushed: &mut [f64]) {
    for ((u, &d), &r) in (0..).zip(degree).zip(rank) {
        if d > 0 {
            let share = 0.85 * r / f64::from(d);
            visit::<V>(graph, u, |v| pushed[v as usize] += share);
        }
    }
}

/// One step of `PageRank`, reading `BATCH` nodes per call.
fn push_by_batch<V: Carried>(graph: &Graph, degree: &[u32], rank: &[f64], pushed: &mut [f64]) {
    let (mut out, mut ends) = (Neighbors::new(), Vec::new());
    let ids: Vec<NodeId> = (0..).take(degree.len()).map(NodeId::new).collect();
    for (c, chunk) in ids.chunks(BATCH).enumerate() {
        LowLevel::new(graph).neighbors_each(chunk, V::LABEL, BOTH, &mut out, &mut ends);
        let mut from = 0;
        for (k, &end) in ends.iter().enumerate() {
            let u = c * BATCH + k;
            let share = 0.85 * rank[u] / f64::from(degree[u].max(1));
            for v in out.iter().skip(from).take(end - from) {
                pushed[v.index()] += share;
            }
            from = end;
        }
    }
}

/// Removes one inserted edge in ten, one at a time, as bench.hpp does. Returns the seconds it
/// took, how many it removed and how many neighbours are left, both directions counted.
fn remove_tenth<V: Carried>(
    graph: &mut Graph,
    nodes: u32,
    edges: &[(u32, u32)],
) -> (f64, usize, u64) {
    let start = Instant::now();
    let removed = edges
        .iter()
        .step_by(10)
        .filter(|&&(u, v)| graph.remove_undirected_edge(NodeId::new(u), NodeId::new(v), V::LABEL))
        .count();
    let seconds = since(start);
    (seconds, removed, degrees::<V>(graph, nodes).1)
}

#[expect(clippy::cast_precision_loss, reason = "counts far below 2^52")]
pub fn run<V: Carried>(path: &str, measure: Measure) {
    let (nodes, edges) = load(path);
    let before = rss_mib();
    let mut graph = Graph::new();
    graph.add_nodes(nodes).expect("nodes");
    let (inserting, samples) = insert::<V>(&mut graph, &edges);
    let memory = rss_mib() - before;

    let probes = probes(nodes);
    if matches!(measure, Measure::Threads) {
        return threads::run::<V>(&graph, nodes, edges.len(), &probes);
    }
    let (mut check, start) = (0u64, Instant::now());
    for &u in &probes {
        visit::<V>(&graph, u, |v| check = check.wrapping_add(u64::from(v)));
    }
    let hop = since(start);
    let start = Instant::now();
    let (degree, total) = degrees::<V>(&graph, nodes);
    let scan = since(start);
    let source = (0..nodes)
        .zip(&degree)
        .max_by_key(|&(u, &d)| (d, std::cmp::Reverse(u)))
        .map_or(0, |(u, _)| u);
    let start = Instant::now();
    let reached = bfs::<V>(&graph, nodes, source);
    let search = since(start);
    let start = Instant::now();
    pagerank(nodes, |r, p| push_by_node::<V>(&graph, &degree, r, p));
    let by_node = since(start);
    let start = Instant::now();
    pagerank(nodes, |r, p| push_by_batch::<V>(&graph, &degree, r, p));
    let by_batch = since(start);
    let (removing, removed, left) = remove_tenth::<V>(&mut graph, nodes, &edges);

    let m = edges.len();
    println!(
        "{{\"lib\":\"{}\",\"m\":{m},\"insert_ns\":{:.1},\"p50_ns\":{:.0},\"p99_ns\":{:.0},\
         \"p9999_ns\":{:.0},\"max_us\":{:.1},\"mem_mib\":{memory:.1},\"B_per_edge\":{:.1},\
         \"hop1_ns\":{:.1},\"scan_ns_per_edge\":{:.2},\"bfs_ms\":{:.1},\"bfs_seen\":{reached},\
         \"pr10_ms\":{:.1},\"pr10_batched_ms\":{:.1},\"edges_seen\":{total},\"chk\":{check},\
         \"remove_ns\":{:.1},\"edges_left\":{left}}}",
        V::NAME,
        inserting / m as f64 * 1e9,
        quantile(&samples, 0.5) * 1e9,
        quantile(&samples, 0.99) * 1e9,
        quantile(&samples, 0.9999) * 1e9,
        samples.last().copied().unwrap_or(0.0) * 1e6,
        memory * 1_048_576.0 / m as f64,
        hop / probes.len() as f64 * 1e9,
        scan / total as f64 * 1e9,
        search * 1e3,
        by_node * 1e3,
        by_batch * 1e3,
        removing / removed as f64 * 1e9,
    );
}
