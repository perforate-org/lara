//! Sorted views and shared targets (`sorted_neighbors`, `common_neighbors`) by bucket size. Each
//! sorted read has an unsorted one beside it, collecting the same targets in storage order, so
//! the difference is the cost of the order; intersections with many nodes are measured a pair at
//! a time.

use crate::{Bench, LABEL, directed, graph, node, nodes};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::low_level::LowLevel;
use lara_graph::{Direction, Neighbors, NodeId};

/// A xorshift generator, so every build is the same.
struct Xorshift(u64);

impl Xorshift {
    fn pick(&mut self, among: &[NodeId]) -> NodeId {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        let len = u64::try_from(among.len()).unwrap_or(1).max(1);
        let at = usize::try_from(self.0 % len).unwrap_or(0);
        among
            .get(at)
            .copied()
            .unwrap_or_else(|| panic!("empty pool"))
    }
}

/// A node with `degree` edges to random nodes of `pool`.
fn spread(g: &mut Bench, degree: u32, pool: &[NodeId], rng: &mut Xorshift) -> NodeId {
    let from = node(g);
    for _ in 0..degree {
        let to = rng.pick(pool);
        directed(g, from, to);
    }
    from
}

/// A node of `degree` edges to random targets among `2 × degree` nodes.
fn one(degree: u32) -> (Bench, NodeId) {
    let mut g = graph();
    let pool = nodes(&mut g, 2 * degree);
    let v = spread(&mut g, degree, &pool, &mut Xorshift(0x9E37_79B9_7F4A_7C15));
    (g, v)
}

fn unsorted(degree: u32) -> BenchResult {
    let (g, v) = one(degree);
    let mut out = Neighbors::new();
    bench_fn(|| {
        LowLevel::new(&g).neighbors_into(v, LABEL, Direction::Outgoing, &mut out);
        black_box(out.len());
    })
}

fn sorted(degree: u32) -> BenchResult {
    let (g, v) = one(degree);
    let mut out = Vec::new();
    bench_fn(|| {
        LowLevel::new(&g).sorted_neighbors_into(v, LABEL, Direction::Outgoing, &mut out);
        black_box(out.len());
    })
}

/// Two nodes of `first` and `second` edges to random targets among the same
/// `2 × max(first, second)` nodes.
fn common(first: u32, second: u32) -> BenchResult {
    let mut g = graph();
    let pool = nodes(&mut g, 2 * first.max(second));
    let mut rng = Xorshift(0x2545_F491_4F6C_DD1D);
    let one_end = spread(&mut g, first, &pool, &mut rng);
    let other_end = spread(&mut g, second, &pool, &mut rng);
    let mut out = Vec::new();
    bench_fn(|| {
        LowLevel::new(&g).common_neighbors_into(
            one_end,
            other_end,
            LABEL,
            Direction::Outgoing,
            &mut out,
        );
        black_box(out.len());
    })
}

#[bench(raw)]
fn unsorted_16() -> BenchResult {
    unsorted(16)
}

#[bench(raw)]
fn sorted_16() -> BenchResult {
    sorted(16)
}

#[bench(raw)]
fn unsorted_64() -> BenchResult {
    unsorted(64)
}

#[bench(raw)]
fn sorted_64() -> BenchResult {
    sorted(64)
}

#[bench(raw)]
fn unsorted_256() -> BenchResult {
    unsorted(256)
}

#[bench(raw)]
fn sorted_256() -> BenchResult {
    sorted(256)
}

#[bench(raw)]
fn unsorted_1024() -> BenchResult {
    unsorted(1024)
}

#[bench(raw)]
fn sorted_1024() -> BenchResult {
    sorted(1024)
}

#[bench(raw)]
fn unsorted_4096() -> BenchResult {
    unsorted(4096)
}

#[bench(raw)]
fn sorted_4096() -> BenchResult {
    sorted(4096)
}

#[bench(raw)]
fn unsorted_65536() -> BenchResult {
    unsorted(65536)
}

#[bench(raw)]
fn sorted_65536() -> BenchResult {
    sorted(65536)
}

#[bench(raw)]
fn common_16() -> BenchResult {
    common(16, 16)
}

#[bench(raw)]
fn common_64() -> BenchResult {
    common(64, 64)
}

#[bench(raw)]
fn common_256() -> BenchResult {
    common(256, 256)
}

#[bench(raw)]
fn common_1024() -> BenchResult {
    common(1024, 1024)
}

/// Two hubs.
#[bench(raw)]
fn common_4096_4096() -> BenchResult {
    common(4096, 4096)
}

/// A hub and a small node.
#[bench(raw)]
fn common_65536_64() -> BenchResult {
    common(65536, 64)
}

#[bench(raw)]
fn common_65536_256() -> BenchResult {
    common(65536, 256)
}

#[bench(raw)]
fn common_65536_1024() -> BenchResult {
    common(65536, 1024)
}

/// `nodes_n` nodes of `degree` edges each to random nodes among them.
fn random_graph(nodes_n: u32, degree: u32) -> (Bench, Vec<NodeId>) {
    let mut g = graph();
    let pool = nodes(&mut g, nodes_n);
    let mut rng = Xorshift(0x5851_F42D_4C95_7F2D);
    for &from in &pool {
        for _ in 0..degree {
            let to = rng.pick(&pool);
            directed(&mut g, from, to);
        }
    }
    (g, pool)
}

/// Lists the triangles of a random graph: for each edge `u -> w`, the targets `u` and `w`
/// share, a pair at a time.
fn triangles(nodes_n: u32, degree: u32) -> BenchResult {
    let (g, pool) = random_graph(nodes_n, degree);
    let mut targets = Vec::new();
    let mut out = Vec::new();
    bench_fn(|| {
        let mut found = 0usize;
        for &u in &pool {
            LowLevel::new(&g).sorted_neighbors_into(u, LABEL, Direction::Outgoing, &mut targets);
            for &w in &targets {
                LowLevel::new(&g).common_neighbors_into(u, w, LABEL, Direction::Outgoing, &mut out);
                found += out.len();
            }
        }
        black_box(found);
    })
}

#[bench(raw)]
fn triangles_1024_16_pairs() -> BenchResult {
    triangles(1024, 16)
}

#[bench(raw)]
fn triangles_256_64_pairs() -> BenchResult {
    triangles(256, 64)
}

/// One node of 1024 edges against 64 nodes of 64 edges, all among the same 2048 nodes, a pair at
/// a time.
#[bench(raw)]
fn common_1024_x64_pairs() -> BenchResult {
    let mut g = graph();
    let pool = nodes(&mut g, 2048);
    let mut rng = Xorshift(0x2545_F491_4F6C_DD1D);
    let big = spread(&mut g, 1024, &pool, &mut rng);
    let small: Vec<NodeId> = (0..64)
        .map(|_| spread(&mut g, 64, &pool, &mut rng))
        .collect();
    let mut out = Vec::new();
    bench_fn(|| {
        let mut found = 0usize;
        for &w in &small {
            LowLevel::new(&g).common_neighbors_into(big, w, LABEL, Direction::Outgoing, &mut out);
            found += out.len();
        }
        black_box(found);
    })
}
