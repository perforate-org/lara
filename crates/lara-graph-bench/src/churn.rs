//! Updates at steady state: a sliding window of random directed edges among 8192 nodes, each
//! update adding one edge and removing the oldest. 1024 updates are measured right after the
//! window is built, and again after it has turned over once.

use crate::{Bench, LABEL, directed, graph, nodes};
use alloc::collections::VecDeque;
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::NodeId;

const NODES: u32 = 8192;
/// Live edges: degree 8.
const WINDOW: usize = 65536;
const MEASURED: usize = 1024;

/// A xorshift generator, so every build is the same.
struct Xorshift(u64);

impl Xorshift {
    fn edge(&mut self, among: &[NodeId]) -> (NodeId, NodeId) {
        let mut pick = || {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            let at = usize::try_from(self.0 % u64::try_from(among.len()).unwrap_or(1)).unwrap_or(0);
            among
                .get(at)
                .copied()
                .unwrap_or_else(|| panic!("empty pool"))
        };
        (pick(), pick())
    }
}

struct Window {
    graph: Bench,
    nodes: Vec<NodeId>,
    live: VecDeque<(NodeId, NodeId)>,
    rng: Xorshift,
}

impl Window {
    fn new() -> Self {
        let mut graph = graph();
        let nodes = nodes(&mut graph, NODES);
        let mut window = Self {
            graph,
            nodes,
            live: VecDeque::with_capacity(WINDOW + 1),
            rng: Xorshift(0x9E37_79B9_7F4A_7C15),
        };
        for _ in 0..WINDOW {
            window.add();
        }
        window
    }

    fn add(&mut self) {
        let (from, to) = self.rng.edge(&self.nodes);
        directed(&mut self.graph, from, to);
        self.live.push_back((from, to));
    }

    /// One update: an edge in, the oldest out.
    fn update(&mut self) {
        self.add();
        if let Some((from, to)) = self.live.pop_front() {
            black_box(self.graph.remove_edge(from, LABEL, to));
        }
    }
}

fn measure(turns: usize) -> BenchResult {
    let mut window = Window::new();
    for _ in 0..turns * WINDOW {
        window.update();
    }
    bench_fn(|| {
        for _ in 0..MEASURED {
            window.update();
        }
    })
}

/// 1024 updates right after the build.
#[bench(raw)]
fn churn_fresh_1024() -> BenchResult {
    measure(0)
}

/// The same after a turn of the window.
#[bench(raw)]
fn churn_turned_1024() -> BenchResult {
    measure(1)
}
