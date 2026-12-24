//! Updates at steady state: a sliding window of random directed edges among 8192 nodes, each
//! update adding one edge and removing the oldest. 1024 updates are measured right after the
//! window is built, and again after it has turned over once. Then the same on the edges of one hub.

use crate::{Bench, LABEL, directed, graph, node, nodes};
use alloc::collections::VecDeque;
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::{EdgeLabel, NodeId};

const NODES: u32 = 8192;
/// Live edges: degree 8.
const WINDOW: usize = 65536;
const MEASURED: usize = 1024;
/// Updates measured on a hub: enough to meet each of its leaves' merges.
const TURNED: usize = 4096;

/// What the edges of a hub that turns over carry.
#[derive(Clone, Copy)]
enum Turned {
    Plain,
    Valued,
}

/// A xorshift generator, so every build is the same.
struct Xorshift(u64);

impl Xorshift {
    /// A number below `n`.
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(n).unwrap_or(1)).unwrap_or(0)
    }

    fn edge(&mut self, among: &[NodeId]) -> (NodeId, NodeId) {
        let mut pick = || {
            among
                .get(self.below(among.len()))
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
            black_box(self.graph.remove_edge(from, to, LABEL));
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

/// A hub whose `degree` edges turn over once, in no order of their targets, before `TURNED` more
/// updates are measured, each removing its oldest edge and adding one to a node it has none to.
fn turn_hub(degree: u32, with: Turned) -> BenchResult {
    let mut graph = graph();
    let hub = node(&mut graph);
    let mut peers = nodes(&mut graph, 2 * degree);
    let mut rng = Xorshift(0x9E37_79B9_7F4A_7C15);
    for at in 0..peers.len() {
        let other = rng.below(peers.len());
        peers.swap(at, other);
    }
    let valued: EdgeLabel<u64> = EdgeLabel::new(3);
    graph
        .declare_label(valued)
        .unwrap_or_else(|e| panic!("label: {e}"));
    let add = |g: &mut Bench, to: NodeId| match with {
        Turned::Plain => directed(g, hub, to),
        Turned::Valued => {
            g.add_edge_with_value(hub, to, valued, 7)
                .unwrap_or_else(|e| panic!("insert: {e}"));
        }
    };
    let turn = |g: &mut Bench, (old, new): (NodeId, NodeId)| {
        black_box(match with {
            Turned::Plain => g.remove_edge(hub, old, LABEL),
            Turned::Valued => g.remove_edge(hub, old, valued),
        });
        add(g, new);
    };
    let live = peers.len() / 2;
    for &to in peers.iter().take(live) {
        add(&mut graph, to);
    }
    let around = peers.iter().copied().cycle();
    let mut steps = around.clone().zip(around.skip(live));
    for step in steps.by_ref().take(live) {
        turn(&mut graph, step);
    }
    let measured: Vec<_> = steps.take(TURNED).collect();
    bench_fn(|| {
        for step in measured {
            turn(&mut graph, step);
        }
    })
}

#[bench(raw)]
fn churn_hub_4096() -> BenchResult {
    turn_hub(4096, Turned::Plain)
}

#[bench(raw)]
fn churn_hub_65536() -> BenchResult {
    turn_hub(65536, Turned::Plain)
}

#[bench(raw)]
fn churn_hub_valued_4096() -> BenchResult {
    turn_hub(4096, Turned::Valued)
}
