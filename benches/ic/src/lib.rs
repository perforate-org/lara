//! Instruction counts of lara-graph operations on the Internet Computer, measured with canbench.
//! Every bench runs on the memory a canister gives a graph: a virtual memory of a
//! `MemoryManager` over `DefaultMemoryImpl` (stable memory on wasm32), through [`graph`].
//!
//! Every edge here is stored at both ends, as every lara-graph edge is.

extern crate alloc;

use core::hint::black_box;
use ic_stable_structures::DefaultMemoryImpl;
use ic_stable_structures::memory_manager::{MemoryId, MemoryManager, VirtualMemory};
use lara_graph::memory::Memory;
use lara_graph::{EdgeLabel, Graph, NodeId};

mod all_labels;
mod batch;
mod between;
mod btree;
mod churn;
mod columns;
mod detach;
mod insert;
mod locality;
mod node_labels;
mod open;
mod remove;
mod scan;
mod shortest;
mod sorted;
mod two_hop;
mod values;

const LABEL: EdgeLabel = EdgeLabel::new(2);

/// The memory a canister gives a graph.
type BenchMemory = VirtualMemory<DefaultMemoryImpl>;

/// The graph every bench measures.
type Bench = Graph<BenchMemory>;

/// A graph in a virtual stable memory (id 0), as a canister wires it.
fn graph() -> Bench {
    let manager = MemoryManager::init(DefaultMemoryImpl::default());
    Graph::init(manager.get(MemoryId::new(0))).unwrap_or_else(|e| panic!("init: {e}"))
}

/// A node's number: its index, which a graph keeps as a `u32`.
fn number(v: NodeId) -> u32 {
    u32::try_from(v.index()).unwrap_or(u32::MAX)
}

fn node<M: Memory>(g: &mut Graph<M>) -> NodeId {
    g.add_node().unwrap_or_else(|e| panic!("node: {e}"))
}

fn nodes<M: Memory>(g: &mut Graph<M>, n: u32) -> Vec<NodeId> {
    (0..n).map(|_| node(g)).collect()
}

fn directed<M: Memory>(g: &mut Graph<M>, from: NodeId, to: NodeId) {
    g.add_edge(from, to, LABEL)
        .unwrap_or_else(|e| panic!("insert: {e}"));
}

/// A hub with an edge to each of `degree` fresh leaves; returns the hub and the leaves.
fn seed_hub<M: Memory>(g: &mut Graph<M>, degree: u32) -> (NodeId, Vec<NodeId>) {
    let hub = node(g);
    let leaves = nodes(g, degree);
    for &leaf in &leaves {
        directed(g, hub, leaf);
    }
    (hub, leaves)
}

/// A hub with `n` parallel edges to one target; returns the hub and the target.
fn seed_parallel<M: Memory>(g: &mut Graph<M>, n: u32) -> (NodeId, NodeId) {
    let hub = node(g);
    let target = node(g);
    for _ in 0..n {
        directed(g, hub, black_box(target));
    }
    (hub, target)
}

/// splitmix64: deterministic shuffles without a dependency.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        let n = u64::try_from(n).unwrap_or(u64::MAX).max(1);
        usize::try_from((z ^ (z >> 31)) % n).unwrap_or(0)
    }

    fn pick(&mut self, among: &[NodeId]) -> NodeId {
        let at = self.below(among.len());
        among
            .get(at)
            .copied()
            .unwrap_or_else(|| panic!("no node to pick"))
    }

    /// Fisher-Yates.
    fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            items.swap(i, self.below(i + 1));
        }
    }
}
