//! A hub whose edges turn over, one leaving as another comes, held against a model on a memory
//! that heeds prefetches and on one that ignores them, as the Internet Computer's does: a leaf
//! fills the gap of a removed edge in its own way on each.

use crate::Rng;
use lara_graph::memory::{GrowFailed, HeapMemory, Memory};
use lara_graph::{Direction, EdgeLabel, Graph, NodeId, Value};

/// A memory on the heap that takes no notice of prefetches.
struct Unheeding(HeapMemory);

impl Memory for Unheeding {
    fn size(&self) -> u64 {
        self.0.size()
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        self.0.grow(pages)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        self.0.read(offset, buf);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        self.0.write(offset, buf);
    }
}

/// The hub's node.
const HUB: NodeId = NodeId::new(0);

/// The graph holds an edge from the hub to each of `held`, with its value.
fn check<M: Memory, V: Value + PartialEq + core::fmt::Debug>(
    graph: &Graph<M>,
    held: &[u32],
    label: EdgeLabel<V>,
    value_of: fn(u32) -> V,
) {
    let mut expected = held.to_vec();
    expected.sort_unstable();
    let mut targets = Vec::new();
    for (node, value) in graph.iter_edges(HUB, label, Direction::Outgoing) {
        let target = u32::try_from(node.index()).unwrap();
        assert_eq!(value, value_of(target));
        targets.push(target);
    }
    targets.sort_unstable();
    assert_eq!(targets, expected);
}

/// Turns over a hub of 3,000 edges, some of them parallel, whose values come from their targets.
fn turn_over<M: Memory, V: Value + PartialEq + core::fmt::Debug>(
    memory: M,
    value_of: fn(u32) -> V,
) {
    const NODES: u32 = 2_500;
    let label = EdgeLabel::<V>::new(0);
    let mut graph = Graph::new_in(memory).unwrap();
    graph.add_nodes(NODES).unwrap();
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut held = Vec::new();
    for turn in 0..23_000 {
        if held.len() >= 3_000 {
            let at = usize::try_from(rng.below(3_000)).unwrap();
            let gone = held.swap_remove(at);
            assert!(graph.remove_edge(HUB, NodeId::new(gone), label));
        }
        let target = 1 + u32::try_from(rng.below(u64::from(NODES - 1))).unwrap();
        graph
            .add_edge_with_value(HUB, NodeId::new(target), label, value_of(target))
            .unwrap();
        held.push(target);
        if turn % 2_000 == 1_999 {
            check(&graph, &held, label, value_of);
        }
    }
    while let Some(gone) = held.pop() {
        assert!(graph.remove_edge(HUB, NodeId::new(gone), label));
        if held.len() % 1_000 == 0 {
            check(&graph, &held, label, value_of);
        }
    }
}

#[test]
fn a_hub_without_values_turns_over() {
    turn_over(HeapMemory::new(), |_| ());
    turn_over(Unheeding(HeapMemory::new()), |_| ());
}

#[test]
fn a_hub_with_values_turns_over() {
    turn_over(HeapMemory::new(), |target| target.wrapping_mul(7));
    turn_over(Unheeding(HeapMemory::new()), |target| {
        target.wrapping_mul(7)
    });
}

#[test]
fn a_hub_with_wide_values_turns_over() {
    turn_over(Unheeding(HeapMemory::new()), |target| {
        (u128::from(target) << 90) | u128::from(target)
    });
}
