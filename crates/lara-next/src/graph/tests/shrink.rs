//! Removals give memory back: a bucket they leave far from full moves to a smaller place, and
//! the extent it leaves is taken again.

use super::*;
use crate::node::Progress;
use lara_graph::Memory;

/// A graph as [`graph`] makes, and its memory, to watch its size.
fn watched() -> (Graph<VecMemory>, VecMemory) {
    let memory = VecMemory::new();
    let mut g = Graph::new(memory.clone()).unwrap();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    (g, memory)
}

/// Fills one node's bucket after another with `fan` edges and removes them again with `remove`,
/// returning the memory's size, in pages, after the first round and after the last.
fn rounds(fan: u32, remove: impl Fn(&mut Graph<VecMemory>, NodeId, NodeId)) -> (u64, u64) {
    const ROUNDS: u32 = 256;
    let (mut g, memory) = watched();
    for _ in 0..ROUNDS + fan {
        g.add_node().unwrap();
    }
    let mut first = 0;
    for r in 0..ROUNDS {
        for t in 0..fan {
            g.add_edge(node(r), label(1), node(ROUNDS + t)).unwrap();
        }
        for t in 0..fan {
            remove(&mut g, node(r), node(ROUNDS + t));
        }
        assert_eq!(g.degree(node(r), label(1), Direction::Out), 0);
        if r == 0 {
            first = memory.size();
        }
    }
    (first, memory.size())
}

#[test]
fn removed_edges_give_their_arrays_back() {
    let (first, last) = rounds(100, |g, u, v| assert!(g.remove_edge(u, label(1), v)));
    assert_eq!(first, last);
}

#[test]
fn removing_all_between_gives_arrays_back() {
    let (first, last) = rounds(100, |g, u, v| {
        assert_eq!(g.remove_edges_between(u, label(1), v), 1);
    });
    assert_eq!(first, last);
}

#[test]
fn deleting_a_node_gives_arrays_back_at_both_ends() {
    const ROUNDS: u32 = 256;
    let (mut g, memory) = watched();
    let mut first = 0;
    for r in 0..ROUNDS {
        let (doomed, kept) = (g.add_node().unwrap(), g.add_node().unwrap());
        for _ in 0..100 {
            g.add_edge(doomed, label(1), kept).unwrap();
        }
        g.begin_delete(doomed).unwrap();
        while g.delete_step(doomed, 16).unwrap() != Progress::Done {}
        assert_eq!(g.degree(kept, label(1), Direction::In), 0);
        if r == 0 {
            first = memory.size();
        }
    }
    assert_eq!(first, memory.size());
}
