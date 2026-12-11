//! Adding nodes a page at a time.

use super::*;
use crate::node::label::NodeLabel;

/// Checks that the `count` nodes from `first` are live, without labels or edges, and take edges.
fn check_blank(g: &mut Graph, first: NodeId, count: u32) {
    let mut out = Vec::new();
    let mut labels = Vec::new();
    for i in 0..count {
        let v = node(first.index() + i);
        assert_eq!(g.node_state(v), Ok(NodeState::Live));
        g.node_labels(v, &mut labels).unwrap();
        assert_eq!(labels, Vec::new());
        for d in [Direction::Out, Direction::In] {
            g.sorted_neighbors(v, label(0), d, &mut out);
            assert_eq!(out, Vec::new());
        }
    }
    let last = node(first.index() + count - 1);
    g.add_edge(first, label(0), last).unwrap();
    g.sorted_neighbors(first, label(0), Direction::Out, &mut out);
    assert_eq!(out, vec![last]);
}

/// The same nodes, one by one or all at once, leave the same bytes; all at once may grow the
/// memory further first, with pages of zeros.
#[test]
fn add_nodes_matches_add_node() {
    for count in [1, 5, 127, 128, 129, 300, 1100] {
        let mut one = Graph::new();
        let mut all = Graph::new();
        one.add_node().unwrap();
        all.add_node().unwrap();
        for _ in 0..count {
            one.add_node().unwrap();
        }
        assert_eq!(all.add_nodes(count), Ok(node(1)));
        assert_eq!(all.node_count(), u64::from(count) + 1);
        let (a, b) = (one.memory().as_bytes(), all.memory().as_bytes());
        let (front, rest) = b.split_at(a.len());
        assert!(front == a, "count {count}");
        assert!(rest.iter().all(|&x| x == 0), "count {count}");
    }
}

/// Adding no node adds none.
#[test]
fn add_no_nodes() {
    let mut g = Graph::new();
    g.add_node().unwrap();
    assert_eq!(g.add_nodes(0), Ok(node(1)));
    assert_eq!(g.node_count(), 1);
}

/// Node pages taken from those freed, or from a memory reopened, hold no leftovers.
#[test]
fn reused_and_reopened_pages_are_blank() {
    let mut g = Graph::new();
    let first = g.add_nodes(4).unwrap();
    g.add_node_label(first, NodeLabel::new(3)).unwrap();
    for i in 0..3000_u32 {
        let l = label(u16::try_from(i % 3).unwrap());
        g.add_edge(first, l, node(1 + i % 3)).unwrap();
    }
    for i in 0..3000_u32 {
        let l = label(u16::try_from(i % 3).unwrap());
        assert!(g.remove_edge(first, l, node(1 + i % 3)));
    }
    let more = g.add_nodes(400).unwrap();
    assert_eq!(more, node(4));
    check_blank(&mut g, more, 400);
    let mut g = Graph::open(g.into_memory()).unwrap();
    let again = g.add_nodes(300).unwrap();
    assert_eq!(again, node(404));
    check_blank(&mut g, again, 300);
    for _ in 0..200 {
        let v = g.add_node().unwrap();
        check_blank(&mut g, v, 1);
    }
}
