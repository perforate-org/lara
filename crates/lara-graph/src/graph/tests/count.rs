//! Counting edges: the tally every change keeps, written back to the memory and read again.

use super::*;
use crate::edge::Edge;
use crate::node::Progress;

/// A graph of `n` nodes, label 1 of 8-byte values.
fn nodes(n: u32) -> Graph {
    let mut g = graph();
    for _ in 0..n {
        g.add_node().unwrap();
    }
    g
}

#[test]
fn every_change_keeps_the_count() {
    let mut g = nodes(6);
    check_count(&g, 0);
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    g.add_edge_inner(node(2), label(0), node(2)).unwrap();
    check_count(&g, 3);
    g.add_undirected_edge_inner(node(1), label(0), node(3))
        .unwrap();
    g.add_undirected_edge_inner(node(4), label(0), node(4))
        .unwrap();
    check_count(&g, 5);
    let batch = [
        Edge::new_inner(node(3), label(0), node(4)),
        Edge::undirected_inner(node(5), label(0), node(0)),
        Edge::undirected_inner(node(5), label(0), node(5)),
    ];
    g.add_edges(&batch).unwrap();
    check_count(&g, 8);
    assert!(g.remove_edge_inner(node(0), label(0), node(1)));
    assert!(g.remove_undirected_edge_inner(node(4), label(0), node(4)));
    check_count(&g, 6);
    assert!(!g.remove_edge_inner(node(1), label(0), node(0)));
    check_count(&g, 6);
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    assert_eq!(g.remove_edges_between_inner(node(0), label(0), node(1)), 2);
    check_count(&g, 5);
    g.add_undirected_edge_inner(node(5), label(0), node(0))
        .unwrap();
    assert_eq!(
        g.remove_undirected_edges_between_inner(node(0), label(0), node(5)),
        2
    );
    check_count(&g, 4);
    g.remove_node(node(3)).unwrap();
    check_count(&g, 2);
    let more = [
        Edge::new_inner(node(1), label(2), node(2)),
        Edge::undirected_inner(node(4), label(2), node(5)),
        Edge::undirected_inner(node(1), label(2), node(1)),
    ];
    g.bulk_load(&more).unwrap();
    check_count(&g, 5);
}

#[test]
fn a_value_set_changes_no_count() {
    let mut g = nodes(2);
    g.add_edge_inner(node(0), label(1), node(1)).unwrap();
    assert!(
        g.set_edge_value_inner(node(0), label(1), node(1), &[7; 8])
            .unwrap()
    );
    check_count(&g, 1);
}

#[test]
fn the_count_goes_back_to_memory_and_is_read_again() {
    let mut g = nodes(3);
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    g.add_undirected_edge_inner(node(1), label(0), node(2))
        .unwrap();
    g.add_undirected_edge_inner(node(2), label(0), node(2))
        .unwrap();
    let g = Graph::open(g.into_memory()).unwrap();
    assert!(g.counts_known());
    check_count(&g, 3);
}

#[test]
fn a_memory_changed_since_its_last_sync_is_counted_again() {
    let mut g = nodes(3);
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    g.sync();
    let synced = Graph::open(g.memory().clone()).unwrap();
    assert!(synced.counts_known());
    check_count(&synced, 1);
    g.add_edge_inner(node(1), label(0), node(2)).unwrap();
    let mut stale = Graph::open(g.memory().clone()).unwrap();
    assert!(!stale.counts_known());
    check_count(&stale, 2);
    stale.recount();
    assert!(stale.counts_known());
    check_count(&stale, 2);
    stale.add_edge_inner(node(2), label(0), node(0)).unwrap();
    check_count(&stale, 3);
}

/// Checks that the graph says `live` nodes are live, as reading every node's state does.
fn check_live(g: &Graph, live: u64) {
    assert_eq!(g.live_node_count_inner(), live);
    let read = (0..g.node_count_inner())
        .filter(|&n| {
            let state = g.node_state(node(u32::try_from(n).unwrap())).unwrap();
            state == NodeState::Live
        })
        .count();
    assert_eq!(u64::try_from(read).unwrap(), live);
}

#[test]
fn every_change_of_a_nodes_state_keeps_the_live_count() {
    let mut g = nodes(5);
    check_live(&g, 5);
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    g.add_edge_inner(node(1), label(0), node(2)).unwrap();
    g.begin_delete(node(1)).unwrap();
    check_live(&g, 4);
    g.begin_delete(node(1)).unwrap();
    check_live(&g, 4);
    while g.delete_step(node(1), 1).unwrap() != Progress::Done {
        check_live(&g, 4);
    }
    check_live(&g, 4);
    assert_eq!(g.node_state(node(1)).unwrap(), NodeState::Deleted);
    g.remove_node(node(3)).unwrap();
    g.remove_node(node(3)).unwrap_err();
    check_live(&g, 3);
    g.add_nodes_inner(3).unwrap();
    g.add_node().unwrap();
    check_live(&g, 7);
    assert_eq!(g.node_count_inner(), 9);
}

#[test]
fn the_live_count_goes_back_to_memory_and_is_read_again() {
    let mut g = nodes(4);
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    g.remove_node(node(2)).unwrap();
    g.begin_delete(node(0)).unwrap();
    let mut g = Graph::open(g.into_memory()).unwrap();
    assert!(g.counts_known());
    check_live(&g, 2);
    g.sync();
    let synced = Graph::open(g.memory().clone()).unwrap();
    assert!(synced.counts_known());
    check_live(&synced, 2);
    g.remove_node(node(3)).unwrap();
    let mut stale = Graph::open(g.memory().clone()).unwrap();
    assert!(!stale.counts_known());
    check_live(&stale, 1);
    stale.recount();
    assert!(stale.counts_known());
    check_live(&stale, 1);
    stale.remove_node(node(1)).unwrap();
    check_live(&stale, 0);
    stale.sync();
    let last = Graph::open(stale.memory().clone()).unwrap();
    assert!(last.counts_known());
    check_live(&last, 0);
}
