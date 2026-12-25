//! `Graph::from_edges` makes the graph that adding the same edges one by one makes.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use lara_graph::{Direction, EdgeLabel, Graph, NodeId};

/// Edges among `nodes` nodes under `labels` labels, with repeats and loops: a small generator
/// with a fixed seed.
fn edges(count: u32, nodes: u32, labels: u16) -> Vec<(NodeId, NodeId, EdgeLabel)> {
    let mut state = 0x9e37_79b9_u32;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        state
    };
    (0..count)
        .map(|_| {
            let (a, b, l) = (next() % nodes, next() % nodes, next() % u32::from(labels));
            (
                NodeId::new(a),
                NodeId::new(b),
                EdgeLabel::new(u16::try_from(l).unwrap()),
            )
        })
        .collect()
}

#[test]
fn a_graph_from_edges_is_the_graph_of_the_edges_added_one_by_one() {
    for (count, nodes, labels) in [
        (0, 1, 1),
        (1, 1, 1),
        (500, 40, 3),
        (4000, 16, 30),
        (30_000, 20_000, 2),
    ] {
        let edges = edges(count, nodes, labels);
        let loaded = Graph::from_edges(edges.iter().copied()).unwrap();
        let mut added = Graph::new();
        added.extend_with_edges(edges.iter().copied()).unwrap();
        assert_eq!(loaded.node_count(), added.node_count());
        assert_eq!(loaded.edge_count(), added.edge_count());
        assert_eq!(loaded.edge_count(), usize::try_from(count).unwrap());
        for node in 0..u32::try_from(loaded.node_count()).unwrap() {
            let node = NodeId::new(node);
            for label in 0..labels {
                let label: EdgeLabel = EdgeLabel::new(label);
                for direction in [Direction::Outgoing, Direction::Incoming] {
                    assert_eq!(
                        loaded.sorted_neighbors(node, label, direction),
                        added.sorted_neighbors(node, label, direction),
                    );
                }
            }
        }
    }
}

#[test]
fn a_graph_from_edges_names_the_edge_that_cannot_be_added() {
    let far = NodeId::new(u32::MAX);
    let near = NodeId::new(0);
    let label: EdgeLabel = EdgeLabel::new(0);
    let error = Graph::from_edges([(near, near, label), (near, far, label)]).unwrap_err();
    assert_eq!(error.index(), 1);
}

/// Nodes past the last id cannot be added: the error names the first edge that names the
/// highest node, and nothing is added.
#[test]
fn edges_past_the_last_node_id_add_nothing() {
    let mut graph = Graph::new();
    graph.add_nodes(2).unwrap();
    let last = NodeId::new(u32::MAX);
    let edges = [
        (NodeId::new(0), NodeId::new(1), EdgeLabel::new(0)),
        (NodeId::new(0), last, EdgeLabel::new(0)),
        (last, NodeId::new(1), EdgeLabel::new(0)),
    ];
    let failed = graph.extend_with_edges(edges).unwrap_err();
    assert_eq!(failed.index(), 1);
    assert_eq!(failed.error(), lara_graph::Error::NodeIdsExhausted);
    assert_eq!(graph.node_count(), 2);
    assert_eq!(graph.edge_count(), 0);
}
