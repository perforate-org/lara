//! Typed node properties and labels, as a caller uses them.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use lara_graph::{EdgeLabel, Error, Graph, NodeId, NodeLabel, Property};

const AGE: Property<u32> = Property::new(0);
/// [`AGE`] read as another type.
const AS_BYTE: Property<u8> = Property::new(0);
const BALANCE: Property<i32> = Property::new(1);
const SCORE: Property<f64> = Property::new(2);
const NAME: Property<[u8; 16]> = Property::new(3);
const PERSON: NodeLabel = NodeLabel::new(0);
const CITY: NodeLabel = NodeLabel::new(1);
const KNOWS: EdgeLabel = EdgeLabel::new(0);

/// A graph of `count` nodes and their ids.
fn graph_of(count: u32) -> (Graph, Vec<NodeId>) {
    let mut graph = Graph::new();
    let added = graph.add_nodes(count).unwrap();
    let first = u32::try_from(added.start.index()).unwrap();
    (graph, (first..first + count).map(NodeId::from).collect())
}

#[test]
fn a_property_reads_back_as_written_and_removes() {
    let (mut graph, nodes) = graph_of(2);
    assert_eq!(graph.property(nodes[0], AGE), Ok(None));
    graph.set_property(nodes[0], AGE, 31).unwrap();
    graph.set_property(nodes[0], AGE, 32).unwrap();
    assert_eq!(graph.property(nodes[0], AGE), Ok(Some(32)));
    assert_eq!(graph.property(nodes[1], AGE), Ok(None));
    assert_eq!(graph.remove_property(nodes[0], AGE), Ok(Some(32)));
    assert_eq!(graph.remove_property(nodes[0], AGE), Ok(None));
    assert_eq!(graph.property(nodes[0], AGE), Ok(None));
}

#[test]
fn a_property_keeps_the_type_it_was_first_written_with() {
    let (mut graph, nodes) = graph_of(1);
    graph.set_property(nodes[0], AGE, 7).unwrap();
    assert_eq!(graph.property(nodes[0], AS_BYTE), Err(Error::WrongWidth));
    assert_eq!(
        graph.set_property(nodes[0], AS_BYTE, 7),
        Err(Error::WrongWidth)
    );
    assert_eq!(graph.nodes_in_range(AS_BYTE, ..).count(), 0);
}

#[test]
fn a_value_wider_than_a_property_holds_is_refused() {
    let (mut graph, nodes) = graph_of(1);
    assert_eq!(
        graph.set_property(nodes[0], NAME, [0; 16]),
        Err(Error::WrongWidth)
    );
}

#[test]
fn an_unknown_node_is_refused() {
    let (mut graph, _) = graph_of(1);
    let far = NodeId::from(9);
    assert_eq!(graph.property(far, AGE), Err(Error::UnknownNode));
    assert_eq!(graph.set_property(far, AGE, 1), Err(Error::UnknownNode));
    assert_eq!(graph.node_labels(far), Err(Error::UnknownNode));
}

#[test]
fn ranges_follow_the_numbers_order() {
    let (mut graph, nodes) = graph_of(6);
    let balances = [-300, -2, 0, 5, 70_000, i32::MIN];
    let scores = [-1.5, -0.0, 0.0, 2.25, f64::INFINITY, f64::NEG_INFINITY];
    for ((&v, balance), score) in nodes.iter().zip(balances).zip(scores) {
        graph.set_property(v, BALANCE, balance).unwrap();
        graph.set_property(v, SCORE, score).unwrap();
        graph
            .set_property(v, AGE, u32::try_from(v.index()).unwrap() * 10)
            .unwrap();
    }
    let in_range = |range: core::ops::RangeInclusive<i32>| -> Vec<i32> {
        graph
            .nodes_in_range(BALANCE, range)
            .map(|(_, b)| b)
            .collect()
    };
    assert_eq!(in_range(-5..=5), [-2, 0, 5]);
    assert_eq!(in_range(i32::MIN..=-1), [-300, -2, i32::MIN]);
    let negative: Vec<f64> = graph.nodes_in_range(SCORE, ..0.0).map(|(_, s)| s).collect();
    assert_eq!(negative, [-1.5, -0.0, f64::NEG_INFINITY]);
    let positive: Vec<f64> = graph.nodes_in_range(SCORE, 0.0..).map(|(_, s)| s).collect();
    assert_eq!(positive, [0.0, 2.25, f64::INFINITY]);
    let ages: Vec<u32> = graph.nodes_in_range(AGE, 10..30).map(|(_, a)| a).collect();
    assert_eq!(ages, [10, 20]);
    let after: Vec<u32> = graph
        .nodes_in_range(
            AGE,
            (core::ops::Bound::Excluded(40), core::ops::Bound::Unbounded),
        )
        .map(|(_, a)| a)
        .collect();
    assert_eq!(after, [50]);
    assert_eq!(graph.nodes_in_range(AGE, 30..30).count(), 0);
    assert_eq!(graph.nodes_in_range(AGE, ..0).count(), 0);
    assert_eq!(
        graph
            .nodes_in_range(
                AGE,
                (
                    core::ops::Bound::Excluded(u32::MAX),
                    core::ops::Bound::Unbounded
                )
            )
            .count(),
        0
    );
    let all: Vec<NodeId> = graph.nodes_in_range(AGE, ..).map(|(v, _)| v).collect();
    assert_eq!(all, nodes);
}

#[test]
fn labels_list_their_nodes() {
    let (mut graph, nodes) = graph_of(3);
    graph.add_node_label(nodes[2], PERSON).unwrap();
    graph.add_node_label(nodes[0], PERSON).unwrap();
    graph.add_node_label(nodes[0], CITY).unwrap();
    assert_eq!(
        graph.nodes_with_label(PERSON).collect::<Vec<_>>(),
        [nodes[0], nodes[2]]
    );
    assert_eq!(graph.node_labels(nodes[0]), Ok(vec![PERSON, CITY]));
    assert_eq!(graph.node_labels(nodes[1]), Ok(vec![]));
    assert_eq!(graph.node_label_count(PERSON), 2);
}

#[test]
fn node_indices_leave_out_deleted_nodes() {
    let (mut graph, nodes) = graph_of(3);
    graph.remove_node(nodes[1]).unwrap();
    assert_eq!(
        graph.node_indices().collect::<Vec<_>>(),
        [nodes[0], nodes[2]]
    );
}

#[test]
fn neighbors_know_how_many_are_left() {
    let (mut graph, nodes) = graph_of(3);
    graph.add_edge(nodes[0], nodes[1], KNOWS).unwrap();
    graph.add_edge(nodes[0], nodes[2], KNOWS).unwrap();
    let neighbors = graph.neighbors(nodes[0], KNOWS);
    let mut walk = neighbors.iter();
    assert_eq!(walk.len(), 2);
    walk.next();
    assert_eq!(walk.size_hint(), (1, Some(1)));
    walk.next();
    assert_eq!(walk.next(), None);
    assert_eq!(walk.next(), None);
    let mut owned = neighbors.into_iter();
    owned.next();
    assert_eq!(owned.len(), 1);
}

#[test]
fn a_batch_error_names_the_edge() {
    let mut graph = Graph::new();
    let error = graph
        .extend_with_edges(
            [(NodeId::from(0), NodeId::from(0), KNOWS); 1]
                .into_iter()
                .chain([(NodeId::from(1), NodeId::from(u32::MAX), KNOWS)]),
        )
        .unwrap_err();
    let index = error.index();
    assert!(
        error
            .to_string()
            .starts_with(&format!("edge {index} of the batch failed: "))
    );
    assert!(core::error::Error::source(&error).is_some());
}
