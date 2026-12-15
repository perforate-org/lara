//! A write of an edge's value that fails changes nothing: the label's width, declared by the
//! first value written under it, is not left declared by a value that was not written.

use lara_graph::low_level::{LowLevel, Width};
use lara_graph::{EdgeLabel, Error, Graph, NodeId};

const SCORE: EdgeLabel<u64> = EdgeLabel::new(3);
const SCORE_AS_U32: EdgeLabel<u32> = EdgeLabel::new(3);
/// A label past the header's table, whose byte lies on a page of its own.
const FAR: EdgeLabel<u64> = EdgeLabel::new(40_000);

fn undeclared(graph: &Graph, label: EdgeLabel<u64>) -> bool {
    LowLevel::new(graph).width(label) == Width::none()
}

#[test]
fn adding_to_an_unknown_node_declares_nothing() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let missing = NodeId::new(9);
    for label in [SCORE, FAR] {
        assert_eq!(
            graph.add_edge_with_value(a, missing, label, 1),
            Err(Error::UnknownNode)
        );
        assert_eq!(
            graph.add_undirected_edge_with_value(missing, a, label, 1),
            Err(Error::UnknownNode)
        );
        assert!(undeclared(&graph, label));
    }
    // The label is free to take another width.
    let b = graph.add_node().unwrap();
    graph.add_edge_with_value(a, b, SCORE_AS_U32, 7).unwrap();
    assert_eq!(graph.edge_value(a, b, SCORE_AS_U32).unwrap(), Some(7));
}

#[test]
fn adding_to_a_deleted_node_declares_nothing() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    graph.remove_node(b).unwrap();
    assert_eq!(
        graph.add_edge_with_value(a, b, SCORE, 1),
        Err(Error::Deleted)
    );
    assert!(undeclared(&graph, SCORE));
}

#[test]
fn setting_the_value_of_no_edge_declares_nothing() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    assert_eq!(graph.set_edge_value(a, b, SCORE, 1), Ok(false));
    assert_eq!(graph.set_undirected_edge_value(a, b, SCORE, 1), Ok(false));
    assert!(undeclared(&graph, SCORE));
    assert_eq!(graph.set_edge_value(a, NodeId::new(9), SCORE, 1), Ok(false));
    assert!(undeclared(&graph, SCORE));
}

#[test]
fn a_value_written_keeps_the_width() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    graph.add_edge_with_value(a, b, SCORE, 5).unwrap();
    assert!(!undeclared(&graph, SCORE));
    assert_eq!(
        graph.add_edge_with_value(a, NodeId::new(9), SCORE, 1),
        Err(Error::UnknownNode)
    );
    assert_eq!(graph.set_edge_value(a, b, SCORE, 6), Ok(true));
    assert_eq!(graph.edge_value(a, b, SCORE).unwrap(), Some(6));
    assert_eq!(
        graph.add_edge_with_value(a, b, SCORE_AS_U32, 1),
        Err(Error::WrongWidth)
    );
}
