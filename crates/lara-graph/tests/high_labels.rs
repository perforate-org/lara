//! Edge labels past the header's table (ids 1984 and up) live on pages of their own; every way a
//! graph is copied, saved or reopened without `into_memory` keeps them.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use lara_graph::{EdgeLabel, Graph, NodeId};

const LOW: EdgeLabel<u64> = EdgeLabel::new(1984);
const HIGH: EdgeLabel<[u8; 16]> = EdgeLabel::new(u16::MAX);

fn sample() -> (Graph, NodeId, NodeId) {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    graph.add_edge_with_value(a, b, LOW, 7).unwrap();
    graph.add_edge_with_value(b, a, HIGH, [9; 16]).unwrap();
    (graph, a, b)
}

fn check(graph: &Graph, a: NodeId, b: NodeId) {
    assert_eq!(graph.edge_value(a, b, LOW).unwrap(), Some(7));
    assert_eq!(graph.edge_value(b, a, HIGH).unwrap(), Some([9; 16]));
}

#[test]
fn high_labels_survive_clone() {
    let (graph, a, b) = sample();
    check(&graph.clone(), a, b);
}

#[test]
fn high_labels_survive_write_and_read() {
    let (mut graph, a, b) = sample();
    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    check(&Graph::read_from(bytes.as_slice()).unwrap(), a, b);
}

#[test]
fn high_labels_survive_save_and_load() {
    let (mut graph, a, b) = sample();
    let dir = std::env::temp_dir().join(format!("lara-high-labels-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("graph.lara");
    graph.save(&path).unwrap();
    let loaded = Graph::load(&path).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    check(&loaded, a, b);
}

#[test]
fn high_labels_survive_reopening_a_file() {
    let dir = std::env::temp_dir().join(format!("lara-high-labels-file-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("graph.lara");
    let (a, b) = {
        let mut graph = Graph::open_file(&path).unwrap();
        let a = graph.add_node().unwrap();
        let b = graph.add_node().unwrap();
        graph.add_edge_with_value(a, b, LOW, 7).unwrap();
        graph.add_edge_with_value(b, a, HIGH, [9; 16]).unwrap();
        graph.flush().unwrap();
        (a, b)
    };
    let reopened = Graph::open_file(&path).unwrap();
    assert_eq!(reopened.edge_value(a, b, LOW).unwrap(), Some(7));
    assert_eq!(reopened.edge_value(b, a, HIGH).unwrap(), Some([9; 16]));
    drop(reopened);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A label's width, once edges of it were added, cannot be declared anew on the copy.
#[test]
fn high_label_width_stays_fixed_after_reopen() {
    let (mut graph, a, b) = sample();
    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    let mut copy = Graph::read_from(bytes.as_slice()).unwrap();
    let other: EdgeLabel<u32> = EdgeLabel::new(1984);
    assert!(copy.add_edge_with_value(b, a, other, 1).is_err());
}
