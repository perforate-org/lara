//! Snapshots: a graph saved to a file or a stream and read back.

use super::*;
use crate::error::LoadError;
use std::fs;
use std::io;
use std::path::PathBuf;

/// A path in the temporary directory for the test `name`, free of an earlier run's file.
fn scratch(name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(std::format!(
        "lara-next-{}-{name}.graph",
        std::process::id()
    ));
    let _ = fs::remove_file(&path);
    path
}

/// A graph of four nodes and three edges, one of them undirected with a value.
fn small() -> Graph {
    let mut g = graph();
    for _ in 0..4 {
        g.add_node().unwrap();
    }
    g.add_edge(node(0), label(0), node(1)).unwrap();
    g.add_edge_with(node(1), label(1), node(2), &7_u64.to_le_bytes())
        .unwrap();
    g.add_undirected_edge_with(node(3), label(2), node(0), &[1, 2, 3])
        .unwrap();
    g
}

/// Whether `g` holds what [`small`] built.
fn check_small(g: &Graph) {
    assert_eq!(g.node_count(), 4);
    assert!(g.counts_known());
    check_count(g, 3);
    assert!(g.contains_edge(node(0), label(0), node(1)));
    let mut value = [0; 8];
    assert_eq!(
        g.edge_value(node(1), label(1), node(2), &mut value),
        Ok(true)
    );
    assert_eq!(value, 7_u64.to_le_bytes());
    let mut value = [0; 3];
    assert_eq!(
        g.undirected_edge_value(node(0), label(2), node(3), &mut value),
        Ok(true)
    );
    assert_eq!(value, [1, 2, 3]);
}

#[test]
fn a_saved_graph_loads_with_its_counts() {
    let path = scratch("saved");
    let mut g = small();
    g.save(&path).unwrap();
    let loaded = Graph::load(&path).unwrap();
    check_small(&loaded);
    assert!(!PathBuf::from(std::format!("{}.tmp", path.display())).exists());
    fs::remove_file(&path).unwrap();
}

#[test]
fn a_save_replaces_the_file() {
    let path = scratch("replaced");
    let mut g = small();
    Graph::new().save(&path).unwrap();
    g.save(&path).unwrap();
    check_small(&Graph::load(&path).unwrap());
    fs::remove_file(&path).unwrap();
}

#[test]
fn a_stream_round_trips() {
    let mut bytes = Vec::new();
    small().write_to(&mut bytes).unwrap();
    check_small(&Graph::read_from(bytes.as_slice()).unwrap());
}

#[test]
fn part_of_a_page_is_refused() {
    let mut bytes = Vec::new();
    small().write_to(&mut bytes).unwrap();
    bytes.pop();
    let refused = Graph::read_from(bytes.as_slice());
    assert!(matches!(refused, Err(LoadError::Io(e)) if e.kind() == io::ErrorKind::InvalidData));
}

#[test]
fn other_bytes_are_no_graph() {
    let refused = Graph::read_from(vec![0_u8; 65536].as_slice());
    assert!(matches!(
        refused,
        Err(LoadError::Open(OpenError::NotAGraph))
    ));
}

#[test]
fn a_missing_file_is_an_io_error() {
    let refused = Graph::load(scratch("missing"));
    assert!(matches!(refused, Err(LoadError::Io(e)) if e.kind() == io::ErrorKind::NotFound));
}
