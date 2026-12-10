//! A graph in a file, read and written in place.

use super::*;
use crate::error::LoadError;
use crate::store::memory::FileMemory;
use std::fs::{self, File};
use std::io;
use std::path::PathBuf;

/// A path in the temporary directory for the test `name`, free of an earlier run's file.
fn scratch(name: &str) -> PathBuf {
    let path =
        std::env::temp_dir().join(std::format!("lara-next-{}-{name}.file", std::process::id()));
    let _ = fs::remove_file(&path);
    path
}

/// Adds four nodes and three edges to `g`, one of them undirected with a value.
fn fill(g: &mut Graph<FileMemory>) {
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    for _ in 0..4 {
        g.add_node().unwrap();
    }
    g.add_edge(node(0), label(0), node(1)).unwrap();
    g.add_edge(node(2), label(0), node(2)).unwrap();
    g.add_undirected_edge_with(node(3), label(1), node(0), &9_u64.to_le_bytes())
        .unwrap();
}

#[test]
fn a_file_graph_opens_again_as_it_was_left() {
    let path = scratch("reopened");
    let mut g = Graph::open_file(&path).unwrap();
    assert_eq!(g.node_count(), 0);
    fill(&mut g);
    g.flush().unwrap();
    drop(g);
    let g = Graph::open_file(&path).unwrap();
    assert_eq!(g.node_count(), 4);
    assert!(g.counts_known());
    assert_eq!(g.edge_count(), 3);
    assert!(g.contains_edge(node(2), label(0), node(2)));
    let mut value = [0; 8];
    assert_eq!(
        g.undirected_edge_value(node(0), label(1), node(3), &mut value),
        Ok(true)
    );
    assert_eq!(value, 9_u64.to_le_bytes());
    fs::remove_file(&path).unwrap();
}

#[test]
fn a_file_unflushed_counts_its_edges() {
    let path = scratch("unflushed");
    let mut g = Graph::open_file(&path).unwrap();
    fill(&mut g);
    drop(g);
    let g = Graph::open_file(&path).unwrap();
    assert!(!g.counts_known());
    assert_eq!(g.edge_count(), 3);
    fs::remove_file(&path).unwrap();
}

#[test]
fn part_of_a_page_is_refused() {
    let path = scratch("partial");
    fs::write(&path, [0_u8; 100]).unwrap();
    let refused = Graph::open_file(&path);
    assert!(matches!(refused, Err(LoadError::Io(e)) if e.kind() == io::ErrorKind::InvalidData));
    fs::remove_file(&path).unwrap();
}

#[test]
fn other_bytes_are_no_graph() {
    let path = scratch("other");
    fs::write(&path, vec![7_u8; 65536]).unwrap();
    let refused = Graph::open_file(&path);
    assert!(matches!(
        refused,
        Err(LoadError::Open(OpenError::NotAGraph))
    ));
    fs::remove_file(&path).unwrap();
}

#[test]
fn a_failed_write_is_reported() {
    let path = scratch("read-only");
    let mut g = Graph::open_file(&path).unwrap();
    fill(&mut g);
    g.flush().unwrap();
    drop(g);
    let memory = FileMemory::from_file(File::open(&path).unwrap()).unwrap();
    let mut g = Graph::open(memory).unwrap();
    assert!(g.memory().failure().is_none());
    g.add_edge(node(1), label(0), node(2)).unwrap();
    assert!(g.memory().failure().is_some());
    assert!(g.flush().is_err());
    fs::remove_file(&path).unwrap();
}

/// The graph a mapped file at `path` holds, or an empty one.
#[cfg(feature = "mmap")]
#[expect(unsafe_code, reason = "the test's file is its own")]
fn mapped(path: &std::path::Path) -> Graph<crate::store::memory::MmapMemory> {
    // SAFETY: nothing else opens the test's file.
    let memory = unsafe { crate::store::memory::MmapMemory::open(path) }.unwrap();
    Graph::init(memory).unwrap()
}

#[cfg(feature = "mmap")]
#[test]
fn a_mapped_graph_opens_again_as_it_was_left() {
    let path = scratch("mapped");
    let mut g = mapped(&path);
    assert_eq!(g.node_count(), 0);
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    for i in 0..300_u32 {
        let n = g.add_node().unwrap();
        assert_eq!(n, node(i));
    }
    for i in 0..3000_u32 {
        g.add_edge(node(i % 300), label(0), node(i * 7 % 300))
            .unwrap();
    }
    g.flush().unwrap();
    let size = g.memory().size();
    drop(g);
    assert_eq!(fs::metadata(&path).unwrap().len(), size * 65536);
    let g = mapped(&path);
    assert!(g.counts_known());
    assert_eq!(g.edge_count(), 3000);
    assert_eq!(g.walked_count(), 3000);
    assert!(g.contains_edge(node(5), label(0), node(35)));
    assert!(g.memory().failure().is_none());
    fs::remove_file(&path).unwrap();
}
