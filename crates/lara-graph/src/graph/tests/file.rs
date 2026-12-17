//! A graph in a file, read and written in place; and snapshots, a graph saved to a file or a
//! stream and read back.

use super::*;
use crate::error::LoadError;
use crate::store::memory::FileMemory;
use std::fs::{self, File};
use std::io;
use std::path::PathBuf;

/// A path in the temporary directory for the test `name`, free of an earlier run's file.
fn scratch(name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(std::format!(
        "lara-graph-{}-{name}.file",
        std::process::id()
    ));
    let _ = fs::remove_file(&path);
    path
}

/// Adds four nodes and three edges to `g`, one of them undirected with a value.
fn fill(g: &mut Graph<FileMemory>) {
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    for _ in 0..4 {
        g.add_node().unwrap();
    }
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    g.add_edge_inner(node(2), label(0), node(2)).unwrap();
    g.add_undirected_edge_with(node(3), label(1), node(0), &9_u64.to_le_bytes())
        .unwrap();
}

#[test]
fn a_file_graph_opens_again_as_it_was_left() {
    let path = scratch("reopened");
    let mut g = Graph::open_file(&path).unwrap();
    assert_eq!(g.node_count_inner(), 0);
    fill(&mut g);
    g.flush().unwrap();
    drop(g);
    let g = Graph::open_file(&path).unwrap();
    assert_eq!(g.node_count_inner(), 4);
    assert!(g.counts_known());
    assert_eq!(g.edge_count_inner(), 3);
    assert!(g.contains_edge_inner(node(2), label(0), node(2)));
    let mut value = [0; 8];
    assert_eq!(
        g.undirected_edge_value_inner(node(0), label(1), node(3), &mut value),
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
    assert_eq!(g.edge_count_inner(), 3);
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
    g.add_edge_inner(node(1), label(0), node(2)).unwrap();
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
    assert_eq!(g.node_count_inner(), 0);
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    for i in 0..300_u32 {
        let n = g.add_node().unwrap();
        assert_eq!(n, node(i));
    }
    for i in 0..3000_u32 {
        g.add_edge_inner(node(i % 300), label(0), node(i * 7 % 300))
            .unwrap();
    }
    g.flush().unwrap();
    let size = g.memory().size();
    drop(g);
    assert_eq!(fs::metadata(&path).unwrap().len(), size * 65536);
    let g = mapped(&path);
    assert!(g.counts_known());
    assert_eq!(g.edge_count_inner(), 3000);
    assert_eq!(g.walked_count(), 3000);
    assert!(g.contains_edge_inner(node(5), label(0), node(35)));
    assert!(g.memory().failure().is_none());
    fs::remove_file(&path).unwrap();
}

/// A path in the temporary directory for the snapshot of the test `name`, free of an earlier
/// run's file.
fn saved_path(name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(std::format!(
        "lara-graph-{}-{name}.graph",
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
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    g.add_edge_with(node(1), label(1), node(2), &7_u64.to_le_bytes())
        .unwrap();
    g.add_undirected_edge_with(node(3), label(2), node(0), &[1, 2, 3])
        .unwrap();
    g
}

/// Whether `g` holds what [`small`] built.
fn check_small(g: &Graph) {
    assert_eq!(g.node_count_inner(), 4);
    assert!(g.counts_known());
    check_count(g, 3);
    assert!(g.contains_edge_inner(node(0), label(0), node(1)));
    let mut value = [0; 8];
    assert_eq!(
        g.edge_value_inner(node(1), label(1), node(2), &mut value),
        Ok(true)
    );
    assert_eq!(value, 7_u64.to_le_bytes());
    let mut value = [0; 3];
    assert_eq!(
        g.undirected_edge_value_inner(node(0), label(2), node(3), &mut value),
        Ok(true)
    );
    assert_eq!(value, [1, 2, 3]);
}

#[test]
fn a_saved_graph_loads_with_its_counts() {
    let path = saved_path("saved");
    let mut g = small();
    g.save(&path).unwrap();
    let loaded = Graph::load(&path).unwrap();
    check_small(&loaded);
    assert_eq!(temporaries(&path), 0);
    fs::remove_file(&path).unwrap();
}

/// How many temporary files of saves of `path` are beside it.
fn temporaries(path: &std::path::Path) -> usize {
    let name = path.file_name().unwrap().to_string_lossy().into_owned();
    fs::read_dir(path.parent().unwrap())
        .unwrap()
        .filter(|entry| {
            let other = entry.as_ref().unwrap().file_name();
            let other = other.to_string_lossy();
            other.starts_with(name.as_str()) && other.ends_with(".tmp")
        })
        .count()
}

/// A directory of its own in the temporary directory for the test `name`, empty.
fn scratch_dir(name: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(std::format!("lara-graph-{}-{name}.dir", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn a_failed_save_removes_its_temporary_file() {
    let dir = scratch_dir("failed-save");
    // A directory that is not empty: no file can be renamed over it.
    let path = dir.join("graph");
    fs::create_dir_all(path.join("inside")).unwrap();
    assert!(small().save(&path).is_err());
    assert_eq!(temporaries(&path), 0);
    fs::remove_dir_all(&dir).unwrap();
}

#[cfg(unix)]
#[test]
fn a_save_through_a_link_keeps_the_link() {
    let dir = scratch_dir("linked-save");
    let link = dir.join("current.graph");
    std::os::unix::fs::symlink("data/graph.lara", &link).unwrap();
    fs::create_dir_all(dir.join("data")).unwrap();
    // The first save writes where the link points, though nothing is there yet.
    Graph::new().save(&link).unwrap();
    small().save(&link).unwrap();
    assert!(
        fs::symlink_metadata(&link)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    check_small(&Graph::load(dir.join("data/graph.lara")).unwrap());
    assert_eq!(temporaries(&dir.join("data/graph.lara")), 0);
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn saves_of_one_file_at_once_leave_one_whole_snapshot() {
    let dir = scratch_dir("racing-saves");
    let path = dir.join("graph");
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                let mut g = small();
                for _ in 0..8 {
                    g.save(&path).unwrap();
                }
            });
        }
    });
    check_small(&Graph::load(&path).unwrap());
    assert_eq!(temporaries(&path), 0);
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_save_replaces_the_file() {
    let path = saved_path("replaced");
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
fn a_snapshot_of_part_of_a_page_is_refused() {
    let mut bytes = Vec::new();
    small().write_to(&mut bytes).unwrap();
    bytes.pop();
    let refused = Graph::read_from(bytes.as_slice());
    assert!(matches!(refused, Err(LoadError::Io(e)) if e.kind() == io::ErrorKind::InvalidData));
}

#[test]
fn other_bytes_are_no_snapshot() {
    let refused = Graph::read_from(vec![0_u8; 65536].as_slice());
    assert!(matches!(
        refused,
        Err(LoadError::Open(OpenError::NotAGraph))
    ));
}

#[test]
fn a_missing_file_is_an_io_error() {
    let refused = Graph::load(saved_path("missing"));
    assert!(matches!(refused, Err(LoadError::Io(e)) if e.kind() == io::ErrorKind::NotFound));
}

/// The bytes of a graph saved with one edge whose value is changed at one end only: whole pages,
/// with a sound header, that [`Graph::open`] would take on trust.
fn damaged() -> Vec<u8> {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    let value = [0xA5, 0x17, 0x5A, 0x71, 0x0F, 0xF0, 0x3C, 0xC3];
    g.add_edge_with(a, label(1), b, &value).unwrap();
    let mut bytes = Vec::new();
    g.write_to(&mut bytes).unwrap();
    let at = bytes
        .windows(value.len())
        .position(|window| window == value)
        .unwrap();
    *bytes.get_mut(at + 7).unwrap() ^= 0xFF;
    assert!(Graph::open(HeapMemory::read_from(bytes.as_slice()).unwrap()).is_ok());
    bytes
}

#[test]
fn a_damaged_snapshot_is_refused() {
    let refused = Graph::read_from(damaged().as_slice());
    assert!(matches!(refused, Err(LoadError::Open(OpenError::Damaged))));
    let path = saved_path("damaged");
    fs::write(&path, damaged()).unwrap();
    assert!(matches!(
        Graph::load(&path),
        Err(LoadError::Open(OpenError::Damaged))
    ));
    fs::remove_file(&path).unwrap();
}

#[test]
fn a_damaged_file_is_refused() {
    let path = scratch("damaged");
    fs::write(&path, damaged()).unwrap();
    assert!(matches!(
        Graph::open_file(&path),
        Err(LoadError::Open(OpenError::Damaged))
    ));
    fs::remove_file(&path).unwrap();
}
