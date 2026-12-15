//! Three ways to keep a graph in a file, and what each promises after a crash.
//!
//! - `save` and `load`: the graph lives on the heap and is written whole, as a snapshot. A crash
//!   leaves the old snapshot or the new one, never a mix of the two.
//! - `open_file`: the graph is read and written in the file itself, so there is nothing to load
//!   or save, but a crash in the middle of a write can leave the file torn.
//! - `MmapMemory`: the same as `open_file`, through a mapping of the file.
//!
//! Run with `cargo run --example persist`.

use core::error::Error;
use std::path::Path;

use lara_graph::memory::MmapMemory;
use lara_graph::{EdgeLabel, Graph, NodeId};

const FOLLOWS: EdgeLabel = EdgeLabel::new(0);

fn main() -> Result<(), Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("lara-persist-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;

    snapshot(&dir.join("snapshot.lara"))?;
    in_place(&dir.join("in-place.lara"))?;
    mapped(&dir.join("mapped.lara"))?;

    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// A graph on the heap, saved to a file and loaded back.
fn snapshot(path: &Path) -> Result<(), Box<dyn Error>> {
    let mut graph = Graph::new();
    let [a, b, c] = three(&mut graph)?;
    graph.add_edge(a, b, FOLLOWS)?;
    graph.add_edge(a, c, FOLLOWS)?;
    graph.save(path)?;

    let loaded = Graph::load(path)?;
    assert_eq!(
        loaded.neighbors(a, FOLLOWS).iter().collect::<Vec<_>>(),
        [b, c]
    );
    println!("snapshot: {} edges loaded back", loaded.edge_count());
    Ok(())
}

/// A graph read and written in its file: `flush` makes the writes durable.
fn in_place(path: &Path) -> Result<(), Box<dyn Error>> {
    let mut graph = Graph::open_file(path)?;
    let [a, b, _] = three(&mut graph)?;
    graph.add_edge(a, b, FOLLOWS)?;
    graph.flush()?;
    drop(graph);

    // Opening the file again finds the graph that was written to it.
    let graph = Graph::open_file(path)?;
    assert!(graph.contains_edge(a, b, FOLLOWS));
    println!("in place: {} edge found on reopening", graph.edge_count());
    Ok(())
}

/// A graph in a mapped file (the `mmap` feature).
#[expect(
    unsafe_code,
    reason = "mapping a file is sound only while nothing else changes it"
)]
fn mapped(path: &Path) -> Result<(), Box<dyn Error>> {
    // SAFETY: the file is this example's own, and nothing else opens it while it is mapped.
    let memory = unsafe { MmapMemory::open(path)? };
    let mut graph = Graph::init(memory)?;
    let [a, _, c] = three(&mut graph)?;
    graph.add_edge(c, a, FOLLOWS)?;
    graph.flush()?;
    drop(graph);

    // SAFETY: as above; the first mapping was dropped with its graph.
    let graph = Graph::init(unsafe { MmapMemory::open(path)? })?;
    assert!(graph.contains_edge(c, a, FOLLOWS));
    println!("mapped: {} edge found on reopening", graph.edge_count());
    Ok(())
}

/// Adds three nodes.
fn three<M: lara_graph::memory::Memory>(
    graph: &mut Graph<M>,
) -> Result<[NodeId; 3], lara_graph::Error> {
    Ok([graph.add_node()?, graph.add_node()?, graph.add_node()?])
}
