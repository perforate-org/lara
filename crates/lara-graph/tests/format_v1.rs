//! The bytes of a saved graph, held to a file kept beside this test: a change to how anything is
//! laid out, spelled or written through shows here, as a difference from that file.
//!
//! The graph has one of everything the format holds: records with no bucket, with buckets in the
//! record and with a list of them beside it; buckets in the record, in arrays of several sizes and
//! in a hub; edge labels of the header and of a page of their own; node labels in the record and in
//! postings; properties of each kind, of 16 bytes and of 32; a removed node.
//!
//! Where the format is meant to change, `LARA_BLESS_FORMAT=1 cargo test --test format_v1` writes
//! the file anew.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use core::fmt::Write as _;
use lara_graph::{Direction, EdgeLabel, Graph, NodeId, NodeLabel, Property};
use std::path::PathBuf;

const NODES: u32 = 1400;
const PLAIN: EdgeLabel = EdgeLabel::new(0);
const WEIGHT: EdgeLabel<f32> = EdgeLabel::new(1);
const BESIDE: EdgeLabel = EdgeLabel::new(2);
const FLAG: EdgeLabel<bool> = EdgeLabel::new(3);
const PAGED: EdgeLabel<u64> = EdgeLabel::new(1984);
const LAST: EdgeLabel<[u8; 16]> = EdgeLabel::new(u16::MAX);
const WIDEST: EdgeLabel<[u8; 32]> = EdgeLabel::new(100);
const NEAR: NodeLabel = NodeLabel::new(0);
const EDGE_OF_RECORD: NodeLabel = NodeLabel::new(63);
const POSTED: NodeLabel = NodeLabel::new(64);
const FAR: NodeLabel = NodeLabel::new(4000);
const STAMP: Property<i64> = Property::new(0);
const SCORE: Property<f64> = Property::new(1);
const TAG: Property<[u8; 3]> = Property::new(2);
const SERIAL: Property<u128> = Property::new(3);
const HASH: Property<[u8; 32]> = Property::new(4);
const SMALL: Property<u8> = Property::new(900);

fn node(n: u32) -> NodeId {
    NodeId::from(n)
}

/// Values of 32 bytes, enough of them for a hub.
fn add_widest(graph: &mut Graph) {
    for b in 0..150_u8 {
        graph
            .add_edge_with_value(node(19), node(u32::from(b) + 200), WIDEST, [b; 32])
            .unwrap();
    }
}

/// Properties over several blocks, with gaps.
fn add_properties(graph: &mut Graph) {
    for n in (0..NODES).filter(|n| n % 5 != 4) {
        graph
            .set_property(node(n), STAMP, i64::from(n) * 1000 - 500_000)
            .unwrap();
        graph
            .set_property(node(n), SERIAL, u128::from(n) << 90 | 7)
            .unwrap();
    }
    for n in 600..640_u16 {
        graph
            .set_property(node(u32::from(n)), SCORE, f64::from(n) - 620.25)
            .unwrap();
        graph
            .set_property(
                node(u32::from(n)),
                TAG,
                [1, 2, u8::try_from(n % 256).unwrap()],
            )
            .unwrap();
    }
    // Both halves of a block of the widest values, and one of the next.
    for n in 100..260_u16 {
        graph
            .set_property(
                node(u32::from(n)),
                HASH,
                [u8::try_from(n % 251).unwrap(); 32],
            )
            .unwrap();
    }
    graph.set_property(node(1399), SMALL, 200).unwrap();
    graph.remove_property(node(10), STAMP).unwrap();
}

/// The graph of the file: the same bytes whenever it is built.
fn sample() -> Graph {
    let mut graph = Graph::new();
    graph.add_nodes(NODES).unwrap();
    // A hub, and arrays of the sizes on the way to one.
    for b in 1..1200 {
        graph.add_edge(node(0), node(b), PLAIN).unwrap();
    }
    for (a, degree) in [
        (1, 1),
        (2, 2),
        (3, 3),
        (4, 5),
        (5, 9),
        (6, 17),
        (7, 40),
        (8, 90),
        (9, 200),
        (10, 450),
    ] {
        for b in 0..degree {
            graph.add_edge(node(a), node(100 + 2 * b), PLAIN).unwrap();
        }
    }
    // Values in the record, in arrays and in a hub.
    for b in 0..700_u16 {
        graph
            .add_edge_with_value(
                node(11),
                node(u32::from(b) + 20),
                WEIGHT,
                f32::from(b) / 8.0,
            )
            .unwrap();
    }
    graph
        .add_edge_with_value(node(12), node(13), WEIGHT, -1.5)
        .unwrap();
    graph
        .add_edge_with_value(node(12), node(13), FLAG, true)
        .unwrap();
    for b in 0..30_u64 {
        let other = node(u32::try_from(b).unwrap() + 40);
        graph
            .add_edge_with_value(node(14), other, PAGED, b << 40)
            .unwrap();
        graph
            .add_edge_with_value(other, node(14), LAST, [u8::try_from(b).unwrap(); 16])
            .unwrap();
    }
    add_widest(&mut graph);
    // A record with more buckets than it holds.
    for id in 10..24 {
        graph
            .add_edge(node(15), node(16), EdgeLabel::<()>::new(id))
            .unwrap();
    }
    // Edges of both ends, an edge from a node to itself, edges twice, and edges taken away.
    for b in 0..12 {
        graph
            .add_undirected_edge(node(17), node(18 + b), BESIDE)
            .unwrap();
    }
    graph
        .add_undirected_edge(node(17), node(17), BESIDE)
        .unwrap();
    graph.add_edge(node(1300), node(1300), PLAIN).unwrap();
    graph.add_edge(node(1300), node(1301), PLAIN).unwrap();
    graph.add_edge(node(1300), node(1301), PLAIN).unwrap();
    for b in (1..1200).step_by(7) {
        assert!(graph.remove_edge(node(0), node(b), PLAIN));
    }
    assert!(graph.remove_edge(node(9), node(100), PLAIN));
    // Node labels of the record and of postings.
    for n in (0..NODES).step_by(3) {
        graph.add_node_label(node(n), NEAR).unwrap();
        graph.add_node_label(node(n), POSTED).unwrap();
    }
    graph.add_node_label(node(5), EDGE_OF_RECORD).unwrap();
    graph.add_node_label(node(5), FAR).unwrap();
    graph.add_node_label(node(1399), FAR).unwrap();
    graph.remove_node_label(node(3), POSTED).unwrap();
    add_properties(&mut graph);
    // A node removed, with what it had.
    graph.remove_node(node(8)).unwrap();
    graph
}

/// What `graph` says of itself, through what a caller reads.
fn told(graph: &Graph) -> String {
    let mut out = String::new();
    writeln!(
        out,
        "{} nodes, {} live, {} edges",
        graph.node_count(),
        graph.live_node_count(),
        graph.edge_count()
    )
    .unwrap();
    for n in (0..NODES).map(node) {
        writeln!(out, "{n:?}: {:?}", graph.node_labels(n)).unwrap();
        writeln!(
            out,
            " plain {:?}",
            graph.sorted_neighbors(n, PLAIN, Direction::Outgoing)
        )
        .unwrap();
        writeln!(
            out,
            " into {:?}",
            graph.sorted_neighbors(n, PLAIN, Direction::Incoming)
        )
        .unwrap();
        writeln!(
            out,
            " beside {:?}",
            graph.sorted_neighbors(n, BESIDE, Direction::Outgoing)
        )
        .unwrap();
        for other in graph.sorted_neighbors(n, WEIGHT, Direction::Outgoing) {
            writeln!(
                out,
                " weight {other:?} {:?}",
                graph.edge_value(n, other, WEIGHT)
            )
            .unwrap();
        }
        for other in graph.sorted_neighbors(n, PAGED, Direction::Outgoing) {
            writeln!(
                out,
                " paged {other:?} {:?}",
                graph.edge_value(n, other, PAGED)
            )
            .unwrap();
        }
        for other in graph.sorted_neighbors(n, LAST, Direction::Outgoing) {
            writeln!(
                out,
                " last {other:?} {:?}",
                graph.edge_value(n, other, LAST)
            )
            .unwrap();
        }
        for other in graph.sorted_neighbors(n, WIDEST, Direction::Outgoing) {
            writeln!(
                out,
                " widest {other:?} {:?}",
                graph.edge_value(n, other, WIDEST)
            )
            .unwrap();
        }
        writeln!(
            out,
            " {:?} {:?} {:?} {:?} {:?} {:?}",
            graph.property(n, STAMP),
            graph.property(n, SCORE),
            graph.property(n, TAG),
            graph.property(n, SERIAL),
            graph.property(n, SMALL),
            graph.property(n, HASH)
        )
        .unwrap();
    }
    writeln!(out, "{:?}", graph.edge_value(node(12), node(13), FLAG)).unwrap();
    writeln!(
        out,
        "{:?}",
        graph.edge_labels(node(15), Direction::Outgoing)
    )
    .unwrap();
    writeln!(out, "{:?}", graph.nodes_with_label(FAR).collect::<Vec<_>>()).unwrap();
    writeln!(
        out,
        "{:?}",
        graph
            .nodes_in_range(STAMP, -1000..=2000)
            .collect::<Vec<_>>()
    )
    .unwrap();
    out
}

fn kept() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/format_v1.lara")
}

fn saved(graph: &mut Graph) -> Vec<u8> {
    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    bytes
}

#[test]
fn a_graph_is_saved_as_the_bytes_of_the_kept_file() {
    let bytes = saved(&mut sample());
    if std::env::var_os("LARA_BLESS_FORMAT").is_some() {
        std::fs::write(kept(), &bytes).unwrap();
    }
    let file = std::fs::read(kept()).unwrap();
    assert_eq!(bytes.len(), file.len(), "the saved graph's length");
    let differing = bytes.iter().zip(&file).position(|(a, b)| a != b);
    assert_eq!(
        differing, None,
        "the first byte that differs from the kept file"
    );
}

#[test]
fn the_kept_file_loads_as_the_graph_it_was_saved_from() {
    let file = std::fs::read(kept()).unwrap();
    let mut loaded = Graph::read_from(file.as_slice()).unwrap();
    assert_eq!(told(&loaded), told(&sample()));
    assert!(saved(&mut loaded) == file, "a loaded graph saves as it was");
}

#[test]
fn the_kept_file_still_takes_changes() {
    let file = std::fs::read(kept()).unwrap();
    let mut loaded = Graph::read_from(file.as_slice()).unwrap();
    let mut built = sample();
    for graph in [&mut loaded, &mut built] {
        let new = graph.add_node().unwrap();
        graph.add_edge(node(0), new, PLAIN).unwrap();
        graph.add_edge_with_value(new, node(14), PAGED, 9).unwrap();
        graph.set_property(new, SERIAL, u128::MAX).unwrap();
        graph.remove_node(node(11)).unwrap();
    }
    assert_eq!(told(&loaded), told(&built));
}
