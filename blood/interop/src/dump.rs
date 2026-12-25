//! `dump`: everything a graph holds, in the words of `../../src/tool.blood`.

use crate::{NODE_LABELS, PROPERTIES, node};
use lara_graph::low_level::{LowLevel, NodeState};
use lara_graph::{Direction, Graph, NodeLabel, Property};
use std::io::Write as _;

const WAYS: [(Direction, &str); 3] = [
    (Direction::Outgoing, "out"),
    (Direction::Incoming, "in"),
    (Direction::Undirected, "both"),
];

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Where `dump` prints.
type Out<'a> = std::io::BufWriter<std::io::StdoutLock<'a>>;

pub fn dump(graph: &Graph) {
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let (nodes, live) = (graph.node_count(), graph.live_node_count());
    writeln!(
        out,
        "nodes {nodes} live {live} edges {}",
        graph.edge_count()
    )
    .unwrap();
    for n in 0..nodes as u64 {
        if LowLevel::new(graph).node_state(node(n)) == Ok(NodeState::Live) {
            dump_node(graph, n, &mut out);
        } else {
            writeln!(out, "{n} deleted").unwrap();
        }
    }
    for l in NODE_LABELS {
        for v in graph.nodes_with_label(NodeLabel::new(l)) {
            writeln!(out, "listed {l} {}", v.index()).unwrap();
        }
    }
}

fn dump_node(graph: &Graph, n: u64, out: &mut Out) {
    let v = node(n);
    for l in graph.node_labels(v).unwrap() {
        writeln!(out, "{n} label {}", l.id()).unwrap();
    }
    for (id, width) in PROPERTIES {
        let mut value = vec![0; width.into()];
        if LowLevel::new(graph).node_value(v, Property::<()>::new(id), &mut value) == Ok(true) {
            writeln!(out, "{n} property {id} {}", hex(&value)).unwrap();
        }
    }
    for (d, way) in WAYS {
        for label in graph.edge_labels(v, d) {
            let mut edges = Vec::new();
            LowLevel::new(graph).visit_values(v, label, d, |b, value| {
                edges.push((b.index(), hex(value)));
            });
            edges.sort();
            for (b, value) in edges {
                writeln!(out, "{n} {way} {} {b} {value}", label.id()).unwrap();
            }
        }
    }
}
