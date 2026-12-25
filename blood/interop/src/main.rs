//! The twin of `../src/tool.blood`, on the Rust crate: `dump` and `churn` do and print the same.
#![allow(clippy::unwrap_used)]

mod dice;

use dice::Dice;
use lara_graph::low_level::{LowLevel, LowLevelMut, NodeState, Width};
use lara_graph::{Direction, EdgeLabel, Graph, NodeId, NodeLabel, Property};
use std::io::Write as _;

const WIDTHS: [(u16, u8); 7] = [
    (0, 0),
    (1, 4),
    (2, 16),
    (5, 1),
    (100, 32),
    (1984, 8),
    (65535, 20),
];
const PROPERTIES: [(u16, u8); 8] = [
    (0, 8),
    (1, 8),
    (2, 3),
    (3, 16),
    (4, 32),
    (7, 1),
    (300, 17),
    (900, 1),
];
const NODE_LABELS: [u16; 8] = [0, 1, 63, 64, 90, 127, 4000, 65535];
const HUBS: u64 = 5;
const WAYS: [(Direction, &str); 3] = [
    (Direction::Outgoing, "out"),
    (Direction::Incoming, "in"),
    (Direction::Undirected, "both"),
];

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["dump", file] => dump(&Graph::load(file).unwrap()),
        ["churn", file, out, seed, steps] => {
            let mut graph = if file == "-" {
                Graph::new()
            } else {
                Graph::load(file).unwrap()
            };
            churn(&mut graph, seed.parse().unwrap(), steps.parse().unwrap());
            graph.save(out).unwrap();
        }
        _ => panic!("usage: lara-interop dump FILE | churn FILE OUT SEED STEPS"),
    }
}

fn node(id: u64) -> NodeId {
    NodeId::from(u32::try_from(id).unwrap())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Where `dump` prints.
type Out<'a> = std::io::BufWriter<std::io::StdoutLock<'a>>;

fn dump(graph: &Graph) {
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

fn index(d: &mut Dice, below: usize) -> usize {
    d.roll(below as u64) as usize
}
fn random_bytes(d: &mut Dice, width: u8) -> Vec<u8> {
    (0..width).map(|_| d.roll(256) as u8).collect()
}

/// A change's draws: which hub and which node it is about.
#[derive(Clone, Copy)]
struct Drawn {
    hub: u64,
    any: u64,
}

fn churn(graph: &mut Graph, seed: u64, steps: u64) {
    let mut d = Dice(seed);
    if graph.node_count() == 0 {
        graph.add_nodes(3000).unwrap();
        for (id, width) in WIDTHS {
            let width = Width::new(width).unwrap();
            let label = EdgeLabel::<()>::new(id);
            LowLevelMut::new(graph).declare_width(label, width).unwrap();
        }
    }
    for step in 0..steps {
        let kind = d.roll(100);
        let hub = d.roll(HUBS);
        let any = d.roll(graph.node_count() as u64);
        let drawn = Drawn { hub, any };
        match kind {
            // More is added than removed at first, and then the other way.
            0..60 => change_edge(
                graph,
                &mut d,
                drawn,
                if step * 3 < steps * 2 { 8 } else { 3 },
            ),
            60..70 => change_many(graph, &mut d, drawn),
            70..84 => change_label(graph, &mut d, any),
            84..98 => change_property(graph, &mut d, any),
            98 => drop(graph.add_nodes(d.roll(40) as u32).unwrap()),
            _ => change_nodes(graph, &mut d, drawn),
        }
    }
}

fn change_edge(graph: &mut Graph, d: &mut Dice, Drawn { hub, any }: Drawn, adds: u64) {
    let (id, width) = WIDTHS[index(d, WIDTHS.len())];
    let label = EdgeLabel::<()>::new(id);
    let undirected = d.roll(4) == 0;
    if d.roll(10) >= adds {
        remove_edges(graph, d, node(hub), label, undirected);
        return;
    }
    let value = random_bytes(d, width);
    let b = if d.roll(8) == 0 { hub } else { any };
    let mut low = LowLevelMut::new(graph);
    let _ = if undirected {
        low.add_undirected_edge_with(node(hub), node(b), label, &value)
    } else {
        low.add_edge_with(node(hub), node(b), label, &value)
    };
}

fn remove_edges(graph: &mut Graph, d: &mut Dice, hub: NodeId, label: EdgeLabel, undirected: bool) {
    let way = if undirected {
        Direction::Undirected
    } else {
        Direction::Outgoing
    };
    let near = graph.sorted_neighbors(hub, label, way);
    if near.is_empty() {
        return;
    }
    let b = near[index(d, near.len())];
    if undirected {
        graph.remove_undirected_edges_between(hub, b, label);
    } else {
        graph.remove_edges_between(hub, b, label);
    }
}

/// Many labels on one node, whose heads outgrow its record.
fn change_many(graph: &mut Graph, d: &mut Dice, Drawn { hub, any }: Drawn) {
    let label = EdgeLabel::<()>::new((200 + d.roll(400)) as u16);
    if d.roll(10) < 7 {
        let _ = graph.add_edge(node(hub), node(any), label);
        return;
    }
    for b in graph.sorted_neighbors(node(hub), label, Direction::Outgoing) {
        graph.remove_edges_between(node(hub), b, label);
    }
}

fn change_label(graph: &mut Graph, d: &mut Dice, any: u64) {
    let label = NodeLabel::new(NODE_LABELS[index(d, NODE_LABELS.len())]);
    let _ = if d.roll(10) < 7 {
        graph.add_node_label(node(any), label)
    } else {
        graph.remove_node_label(node(any), label)
    };
}

fn change_property(graph: &mut Graph, d: &mut Dice, any: u64) {
    let (id, width) = PROPERTIES[index(d, PROPERTIES.len())];
    let property = Property::<()>::new(id);
    let mut low = LowLevelMut::new(graph);
    if d.roll(10) < 7 {
        let value = random_bytes(d, width);
        low.declare_column(property, width).unwrap();
        let _ = low.set_node_value(node(any), property, &value);
    } else {
        let _ = low.clear_node_value(node(any), property);
    }
}

fn change_nodes(graph: &mut Graph, d: &mut Dice, Drawn { hub, any }: Drawn) {
    if d.roll(20) > 0 && any >= HUBS {
        let _ = graph.remove_node(node(any));
    } else if d.roll(40) == 0 {
        let _ = graph.remove_node(node(hub));
    }
}
