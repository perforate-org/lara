//! The twin of `../src/tool.blood`, on the Rust crate: `dump` and `churn` do and print the same.
#![allow(clippy::unwrap_used)]

use lara_graph::low_level::{LowLevel, LowLevelMut, NodeState, Width};
use lara_graph::{Direction, EdgeLabel, Graph, NodeId, NodeLabel, Property};
use std::io::Write as _;

const WIDTHS: [(u16, u8); 7] = [(0, 0), (1, 4), (2, 16), (5, 1), (100, 32), (1984, 8), (65535, 20)];
const PROPERTIES: [(u16, u8); 8] =
    [(0, 8), (1, 8), (2, 3), (3, 16), (4, 32), (7, 1), (300, 17), (900, 1)];
const NODE_LABELS: [u16; 8] = [0, 1, 63, 64, 90, 127, 4000, 65535];
const HUBS: u64 = 5;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["dump", file] => dump(&Graph::load(file).unwrap()),
        ["churn", file, out, seed, steps] => {
            let mut graph = if file == "-" { Graph::new() } else { Graph::load(file).unwrap() };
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

fn dump(graph: &Graph) {
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let (nodes, live) = (graph.node_count(), graph.live_node_count());
    writeln!(out, "nodes {nodes} live {live} edges {}", graph.edge_count()).unwrap();
    for n in 0..nodes as u64 {
        let v = node(n);
        if LowLevel::new(graph).node_state(v) != Ok(NodeState::Live) {
            writeln!(out, "{n} deleted").unwrap();
            continue;
        }
        for l in graph.node_labels(v).unwrap() {
            writeln!(out, "{n} label {}", l.id()).unwrap();
        }
        for (id, width) in PROPERTIES {
            let mut value = vec![0; width.into()];
            if LowLevel::new(graph).node_value(v, Property::<()>::new(id), &mut value) == Ok(true) {
                writeln!(out, "{n} property {id} {}", hex(&value)).unwrap();
            }
        }
        for (d, way) in [
            (Direction::Outgoing, "out"),
            (Direction::Incoming, "in"),
            (Direction::Undirected, "both"),
        ] {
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
    for l in NODE_LABELS {
        for v in graph.nodes_with_label(NodeLabel::new(l)) {
            writeln!(out, "listed {l} {}", v.index()).unwrap();
        }
    }
}

struct Dice(u64);
impl Dice {
    fn roll(&mut self, below: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ (z >> 31)) % below
    }
    fn index(&mut self, below: usize) -> usize {
        self.roll(below as u64) as usize
    }
    fn bytes(&mut self, width: u8) -> Vec<u8> {
        (0..width).map(|_| self.roll(256) as u8).collect()
    }
}

fn churn(graph: &mut Graph, seed: u64, steps: u64) {
    let mut d = Dice(seed);
    if graph.node_count() == 0 {
        graph.add_nodes(3000).unwrap();
        for (id, width) in WIDTHS {
            let width = Width::new(width).unwrap();
            LowLevelMut::new(graph).declare_width(EdgeLabel::<()>::new(id), width).unwrap();
        }
    }
    for step in 0..steps {
        let kind = d.roll(100);
        let hub = d.roll(HUBS);
        let any = d.roll(graph.node_count() as u64);
        if kind < 60 {
            let (id, width) = WIDTHS[d.index(WIDTHS.len())];
            let label = EdgeLabel::<()>::new(id);
            let undirected = d.roll(4) == 0;
            let way = if undirected { Direction::Undirected } else { Direction::Outgoing };
            if d.roll(10) < if step * 3 < steps * 2 { 8 } else { 3 } {
                let value = d.bytes(width);
                let b = if d.roll(8) == 0 { hub } else { any };
                let mut low = LowLevelMut::new(graph);
                let _ = if undirected {
                    low.add_undirected_edge_with(node(hub), node(b), label, &value)
                } else {
                    low.add_edge_with(node(hub), node(b), label, &value)
                };
            } else {
                let near = graph.sorted_neighbors(node(hub), label, way);
                if !near.is_empty() {
                    let b = near[d.index(near.len())];
                    if undirected {
                        graph.remove_undirected_edges_between(node(hub), b, label);
                    } else {
                        graph.remove_edges_between(node(hub), b, label);
                    }
                }
            }
        } else if kind < 70 {
            let label = EdgeLabel::<()>::new((200 + d.roll(400)) as u16);
            if d.roll(10) < 7 {
                let _ = graph.add_edge(node(hub), node(any), label);
            } else {
                for b in graph.sorted_neighbors(node(hub), label, Direction::Outgoing) {
                    graph.remove_edges_between(node(hub), b, label);
                }
            }
        } else if kind < 84 {
            let label = NodeLabel::new(NODE_LABELS[d.index(NODE_LABELS.len())]);
            if d.roll(10) < 7 {
                let _ = graph.add_node_label(node(any), label);
            } else {
                let _ = graph.remove_node_label(node(any), label);
            }
        } else if kind < 98 {
            let (id, width) = PROPERTIES[d.index(PROPERTIES.len())];
            let property = Property::<()>::new(id);
            if d.roll(10) < 7 {
                let value = d.bytes(width);
                let mut low = LowLevelMut::new(graph);
                low.declare_column(property, width).unwrap();
                let _ = low.set_node_value(node(any), property, &value);
            } else {
                let _ = LowLevelMut::new(graph).clear_node_value(node(any), property);
            }
        } else if kind == 98 {
            graph.add_nodes(d.roll(40) as u32).unwrap();
        } else if d.roll(20) > 0 && any >= HUBS {
            let _ = graph.remove_node(node(any));
        } else if d.roll(40) == 0 {
            let _ = graph.remove_node(node(hub));
        }
    }
}
