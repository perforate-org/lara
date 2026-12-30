//! The twin of `../../src/bench.blood`, on the Rust crate: the same work, printed the same.
#![allow(clippy::unwrap_used)]

mod dice;

use dice::Dice;
use lara_graph::low_level::LowLevel;
use lara_graph::{Direction, EdgeLabel, Graph, Neighbors, NodeId, NodeLabel, Property};
use std::time::Instant;

const LABEL: EdgeLabel = EdgeLabel::new(0);
const WEIGHT: EdgeLabel<u32> = EdgeLabel::new(1);
const SCORE: Property<u64> = Property::new(0);
const DRAWN: Property<u64> = Property::new(1);
const TAG: NodeLabel = NodeLabel::new(7);

const PROBES: usize = 200_000;

/// The graph's edges and the nodes that are looked up.
struct Work {
    nodes: u64,
    edges: Vec<(u32, u32, u16)>,
    probes: Vec<u32>,
}

impl Work {
    /// The ends of an edge that the `i`-th lookup is about.
    fn picked(&self, i: usize) -> (NodeId, NodeId, EdgeLabel) {
        ends(self.edges[i * 7 % self.edges.len()])
    }
}

/// A node by a draw from 0 to 1 raised to `power`, so that low ids are drawn most.
fn skewed(d: &mut Dice, nodes: u64, power: u32) -> u32 {
    let one = 1 << 20;
    let x = d.roll(one);
    let y = (1..power).fold(x, |y, _| y * x / one);
    (y * nodes / one) as u32
}

fn draw(shape: &str, nodes: u64, edges: u64) -> Vec<(u32, u32, u16)> {
    let mut d = Dice(7);
    match shape {
        "skew" => (0..edges)
            .map(|_| (skewed(&mut d, nodes, 2), skewed(&mut d, nodes, 3), 0))
            .collect(),
        "labels" => (0..edges)
            .map(|_| {
                let (a, b) = (d.roll(nodes) as u32, d.roll(nodes) as u32);
                (a, b, d.roll(4) as u16)
            })
            .collect(),
        "ring" => (0..edges)
            .map(|i| (i % nodes, (i % nodes + (i / nodes + 1) * 7919) % nodes))
            .map(|(a, b)| (a as u32, b as u32, 0))
            .collect(),
        _ => panic!("the shape is skew, ring or labels"),
    }
}

fn node(id: u64) -> NodeId {
    NodeId::new(id as u32)
}
fn ends((a, b, label): (u32, u32, u16)) -> (NodeId, NodeId, EdgeLabel) {
    (NodeId::new(a), NodeId::new(b), EdgeLabel::new(label))
}

/// Does the work and prints how long it took and what it answered.
fn timed(name: &str, ops: usize, work: impl FnOnce() -> u64) {
    let since = Instant::now();
    let answer = work();
    println!("{name} {ops} {} {answer}", since.elapsed().as_nanos());
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, shape, nodes, edges, file] = &args[..] else {
        panic!("usage: lara-bench skew|ring|labels NODES EDGES FILE")
    };
    let nodes: u64 = nodes.parse().unwrap();
    let edges = draw(shape, nodes, edges.parse().unwrap());
    let mut d = Dice(11);
    let probes = (0..PROBES).map(|_| d.roll(nodes) as u32).collect();
    let work = Work {
        nodes,
        edges,
        probes,
    };

    let mut graph = Graph::new();
    build(&work, &mut graph);
    read(&work, &graph);
    look_up(&work, &graph);
    values(&work);
    keep(&work, &mut graph);
    save(&work, &mut graph, file);
    remove(&work, &mut graph);
}

fn build(work: &Work, graph: &mut Graph) {
    let m = work.edges.len();
    timed("insert", m, || {
        graph.add_nodes(work.nodes as u32).unwrap();
        for &e in &work.edges {
            let (a, b, label) = ends(e);
            graph.add_edge(a, b, label).unwrap();
        }
        graph.edge_count() as u64
    });
    timed("bulk", m, || {
        let listed = work.edges.iter().map(|&e| ends(e));
        Graph::from_edges(listed).unwrap().edge_count() as u64
    });
}

fn read(work: &Work, graph: &Graph) {
    let graph = LowLevel::new(graph);
    timed("1-hop", PROBES, || {
        let mut sum = 0;
        for &v in &work.probes {
            graph.visit(NodeId::new(v), LABEL, Direction::Outgoing, |b| {
                sum += b.index() as u64;
            });
        }
        sum
    });
    timed("1-hop-each", PROBES, || {
        let nodes: Vec<NodeId> = work.probes.iter().map(|&v| NodeId::new(v)).collect();
        let (mut out, mut ends) = (Neighbors::new(), Vec::new());
        let mut sum = 0;
        for some in nodes.chunks(1000) {
            graph.neighbors_each(some, LABEL, Direction::Outgoing, &mut out, &mut ends);
            sum += out.iter().map(|b| b.index() as u64).sum::<u64>();
        }
        sum
    });
    timed("scan", work.edges.len(), || {
        let mut sum = 0;
        for v in 0..work.nodes {
            graph.visit(node(v), LABEL, Direction::Incoming, |b| {
                sum += b.index() as u64;
            });
        }
        sum
    });
    timed("2-hop", 2000, || {
        let mut sum = 0;
        let mut near = Vec::new();
        for &v in &work.probes[..2000] {
            near.clear();
            graph.visit(NodeId::new(v), LABEL, Direction::Outgoing, |b| near.push(b));
            for &b in &near {
                graph.visit(b, LABEL, Direction::Outgoing, |c| sum += c.index() as u64);
            }
        }
        sum
    });
}

fn look_up(work: &Work, graph: &Graph) {
    timed("contains-hit", PROBES, || {
        let found = |&i: &usize| {
            let (a, b, label) = work.picked(i);
            graph.contains_edge(a, b, label)
        };
        (0..PROBES).filter(found).count() as u64
    });
    timed("contains-miss", PROBES, || {
        let found =
            |&i: &usize| graph.contains_edge(work.picked(i).0, NodeId::new(work.probes[i]), LABEL);
        (0..PROBES).filter(found).count() as u64
    });
    timed("common", 20_000, || {
        let common = |i| {
            let (a, b, _) = work.picked(i);
            graph
                .common_neighbors(a, b, LABEL, Direction::Outgoing)
                .len() as u64
        };
        (0..20_000).map(common).sum()
    });
}

fn values(work: &Work) {
    let mut graph = Graph::new();
    timed("insert-valued", work.edges.len(), || {
        graph.add_nodes(work.nodes as u32).unwrap();
        for &e in &work.edges {
            let (a, b, _) = ends(e);
            graph.add_edge_with_value(a, b, WEIGHT, e.0 ^ e.1).unwrap();
        }
        graph.edge_count() as u64
    });
    timed("edge-value", PROBES, || {
        let value = |i| {
            let (a, b, _) = work.picked(i);
            u64::from(graph.edge_value(a, b, WEIGHT).unwrap().unwrap_or(0))
        };
        (0..PROBES).map(value).sum()
    });
}

fn keep(work: &Work, graph: &mut Graph) {
    let nodes = work.nodes;
    timed("set-property", nodes as usize, || {
        for v in 0..nodes {
            graph
                .set_property(node(v), SCORE, v * 7919 % nodes)
                .unwrap();
        }
        nodes
    });
    timed("get-property", PROBES, || {
        let value = |&v| graph.property(NodeId::new(v), SCORE).unwrap().unwrap_or(0);
        work.probes.iter().map(value).sum()
    });
    // Values drawn, so that no block of them is passed over and none is foretold: a tenth, then a half.
    let mut d = Dice(13);
    for v in 0..nodes {
        graph.set_property(node(v), DRAWN, d.roll(nodes)).unwrap();
    }
    let half = nodes / 2;
    for (name, range) in [
        ("range-tenth", half..half + nodes / 10),
        ("range-half", nodes / 4..nodes / 4 + half),
    ] {
        timed(name, nodes as usize, || {
            let near = graph.nodes_in_range(DRAWN, range);
            near.map(|(v, value)| v.index() as u64 ^ value).sum()
        });
    }
    let tagged = nodes - nodes.div_ceil(3);
    timed("label-nodes", tagged as usize, || {
        for v in (0..nodes).filter(|v| v % 3 != 0) {
            graph.add_node_label(node(v), TAG).unwrap();
        }
        graph.nodes_with_label(TAG).map(|v| v.index() as u64).sum()
    });
}

fn save(work: &Work, graph: &mut Graph, file: &str) {
    let m = work.edges.len();
    let bytes = LowLevel::new(graph).memory().as_bytes().len();
    println!("memory {bytes} 0 0");
    timed("save", m, || {
        graph.save(file).unwrap();
        0
    });
    let mut back = None;
    timed("load-checked", m, || {
        back.insert(Graph::load(file).unwrap()).edge_count() as u64
    });
}

fn remove(work: &Work, graph: &mut Graph) {
    let tenth = work.edges.len() / 10;
    timed("remove", tenth, || {
        let mut gone = 0;
        for &e in work.edges.iter().step_by(10).take(tenth) {
            let (a, b, label) = ends(e);
            gone += u64::from(graph.remove_edge(a, b, label));
        }
        gone
    });
}
