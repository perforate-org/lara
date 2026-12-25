//! The twin of `../../src/bench.blood`, on the Rust crate: the same work, printed the same.
#![allow(clippy::unwrap_used)]

use lara_graph::low_level::LowLevel;
use lara_graph::{Direction, EdgeLabel, Graph, NodeId, NodeLabel, Property};
use std::time::Instant;

const LABEL: EdgeLabel = EdgeLabel::new(0);
const WEIGHT: EdgeLabel<u32> = EdgeLabel::new(1);
const SCORE: Property<u64> = Property::new(0);
const TAG: NodeLabel = NodeLabel::new(7);

struct Dice(u64);
impl Dice {
    fn roll(&mut self, below: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ (z >> 31)) % below
    }
    /// A node by a draw from 0 to 1 raised to `power`, so that low ids are drawn most.
    fn skewed(&mut self, nodes: u64, power: u32) -> u32 {
        let one = 1 << 20;
        let x = self.roll(one);
        let y = (1..power).fold(x, |y, _| y * x / one);
        (y * nodes / one) as u32
    }
}

fn draw(shape: &str, nodes: u64, edges: u64) -> Vec<(u32, u32)> {
    let mut d = Dice(7);
    match shape {
        "skew" => (0..edges).map(|_| (d.skewed(nodes, 2), d.skewed(nodes, 3))).collect(),
        "ring" => (0..edges)
            .map(|i| (i % nodes, (i % nodes + (i / nodes + 1) * 7919) % nodes))
            .map(|(a, b)| (a as u32, b as u32))
            .collect(),
        _ => panic!("the shape is skew or ring"),
    }
}

fn node(id: u64) -> NodeId {
    NodeId::new(id as u32)
}
fn ends((a, b): (u32, u32)) -> (NodeId, NodeId) {
    (NodeId::new(a), NodeId::new(b))
}
fn say(name: &str, ops: u64, since: Instant, check: u64) {
    println!("{name} {ops} {} {check}", since.elapsed().as_nanos());
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, shape, nodes, m, file] = &args[..] else {
        panic!("usage: lara-bench skew|ring NODES EDGES FILE")
    };
    let nodes: u64 = nodes.parse().unwrap();
    let edges = draw(shape, nodes, m.parse().unwrap());
    let m = edges.len();
    let mut d = Dice(11);
    let probes: Vec<u32> = (0..200_000).map(|_| d.roll(nodes) as u32).collect();

    let t = Instant::now();
    let mut g = Graph::new();
    g.add_nodes(nodes as u32).unwrap();
    for &e in &edges {
        let (a, b) = ends(e);
        g.add_edge(a, b, LABEL).unwrap();
    }
    say("insert", m as u64, t, g.edge_count() as u64);

    let t = Instant::now();
    let bulk = Graph::from_edges(edges.iter().map(|&e| (ends(e).0, ends(e).1, LABEL))).unwrap();
    say("bulk", m as u64, t, bulk.edge_count() as u64);


    let t = Instant::now();
    let mut sum = 0;
    for &v in &probes {
        LowLevel::new(&g).visit(NodeId::new(v), LABEL, Direction::Outgoing, |b| sum += b.index() as u64);
    }
    say("1-hop", probes.len() as u64, t, sum);

    let t = Instant::now();
    let mut sum = 0;
    for v in 0..nodes {
        LowLevel::new(&g).visit(node(v), LABEL, Direction::Incoming, |b| sum += b.index() as u64);
    }
    say("scan", m as u64, t, sum);

    let t = Instant::now();
    let mut sum = 0;
    let mut near = Vec::new();
    for &v in &probes[..2000] {
        near.clear();
        LowLevel::new(&g).visit(NodeId::new(v), LABEL, Direction::Outgoing, |b| near.push(b));
        for &b in &near {
            LowLevel::new(&g).visit(b, LABEL, Direction::Outgoing, |c| sum += c.index() as u64);
        }
    }
    say("2-hop", 2000, t, sum);

    let t = Instant::now();
    let mut sum = 0;
    for i in 0..200_000 {
        let (a, b) = ends(edges[i * 7 % m]);
        sum += u64::from(g.contains_edge(a, b, LABEL));
    }
    say("contains-hit", 200_000, t, sum);

    let t = Instant::now();
    let mut sum = 0;
    for i in 0..200_000 {
        sum += u64::from(g.contains_edge(ends(edges[i * 7 % m]).0, NodeId::new(probes[i]), LABEL));
    }
    say("contains-miss", 200_000, t, sum);

    let t = Instant::now();
    let mut sum = 0;
    for i in 0..20_000 {
        let (a, b) = ends(edges[i * 7 % m]);
        sum += g.common_neighbors(a, b, LABEL, Direction::Outgoing).len() as u64;
    }
    say("common", 20_000, t, sum);

    let t = Instant::now();
    let mut w = Graph::new();
    w.add_nodes(nodes as u32).unwrap();
    for &e in &edges {
        let (a, b) = ends(e);
        w.add_edge_with_value(a, b, WEIGHT, e.0 ^ e.1).unwrap();
    }
    say("insert-valued", m as u64, t, w.edge_count() as u64);

    let t = Instant::now();
    let mut sum = 0;
    for i in 0..200_000 {
        let (a, b) = ends(edges[i * 7 % m]);
        sum += u64::from(w.edge_value(a, b, WEIGHT).unwrap().unwrap_or(0));
    }
    say("edge-value", 200_000, t, sum);

    let t = Instant::now();
    for v in 0..nodes {
        g.set_property(node(v), SCORE, v * 7919 % nodes).unwrap();
    }
    say("set-property", nodes, t, nodes);
    let t = Instant::now();
    let mut sum = 0;
    for &v in &probes {
        sum += g.property(NodeId::new(v), SCORE).unwrap().unwrap_or(0);
    }
    say("get-property", probes.len() as u64, t, sum);

    let t = Instant::now();
    for v in (0..nodes).filter(|v| v % 3 != 0) {
        g.add_node_label(node(v), TAG).unwrap();
    }
    let tagged = g.nodes_with_label(TAG);
    let (count, sum) = tagged.fold((0, 0), |(n, sum), v| (n + 1, sum + v.index() as u64));
    say("label-nodes", count, t, sum);

    println!("memory {} 0 0", LowLevel::new(&g).memory().as_bytes().len());
    let t = Instant::now();
    g.save(file).unwrap();
    say("save", m as u64, t, 0);
    let t = Instant::now();
    let back = Graph::load(file).unwrap();
    say("load-checked", m as u64, t, back.edge_count() as u64);

    let t = Instant::now();
    let mut sum = 0;
    for &e in edges.iter().step_by(10).take(m / 10) {
        let (a, b) = ends(e);
        sum += u64::from(g.remove_edge(a, b, LABEL));
    }
    say("remove", m as u64 / 10, t, sum);
}
