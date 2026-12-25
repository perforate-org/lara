//! Where a graph's bytes go as it grows and shrinks, held to a hash kept here: the proofs pin what
//! a graph holds but leave free where it lays it, so a change to how buckets grow into arrays and
//! hubs and shrink back, how a record's heads move between the record, a list and a tree, how a
//! column widens, or how a removed node's room is reused shows here and nowhere else.
//!
//! The graph is built by a fixed sequence of writes, many of them taking away what earlier ones
//! added. Where the layout is meant to change, run this test and keep the hash it prints.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use lara_graph::{Direction, EdgeLabel, Graph, NodeId, NodeLabel, Property};

const NODES: u32 = 3000;
const PLAIN: EdgeLabel = EdgeLabel::new(0);
const WEIGHT: EdgeLabel<u32> = EdgeLabel::new(1);
const BESIDE: EdgeLabel = EdgeLabel::new(2);
const STAMP: Property<i64> = Property::new(0);
const SMALL: Property<u8> = Property::new(1);
const POSTED: NodeLabel = NodeLabel::new(70);

/// The hash of the bytes the writes leave (FNV-1a), and their length.
const KEPT: (u64, usize) = (7_388_643_785_585_008_476, 589_824);

/// As [`KEPT`], for targets on both sides of 2^16.
const KEPT_WIDE: (u64, usize) = (7_725_982_921_560_164_569, 4_456_448);

fn node(n: u32) -> NodeId {
    NodeId::from(n)
}

/// A fixed sequence of numbers below `n`, the same on every run.
struct Draws(u64);

impl Draws {
    fn below(&mut self, n: u32) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        u32::try_from((self.0 >> 33) % u64::from(n)).unwrap()
    }
}

/// Grows buckets of each size into hubs and takes them back down, edge by edge and all at once.
fn churn_edges(graph: &mut Graph, draws: &mut Draws) {
    for round in 0..3 {
        for b in 1..2600 {
            graph.add_edge(node(round), node(b), PLAIN).unwrap();
        }
        for b in (1..2600).filter(|b| b % 5 != round) {
            assert!(graph.remove_edge(node(round), node(b), PLAIN));
        }
    }
    for _ in 0..20_000 {
        let (a, b) = (10 + draws.below(40), draws.below(NODES));
        match draws.below(6) {
            0..=2 => graph
                .add_edge_with_value(node(a), node(b), WEIGHT, b * 7)
                .unwrap(),
            3 => {
                graph.remove_edge(node(a), node(b), WEIGHT);
            }
            4 => graph.add_undirected_edge(node(a), node(b), BESIDE).unwrap(),
            _ => {
                graph.remove_undirected_edge(node(a), node(b), BESIDE);
            }
        }
    }
    for b in 0..400 {
        for _ in 0..3 {
            graph.add_edge(node(60), node(b), PLAIN).unwrap();
        }
    }
    for b in (0..400).step_by(2) {
        graph.remove_edges_between(node(60), node(b), PLAIN);
    }
    for b in (0..NODES).step_by(3) {
        graph.remove_undirected_edges_between(node(11), node(b), BESIDE);
    }
}

/// Gives one node more heads than a list holds, so its record becomes a tree, then takes most
/// of them away again.
fn churn_heads(graph: &mut Graph) {
    for id in 100..400 {
        let label = EdgeLabel::<()>::new(id);
        graph.add_edge(node(70), node(id.into()), label).unwrap();
        graph.add_edge(node(71), node(70), label).unwrap();
    }
    for id in (100..400).filter(|id| id % 9 != 0) {
        let label = EdgeLabel::<()>::new(id);
        assert!(graph.remove_edge(node(70), node(id.into()), label));
    }
    for id in 100..103 {
        assert!(graph.remove_edge(node(71), node(70), EdgeLabel::<()>::new(id)));
    }
}

/// Widens columns past the values they held, at the edges of each width, and labels nodes on and
/// off.
fn churn_values(graph: &mut Graph, draws: &mut Draws) {
    for (n, value) in [0, 127, -128, 128, 32_767, -32_769, i64::MAX, i64::MIN]
        .into_iter()
        .enumerate()
    {
        graph
            .set_property(node(200 + u32::try_from(n).unwrap() * 300), STAMP, value)
            .unwrap();
    }
    for n in 0..NODES {
        if draws.below(4) == 0 {
            graph.set_property(node(n), SMALL, 255).unwrap();
            graph.add_node_label(node(n), POSTED).unwrap();
        }
    }
    for n in (0..NODES).step_by(7) {
        graph.remove_property(node(n), SMALL).unwrap();
        graph.remove_node_label(node(n), POSTED).unwrap();
    }
}

/// Removes nodes with hubs, arrays and lists of heads, then reuses their room.
fn churn_nodes(graph: &mut Graph) {
    for n in [0, 1, 12, 33, 60] {
        graph.remove_node(node(n)).unwrap();
    }
    for b in 100..900 {
        graph.add_edge(node(2), node(b), PLAIN).unwrap();
    }
}

fn hashed(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    })
}

fn laid(graph: &mut Graph) -> (u64, usize) {
    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    (hashed(&bytes), bytes.len())
}

#[test]
fn a_churned_graph_lays_its_bytes_where_it_did() {
    let mut graph = Graph::new();
    graph.add_nodes(NODES).unwrap();
    let mut draws = Draws(7);
    churn_edges(&mut graph, &mut draws);
    churn_heads(&mut graph);
    churn_values(&mut graph, &mut draws);
    churn_nodes(&mut graph);
    assert!(graph.edge_labels(node(71), Direction::Outgoing).len() > 200);
    assert_eq!(laid(&mut graph), KEPT, "the bytes' hash and length");
}

/// Buckets of each size take targets below 2^16, which they keep in two bytes each, then ones
/// past it, which they keep in four, and give both back.
#[test]
fn a_graph_of_both_widths_lays_its_bytes_where_it_did() {
    let first = (1 << 16) - 1500;
    let mut graph = Graph::new();
    graph.add_nodes(first + NODES).unwrap();
    let mut draws = Draws(11);
    for degree in [3, 12, 60, 400, 1900] {
        for _ in 0..degree {
            let near = node(first + draws.below(1500));
            let far = node(first + draws.below(NODES));
            graph.add_edge(node(degree), near, PLAIN).unwrap();
            graph
                .add_edge_with_value(node(degree), near, WEIGHT, degree)
                .unwrap();
            graph.add_edge(node(degree + 1), far, PLAIN).unwrap();
        }
        for _ in 0..degree {
            let far = node(first + draws.below(NODES));
            graph.add_edge(node(degree), far, PLAIN).unwrap();
            graph.remove_edge(node(degree + 1), far, PLAIN);
            graph.remove_edge(node(degree), far, WEIGHT);
        }
    }
    assert_eq!(laid(&mut graph), KEPT_WIDE, "the bytes' hash and length");
}
