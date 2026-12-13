//! A hub's directory through every place it takes as the hub grows: the nook at the end of its
//! first leaf's page, slab extents of 128 to 2048 bytes, then a page of its own, and back down as
//! its edges go. Built without the library's test configuration, so the directory sizes are the
//! real ones.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

extern crate alloc;

use alloc::collections::BTreeMap;
use lara_graph::{Direction, Graph, Label, NodeId, Width};

/// A small deterministic generator (xorshift).
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// How many times each target is an edge of the hub's node.
type Model = BTreeMap<u32, u32>;

/// The hub's node.
const HUB: u32 = 0;

/// The label of the hub's edges, whose 16-byte values make leaves of about 200 edges, so that a
/// few tens of thousands of edges take the directory past every extent.
const LABEL: Label = Label::new(0);

/// The value of the edge to `target`.
fn value_of(target: u32) -> [u8; 16] {
    let mut value = [0; 16];
    value[..4].copy_from_slice(&target.to_le_bytes());
    value
}

/// The graph holds the model's edges of the hub, in both directions, with their values.
fn check(graph: &Graph, model: &Model) {
    let total: u32 = model.values().sum();
    let hub = NodeId::new(HUB);
    assert_eq!(graph.degree(hub, LABEL, Direction::Out), total);
    let mut targets = Vec::new();
    graph.sorted_neighbors(hub, LABEL, Direction::Out, &mut targets);
    let expected: Vec<u32> = model
        .iter()
        .flat_map(|(&t, &n)| core::iter::repeat_n(t, usize::try_from(n).unwrap()))
        .collect();
    let got: Vec<u32> = targets.iter().map(|n| n.index()).collect();
    assert_eq!(got, expected);
    for &t in model.keys().step_by(97) {
        let target = NodeId::new(t);
        let mut value = [0; 16];
        assert!(graph.edge_value(hub, LABEL, target, &mut value).unwrap());
        assert_eq!(value, value_of(t));
        assert_eq!(graph.degree(target, LABEL, Direction::In), model[&t]);
    }
}

#[test]
fn a_hub_directory_rises_through_every_extent_and_back() {
    const NODES: u32 = 30_000;
    const EDGES: u32 = 40_000;
    let mut graph = Graph::new();
    graph.declare_width(LABEL, Width::new(16).unwrap()).unwrap();
    graph.add_nodes(NODES).unwrap();
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut model = Model::new();
    let mut added = Vec::new();
    let checks = [
        3, 50, 400, 1_000, 2_000, 4_000, 8_000, 16_000, 24_000, 32_000, EDGES,
    ];
    for k in 1..=EDGES {
        let t = 1 + u32::try_from(rng.below(u64::from(NODES - 1))).unwrap();
        graph
            .add_edge_with(NodeId::new(HUB), LABEL, NodeId::new(t), &value_of(t))
            .unwrap();
        *model.entry(t).or_insert(0) += 1;
        added.push(t);
        if checks.contains(&k) {
            check(&graph, &model);
        }
    }
    let mut saved = Vec::new();
    graph.write_to(&mut saved).unwrap();
    let mut graph = Graph::read_from(saved.as_slice()).unwrap();
    check(&graph, &model);
    // Remove in an order of their own, checking on the way down.
    for i in (1..added.len()).rev() {
        let j = usize::try_from(rng.below(u64::try_from(i + 1).unwrap())).unwrap();
        added.swap(i, j);
    }
    for (k, &t) in added.iter().enumerate() {
        assert!(graph.remove_edge(NodeId::new(HUB), LABEL, NodeId::new(t)));
        let n = model.get_mut(&t).unwrap();
        *n -= 1;
        if *n == 0 {
            model.remove(&t);
        }
        if k % 4_000 == 0 || model.len() < 8 {
            check(&graph, &model);
        }
    }
    check(&graph, &model);
}
