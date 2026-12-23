//! Reading a node's edges in ascending or descending order of the other end, within a range of
//! nodes, against a model: a multiset of edges.
#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test stops at the first thing it did not expect"
)]

extern crate alloc;

use alloc::collections::BTreeMap;
use core::ops::ControlFlow;
use lara_graph::low_level::Width;
use lara_graph::low_level::{LowLevel, LowLevelMut, Order};
use lara_graph::{Direction, EdgeLabel, Graph, NodeId};

/// A small deterministic generator (xorshift).
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }

    fn node(&mut self, nodes: u32) -> u32 {
        u32::try_from(self.below(u64::from(nodes))).unwrap()
    }
}

/// The widths of the labels' values, by label number.
const WIDTHS: [u8; 4] = [0, 4, 16, 32];

/// How many times each edge (source, label, target, value) is in the graph.
type Model = BTreeMap<(u32, u16, u32, Vec<u8>), u32>;

/// A value for an edge of `label`: one of a few, so that parallel edges differ.
fn value(rng: &mut Rng, label: u16) -> Vec<u8> {
    let width = usize::from(WIDTHS[usize::from(label)]);
    let seed = u8::try_from(rng.below(3)).unwrap();
    (0..width)
        .map(|i| seed.wrapping_add(u8::try_from(i).unwrap()))
        .collect()
}

/// The edges of `node` of `label` in `direction` from `span.0` to `span.1`, as (other end,
/// value), sorted.
fn expected(
    model: &Model,
    node: u32,
    label: u16,
    direction: Direction,
    span: (u32, u32),
) -> Vec<(u32, Vec<u8>)> {
    let mut out = Vec::new();
    for ((s, l, t, v), &count) in model {
        if *l != label {
            continue;
        }
        let other = match direction {
            Direction::Outgoing if *s == node => *t,
            Direction::Incoming if *t == node => *s,
            Direction::Outgoing | Direction::Incoming | Direction::Undirected => continue,
        };
        if span.0 <= other && other <= span.1 {
            for _ in 0..count {
                out.push((other, v.clone()));
            }
        }
    }
    out.sort();
    out
}

/// What the graph hands out from `span.0` to `span.1` in `order`, stopping after `most` edges
/// if given.
fn read(
    graph: &Graph,
    (node, label, direction): (u32, u16, Direction),
    (span, order): ((u32, u32), Order),
    most: Option<usize>,
) -> (Vec<(u32, Vec<u8>)>, Option<()>) {
    let mut seen = Vec::new();
    let stop = LowLevel::new(graph).visit_range(
        NodeId::new(node),
        EdgeLabel::<()>::new(label),
        direction,
        NodeId::new(span.0)..=NodeId::new(span.1),
        order,
        |other, v| {
            seen.push((u32::try_from(other.index()).unwrap(), v.to_vec()));
            if most.is_some_and(|m| seen.len() >= m) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        },
    );
    (seen, stop)
}

/// The graph reads `node`'s edges as the model holds them, from `span.0` to `span.1`, in both
/// orders, all at once and stopped part way.
fn check_one(
    graph: &Graph,
    model: &Model,
    at: (u32, u16, Direction),
    span: (u32, u32),
    rng: &mut Rng,
) {
    let want = expected(model, at.0, at.1, at.2, span);
    for order in [Order::Ascending, Order::Descending] {
        let (all, stop) = read(graph, at, (span, order), None);
        assert!(stop.is_none());
        let ordered = match order {
            Order::Ascending => all.windows(2).all(|w| w[0].0 <= w[1].0),
            Order::Descending => all.windows(2).all(|w| w[0].0 >= w[1].0),
        };
        assert!(ordered, "not in {order:?} order");
        let mut sorted = all.clone();
        sorted.sort();
        assert_eq!(sorted, want);
        if !all.is_empty() {
            let most = usize::try_from(rng.below(u64::try_from(all.len()).unwrap())).unwrap() + 1;
            let (part, stop) = read(graph, at, (span, order), Some(most));
            assert_eq!(stop, Some(()));
            assert_eq!(part, all[..most]);
        }
    }
}

/// Checks the reads of `nodes` nodes, and of a hub, from a few places.
fn check(graph: &Graph, model: &Model, nodes: u32, rng: &mut Rng) {
    for node in (0..nodes).step_by(7).chain([0]) {
        for label in 0..4 {
            for direction in [Direction::Outgoing, Direction::Incoming] {
                for from in [0, rng.node(nodes), rng.node(nodes), nodes] {
                    let till = match rng.below(3) {
                        0 => u32::MAX,
                        1 => from.saturating_add(rng.node(nodes)),
                        _ => rng.node(nodes),
                    };
                    check_one(graph, model, (node, label, direction), (from, till), rng);
                }
            }
        }
    }
}

fn run(seed: u64, nodes: u32, steps: u32) {
    let mut graph = Graph::new();
    for (l, width) in (0..).zip(WIDTHS) {
        LowLevelMut::new(&mut graph)
            .declare_width(EdgeLabel::<()>::new(l), Width::new(width).unwrap())
            .unwrap();
    }
    for _ in 0..nodes {
        graph.add_node().unwrap();
    }
    let mut model = Model::new();
    let mut rng = Rng(seed);
    for step in 0..steps {
        // Node 0 is a hub: half of the edges leave it.
        let source = if rng.below(2) == 0 {
            0
        } else {
            rng.node(nodes)
        };
        let target = rng.node(nodes);
        let label = u16::try_from(rng.below(4)).unwrap();
        if rng.below(8) == 0 {
            graph.remove_edge(
                NodeId::new(source),
                NodeId::new(target),
                EdgeLabel::<()>::new(label),
            );
            // Which parallel edge went is the graph's choice: read them back from the graph.
            rebuild(&graph, &mut model, (source, label, target));
        } else {
            let v = value(&mut rng, label);
            LowLevelMut::new(&mut graph)
                .add_edge_with(
                    NodeId::new(source),
                    NodeId::new(target),
                    EdgeLabel::<()>::new(label),
                    &v,
                )
                .unwrap();
            *model.entry((source, label, target, v)).or_default() += 1;
        }
        if step % 997 == 0 {
            check(&graph, &model, nodes, &mut rng);
        }
    }
    check(&graph, &model, nodes, &mut rng);
}

/// Sets the model's edges from `ends.0` to `ends.2` by `ends.1` to those the graph holds.
fn rebuild(graph: &Graph, model: &mut Model, ends: (u32, u16, u32)) {
    let (source, label, target) = ends;
    model.retain(|k, _| (k.0, k.1, k.2) != ends);
    let width = usize::from(WIDTHS[usize::from(label)]);
    let mut values = Vec::new();
    let count = LowLevel::new(graph).edges_between(
        NodeId::new(source),
        NodeId::new(target),
        EdgeLabel::<()>::new(label),
        Direction::Outgoing,
        &mut values,
    );
    for i in 0..count {
        let v = if width == 0 {
            Vec::new()
        } else {
            values[i * width..(i + 1) * width].to_vec()
        };
        *model.entry((source, label, target, v)).or_default() += 1;
    }
}

#[test]
fn ordered_reads_match_the_model() {
    run(0x2545_F491_4F6C_DD1D, 64, 30_000);
    run(7, 5, 2_000);
}
