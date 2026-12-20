//! Reading a node's edges by a range of the other end, against a model: a multiset of edges.
//! Node 0 is a hub, so the reads cross the inline, array and hub tiers.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

extern crate alloc;

use alloc::collections::BTreeMap;
use core::ops::{Bound, RangeBounds};
use lara_graph::low_level::LowLevel;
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

const FOLLOWS: EdgeLabel = EdgeLabel::new(0);
const ROAD: EdgeLabel<u32> = EdgeLabel::new(1);
/// `ROAD` read as another type: its values do not decode.
const ROAD_AS_U64: EdgeLabel<u64> = EdgeLabel::new(1);

/// How many times each edge (source, label, target) is in the graph.
type Model = BTreeMap<(u32, u16, u32), u32>;

/// The value of a road from `a` to `b`: one per pair, so that which parallel edge a removal
/// takes does not matter.
fn km(a: u32, b: u32) -> u32 {
    a.wrapping_mul(31).wrapping_add(b)
}

/// The other ends of `node`'s edges of `label` in `direction` that `range` holds, ascending,
/// once for each edge.
fn expected(
    model: &Model,
    (node, label, direction): (u32, u16, Direction),
    range: &(Bound<NodeId>, Bound<NodeId>),
) -> Vec<NodeId> {
    let mut out = Vec::new();
    for (&(s, l, t), &count) in model {
        if l != label {
            continue;
        }
        let other = match direction {
            Direction::Outgoing if s == node => t,
            Direction::Incoming if t == node => s,
            Direction::Outgoing | Direction::Incoming | Direction::Undirected => continue,
        };
        if range.contains(&NodeId::new(other)) {
            for _ in 0..count {
                out.push(NodeId::new(other));
            }
        }
    }
    out.sort();
    out
}

/// A range of nodes with ends of each kind, at random, some of them empty.
fn some_range(rng: &mut Rng, nodes: u32) -> (Bound<NodeId>, Bound<NodeId>) {
    let end = |rng: &mut Rng| {
        let v = NodeId::new(rng.node(nodes + 2));
        match rng.below(3) {
            0 => Bound::Included(v),
            1 => Bound::Excluded(v),
            _ => Bound::Unbounded,
        }
    };
    (end(rng), end(rng))
}

/// The graph reads `at`'s edges in `range` as the model holds them, through each of the reads.
fn check_one(
    graph: &Graph,
    model: &Model,
    at: (u32, u16, Direction),
    range: (Bound<NodeId>, Bound<NodeId>),
) {
    let (node, label, direction) = at;
    let want = expected(model, at, &range);
    let a = NodeId::new(node);
    let got = if label == 0 {
        graph.neighbors_in_range(a, FOLLOWS, direction, range)
    } else {
        graph.neighbors_in_range(a, ROAD, direction, range)
    };
    assert_eq!(got, want, "{at:?} {range:?}");
    let mut sorted = graph.sorted_neighbors(a, EdgeLabel::<()>::new(label), direction);
    sorted.retain(|v| range.contains(v));
    assert_eq!(got, sorted);
    let mut into = vec![NodeId::new(u32::MAX)];
    LowLevel::new(graph).neighbors_in_range_into(
        a,
        EdgeLabel::<()>::new(label),
        direction,
        range,
        &mut into,
    );
    assert_eq!(into, want);
    if label == 1 {
        let valued: Vec<(NodeId, u32)> = graph.edges_in_range(a, ROAD, direction, range).collect();
        let ends: Vec<NodeId> = valued.iter().map(|&(v, _)| v).collect();
        assert_eq!(ends, want);
        let mut down: Vec<(NodeId, u32)> = graph
            .edges_in_range(a, ROAD, direction, range)
            .rev()
            .collect();
        assert!(down.is_sorted_by(|x, y| x.0 >= y.0), "not descending");
        down.reverse();
        assert_eq!(down.iter().map(|&(v, _)| v).collect::<Vec<_>>(), want);
        // Taken from both ends in turn, the edges meet with none twice and none left out.
        let mut both = graph.edges_in_range(a, ROAD, direction, range);
        let (mut front, mut back) = (Vec::new(), Vec::new());
        // Bound: slice: each turn takes an edge from the range, or ends.
        for turn in 0.. {
            let edge = if turn % 3 == 2 {
                both.next_back()
            } else {
                both.next()
            };
            let Some((v, _)) = edge else {
                break;
            };
            if turn % 3 == 2 {
                back.push(v);
            } else {
                front.push(v);
            }
        }
        back.reverse();
        front.extend(back);
        assert_eq!(front, want, "both ends {at:?} {range:?}");
        for (v, value) in valued {
            let other = u32::try_from(v.index()).unwrap();
            let wanted = match direction {
                Direction::Incoming => km(other, node),
                Direction::Outgoing | Direction::Undirected => km(node, other),
            };
            assert_eq!(value, wanted);
        }
        assert_eq!(
            graph
                .edges_in_range(a, ROAD_AS_U64, direction, range)
                .count(),
            0
        );
    }
}

/// Checks the reads of every seventh node and of the hub, over a few ranges each.
fn check(graph: &Graph, model: &Model, nodes: u32, rng: &mut Rng) {
    for node in (0..nodes).step_by(7).chain([0]) {
        for label in 0..2 {
            for direction in [Direction::Outgoing, Direction::Incoming] {
                let at = (node, label, direction);
                check_one(graph, model, at, (Bound::Unbounded, Bound::Unbounded));
                for _ in 0..4 {
                    check_one(graph, model, at, some_range(rng, nodes));
                }
            }
        }
    }
}

/// Runs `steps` random writes over `nodes` nodes, checking the reads as it goes; returns how
/// many edges the hub has leaving it by `FOLLOWS`.
fn run(seed: u64, nodes: u32, steps: u32) -> u32 {
    let mut graph = Graph::new();
    graph.add_nodes(nodes).unwrap();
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
        let label = u16::try_from(rng.below(2)).unwrap();
        let (a, b) = (NodeId::new(source), NodeId::new(target));
        let key = (source, label, target);
        if rng.below(8) == 0 {
            let removed = if label == 0 {
                graph.remove_edge(a, b, FOLLOWS)
            } else {
                graph.remove_edge(a, b, ROAD)
            };
            if removed {
                let count = model.get_mut(&key).unwrap();
                *count -= 1;
                if *count == 0 {
                    model.remove(&key);
                }
            }
        } else {
            if label == 0 {
                graph.add_edge(a, b, FOLLOWS).unwrap();
            } else {
                graph
                    .add_edge_with_value(a, b, ROAD, km(source, target))
                    .unwrap();
            }
            *model.entry(key).or_default() += 1;
        }
        if step % 4_999 == 0 {
            check(&graph, &model, nodes, &mut rng);
        }
    }
    check(&graph, &model, nodes, &mut rng);
    graph.degree(NodeId::new(0), FOLLOWS, Direction::Outgoing)
}

#[test]
fn range_reads_match_the_model() {
    // Past 512 edges the hub's bucket is a hub of leaves, not an array.
    assert!(run(0x2545_F491_4F6C_DD1D, 64, 20_000) > 2_000);
    run(7, 5, 1_000);
    run(99, 400, 12_000);
}

#[test]
fn a_range_past_every_node_is_empty() {
    let mut graph = Graph::new();
    let nodes = graph.add_nodes(3).unwrap();
    graph
        .add_edge(nodes.start, NodeId::new(2), FOLLOWS)
        .unwrap();
    let a = nodes.start;
    let none = |r: (Bound<NodeId>, Bound<NodeId>)| {
        graph
            .neighbors_in_range(a, FOLLOWS, Direction::Outgoing, r)
            .is_empty()
    };
    assert!(none((
        Bound::Excluded(NodeId::new(u32::MAX)),
        Bound::Unbounded
    )));
    assert!(none((Bound::Unbounded, Bound::Excluded(NodeId::new(0)))));
    assert!(none((Bound::Included(NodeId::new(3)), Bound::Unbounded)));
    assert_eq!(
        graph.neighbors_in_range(
            a,
            FOLLOWS,
            Direction::Outgoing,
            NodeId::new(2)..=NodeId::new(2)
        ),
        [NodeId::new(2)]
    );
}
