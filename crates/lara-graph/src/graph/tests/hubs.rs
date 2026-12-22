//! Hubs filled in order and scattered, and parallel edges across leaves and directories.

use super::*;
use crate::Error;
use crate::edge;
use crate::graph::EdgeLabel;
use core::ops::ControlFlow;

/// How a test adds a hub's edges.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Ascending,
    Scattered,
}

/// A hub of 65,536 edges with values of `width` bytes, added in order or scattered, reads back
/// sorted, and every 97th edge is found, read and removed.
fn fill_hub(width: u8, order: Order) {
    let mut g = Graph::new();
    g.declare_width(label(2), Width::new(width).unwrap())
        .unwrap();
    let hub = g.add_node().unwrap();
    let n = 65_536_u32;
    for _ in 0..n {
        g.add_node().unwrap();
    }
    let value = |t: u32| -> Vec<u8> {
        (0..width)
            .map(|k| u8::try_from((t + u32::from(k)) % 251).unwrap())
            .collect()
    };
    for i in 0..n {
        let t = if order == Order::Scattered {
            (i.wrapping_mul(40_503) % n) + 1
        } else {
            i + 1
        };
        g.add_edge_with(hub, label(2), node(t), &value(t)).unwrap();
    }
    let mut out = Vec::new();
    g.sorted_neighbors_inner(hub, label(2), Direction::Outgoing, &mut out);
    assert_eq!(out, (1..=n).map(node).collect::<Vec<_>>());
    check_down(&g, hub, n, &value);
    for t in (1..=n).step_by(97) {
        assert!(g.contains_edge_inner(hub, label(2), node(t)));
        let mut v = vec![0; usize::from(width)];
        assert!(g.edge_value_inner(hub, label(2), node(t), &mut v).unwrap());
        assert_eq!(v, value(t));
        assert!(g.remove_edge_inner(hub, label(2), node(t)));
        assert!(!g.contains_edge_inner(hub, label(2), node(t)));
    }
    g.sorted_neighbors_inner(hub, label(2), Direction::Outgoing, &mut out);
    assert_eq!(
        out,
        (1..=n)
            .filter(|t| (t - 1) % 97 != 0)
            .map(node)
            .collect::<Vec<_>>()
    );
}

/// The hub's edges read down from each of a few nodes to a few others, and the first few read
/// down from the top, are those it holds, highest first, with their values.
fn check_down(g: &Graph, hub: NodeId, n: u32, value: &dyn Fn(u32) -> Vec<u8>) {
    for (low, high) in [
        (0, u32::MAX),
        (1, n),
        (500, 40_000),
        (n / 2, n / 2),
        (7, 3),
        (n + 1, u32::MAX),
    ] {
        let mut got = Vec::new();
        g.visit_ordered::<()>(
            hub,
            (label(2), Direction::Outgoing),
            (node(low), node(high)),
            edge::Order::Descending,
            |t, v| {
                got.push((t, v.to_vec()));
                ControlFlow::Continue(())
            },
        );
        let want: Vec<(NodeId, Vec<u8>)> = (low.max(1)..=high.min(n))
            .rev()
            .map(|t| (node(t), value(t)))
            .collect();
        assert_eq!(got, want, "down from {high} to {low}");
    }
    let mut got = Vec::new();
    let stop = g.visit_ordered(
        hub,
        (label(2), Direction::Outgoing),
        (node(0), node(u32::MAX)),
        edge::Order::Descending,
        |t, _| {
            got.push(t);
            if got.len() == 3 {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        },
    );
    assert_eq!(stop, Some(()));
    assert_eq!(got, [node(n), node(n - 1), node(n - 2)]);
}

#[test]
fn hubs_filled_in_order_and_scattered() {
    for width in [0_u8, 8, 16] {
        fill_hub(width, Order::Ascending);
        fill_hub(width, Order::Scattered);
    }
}

#[test]
fn a_wrong_width_or_unknown_node_changes_nothing() {
    let mut g = graph();
    let a = g.add_node().unwrap();
    assert_eq!(
        g.add_edge_with(a, label(1), a, &[1, 2]),
        Err(Error::WrongWidth)
    );
    assert_eq!(
        g.add_edge_inner(a, label(0), node(9)),
        Err(Error::UnknownNode)
    );
    assert_eq!(g.degree_inner(a, label(0), Direction::Outgoing), 0);
    g.add_edge_inner(a, label(1), a).unwrap();
    assert_eq!(
        g.declare_width(label(1), Width::new(4).unwrap()),
        Err(Error::LabelInUse)
    );
    assert_eq!(g.declare_width(label(1), Width::new(8).unwrap()), Ok(()));
}

#[test]
fn parallel_edges_span_leaves_and_directories() {
    let mut g = Graph::new();
    g.declare_width(label(3), Width::new(16).unwrap()).unwrap();
    let hub = g.add_node().unwrap();
    let targets: Vec<NodeId> = (0..300).map(|_| g.add_node().unwrap()).collect();
    let copies = 300_u32;
    let mut rng = Rng(5);
    let mut model: BTreeMap<u32, u32> = BTreeMap::new();
    for _ in 0..targets.len() * usize::try_from(copies).unwrap() {
        let t = targets[usize::try_from(rng.below(300)).unwrap()];
        g.add_edge_inner(hub, label(3), t).unwrap();
        *model.entry(t.id()).or_default() += 1;
    }
    let total: u32 = model.values().sum();
    assert_eq!(g.degree_inner(hub, label(3), Direction::Outgoing), total);
    let mut out = Vec::new();
    g.sorted_neighbors_inner(hub, label(3), Direction::Outgoing, &mut out);
    let want: Vec<NodeId> = model
        .iter()
        .flat_map(|(&t, &k)| (0..k).map(move |_| node(t)))
        .collect();
    assert_eq!(out, want);
    for (&t, &k) in &model {
        for left in (0..k).rev() {
            assert!(g.remove_edge_inner(hub, label(3), node(t)), "{t} {left}");
            assert_eq!(g.contains_edge_inner(hub, label(3), node(t)), left > 0);
            assert_eq!(g.degree_inner(node(t), label(3), Direction::Incoming), left);
        }
    }
    assert_eq!(g.degree_inner(hub, label(3), Direction::Outgoing), 0);
}

/// Parallel edges of differing values: removing or rewriting one changes the same edge at both
/// ends, so that the edges out of a node and into its neighbours stay one multiset.
#[test]
fn parallel_edges_of_differing_values_stay_paired() {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    let s = g.add_node().unwrap();
    let ts: Vec<NodeId> = (0..40).map(|_| g.add_node().unwrap()).collect();
    let mut rng = Rng(9);
    for round in 0..4000_u64 {
        let t = ts[usize::try_from(rng.below(40)).unwrap()];
        match rng.below(4) {
            0 | 1 => g
                .add_edge_with(s, label(1), t, &round.to_le_bytes())
                .unwrap(),
            2 => {
                g.remove_edge_inner(s, label(1), t);
            }
            _ => {
                g.set_edge_value_inner(s, label(1), t, &(round << 20).to_le_bytes())
                    .unwrap();
            }
        }
        let [out, into] = both_halves(&g, s, &ts);
        assert_eq!(out, into, "round {round}");
    }
}

/// A hub of 65,536 edges loaded at once, leaf after leaf through many directories, reads back
/// sorted, from the bottom and from the top.
#[test]
fn hubs_loaded_at_once() {
    for width in [0_u8, 8, 16] {
        let mut g = Graph::new();
        g.declare_width(label(2), Width::new(width).unwrap())
            .unwrap();
        let hub = g.add_node().unwrap();
        let n = 65_536_u32;
        for _ in 0..n {
            g.add_node().unwrap();
        }
        let value = |t: u32| -> Vec<u8> {
            (0..width)
                .map(|k| u8::try_from((t + u32::from(k)) % 251).unwrap())
                .collect()
        };
        let values: Vec<Vec<u8>> = (1..=n).map(value).collect();
        let edges: Vec<edge::Edge<'_>> = (1..=n)
            .zip(&values)
            .map(|(t, v)| edge::Edge::with_inner(hub, label(2), node(t), v))
            .collect();
        g.bulk_load(&edges).unwrap();
        let mut out = Vec::new();
        g.sorted_neighbors_inner(hub, label(2), Direction::Outgoing, &mut out);
        assert_eq!(out, (1..=n).map(node).collect::<Vec<_>>());
        check_down(&g, hub, n, &value);
        assert!(Graph::open_checked(g.into_memory()).is_ok());
    }
}

const OUT: Direction = Direction::Outgoing;

/// The label of the hub's edges: 16-byte values make its leaves small, and so its directories
/// split soon.
const WIDE: EdgeLabel<[u8; 16]> = EdgeLabel::new(3);

/// A graph with a hub, and other nodes for its edges' other ends.
fn hub() -> (Graph, NodeId) {
    let mut g = Graph::new();
    g.declare_width(label(3), Width::new(16).unwrap()).unwrap();
    let hub = g.add_node().unwrap();
    g.add_nodes(1 << 16).unwrap();
    (g, hub)
}

fn target(rng: &mut Rng) -> NodeId {
    node(u32::try_from(rng.below(1 << 16)).unwrap() + 1)
}

/// Fills a hub until it takes no edge more, `next` choosing where each goes and how many of the
/// last go out before it: at every point, the edges that were said to go in did.
fn fill(mut next: impl FnMut(&mut Rng, u32) -> (NodeId, bool)) {
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    let (mut g, hub) = hub();
    // The most edges promised so far, counted from the first one added.
    let mut promised: u32 = 0;
    let mut levels = Vec::new();
    for added in 0.. {
        let room = g.edge_room(hub, WIDE, OUT);
        promised = promised.max(added + room);
        if levels.last() != Some(&room) {
            levels.push(room);
        }
        let (to, take) = next(&mut rng, added);
        match g.add_edge_with(hub, label(3), to, &[0; 16]) {
            Ok(()) => assert!(room > 0, "an edge with no room for it, at {added}"),
            Err(error) => {
                assert_eq!(error, Error::BucketFull);
                assert_eq!(room, 0);
                assert!(added >= promised, "{added} of {promised}");
                assert!(levels.len() > 10, "{levels:?}");
                return;
            }
        }
        if take {
            assert!(g.remove_edge_inner(hub, label(3), to));
        }
    }
}

#[test]
fn a_hub_takes_as_many_edges_as_it_says_scattered() {
    fill(|rng, _| (target(rng), rng.below(8) == 0));
}

#[test]
fn a_hub_takes_as_many_edges_as_it_says_in_one_place() {
    // Every edge at the end or the start: the same leaf splits again and again.
    fill(|_, added| (node(added % (1 << 16) + 1), false));
    fill(|_, added| (node((1 << 16) - added % (1 << 16)), false));
}

#[test]
fn a_node_that_is_not_live_takes_nothing() {
    let (mut g, hub) = hub();
    let follows: EdgeLabel = EdgeLabel::new(0);
    assert_eq!(g.edge_room(hub, follows, OUT), 14 * 8);
    assert_eq!(g.label_room(hub), 510);
    let beyond = node(u32::MAX);
    assert_eq!(
        (g.edge_room(beyond, follows, OUT), g.label_room(beyond)),
        (0, 0)
    );
    g.begin_delete(hub).unwrap();
    assert_eq!((g.edge_room(hub, follows, OUT), g.label_room(hub)), (0, 0));
}
