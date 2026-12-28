//! Reads, checked against the model: of one bucket, of the labels of a node's edges and their
//! counts, and of the neighbours two nodes share; and threads that share a graph to read it.

use super::*;
use crate::edge::Order;
use core::ops::ControlFlow;

/// The labels of `u`'s edges in `direction` are those the model's ends `m` hold for it.
pub(super) fn check_labels(g: &Graph, m: &Ends, u: u32, direction: Direction) {
    let mut got: Vec<Label> = g.edge_labels_inner(node(u), direction);
    got.sort_unstable();
    let want: Vec<Label> = (0..kinds(m))
        .filter(|&l| m.get(&(u, l)).is_some_and(|ends| !ends.is_empty()))
        .map(label)
        .collect();
    assert_eq!(got, want, "edge labels {u} {direction:?}");
    let mut degrees: Vec<(Label, usize)> = g
        .edge_degrees::<Label>(node(u))
        .into_iter()
        .filter(|&(_, d, _)| d == direction)
        .map(|(l, _, count)| (l, usize::try_from(count).unwrap()))
        .collect();
    degrees.sort_unstable();
    let counts: Vec<(Label, usize)> = (0..kinds(m))
        .filter_map(|l| {
            m.get(&(u, l))
                .filter(|ends| !ends.is_empty())
                .map(|ends| (label(l), ends.len()))
        })
        .collect();
    assert_eq!(degrees, counts, "edge degrees {u} {direction:?}");
    check_label_edges(g, u, direction, &want);
    for l in 0..kinds(m) {
        assert_eq!(
            g.has_edges_inner(node(u), label(l), direction),
            want.contains(&label(l))
        );
    }
}

/// One walk of `u`'s labels in `direction` finds `want` (ascending), and reads each label's
/// edges as the reads by label do.
fn check_label_edges(g: &Graph, u: u32, direction: Direction, want: &[Label]) {
    let mut found = Vec::new();
    g.label_edges(node(u), direction, &mut found);
    let labels: Vec<Label> = found.iter().map(LabelEdges::label_inner).collect();
    assert_eq!(labels, want, "label edges {u} {direction:?}");
    for edges in &found {
        let l = edges.label_inner();
        assert_eq!(edges.count(), g.degree_inner(node(u), l, direction));
        let (mut got, mut alone) = (Vec::new(), Vec::new());
        edges.visit(|t| got.push(t));
        g.visit(node(u), l, direction, |t| alone.push(t));
        assert_eq!(got, alone, "label edges visit {u} {l:?} {direction:?}");
        let from = got.get(1).copied().unwrap_or(node(0));
        let (mut got, mut alone) = (Vec::new(), Vec::new());
        edges.visit_ascending::<()>(from, |t, v| {
            got.push((t, v.to_vec()));
            ControlFlow::Continue(())
        });
        g.visit_ordered::<()>(
            node(u),
            (l, direction),
            (from, NodeId::new(u32::MAX)),
            Order::Ascending,
            |t, v| {
                alone.push((t, v.to_vec()));
                ControlFlow::Continue(())
            },
        );
        assert_eq!(got, alone, "label edges ascending {u} {l:?} {direction:?}");
        let till = got
            .len()
            .checked_sub(2)
            .and_then(|k| got.get(k))
            .map_or(from, |e| e.0);
        let mut within = Vec::new();
        g.visit_ordered::<()>(
            node(u),
            (l, direction),
            (from, till),
            Order::Ascending,
            |t, v| {
                within.push((t, v.to_vec()));
                ControlFlow::Continue(())
            },
        );
        got.retain(|e| e.0 <= till);
        assert_eq!(got, within, "edges within {u} {l:?} {direction:?}");
        let mut down = Vec::new();
        g.visit_ordered::<()>(
            node(u),
            (l, direction),
            (from, till),
            Order::Descending,
            |t, v| {
                down.push((t, v.to_vec()));
                ControlFlow::Continue(())
            },
        );
        assert!(down.windows(2).all(|w| w[0].0 >= w[1].0), "not descending");
        down.sort();
        within.sort();
        assert_eq!(down, within, "edges down within {u} {l:?} {direction:?}");
    }
}

/// The common neighbours of `u` and `v` by each label in `direction` are those the model's ends
/// `m` share.
pub(super) fn check_common(g: &Graph, m: &Ends, (u, v): (u32, u32), direction: Direction) {
    let mut out = Vec::new();
    for l in 0..kinds(m) {
        let ends = |x: u32| m.get(&(x, l)).cloned().unwrap_or_default();
        let theirs = ends(v);
        let mut want: Vec<NodeId> = ends(u)
            .into_iter()
            .filter(|t| theirs.contains(t))
            .map(node)
            .collect();
        want.sort_unstable();
        want.dedup();
        let side = |x| (node(x), label(l), direction);
        g.common_neighbors_inner(side(u), side(v), &mut out);
        assert_eq!(out, want, "common {u} {v} {l} {direction:?}");
    }
}

/// A read of many nodes at once, the `n` there are and one past them, in an order that repeats
/// some, lists for each what a read of that node alone does.
pub(super) fn check_each(g: &Graph, n: u32, l: Label) {
    let nodes: Vec<NodeId> = (0..=n).rev().chain(0..n.min(40)).map(node).collect();
    for direction in [Direction::Outgoing, Direction::Incoming] {
        let mut out = Neighbors::new();
        let mut ends = vec![7];
        g.neighbors_each(&nodes, l, direction, &mut out, &mut ends);
        assert_eq!(ends.len(), nodes.len());
        let mut start = 0;
        let mut alone = Neighbors::new();
        for (&u, &end) in nodes.iter().zip(&ends) {
            g.neighbors_into(u, l, direction, &mut alone);
            let got: Vec<NodeId> = (start..end).filter_map(|i| out.get(i)).collect();
            let want: Vec<NodeId> = alone.iter().collect();
            assert_eq!(got, want, "each {u:?} {l:?} {direction:?}");
            start = end;
        }
        assert_eq!(start, out.len());
    }
}

/// Every read of the bucket of `l` and `direction` at `u` lists `want` (ascending).
pub(super) fn check_bucket(g: &Graph, (u, l, direction): (u32, u16, Direction), want: &[u32]) {
    let want_ids: Vec<NodeId> = want.iter().map(|&t| node(t)).collect();
    let mut got = Vec::new();
    g.sorted_neighbors_inner(node(u), label(l), direction, &mut got);
    assert_eq!(got, want_ids, "sorted {u} {l} {direction:?}");
    let mut found = Neighbors::new();
    g.neighbors_into(node(u), label(l), direction, &mut found);
    assert_eq!(found.len(), want.len(), "neighbors {u} {l} {direction:?}");
    let by_index: Vec<NodeId> = (0..found.len()).filter_map(|i| found.get(i)).collect();
    got = found.iter().collect();
    assert_eq!(got, by_index, "neighbors {u} {l} {direction:?}");
    got.sort_unstable();
    assert_eq!(got, want_ids, "neighbors {u} {l} {direction:?}");
    let mut visited = Vec::new();
    g.visit(node(u), label(l), direction, |t| visited.push(t));
    visited.sort_unstable();
    assert_eq!(visited, want_ids, "visit {u} {l} {direction:?}");
    let mut pairs = Vec::new();
    g.visit_values(node(u), label(l), direction, |t, val| {
        pairs.push((t.id(), val.to_vec()));
    });
    pairs.sort();
    let value = |t: u32| match direction {
        Direction::Outgoing | Direction::Undirected => value_of(l, u, t),
        Direction::Incoming => value_of(l, t, u),
    };
    let mut wanted: Vec<(u32, Vec<u8>)> = want.iter().map(|&t| (t, value(t))).collect();
    wanted.sort();
    assert_eq!(pairs, wanted, "values {u} {l} {direction:?}");
    assert_eq!(
        usize::try_from(g.degree_inner(node(u), label(l), direction)).unwrap(),
        want.len()
    );
}

/// With `std`, threads share a graph and read it at once, each with its own room.
#[cfg(feature = "std")]
#[test]
fn threads_read_one_graph() {
    let mut g = graph();
    for _ in 0..64 {
        g.add_node().unwrap();
    }
    for t in 1..64 {
        for _ in 0..t {
            g.add_edge_inner(node(0), label(0), node(t)).unwrap();
        }
    }
    let g = &g;
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(move || {
                for t in 1..64_u32 {
                    let mut out = Vec::new();
                    g.sorted_neighbors_inner(node(0), label(0), Direction::Outgoing, &mut out);
                    assert_eq!(out.len(), 63 * 64 / 2);
                    assert_eq!(g.degree_inner(node(t), label(0), Direction::Incoming), t);
                }
            });
        }
    });
}

/// Common neighbours of a hub and nodes with far fewer edges, which look their targets up in the
/// hub's bucket, agree with the model: targets present once or many times, absent, below and
/// above the hub's, an end with no edges, and one just short of the ratio that reads both whole.
#[test]
fn common_neighbors_of_a_hub_and_small_nodes() {
    let mut g = graph();
    for _ in 0..3600 {
        g.add_node().unwrap();
    }
    let mut model = Model::new();
    let mut add = |g: &mut Graph, u: u32, v: u32| {
        g.add_edge_inner(node(u), label(0), node(v)).unwrap();
        *model.entry((u, 0, v)).or_default() += 1;
    };
    for v in (10..3010).rev() {
        add(&mut g, 0, v);
        if v % 97 == 0 {
            add(&mut g, 0, v);
        }
    }
    for v in [3500, 12, 5, 2999, 12, 500, 3010, 9] {
        add(&mut g, 1, v);
    }
    for v in 0..190 {
        add(&mut g, 3, v * 17 % 3600);
    }
    let (outs, ins) = ends(&model);
    for (u, v) in [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 1), (1, 1)] {
        check_common(&g, &outs, (u, v), Direction::Outgoing);
        check_common(&g, &ins, (u, v), Direction::Incoming);
    }
}

/// Common neighbours of nodes of every few edges, whose lists end within, at and just past the
/// blocks a list is searched by, agree with the model, parallel edges on either side or both.
#[test]
fn common_neighbors_of_lists_that_end_anywhere_in_a_block() {
    let mut g = graph();
    for _ in 0..200 {
        g.add_node().unwrap();
    }
    let mut model = Model::new();
    let degrees = [1, 2, 7, 8, 15, 16, 17, 31, 32, 33, 47, 48, 49, 64];
    for (u, degree) in (0..).zip(degrees) {
        for i in 0..degree {
            // Spread over 100 targets, each node's own way; every fifth edge is doubled.
            let v = 100 + (i * 37 + u * 11) % 100;
            for _ in 0..=u32::from(i % 5 == u % 5) {
                g.add_edge_inner(node(u), label(0), node(v)).unwrap();
                *model.entry((u, 0, v)).or_default() += 1;
            }
        }
    }
    let (outs, ins) = ends(&model);
    for u in 0..14 {
        for v in 0..14 {
            check_common(&g, &outs, (u, v), Direction::Outgoing);
        }
        check_common(&g, &ins, (100 + u, 150), Direction::Incoming);
    }
}

/// Looking up runs of near targets in a hub, many to a leaf, finds what the model holds: in its
/// leaves' sorted parts and in their tails, on both sides of a leaf's fence, and a target with
/// more edges than a leaf holds, before it, at it and after it.
#[test]
fn common_neighbors_come_through_a_hub() {
    let mut g = graph();
    for _ in 0..8010 {
        g.add_node().unwrap();
    }
    let mut model = Model::new();
    let mut add = |g: &mut Graph, u: u32, v: u32| {
        g.add_edge_inner(node(u), label(0), node(v)).unwrap();
        *model.entry((u, 0, v)).or_default() += 1;
    };
    for i in 0..4000 {
        add(&mut g, 0, i * 1237 % 4000 * 2);
    }
    for _ in 0..2500 {
        add(&mut g, 0, 5001);
    }
    // Late odd targets, left in the tails of their leaves.
    for i in 0..60 {
        add(&mut g, 0, i * 7919 % 4000 * 2 + 1);
    }
    for u in 1..41 {
        let from = (u - 1) * 200;
        for v in from..from + 200 {
            add(&mut g, u, v);
        }
    }
    for v in (4990..5012).chain([0, 7999, 8000, 8009]) {
        add(&mut g, 41, v);
    }
    let (outs, _) = ends(&model);
    for u in 1..42 {
        check_common(&g, &outs, (0, u), Direction::Outgoing);
    }
}

/// A node whose out- and in-edges of one valued label first share a packed list, an inline head
/// there too wide for half the record, lays both heads in the record once each moves its edges
/// out, and its edges read as before, through more inserts and removals.
#[test]
fn heads_of_a_list_of_two_move_into_the_record() {
    let mut g = graph();
    for _ in 0..16 {
        g.add_node().unwrap();
    }
    let mut model = Model::new();
    let add = |g: &mut Graph, model: &mut Model, u: u32, v: u32| {
        g.add_edge_with(node(u), label(1), node(v), &[7_u8; 8])
            .unwrap();
        *model.entry((u, 1, v)).or_default() += 1;
    };
    add(&mut g, &mut model, 0, 1);
    add(&mut g, &mut model, 2, 0);
    for v in 3..9 {
        add(&mut g, &mut model, 0, v);
    }
    for u in 9..15 {
        add(&mut g, &mut model, u, 0);
    }
    let check = |g: &Graph, model: &Model| {
        let (outs, ins) = ends(model);
        for (m, direction) in [(&outs, Direction::Outgoing), (&ins, Direction::Incoming)] {
            let mut want = m.get(&(0, 1)).cloned().unwrap_or_default();
            want.sort_unstable();
            let mut got = Vec::new();
            g.sorted_neighbors_inner(node(0), label(1), direction, &mut got);
            let got: Vec<u32> = got.iter().map(|t| t.id()).collect();
            assert_eq!(got, want, "{direction:?}");
            let mut seen = Vec::new();
            g.visit(node(0), label(1), direction, |t| seen.push(t.id()));
            seen.sort_unstable();
            assert_eq!(seen, want, "visit {direction:?}");
        }
    };
    check(&g, &model);
    add(&mut g, &mut model, 0, 15);
    add(&mut g, &mut model, 15, 0);
    check(&g, &model);
    for (u, v) in [(0, 3), (9, 0), (0, 1), (2, 0)] {
        assert!(g.remove_edge_inner(node(u), label(1), node(v)));
        model.remove(&(u, 1, v));
    }
    check(&g, &model);
}

/// A range read of a hub with roots begins in the leaf its lower bound belongs in also when the
/// bound is the last target of its leaf and the next leaf begins at the next node.
#[test]
fn a_range_read_from_the_last_target_of_a_leaf_finds_it() {
    const EDGES: u32 = 300_000;
    let mut g = Graph::new();
    let hub = g.add_node().unwrap();
    g.add_nodes(EDGES).unwrap();
    let liked = EdgeLabel::new(1);
    for i in 1..=EDGES {
        g.add_edge(hub, node(i), liked).unwrap();
    }
    for from in 1..EDGES {
        let got = g.neighbors_in_range(hub, liked, Direction::Outgoing, node(from)..node(from + 2));
        let want: Vec<NodeId> = (from..(from + 2).min(EDGES + 1)).map(node).collect();
        assert_eq!(got, want, "from {from}");
    }
    // Edges to one target that fill leaves of their own: a read from that target begins in the
    // first leaf holding one, before the leaves whose fences are the target itself.
    let many = EDGES / 2;
    for _ in 0..4000 {
        g.add_edge(hub, node(many), liked).unwrap();
    }
    let got = g.neighbors_in_range(hub, liked, Direction::Outgoing, node(many)..node(many + 1));
    assert_eq!(got.len(), 4001);
}

/// A range read of a hub with roots over its directories begins in the leaf its lower bound
/// belongs in, whichever directory and root that leaf is under: it finds the same edges as the
/// whole read, cut to the range.
#[test]
fn a_range_read_lands_in_any_directory_of_a_hub_with_roots() {
    const EDGES: u32 = 300_000;
    let mut g = Graph::new();
    let hub = g.add_node().unwrap();
    g.add_nodes(2 * EDGES).unwrap();
    let liked = EdgeLabel::new(1);
    // Every other node, so that a bound can fall between two targets.
    for i in 0..EDGES {
        g.add_edge(hub, node(1 + 2 * i), liked).unwrap();
    }
    let all = g.sorted_neighbors(hub, liked, Direction::Outgoing);
    assert_eq!(all.len(), usize::try_from(EDGES).unwrap());
    let mut bytes = Vec::new();
    let mut from = 0_u32;
    while from <= 2 * EDGES + 2 {
        let got = g.neighbors_in_range(hub, liked, Direction::Outgoing, node(from)..node(from + 9));
        let want: Vec<NodeId> = all
            .iter()
            .copied()
            .filter(|t| (from..from + 9).contains(&t.id()))
            .take(9)
            .collect();
        assert_eq!(got, want, "from {from}");
        // Counting the edges to one node comes down to its leaf the same way.
        let there = usize::from(from % 2 == 1 && from < 2 * EDGES);
        let counted = g.edges_between(
            hub,
            liked.label(),
            Direction::Outgoing,
            node(from),
            &mut bytes,
        );
        assert_eq!(counted, there, "edges to {from}");
        // Steps that are not a multiple of a leaf's size, to land in the middle of leaves, at
        // their first targets and at their last.
        from += 997;
    }
    let tail = g.neighbors_in_range(hub, liked, Direction::Outgoing, node(2 * EDGES - 5)..);
    assert_eq!(tail, all[all.len() - 3..]);
}

/// Every length of a node's list of labels up to a tree of several leaves is listed whole, each
/// label with its count, as labels come and as they go.
#[test]
fn labels_are_listed_at_every_length() {
    const KINDS: u16 = 420;
    let mut g = Graph::new();
    let [s, t] = [g.add_node().unwrap(), g.add_node().unwrap()];
    let fan = |id: u16| {
        if id.is_multiple_of(7) {
            40
        } else {
            u32::from(id % 3) + 1
        }
    };
    let mut want = BTreeMap::new();
    let listed = |g: &Graph, want: &BTreeMap<u16, u32>| {
        let out = g.edge_degrees::<Label>(s);
        assert!(out.iter().all(|&(_, d, _)| d == Direction::Outgoing));
        let mut got: Vec<(Label, u32)> = out.iter().map(|&(l, _, n)| (l, n)).collect();
        got.sort_unstable();
        let mut all: Vec<(Label, u32)> = want.iter().map(|(&id, &n)| (label(id), n)).collect();
        all.sort_unstable();
        assert_eq!(got, all);
    };
    // 211 is prime to 420: every label once, out of order.
    let order = || (0..KINDS).map(|k| u16::try_from(u32::from(k) * 211 % 420 + 1).unwrap());
    for id in order() {
        for _ in 0..fan(id) {
            g.add_edge_inner(s, label(id), t).unwrap();
        }
        want.insert(id, fan(id));
        listed(&g, &want);
    }
    for id in order() {
        assert_eq!(g.remove_edges_between_inner(s, label(id), t), fan(id));
        want.remove(&id);
        listed(&g, &want);
    }
}
