//! The graph against a model: a multiset of edges.

#![expect(
    clippy::many_single_char_names,
    reason = "a model test's nodes and edges read best as u, v, l, e"
)]

use super::*;
use crate::neighbors::Neighbors;
use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn label(id: u16) -> Label {
    Label::new(id)
}

fn node(i: u32) -> NodeId {
    NodeId::new(i)
}

/// Label 1 carries 8-byte values, label 2 3-byte values, label 0 none.
fn value_of(l: u16, u: u32, v: u32) -> Vec<u8> {
    let x = (u64::from(u) << 32 | u64::from(v))
        .wrapping_mul(0x9E37_79B9_7F4A_7C15)
        .to_le_bytes();
    match l {
        1 => x.to_vec(),
        2 => x[..3].to_vec(),
        _ => Vec::new(),
    }
}

type Model = BTreeMap<(u32, u16, u32), u32>;

fn graph() -> Graph {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    g.declare_width(label(2), Width::new(3).unwrap()).unwrap();
    g
}

/// The model's edges out of and into each (node, label), unsorted.
type Ends = BTreeMap<(u32, u16), Vec<u32>>;

fn ends(model: &Model) -> (Ends, Ends) {
    let mut outs = Ends::new();
    let mut ins = Ends::new();
    for (&(u, l, v), &k) in model {
        for _ in 0..k {
            outs.entry((u, l)).or_default().push(v);
            ins.entry((v, l)).or_default().push(u);
        }
    }
    (outs, ins)
}

fn check(g: &Graph, model: &Model, n: u32) {
    let (outs, ins) = ends(model);
    for u in 0..n {
        for l in 0..3_u16 {
            for (direction, m) in [(Direction::Out, &outs), (Direction::In, &ins)] {
                let mut want = m.get(&(u, l)).cloned().unwrap_or_default();
                want.sort_unstable();
                check_bucket(g, (u, l, direction), &want);
            }
        }
        for (direction, m) in [(Direction::Out, &outs), (Direction::In, &ins)] {
            let mut got = g.edge_labels(node(u), direction);
            got.sort_unstable();
            let want: Vec<Label> = (0..3_u16)
                .filter(|&l| m.get(&(u, l)).is_some_and(|ends| !ends.is_empty()))
                .map(label)
                .collect();
            assert_eq!(got, want, "edge labels {u} {direction:?}");
            check_common(g, m, (u, (u + 1) % n), direction);
            for l in 0..3_u16 {
                assert_eq!(
                    g.has_edges(node(u), label(l), direction),
                    want.contains(&label(l))
                );
            }
        }
    }
}

/// The common neighbours of `u` and `v` by each label in `direction` are those the model's ends
/// `m` share.
fn check_common(g: &Graph, m: &Ends, (u, v): (u32, u32), direction: Direction) {
    let mut out = Vec::new();
    for l in 0..3_u16 {
        let ends = |x: u32| m.get(&(x, l)).cloned().unwrap_or_default();
        let theirs = ends(v);
        let mut want: Vec<NodeId> = ends(u)
            .into_iter()
            .filter(|t| theirs.contains(t))
            .map(node)
            .collect();
        want.sort_unstable();
        want.dedup();
        g.common_neighbors(node(u), node(v), label(l), direction, &mut out);
        assert_eq!(out, want, "common {u} {v} {l} {direction:?}");
    }
}

/// Every read of the bucket of `l` and `direction` at `u` lists `want` (ascending).
fn check_bucket(g: &Graph, (u, l, direction): (u32, u16, Direction), want: &[u32]) {
    let want_ids: Vec<NodeId> = want.iter().map(|&t| node(t)).collect();
    let mut got = Vec::new();
    g.sorted_neighbors(node(u), label(l), direction, &mut got);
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
        pairs.push((t.index(), val.to_vec()));
    });
    pairs.sort();
    let value = |t: u32| match direction {
        Direction::Out | Direction::Undirected => value_of(l, u, t),
        Direction::In => value_of(l, t, u),
    };
    let mut wanted: Vec<(u32, Vec<u8>)> = want.iter().map(|&t| (t, value(t))).collect();
    wanted.sort();
    assert_eq!(pairs, wanted, "values {u} {l} {direction:?}");
    assert_eq!(
        usize::try_from(g.degree(node(u), label(l), direction)).unwrap(),
        want.len()
    );
}

/// A random edge: often from one of two hubs, sometimes to one of four popular targets.
fn pick(rng: &mut Rng, step: u32, n: u32) -> (u32, u16, u32) {
    let below = |rng: &mut Rng, k: u64| u32::try_from(rng.below(k)).unwrap();
    let mut l = u16::try_from(rng.below(3)).unwrap();
    let u = if rng.below(3) == 0 {
        l = u16::try_from(step % 2).unwrap();
        below(rng, 2)
    } else {
        below(rng, u64::from(n))
    };
    let v = if rng.below(4) == 0 {
        below(rng, 3) + 4
    } else {
        below(rng, u64::from(n))
    };
    (u, l, v % n)
}

/// Removes a random edge of the model from both.
fn remove_one(g: &mut Graph, model: &mut Model, rng: &mut Rng) {
    let k = usize::try_from(rng.below(u64::try_from(model.len()).unwrap())).unwrap();
    let e = *model.keys().nth(k).unwrap();
    assert!(
        g.remove_edge(node(e.0), label(e.1), node(e.2)),
        "remove {e:?}"
    );
    let c = model.get_mut(&e).unwrap();
    *c -= 1;
    if *c == 0 {
        model.remove(&e);
        assert!(!g.contains_edge(node(e.0), label(e.1), node(e.2)));
    }
}

/// A random edge is in the graph exactly when it is in the model, with the model's value.
fn probe(g: &Graph, model: &Model, rng: &mut Rng, n: u32) {
    let e = (
        u32::try_from(rng.below(u64::from(n))).unwrap(),
        u16::try_from(rng.below(3)).unwrap(),
        u32::try_from(rng.below(u64::from(n))).unwrap(),
    );
    assert_eq!(
        g.contains_edge(node(e.0), label(e.1), node(e.2)),
        model.contains_key(&e),
        "{e:?}"
    );
    if model.contains_key(&e) {
        let want = value_of(e.1, e.0, e.2);
        let mut out = vec![0; want.len()];
        assert!(
            g.edge_value(node(e.0), label(e.1), node(e.2), &mut out)
                .unwrap()
        );
        assert_eq!(out, want);
    }
}

fn run(seed: u64, n: u32, steps: u32) {
    let mut g = graph();
    for _ in 0..n {
        g.add_node().unwrap();
    }
    let mut model = Model::new();
    let mut rng = Rng(seed);
    for step in 0..steps {
        let (u, l, v) = pick(&mut rng, step, n);
        if rng.below(4) == 0 && !model.is_empty() {
            remove_one(&mut g, &mut model, &mut rng);
        } else {
            g.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v))
                .unwrap();
            *model.entry((u, l, v)).or_default() += 1;
        }
        if step % 7 == 0 {
            probe(&g, &model, &mut rng, n);
        }
        if step % 40_000 == 39_999 {
            check(&g, &model, n);
        }
    }
    check(&g, &model, n);
    check_count(&g, model.values().map(|&k| u64::from(k)).sum());
    let g = Graph::open(g.into_memory()).unwrap();
    check(&g, &model, n);
    check_count(&g, model.values().map(|&k| u64::from(k)).sum());
}

/// The graph counts `want` edges, as it keeps them and as a walk of its buckets finds them.
fn check_count(g: &Graph, want: u64) {
    assert_eq!(g.edge_count(), want);
    assert_eq!(g.walked_count(), want);
}

#[test]
fn a_multiset_of_edges_with_values() {
    run(0x9E37_79B9_7F4A_7C15, 2000, 160_000);
}

#[test]
fn more_seeds() {
    for seed in [3_u64, 0xDEAD_BEEF, 0x0123_4567_89AB_CDEF, 77] {
        run(seed, 400, 40_000);
        run(seed ^ 0x55, 5, 3_000);
    }
}

#[test]
fn a_small_graph() {
    run(0x1234_5678_9ABC_DEF1, 60, 20_000);
}

#[test]
fn values_set_at_both_ends() {
    let mut g = graph();
    let nodes: Vec<NodeId> = (0..600).map(|_| g.add_node().unwrap()).collect();
    for &v in &nodes[1..] {
        g.add_edge(nodes[0], label(1), v).unwrap();
    }
    for &v in &nodes[1..] {
        assert!(
            g.set_edge_value(nodes[0], label(1), v, &u64::from(v.index()).to_le_bytes())
                .unwrap()
        );
    }
    for &v in &nodes[1..] {
        let mut out = [0; 8];
        assert!(g.edge_value(nodes[0], label(1), v, &mut out).unwrap());
        assert_eq!(u64::from_le_bytes(out), u64::from(v.index()));
        let mut seen = None;
        g.visit_values(v, label(1), Direction::In, |t, val| {
            seen = Some((t, val.to_vec()));
        });
        assert_eq!(
            seen,
            Some((nodes[0], u64::from(v.index()).to_le_bytes().to_vec()))
        );
    }
}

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
    g.sorted_neighbors(hub, label(2), Direction::Out, &mut out);
    assert_eq!(out, (1..=n).map(node).collect::<Vec<_>>());
    for t in (1..=n).step_by(97) {
        assert!(g.contains_edge(hub, label(2), node(t)));
        let mut v = vec![0; usize::from(width)];
        assert!(g.edge_value(hub, label(2), node(t), &mut v).unwrap());
        assert_eq!(v, value(t));
        assert!(g.remove_edge(hub, label(2), node(t)));
        assert!(!g.contains_edge(hub, label(2), node(t)));
    }
    g.sorted_neighbors(hub, label(2), Direction::Out, &mut out);
    assert_eq!(
        out,
        (1..=n)
            .filter(|t| (t - 1) % 97 != 0)
            .map(node)
            .collect::<Vec<_>>()
    );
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
    assert_eq!(g.add_edge(a, label(0), node(9)), Err(Error::UnknownNode));
    assert_eq!(g.degree(a, label(0), Direction::Out), 0);
    g.add_edge(a, label(1), a).unwrap();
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
        g.add_edge(hub, label(3), t).unwrap();
        *model.entry(t.index()).or_default() += 1;
    }
    let total: u32 = model.values().sum();
    assert_eq!(g.degree(hub, label(3), Direction::Out), total);
    let mut out = Vec::new();
    g.sorted_neighbors(hub, label(3), Direction::Out, &mut out);
    let want: Vec<NodeId> = model
        .iter()
        .flat_map(|(&t, &k)| (0..k).map(move |_| node(t)))
        .collect();
    assert_eq!(out, want);
    for (&t, &k) in &model {
        for left in (0..k).rev() {
            assert!(g.remove_edge(hub, label(3), node(t)), "{t} {left}");
            assert_eq!(g.contains_edge(hub, label(3), node(t)), left > 0);
            assert_eq!(g.degree(node(t), label(3), Direction::In), left);
        }
    }
    assert_eq!(g.degree(hub, label(3), Direction::Out), 0);
}

/// The edges out of `s` and into each of `ts`, with values, each sorted.
fn both_halves(g: &Graph, s: NodeId, ts: &[NodeId]) -> [Vec<(u32, Vec<u8>)>; 2] {
    let mut out = Vec::new();
    g.visit_values(s, label(1), Direction::Out, |t, v| {
        out.push((t.index(), v.to_vec()));
    });
    let mut into = Vec::new();
    for &t in ts {
        g.visit_values(t, label(1), Direction::In, |_, v| {
            into.push((t.index(), v.to_vec()));
        });
    }
    out.sort();
    into.sort();
    [out, into]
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
                g.remove_edge(s, label(1), t);
            }
            _ => {
                g.set_edge_value(s, label(1), t, &(round << 20).to_le_bytes())
                    .unwrap();
            }
        }
        let [out, into] = both_halves(&g, s, &ts);
        assert_eq!(out, into, "round {round}");
    }
}

mod batch;
mod between;
mod bulk;
mod count;
mod delete;
#[cfg(all(feature = "std", any(unix, windows)))]
mod file;
mod labels;
mod node_labels;
mod order;
mod postings;
mod shrink;
#[cfg(feature = "std")]
mod snapshot;
mod undirected;
mod valued;

#[test]
fn a_new_graph_lives_on_the_heap_and_moves_between_threads() {
    fn send<T: Send>(_: &T) {}
    let mut g = Graph::new();
    send(&g);
    assert_eq!(g.memory().size(), 1);
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    g.add_edge(a, label(1), b).unwrap();
    let copy = Graph::open(g.memory().clone()).unwrap();
    assert_eq!(copy.degree(a, label(1), Direction::Out), 1);
    assert_eq!(Graph::default().node_count(), 0);
}

#[test]
fn init_formats_an_empty_memory_and_opens_a_graph() {
    let mut g = Graph::init(HeapMemory::new()).unwrap();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    g.add_edge(a, label(1), b).unwrap();
    let g = Graph::init(g.into_memory()).unwrap();
    assert_eq!(g.degree(a, label(1), Direction::Out), 1);
    let mut other = HeapMemory::new();
    other.grow(1).unwrap();
    other.write(0, b"BTR\x01");
    assert!(matches!(Graph::init(other), Err(OpenError::NotAGraph)));
}

#[cfg(feature = "ic-stable-structures")]
#[test]
fn init_serves_a_canister_on_install_and_upgrade() {
    use ic_stable_structures::VectorMemory;
    use ic_stable_structures::memory_manager::{MemoryId, MemoryManager};
    let stable = VectorMemory::default();
    let manager = MemoryManager::init(stable.clone());
    let mut g = Graph::init(manager.get(MemoryId::new(0))).unwrap();
    let a = g.add_node().unwrap();
    g.add_edge(a, label(1), a).unwrap();
    drop(g);
    let manager = MemoryManager::init(stable);
    let g = Graph::init(manager.get(MemoryId::new(0))).unwrap();
    assert_eq!(g.degree(a, label(1), Direction::Out), 1);
}

#[test]
fn neighbors_are_walked_by_a_for_loop() {
    let mut g = Graph::new();
    let hub = g.add_node().unwrap();
    let others: Vec<NodeId> = (0..5).map(|_| g.add_node().unwrap()).collect();
    for &t in others.iter().rev() {
        g.add_edge(hub, Label::DEFAULT, t).unwrap();
    }
    let mut seen = Vec::new();
    for n in g.neighbors(hub, Label::DEFAULT, Direction::Out) {
        seen.push(n);
    }
    assert_eq!(seen, others);
    assert_eq!(
        g.neighbors(others[0], Label::DEFAULT, Direction::In).len(),
        1
    );
}

#[test]
fn remove_node_deletes_a_node_and_its_edges_in_one_call() {
    let mut g = Graph::new();
    let (a, b, c) = (
        g.add_node().unwrap(),
        g.add_node().unwrap(),
        g.add_node().unwrap(),
    );
    g.add_edge(a, Label::DEFAULT, b).unwrap();
    g.add_edge(c, Label::DEFAULT, a).unwrap();
    g.add_undirected_edge(a, label(2), c).unwrap();
    g.remove_node(a).unwrap();
    assert_eq!(g.node_state(a), Ok(NodeState::Deleted));
    assert_eq!(g.degree(b, Label::DEFAULT, Direction::In), 0);
    assert_eq!(g.degree(c, Label::DEFAULT, Direction::Out), 0);
    assert_eq!(g.degree(c, label(2), Direction::Undirected), 0);
    assert_eq!(g.remove_node(a), Err(Error::Deleted));
    assert_eq!(g.remove_node(NodeId::new(9)), Err(Error::UnknownNode));
}
