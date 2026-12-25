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

/// The labels the ends `m` might hold: at least the three most runs use.
fn kinds(m: &Ends) -> u16 {
    m.keys().map(|&(_, l)| l + 1).max().unwrap_or(0).max(3)
}

fn check(g: &Graph, model: &Model, n: u32) {
    let (outs, ins) = ends(model);
    let top = kinds(&outs).max(kinds(&ins));
    for u in 0..n {
        for l in 0..top {
            for (direction, m) in [(Direction::Outgoing, &outs), (Direction::Incoming, &ins)] {
                let mut want = m.get(&(u, l)).cloned().unwrap_or_default();
                want.sort_unstable();
                adjacency::check_bucket(g, (u, l, direction), &want);
            }
        }
        for (direction, m) in [(Direction::Outgoing, &outs), (Direction::Incoming, &ins)] {
            adjacency::check_labels(g, m, u, direction);
            adjacency::check_common(g, m, (u, (u + 1) % n), direction);
        }
    }
    for l in 0..top {
        adjacency::check_each(g, n, label(l));
    }
}

/// A random edge: often from one of two hubs, sometimes to one of four popular targets.
fn pick(rng: &mut Rng, step: u32, (n, kinds): (u32, u64)) -> (u32, u16, u32) {
    let below = |rng: &mut Rng, k: u64| u32::try_from(rng.below(k)).unwrap();
    let mut l = u16::try_from(rng.below(kinds)).unwrap();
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
        g.remove_edge_inner(node(e.0), label(e.1), node(e.2)),
        "remove {e:?}"
    );
    let c = model.get_mut(&e).unwrap();
    *c -= 1;
    if *c == 0 {
        model.remove(&e);
        assert!(!g.contains_edge_inner(node(e.0), label(e.1), node(e.2)));
    }
}

/// A random edge is in the graph exactly when it is in the model, with the model's value.
fn probe(g: &Graph, model: &Model, rng: &mut Rng, (n, kinds): (u32, u64)) {
    let e = (
        u32::try_from(rng.below(u64::from(n))).unwrap(),
        u16::try_from(rng.below(kinds)).unwrap(),
        u32::try_from(rng.below(u64::from(n))).unwrap(),
    );
    assert_eq!(
        g.contains_edge_inner(node(e.0), label(e.1), node(e.2)),
        model.contains_key(&e),
        "{e:?}"
    );
    if model.contains_key(&e) {
        let want = value_of(e.1, e.0, e.2);
        let mut out = vec![0; want.len()];
        assert!(
            g.edge_value_inner(node(e.0), label(e.1), node(e.2), &mut out)
                .unwrap()
        );
        assert_eq!(out, want);
    }
}

fn run(seed: u64, n: u32, steps: u32) {
    run_with(seed, (n, 3), steps);
}

/// Runs `steps` random changes over `n` nodes and `kinds` labels against a model.
fn run_with(seed: u64, (n, kinds): (u32, u64), steps: u32) {
    let mut g = graph();
    for _ in 0..n {
        g.add_node().unwrap();
    }
    let mut model = Model::new();
    let mut rng = Rng(seed);
    for step in 0..steps {
        let (u, l, v) = pick(&mut rng, step, (n, kinds));
        if rng.below(4) == 0 && !model.is_empty() {
            remove_one(&mut g, &mut model, &mut rng);
        } else {
            g.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v))
                .unwrap();
            *model.entry((u, l, v)).or_default() += 1;
        }
        if step % 7 == 0 {
            probe(&g, &model, &mut rng, (n, kinds));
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
    assert_eq!(g.edge_count_inner(), want);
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
fn many_labels() {
    for seed in [5_u64, 0xFEED_FACE] {
        run_with(seed, (40, 300), 60_000);
        run_with(seed ^ 0x77, (12, 70), 30_000);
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
        g.add_edge_inner(nodes[0], label(1), v).unwrap();
    }
    for &v in &nodes[1..] {
        assert!(
            g.set_edge_value_inner(nodes[0], label(1), v, &u64::from(v.id()).to_le_bytes())
                .unwrap()
        );
    }
    for &v in &nodes[1..] {
        let mut out = [0; 8];
        assert!(g.edge_value_inner(nodes[0], label(1), v, &mut out).unwrap());
        assert_eq!(u64::from_le_bytes(out), u64::from(v.id()));
        let mut seen = None;
        g.visit_values(v, label(1), Direction::Incoming, |t, val| {
            seen = Some((t, val.to_vec()));
        });
        assert_eq!(
            seen,
            Some((nodes[0], u64::from(v.id()).to_le_bytes().to_vec()))
        );
    }
}

/// The edges out of `s` and into each of `ts`, with values, each sorted.
fn both_halves(g: &Graph, s: NodeId, ts: &[NodeId]) -> [Vec<(u32, Vec<u8>)>; 2] {
    let mut out = Vec::new();
    g.visit_values(s, label(1), Direction::Outgoing, |t, v| {
        out.push((t.id(), v.to_vec()));
    });
    let mut into = Vec::new();
    for &t in ts {
        g.visit_values(t, label(1), Direction::Incoming, |_, v| {
            into.push((t.id(), v.to_vec()));
        });
    }
    out.sort();
    into.sort();
    [out, into]
}

mod adjacency;
mod among;
mod batch;
mod between;
mod bulk;
mod count;
mod delete;
#[cfg(all(feature = "std", any(unix, windows)))]
mod file;
mod hubs;
mod layout;
mod node_labels;
mod order;
mod postings;
mod shrink;
mod undirected;
mod valued;

#[test]
fn a_new_graph_lives_on_the_heap_and_moves_between_threads() {
    fn send<T: Send>(_: &T) {}
    let mut g = Graph::new();
    send(&g);
    assert_eq!(g.memory().size(), 1);
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    g.add_edge_inner(a, label(1), b).unwrap();
    let copy = Graph::open(g.memory().clone()).unwrap();
    assert_eq!(copy.degree_inner(a, label(1), Direction::Outgoing), 1);
    assert_eq!(Graph::default().node_count_inner(), 0);
}

#[test]
fn init_formats_an_empty_memory_and_opens_a_graph() {
    let mut g = Graph::init(HeapMemory::new()).unwrap();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    g.add_edge_inner(a, label(1), b).unwrap();
    let g = Graph::init(g.into_memory()).unwrap();
    assert_eq!(g.degree_inner(a, label(1), Direction::Outgoing), 1);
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
    g.add_edge_inner(a, label(1), a).unwrap();
    drop(g);
    let manager = MemoryManager::init(stable);
    let g = Graph::init(manager.get(MemoryId::new(0))).unwrap();
    assert_eq!(g.degree_inner(a, label(1), Direction::Outgoing), 1);
}

#[test]
fn neighbors_are_walked_by_a_for_loop() {
    let mut g = Graph::new();
    let hub = g.add_node().unwrap();
    let others: Vec<NodeId> = (0..5).map(|_| g.add_node().unwrap()).collect();
    for &t in others.iter().rev() {
        g.add_edge_inner(hub, Label::DEFAULT, t).unwrap();
    }
    let mut seen = Vec::new();
    for n in g.neighbors_inner(hub, Label::DEFAULT, Direction::Outgoing) {
        seen.push(n);
    }
    assert_eq!(seen, others);
    assert_eq!(
        g.neighbors_inner(others[0], Label::DEFAULT, Direction::Incoming)
            .len(),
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
    g.add_edge_inner(a, Label::DEFAULT, b).unwrap();
    g.add_edge_inner(c, Label::DEFAULT, a).unwrap();
    g.add_undirected_edge_inner(a, label(2), c).unwrap();
    g.remove_node(a).unwrap();
    assert_eq!(g.node_state(a), Ok(NodeState::Deleted));
    assert_eq!(g.degree_inner(b, Label::DEFAULT, Direction::Incoming), 0);
    assert_eq!(g.degree_inner(c, Label::DEFAULT, Direction::Outgoing), 0);
    assert_eq!(g.degree_inner(c, label(2), Direction::Undirected), 0);
    assert_eq!(g.remove_node(a), Err(Error::Deleted));
    assert_eq!(g.remove_node(NodeId::new(9)), Err(Error::UnknownNode));
}

/// A saved graph whose header names a label table page, node label postings, a column and node
/// pages, and a page id past every page it made.
fn saved_with_pages() -> (HeapMemory, u64) {
    let mut g = Graph::new();
    g.add_nodes_inner(300).unwrap();
    g.declare_width(label(5000), Width::new(4).unwrap())
        .unwrap();
    let column = crate::node::columns::Column::new(0);
    g.declare_column(column, 8).unwrap();
    g.set_node_value(NodeId::new(7), column, &[1; 8]).unwrap();
    g.add_node_label(NodeId::new(7), crate::NodeLabel::new(1))
        .unwrap();
    let memory = g.into_memory();
    let mut minted = [0; 8];
    memory.read(8, &mut minted);
    (memory, u64::from_le_bytes(minted))
}

/// Opening `memory` is refused as corrupt, not read out of bounds.
fn refused_as_corrupt(memory: HeapMemory) {
    assert!(matches!(Graph::open(memory), Err(OpenError::Corrupt)));
}

#[test]
fn open_accepts_the_page_lists_it_saved() {
    let (memory, _) = saved_with_pages();
    let g = Graph::open(memory).unwrap();
    assert_eq!(g.node_count_inner(), 300);
}

#[test]
fn open_refuses_a_label_table_page_it_never_made() {
    let (mut memory, minted) = saved_with_pages();
    let mut list = [0; 64];
    memory.read(4032, &mut list);
    let taken = list
        .as_chunks::<4>()
        .0
        .iter()
        .position(|id| *id != [0; 4])
        .unwrap();
    let at = 4032 + 4 * u64::try_from(taken).unwrap();
    memory.write(at, &u32::try_from(minted).unwrap().to_le_bytes());
    refused_as_corrupt(memory);
}

#[test]
fn open_refuses_a_root_it_never_made() {
    let (memory, minted) = saved_with_pages();
    // The postings' root, then the columns'.
    for at in [1024, 1032] {
        let mut root = [0; 8];
        memory.read(at, &mut root);
        assert_ne!(u64::from_le_bytes(root), 0);
        for bad in [minted * 4096, 4096 + 8] {
            let mut copy = memory.clone();
            copy.write(at, &bad.to_le_bytes());
            refused_as_corrupt(copy);
        }
    }
}

#[test]
fn open_refuses_a_node_table_or_page_it_never_made() {
    let (memory, minted) = saved_with_pages();
    let mut root = [0; 8];
    memory.read(8 + 8 * 4, &mut root);
    let root = u64::from_le_bytes(root);
    let mut table = [0; 4];
    memory.read(root * 4096, &mut table);
    let table = u64::from(u32::from_le_bytes(table));
    let past = u32::try_from(minted).unwrap().to_le_bytes();
    for at in [root * 4096, table * 4096 + 4] {
        let mut copy = memory.clone();
        copy.write(at, &past);
        refused_as_corrupt(copy);
    }
}

/// A hub's cursor stops once its fuel is spent, before the hub's last leaf: what bounds a read
/// of a memory opened on trust that names one leaf over and over.
#[test]
fn a_hub_read_stops_once_its_fuel_is_spent() {
    let mut g = Graph::new();
    let hub = g.add_node().unwrap();
    for _ in 0..6000 {
        let v = g.add_node().unwrap();
        g.add_edge_inner(hub, label(0), v).unwrap();
    }
    let bucket = g
        .bucket(hub, Key::new(label(0), Direction::Outgoing))
        .unwrap();
    let all = crate::bucket::read::leaves_read(bucket, &g.store, u64::MAX);
    assert!(all > 2);
    assert_eq!(crate::bucket::read::leaves_read(bucket, &g.store, 2), 2);
}
