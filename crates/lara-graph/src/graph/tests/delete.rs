//! Deleting nodes, step by step, against the model.

use super::*;
use crate::low_level::{LowLevel, LowLevelMut};
use crate::node::Progress;
use crate::{EdgeLabel, NodeLabel, Property};

/// Deletes `d` from the model: every edge at it goes.
fn delete_in_model(model: &mut Model, d: u32) {
    model.retain(|&(u, _, v), _| u != d && v != d);
}

/// Reads back how many of each edge at `d` the graph still holds, into the model, returning
/// how many there are in all.
fn reread(g: &Graph, model: &mut Model, d: u32) -> u32 {
    let mut left = 0_u32;
    model.retain(|&(a, lab, b), c| {
        if a != d && b != d {
            return true;
        }
        let mut out = Vec::new();
        g.sorted_neighbors_inner(node(a), label(lab), Direction::Outgoing, &mut out);
        let have = u32::try_from(out.iter().filter(|&&t| t == node(b)).count()).unwrap();
        *c = have;
        left += have;
        have > 0
    });
    left
}

/// The nodes being deleted and those deleted.
#[derive(Default)]
struct Deletions {
    deleting: Vec<u32>,
    deleted: Vec<u32>,
}

impl Deletions {
    /// Begins deleting a random node of `n`: a live node is being deleted after, one being
    /// deleted stays so, and a deleted one is refused.
    fn begin(&mut self, g: &mut Graph, rng: &mut Rng, n: u32) {
        let d = u32::try_from(rng.below(u64::from(n))).unwrap();
        let before = g.node_state(node(d)).unwrap();
        let got = g.begin_delete(node(d));
        match before {
            NodeState::Live => {
                got.unwrap();
                self.deleting.push(d);
            }
            NodeState::Deleting => got.unwrap(),
            NodeState::Deleted => assert_eq!(got, Err(Error::Deleted)),
        }
        assert_ne!(g.node_state(node(d)).unwrap(), NodeState::Live);
    }

    /// A step of deleting one of the nodes being deleted, by a random budget, checked against
    /// the model: done once its edges fit the budget, else short of them by just the budget.
    fn step(&mut self, g: &mut Graph, model: &mut Model, rng: &mut Rng) {
        let k = usize::try_from(rng.below(u64::try_from(self.deleting.len()).unwrap())).unwrap();
        let d = self.deleting[k];
        let budget = u32::try_from(rng.below(40)).unwrap();
        let total: u32 = model
            .iter()
            .filter(|&(&(a, _, b), _)| a == d || b == d)
            .map(|(_, &c)| c)
            .sum();
        match g.delete_step(node(d), budget).unwrap() {
            Progress::Done => {
                assert!(total <= budget, "{d} had {total} edges, budget {budget}");
                delete_in_model(model, d);
                self.deleting.swap_remove(k);
                self.deleted.push(d);
                assert_eq!(g.node_state(node(d)).unwrap(), NodeState::Deleted);
                assert_eq!(g.delete_step(node(d), 1), Err(Error::NotDeleting));
            }
            Progress::Remaining => {
                assert!(total > 0);
                assert_eq!(g.node_state(node(d)).unwrap(), NodeState::Deleting);
                // Which of the node's edges went is up to the graph: read them back.
                let left = reread(g, model, d);
                assert_eq!(left + budget.min(total), total, "{d}");
            }
        }
    }

    /// Takes one of the deleted nodes into use again: it has no edges, and takes new ones.
    fn reuse(&mut self, g: &mut Graph, rng: &mut Rng) {
        let k = usize::try_from(rng.below(u64::try_from(self.deleted.len()).unwrap())).unwrap();
        let d = self.deleted.swap_remove(k);
        g.reuse_node(node(d)).unwrap();
        assert_eq!(g.node_state(node(d)).unwrap(), NodeState::Live);
        assert_eq!(g.edge_degrees::<Label>(node(d)), []);
        assert_eq!(g.reuse_node(node(d)), Err(Error::NotDeleted));
    }

    /// Why an edge between `u` and `v` is refused, if it is: a deleted end wins over one being
    /// deleted.
    fn refusal(&self, u: u32, v: u32) -> Option<Error> {
        let either = |nodes: &[u32]| nodes.contains(&u) || nodes.contains(&v);
        if either(&self.deleted) {
            Some(Error::Deleted)
        } else if either(&self.deleting) {
            Some(Error::Deleting)
        } else {
            None
        }
    }

    /// Adds an edge, or sees it refused.
    fn add(&self, g: &mut Graph, model: &mut Model, (u, l, v): (u32, u16, u32)) {
        let got = g.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v));
        if let Some(e) = self.refusal(u, v) {
            assert_eq!(got, Err(e));
        } else {
            got.unwrap();
            *model.entry((u, l, v)).or_default() += 1;
        }
    }

    /// Whether another node may begin deleting, leaving a few of `n` live.
    fn room(&self, n: u32) -> bool {
        self.deleting.len() + self.deleted.len() + 2 < usize::try_from(n).unwrap()
    }

    /// Each node keeps its state.
    fn kept(&self, g: &Graph) {
        for &d in &self.deleted {
            assert_eq!(g.node_state(node(d)).unwrap(), NodeState::Deleted);
        }
        for &d in &self.deleting {
            assert_eq!(g.node_state(node(d)).unwrap(), NodeState::Deleting);
        }
    }
}

/// Adds, removes and deletes nodes at random: an edge to a node being deleted or deleted is
/// refused, a step removes at most its budget, and a deleted node has no edges, nor has it any
/// when it is taken into use again.
fn run_deleting(seed: u64, n: u32, steps: u32) {
    let mut g = graph();
    for _ in 0..n {
        g.add_node().unwrap();
    }
    let mut model = Model::new();
    let mut rng = Rng(seed);
    let mut deletions = Deletions::default();
    for step in 0..steps {
        let edge = pick(&mut rng, step, (n, 3));
        let roll = rng.below(1024);
        if roll == 0 && deletions.room(n) {
            deletions.begin(&mut g, &mut rng, n);
        } else if roll == 1 && !deletions.deleted.is_empty() {
            deletions.reuse(&mut g, &mut rng);
        } else if roll < 64 && !deletions.deleting.is_empty() {
            deletions.step(&mut g, &mut model, &mut rng);
        } else if rng.below(4) == 0 && !model.is_empty() {
            remove_one(&mut g, &mut model, &mut rng);
        } else {
            deletions.add(&mut g, &mut model, edge);
        }
        if step % 7 == 0 {
            probe(&g, &model, &mut rng, (n, 3));
        }
        if step % 20_000 == 19_999 {
            check(&g, &model, n);
        }
    }
    check(&g, &model, n);
    let g = Graph::open(g.into_memory()).unwrap();
    check(&g, &model, n);
    deletions.kept(&g);
}

#[test]
fn nodes_deleted_step_by_step() {
    for seed in [11_u64, 0xFEED_F00D, 0x0BAD_CAFE] {
        run_deleting(seed, 300, 60_000);
        run_deleting(seed ^ 0x99, 12, 4_000);
    }
}

#[test]
fn a_hub_deleted_in_steps() {
    let mut g = graph();
    let hub = g.add_node().unwrap();
    let others: Vec<NodeId> = (0..5000).map(|_| g.add_node().unwrap()).collect();
    for (i, &t) in others.iter().enumerate() {
        g.add_edge_inner(hub, label(1), t).unwrap();
        if i % 3 == 0 {
            g.add_edge_inner(t, label(2), hub).unwrap();
        }
        if i % 7 == 0 {
            g.add_edge_inner(t, label(1), others[0]).unwrap();
        }
    }
    g.add_edge_inner(hub, label(0), hub).unwrap();
    assert_eq!(g.delete_step(hub, 10), Err(Error::NotDeleting));
    g.begin_delete(hub).unwrap();
    assert_eq!(
        g.add_edge_inner(hub, label(0), others[1]),
        Err(Error::Deleting)
    );
    assert_eq!(
        g.add_edge_inner(others[1], label(0), hub),
        Err(Error::Deleting)
    );
    let mut steps = 0;
    while g.delete_step(hub, 100).unwrap() == Progress::Remaining {
        steps += 1;
    }
    assert!((66..=67).contains(&steps), "{steps}");
    for l in 0..3 {
        for d in [Direction::Outgoing, Direction::Incoming] {
            assert_eq!(g.degree_inner(hub, label(l), d), 0);
        }
    }
    for &t in &others {
        assert_eq!(
            g.degree_inner(t, label(1), Direction::Incoming),
            u32::from(t == others[0]) * 715
        );
        assert_eq!(g.degree_inner(t, label(2), Direction::Outgoing), 0);
    }
    assert_eq!(g.begin_delete(hub), Err(Error::Deleted));
    assert_eq!(
        g.add_edge_inner(hub, label(0), others[1]),
        Err(Error::Deleted)
    );
    assert_eq!(g.node_state(node(9999)), Err(Error::UnknownNode));
}

/// A hub of parallel edges of differing values, in runs across leaves with tails, deleted in
/// steps: each step takes just its budget, the same edges at both ends.
#[test]
fn parallel_runs_of_a_hub_deleted_in_steps() {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    let s = g.add_node().unwrap();
    let ts: Vec<NodeId> = (0..40).map(|_| g.add_node().unwrap()).collect();
    let mut rng = Rng(33);
    for round in 0..20_000_u64 {
        let t = ts[usize::try_from(rng.below(40)).unwrap()];
        g.add_edge_with(s, label(1), t, &round.to_le_bytes())
            .unwrap();
    }
    g.begin_delete(s).unwrap();
    let mut left = 20_000_u32;
    loop {
        let budget = u32::try_from(rng.below(700)).unwrap() + 1;
        let done = g.delete_step(s, budget).unwrap() == Progress::Done;
        left = left.saturating_sub(budget);
        assert_eq!(g.degree_inner(s, label(1), Direction::Outgoing), left);
        let [out, into] = both_halves(&g, s, &ts);
        assert_eq!(out, into);
        if done {
            break;
        }
    }
    assert_eq!(left, 0);
    assert_eq!(g.node_state(s), Ok(NodeState::Deleted));
}

/// Undirected self-loops, which have one half, among parallel undirected edges, which have two,
/// deleted a few at a time from buckets of every size: both ends and the count stay in step.
#[test]
fn self_loops_among_undirected_edges_deleted_in_steps() {
    let mut rng = Rng(34);
    for edges in [3_u32, 60, 6_000] {
        let mut g = Graph::new();
        let s = g.add_node().unwrap();
        let ts: Vec<NodeId> = (0..7).map(|_| g.add_node().unwrap()).collect();
        g.add_undirected_edge_inner(ts[0], label(1), ts[1]).unwrap();
        for k in 0..edges {
            let t = if k % 3 == 0 {
                s
            } else {
                ts[usize::try_from(rng.below(7)).unwrap()]
            };
            g.add_undirected_edge_inner(s, label(1), t).unwrap();
        }
        g.begin_delete(s).unwrap();
        let mut left = edges;
        loop {
            let budget = u32::try_from(rng.below(u64::from(edges) / 4 + 1)).unwrap() + 1;
            let done = g.delete_step(s, budget).unwrap() == Progress::Done;
            left = left.saturating_sub(budget);
            assert_eq!(g.degree_inner(s, label(1), Direction::Undirected), left);
            assert_eq!(g.edge_count_inner(), u64::from(left) + 1);
            assert_eq!(g.walked_count(), u64::from(left) + 1);
            if done {
                break;
            }
        }
        assert_eq!(left, 0);
        assert_eq!(g.degree_inner(ts[0], label(1), Direction::Undirected), 1);
    }
}

/// Nodes of a few labels up to more than a list holds, some with several edges and some at both
/// ends of the node, deleted a few edges at a time: each step takes just its budget, and the
/// rest are listed as they were.
#[test]
fn nodes_of_many_labels_deleted_in_steps() {
    let mut rng = Rng(35);
    for kinds in [1_u16, 3, 9, 57, 200, 900] {
        let mut g = Graph::new();
        let s = g.add_node().unwrap();
        let t = g.add_node().unwrap();
        g.add_edge_inner(t, label(1), t).unwrap();
        let mut left = 0_u32;
        for id in 1..=kinds {
            for _ in 0..=id % 3 {
                match id % 4 {
                    0 => g.add_edge_inner(t, label(id), s).unwrap(),
                    1 => g.add_undirected_edge_inner(s, label(id), t).unwrap(),
                    _ => g.add_edge_inner(s, label(id), t).unwrap(),
                }
                left += 1;
            }
        }
        g.begin_delete(s).unwrap();
        let most = u64::from(kinds) / 5 + 2;
        loop {
            let budget = u32::try_from(rng.below(most)).unwrap();
            let done = g.delete_step(s, budget).unwrap() == Progress::Done;
            left = left.saturating_sub(budget);
            let listed = g.edge_degrees::<Label>(s);
            assert!(listed.iter().all(|&(.., n)| n > 0));
            assert_eq!(listed.iter().map(|&(.., n)| n).sum::<u32>(), left);
            assert_eq!(g.edge_count_inner(), u64::from(left) + 1);
            assert_eq!(g.walked_count(), u64::from(left) + 1);
            if done {
                break;
            }
        }
        assert_eq!(left, 0);
        assert_eq!(g.degree_inner(t, label(1), Direction::Outgoing), 1);
    }
}

const LINK: EdgeLabel = EdgeLabel::new(0);
const NEAR: EdgeLabel = EdgeLabel::new(1);
const AGE: Property<u32> = Property::new(0);
/// More labels than fit a node's record.
const LABELS: u16 = 40;

/// `count` nodes, node `n` linked to the ten after it, around, and with a label and an age.
fn ring(count: u32) -> Graph {
    let mut graph = Graph::new();
    graph.declare_property(AGE).unwrap();
    graph.add_nodes(count).unwrap();
    for n in 0..count {
        fill(&mut graph, n, count);
    }
    graph
}

fn fill(graph: &mut Graph, n: u32, count: u32) {
    let v = NodeId::from(n);
    for k in 1..=10 {
        let to = NodeId::from((n + 2 * k) % count);
        graph.add_edge(v, to, LINK).unwrap();
    }
    for l in 0..LABELS {
        graph.add_node_label(v, NodeLabel::new(l)).unwrap();
    }
    graph.set_property(v, AGE, n).unwrap();
}

#[test]
fn a_reused_node_is_a_new_one() {
    let mut graph = ring(50);
    let (v, w) = (NodeId::from(7), NodeId::from(9));
    graph.add_undirected_edge(v, w, NEAR).unwrap();
    graph.add_edge(v, v, LINK).unwrap();
    graph.remove_node(v).unwrap();
    let edges = graph.edge_count();
    graph.reuse_node(v).unwrap();
    assert_eq!(LowLevel::new(&graph).node_state(v), Ok(NodeState::Live));
    assert_eq!((graph.node_count(), graph.live_node_count()), (50, 50));
    assert_eq!(graph.edge_count(), edges);
    for direction in [
        Direction::Outgoing,
        Direction::Incoming,
        Direction::Undirected,
    ] {
        assert_eq!(graph.edge_labels(v, direction), []);
    }
    assert_eq!(graph.node_labels(v), Ok(vec![]));
    assert_eq!(graph.property(v, AGE), Ok(None));
    assert_eq!(graph.property(w, AGE), Ok(Some(9)));
    graph.add_undirected_edge(w, v, NEAR).unwrap();
    assert_eq!(
        graph
            .neighbors_directed(v, NEAR, Direction::Undirected)
            .get(0),
        Some(w)
    );

    let bytes = graph.into_memory();
    let opened = Graph::open_checked(bytes).unwrap();
    assert_eq!(opened.live_node_count(), 50);
    assert_eq!(opened.edge_count(), edges + 1);
}

#[test]
fn only_a_deleted_node_is_reused() {
    let mut graph = ring(20);
    let v = NodeId::from(3);
    assert_eq!(graph.reuse_node(v), Err(Error::NotDeleted));
    LowLevelMut::new(&mut graph).begin_delete(v).unwrap();
    assert_eq!(graph.reuse_node(v), Err(Error::NotDeleted));
    assert_eq!(LowLevel::new(&graph).node_state(v), Ok(NodeState::Deleting));
    assert_eq!(graph.reuse_node(NodeId::from(20)), Err(Error::UnknownNode));
    graph.remove_node(v).unwrap();
    graph.reuse_node(v).unwrap();
    assert_eq!(graph.reuse_node(v), Err(Error::NotDeleted));
    // A new node still gets an id no node had.
    graph.remove_node(v).unwrap();
    assert_eq!(graph.add_node(), Ok(NodeId::from(20)));
}

/// Half the nodes deleted and taken into use again, over and over: the graph does not grow.
#[test]
fn a_graph_of_reused_nodes_does_not_grow() {
    let count = 1_000;
    let mut graph = ring(count);
    let mut sizes = Vec::new();
    for _ in 0..6 {
        for n in (0..count).step_by(2) {
            graph.remove_node(NodeId::from(n)).unwrap();
        }
        for n in (0..count).step_by(2) {
            graph.reuse_node(NodeId::from(n)).unwrap();
        }
        // The steps of `fill` are even, so the odd nodes kept every edge they had.
        for n in (0..count).step_by(2) {
            fill(&mut graph, n, count);
        }
        assert_eq!(graph.edge_count(), 10_000);
        sizes.push(LowLevel::new(&graph).memory().size());
    }
    assert!(sizes.iter().all(|&s| s == sizes[0]), "{sizes:?}");
}
