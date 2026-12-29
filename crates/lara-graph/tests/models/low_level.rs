//! The lower layer against a plain model: random writes through [`LowLevelMut`], values as
//! bytes, and every read of [`LowLevel`] checked against the model's answer.
#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test stops at the first thing it did not expect"
)]

extern crate alloc;

use super::draws::Draws;
use alloc::collections::{BTreeMap, BTreeSet};
use core::ops::ControlFlow;
use lara_graph::low_level::{Edge, LowLevel, LowLevelMut, NodeState, Order, Progress, Width};
use lara_graph::memory::HeapMemory;
use lara_graph::{Direction, EdgeLabel, Error, Graph, Neighbors, NodeId, NodeLabel, Property};

/// Directed edges carrying four bytes.
const VALUED: EdgeLabel = EdgeLabel::new(3);
/// Directed edges with no value.
const PLAIN: EdgeLabel = EdgeLabel::new(5);
/// Undirected edges carrying four bytes.
const BOTH: EdgeLabel = EdgeLabel::new(9);
/// A property of four bytes.
const SCORE: Property<()> = Property::new(2);
/// Node labels the test gives.
const NODE_LABELS: [u16; 4] = [0, 1, 70, 300];
const NODES: usize = 24;
const NODE_COUNT: u32 = 24;

/// A value of four bytes, from a few, so that edges share values now and then.
fn value(random: &mut Draws) -> u32 {
    u32::try_from(random.below(6)).unwrap() * 0x0101_0101
}

/// What the graph should hold.
struct Model {
    states: Vec<NodeState>,
    /// The values of the edges of [`VALUED`] from one node to another.
    valued: BTreeMap<(usize, usize), Vec<u32>>,
    /// How many edges of [`PLAIN`] go from one node to another.
    plain: BTreeMap<(usize, usize), u32>,
    /// The values of the edges of [`BOTH`] between two nodes, ends in order.
    both: BTreeMap<(usize, usize), Vec<u32>>,
    labels: BTreeMap<usize, BTreeSet<u16>>,
    scores: BTreeMap<usize, u32>,
}

impl Model {
    fn live(&self, v: usize) -> bool {
        self.states[v] == NodeState::Live
    }

    /// The error a write between `ends`, not both live, is refused with.
    fn refusal(&self, ends: (usize, usize)) -> Error {
        let states = [self.states[ends.0], self.states[ends.1]];
        if states.contains(&NodeState::Deleted) {
            Error::Deleted
        } else {
            Error::Deleting
        }
    }

    /// The ends and values of `v`'s edges of `label` in `direction`, sorted.
    fn edges(&self, v: usize, label: EdgeLabel, direction: Direction) -> Vec<(usize, u32)> {
        let mut out = Vec::new();
        if label == PLAIN {
            for (&(a, b), &count) in &self.plain {
                if let Some(end) = end_of(v, (a, b), direction) {
                    out.extend((0..count).map(|_| (end, 0)));
                }
            }
        } else if label == VALUED {
            for (&(a, b), values) in &self.valued {
                if let Some(end) = end_of(v, (a, b), direction) {
                    out.extend(values.iter().map(|&x| (end, x)));
                }
            }
        } else {
            for (&(a, b), values) in &self.both {
                let end = if a == v {
                    b
                } else if b == v {
                    a
                } else {
                    continue;
                };
                out.extend(values.iter().map(|&x| (end, x)));
            }
        }
        out.sort_unstable();
        out
    }

    /// Forgets the edges, labels and value of `v`, now deleted.
    fn delete(&mut self, v: usize) {
        self.states[v] = NodeState::Deleted;
        self.valued.retain(|&(a, b), _| a != v && b != v);
        self.plain.retain(|&(a, b), _| a != v && b != v);
        self.both.retain(|&(a, b), _| a != v && b != v);
        self.labels.remove(&v);
        self.scores.remove(&v);
    }
}

fn end_of(v: usize, (from, to): (usize, usize), direction: Direction) -> Option<usize> {
    match direction {
        Direction::Outgoing => (from == v).then_some(to),
        Direction::Incoming => (to == v).then_some(from),
        Direction::Undirected => None,
    }
}

fn node(at: usize) -> NodeId {
    NodeId::from(u32::try_from(at).unwrap())
}

fn at(v: NodeId) -> usize {
    v.index()
}

fn ordered(one: usize, two: usize) -> (usize, usize) {
    (one.min(two), one.max(two))
}

fn bytes(x: u32) -> [u8; 4] {
    x.to_be_bytes()
}

fn of(bytes: &[u8]) -> u32 {
    u32::from_be_bytes(bytes.try_into().unwrap())
}

/// Takes one value `x` away from `values`; whether it was there.
fn take(values: &mut Vec<u32>, x: u32) -> bool {
    let Some(k) = values.iter().position(|&y| y == x) else {
        return false;
    };
    values.remove(k);
    true
}

/// The values of the edges from `a` to `b`, or between them, under one key of `edges`.
fn values_at(edges: &mut BTreeMap<(usize, usize), Vec<u32>>, key: (usize, usize)) -> &mut Vec<u32> {
    edges.entry(key).or_default()
}

/// Takes one of each of `xs` away from `values`; how many were there.
fn take_each(values: &mut Vec<u32>, xs: &[u32]) -> u32 {
    let taken = xs.iter().filter(|&&x| take(values, x)).count();
    u32::try_from(taken).unwrap()
}

/// Removes edges carrying each of `xs` between `ends`, directed and undirected, at once.
fn remove_many(graph: &mut Graph, model: &mut Model, ends: (usize, usize), xs: [u32; 3]) {
    let (a, b) = (node(ends.0), node(ends.1));
    let mut low = LowLevelMut::new(graph);
    let gone = xs.map(bytes);
    let gone = gone.each_ref().map(|value| &value[..]);
    let removed = low.remove_edges_carrying(a, b, VALUED, &gone);
    let values = values_at(&mut model.valued, ends);
    assert_eq!(removed, Ok(take_each(values, &xs)));
    let removed = low.remove_undirected_edges_carrying(a, b, BOTH, &gone);
    let values = values_at(&mut model.both, ordered(ends.0, ends.1));
    assert_eq!(removed, Ok(take_each(values, &xs)));
}

/// Adds, sets, replaces or removes an edge between `ends`.
fn step_edge(graph: &mut Graph, model: &mut Model, random: &mut Draws, ends: (usize, usize)) {
    let (a, b) = (node(ends.0), node(ends.1));
    let live = model.live(ends.0) && model.live(ends.1);
    let mut low = LowLevelMut::new(graph);
    let (x, y) = (value(random), value(random));
    let pair = ordered(ends.0, ends.1);
    match random.below(12) {
        0 | 1 => {
            let added = low.add_edge_with(a, b, VALUED, &bytes(x));
            if live {
                added.unwrap();
                values_at(&mut model.valued, ends).push(x);
            } else {
                assert_eq!(added.err(), Some(model.refusal(ends)));
            }
        }
        2 => {
            let added = low.add_undirected_edge_with(a, b, BOTH, &bytes(x));
            if live {
                added.unwrap();
                values_at(&mut model.both, pair).push(x);
            } else {
                assert_eq!(added.err(), Some(model.refusal(ends)));
            }
        }
        3 => {
            let (vx, vy) = (bytes(x), bytes(y));
            let batch = [
                Edge::with(a, b, VALUED, &vx),
                Edge::new(b, a, PLAIN),
                Edge::undirected_with(a, b, BOTH, &vy),
            ];
            let added = low.add_edges(&batch);
            if live {
                added.unwrap();
                values_at(&mut model.valued, ends).push(x);
                *model.plain.entry((ends.1, ends.0)).or_default() += 1;
                values_at(&mut model.both, pair).push(y);
            } else {
                let failed = added.unwrap_err();
                assert_eq!((failed.index(), failed.error()), (0, model.refusal(ends)));
            }
        }
        4 => {
            let values = values_at(&mut model.valued, ends);
            if values.len() <= 1 {
                let set = low.set_edge_bytes(a, b, VALUED, &bytes(x));
                assert_eq!(set, Ok(values.len() == 1));
                if let Some(only) = values.first_mut() {
                    *only = x;
                }
            }
        }
        5 => {
            let values = values_at(&mut model.both, pair);
            if values.len() <= 1 {
                let set = low.set_undirected_edge_bytes(a, b, BOTH, &bytes(x));
                assert_eq!(set, Ok(values.len() == 1));
                if let Some(only) = values.first_mut() {
                    *only = x;
                }
            }
        }
        6 => {
            let removed = low.remove_edge_carrying(a, b, VALUED, &bytes(x));
            assert_eq!(removed, Ok(take(values_at(&mut model.valued, ends), x)));
        }
        7 => {
            let removed = low.remove_undirected_edge_carrying(a, b, BOTH, &bytes(x));
            assert_eq!(removed, Ok(take(values_at(&mut model.both, pair), x)));
        }
        10 | 11 => remove_many(graph, model, ends, [x, y, x]),
        8 => {
            let replaced = low.replace_edge_value(a, b, VALUED, (&bytes(x), &bytes(y)));
            let values = values_at(&mut model.valued, ends);
            let had = take(values, x);
            assert_eq!(replaced, Ok(had));
            if had {
                values.push(y);
            }
        }
        _ => {
            let replaced = low.replace_undirected_edge_value(a, b, BOTH, (&bytes(x), &bytes(y)));
            let values = values_at(&mut model.both, pair);
            let had = take(values, x);
            assert_eq!(replaced, Ok(had));
            if had {
                values.push(y);
            }
        }
    }
}

/// Sets node `v`'s labels or value, or deletes it in steps.
fn step_node(graph: &mut Graph, model: &mut Model, random: &mut Draws, v: usize) {
    let mut low = LowLevelMut::new(graph);
    let n = node(v);
    match random.below(6) {
        0 | 1 => {
            let labels: BTreeSet<u16> = NODE_LABELS
                .into_iter()
                .filter(|_| random.below(2) == 0)
                .collect();
            let given: Vec<NodeLabel> = labels.iter().map(|&l| NodeLabel::new(l)).collect();
            let set = low.set_node_labels(n, &given);
            if model.states[v] == NodeState::Deleted {
                assert_eq!(set, Err(Error::Deleted));
            } else {
                set.unwrap();
                model.labels.insert(v, labels);
            }
        }
        2 | 3 => {
            let x = value(random);
            let set = low.set_node_value(n, SCORE, &bytes(x));
            if model.states[v] == NodeState::Deleted {
                assert_eq!(set, Err(Error::Deleted));
            } else {
                set.unwrap();
                model.scores.insert(v, x);
            }
        }
        4 => {
            let cleared = low.clear_node_value(n, SCORE);
            assert_eq!(cleared, Ok(model.scores.remove(&v).is_some()));
        }
        _ => match model.states[v] {
            NodeState::Live => {
                low.begin_delete(n).unwrap();
                model.states[v] = NodeState::Deleting;
                assert_eq!(graph.reuse_node(n), Err(Error::NotDeleted));
            }
            NodeState::Deleting => {
                let left = model.edges(v, VALUED, Direction::Outgoing).len()
                    + model.edges(v, VALUED, Direction::Incoming).len()
                    + model.edges(v, PLAIN, Direction::Outgoing).len()
                    + model.edges(v, PLAIN, Direction::Incoming).len()
                    + model.edges(v, BOTH, Direction::Undirected).len()
                    // A directed self-loop is one edge, though it is seen both ways.
                    - [VALUED, PLAIN]
                        .into_iter()
                        .flat_map(|label| model.edges(v, label, Direction::Outgoing))
                        .filter(|&(end, _)| end == v)
                        .count();
                let budget = u32::try_from(random.below(4)).unwrap();
                let step = low.delete_step(n, budget).unwrap();
                if usize::try_from(budget).unwrap() >= left {
                    assert_eq!(step, Progress::Done);
                    model.delete(v);
                } else {
                    assert_eq!(step, Progress::Remaining);
                    while low.delete_step(n, 1).unwrap() == Progress::Remaining {}
                    model.delete(v);
                }
            }
            NodeState::Deleted => {
                assert_eq!(low.begin_delete(n), Err(Error::Deleted));
                assert_eq!(low.delete_step(n, 1), Err(Error::NotDeleting));
                // It comes back with nothing it had: the checks read its edges, labels and score.
                graph.reuse_node(n).unwrap();
                model.states[v] = NodeState::Live;
            }
        },
    }
}

/// Checks the reads of `v`'s edges of one label in one direction; returns how many there are.
fn check_edges(
    low: LowLevel<'_, HeapMemory>,
    model: &Model,
    (v, w): (usize, usize),
    (label, direction): (EdgeLabel, Direction),
) -> u32 {
    let (n, m) = (node(v), node(w));
    let expected = model.edges(v, label, direction);
    let ends: Vec<NodeId> = expected.iter().map(|&(e, _)| node(e)).collect();
    let mut seen = Vec::new();
    low.visit(n, label, direction, |e| seen.push(e));
    seen.sort_unstable();
    assert_eq!(seen, ends);
    let mut valued = Vec::new();
    low.visit_values(n, label, direction, |e, x| {
        valued.push((at(e), if x.is_empty() { 0 } else { of(x) }));
    });
    valued.sort_unstable();
    assert_eq!(valued, expected);
    let mut rising = Vec::new();
    let stop = low.visit_range::<_, ()>(n, label, direction, m.., Order::Ascending, |e, x| {
        rising.push((at(e), if x.is_empty() { 0 } else { of(x) }));
        ControlFlow::Continue(())
    });
    assert_eq!(stop, None);
    let sorted_ends: Vec<usize> = rising.iter().map(|&(e, _)| e).collect();
    assert!(sorted_ends.is_sorted());
    rising.sort_unstable();
    let from_w: Vec<(usize, u32)> = expected.iter().copied().filter(|&(e, _)| e >= w).collect();
    assert_eq!(rising, from_w);
    let mut neighbors = Neighbors::new();
    low.neighbors_into(n, label, direction, &mut neighbors);
    let mut listed: Vec<NodeId> = neighbors.iter().collect();
    listed.sort_unstable();
    assert_eq!(listed, ends);
    let mut sorted = vec![node(99)];
    low.sorted_neighbors_into(n, label, direction, &mut sorted);
    assert_eq!(sorted, ends);
    let mut within = vec![node(99)];
    let (lo, hi) = ordered(v, w);
    low.neighbors_in_range_into(n, label, direction, node(lo)..=node(hi), &mut within);
    let cut: Vec<NodeId> = ends
        .iter()
        .copied()
        .filter(|e| (lo..=hi).contains(&at(*e)))
        .collect();
    assert_eq!(within, cut);
    u32::try_from(expected.len()).unwrap()
}

/// Checks the reads of `v`'s edges by label in `direction`, and its common neighbors with `w`.
fn check_by_label(
    low: LowLevel<'_, HeapMemory>,
    model: &Model,
    (v, w): (usize, usize),
    direction: Direction,
) {
    let (n, m) = (node(v), node(w));
    let mut by_label = Vec::new();
    low.label_edges(n, direction, &mut by_label);
    let labels: Vec<u16> = by_label.iter().map(|e| e.label().id()).collect();
    let expected: Vec<u16> = [VALUED, PLAIN]
        .into_iter()
        .filter(|&l| !model.edges(v, l, direction).is_empty())
        .map(EdgeLabel::id)
        .collect();
    assert_eq!(labels, expected);
    for edges in &by_label {
        let mut seen = Vec::new();
        edges.visit(|e| seen.push(at(e)));
        seen.sort_unstable();
        let want: Vec<usize> = model
            .edges(v, edges.label(), direction)
            .into_iter()
            .map(|(e, _)| e)
            .collect();
        assert_eq!(seen, want);
        assert_eq!(usize::try_from(edges.count()).unwrap(), want.len());
    }
    let ends = |x: usize, label: u16, way: Direction| -> BTreeSet<usize> {
        let edges = model.edges(x, EdgeLabel::new(label), way).into_iter();
        edges.map(|(e, _)| e).collect()
    };
    let shared = |one: &BTreeSet<usize>, other: &BTreeSet<usize>| -> Vec<NodeId> {
        one.intersection(other).map(|&e| node(e)).collect()
    };
    let mine = ends(v, VALUED.id(), direction);
    let mut common = vec![node(99)];
    low.common_neighbors_into(n, m, VALUED, direction, &mut common);
    assert_eq!(common, shared(&mine, &ends(w, VALUED.id(), direction)));
    // Each node followed along edges of its own label and direction.
    for (label, way) in [VALUED.id(), PLAIN.id()]
        .into_iter()
        .flat_map(|l| [Direction::Outgoing, Direction::Incoming].map(|way| (l, way)))
    {
        let other: (NodeId, EdgeLabel, Direction) = (m, EdgeLabel::new(label), way);
        low.common_neighbors_along_into((n, VALUED, direction), other, &mut common);
        assert_eq!(common, shared(&mine, &ends(w, label, way)));
    }
}

/// An order of the directions, to sort by.
fn rank(direction: Direction) -> u8 {
    match direction {
        Direction::Outgoing => 0,
        Direction::Incoming => 1,
        Direction::Undirected => 2,
    }
}

/// Checks every read of the lower layer about node `v`, and about edges between it and `w`.
fn check_node(graph: &Graph, model: &Model, (v, w): (usize, usize)) {
    let low = LowLevel::new(graph);
    let (n, m) = (node(v), node(w));
    assert_eq!(low.node_state(n), Ok(model.states[v]));
    let kinds = [
        (VALUED, Direction::Outgoing),
        (VALUED, Direction::Incoming),
        (PLAIN, Direction::Outgoing),
        (PLAIN, Direction::Incoming),
        (BOTH, Direction::Undirected),
    ];
    let mut degrees = Vec::new();
    for kind in kinds {
        let count = check_edges(low, model, (v, w), kind);
        if count > 0 {
            degrees.push((kind.0, kind.1, count));
        }
    }
    let mut got = low.edge_degrees(n);
    got.sort_unstable_by_key(|&(l, d, _)| (l.id(), rank(d)));
    degrees.sort_unstable_by_key(|&(l, d, _)| (l.id(), rank(d)));
    assert_eq!(got, degrees);
    for direction in [Direction::Outgoing, Direction::Incoming] {
        check_by_label(low, model, (v, w), direction);
    }
    let mut out = Neighbors::new();
    let mut ends = vec![7];
    low.neighbors_each(&[n, m], VALUED, Direction::Outgoing, &mut out, &mut ends);
    let first = model.edges(v, VALUED, Direction::Outgoing).len();
    let second = model.edges(w, VALUED, Direction::Outgoing).len();
    assert_eq!(ends, [first, first + second]);
    assert_eq!(out.len(), first + second);
    check_between(graph, model, (v, w));
    let mut labels = vec![NodeLabel::new(9)];
    let had = low.node_labels_into(n, &mut labels);
    assert_eq!(had, Ok(()));
    let want: Vec<NodeLabel> = model
        .labels
        .get(&v)
        .into_iter()
        .flatten()
        .map(|&l| NodeLabel::new(l))
        .collect();
    assert_eq!(labels, want);
    let mut out = [0; 4];
    let has = low.node_value(n, SCORE, &mut out);
    assert_eq!(has, Ok(model.scores.contains_key(&v)));
    if let Some(&x) = model.scores.get(&v) {
        assert_eq!(of(&out), x);
    }
}

/// Checks the values of the edges between `v` and `w`.
fn check_between(graph: &Graph, model: &Model, (v, w): (usize, usize)) {
    let low = LowLevel::new(graph);
    let (n, m) = (node(v), node(w));
    let mut values = model.valued.get(&(v, w)).cloned().unwrap_or_default();
    values.sort_unstable();
    let mut out = vec![1];
    let count = low.edges_between(n, m, VALUED, Direction::Outgoing, &mut out);
    assert_eq!(count, values.len());
    let mut got: Vec<u32> = out[1..].chunks(4).map(of).collect();
    got.sort_unstable();
    assert_eq!(got, values);
    let mut one = [0; 4];
    assert_eq!(
        low.edge_bytes(n, m, VALUED, &mut one),
        Ok(!values.is_empty())
    );
    if !values.is_empty() {
        assert!(values.contains(&of(&one)));
    }
    assert_eq!(
        low.edge_bytes(n, m, VALUED, &mut [0; 3]),
        Err(Error::WrongWidth)
    );
    let both = model.both.get(&ordered(v, w)).cloned().unwrap_or_default();
    let mut one = [0; 4];
    assert_eq!(
        low.undirected_edge_bytes(n, m, BOTH, &mut one),
        Ok(!both.is_empty())
    );
    if !both.is_empty() {
        assert!(both.contains(&of(&one)));
    }
}

/// Checks what the lower layer says of the whole graph.
fn check_all(graph: &Graph, model: &Model) {
    let low = LowLevel::new(graph);
    for label in NODE_LABELS {
        let want: Vec<NodeId> = model
            .labels
            .iter()
            .filter(|(_, l)| l.contains(&label))
            .map(|(&v, _)| node(v))
            .collect();
        let mut got = Vec::new();
        let none = low.visit_nodes_with_label::<()>(NodeLabel::new(label), None, |v| {
            got.push(v);
            ControlFlow::Continue(())
        });
        assert_eq!(none, None);
        assert_eq!(got, want);
        if let Some(&first) = want.first() {
            let mut after = Vec::new();
            low.visit_nodes_with_label::<()>(NodeLabel::new(label), Some(first), |v| {
                after.push(v);
                ControlFlow::Continue(())
            });
            assert_eq!(after, want[1..]);
            let stopped =
                low.visit_nodes_with_label(NodeLabel::new(label), None, ControlFlow::Break);
            assert_eq!(stopped, Some(first));
        }
    }
    let scores: Vec<(NodeId, u32)> = model.scores.iter().map(|(&v, &x)| (node(v), x)).collect();
    let mut got = Vec::new();
    low.visit_node_values::<_, ()>(SCORE, None, |v, x| {
        got.push((v, of(x)));
        ControlFlow::Continue(())
    })
    .unwrap();
    assert_eq!(got, scores);
    let (lo, hi) = (0x0101_0101, 0x0303_0303);
    let mut got = Vec::new();
    low.visit_node_values_in::<_, ()>(SCORE, None, (&bytes(lo), &bytes(hi)), |v, x| {
        got.push((v, of(x)));
        ControlFlow::Continue(())
    })
    .unwrap();
    let within: Vec<(NodeId, u32)> = scores
        .iter()
        .copied()
        .filter(|&(_, x)| (lo..=hi).contains(&x))
        .collect();
    assert_eq!(got, within);
    for v in 0..NODES {
        check_node(graph, model, (v, (v * 7 + 3) % NODES));
    }
}

/// Runs `steps` through the lower layer and on the model, checking every read as it goes.
pub(crate) fn run(steps: &[Draws]) {
    let mut graph = Graph::new();
    graph.add_nodes(NODE_COUNT).unwrap();
    {
        let mut low = LowLevelMut::new(&mut graph);
        low.declare_width(VALUED, Width::new(4).unwrap()).unwrap();
        low.declare_width(BOTH, Width::new(4).unwrap()).unwrap();
        low.declare_column(SCORE, 4).unwrap();
    }
    let mut model = Model {
        states: vec![NodeState::Live; NODES],
        valued: BTreeMap::new(),
        plain: BTreeMap::new(),
        both: BTreeMap::new(),
        labels: BTreeMap::new(),
        scores: BTreeMap::new(),
    };
    for (k, draws) in (1..).zip(steps) {
        let mut random = *draws;
        let ends = (random.below(NODES), random.below(NODES));
        match random.below(10) {
            0..=5 => step_edge(&mut graph, &mut model, &mut random, ends),
            6..=8 => step_node(&mut graph, &mut model, &mut random, ends.0),
            _ => check_node(&graph, &model, ends),
        }
        if k % 300 == 0 {
            check_all(&graph, &model);
        }
    }
    check_all(&graph, &model);
}

#[cfg(test)]
mod runs {
    use lara_graph::Graph;
    use lara_graph::low_level::{LowLevel, LowLevelMut};
    use lara_graph::memory::{HeapMemory, Memory, PAGE_SIZE};
    use proptest::prelude::*;

    use super::super::draws::strategy::{config, runs};
    use super::{PLAIN, node, run};

    proptest! {
        #![proptest_config(config(12))]

        #[test]
        fn the_lower_layer_answers_as_the_model_does(steps in runs(1200)) {
            run(&steps);
        }
    }

    /// A copy of `graph`'s memory as it is now, not written back first.
    fn copied(graph: &Graph) -> HeapMemory {
        let bytes = LowLevel::new(graph).memory().as_bytes();
        let mut memory = HeapMemory::new();
        let pages = u64::try_from(bytes.len()).unwrap() / PAGE_SIZE;
        memory.grow(pages).unwrap();
        memory.write(0, bytes);
        memory
    }

    #[test]
    fn syncing_writes_the_counts_and_a_recount_finds_them_again() {
        let mut graph = Graph::new();
        let nodes = graph.add_nodes(4).unwrap();
        for b in nodes.start.index()..nodes.end.index() {
            graph.add_edge(nodes.start, node(b), PLAIN).unwrap();
        }
        let stale = copied(&graph);
        LowLevelMut::new(&mut graph).sync();
        let synced = LowLevel::new(&graph).memory().as_bytes().to_vec();
        assert_ne!(
            stale.as_bytes(),
            synced.as_slice(),
            "sync writes the counts"
        );
        let mut opened = Graph::open(stale).unwrap();
        let mut low = LowLevelMut::new(&mut opened);
        low.recount();
        low.sync();
        assert_eq!(
            LowLevel::new(&opened).memory().as_bytes(),
            synced.as_slice(),
            "the recount finds the counts the graph kept"
        );
    }
}
