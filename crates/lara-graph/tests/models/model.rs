//! The graph against a plain model: random operations on both, with ids drawn from the
//! boundaries where the layout changes, and the graph copied or saved and read back now and then.
//! Every answer the graph gives is checked against the model's. A second run keeps the graph in a
//! memory that refuses to grow past a cap raised now and then, so that writes fail for want of
//! memory: a write that fails must change nothing.
#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test stops at the first thing it did not expect"
)]

extern crate alloc;

use super::draws::Draws;
use alloc::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use alloc::rc::Rc;
use core::cell::Cell;
use core::ops::{Bound, ControlFlow, RangeBounds};
use lara_graph::low_level::{Edge, LowLevel, LowLevelMut, Order};
use lara_graph::memory::{GrowFailed, HeapMemory, Memory};
use lara_graph::{Direction, EdgeLabel, Error, Graph, NodeId, NodeLabel, Property, ValueKind};

/// Plain edge labels: the first, the last of the header's table and the first past it, one of a
/// far extension page and the last.
const PLAIN: [u16; 6] = [0, 1, 1983, 1984, 6080, 65535];
/// Edge labels whose edges carry a `u32`, one in each region of the label table.
const VALUED: [u16; 3] = [2, 1985, 40000];
/// Labels of undirected edges.
const UNDIRECTED: [u16; 2] = [7, 2048];
/// Labels of undirected edges that carry a `u32`.
const UNDIRECTED_VALUED: [u16; 2] = [9, 3000];
/// Node labels: in the record, past it, and far.
const NODE_LABELS: [u16; 5] = [0, 1, 63, 64, 4096];
/// Properties: the first and last of the first directory page, the first past it, and the last.
const PROPERTIES: [u16; 4] = [0, 255, 256, 65535];

/// What the graph should hold.
#[derive(Default)]
struct Model {
    alive: Vec<bool>,
    /// Directed edges by label, with their count: (label, from, to).
    edges: BTreeMap<(u16, usize, usize), u32>,
    /// Valued edges, one at most between two nodes in one label.
    valued: BTreeMap<(u16, usize, usize), u32>,
    /// Undirected edges, ends in order, with their count.
    undirected: BTreeMap<(u16, usize, usize), u32>,
    /// Valued undirected edges, ends in order, one at most between two nodes in one label.
    undirected_valued: BTreeMap<(u16, usize, usize), u32>,
    labels: BTreeSet<(usize, u16)>,
    properties: BTreeMap<(usize, u16), u32>,
    /// The cap of the graph's memory, when it has one.
    cap: Option<Rc<Cell<u64>>>,
}

impl Model {
    fn edge_count(&self) -> usize {
        let plain: u32 = self.edges.values().chain(self.undirected.values()).sum();
        usize::try_from(plain).unwrap() + self.valued.len() + self.undirected_valued.len()
    }

    /// Forgets node `v` and everything on it.
    fn remove(&mut self, v: usize) {
        self.alive[v] = false;
        self.edges.retain(|&(_, a, b), _| a != v && b != v);
        self.valued.retain(|&(_, a, b), _| a != v && b != v);
        self.undirected.retain(|&(_, a, b), _| a != v && b != v);
        self.undirected_valued
            .retain(|&(_, a, b), _| a != v && b != v);
        self.labels.retain(|&(n, _)| n != v);
        self.properties.retain(|&(n, _), _| n != v);
    }

    /// The ends of node `v`'s edges of `label` in `direction`, in order, each as often as it is.
    fn neighbors(&self, v: usize, label: u16, direction: Direction) -> Vec<usize> {
        let mut out = Vec::new();
        for (&(l, from, to), &count) in &self.edges {
            if let Some(end) = end_of(v, (from, to), direction).filter(|_| l == label) {
                out.extend((0..count).map(|_| end));
            }
        }
        for &(l, from, to) in self.valued.keys() {
            if let Some(end) = end_of(v, (from, to), direction).filter(|_| l == label) {
                out.push(end);
            }
        }
        if direction == Direction::Undirected {
            for (&(l, low, high), &count) in &self.undirected {
                if let Some(end) = beside(v, (low, high)).filter(|_| l == label) {
                    out.extend((0..count).map(|_| end));
                }
            }
            for &(l, low, high) in self.undirected_valued.keys() {
                if let Some(end) = beside(v, (low, high)).filter(|_| l == label) {
                    out.push(end);
                }
            }
        }
        out.sort_unstable();
        out
    }

    /// The labels of node `v`'s edges in `direction`, each once, in order.
    fn labels_at(&self, v: usize, direction: Direction) -> Vec<u16> {
        let directed = self.edges.keys().chain(self.valued.keys());
        let undirected = self.undirected.keys().chain(self.undirected_valued.keys());
        let mut out: Vec<u16> = if direction == Direction::Undirected {
            undirected
                .filter(|&&(_, low, high)| beside(v, (low, high)).is_some())
                .map(|&(l, _, _)| l)
                .collect()
        } else {
            directed
                .filter(|&&(_, from, to)| end_of(v, (from, to), direction).is_some())
                .map(|&(l, _, _)| l)
                .collect()
        };
        out.sort_unstable();
        out.dedup();
        out
    }
}

/// The other end of the edge `(from, to)` seen from `v` in `direction`, if `v` is its end there.
fn end_of(v: usize, (from, to): (usize, usize), direction: Direction) -> Option<usize> {
    match direction {
        Direction::Outgoing => (from == v).then_some(to),
        Direction::Incoming => (to == v).then_some(from),
        Direction::Undirected => None,
    }
}

/// The other end of the undirected edge between `low` and `high` seen from `v`, if `v` is one of
/// its ends: a self-loop is seen once.
fn beside(v: usize, (low, high): (usize, usize)) -> Option<usize> {
    if low == v {
        Some(high)
    } else if high == v {
        Some(low)
    } else {
        None
    }
}

/// A memory on the heap that refuses to grow past a cap the test sets.
struct Capped {
    inner: HeapMemory,
    cap: Rc<Cell<u64>>,
}

impl Memory for Capped {
    fn size(&self) -> u64 {
        self.inner.size()
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        if self.inner.size() + pages > self.cap.get() {
            return Err(GrowFailed::new(self.inner.size(), pages));
        }
        self.inner.grow(pages)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        self.inner.read(offset, buf);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        self.inner.write(offset, buf);
    }
}

/// Whether `result` failed for want of memory: the write it answers then changed nothing.
fn starved<T>(result: &Result<T, Error>) -> bool {
    matches!(result, Err(Error::OutOfMemory(_)))
}

fn node(at: usize) -> NodeId {
    NodeId::from(u32::try_from(at).unwrap())
}

fn ordered(one: usize, two: usize) -> (usize, usize) {
    (one.min(two), one.max(two))
}

/// Applies one random operation to `graph` and `model`, checking what it answers.
fn step<M: Memory>(graph: &mut Graph<M>, model: &mut Model, random: &mut Draws) {
    if model.alive.is_empty() || random.below(100) < 4 {
        let count = [1, 2, 5, 6, 32, 33][random.below(6)];
        let added = graph.add_nodes(count);
        if starved(&added) {
            return;
        }
        assert_eq!(added.unwrap().start.index(), model.alive.len());
        model.alive.extend((0..count).map(|_| true));
        return;
    }
    if random.below(100) < 2 {
        extend(graph, model, random);
        return;
    }
    let nodes = model.alive.len();
    let ends = (random.below(nodes), random.below(nodes));
    match random.below(20) {
        0..=8 => step_edge(graph, model, random, ends),
        9..=15 => step_node(graph, model, random, ends.0),
        16 | 17 => check_ranges(graph, model, random, ends),
        18 if random.below(8) == 0 => check_rebuilt(model, random),
        _ => check_node(graph, model, ends),
    }
}

/// Adds or removes an edge between the nodes `ends`, or sets its value.
fn step_edge<M: Memory>(
    graph: &mut Graph<M>,
    model: &mut Model,
    random: &mut Draws,
    ends: (usize, usize),
) {
    let (from, to) = (node(ends.0), node(ends.1));
    let (low, high) = ordered(ends.0, ends.1);
    let live = model.alive[ends.0] && model.alive[ends.1];
    match random.below(14) {
        9 => {
            let label = random.pick(&UNDIRECTED);
            let removed = graph.remove_undirected_edge(from, to, EdgeLabel::<()>::new(label));
            let Entry::Occupied(mut had) = model.undirected.entry((label, low, high)) else {
                assert!(!removed);
                return;
            };
            assert!(removed);
            *had.get_mut() -= 1;
            if *had.get() == 0 {
                had.remove();
            }
        }
        10 => {
            let label = random.pick(&PLAIN);
            let removed = graph.remove_edges_between(from, to, EdgeLabel::<()>::new(label));
            let had = model.edges.remove(&(label, ends.0, ends.1)).unwrap_or(0);
            assert_eq!(removed, had);
        }
        11 => {
            let label = random.pick(&UNDIRECTED);
            let removed =
                graph.remove_undirected_edges_between(from, to, EdgeLabel::<()>::new(label));
            let had = model.undirected.remove(&(label, low, high)).unwrap_or(0);
            assert_eq!(removed, had);
        }
        12 | 13 => step_undirected_valued(graph, model, random, ends),
        0..=3 => {
            let label = random.pick(&PLAIN);
            let added = graph.add_edge(from, to, EdgeLabel::new(label));
            if starved(&added) {
                return;
            }
            if live {
                added.unwrap();
                *model.edges.entry((label, ends.0, ends.1)).or_default() += 1;
            } else {
                assert_eq!(added, Err(Error::Deleted));
            }
        }
        4 => {
            let label = random.pick(&PLAIN);
            let removed = graph.remove_edge(from, to, EdgeLabel::<()>::new(label));
            let Entry::Occupied(mut had) = model.edges.entry((label, ends.0, ends.1)) else {
                assert!(!removed);
                return;
            };
            assert!(removed);
            *had.get_mut() -= 1;
            if *had.get() == 0 {
                had.remove();
            }
        }
        5 | 6 => {
            let typed: EdgeLabel<u32> = EdgeLabel::new(random.pick(&VALUED));
            let value = u32::try_from(random.below(1 << 30)).unwrap();
            if !live {
                assert!(graph.add_edge_with_value(from, to, typed, value).is_err());
                return;
            }
            match model.valued.entry((typed.id(), ends.0, ends.1)) {
                Entry::Occupied(mut had) => {
                    assert_eq!(graph.set_edge_value(from, to, typed, value), Ok(true));
                    had.insert(value);
                }
                Entry::Vacant(place) => {
                    let added = graph.add_edge_with_value(from, to, typed, value);
                    if !starved(&added) {
                        added.unwrap();
                        place.insert(value);
                    }
                }
            }
        }
        7 => {
            let typed: EdgeLabel<u32> = EdgeLabel::new(random.pick(&VALUED));
            let had = model.valued.remove(&(typed.id(), ends.0, ends.1));
            assert_eq!(graph.remove_edge(from, to, typed), had.is_some());
        }
        _ => {
            let label = random.pick(&UNDIRECTED);
            let added = graph.add_undirected_edge(from, to, EdgeLabel::new(label));
            if starved(&added) {
                return;
            }
            if live {
                added.unwrap();
                *model.undirected.entry((label, low, high)).or_default() += 1;
            } else {
                assert_eq!(added, Err(Error::Deleted));
            }
        }
    }
}

/// Adds, sets or removes a valued undirected edge between the nodes `ends`, or declares its label.
fn step_undirected_valued<M: Memory>(
    graph: &mut Graph<M>,
    model: &mut Model,
    random: &mut Draws,
    ends: (usize, usize),
) {
    let (a, b) = (node(ends.0), node(ends.1));
    let (low, high) = ordered(ends.0, ends.1);
    let live = model.alive[ends.0] && model.alive[ends.1];
    let typed: EdgeLabel<u32> = EdgeLabel::new(random.pick(&UNDIRECTED_VALUED));
    let value = u32::try_from(random.below(1 << 30)).unwrap();
    match random.below(4) {
        0 => {
            let had = model.undirected_valued.remove(&(typed.id(), low, high));
            assert_eq!(graph.remove_undirected_edge(a, b, typed), had.is_some());
        }
        1 => {
            let declared = graph.declare_label(typed);
            if !starved(&declared) {
                declared.unwrap();
            }
        }
        _ => {
            if !live {
                assert!(
                    graph
                        .add_undirected_edge_with_value(a, b, typed, value)
                        .is_err()
                );
                return;
            }
            match model.undirected_valued.entry((typed.id(), low, high)) {
                Entry::Occupied(mut had) => {
                    assert_eq!(
                        graph.set_undirected_edge_value(b, a, typed, value),
                        Ok(true)
                    );
                    had.insert(value);
                }
                Entry::Vacant(place) => {
                    assert_eq!(
                        graph.set_undirected_edge_value(a, b, typed, value),
                        Ok(false)
                    );
                    let added = graph.add_undirected_edge_with_value(a, b, typed, value);
                    if !starved(&added) {
                        added.unwrap();
                        place.insert(value);
                    }
                }
            }
        }
    }
}

/// Adds a few plain edges in one call, some naming nodes past the last, which it adds first.
/// The edges before one that fails are added, and none after; none is when the nodes are not.
fn extend<M: Memory>(graph: &mut Graph<M>, model: &mut Model, random: &mut Draws) {
    let past = model.alive.len() + 3;
    let edges: Vec<(usize, usize, u16)> = (0..=random.below(3))
        .map(|_| (random.below(past), random.below(past), random.pick(&PLAIN)))
        .collect();
    let named = edges.iter().map(|&(a, b, _)| a.max(b)).max().unwrap() + 1;
    let extended = graph.extend_with_edges(
        edges
            .iter()
            .map(|&(a, b, label)| (node(a), node(b), EdgeLabel::new(label))),
    );
    if named > model.alive.len() && graph.node_count() == model.alive.len() {
        // The nodes could not be added: no edge is, and the error names the first edge that
        // names the highest node.
        let e = extended.unwrap_err();
        assert!(matches!(e.error(), Error::OutOfMemory(_)));
        let first = edges.iter().position(|&(a, b, _)| a.max(b) + 1 == named);
        assert_eq!(Some(e.index()), first);
        return;
    }
    if named > model.alive.len() {
        model.alive.resize(named, true);
    }
    assert_eq!(graph.node_count(), model.alive.len());
    for (i, &(a, b, label)) in edges.iter().enumerate() {
        if !(model.alive[a] && model.alive[b]) {
            let e = extended.unwrap_err();
            assert_eq!((e.index(), e.error()), (i, Error::Deleted));
            return;
        }
        if let Err(e) = extended
            && e.index() == i
        {
            assert!(matches!(e.error(), Error::OutOfMemory(_)));
            return;
        }
        *model.edges.entry((label, a, b)).or_default() += 1;
    }
    extended.unwrap();
}

/// Adds or removes one of node `at`'s labels or properties, or removes the node, or takes
/// it into use again.
fn step_node<M: Memory>(graph: &mut Graph<M>, model: &mut Model, random: &mut Draws, at: usize) {
    let v = node(at);
    let alive = model.alive[at];
    match random.below(8) {
        0 => {
            let label = random.pick(&NODE_LABELS);
            let added = graph.add_node_label(v, NodeLabel::new(label));
            if starved(&added) {
                return;
            }
            if alive {
                assert_eq!(added, Ok(model.labels.insert((at, label))));
            } else {
                assert!(added.is_err());
            }
        }
        1 => {
            let label = random.pick(&NODE_LABELS);
            let removed = graph.remove_node_label(v, NodeLabel::new(label));
            if alive {
                assert_eq!(removed, Ok(model.labels.remove(&(at, label))));
            } else {
                assert!(!matches!(removed, Ok(true)));
            }
        }
        2..=4 => {
            let column = random.pick(&PROPERTIES);
            let value = u32::try_from(random.below(1 << 30)).unwrap();
            let set = graph.set_property(v, Property::<u32>::new(column), value);
            if starved(&set) {
                return;
            }
            if alive {
                set.unwrap();
                model.properties.insert((at, column), value);
            } else {
                assert_eq!(set, Err(Error::Deleted));
            }
        }
        7 => {
            let typed = Property::<u32>::new(random.pick(&PROPERTIES));
            let declared = graph.declare_property(typed);
            if starved(&declared) {
                return;
            }
            declared.unwrap();
            let low = LowLevel::new(graph);
            assert_eq!(low.column_width(typed), Some(4));
            assert_eq!(low.column_kind(typed), ValueKind::Unsigned);
        }
        5 => {
            let column = random.pick(&PROPERTIES);
            let removed = graph.remove_property(v, Property::<u32>::new(column));
            if alive {
                assert_eq!(removed, Ok(model.properties.remove(&(at, column))));
            } else {
                assert!(!matches!(removed, Ok(Some(_))));
            }
        }
        _ => {
            if alive && random.below(4) == 0 {
                // A removal that runs out of memory leaves the node being deleted: room is
                // made until it finishes.
                let mut removed = graph.remove_node(v);
                while starved(&removed) {
                    let cap = model.cap.as_ref().unwrap();
                    cap.set(cap.get() + 16);
                    removed = graph.remove_node(v);
                }
                removed.unwrap();
                model.remove(at);
            } else if alive {
                assert_eq!(graph.reuse_node(v), Err(Error::NotDeleted));
            } else {
                graph.reuse_node(v).unwrap();
                model.alive[at] = true;
            }
        }
    }
}

/// Checks that the nodes `at` names, handed out as they are read, are `gathered`, in its order,
/// whether taken one at a time or walked whole.
fn check_adjacent<M: Memory>(
    graph: &Graph<M>,
    (v, label, direction): (NodeId, EdgeLabel, Direction),
    gathered: &[NodeId],
) {
    let one_by_one: Vec<NodeId> = graph.iter_neighbors(v, label, direction).collect();
    assert_eq!(one_by_one, gathered);
    let mut walked = Vec::new();
    graph
        .iter_neighbors(v, label, direction)
        .for_each(|n| walked.push(n));
    assert_eq!(walked, gathered);
    let mut adjacent = graph.iter_neighbors(v, label, direction);
    let first = adjacent.next();
    let rest = adjacent.fold(Vec::new(), |mut rest, n| {
        rest.push(n);
        rest
    });
    assert_eq!(first, gathered.first().copied());
    assert_eq!(rest, gathered.get(1..).unwrap_or_default());
}

/// Checks that `graph.iter_edges` hands out what `edges_directed` gathers, in the same order,
/// one at a time, walked whole, and walked after a first step.
fn check_iter_edges<M: Memory>(
    graph: &Graph<M>,
    (v, label, direction): (NodeId, EdgeLabel<u32>, Direction),
) {
    let gathered: Vec<(NodeId, u32)> = graph.edges_directed(v, label, direction).collect();
    let one_by_one: Vec<(NodeId, u32)> = graph.iter_edges(v, label, direction).collect();
    assert_eq!(one_by_one, gathered);
    let mut walked = Vec::new();
    graph
        .iter_edges(v, label, direction)
        .for_each(|e| walked.push(e));
    assert_eq!(walked, gathered);
    let mut edges = graph.iter_edges(v, label, direction);
    let first = edges.next();
    let rest = edges.fold(Vec::new(), |mut rest, e| {
        rest.push(e);
        rest
    });
    assert_eq!(first, gathered.first().copied());
    assert_eq!(rest, gathered.get(1..).unwrap_or_default());
}

/// Checks node `ends.0`'s neighbors, degrees and edge labels, and those it shares with `ends.1`.
fn check_adjacency<M: Memory>(graph: &Graph<M>, model: &Model, ends: (usize, usize)) {
    let (at, other) = ends;
    let (v, w) = (node(at), node(other));
    for label in PLAIN.into_iter().chain(VALUED) {
        for direction in [Direction::Outgoing, Direction::Incoming] {
            let expected: Vec<NodeId> = model
                .neighbors(at, label, direction)
                .into_iter()
                .map(node)
                .collect();
            let typed: EdgeLabel = EdgeLabel::new(label);
            assert_eq!(graph.sorted_neighbors(v, typed, direction), expected);
            assert_eq!(
                usize::try_from(graph.degree(v, typed, direction)).unwrap(),
                expected.len()
            );
            let mut seen: Vec<NodeId> = graph
                .neighbors_directed(v, typed, direction)
                .into_iter()
                .collect();
            check_adjacent(graph, (v, typed, direction), &seen);
            seen.sort_unstable();
            assert_eq!(seen, expected);
            assert_eq!(graph.has_edges(v, typed, direction), !expected.is_empty());
            let theirs: Vec<NodeId> = model
                .neighbors(other, label, direction)
                .into_iter()
                .map(node)
                .collect();
            let mut common: Vec<NodeId> = expected
                .iter()
                .filter(|n| theirs.contains(n))
                .copied()
                .collect();
            common.dedup();
            assert_eq!(graph.common_neighbors(v, w, typed, direction), common);
        }
    }
    for label in UNDIRECTED.into_iter().chain(UNDIRECTED_VALUED) {
        let expected: Vec<NodeId> = model
            .neighbors(at, label, Direction::Undirected)
            .into_iter()
            .map(node)
            .collect();
        let typed: EdgeLabel = EdgeLabel::new(label);
        assert_eq!(
            graph.sorted_neighbors(v, typed, Direction::Undirected),
            expected
        );
        let gathered: Vec<NodeId> = graph
            .neighbors_directed(v, typed, Direction::Undirected)
            .into_iter()
            .collect();
        check_adjacent(graph, (v, typed, Direction::Undirected), &gathered);
        assert_eq!(
            graph.has_edges(v, typed, Direction::Undirected),
            !expected.is_empty()
        );
    }
    for direction in [
        Direction::Outgoing,
        Direction::Incoming,
        Direction::Undirected,
    ] {
        let mut labels: Vec<u16> = graph
            .edge_labels(v, direction)
            .into_iter()
            .map(EdgeLabel::id)
            .collect();
        labels.sort_unstable();
        assert_eq!(labels, model.labels_at(at, direction));
    }
}

/// Checks everything the graph says about node `ends.0`, and about edges from it to `ends.1`.
fn check_node<M: Memory>(graph: &Graph<M>, model: &Model, ends: (usize, usize)) {
    let (at, other) = ends;
    let (v, w) = (node(at), node(other));
    check_adjacency(graph, model, ends);
    for label in PLAIN {
        assert_eq!(
            graph.contains_edge(v, w, EdgeLabel::<()>::new(label)),
            model.edges.contains_key(&(label, at, other))
        );
    }
    for label in VALUED {
        let typed: EdgeLabel<u32> = EdgeLabel::new(label);
        assert_eq!(
            graph.edge_value(v, w, typed).ok().flatten(),
            model.valued.get(&(label, at, other)).copied()
        );
        check_iter_edges(graph, (v, typed, Direction::Outgoing));
        let mut got: Vec<(NodeId, u32)> = graph
            .edges_directed(v, typed, Direction::Outgoing)
            .collect();
        got.sort_unstable();
        let expected: Vec<(NodeId, u32)> = model
            .valued
            .iter()
            .filter(|&(&(l, from, _), _)| l == label && from == at)
            .map(|(&(_, _, to), &value)| (node(to), value))
            .collect();
        assert_eq!(got, expected);
        let mut visited = Vec::new();
        LowLevel::new(graph).visit_valued(v, typed, Direction::Outgoing, |end, value| {
            visited.push((end, value));
        });
        visited.sort_unstable();
        assert_eq!(visited, expected);
    }
    for label in UNDIRECTED_VALUED {
        let typed: EdgeLabel<u32> = EdgeLabel::new(label);
        let (low, high) = ordered(at, other);
        let had = model.undirected_valued.get(&(label, low, high)).copied();
        assert_eq!(graph.undirected_edge_value(v, w, typed).ok().flatten(), had);
        assert_eq!(graph.undirected_edge_value(w, v, typed).ok().flatten(), had);
        check_iter_edges(graph, (v, typed, Direction::Undirected));
        let mut got: Vec<(NodeId, u32)> = graph
            .edges_directed(v, typed, Direction::Undirected)
            .collect();
        got.sort_unstable();
        let mut expected: Vec<(NodeId, u32)> = model
            .undirected_valued
            .iter()
            .filter(|&(&(l, _, _), _)| l == label)
            .filter_map(|(&(_, a, b), &value)| beside(at, (a, b)).map(|end| (node(end), value)))
            .collect();
        expected.sort_unstable();
        assert_eq!(got, expected);
    }
    for label in UNDIRECTED {
        let (low, high) = ordered(at, other);
        let has = model.undirected.contains_key(&(label, low, high));
        let typed: EdgeLabel = EdgeLabel::new(label);
        assert_eq!(graph.contains_undirected_edge(v, w, typed), has);
        assert_eq!(graph.contains_undirected_edge(w, v, typed), has);
    }
    for label in NODE_LABELS {
        let has = graph.has_node_label(v, NodeLabel::new(label));
        assert_eq!(has.unwrap_or(false), model.labels.contains(&(at, label)));
    }
    if model.alive[at] {
        let mut labels: Vec<u16> = graph
            .node_labels(v)
            .unwrap()
            .into_iter()
            .map(NodeLabel::id)
            .collect();
        labels.sort_unstable();
        let expected: Vec<u16> = model
            .labels
            .iter()
            .filter(|&&(n, _)| n == at)
            .map(|&(_, l)| l)
            .collect();
        assert_eq!(labels, expected);
    }
    for column in PROPERTIES {
        let value = graph.property(v, Property::<u32>::new(column));
        assert_eq!(
            value.ok().flatten(),
            model.properties.get(&(at, column)).copied()
        );
    }
}

/// The value of the edge between `at` and `end` of valued `label`, as the graph keeps its bytes,
/// or none for a plain label.
fn value_at(model: &Model, label: u16, at: usize, end: usize, direction: Direction) -> Vec<u8> {
    let value = match direction {
        Direction::Outgoing => model.valued.get(&(label, at, end)),
        Direction::Incoming => model.valued.get(&(label, end, at)),
        Direction::Undirected => {
            let (low, high) = ordered(at, end);
            model.undirected_valued.get(&(label, low, high))
        }
    };
    value.map(|x| x.to_le_bytes().to_vec()).unwrap_or_default()
}

/// Checks node `ends.0`'s edges read by a range of other ends, and in ascending order of the
/// other end from a node on, stopped part way or not, with bounds drawn around `ends.1`.
fn check_ranges<M: Memory>(
    graph: &Graph<M>,
    model: &Model,
    random: &mut Draws,
    ends: (usize, usize),
) {
    let (at, other) = ends;
    let v = node(at);
    let (low, high) = ordered(other, random.below(model.alive.len() + 2));
    let bounds = match random.below(5) {
        0 => (Bound::Included(node(low)), Bound::Excluded(node(high))),
        1 => (Bound::Excluded(node(low)), Bound::Included(node(high))),
        2 => (Bound::Included(node(low)), Bound::Unbounded),
        3 => (Bound::Unbounded, Bound::Included(node(high))),
        _ => (Bound::Excluded(node(low)), Bound::Excluded(node(high))),
    };
    let direction = random.pick(&[
        Direction::Outgoing,
        Direction::Incoming,
        Direction::Undirected,
    ]);
    let labels: &[u16] = if direction == Direction::Undirected {
        &[7, 2048, 9, 3000]
    } else {
        &[0, 1, 1983, 1984, 6080, 65535, 2, 1985, 40000]
    };
    for &label in labels {
        let typed: EdgeLabel = EdgeLabel::new(label);
        let all = model.neighbors(at, label, direction);
        let inside: Vec<NodeId> = all
            .iter()
            .map(|&end| node(end))
            .filter(|end| bounds.contains(end))
            .collect();
        assert_eq!(
            graph.neighbors_in_range(v, typed, direction, bounds),
            inside
        );
        if VALUED.contains(&label) || UNDIRECTED_VALUED.contains(&label) {
            let mut got: Vec<(NodeId, u32)> = graph
                .edges_in_range(v, EdgeLabel::<u32>::new(label), direction, bounds)
                .collect();
            got.sort_unstable();
            let expected: Vec<(NodeId, u32)> = inside
                .iter()
                .map(|&end| {
                    let bytes = value_at(model, label, at, end.index(), direction);
                    (end, u32::from_le_bytes(bytes.try_into().unwrap()))
                })
                .collect();
            assert_eq!(got, expected);
        }
        let from = low;
        let ascending: Vec<(NodeId, Vec<u8>)> = all
            .iter()
            .filter(|&&end| end >= from)
            .map(|&end| (node(end), value_at(model, label, at, end, direction)))
            .collect();
        let most = random.below(ascending.len() + 2);
        let mut seen = Vec::new();
        let stop = LowLevel::new(graph).visit_range(
            v,
            typed,
            direction,
            node(from)..,
            Order::Ascending,
            |end, value| {
                seen.push((end, value.to_vec()));
                if seen.len() == most {
                    ControlFlow::Break(())
                } else {
                    ControlFlow::Continue(())
                }
            },
        );
        assert!(seen.windows(2).all(|w| w[0].0 <= w[1].0), "not ascending");
        let mut sorted = seen.clone();
        sorted.sort();
        let mut want = ascending[..seen.len().min(ascending.len())].to_vec();
        want.sort();
        if most > 0 && most <= ascending.len() {
            assert_eq!(stop, Some(()));
            assert_eq!(seen.len(), most);
        } else {
            assert_eq!(stop, None);
            assert_eq!(seen.len(), ascending.len());
        }
        assert_eq!(sorted, want);
    }
}

/// Builds a graph anew from the model's directed edges, all at once, by [`Graph::from_edges`]
/// for plain ones or by [`LowLevelMut::bulk_load`] for plain and valued ones, and checks it holds
/// them as the model does.
fn check_rebuilt(model: &Model, random: &mut Draws) {
    let plain = model
        .edges
        .iter()
        .flat_map(|(&(label, a, b), &count)| (0..count).map(move |_| (label, a, b)));
    let values: Vec<[u8; 4]> = model.valued.values().map(|x| x.to_le_bytes()).collect();
    let (graph, with_values) = if random.below(2) == 0 {
        let edges: Vec<_> = plain
            .map(|(label, a, b)| (node(a), node(b), EdgeLabel::new(label)))
            .collect();
        let Ok(graph) = Graph::from_edges(edges) else {
            return;
        };
        (graph, false)
    } else {
        let mut graph = Graph::new();
        graph
            .add_nodes(u32::try_from(model.alive.len()).unwrap())
            .unwrap();
        for label in VALUED {
            graph.declare_label(EdgeLabel::<u32>::new(label)).unwrap();
        }
        let mut low = LowLevelMut::new(&mut graph);
        let mut edges: Vec<Edge<'_>> = plain
            .map(|(label, a, b)| Edge::new(node(a), node(b), EdgeLabel::<()>::new(label)))
            .collect();
        edges.extend(
            model
                .valued
                .keys()
                .zip(&values)
                .map(|(&(label, a, b), value)| {
                    Edge::with(node(a), node(b), EdgeLabel::<()>::new(label), value)
                }),
        );
        if low.bulk_load(&edges).is_err() {
            return;
        }
        (graph, true)
    };
    for at in 0..graph.node_count() {
        let v = node(at);
        for direction in [Direction::Outgoing, Direction::Incoming] {
            for label in PLAIN {
                let expected: Vec<NodeId> = model
                    .neighbors(at, label, direction)
                    .into_iter()
                    .map(node)
                    .collect();
                assert_eq!(
                    graph.sorted_neighbors(v, EdgeLabel::<()>::new(label), direction),
                    expected
                );
            }
        }
        for label in VALUED.into_iter().filter(|_| with_values) {
            let typed: EdgeLabel<u32> = EdgeLabel::new(label);
            let mut got: Vec<(NodeId, u32)> = graph
                .edges_directed(v, typed, Direction::Outgoing)
                .collect();
            got.sort_unstable();
            let expected: Vec<(NodeId, u32)> = model
                .valued
                .iter()
                .filter(|&(&(l, from, _), _)| l == label && from == at)
                .map(|(&(_, _, to), &value)| (node(to), value))
                .collect();
            assert_eq!(got, expected);
        }
    }
}

/// Checks the graph's totals and every node.
fn check_all<M: Memory>(graph: &Graph<M>, model: &Model) {
    assert_eq!(graph.node_count(), model.alive.len());
    assert_eq!(
        graph.live_node_count(),
        model.alive.iter().filter(|&&alive| alive).count()
    );
    assert_eq!(graph.edge_count(), model.edge_count());
    let live: Vec<NodeId> = (0..model.alive.len())
        .filter(|&n| model.alive[n])
        .map(node)
        .collect();
    assert_eq!(graph.node_indices().collect::<Vec<_>>(), live);
    for label in NODE_LABELS {
        let expected: Vec<NodeId> = model
            .labels
            .iter()
            .filter(|&&(_, l)| l == label)
            .map(|&(n, _)| node(n))
            .collect();
        let mut got: Vec<NodeId> = graph.nodes_with_label(NodeLabel::new(label)).collect();
        got.sort_unstable();
        assert_eq!(got, expected);
        assert_eq!(
            usize::try_from(graph.node_label_count(NodeLabel::new(label))).unwrap(),
            expected.len()
        );
    }
    for column in PROPERTIES {
        let count = model
            .properties
            .keys()
            .filter(|&&(_, c)| c == column)
            .count();
        let typed = Property::<u32>::new(column);
        assert_eq!(graph.nodes_in_range(typed, ..).count(), count);
        for (low, high) in [(0, 1 << 28), (1 << 28, 3 << 28), (3 << 28, u32::MAX)] {
            let got: Vec<(NodeId, u32)> = graph.nodes_in_range(typed, low..high).collect();
            let expected: Vec<(NodeId, u32)> = model
                .properties
                .iter()
                .filter(|&(&(_, c), &value)| c == column && (low..high).contains(&value))
                .map(|(&(n, _), &value)| (node(n), value))
                .collect();
            assert_eq!(got, expected, "ascending by node");
        }
        if count > 0 {
            let low = LowLevel::new(graph);
            assert_eq!(low.column_width(typed), Some(4));
            assert_eq!(low.column_kind(typed), ValueKind::Unsigned);
        }
    }
    for i in 0..model.alive.len() {
        check_node(graph, model, (i, (i * 7 + 3) % model.alive.len()));
    }
}

/// The graph copied, written out and read back, or its memory's bytes taken and opened again.
fn round_trip(graph: &mut Graph, random: &mut Draws) -> Graph {
    match random.below(3) {
        0 => graph.clone(),
        1 => {
            let mut bytes = Vec::new();
            graph.write_to(&mut bytes).unwrap();
            Graph::read_from(bytes.as_slice()).unwrap()
        }
        _ => {
            let bytes = graph.clone().into_memory().into_bytes();
            Graph::open_checked(HeapMemory::from_bytes(bytes).unwrap()).unwrap()
        }
    }
}

/// Runs `steps` on a graph and the model, checking the graph's answers as it goes.
pub(crate) fn run(steps: &[Draws]) {
    let mut graph = Graph::new();
    let mut model = Model::default();
    for (k, draws) in (1..).zip(steps) {
        let mut random = *draws;
        step(&mut graph, &mut model, &mut random);
        if k % 40 == 0 {
            graph = round_trip(&mut graph, &mut random);
        }
        if k % 500 == 0 {
            check_all(&graph, &model);
        }
    }
    check_all(&graph, &model);
}

/// As [`run`], in a memory whose cap is raised by a page every 50 steps, and the graph opened
/// again from its memory instead of copied, every other time checking every byte of it.
pub(crate) fn run_capped(steps: &[Draws]) {
    let cap = Rc::new(Cell::new(2));
    let memory = Capped {
        inner: HeapMemory::new(),
        cap: Rc::clone(&cap),
    };
    let mut graph = Graph::new_in(memory).unwrap();
    let mut model = Model {
        cap: Some(Rc::clone(&cap)),
        ..Model::default()
    };
    for (k, draws) in (1..).zip(steps) {
        step(&mut graph, &mut model, &mut { *draws });
        if k % 50 == 0 {
            cap.set(cap.get() + 1);
        }
        if k % 400 == 0 {
            graph = Graph::open_checked(graph.into_memory()).unwrap();
        } else if k % 200 == 0 {
            graph = Graph::open(graph.into_memory()).unwrap();
        }
        if k % 500 == 0 {
            check_all(&graph, &model);
        }
    }
    check_all(&graph, &model);
}

#[cfg(test)]
mod runs {
    use proptest::prelude::*;

    use super::super::draws::strategy::{config, runs};
    use super::{run, run_capped};

    proptest! {
        #![proptest_config(config(24))]

        #[test]
        fn the_graph_answers_as_the_model_does(steps in runs(1500)) {
            run(&steps);
        }
    }

    proptest! {
        #![proptest_config(config(16))]

        #[test]
        fn a_write_that_runs_out_of_memory_changes_nothing(steps in runs(1500)) {
            run_capped(&steps);
        }
    }
}
