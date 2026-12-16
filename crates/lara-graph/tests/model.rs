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

use alloc::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use alloc::rc::Rc;
use core::cell::Cell;
use lara_graph::memory::{GrowFailed, HeapMemory, Memory};
use lara_graph::{Direction, EdgeLabel, Error, Graph, NodeId, NodeLabel, Property};

/// Plain edge labels: the first, the last of the header's table and the first past it, one of a
/// far extension page and the last.
const PLAIN: [u16; 6] = [0, 1, 1983, 1984, 6080, 65535];
/// Edge labels whose edges carry a `u32`, one in each region of the label table.
const VALUED: [u16; 3] = [2, 1985, 40000];
/// Labels of undirected edges.
const UNDIRECTED: [u16; 2] = [7, 2048];
/// Node labels: in the record, past it, and far.
const NODE_LABELS: [u16; 5] = [0, 1, 63, 64, 4096];
/// Properties: the first and last of the first directory page, the first past it, and the last.
const PROPERTIES: [u16; 4] = [0, 255, 256, 65535];

/// A small xorshift generator: the test is the same on every run.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(n).unwrap()).unwrap()
    }

    fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len())]
    }
}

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
    labels: BTreeSet<(usize, u16)>,
    properties: BTreeMap<(usize, u16), u32>,
    /// The cap of the graph's memory, when it has one.
    cap: Option<Rc<Cell<u64>>>,
}

impl Model {
    fn edge_count(&self) -> usize {
        let plain: u32 = self.edges.values().chain(self.undirected.values()).sum();
        usize::try_from(plain).unwrap() + self.valued.len()
    }

    /// Forgets node `v` and everything on it.
    fn remove(&mut self, v: usize) {
        self.alive[v] = false;
        self.edges.retain(|&(_, a, b), _| a != v && b != v);
        self.valued.retain(|&(_, a, b), _| a != v && b != v);
        self.undirected.retain(|&(_, a, b), _| a != v && b != v);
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
        out.sort_unstable();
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
fn step<M: Memory>(graph: &mut Graph<M>, model: &mut Model, random: &mut Random) {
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
    let nodes = model.alive.len();
    let ends = (random.below(nodes), random.below(nodes));
    match random.below(20) {
        0..=8 => step_edge(graph, model, random, ends),
        9..=15 => step_node(graph, model, random, ends.0),
        _ => check_node(graph, model, ends),
    }
}

/// Adds or removes an edge between the nodes `ends`, or sets its value.
fn step_edge<M: Memory>(
    graph: &mut Graph<M>,
    model: &mut Model,
    random: &mut Random,
    ends: (usize, usize),
) {
    let (from, to) = (node(ends.0), node(ends.1));
    let live = model.alive[ends.0] && model.alive[ends.1];
    match random.below(9) {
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
                let (low, high) = ordered(ends.0, ends.1);
                *model.undirected.entry((label, low, high)).or_default() += 1;
            } else {
                assert_eq!(added, Err(Error::Deleted));
            }
        }
    }
}

/// Adds or removes one of node `at`'s labels or properties, or removes the node.
fn step_node<M: Memory>(graph: &mut Graph<M>, model: &mut Model, random: &mut Random, at: usize) {
    let v = node(at);
    let alive = model.alive[at];
    match random.below(7) {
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
            }
        }
    }
}

/// Checks everything the graph says about node `ends.0`, and about edges from it to `ends.1`.
fn check_node<M: Memory>(graph: &Graph<M>, model: &Model, ends: (usize, usize)) {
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
        }
    }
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
    for column in PROPERTIES {
        let value = graph.property(v, Property::<u32>::new(column));
        assert_eq!(
            value.ok().flatten(),
            model.properties.get(&(at, column)).copied()
        );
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
    }
    for column in PROPERTIES {
        let count = model
            .properties
            .keys()
            .filter(|&&(_, c)| c == column)
            .count();
        assert_eq!(
            graph
                .nodes_in_range(Property::<u32>::new(column), ..)
                .count(),
            count
        );
    }
    for i in 0..model.alive.len() {
        check_node(graph, model, (i, (i * 7 + 3) % model.alive.len()));
    }
}

/// The graph copied, or written out and read back.
fn round_trip(graph: &mut Graph, random: &mut Random) -> Graph {
    if random.below(2) == 0 {
        graph.clone()
    } else {
        let mut bytes = Vec::new();
        graph.write_to(&mut bytes).unwrap();
        Graph::read_from(bytes.as_slice()).unwrap()
    }
}

fn run(seed: u64, steps: usize) {
    let mut random = Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut graph = Graph::new();
    let mut model = Model::default();
    for k in 1..=steps {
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
/// again from its memory instead of copied.
fn run_capped(seed: u64, steps: usize) {
    let mut random = Random(seed.wrapping_mul(0xD1B5_4A32_D192_ED03) | 1);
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
    for k in 1..=steps {
        step(&mut graph, &mut model, &mut random);
        if k % 50 == 0 {
            cap.set(cap.get() + 1);
        }
        if k % 200 == 0 {
            graph = Graph::open(graph.into_memory()).unwrap();
        }
        if k % 500 == 0 {
            check_all(&graph, &model);
        }
    }
    check_all(&graph, &model);
}

#[test]
fn the_graph_answers_as_the_model_does() {
    for seed in 0..12 {
        run(seed, 1500);
    }
}

#[test]
fn a_write_that_runs_out_of_memory_changes_nothing() {
    for seed in 0..8 {
        run_capped(seed, 1500);
    }
}
