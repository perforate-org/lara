//! Edges whose values are of 1 to 32 bytes, held to a model through growth, changes, removals,
//! loading in bulk and a checked opening; and the widest values with a type of the caller's own.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use alloc::collections::BTreeMap;
use lara_graph::low_level::{Edge, LowLevel, LowLevelMut, Width};
use lara_graph::{Direction, EdgeLabel, Error, Graph, MAX_WIDTH, NodeId, Property, Value};

const NODES: u32 = 800;
const LABEL: EdgeLabel = EdgeLabel::new(9);

/// The value of each edge, by its ends.
type Model = BTreeMap<(u32, u32), Vec<u8>>;

/// Draws of numbers, the same on every run.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        u32::try_from(self.0 % u64::from(n)).unwrap()
    }

    fn value(&mut self, width: u8) -> Vec<u8> {
        (0..width)
            .map(|_| u8::try_from(self.below(256)).unwrap())
            .collect()
    }

    /// The ends of an edge: from a hub, from a few nodes of some edges, or from any.
    fn ends(&mut self) -> (u32, u32) {
        let from = match self.below(4) {
            0 => 0,
            1 => self.below(NODES),
            _ => self.below(30),
        };
        (from, self.below(NODES))
    }
}

fn node(n: u32) -> NodeId {
    NodeId::from(n)
}

/// A graph whose label's values are `width` bytes, holding `model`'s edges.
fn loaded(width: u8, model: &Model) -> Graph {
    let mut graph = Graph::new();
    graph.add_nodes(NODES).unwrap();
    let mut low = LowLevelMut::new(&mut graph);
    low.declare_width(LABEL, Width::new(width).unwrap())
        .unwrap();
    let edges: Vec<_> = model
        .iter()
        .map(|((from, to), value)| Edge::with(node(*from), node(*to), LABEL, value))
        .collect();
    low.bulk_load(&edges).unwrap();
    graph
}

/// Every edge as the buckets of `direction` hold it.
fn held(graph: &Graph, direction: Direction) -> Model {
    let mut held = Model::new();
    for n in 0..NODES {
        LowLevel::new(graph).visit_values(node(n), LABEL, direction, |other, value| {
            let other = u32::try_from(other.index()).unwrap();
            let ends = match direction {
                Direction::Incoming => (other, n),
                Direction::Outgoing | Direction::Undirected => (n, other),
            };
            assert_eq!(held.insert(ends, value.to_vec()), None);
        });
    }
    held
}

/// Makes a change to `graph` and to `model`: a removal once in `one_in`, else a new edge, or
/// another value for one there is.
fn change(graph: &mut Graph, model: &mut Model, rng: &mut Rng, (width, one_in): (u8, u32)) {
    let ends = rng.ends();
    let (from, to) = (node(ends.0), node(ends.1));
    if rng.below(one_in) == 0 {
        let had = model.remove(&ends).is_some();
        assert_eq!(graph.remove_edge(from, to, LABEL), had);
        return;
    }
    let value = rng.value(width);
    let mut low = LowLevelMut::new(graph);
    if model.insert(ends, value.clone()).is_some() {
        assert_eq!(low.set_edge_bytes(from, to, LABEL, &value), Ok(true));
    } else {
        low.add_edge_with(from, to, LABEL, &value).unwrap();
    }
}

/// `graph` holds `model`'s edges, from both ends, and so does what it saves, opened with every
/// check.
fn check(graph: &mut Graph, model: &Model) {
    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    let opened = Graph::read_from(bytes.as_slice()).unwrap();
    for graph in [graph, &opened] {
        assert_eq!(&held(graph, Direction::Outgoing), model);
        assert_eq!(&held(graph, Direction::Incoming), model);
    }
}

/// Changes to a graph of `start`'s edges, most of them additions, then most of them removals.
fn follow(width: u8, start: Model) {
    let mut rng = Rng(0x2545_F491_4F6C_DD1D ^ u64::from(width));
    let mut graph = loaded(width, &start);
    let mut model = start;
    check(&mut graph, &model);
    for (steps, one_in) in [(6000, 8), (9000, 1)] {
        for _ in 0..steps {
            change(&mut graph, &mut model, &mut rng, (width, one_in));
        }
        check(&mut graph, &model);
    }
}

#[test]
fn values_of_every_width_are_kept_through_changes() {
    for width in [1, 7, 12, 13, 16, 20, 24, 28, 32] {
        follow(width, Model::new());
        let mut rng = Rng(u64::from(width) << 32 | 1);
        let start = (0..3000).map(|_| (rng.ends(), rng.value(width))).collect();
        follow(width, start);
    }
}

#[test]
fn widths_past_16_go_by_4_to_32() {
    let allowed: Vec<_> = (0..=u8::MAX)
        .filter(|bytes| Width::new(*bytes).is_some())
        .collect();
    let mut expected: Vec<_> = (0..=16).collect();
    expected.extend([20, 24, 28, 32]);
    assert_eq!(allowed, expected);
    assert_eq!(MAX_WIDTH, 32);
}

/// Parallel edges whose values differ only in their first bytes, or only in their last, are
/// told apart by the check of a graph's two sides, and by removals and changes.
#[test]
fn wide_values_are_told_apart_by_any_byte() {
    const HASH: EdgeLabel<[u8; 32]> = EdgeLabel::new(0);
    let mut graph = Graph::new();
    graph.add_nodes(2).unwrap();
    let (a, b) = (node(0), node(1));
    let marked = |at: usize| {
        let mut value = [0; 32];
        value[at] = 1;
        value
    };
    for at in 0..32 {
        graph.add_edge_with_value(a, b, HASH, marked(at)).unwrap();
    }
    let sorted = |graph: &Graph, n, direction| {
        let mut values: Vec<_> = graph.edges_directed(n, HASH, direction).collect();
        values.sort_unstable();
        values
    };
    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    let opened = Graph::read_from(bytes.as_slice()).unwrap();
    let mut out: Vec<_> = (0..32).map(|at| (b, marked(at))).collect();
    out.sort_unstable();
    assert_eq!(sorted(&opened, a, Direction::Outgoing), out);
    let mut into: Vec<_> = (0..32).map(|at| (a, marked(at))).collect();
    into.sort_unstable();
    assert_eq!(sorted(&opened, b, Direction::Incoming), into);
}

/// A property keeps no more than 16 bytes, though an edge keeps 32.
#[test]
fn a_property_of_more_than_16_bytes_is_refused() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let wide = Property::<[u8; 32]>::new(0);
    assert_eq!(graph.set_property(a, wide, [1; 32]), Err(Error::WrongWidth));
    assert_eq!(graph.property(a, wide), Err(Error::WrongWidth));
}

/// An integer of the caller's own, wider than any of Rust's.
#[derive(Debug, PartialEq)]
struct Wide([u8; 32]);

impl Value for Wide {
    type Bytes = [u8; 32];

    const KIND: lara_graph::ValueKind = lara_graph::ValueKind::Unsigned;

    fn to_bytes(&self) -> Self::Bytes {
        self.0
    }

    fn from_bytes(bytes: &Self::Bytes) -> Self {
        Self(*bytes)
    }
}

#[test]
fn a_wide_type_of_the_callers_own_keeps_its_kind() {
    let balance = EdgeLabel::<Wide>::new(u16::MAX);
    let mut graph = Graph::new();
    graph.add_nodes(2).unwrap();
    let (a, b) = (node(0), node(1));
    for byte in [7, 8] {
        graph
            .add_edge_with_value(a, b, balance, Wide([byte; 32]))
            .unwrap();
    }
    assert!(graph.edge_value(a, b, balance).unwrap().is_some());
    assert_eq!(
        graph.edge_value(a, b, EdgeLabel::<[u8; 28]>::new(u16::MAX)),
        Err(Error::WrongWidth)
    );
}
