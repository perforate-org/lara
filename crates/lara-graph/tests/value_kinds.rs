//! A label keeps the kind of its values beside their width: a value written as one type is not
//! read or overwritten as another of the same width, raw bytes read any kind, and the kind is in
//! the graph's bytes.

use lara_graph::low_level::{Edge, LowLevel, LowLevelMut, Width};
use lara_graph::{Direction, EdgeLabel, Error, Graph, NodeId, Value, ValueKind};

const COUNT: EdgeLabel<u64> = EdgeLabel::new(5);
const COUNT_AS_SIGNED: EdgeLabel<i64> = EdgeLabel::new(5);
const COUNT_AS_FLOAT: EdgeLabel<f64> = EdgeLabel::new(5);
const COUNT_AS_BYTES: EdgeLabel<[u8; 8]> = EdgeLabel::new(5);
/// A label past the header's table, whose byte lies on a page of its own.
const FAR: EdgeLabel<f64> = EdgeLabel::new(u16::MAX);
const FAR_AS_COUNT: EdgeLabel<u64> = EdgeLabel::new(u16::MAX);

/// A type of the caller's own, kept as a float is.
#[derive(Debug, PartialEq)]
struct Meters(f64);

impl Value for Meters {
    type Bytes = [u8; 8];

    fn to_bytes(&self) -> Self::Bytes {
        self.0.to_le_bytes()
    }

    fn from_bytes(bytes: &Self::Bytes) -> Self {
        Self(f64::from_le_bytes(*bytes))
    }
}

#[expect(clippy::unwrap_used, reason = "a test's helper fails as the test does")]
fn pair() -> (Graph, NodeId, NodeId) {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    (graph, a, b)
}

#[expect(clippy::unwrap_used, reason = "a test's helper fails as the test does")]
fn kind_after_a_value<V: Value>(value: V) -> ValueKind {
    let (mut graph, a, b) = pair();
    let label = EdgeLabel::<V>::new(1);
    graph.add_edge_with_value(a, b, label, value).unwrap();
    LowLevel::new(&graph).kind(label)
}

#[test]
fn a_first_value_declares_its_kind() {
    assert_eq!(kind_after_a_value(true), ValueKind::Bool);
    assert_eq!(kind_after_a_value(1_u8), ValueKind::Unsigned);
    assert_eq!(kind_after_a_value(1_u128), ValueKind::Unsigned);
    assert_eq!(kind_after_a_value(-1_i16), ValueKind::Signed);
    assert_eq!(kind_after_a_value(-1_i128), ValueKind::Signed);
    assert_eq!(kind_after_a_value(1.5_f32), ValueKind::Float);
    assert_eq!(kind_after_a_value(1.5_f64), ValueKind::Float);
    assert_eq!(kind_after_a_value([7_u8; 16]), ValueKind::RawBytes);
    assert_eq!(kind_after_a_value(Meters(2.0)), ValueKind::Custom);
    let (graph, ..) = pair();
    assert_eq!(LowLevel::new(&graph).kind(COUNT), ValueKind::RawBytes);
}

#[test]
fn another_kind_of_the_same_width_is_refused() {
    let (mut graph, a, b) = pair();
    graph.add_edge_with_value(a, b, COUNT, 9).unwrap();
    assert_eq!(
        graph.add_edge_with_value(a, b, COUNT_AS_FLOAT, 1.0),
        Err(Error::WrongKind)
    );
    assert_eq!(
        graph.set_edge_value(a, b, COUNT_AS_SIGNED, -1),
        Err(Error::WrongKind)
    );
    assert_eq!(
        graph.edge_value(a, b, COUNT_AS_FLOAT),
        Err(Error::WrongKind)
    );
    assert_eq!(
        graph.edge_value(a, b, COUNT_AS_SIGNED),
        Err(Error::WrongKind)
    );
    assert_eq!(
        graph.edge_value(a, b, EdgeLabel::<Meters>::new(COUNT.id())),
        Err(Error::WrongKind)
    );
    assert_eq!(
        graph
            .edges_directed(a, COUNT_AS_FLOAT, Direction::Outgoing)
            .count(),
        0
    );
    assert_eq!(
        graph
            .edges_in_range(a, COUNT_AS_SIGNED, Direction::Outgoing, ..)
            .count(),
        0
    );
    let mut seen = 0;
    LowLevel::new(&graph).visit_valued(a, COUNT_AS_FLOAT, Direction::Outgoing, |_, _| seen += 1);
    assert_eq!(seen, 0);
    assert_eq!(graph.edge_value(a, b, COUNT).unwrap(), Some(9));
    assert_eq!(
        graph
            .edges_directed(a, COUNT, Direction::Outgoing)
            .collect::<Vec<_>>(),
        [(b, 9)]
    );
}

#[test]
fn raw_bytes_read_and_write_any_kind_and_leave_it() {
    let (mut graph, a, b) = pair();
    graph.add_edge_with_value(a, b, COUNT, 9).unwrap();
    assert_eq!(
        graph.edge_value(a, b, COUNT_AS_BYTES).unwrap(),
        Some(9_u64.to_le_bytes())
    );
    assert!(
        graph
            .set_edge_value(a, b, COUNT_AS_BYTES, 11_u64.to_le_bytes())
            .unwrap()
    );
    LowLevelMut::new(&mut graph)
        .declare_width(COUNT, Width::new(8).unwrap())
        .unwrap();
    assert_eq!(LowLevel::new(&graph).kind(COUNT), ValueKind::Unsigned);
    assert_eq!(graph.edge_value(a, b, COUNT).unwrap(), Some(11));
}

#[test]
fn a_type_is_declared_over_raw_bytes_only_before_edges() {
    let (mut graph, a, b) = pair();
    let width = Width::new(8).unwrap();
    // Declared as bytes, without edges: the first value of a type makes the label its kind.
    LowLevelMut::new(&mut graph)
        .declare_width(COUNT, width)
        .unwrap();
    assert_eq!(
        graph.add_edge_with_value(a, NodeId::new(9), COUNT, 1),
        Err(Error::UnknownNode)
    );
    assert_eq!(LowLevel::new(&graph).kind(COUNT), ValueKind::RawBytes);
    assert_eq!(LowLevel::new(&graph).width(COUNT), width);
    graph.add_edge_with_value(a, b, COUNT, 1).unwrap();
    assert_eq!(LowLevel::new(&graph).kind(COUNT), ValueKind::Unsigned);

    // Written as bytes: the label stays raw bytes, which no type but bytes reads.
    let (mut graph, a, b) = pair();
    let mut low = LowLevelMut::new(&mut graph);
    low.declare_width(COUNT, width).unwrap();
    low.add_edge_with(a, b, COUNT, &3_u64.to_le_bytes())
        .unwrap();
    assert_eq!(
        graph.add_edge_with_value(b, a, COUNT, 1),
        Err(Error::WrongKind)
    );
    assert_eq!(graph.edge_value(a, b, COUNT), Err(Error::WrongKind));
    assert_eq!(
        graph.edge_value(a, b, COUNT_AS_BYTES).unwrap(),
        Some(3_u64.to_le_bytes())
    );
}

#[test]
fn a_declared_label_keeps_its_kind_through_a_load_of_bytes() {
    let (mut graph, a, b) = pair();
    graph.declare_label(FAR).unwrap();
    graph.declare_label(FAR).unwrap();
    assert_eq!(graph.declare_label(FAR_AS_COUNT), Err(Error::WrongKind));
    assert_eq!(
        graph.declare_label(EdgeLabel::<f32>::new(FAR.id())),
        Err(Error::WrongWidth)
    );
    let bytes = 2.5_f64.to_le_bytes();
    LowLevelMut::new(&mut graph)
        .bulk_load(&[Edge::with(a, b, FAR, &bytes)])
        .unwrap();
    assert_eq!(LowLevel::new(&graph).kind(FAR), ValueKind::Float);
    assert_eq!(graph.edge_value(a, b, FAR).unwrap(), Some(2.5));
    assert_eq!(graph.edge_value(a, b, FAR_AS_COUNT), Err(Error::WrongKind));
}

#[test]
fn the_kind_is_in_the_graphs_bytes() {
    let (mut graph, a, b) = pair();
    graph.add_edge_with_value(a, b, COUNT, 9).unwrap();
    graph.add_edge_with_value(a, b, FAR, 0.5).unwrap();
    let meters = EdgeLabel::<Meters>::new(2000);
    graph
        .add_edge_with_value(a, b, meters, Meters(3.0))
        .unwrap();
    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    for read in [Graph::read_from(bytes.as_slice()).unwrap(), graph.clone()] {
        let low = LowLevel::new(&read);
        assert_eq!(low.kind(COUNT), ValueKind::Unsigned);
        assert_eq!(low.kind(FAR), ValueKind::Float);
        assert_eq!(low.kind(meters), ValueKind::Custom);
        assert_eq!(low.width(meters), Width::new(8).unwrap());
        assert_eq!(read.edge_value(a, b, COUNT).unwrap(), Some(9));
        assert_eq!(read.edge_value(a, b, FAR).unwrap(), Some(0.5));
        assert_eq!(read.edge_value(a, b, meters).unwrap(), Some(Meters(3.0)));
        assert_eq!(read.edge_value(a, b, FAR_AS_COUNT), Err(Error::WrongKind));
    }
}
