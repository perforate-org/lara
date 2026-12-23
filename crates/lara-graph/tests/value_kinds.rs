//! A label keeps the kind of its values beside their width: a value written as one type is not
//! read or overwritten as another of the same width, raw bytes read any kind, and the kind is in
//! the graph's bytes.

use lara_graph::low_level::{Edge, LowLevel, LowLevelMut, Width};
use lara_graph::{Direction, EdgeLabel, Error, Graph, NodeId, Property, Value, ValueKind};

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

const AGE: Property<u32> = Property::new(3);
const AGE_AS_SIGNED: Property<i32> = Property::new(3);
const AGE_AS_FLOAT: Property<f32> = Property::new(3);
const AGE_AS_BYTES: Property<[u8; 4]> = Property::new(3);
/// A property whose cell lies in a directory page of its own.
const FAR_SCORE: Property<f64> = Property::new(u16::MAX);

#[test]
fn a_property_keeps_the_kind_of_its_first_value() {
    let (mut graph, a, b) = pair();
    assert_eq!(LowLevel::new(&graph).column_kind(AGE), ValueKind::RawBytes);
    graph.set_property(a, AGE, 30).unwrap();
    graph.set_property(b, FAR_SCORE, 0.25).unwrap();
    assert_eq!(LowLevel::new(&graph).column_kind(AGE), ValueKind::Unsigned);
    assert_eq!(
        LowLevel::new(&graph).column_kind(FAR_SCORE),
        ValueKind::Float
    );
    assert_eq!(
        graph.set_property(a, AGE_AS_SIGNED, -1),
        Err(Error::WrongKind)
    );
    assert_eq!(graph.property(a, AGE_AS_FLOAT), Err(Error::WrongKind));
    assert_eq!(
        graph.remove_property(a, AGE_AS_SIGNED),
        Err(Error::WrongKind)
    );
    assert_eq!(graph.nodes_in_range(AGE_AS_SIGNED, ..).count(), 0);
    assert_eq!(
        graph.set_property(a, Property::<u16>::new(AGE.id()), 1),
        Err(Error::WrongWidth)
    );
    assert_eq!(graph.property(a, AGE).unwrap(), Some(30));
    assert_eq!(
        graph.nodes_in_range(AGE, 18..).collect::<Vec<_>>(),
        [(a, 30)]
    );
    // Raw bytes read any kind, as it is kept: big-endian, so that bytes order as numbers.
    assert_eq!(
        graph.property(a, AGE_AS_BYTES).unwrap(),
        Some(30_u32.to_be_bytes())
    );
    // Declaring the width again leaves the kind.
    LowLevelMut::new(&mut graph).declare_column(AGE, 4).unwrap();
    assert_eq!(LowLevel::new(&graph).column_kind(AGE), ValueKind::Unsigned);

    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    let read = Graph::read_from(bytes.as_slice()).unwrap();
    assert_eq!(LowLevel::new(&read).column_kind(AGE), ValueKind::Unsigned);
    assert_eq!(
        LowLevel::new(&read).column_kind(FAR_SCORE),
        ValueKind::Float
    );
    assert_eq!(read.property(a, AGE).unwrap(), Some(30));
    assert_eq!(read.property(b, FAR_SCORE).unwrap(), Some(0.25));
    assert_eq!(read.property(a, AGE_AS_FLOAT), Err(Error::WrongKind));
}

#[test]
fn the_properties_declared_are_told_in_order() {
    let (mut graph, a, _) = pair();
    let declared = |graph: &Graph| LowLevel::new(graph).columns().collect::<Vec<_>>();
    assert_eq!(declared(&graph), [0_u16; 0]);
    let last = Property::<u8>::new(u16::MAX);
    let mut low = LowLevelMut::new(&mut graph);
    low.declare_column(Property::<u8>::new(700), 1).unwrap();
    assert_eq!(declared(&graph), [700]);
    graph.set_property(a, last, 1).unwrap();
    graph.set_property(a, Property::<u8>::new(0), 1).unwrap();
    assert_eq!(declared(&graph), [0, 700, u16::MAX]);
    // One whose last value went stays declared.
    graph.remove_property(a, last).unwrap();
    assert_eq!(declared(&graph), [0, 700, u16::MAX]);
}

/// Properties far apart, some of whose numbers share their first 256 with none, all go with the
/// node, and with it alone.
#[test]
fn a_node_goes_with_every_property_however_far_apart() {
    let ids = [0, 255, 256, 1023, 40_000, 65_280, u16::MAX];
    for count in 1..=ids.len() {
        let (mut graph, a, b) = pair();
        for id in &ids[..count] {
            for node in [a, b] {
                graph
                    .set_property(node, Property::<u16>::new(*id), *id)
                    .unwrap();
            }
        }
        graph.remove_node(a).unwrap();
        for id in &ids[..count] {
            let property = Property::<u16>::new(*id);
            assert_eq!(
                graph.property(b, property).unwrap(),
                Some(*id),
                "{id} of {count}"
            );
            let left = graph.nodes_in_range(property, ..);
            assert_eq!(left.collect::<Vec<_>>(), [(b, *id)], "{id} of {count}");
        }
    }
}

#[test]
fn a_property_declared_as_bytes_is_read_as_bytes_only() {
    let (mut graph, a, _) = pair();
    LowLevelMut::new(&mut graph).declare_column(AGE, 4).unwrap();
    assert_eq!(graph.set_property(a, AGE, 30), Err(Error::WrongKind));
    assert_eq!(graph.declare_property(AGE), Err(Error::WrongKind));
    graph.set_property(a, AGE_AS_BYTES, [0, 0, 0, 30]).unwrap();
    assert_eq!(graph.property(a, AGE), Err(Error::WrongKind));

    // Declared as a type first, it takes bytes through the low-level interface and reads them
    // as the type.
    let (mut graph, a, _) = pair();
    graph.declare_property(AGE).unwrap();
    graph.declare_property(AGE).unwrap();
    assert_eq!(graph.declare_property(AGE_AS_FLOAT), Err(Error::WrongKind));
    assert_eq!(LowLevel::new(&graph).column_width(AGE), Some(4));
    LowLevelMut::new(&mut graph)
        .set_node_value(a, AGE, &30_u32.to_be_bytes())
        .unwrap();
    assert_eq!(graph.property(a, AGE).unwrap(), Some(30));
}

/// Declaring by kind, as a caller that knows a type only as it runs does, is declaring by type.
#[test]
fn a_kind_declared_as_it_runs_is_the_types() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let four = Width::new(4).unwrap();
    let mut low = LowLevelMut::new(&mut graph);
    low.declare_kind(FAR, four, ValueKind::Unsigned).unwrap();
    low.declare_kind(FAR, four, ValueKind::Unsigned).unwrap();
    assert_eq!(
        low.declare_kind(FAR, four, ValueKind::Signed),
        Err(Error::WrongKind)
    );
    low.declare_column_kind(AGE, 4, ValueKind::Unsigned)
        .unwrap();
    low.declare_column_kind(AGE, 4, ValueKind::Unsigned)
        .unwrap();
    assert_eq!(
        low.declare_column_kind(AGE, 4, ValueKind::Float),
        Err(Error::WrongKind)
    );
    assert_eq!(
        low.declare_column_kind(AGE, 8, ValueKind::Unsigned),
        Err(Error::WrongWidth)
    );
    low.set_node_value(a, AGE, &31_u32.to_sortable_bytes())
        .unwrap();
    assert_eq!(graph.property(a, AGE), Ok(Some(31)));
    assert_eq!(LowLevel::new(&graph).kind(FAR), ValueKind::Unsigned);
    assert_eq!(LowLevel::new(&graph).width(FAR), four);
}

/// Every kind is kept beside every width, those past 16 bytes too, and stays with its label
/// through a save.
#[test]
fn every_kind_is_kept_at_every_width() {
    let kinds = [
        ValueKind::RawBytes,
        ValueKind::Bool,
        ValueKind::Unsigned,
        ValueKind::Signed,
        ValueKind::Float,
        ValueKind::Custom,
    ];
    let widths: Vec<_> = (0..=u8::MAX).filter_map(Width::new).collect();
    let all: Vec<_> = kinds
        .iter()
        .flat_map(|kind| widths.iter().map(move |width| (*kind, *width)))
        .collect();
    let mut graph = Graph::new();
    for (id, (kind, width)) in (0..).zip(&all) {
        LowLevelMut::new(&mut graph)
            .declare_kind(EdgeLabel::<()>::new(id), *width, *kind)
            .unwrap();
    }
    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    let opened = Graph::read_from(bytes.as_slice()).unwrap();
    for (id, (kind, width)) in (0..).zip(&all) {
        let label = EdgeLabel::<()>::new(id);
        assert_eq!(LowLevel::new(&opened).kind(label), *kind, "{width:?}");
        assert_eq!(LowLevel::new(&opened).width(label), *width, "{kind:?}");
    }
}

/// Checking a kind says what declaring it would, whatever the label's edges carry, and declares
/// nothing.
#[test]
fn a_kind_is_checked_as_it_would_be_declared() {
    const PLAIN: EdgeLabel = EdgeLabel::new(0);
    const RAW: EdgeLabel<[u8; 4]> = EdgeLabel::new(1);
    const TYPED: EdgeLabel<u32> = EdgeLabel::new(2);
    const DECLARED: EdgeLabel<u32> = EdgeLabel::new(3);
    let (mut graph, a, b) = pair();
    graph.add_edge(a, b, PLAIN).unwrap();
    graph.add_edge_with_value(a, b, RAW, [1; 4]).unwrap();
    graph.add_edge_with_value(a, b, TYPED, 1).unwrap();
    graph.declare_label(DECLARED).unwrap();
    let mut answers = Vec::new();
    for id in 0..5 {
        let label: EdgeLabel = EdgeLabel::new(id);
        for (width, kind) in [
            (0, ValueKind::RawBytes),
            (4, ValueKind::RawBytes),
            (4, ValueKind::Unsigned),
            (4, ValueKind::Float),
            (8, ValueKind::Unsigned),
        ] {
            let width = Width::new(width).unwrap();
            let checked = LowLevel::new(&graph).check_kind(label, width, kind);
            let mut other = graph.clone();
            let declared = LowLevelMut::new(&mut other).declare_kind(label, width, kind);
            assert_eq!(checked, declared, "{label:?} {width:?} {kind:?}");
            answers.push(checked.err());
        }
    }
    for error in [Error::LabelInUse, Error::WrongKind, Error::WrongWidth] {
        assert!(answers.contains(&Some(error)), "{error:?} is met");
    }
    assert_eq!(
        LowLevel::new(&graph).width(EdgeLabel::<()>::new(4)),
        Width::none()
    );
}
