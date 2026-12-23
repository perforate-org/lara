//! Typed node properties and labels, as a caller uses them.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use core::ops::Bound::{Excluded, Included, Unbounded};
use lara_graph::{EdgeLabel, Error, Graph, NodeId, NodeLabel, Property};

const AGE: Property<u32> = Property::new(0);
/// [`AGE`] read as another type.
const AS_BYTE: Property<u8> = Property::new(0);
const BALANCE: Property<i32> = Property::new(1);
const SCORE: Property<f64> = Property::new(2);
const NAME: Property<[u8; 16]> = Property::new(3);
const LONG: Property<Long> = Property::new(4);
const WIDEST: Property<[u8; 32]> = Property::new(4);
const WEALTH: Property<i128> = Property::new(5);
const SERIAL: Property<u128> = Property::new(6);
const PERSON: NodeLabel = NodeLabel::new(0);
const CITY: NodeLabel = NodeLabel::new(1);
const KNOWS: EdgeLabel = EdgeLabel::new(0);

/// A graph of `count` nodes and their ids.
fn graph_of(count: u32) -> (Graph, Vec<NodeId>) {
    let mut graph = Graph::new();
    let added = graph.add_nodes(count).unwrap();
    let first = u32::try_from(added.start.index()).unwrap();
    (graph, (first..first + count).map(NodeId::from).collect())
}

#[test]
fn a_property_reads_back_as_written_and_removes() {
    let (mut graph, nodes) = graph_of(2);
    assert_eq!(graph.property(nodes[0], AGE), Ok(None));
    graph.set_property(nodes[0], AGE, 31).unwrap();
    graph.set_property(nodes[0], AGE, 32).unwrap();
    assert_eq!(graph.property(nodes[0], AGE), Ok(Some(32)));
    assert_eq!(graph.property(nodes[1], AGE), Ok(None));
    assert_eq!(graph.remove_property(nodes[0], AGE), Ok(Some(32)));
    assert_eq!(graph.remove_property(nodes[0], AGE), Ok(None));
    assert_eq!(graph.property(nodes[0], AGE), Ok(None));
}

#[test]
fn a_property_keeps_the_type_it_was_first_written_with() {
    let (mut graph, nodes) = graph_of(1);
    graph.set_property(nodes[0], AGE, 7).unwrap();
    assert_eq!(graph.property(nodes[0], AS_BYTE), Err(Error::WrongWidth));
    assert_eq!(
        graph.set_property(nodes[0], AS_BYTE, 7),
        Err(Error::WrongWidth)
    );
    assert_eq!(graph.nodes_in_range(AS_BYTE, ..).count(), 0);
}

/// A value of 33 bytes, one more than a property holds.
#[derive(Debug, PartialEq)]
struct Long;

/// The bytes of a [`Long`].
struct LongBytes([u8; 33]);

impl Default for LongBytes {
    fn default() -> Self {
        Self([0; 33])
    }
}

impl AsRef<[u8]> for LongBytes {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for LongBytes {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.0
    }
}

impl lara_graph::Value for Long {
    type Bytes = LongBytes;

    fn to_bytes(&self) -> Self::Bytes {
        LongBytes::default()
    }

    fn from_bytes(_: &Self::Bytes) -> Self {
        Self
    }
}

#[test]
fn a_value_wider_than_a_property_holds_is_refused() {
    let (mut graph, nodes) = graph_of(1);
    assert_eq!(
        graph.set_property(nodes[0], LONG, Long),
        Err(Error::WrongWidth)
    );
    assert_eq!(graph.property(nodes[0], LONG), Err(Error::WrongWidth));
    assert_eq!(graph.nodes_in_range(LONG, ..).count(), 0);
    // It declares nothing: the property still takes a type of its own.
    graph.set_property(nodes[0], WIDEST, [9; 32]).unwrap();
    assert_eq!(graph.property(nodes[0], WIDEST), Ok(Some([9; 32])));
}

#[test]
fn a_property_holds_values_of_16_bytes() {
    // Nodes of three blocks, so that a value's place in its block's page is exercised.
    let (mut graph, nodes) = graph_of(600);
    let name = |i: usize| {
        let mut bytes = [0xA5; 16];
        bytes[..8].copy_from_slice(&u64::try_from(i).unwrap().to_be_bytes());
        bytes
    };
    for (i, &v) in nodes.iter().enumerate() {
        graph.set_property(v, NAME, name(i)).unwrap();
    }
    for (i, &v) in nodes.iter().enumerate() {
        assert_eq!(graph.property(v, NAME), Ok(Some(name(i))));
    }
    assert_eq!(graph.remove_property(nodes[255], NAME), Ok(Some(name(255))));
    assert_eq!(graph.property(nodes[255], NAME), Ok(None));
    assert_eq!(graph.property(nodes[254], NAME), Ok(Some(name(254))));
    assert_eq!(graph.property(nodes[256], NAME), Ok(Some(name(256))));
    let found: Vec<NodeId> = graph
        .nodes_in_range(NAME, name(250)..=name(260))
        .map(|(v, _)| v)
        .collect();
    let wanted: Vec<NodeId> = (250..=260)
        .filter(|&i| i != 255)
        .map(|i| nodes[i])
        .collect();
    assert_eq!(found, wanted);
    let copy = Graph::open(graph.into_memory()).unwrap();
    assert_eq!(copy.property(nodes[599], NAME), Ok(Some(name(599))));
}

/// Values of 32 bytes range in their bytes' order, whichever half of them tells two apart, with
/// each kind of end, the least and the greatest among them.
#[test]
fn values_of_32_bytes_range_in_their_order() {
    const HASH: Property<[u8; 32]> = Property::new(7);
    let (mut graph, nodes) = graph_of(700);
    let spelled = |high: u128, low: u128| {
        let mut bytes = [0; 32];
        bytes[..16].copy_from_slice(&high.to_be_bytes());
        bytes[16..].copy_from_slice(&low.to_be_bytes());
        bytes
    };
    let mut values: Vec<[u8; 32]> = (0..700_u128)
        .map(|i| spelled(i / 100, (i % 100) << 100))
        .collect();
    values[130] = [0xFF; 32];
    values[3] = spelled(2, u128::MAX);
    for (&v, &value) in nodes.iter().zip(&values) {
        graph.set_property(v, HASH, value).unwrap();
    }
    let wanted = |keeps: &dyn Fn(&[u8; 32]) -> bool| -> Vec<(NodeId, [u8; 32])> {
        let all = nodes.iter().copied().zip(values.iter().copied());
        all.filter(|(_, value)| keeps(value)).collect()
    };
    let ends = [
        [0; 32],
        spelled(0, 1),
        spelled(1, 3 << 100),
        spelled(2, u128::MAX),
        spelled(3, 0),
        spelled(6, 99 << 100),
        [0xFF; 32],
    ];
    for low in ends {
        for high in ends {
            let found: Vec<_> = graph.nodes_in_range(HASH, low..high).collect();
            assert_eq!(found, wanted(&|v| low <= *v && *v < high));
            let found: Vec<_> = graph.nodes_in_range(HASH, low..=high).collect();
            assert_eq!(found, wanted(&|v| low <= *v && *v <= high));
            let past = (Excluded(low), Included(high));
            let found: Vec<_> = graph.nodes_in_range(HASH, past).collect();
            assert_eq!(found, wanted(&|v| low < *v && *v <= high));
        }
        assert_eq!(
            graph.nodes_in_range(HASH, low..).count(),
            wanted(&|v| low <= *v).len()
        );
        assert_eq!(
            graph.nodes_in_range(HASH, ..low).count(),
            wanted(&|v| *v < low).len()
        );
    }
    assert_eq!(graph.nodes_in_range(HASH, ..).count(), 700);
    assert_eq!(graph.nodes_in_range(HASH, ..).take(3).count(), 3);
}

#[test]
fn numbers_of_128_bits_range_in_their_order() {
    let (mut graph, nodes) = graph_of(6);
    let wealth = [i128::MIN, -(1 << 70), -1, 0, 1 << 70, i128::MAX];
    let serial = [
        0,
        1,
        u128::from(u64::MAX),
        1 << 64,
        (1 << 64) + 1,
        u128::MAX,
    ];
    for (i, &v) in nodes.iter().enumerate() {
        graph.set_property(v, WEALTH, wealth[i]).unwrap();
        graph.set_property(v, SERIAL, serial[i]).unwrap();
    }
    let rich: Vec<i128> = graph
        .nodes_in_range(WEALTH, -(1 << 70)..(1 << 70))
        .map(|(_, w)| w)
        .collect();
    assert_eq!(rich, [-(1 << 70), -1, 0]);
    assert_eq!(graph.nodes_in_range(WEALTH, ..).count(), 6);
    assert_eq!(graph.nodes_in_range(WEALTH, (1 << 70) + 1..).count(), 1);
    let high: Vec<u128> = graph
        .nodes_in_range(SERIAL, u128::from(u64::MAX)..=1 << 64)
        .map(|(_, s)| s)
        .collect();
    assert_eq!(high, [u128::from(u64::MAX), 1 << 64]);
    assert_eq!(graph.nodes_in_range(SERIAL, (1 << 64) + 2..).count(), 1);
    assert_eq!(graph.nodes_in_range(SERIAL, ..1).count(), 1);
    assert_eq!(graph.property(nodes[0], WEALTH), Ok(Some(i128::MIN)));
}

#[test]
fn an_unknown_node_is_refused() {
    let (mut graph, _) = graph_of(1);
    let far = NodeId::from(9);
    assert_eq!(graph.property(far, AGE), Err(Error::UnknownNode));
    assert_eq!(graph.set_property(far, AGE, 1), Err(Error::UnknownNode));
    assert_eq!(graph.node_labels(far), Err(Error::UnknownNode));
}

#[test]
fn ranges_follow_the_numbers_order() {
    let (mut graph, nodes) = graph_of(6);
    let balances = [-300, -2, 0, 5, 70_000, i32::MIN];
    let scores = [-1.5, -0.0, 0.0, 2.25, f64::INFINITY, f64::NEG_INFINITY];
    for ((&v, balance), score) in nodes.iter().zip(balances).zip(scores) {
        graph.set_property(v, BALANCE, balance).unwrap();
        graph.set_property(v, SCORE, score).unwrap();
        graph
            .set_property(v, AGE, u32::try_from(v.index()).unwrap() * 10)
            .unwrap();
    }
    let in_range = |range: core::ops::RangeInclusive<i32>| -> Vec<i32> {
        graph
            .nodes_in_range(BALANCE, range)
            .map(|(_, b)| b)
            .collect()
    };
    assert_eq!(in_range(-5..=5), [-2, 0, 5]);
    assert_eq!(in_range(i32::MIN..=-1), [-300, -2, i32::MIN]);
    let negative: Vec<f64> = graph.nodes_in_range(SCORE, ..0.0).map(|(_, s)| s).collect();
    assert_eq!(negative, [-1.5, -0.0, f64::NEG_INFINITY]);
    let positive: Vec<f64> = graph.nodes_in_range(SCORE, 0.0..).map(|(_, s)| s).collect();
    assert_eq!(positive, [0.0, 2.25, f64::INFINITY]);
    let ages: Vec<u32> = graph.nodes_in_range(AGE, 10..30).map(|(_, a)| a).collect();
    assert_eq!(ages, [10, 20]);
    let after: Vec<u32> = graph
        .nodes_in_range(AGE, (Excluded(40), Unbounded))
        .map(|(_, a)| a)
        .collect();
    assert_eq!(after, [50]);
    assert_eq!(graph.nodes_in_range(AGE, 30..30).count(), 0);
    assert_eq!(graph.nodes_in_range(AGE, ..0).count(), 0);
    assert_eq!(
        graph
            .nodes_in_range(AGE, (Excluded(u32::MAX), Unbounded))
            .count(),
        0
    );
    let all: Vec<NodeId> = graph.nodes_in_range(AGE, ..).map(|(v, _)| v).collect();
    assert_eq!(all, nodes);
}

#[test]
fn labels_list_their_nodes() {
    let (mut graph, nodes) = graph_of(3);
    graph.add_node_label(nodes[2], PERSON).unwrap();
    graph.add_node_label(nodes[0], PERSON).unwrap();
    graph.add_node_label(nodes[0], CITY).unwrap();
    assert_eq!(
        graph.nodes_with_label(PERSON).collect::<Vec<_>>(),
        [nodes[0], nodes[2]]
    );
    assert_eq!(graph.node_labels(nodes[0]), Ok(vec![PERSON, CITY]));
    assert_eq!(graph.node_labels(nodes[1]), Ok(vec![]));
    assert_eq!(graph.node_label_count(PERSON), 2);
}

#[test]
fn node_indices_leave_out_deleted_nodes() {
    let (mut graph, nodes) = graph_of(3);
    graph.remove_node(nodes[1]).unwrap();
    assert_eq!(
        graph.node_indices().collect::<Vec<_>>(),
        [nodes[0], nodes[2]]
    );
}

#[test]
fn neighbors_know_how_many_are_left() {
    let (mut graph, nodes) = graph_of(3);
    graph.add_edge(nodes[0], nodes[1], KNOWS).unwrap();
    graph.add_edge(nodes[0], nodes[2], KNOWS).unwrap();
    let neighbors = graph.neighbors(nodes[0], KNOWS);
    let mut walk = neighbors.iter();
    assert_eq!(walk.len(), 2);
    walk.next();
    assert_eq!(walk.size_hint(), (1, Some(1)));
    walk.next();
    assert_eq!(walk.next(), None);
    assert_eq!(walk.next(), None);
    let mut owned = neighbors.into_iter();
    owned.next();
    assert_eq!(owned.len(), 1);
}

#[test]
fn a_batch_error_names_the_edge() {
    let mut graph = Graph::new();
    let error = graph
        .extend_with_edges(
            [(NodeId::from(0), NodeId::from(0), KNOWS); 1]
                .into_iter()
                .chain([(NodeId::from(1), NodeId::from(u32::MAX), KNOWS)]),
        )
        .unwrap_err();
    let index = error.index();
    assert!(
        error
            .to_string()
            .starts_with(&format!("edge {index} of the batch failed: "))
    );
    assert!(core::error::Error::source(&error).is_some());
}

/// A property whose column lies in the second directory of columns.
const FAR: Property<u16> = Property::new(300);

#[test]
fn a_deleted_node_loses_its_values_and_takes_none() {
    let (mut graph, nodes) = graph_of(3);
    let (gone, kept) = (nodes[1], nodes[2]);
    for &v in &nodes {
        graph.set_property(v, AGE, 30).unwrap();
        graph.set_property(v, SERIAL, 7).unwrap();
        graph.set_property(v, FAR, 9).unwrap();
    }
    graph.add_edge(gone, kept, KNOWS).unwrap();
    graph.remove_node(gone).unwrap();
    assert_eq!(graph.property(gone, AGE), Ok(None));
    assert_eq!(graph.property(gone, SERIAL), Ok(None));
    assert_eq!(graph.property(gone, FAR), Ok(None));
    let aged: Vec<NodeId> = graph.nodes_in_range(AGE, ..).map(|(v, _)| v).collect();
    assert_eq!(aged, [nodes[0], kept]);
    assert_eq!(graph.nodes_in_range(FAR, ..).count(), 2);
    assert_eq!(graph.set_property(gone, AGE, 1), Err(Error::Deleted));
    assert_eq!(graph.property(gone, AGE), Ok(None));
    // The others keep theirs.
    for v in [nodes[0], kept] {
        assert_eq!(graph.property(v, AGE), Ok(Some(30)));
        assert_eq!(graph.property(v, SERIAL), Ok(Some(7)));
        assert_eq!(graph.property(v, FAR), Ok(Some(9)));
    }
    // So does a copy read back.
    let mut bytes = Vec::new();
    graph.write_to(&mut bytes).unwrap();
    let read = Graph::read_from(bytes.as_slice()).unwrap();
    assert_eq!(read.property(gone, FAR), Ok(None));
    assert_eq!(read.property(kept, FAR), Ok(Some(9)));
}

#[test]
fn a_node_being_deleted_keeps_values_until_it_is_deleted() {
    use lara_graph::low_level::LowLevelMut;
    use lara_graph::low_level::Progress;
    let (mut graph, nodes) = graph_of(2);
    let (v, w) = (nodes[0], nodes[1]);
    graph.add_edge(v, w, KNOWS).unwrap();
    LowLevelMut::new(&mut graph).begin_delete(v).unwrap();
    graph.set_property(v, AGE, 4).unwrap();
    assert_eq!(graph.property(v, AGE), Ok(Some(4)));
    assert_eq!(
        LowLevelMut::new(&mut graph).delete_step(v, 0),
        Ok(Progress::Remaining)
    );
    assert_eq!(graph.property(v, AGE), Ok(Some(4)));
    assert_eq!(
        LowLevelMut::new(&mut graph).delete_step(v, 1),
        Ok(Progress::Done)
    );
    assert_eq!(graph.property(v, AGE), Ok(None));
    assert_eq!(
        LowLevelMut::new(&mut graph).set_node_value(v, AGE, &[0, 0, 0, 1]),
        Err(Error::Deleted)
    );
}

/// A value whose bytes change length each time they are made: no sound type does that, but
/// nothing in the [`Value`](lara_graph::Value) trait stops a caller's.
#[derive(Debug, PartialEq)]
struct Shifting(u32);

/// [`Shifting`]'s bytes: four long, then eight, by turns.
struct Shifty(Vec<u8>);

static MADE: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

impl Default for Shifty {
    fn default() -> Self {
        let made = MADE.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        Self(vec![0; if made.is_multiple_of(2) { 4 } else { 8 }])
    }
}

impl AsRef<[u8]> for Shifty {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Shifty {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.0
    }
}

impl lara_graph::Value for Shifting {
    type Bytes = Shifty;

    fn to_bytes(&self) -> Self::Bytes {
        Shifty(self.0.to_be_bytes().to_vec())
    }

    fn from_bytes(bytes: &Self::Bytes) -> Self {
        Self(bytes.0.iter().fold(0, |n, b| n << 8 | u32::from(*b)))
    }
}

/// Reading a property into bytes of another width than the property's is refused, not trusted:
/// the width comes from the caller's type, which no proof covers.
#[test]
fn bytes_that_change_width_are_refused() {
    let (mut graph, nodes) = graph_of(1);
    let shifting: Property<Shifting> = Property::new(9);
    for _ in 0..4 {
        let _ = graph.set_property(nodes[0], shifting, Shifting(7));
        let read = graph.property(nodes[0], shifting);
        assert!(matches!(read, Ok(_) | Err(Error::WrongWidth)), "{read:?}");
    }
}
