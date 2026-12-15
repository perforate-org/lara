//! Values of a type through a typed label: written, read, set and visited as that type.

use super::*;
use crate::low_level::LowLevel;
use crate::{EdgeLabel, Value};

/// A graph of `n` nodes with nothing declared.
fn bare(n: u32) -> (Graph, Vec<NodeId>) {
    let mut g = Graph::new();
    let nodes = (0..n).map(|_| g.add_node().unwrap()).collect();
    (g, nodes)
}

fn round_trip<V: Value + PartialEq + core::fmt::Debug + Copy>(value: V) {
    let (mut g, n) = bare(2);
    let r: EdgeLabel<V> = EdgeLabel::new(3);
    g.add_edge_with_value(n[0], n[1], r, value).unwrap();
    assert_eq!(g.edge_value(n[0], n[1], r).unwrap(), Some(value));
    assert_eq!(g.edge_value(n[1], n[0], r).unwrap(), None);
}

#[test]
fn every_kind_of_value_comes_back_as_written() {
    round_trip(7_u8);
    round_trip(-3_i16);
    round_trip(0xdead_beef_u32);
    round_trip(-1_i64);
    round_trip(u128::MAX);
    round_trip(2.5_f32);
    round_trip(-0.125_f64);
    round_trip(true);
    round_trip(());
    round_trip([1_u8, 2, 3]);
}

#[test]
fn values_are_set_and_visited_as_their_type() {
    let (mut g, n) = bare(4);
    let weight = EdgeLabel::<f64>::new(1);
    g.add_edge_with_value(n[0], n[1], weight, 1.5).unwrap();
    g.add_edge_with_value(n[0], n[2], weight, 2.5).unwrap();
    g.add_undirected_edge_with_value(n[2], n[3], weight, 4.0)
        .unwrap();
    assert!(g.set_edge_value(n[0], n[1], weight, 3.0).unwrap());
    assert!(!g.set_edge_value(n[1], n[0], weight, 3.0).unwrap());
    let mut out: Vec<_> = g
        .edges_directed(n[0], weight, Direction::Outgoing)
        .collect();
    out.sort_by_key(|&(t, _)| t.id());
    assert_eq!(out, vec![(n[1], 3.0), (n[2], 2.5)]);
    assert!(
        g.set_undirected_edge_value(n[3], n[2], weight, 5.0)
            .unwrap()
    );
    assert_eq!(
        g.undirected_edge_value(n[2], n[3], weight).unwrap(),
        Some(5.0)
    );
    let mut sum = 0.0;
    LowLevel::new(&g).visit_valued(n[3], weight, Direction::Undirected, |_, w| sum += w);
    assert!((sum - 5.0).abs() < f64::EPSILON);
}

#[test]
fn a_label_keeps_one_width() {
    let (mut g, n) = bare(2);
    let a = EdgeLabel::<u32>::new(1);
    g.add_edge_with_value(n[0], n[1], a, 9).unwrap();
    // Another type of the same width names the same values.
    let b = EdgeLabel::<[u8; 4]>::new(1);
    assert_eq!(b.id(), a.id());
    assert_eq!(
        g.edge_value(n[0], n[1], b).unwrap(),
        Some(9_u32.to_le_bytes())
    );
    // One of another kind does not, though as wide.
    let f = EdgeLabel::<f32>::new(1);
    assert_eq!(
        g.add_edge_with_value(n[0], n[1], f, 1.0),
        Err(Error::WrongKind)
    );
    assert_eq!(g.edge_value(n[0], n[1], f), Err(Error::WrongKind));
    assert_eq!(
        g.edge_value(n[0], n[1], EdgeLabel::<i32>::new(1)),
        Err(Error::WrongKind)
    );
    assert_eq!(g.edge_value(n[0], n[1], a).unwrap(), Some(9));
    let c = EdgeLabel::<u64>::new(1);
    assert_eq!(
        g.add_edge_with_value(n[0], n[1], c, 1),
        Err(Error::WrongWidth)
    );
    assert_eq!(g.edge_value(n[0], n[1], c), Err(Error::WrongWidth));
    let wide = EdgeLabel::<[u8; 17]>::new(2);
    assert_eq!(
        g.add_edge_with_value(n[0], n[1], wide, [0; 17]),
        Err(Error::WrongWidth)
    );
}

#[test]
fn a_label_without_values_reads_as_none_until_an_edge_is_there() {
    let (mut g, n) = bare(2);
    let plain = EdgeLabel::new(4);
    let typed = EdgeLabel::<u16>::new(4);
    assert_eq!(g.edge_value(n[0], n[1], typed), Ok(None));
    g.add_edge(n[0], n[1], plain).unwrap();
    // The edge is there but carries no value to read as a `u16`.
    assert_eq!(g.edge_value(n[0], n[1], typed), Err(Error::WrongWidth));
    // Its label's width is fixed by the edge without a value.
    assert_eq!(
        g.add_edge_with_value(n[1], n[0], typed, 1),
        Err(Error::LabelInUse)
    );
}
