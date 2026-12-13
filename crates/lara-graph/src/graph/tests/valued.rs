//! Values of a type through a relation: written, read, set and visited as that type.

use super::*;
use crate::{Relation, Value};

/// A graph of `n` nodes with nothing declared.
fn bare(n: u32) -> (Graph, Vec<NodeId>) {
    let mut g = Graph::new();
    let nodes = (0..n).map(|_| g.add_node().unwrap()).collect();
    (g, nodes)
}

fn round_trip<V: Value + PartialEq + core::fmt::Debug + Copy>(value: V) {
    let (mut g, n) = bare(2);
    let r: Relation<V> = g.relation(label(3)).unwrap();
    g.add_edge_valued(n[0], r, n[1], &value).unwrap();
    assert_eq!(g.value(n[0], r, n[1]).unwrap(), Some(value));
    assert_eq!(g.value(n[1], r, n[0]).unwrap(), None);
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
    let weight = g.relation::<f64>(label(1)).unwrap();
    g.add_edge_valued(n[0], weight, n[1], &1.5).unwrap();
    g.add_edge_valued(n[0], weight, n[2], &2.5).unwrap();
    g.add_undirected_edge_valued(n[2], weight, n[3], &4.0)
        .unwrap();
    assert!(g.set_value(n[0], weight, n[1], &3.0).unwrap());
    assert!(!g.set_value(n[1], weight, n[0], &3.0).unwrap());
    let mut out = g.valued_neighbors(n[0], weight, Direction::Out);
    out.sort_by_key(|&(t, _)| t.index());
    assert_eq!(out, vec![(n[1], 3.0), (n[2], 2.5)]);
    assert!(g.set_undirected_value(n[3], weight, n[2], &5.0).unwrap());
    assert_eq!(g.undirected_value(n[2], weight, n[3]).unwrap(), Some(5.0));
    let mut sum = 0.0;
    g.visit_valued(n[3], weight, Direction::Undirected, |_, w| sum += w);
    assert!((sum - 5.0).abs() < f64::EPSILON);
}

#[test]
fn a_label_keeps_one_width() {
    let (mut g, n) = bare(2);
    let a = g.relation::<u32>(label(1)).unwrap();
    g.add_edge_valued(n[0], a, n[1], &9).unwrap();
    // Another type of the same width names the same values.
    let b = g.relation::<[u8; 4]>(label(1)).unwrap();
    assert_eq!(b.label(), a.label());
    assert_eq!(g.value(n[0], b, n[1]).unwrap(), Some(9_u32.to_le_bytes()));
    assert_eq!(g.relation::<u64>(label(1)), Err(Error::LabelInUse));
    assert_eq!(g.relation::<[u8; 17]>(label(2)), Err(Error::WrongWidth));
}
