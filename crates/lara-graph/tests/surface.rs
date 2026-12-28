//! The edge methods of the top layer give what the layer below does: what they remove, find and
//! count.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use core::hash::{Hash, Hasher};
use lara_graph::low_level::LowLevel;
use lara_graph::{Direction, EdgeLabel, Error, Graph, Neighbors, NodeId, Property};
use proptest::prelude::*;
use std::hash::DefaultHasher;

const ROAD: EdgeLabel = EdgeLabel::new(1);
const RAIL: EdgeLabel = EdgeLabel::new(2);

fn n(v: u32) -> NodeId {
    NodeId::from(v)
}

/// A graph of four nodes: two roads from 0 to 1, one from 0 to 2, and a rail between 1 and 2,
/// twice.
fn small() -> Graph {
    let mut graph = Graph::new();
    graph.add_nodes(4).unwrap();
    graph.add_edge(n(0), n(1), ROAD).unwrap();
    graph.add_edge(n(0), n(1), ROAD).unwrap();
    graph.add_edge(n(0), n(2), ROAD).unwrap();
    graph.add_undirected_edge(n(1), n(2), RAIL).unwrap();
    graph.add_undirected_edge(n(1), n(2), RAIL).unwrap();
    graph
}

#[test]
fn removing_one_undirected_edge_says_whether_there_was_one() {
    let mut graph = small();
    assert!(graph.remove_undirected_edge(n(2), n(1), RAIL));
    assert!(graph.remove_undirected_edge(n(1), n(2), RAIL));
    assert!(!graph.remove_undirected_edge(n(1), n(2), RAIL));
    assert!(!graph.has_edges(n(1), RAIL, Direction::Undirected));
}

#[test]
fn removing_every_edge_between_counts_them() {
    let mut graph = small();
    assert_eq!(graph.remove_edges_between(n(0), n(1), ROAD), 2);
    assert_eq!(graph.remove_edges_between(n(0), n(1), ROAD), 0);
    assert!(graph.contains_edge(n(0), n(2), ROAD));
    assert_eq!(graph.remove_undirected_edges_between(n(2), n(1), RAIL), 2);
    assert_eq!(graph.remove_undirected_edges_between(n(1), n(2), RAIL), 0);
}

#[test]
fn has_edges_looks_at_one_label_and_direction() {
    let graph = small();
    assert!(graph.has_edges(n(0), ROAD, Direction::Outgoing));
    assert!(!graph.has_edges(n(0), ROAD, Direction::Incoming));
    assert!(graph.has_edges(n(1), ROAD, Direction::Incoming));
    assert!(!graph.has_edges(n(3), ROAD, Direction::Outgoing));
    assert!(!graph.has_edges(n(0), RAIL, Direction::Undirected));
}

#[test]
fn neighbors_come_once_for_each_edge() {
    let graph = small();
    let mut out: Vec<NodeId> = graph
        .neighbors_directed(n(0), ROAD, Direction::Outgoing)
        .into_iter()
        .collect();
    out.sort_unstable();
    assert_eq!(out, [n(1), n(1), n(2)]);
}

#[test]
fn common_neighbors_are_each_listed_once() {
    let mut graph = small();
    graph.add_edge(n(3), n(1), ROAD).unwrap();
    graph.add_edge(n(3), n(1), ROAD).unwrap();
    assert_eq!(
        graph.common_neighbors(n(0), n(3), ROAD, Direction::Outgoing),
        [n(1)]
    );
    assert_eq!(
        graph.common_neighbors(n(0), n(3), ROAD, Direction::Incoming),
        []
    );
}

/// The nodes that close a cycle over an edge: each end followed its own way, by its own label.
#[test]
fn common_neighbors_along_a_side_each_close_a_cycle() {
    let mut graph = small();
    // 0 -> 1 -> 3 -> 0 by road, twice from 1 to 3, and 1 -- 2 by rail, where 0 -> 2 by road.
    graph.add_edge(n(1), n(3), ROAD).unwrap();
    graph.add_edge(n(1), n(3), ROAD).unwrap();
    graph.add_edge(n(3), n(0), ROAD).unwrap();
    let low = LowLevel::new(&graph);
    let mut out = vec![n(9)];
    let (one, back) = ((n(1), ROAD, Direction::Outgoing), Direction::Incoming);
    low.common_neighbors_along_into(one, (n(0), ROAD, back), &mut out);
    assert_eq!(out, [n(3)]);
    let rail = (n(1), RAIL, Direction::Undirected);
    low.common_neighbors_along_into(rail, (n(0), ROAD, Direction::Outgoing), &mut out);
    assert_eq!(out, [n(2)]);
    low.common_neighbors_along_into(rail, (n(0), ROAD, back), &mut out);
    assert_eq!(out, []);
}

#[test]
fn edge_labels_name_each_label_once() {
    let graph = small();
    assert_eq!(graph.edge_labels(n(1), Direction::Incoming), [ROAD]);
    assert_eq!(graph.edge_labels(n(1), Direction::Undirected), [RAIL]);
    assert_eq!(graph.edge_labels(n(3), Direction::Outgoing), []);
}

#[test]
fn a_graph_shows_its_counts() {
    let graph = small();
    assert_eq!(format!("{graph:?}"), "Graph { node_count: 4, .. }");
}

#[test]
fn errors_say_what_went_wrong() {
    assert_eq!(Error::Deleted.to_string(), "a node is deleted");
    let failed = lara_graph::memory::GrowFailed::new(3, 5);
    assert_eq!(failed.current_pages(), 3);
    assert_eq!(failed.requested_pages(), 5);
    assert_eq!(
        failed.to_string(),
        "memory could not grow by 5 pages from 3 pages"
    );
    assert_eq!(
        lara_graph::OpenError::Damaged.to_string(),
        "the graph's bytes are inconsistent"
    );
}

#[cfg(feature = "std")]
#[test]
fn a_failed_load_says_why() {
    use core::error::Error as _;
    let failed = lara_graph::LoadError::Open(lara_graph::OpenError::Damaged);
    assert_eq!(
        failed.to_string(),
        "the bytes read are no graph: the graph's bytes are inconsistent"
    );
    assert_eq!(
        failed.source().map(ToString::to_string),
        Some("the graph's bytes are inconsistent".to_owned())
    );
}

const LENGTH: EdgeLabel<u64> = EdgeLabel::new(7);
const LENGTH_AS_I64: EdgeLabel<i64> = EdgeLabel::new(7);
const LENGTH_AS_U32: EdgeLabel<u32> = EdgeLabel::new(7);

#[test]
fn a_value_is_read_as_the_type_it_was_written_as() {
    let mut graph = small();
    assert_eq!(graph.edge_value(n(0), n(1), LENGTH), Ok(None));
    // An edge without a value has none to read as a number.
    assert_eq!(
        graph.edge_value(n(0), n(1), EdgeLabel::<u64>::new(1)),
        Err(Error::WrongWidth)
    );
    graph.add_edge_with_value(n(0), n(1), LENGTH, 12).unwrap();
    assert_eq!(graph.edge_value(n(0), n(1), LENGTH), Ok(Some(12)));
    assert_eq!(graph.edge_value(n(0), n(2), LENGTH), Ok(None));
    assert_eq!(
        graph.edge_value(n(0), n(1), LENGTH_AS_I64),
        Err(Error::WrongKind)
    );
    assert_eq!(
        graph.edge_value(n(0), n(1), LENGTH_AS_U32),
        Err(Error::WrongWidth)
    );
}

const AGE: Property<i32> = Property::new(9);
const AGE_AS_U64: Property<u64> = Property::new(9);

#[test]
fn a_property_is_read_as_the_type_it_was_written_as() {
    let mut graph = small();
    assert_eq!(graph.property(n(4), AGE), Err(Error::UnknownNode));
    assert_eq!(graph.property(n(3), AGE), Ok(None));
    graph.set_property(n(3), AGE, -4).unwrap();
    assert_eq!(graph.property(n(3), AGE), Ok(Some(-4)));
    assert_eq!(graph.property(n(3), AGE_AS_U64), Err(Error::WrongWidth));
    assert_eq!(
        graph.set_property(n(2), AGE_AS_U64, 1),
        Err(Error::WrongWidth)
    );
}

#[test]
fn neighbors_walk_each_once_and_say_how_many_are_left() {
    let graph = small();
    let mut walk = graph
        .neighbors_directed(n(0), ROAD, Direction::Outgoing)
        .into_iter();
    assert_eq!(walk.size_hint(), (3, Some(3)));
    assert!(walk.next().is_some());
    assert_eq!(walk.len(), 2);
    // Bounded, so that a walk that never ends fails instead of hanging.
    assert_eq!(walk.by_ref().take(3).count(), 2);
    assert_eq!((walk.next(), walk.len()), (None, 0));
}

/// The list keeps the first nodes in two bytes each and the rest, from the first past them, in
/// four: skipping lands on the same node in either, and past both.
#[test]
fn a_run_of_neighbors_is_reached_by_skipping_to_it() {
    let mut graph = Graph::new();
    graph.add_nodes(70_000).unwrap();
    for v in 10..15 {
        graph.add_edge(n(0), n(v), ROAD).unwrap();
        graph.add_edge(n(1), n(v + 65_530), ROAD).unwrap();
    }
    let (mut nodes, mut ends) = (Neighbors::new(), Vec::new());
    LowLevel::new(&graph).neighbors_each(
        &[n(0), n(1), n(0)],
        ROAD,
        Direction::Outgoing,
        &mut nodes,
        &mut ends,
    );
    assert_eq!(ends, [5, 10, 15]);
    let all: Vec<NodeId> = nodes.iter().collect();
    assert_eq!(all.len(), 15);
    for from in 0..17 {
        let rest: Vec<NodeId> = nodes.iter().skip(from).collect();
        assert_eq!(rest, all.get(from..).unwrap_or_default());
        assert_eq!(nodes.iter().nth(from), all.get(from).copied());
        let mut walk = nodes.iter();
        assert_eq!(walk.nth(2), all.get(2).copied());
        assert_eq!(walk.nth(from), all.get(3 + from).copied());
        assert_eq!(walk.len(), 11_usize.saturating_sub(from));
    }
}

#[test]
fn the_edges_of_a_label_show_which_label() {
    let graph = small();
    let mut labels = Vec::new();
    LowLevel::new(&graph).label_edges(n(0), Direction::Outgoing, &mut labels);
    let shown: Vec<String> = labels.iter().map(|edges| format!("{edges:?}")).collect();
    assert_eq!(shown, ["LabelEdges { label: Label(1), .. }"]);
}

/// A hash of `x`.
fn hashed(x: impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    x.hash(&mut hasher);
    hasher.finish()
}

proptest! {
    /// A label and a property are their number: they compare, hash and show as it.
    #[test]
    fn a_label_and_a_property_are_their_number(a in any::<u16>(), b in any::<u16>()) {
        let (x, y) = (EdgeLabel::<u32>::new(a), EdgeLabel::<u32>::new(b));
        prop_assert!(x == EdgeLabel::new(a));
        prop_assert_eq!(x == y, a == b);
        prop_assert_eq!(x.partial_cmp(&y), Some(a.cmp(&b)));
        prop_assert_eq!(hashed(x) == hashed(y), hashed(a) == hashed(b));
        prop_assert_eq!(format!("{x:?}"), format!("EdgeLabel({a})"));
        let (p, q) = (Property::<u32>::new(a), Property::<u32>::new(b));
        prop_assert!(p == Property::new(a));
        prop_assert_eq!(p == q, a == b);
        prop_assert_eq!(p.partial_cmp(&q), Some(a.cmp(&b)));
        prop_assert_eq!(hashed(p) == hashed(q), hashed(a) == hashed(b));
        prop_assert_eq!(format!("{p:?}"), format!("Property({a})"));
    }
}
