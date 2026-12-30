//! petgraph's algorithms on views of a graph agree with them on petgraph's own graphs.
#![cfg(feature = "petgraph")]
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use lara_graph::petgraph::View;
use lara_graph::{EdgeLabel, Graph, NodeId};
use petgraph::algo::{connected_components, dijkstra, kosaraju_scc, page_rank, toposort};
use petgraph::graph::{DiGraph, NodeIndex, UnGraph};
use petgraph::visit::{
    Bfs, EdgeRef, IntoEdgeReferences, IntoEdgesDirected, IntoNodeIdentifiers, NodeCount,
    NodeIndexable,
};
use petgraph::{Incoming, Outgoing};
use proptest::prelude::*;

/// The label the views see.
const SEEN: EdgeLabel<u32> = EdgeLabel::new(3);
/// The label of the chains, whose edges carry no values.
const CHAIN: EdgeLabel = EdgeLabel::new(5);
/// A label the views do not see.
const OTHER: EdgeLabel = EdgeLabel::new(4);
/// How many nodes each graph has.
const NODES: u32 = 40;

/// A small deterministic generator (xorshift).
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        u32::try_from(self.0 % u64::from(n)).unwrap()
    }
}

/// Random edges as (from, to, weight): parallel edges and self-loops among them.
fn random_edges(seed: u64, count: usize) -> Vec<(u32, u32, u32)> {
    let mut rng = Rng(seed);
    (0..count)
        .map(|_| (rng.below(NODES), rng.below(NODES), rng.below(100)))
        .collect()
}

/// A graph of `NODES` nodes.
fn nodes() -> Graph {
    let mut graph = Graph::new();
    for _ in 0..NODES {
        graph.add_node().unwrap();
    }
    graph
}

fn id(n: u32) -> NodeId {
    NodeId::new(n)
}

fn index(n: NodeId) -> NodeIndex {
    NodeIndex::new(n.index())
}

/// The same directed edges in lara-graph (also some of another label) and in petgraph.
fn directed(seed: u64) -> (Graph, EdgeLabel<u32>, DiGraph<(), u32>) {
    let mut graph = nodes();
    let relation = SEEN;
    let mut expected = DiGraph::new();
    for _ in 0..NODES {
        expected.add_node(());
    }
    for (a, b, w) in random_edges(seed, 90) {
        graph
            .add_edge_with_value(id(a), id(b), relation, w)
            .unwrap();
        expected.add_edge(index(id(a)), index(id(b)), w);
    }
    for (a, b, _) in random_edges(seed ^ 0xFF, 60) {
        graph.add_edge(id(a), id(b), OTHER).unwrap();
    }
    (graph, relation, expected)
}

/// The same undirected edges in lara-graph (also some directed ones) and in petgraph.
fn undirected(seed: u64) -> (Graph, EdgeLabel<u32>, UnGraph<(), u32>) {
    let mut graph = nodes();
    let relation = SEEN;
    let mut expected = UnGraph::new_undirected();
    for _ in 0..NODES {
        expected.add_node(());
    }
    for (a, b, w) in random_edges(seed, 35) {
        graph
            .add_undirected_edge_with_value(id(a), id(b), relation, w)
            .unwrap();
        expected.add_edge(index(id(a)), index(id(b)), w);
    }
    for (a, b, w) in random_edges(seed ^ 0xFF, 30) {
        graph
            .add_edge_with_value(id(a), id(b), relation, w)
            .unwrap();
    }
    (graph, relation, expected)
}

/// Distances by node number.
fn distances<K: Copy>(
    found: impl IntoIterator<Item = (K, u32)>,
    number: impl Fn(K) -> u32,
) -> BTreeMap<u32, u32> {
    found.into_iter().map(|(k, d)| (number(k), d)).collect()
}

/// The nodes a breadth-first search from `start` reaches.
fn reached<G>(graph: G, start: G::NodeId, number: impl Fn(G::NodeId) -> u32) -> BTreeSet<u32>
where
    G: petgraph::visit::IntoNeighbors + petgraph::visit::Visitable,
    G::NodeId: Copy + Eq,
{
    let mut bfs = Bfs::new(graph, start);
    let mut seen = BTreeSet::new();
    while let Some(n) = bfs.next(graph) {
        seen.insert(number(n));
    }
    seen
}

/// A node's number.
fn number(n: NodeId) -> u32 {
    u32::try_from(n.index()).unwrap()
}

fn of_index(n: NodeIndex) -> u32 {
    u32::try_from(n.index()).unwrap()
}

#[test]
fn directed_views_agree() {
    for seed in 1..20 {
        let (graph, relation, expected) = directed(seed);
        let view = View::valued(&graph, relation);
        for start in [0, 7, 21] {
            let ours = dijkstra(&view, id(start), None, |e| *e.weight());
            let theirs = dijkstra(&expected, index(id(start)), None, |e| *e.weight());
            assert_eq!(distances(ours, number), distances(theirs, of_index));
            assert_eq!(
                reached(&View::directed(&graph, SEEN), id(start), number),
                reached(&expected, index(id(start)), of_index)
            );
        }
        assert_eq!(kosaraju_scc(&view).len(), kosaraju_scc(&expected).len());
        assert_eq!(view.node_bound(), expected.node_count());
        assert_eq!(view.edge_references().count(), expected.edge_count());
        let ours: BTreeSet<_> = view
            .edges_directed(id(5), Incoming)
            .map(|e| (number(e.source()), number(e.target()), *e.weight()))
            .collect();
        let theirs: BTreeSet<_> = expected
            .edges_directed(index(id(5)), Incoming)
            .map(|e| (of_index(e.source()), of_index(e.target()), *e.weight()))
            .collect();
        assert_eq!(ours, theirs);
    }
}

#[test]
fn undirected_views_agree() {
    for seed in 1..20 {
        let (graph, relation, expected) = undirected(seed);
        let view = View::undirected_valued(&graph, relation);
        assert_eq!(connected_components(&view), connected_components(&expected));
        assert_eq!(
            connected_components(&View::undirected(&graph, SEEN)),
            connected_components(&expected)
        );
        for start in [0, 13] {
            let ours = dijkstra(&view, id(start), None, |e| *e.weight());
            let theirs = dijkstra(&expected, index(id(start)), None, |e| *e.weight());
            assert_eq!(distances(ours, number), distances(theirs, of_index));
        }
        assert_eq!(view.edge_references().count(), expected.edge_count());
        let ours: BTreeSet<_> = view
            .edges_directed(id(9), Incoming)
            .map(|e| (number(e.source()), number(e.target())))
            .collect();
        let theirs: BTreeSet<_> = expected
            .edges_directed(index(id(9)), Outgoing)
            .map(|e| (of_index(e.source()), of_index(e.target())))
            .collect();
        assert_eq!(ours, theirs);
    }
}

#[test]
fn a_chain_sorts_and_a_removed_node_parts_it() {
    let mut graph = nodes();
    for n in 1..NODES {
        graph.add_edge(id(n), id(n - 1), CHAIN).unwrap();
    }
    let order: Vec<u32> = toposort(&View::directed(&graph, CHAIN), None)
        .unwrap()
        .into_iter()
        .map(number)
        .collect();
    assert_eq!(order, (0..NODES).rev().collect::<Vec<_>>());
    graph.add_edge(id(0), id(NODES - 1), CHAIN).unwrap();
    assert!(toposort(&View::directed(&graph, CHAIN), None).is_err());
    let mut graph = nodes();
    for n in 1..NODES {
        graph.add_undirected_edge(id(n), id(n - 1), CHAIN).unwrap();
    }
    assert_eq!(connected_components(&View::undirected(&graph, CHAIN)), 1);
    graph.remove_node(id(20)).unwrap();
    assert_eq!(connected_components(&View::undirected(&graph, CHAIN)), 2);
}

/// A graph some of whose nodes were deleted and petgraph's graph of those left, in order, with
/// the same edges, for as many edges as there are ends in `ends`.
fn thinned(
    deleted: &[bool],
    ends: &[(prop::sample::Index, prop::sample::Index)],
) -> (Graph, Vec<NodeId>, DiGraph<(), ()>) {
    let mut graph = Graph::new();
    let mut left = Vec::new();
    let mut expected = DiGraph::new();
    for _ in deleted {
        graph.add_node().unwrap();
    }
    for (n, &deleted) in (0..).zip(deleted) {
        if deleted {
            graph.add_edge(id(0), id(n), CHAIN).unwrap_or_default();
            graph.remove_node(id(n)).unwrap();
        } else {
            left.push(id(n));
            expected.add_node(());
        }
    }
    if !left.is_empty() {
        for (a, b) in ends {
            graph.add_edge(*a.get(&left), *b.get(&left), CHAIN).unwrap();
            let (a, b) = (a.index(left.len()), b.index(left.len()));
            expected.add_edge(NodeIndex::new(a), NodeIndex::new(b), ());
        }
    }
    (graph, left, expected)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// A view of a graph whose nodes came and went is as petgraph's graph of the nodes left.
    #[test]
    fn deleted_nodes_are_not_seen(
        deleted in prop::collection::vec(prop::bool::weighted(0.4), 0..200),
        ends in prop::collection::vec(any::<(prop::sample::Index, prop::sample::Index)>(), 0..200),
    ) {
        let (graph, left, expected) = thinned(&deleted, &ends);
        let view = View::directed(&graph, CHAIN);
        prop_assert_eq!(view.node_count(), left.len());
        prop_assert_eq!(view.node_bound(), left.len());
        prop_assert_eq!(view.node_identifiers().collect::<Vec<_>>(), left.clone());
        for (number, &node) in left.iter().enumerate() {
            prop_assert_eq!(view.to_index(node), number);
            prop_assert_eq!(view.from_index(number), node);
        }
        prop_assert_eq!(connected_components(&view), connected_components(&expected));
        prop_assert_eq!(kosaraju_scc(&view).len(), kosaraju_scc(&expected).len());
        let ours = toposort(&view, None).map(|order| order.len()).ok();
        prop_assert_eq!(ours, toposort(&expected, None).map(|order| order.len()).ok());
        let (ours, theirs) = (page_rank(&view, 0.85_f64, 1), page_rank(&expected, 0.85_f64, 1));
        prop_assert_eq!(ours.len(), theirs.len());
        prop_assert!(ours.iter().zip(theirs).all(|(a, b)| (a - b).abs() < 1e-9));
    }
}

#[test]
fn a_node_being_deleted_is_seen_until_it_is() {
    use lara_graph::low_level::{LowLevelMut, Progress};
    let mut graph = nodes();
    for n in 1..NODES {
        graph.add_edge(id(0), id(n), CHAIN).unwrap();
    }
    LowLevelMut::new(&mut graph).begin_delete(id(0)).unwrap();
    assert_eq!(View::directed(&graph, CHAIN).node_count(), 40);
    let step = LowLevelMut::new(&mut graph).delete_step(id(0), u32::MAX);
    assert_eq!(step, Ok(Progress::Done));
    let view = View::directed(&graph, CHAIN);
    assert_eq!(view.node_count(), 39);
    assert_eq!(view.node_identifiers().next(), Some(id(1)));
}

#[test]
fn a_visit_map_forgets_a_node_unvisited() {
    use petgraph::visit::{VisitMap, Visitable};
    let graph = nodes();
    let view = View::directed(&graph, CHAIN);
    let mut map = view.visit_map();
    for n in [0, 1, 63, 64, 130] {
        assert!(!map.is_visited(&id(n)));
        assert!(map.visit(id(n)));
        assert!(!map.visit(id(n)));
        assert!(map.is_visited(&id(n)));
    }
    assert!(map.unvisit(id(64)));
    assert!(!map.unvisit(id(64)));
    assert!(!map.is_visited(&id(64)));
    assert!(map.is_visited(&id(63)));
    assert!(map.is_visited(&id(1)));
    assert!(map.is_visited(&id(0)));
    assert!(!map.unvisit(id(2)));
    assert!(!map.is_visited(&id(2)));
    assert!(map.is_visited(&id(130)));
}

#[test]
fn iterators_show_what_they_walk() {
    let mut graph = nodes();
    graph.add_edge(id(0), id(1), CHAIN).unwrap();
    let view = View::directed(&graph, CHAIN);
    let shown = format!("{view:?}");
    assert!(shown.starts_with("View {"), "{shown}");
    let nodes = format!("{:?}", view.node_identifiers());
    assert!(nodes.starts_with("NodeIdentifiers {"), "{nodes}");
    let edges = format!("{:?}", view.edge_references());
    assert!(edges.starts_with("EdgeReferences {"), "{edges}");
}
