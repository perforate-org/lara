//! Views of one label's edges as a petgraph graph, for petgraph's algorithms: traversals,
//! shortest paths, components, orderings.
//!
//! A view borrows the graph: [`View::directed`] sees the directed edges of a label and
//! [`View::undirected`] its undirected edges, with no weights; [`View::valued`] and
//! [`View::undirected_valued`] see them weighted by their values. The algorithms take a view by
//! reference, as they take petgraph's own graphs. A view's nodes are the graph's that are not
//! deleted, under the ids they have in the graph; an edge's id is its pair of ends, shared by
//! parallel edges.
//!
//! Some algorithms keep what they find of a node under a number from 0 with no gaps
//! ([`NodeIndexable`]). A node's id is that number while no node is deleted. Otherwise a view
//! reads every node's record once, when a number is first asked of it, and keeps under two bits
//! for each id: one view serves several algorithms best.
//!
//! ```
//! use lara_graph::petgraph::View;
//! use lara_graph::{EdgeLabel, Graph};
//! use petgraph::algo::dijkstra;
//! use petgraph::visit::EdgeRef;
//!
//! const ROAD: EdgeLabel<u32> = EdgeLabel::new(0);
//!
//! let mut graph = Graph::new();
//! let (a, b, c) = (graph.add_node()?, graph.add_node()?, graph.add_node()?);
//! graph.add_edge_with_value(a, b, ROAD, 4)?;
//! graph.add_edge_with_value(b, c, ROAD, 3)?;
//! graph.add_edge_with_value(a, c, ROAD, 9)?;
//! let far = dijkstra(&View::valued(&graph, ROAD), a, Some(c), |e| *e.weight());
//! assert_eq!(far.get(&c), Some(&7));
//! # Ok::<(), lara_graph::Error>(())
//! ```

use super::{EdgeLabel, Value, decoded};
use crate::edge::{Direction, Label, NodeId};
use crate::graph::Graph;
use crate::store::memory::Memory;
use alloc::vec::Vec;
use core::fmt;
use core::marker::PhantomData;
use numbers::{Numbers, place};
use petgraph::visit::{
    Data, EdgeRef, GraphBase, GraphProp, IntoEdgeReferences, IntoEdges, IntoEdgesDirected,
    IntoNeighbors, IntoNeighborsDirected, IntoNodeIdentifiers, NodeCompactIndexable, NodeCount,
    NodeIndexable, VisitMap, Visitable,
};
use petgraph::{EdgeType, Incoming, Outgoing};

mod numbers;

/// A cell written once, by the first reader.
#[cfg(feature = "std")]
type Once<T> = std::sync::OnceLock<T>;
/// A cell written once, by the first reader: without `std`, for one thread.
#[cfg(not(feature = "std"))]
type Once<T> = core::cell::OnceCell<T>;

/// Keeps [`Sides`] to the two kinds of edges a view can see.
mod sealed {
    /// A kind of edges a view can see.
    pub trait Sealed {}

    impl Sealed for petgraph::Directed {}

    impl Sealed for petgraph::Undirected {}
}

/// The edges a view sees: the directed ones of its label ([`petgraph::Directed`]), or the
/// undirected ones ([`petgraph::Undirected`]). Sealed: only those two are sides.
pub trait Sides: sealed::Sealed + EdgeType {
    /// The direction of a node's edges that leave it.
    const OUT: Direction;
    /// The direction of a node's edges that come to it.
    const IN: Direction;
}

impl Sides for petgraph::Directed {
    const OUT: Direction = Direction::Outgoing;
    const IN: Direction = Direction::Incoming;
}

impl Sides for petgraph::Undirected {
    const OUT: Direction = Direction::Undirected;
    const IN: Direction = Direction::Undirected;
}

/// Lists a node's edges of a label in a direction, each with its other end and its weight.
type Lister<M, W> = fn(&Graph<M>, NodeId, Label, Direction, &mut Vec<(NodeId, W)>);

/// One label's edges of `graph`, seen as a petgraph graph whose edges weigh `W`: directed or
/// undirected as `S` is.
pub struct View<'g, M: Memory, W, S> {
    graph: &'g Graph<M>,
    label: Label,
    list: Lister<M, W>,
    sides: PhantomData<S>,
    /// The nodes' numbers, once one was asked for.
    numbers: Once<Numbers>,
}

impl<M: Memory, W, S: Sides> fmt::Debug for View<'_, M, W, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("View")
            .field("label", &EdgeLabel::<W>::of(self.label))
            .field("directed", &S::is_directed())
            .finish_non_exhaustive()
    }
}

impl<'g, M: Memory> View<'g, M, (), petgraph::Directed> {
    /// The directed edges of `label` in `graph`, unweighted.
    #[must_use]
    pub const fn directed<V>(graph: &'g Graph<M>, label: EdgeLabel<V>) -> Self {
        Self::listed(graph, label.label(), unweighted)
    }
}

impl<'g, M: Memory> View<'g, M, (), petgraph::Undirected> {
    /// The undirected edges of `label` in `graph`, unweighted.
    #[must_use]
    pub const fn undirected<V>(graph: &'g Graph<M>, label: EdgeLabel<V>) -> Self {
        Self::listed(graph, label.label(), unweighted)
    }
}

impl<'g, M: Memory, V: Value + Copy> View<'g, M, V, petgraph::Directed> {
    /// The directed edges of `label` in `graph`, weighted by their values.
    #[must_use]
    pub const fn valued(graph: &'g Graph<M>, label: EdgeLabel<V>) -> Self {
        Self::listed(graph, label.label(), weighted)
    }
}

impl<'g, M: Memory, V: Value + Copy> View<'g, M, V, petgraph::Undirected> {
    /// The undirected edges of `label` in `graph`, weighted by their values.
    #[must_use]
    pub const fn undirected_valued(graph: &'g Graph<M>, label: EdgeLabel<V>) -> Self {
        Self::listed(graph, label.label(), weighted)
    }
}

/// Lists `node`'s edges of `label` in `direction`, each weighing nothing.
fn unweighted<M: Memory>(
    graph: &Graph<M>,
    node: NodeId,
    label: Label,
    direction: Direction,
    out: &mut Vec<(NodeId, ())>,
) {
    graph.visit(node, label, direction, |other| out.push((other, ())));
}

/// Lists `node`'s edges of `label` in `direction`, each weighing its value.
fn weighted<M: Memory, V: Value>(
    graph: &Graph<M>,
    node: NodeId,
    label: Label,
    direction: Direction,
    out: &mut Vec<(NodeId, V)>,
) {
    if !graph.keeps(EdgeLabel::<V>::new(label.id())) {
        return;
    }
    graph.visit_values(node, label, direction, |other, bytes| {
        if let Some(value) = decoded(bytes) {
            out.push((other, value));
        }
    });
}

impl<'g, M: Memory, W, S: Sides> View<'g, M, W, S> {
    /// The edges of `label` in `graph` that `list` lists.
    const fn listed(graph: &'g Graph<M>, label: Label, list: Lister<M, W>) -> Self {
        Self {
            graph,
            label,
            list,
            sides: PhantomData,
            numbers: Once::new(),
        }
    }

    /// `node`'s edges facing `facing`: each edge's ends as petgraph orders them, and its weight.
    /// An undirected edge leaves the node it is listed from.
    fn edges_of(&self, node: NodeId, facing: petgraph::Direction) -> Edges<W> {
        let (direction, facing) = match facing {
            Incoming if S::is_directed() => (S::IN, Incoming),
            Incoming | Outgoing => (S::OUT, Outgoing),
        };
        let mut found = Vec::new();
        (self.list)(self.graph, node, self.label, direction, &mut found);
        Edges {
            node,
            facing,
            found: found.into_iter(),
        }
    }
}

impl<M: Memory, W, S> View<'_, M, W, S> {
    /// The numbers of the graph's nodes.
    fn numbers(&self) -> &Numbers {
        self.numbers.get_or_init(|| Numbers::of(self.graph))
    }
}

impl<M: Memory, W, S> GraphBase for View<'_, M, W, S> {
    type NodeId = NodeId;
    type EdgeId = (NodeId, NodeId);
}

impl<M: Memory, W, S> Data for View<'_, M, W, S> {
    type NodeWeight = ();
    type EdgeWeight = W;
}

impl<M: Memory, W, S: Sides> GraphProp for View<'_, M, W, S> {
    type EdgeType = S;
}

impl<M: Memory, W, S: Sides> IntoNeighbors for &View<'_, M, W, S> {
    type Neighbors = crate::neighbors::IntoIter;

    fn neighbors(self, a: NodeId) -> Self::Neighbors {
        self.graph
            .neighbors_inner(a, self.label, S::OUT)
            .into_iter()
    }
}

impl<M: Memory, W, S: Sides> IntoNeighborsDirected for &View<'_, M, W, S> {
    type NeighborsDirected = crate::neighbors::IntoIter;

    fn neighbors_directed(self, n: NodeId, d: petgraph::Direction) -> Self::NeighborsDirected {
        let direction = match d {
            Outgoing => S::OUT,
            Incoming => S::IN,
        };
        self.graph
            .neighbors_inner(n, self.label, direction)
            .into_iter()
    }
}

impl<'g, M: Memory, W, S: Sides> IntoNodeIdentifiers for &'g View<'_, M, W, S> {
    type NodeIdentifiers = NodeIdentifiers<'g, M, W, S>;

    fn node_identifiers(self) -> Self::NodeIdentifiers {
        NodeIdentifiers {
            view: self,
            next: Some(NodeId::new(0)),
        }
    }
}

impl<M: Memory, W, S> NodeCount for View<'_, M, W, S> {
    fn node_count(&self) -> usize {
        self.numbers().count()
    }
}

impl<M: Memory, W, S> NodeIndexable for View<'_, M, W, S> {
    fn node_bound(&self) -> usize {
        self.node_count()
    }

    fn to_index(&self, a: NodeId) -> usize {
        self.numbers().number(a)
    }

    fn from_index(&self, i: usize) -> NodeId {
        self.numbers().node(i)
    }
}

/// Nodes are numbered from 0 with no gaps, past the deleted ones.
impl<M: Memory, W, S> NodeCompactIndexable for View<'_, M, W, S> {}

impl<M: Memory, W, S> Visitable for View<'_, M, W, S> {
    type Map = Visited;

    fn visit_map(&self) -> Visited {
        Visited::with_room(self.graph.node_count())
    }

    fn reset_map(&self, map: &mut Visited) {
        map.clear(self.graph.node_count());
    }
}

impl<M: Memory, W: Copy, S: Sides> IntoEdges for &View<'_, M, W, S> {
    type Edges = Edges<W>;

    fn edges(self, a: NodeId) -> Edges<W> {
        self.edges_of(a, Outgoing)
    }
}

impl<M: Memory, W: Copy, S: Sides> IntoEdgesDirected for &View<'_, M, W, S> {
    type EdgesDirected = Edges<W>;

    fn edges_directed(self, a: NodeId, dir: petgraph::Direction) -> Edges<W> {
        self.edges_of(a, dir)
    }
}

impl<'g, M: Memory, W: Copy, S: Sides> IntoEdgeReferences for &'g View<'_, M, W, S> {
    type EdgeRef = EdgeReference<W>;
    type EdgeReferences = EdgeReferences<'g, M, W, S>;

    fn edge_references(self) -> Self::EdgeReferences {
        EdgeReferences {
            nodes: self.node_identifiers(),
            edges: None,
        }
    }
}

/// An edge as a view sees it: its ends and its weight.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EdgeReference<W> {
    source: NodeId,
    target: NodeId,
    weight: W,
}

impl<W: Copy> EdgeRef for EdgeReference<W> {
    type NodeId = NodeId;
    type EdgeId = (NodeId, NodeId);
    type Weight = W;

    fn source(&self) -> NodeId {
        self.source
    }

    fn target(&self) -> NodeId {
        self.target
    }

    fn weight(&self) -> &W {
        &self.weight
    }

    fn id(&self) -> (NodeId, NodeId) {
        (self.source, self.target)
    }
}

/// A node's edges in one direction.
#[derive(Debug)]
pub struct Edges<W> {
    node: NodeId,
    facing: petgraph::Direction,
    found: alloc::vec::IntoIter<(NodeId, W)>,
}

impl<W> Iterator for Edges<W> {
    type Item = EdgeReference<W>;

    fn next(&mut self) -> Option<EdgeReference<W>> {
        let (other, weight) = self.found.next()?;
        let (source, target) = match self.facing {
            Outgoing => (self.node, other),
            Incoming => (other, self.node),
        };
        Some(EdgeReference {
            source,
            target,
            weight,
        })
    }
}

/// A view's nodes, ascending.
pub struct NodeIdentifiers<'g, M: Memory, W, S> {
    view: &'g View<'g, M, W, S>,
    /// The lowest id not yet passed.
    next: Option<NodeId>,
}

impl<M: Memory, W, S: Sides> Iterator for NodeIdentifiers<'_, M, W, S> {
    type Item = NodeId;

    fn next(&mut self) -> Option<NodeId> {
        let node = self.view.numbers().first_from(self.next?);
        self.next = node.and_then(|node| node.id().checked_add(1).map(NodeId::new));
        node
    }
}

/// Every edge a view sees, node by node: an undirected edge once, from its lower end.
pub struct EdgeReferences<'g, M: Memory, W, S> {
    nodes: NodeIdentifiers<'g, M, W, S>,
    edges: Option<Edges<W>>,
}

impl<M: Memory, W: Copy, S: Sides> Iterator for EdgeReferences<'_, M, W, S> {
    type Item = EdgeReference<W>;

    fn next(&mut self) -> Option<EdgeReference<W>> {
        // Bound: nodes: each step takes the next node, and the edges of each are read by the loops
        // above.
        loop {
            if let Some(edge) = self.edges.as_mut().and_then(|edges| {
                edges.find(|e| S::is_directed() || e.source.id() <= e.target.id())
            }) {
                return Some(edge);
            }
            let node = self.nodes.next()?;
            self.edges = Some(self.nodes.view.edges_of(node, Outgoing));
        }
    }
}

impl<M: Memory, W, S: Sides> fmt::Debug for NodeIdentifiers<'_, M, W, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NodeIdentifiers")
            .field("view", &self.view)
            .field("next", &self.next)
            .finish()
    }
}

impl<M: Memory, W: fmt::Debug, S: Sides> fmt::Debug for EdgeReferences<'_, M, W, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EdgeReferences")
            .field("nodes", &self.nodes)
            .field("edges", &self.edges)
            .finish()
    }
}

/// The nodes a traversal has visited, a bit for each.
#[derive(Clone, Debug, Default)]
pub struct Visited {
    words: Vec<u64>,
}

impl Visited {
    /// None visited, with room for `nodes`.
    fn with_room(nodes: usize) -> Self {
        let mut visited = Self::default();
        visited.clear(nodes);
        visited
    }

    /// Forgets every visit, keeping room for `nodes`.
    fn clear(&mut self, nodes: usize) {
        self.words.clear();
        self.words.resize(nodes.div_ceil(64), 0);
    }

    /// The word holding `node`'s bit, grown to it, and the bit.
    fn word(&mut self, node: NodeId) -> Option<(&mut u64, u64)> {
        let (at, bit) = place(node);
        if self.words.len() <= at {
            self.words.resize(at.checked_add(1)?, 0);
        }
        Some((self.words.get_mut(at)?, bit))
    }
}

impl VisitMap<NodeId> for Visited {
    fn visit(&mut self, a: NodeId) -> bool {
        self.word(a).is_some_and(|(word, bit)| {
            let first = *word & bit == 0;
            *word |= bit;
            first
        })
    }

    fn is_visited(&self, a: &NodeId) -> bool {
        let (at, bit) = place(*a);
        self.words.get(at).is_some_and(|word| word & bit != 0)
    }

    fn unvisit(&mut self, a: NodeId) -> bool {
        self.word(a).is_some_and(|(word, bit)| {
            let was = *word & bit != 0;
            *word &= !bit;
            was
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeSet;
    use proptest::prelude::*;

    proptest! {
        /// Visits and unvisits, nodes past the room made included, agree with a set of nodes.
        #[test]
        fn visits_are_a_set_of_nodes(
            room in 0_usize..200,
            steps in proptest::collection::vec((any::<bool>(), 0_u32..300), 0..100),
        ) {
            let mut visited = Visited::with_room(room);
            let mut model = BTreeSet::new();
            for (visit, n) in steps {
                let node = NodeId::new(n);
                if visit {
                    prop_assert_eq!(visited.visit(node), model.insert(n));
                } else {
                    prop_assert_eq!(visited.unvisit(node), model.remove(&n));
                }
                prop_assert_eq!(visited.is_visited(&node), model.contains(&n));
            }
            for n in 0..300 {
                prop_assert_eq!(visited.is_visited(&NodeId::new(n)), model.contains(&n));
            }
        }
    }
}
