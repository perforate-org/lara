//! The graph `search` takes its sequences of steps on: many nodes, joined by edges of many labels
//! with values of three widths.

use std::cell::RefCell;

use lara_graph::{Direction, EdgeLabel, Graph, NodeId, Value};

use crate::memory::Counted;

/// The field's nodes.
pub const NODES: u32 = 8192;

/// The field's edge labels, whose values are of each width in turn.
pub const LABELS: u32 = 63;

thread_local! {
    static FIELD: RefCell<Option<Field>> = const { RefCell::new(None) };
}

/// What a step does to the edges of one label from a node to another, or to either node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Step {
    Add,
    Remove,
    RemoveBetween,
    Contains,
    Value,
    SetValue,
    Neighbors,
    SortedNeighbors,
    CommonNeighbors,
    RemoveNode,
    AddUndirected,
    RemoveUndirected,
    Labels,
}

impl Step {
    /// Every step, each at the index that is its code.
    pub const ALL: [Self; 13] = [
        Self::Add,
        Self::Remove,
        Self::RemoveBetween,
        Self::Contains,
        Self::Value,
        Self::SetValue,
        Self::Neighbors,
        Self::SortedNeighbors,
        Self::CommonNeighbors,
        Self::RemoveNode,
        Self::AddUndirected,
        Self::RemoveUndirected,
        Self::Labels,
    ];

    #[must_use]
    pub fn code(self) -> u32 {
        self as u32
    }

    fn from_code(code: u32) -> Self {
        Self::ALL[code as usize]
    }

    /// The directions, at the first node and at the second, of the edges the step is about.
    fn directions(self) -> (Direction, Direction) {
        match self {
            Self::AddUndirected | Self::RemoveUndirected => {
                (Direction::Undirected, Direction::Undirected)
            }
            Self::CommonNeighbors => (Direction::Outgoing, Direction::Outgoing),
            _ => (Direction::Outgoing, Direction::Incoming),
        }
    }
}

/// How wide the values of a label's edges are.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Width {
    None,
    Eight,
    Most,
}

impl Width {
    /// The width of the values of `label`'s edges.
    #[must_use]
    pub fn of(label: u32) -> Self {
        match label % 3 {
            0 => Self::None,
            1 => Self::Eight,
            _ => Self::Most,
        }
    }
}

/// The values of one [`Width`].
trait Made: Value {
    fn made(from: u32) -> Self;
}

impl Made for () {
    fn made(_from: u32) -> Self {}
}

impl Made for u64 {
    fn made(from: u32) -> Self {
        from.into()
    }
}

impl Made for [u8; 32] {
    fn made(from: u32) -> Self {
        let mut bytes = [0; 32];
        bytes[..4].copy_from_slice(&from.to_le_bytes());
        bytes
    }
}

fn edge_label<V: Value>(label: u32) -> EdgeLabel<V> {
    EdgeLabel::new(u16::try_from(label).expect("one of the field's labels"))
}

fn length(len: usize) -> u32 {
    u32::try_from(len).expect("no more edges than steps")
}

struct Field {
    graph: Graph<Counted>,
    nodes: Vec<NodeId>,
}

impl Field {
    fn new() -> Self {
        let mut graph = Graph::new_in(Counted::new()).expect("an empty memory");
        for label in 0..LABELS {
            match Width::of(label) {
                Width::None => graph.declare_label::<()>(edge_label(label)),
                Width::Eight => graph.declare_label::<u64>(edge_label(label)),
                Width::Most => graph.declare_label::<[u8; 32]>(edge_label(label)),
            }
            .expect("a fresh label");
        }
        let nodes = (0..NODES)
            .map(|_| graph.add_node().expect("room for a node"))
            .collect();
        Self { graph, nodes }
    }

    fn ends(&self, a: u32, b: u32) -> (NodeId, NodeId) {
        (self.nodes[a as usize], self.nodes[b as usize])
    }

    /// Takes `step`, giving how many edges, nodes or labels it met.
    fn take<V: Made>(&mut self, step: Step, label: u32, a: u32, b: u32) -> u32 {
        let (from, to) = self.ends(a, b);
        let label = edge_label::<V>(label);
        let graph = &mut self.graph;
        match step {
            Step::Add => {
                let added = graph.add_edge_with_value(from, to, label, V::made(b));
                added.expect("room for an edge");
                1
            }
            Step::Remove => graph.remove_edge(from, to, label).into(),
            Step::RemoveBetween => graph.remove_edges_between(from, to, label),
            Step::Contains => graph.contains_edge(from, to, label).into(),
            Step::Value => matches!(graph.edge_value(from, to, label), Ok(Some(_))).into(),
            Step::SetValue => {
                let set = graph.set_edge_value(from, to, label, V::made(b + 1));
                matches!(set, Ok(true)).into()
            }
            Step::Neighbors => length(
                graph
                    .neighbors_directed(from, label, Direction::Outgoing)
                    .len(),
            ),
            Step::SortedNeighbors => length(
                graph
                    .sorted_neighbors(from, label, Direction::Outgoing)
                    .len(),
            ),
            Step::CommonNeighbors => length(
                graph
                    .common_neighbors(from, to, label, Direction::Outgoing)
                    .len(),
            ),
            Step::RemoveNode => {
                graph.remove_node(from).expect("a live node");
                1
            }
            Step::AddUndirected => {
                let added = graph.add_undirected_edge_with_value(from, to, label, V::made(b));
                added.expect("room for an edge");
                1
            }
            Step::RemoveUndirected => graph.remove_undirected_edge(from, to, label).into(),
            Step::Labels => length(graph.edge_labels(from, Direction::Outgoing).len()),
        }
    }

    /// How many edges of `label` a step between two nodes finds at the first and at the second.
    fn degrees<V: Value>(&self, step: Step, label: u32, a: u32, b: u32) -> [u32; 2] {
        let (from, to) = self.ends(a, b);
        let label = edge_label::<V>(label);
        let (near, far) = step.directions();
        [
            self.graph.degree(from, label, near),
            self.graph.degree(to, label, far),
        ]
    }

    /// The edges at a node, of every label and direction.
    fn edges_at(&self, node: u32) -> u32 {
        let node = self.nodes[node as usize];
        [
            Direction::Outgoing,
            Direction::Incoming,
            Direction::Undirected,
        ]
        .into_iter()
        .flat_map(|along| {
            let labels = self.graph.edge_labels(node, along);
            labels
                .into_iter()
                .map(move |label| self.graph.degree(node, label, along))
        })
        .sum()
    }
}

fn with<R>(act: impl FnOnce(&mut Field) -> R) -> R {
    FIELD.with(|field| act(field.borrow_mut().as_mut().expect("`field` comes first")))
}

/// Starts with the field's nodes and no edges, once in an instance.
#[unsafe(no_mangle)]
pub extern "C" fn field() {
    FIELD.with(|field| *field.borrow_mut() = Some(Field::new()));
}

/// Takes one step on `label`'s edges from node `a` to node `b`, and gives how many edges, nodes or
/// labels it met.
///
/// # Panics
///
/// Before [`field`], and when the graph has no room for an edge.
#[unsafe(no_mangle)]
pub extern "C" fn step(code: u32, label: u32, a: u32, b: u32) -> u32 {
    let step = Step::from_code(code);
    with(|field| match Width::of(label) {
        Width::None => field.take::<()>(step, label, a, b),
        Width::Eight => field.take::<u64>(step, label, a, b),
        Width::Most => field.take::<[u8; 32]>(step, label, a, b),
    })
}

/// How many edges the step would find at `a`, in the high half, and at `b`: of `label`, or for a
/// step that takes a whole node all of `a`'s.
#[unsafe(no_mangle)]
pub extern "C" fn degrees(code: u32, label: u32, a: u32, b: u32) -> u64 {
    let step = Step::from_code(code);
    let [near, far] = with(|field| match (step, Width::of(label)) {
        (Step::RemoveNode, _) => [field.edges_at(a), 0],
        (_, Width::None) => field.degrees::<()>(step, label, a, b),
        (_, Width::Eight) => field.degrees::<u64>(step, label, a, b),
        (_, Width::Most) => field.degrees::<[u8; 32]>(step, label, a, b),
    });
    u64::from(near) << 32 | u64::from(far)
}

/// Puts a new node in the place of `node`, which was removed.
///
/// # Panics
///
/// Before [`field`], and when the graph has no room for a node.
#[unsafe(no_mangle)]
pub extern "C" fn replace(node: u32) {
    with(|field| {
        field.nodes[node as usize] = field.graph.add_node().expect("room for a node");
    });
}
