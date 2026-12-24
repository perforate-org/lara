//! The graph as a Wasm module: node 0 and its peers, and one export per question the binary asks.
//! Its memory counts the reads and writes the graph makes. [`field`] has the graph `search` walks.

mod field;
mod memory;

use std::cell::RefCell;

use lara_graph::low_level::LowLevel;
use lara_graph::{Direction, EdgeLabel, Graph, NodeId};

pub use field::{LABELS, NODES, Step, Width};
pub use memory::Count;
use memory::Counted;

const PLAIN: EdgeLabel<()> = EdgeLabel::new(0);
const VALUED: EdgeLabel<u64> = EdgeLabel::new(1);

/// The node whose edges the operations add, remove and read.
const HUB: usize = 0;

/// An operation measured, on the edge from the hub to a peer. `code` and `from_code` carry it into
/// the module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Remove,
    Contains,
    Degree,
    Neighbors,
    Visit,
    AddValued,
    RemoveValued,
    Value,
    SetValue,
}

impl Op {
    /// Every operation, each at the index that is its code.
    pub const ALL: [Self; 10] = [
        Self::Add,
        Self::Remove,
        Self::Contains,
        Self::Degree,
        Self::Neighbors,
        Self::Visit,
        Self::AddValued,
        Self::RemoveValued,
        Self::Value,
        Self::SetValue,
    ];

    #[must_use]
    pub fn code(self) -> u32 {
        self as u32
    }

    fn from_code(code: u32) -> Self {
        Self::ALL[code as usize]
    }
}

thread_local! {
    static BENCH: RefCell<Option<Bench>> = const { RefCell::new(None) };
}

struct Bench {
    graph: Graph<Counted>,
    nodes: Vec<NodeId>,
}

impl Bench {
    fn new(nodes: u32) -> Self {
        let mut graph = Graph::new_in(Counted::new()).expect("an empty memory");
        graph.declare_label(VALUED).expect("a fresh label");
        let nodes = (0..nodes)
            .map(|_| graph.add_node().expect("room for a node"))
            .collect();
        Self { graph, nodes }
    }

    fn run(&mut self, op: Op, peer: u32) -> u32 {
        let (hub, to) = (self.nodes[HUB], self.nodes[peer as usize]);
        let graph = &mut self.graph;
        match op {
            Op::Add => {
                graph.add_edge(hub, to, PLAIN).expect("room for an edge");
                1
            }
            Op::Remove => u32::from(graph.remove_edge(hub, to, PLAIN)),
            Op::Contains => u32::from(graph.contains_edge(hub, to, PLAIN)),
            Op::Degree => graph.degree(hub, PLAIN, Direction::Outgoing),
            Op::Neighbors => {
                let met = graph
                    .neighbors_directed(hub, PLAIN, Direction::Outgoing)
                    .len();
                u32::try_from(met).expect("no more edges than nodes")
            }
            Op::Visit => {
                let mut seen = 0;
                let () = LowLevel::new(graph).visit(hub, PLAIN, Direction::Outgoing, |_| seen += 1);
                seen
            }
            Op::AddValued => {
                let value = u64::from(peer);
                graph
                    .add_edge_with_value(hub, to, VALUED, value)
                    .expect("room for an edge");
                1
            }
            Op::RemoveValued => u32::from(graph.remove_edge(hub, to, VALUED)),
            Op::Value => u32::from(graph.edge_value(hub, to, VALUED).is_ok()),
            Op::SetValue => {
                let value = u64::from(peer) + 1;
                u32::from(graph.set_edge_value(hub, to, VALUED, value).is_ok())
            }
        }
    }
}

/// Starts with `nodes` nodes and no edges, once in an instance.
#[unsafe(no_mangle)]
pub extern "C" fn start(nodes: u32) {
    BENCH.with(|bench| *bench.borrow_mut() = Some(Bench::new(nodes)));
}

/// Runs one operation between the hub and `peer`, and gives how many edges it met.
///
/// # Panics
///
/// Before [`start`], and when the graph has no room for an edge.
#[unsafe(no_mangle)]
pub extern "C" fn run(op: u32, peer: u32) -> u32 {
    BENCH.with(|bench| {
        let mut bench = bench.borrow_mut();
        bench
            .as_mut()
            .expect("`start` comes first")
            .run(Op::from_code(op), peer)
    })
}
