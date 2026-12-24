//! The graph as a Wasm module: node 0 and its peers, and one export per question the binary asks.
//! Its memory counts the reads and writes the graph makes.

use std::cell::{Cell, RefCell};

use lara_graph::low_level::LowLevel;
use lara_graph::memory::{GrowFailed, Memory, Prefetch};
use lara_graph::{Direction, EdgeLabel, Graph, NodeId};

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

/// What the memory counts; the index is what `count` takes.
#[derive(Clone, Copy, Debug)]
pub enum Count {
    Reads,
    BytesRead,
    Writes,
    BytesWritten,
}

impl Count {
    pub const ALL: [Self; 4] = [
        Self::Reads,
        Self::BytesRead,
        Self::Writes,
        Self::BytesWritten,
    ];

    #[must_use]
    pub fn code(self) -> u32 {
        self as u32
    }
}

thread_local! {
    static COUNTS: [Cell<u64>; 4] = const { [const { Cell::new(0) }; 4] };
    static BENCH: RefCell<Option<Bench>> = const { RefCell::new(None) };
}

fn tally(calls: Count, bytes: Count, len: usize) {
    COUNTS.with(|counts| {
        let calls = &counts[calls as usize];
        calls.set(calls.get() + 1);
        let bytes = &counts[bytes as usize];
        bytes.set(bytes.get() + len as u64);
    });
}

/// The memory's size once full: enough for the largest graph the binary asks for.
const ROOM: usize = 64 << 20;

/// The bytes of a Wasm page.
const PAGE: usize = 1 << 16;

/// A memory that copies on every read and has nothing to prefetch, as a canister's stable memory.
/// All its bytes are there from the start, so that growing it costs the operations nothing.
struct Counted {
    bytes: Vec<u8>,
    pages: u64,
}

impl Counted {
    fn new() -> Self {
        Self {
            bytes: vec![0; ROOM],
            pages: 0,
        }
    }
}

fn index(offset: u64) -> usize {
    usize::try_from(offset).expect("an offset within the memory")
}

impl Memory for Counted {
    fn size(&self) -> u64 {
        self.pages
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        let old = self.pages;
        if old + pages > (ROOM / PAGE) as u64 {
            return Err(GrowFailed::new(old, pages));
        }
        self.pages += pages;
        Ok(old)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        tally(Count::Reads, Count::BytesRead, buf.len());
        let at = index(offset);
        buf.copy_from_slice(&self.bytes[at..at + buf.len()]);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        tally(Count::Writes, Count::BytesWritten, buf.len());
        let at = index(offset);
        self.bytes[at..at + buf.len()].copy_from_slice(buf);
    }

    fn slice(&self, _offset: u64, _len: usize) -> Option<&[u8]> {
        None
    }

    fn prefetch(&self, _offset: u64) -> Prefetch {
        Prefetch::Ignored
    }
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

/// Starts over with a graph of `nodes` nodes and no edges.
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

/// What the memory has counted so far.
#[unsafe(no_mangle)]
pub extern "C" fn count(of: u32) -> u64 {
    COUNTS.with(|counts| counts[of as usize].get())
}
