//! What the fuzz targets share: a graph of every shape the layout has, its bytes damaged as the
//! input says, and the reads and writes run on what opens.

use arbitrary::Arbitrary;
use lara_graph::low_level::{LowLevel, LowLevelMut, Width};
use lara_graph::memory::HeapMemory;
use lara_graph::{Direction, EdgeLabel, Graph, NodeId, NodeLabel, Property};
use std::sync::OnceLock;

/// Plain edges.
const PLAIN: EdgeLabel = EdgeLabel::new(0);
/// Edges with eight bytes.
const WIDE: EdgeLabel = EdgeLabel::new(1);
/// Edges with three bytes.
const NARROW: EdgeLabel = EdgeLabel::new(2);
/// Undirected edges.
const BOTH: EdgeLabel = EdgeLabel::new(7);
/// A label past the header's table.
const FAR: EdgeLabel = EdgeLabel::new(4000);
const LABELS: [EdgeLabel; 5] = [PLAIN, WIDE, NARROW, BOTH, FAR];
/// A column of four bytes.
const SCORE: Property<()> = Property::new(3);
const NODES: u32 = 160;

/// The damage to a graph's bytes, and the writes made to what opens.
#[derive(Arbitrary, Debug)]
pub struct Input {
    /// Bytes set: an offset, taken modulo the memory's length, and the byte.
    patches: Vec<(u32, u8)>,
    writes: Vec<Write>,
}

/// A write, between nodes taken modulo the node count.
#[derive(Arbitrary, Debug)]
enum Write {
    Edge(u16, u16, u8),
    Undirected(u16, u16),
    Remove(u16, u16, u8),
    DeleteNode(u16),
    Score(u16, u32),
    Label(u16, u8),
    Nodes(u8),
}

/// The graph's bytes before damage.
fn pristine() -> &'static [u8] {
    static BYTES: OnceLock<Vec<u8>> = OnceLock::new();
    BYTES.get_or_init(|| {
        let mut graph = Graph::new();
        build(&mut graph);
        graph.into_memory().into_bytes()
    })
}

/// A graph with a hub, small and large buckets, values of two widths, undirected edges, a label
/// past the header's table, node labels, a column, and a node half deleted.
fn build(graph: &mut Graph) {
    graph.add_nodes(NODES).ok();
    let mut low = LowLevelMut::new(graph);
    low.declare_width(WIDE, Width::new(8).unwrap_or(Width::none()))
        .ok();
    low.declare_width(NARROW, Width::new(3).unwrap_or(Width::none()))
        .ok();
    low.declare_column(SCORE, 4).ok();
    let mut x: u32 = 1;
    for i in 0..2500_u32 {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        let from = if i % 3 == 0 { 0 } else { x % NODES };
        let to = (x >> 9) % NODES;
        let bytes = x.to_le_bytes();
        let (a, b) = (NodeId::from(from), NodeId::from(to));
        match i % 5 {
            0 => low.add_edge_with(a, b, PLAIN, &[]).ok(),
            1 => low.add_edge_with(a, b, WIDE, &[bytes, bytes].concat()).ok(),
            2 => low.add_edge_with(a, b, NARROW, &bytes[..3]).ok(),
            3 => low.add_undirected_edge_with(a, b, BOTH, &[]).ok(),
            _ => low.add_edge_with(a, b, FAR, &[]).ok(),
        };
        if i % 7 == 0 {
            low.set_node_value(a, SCORE, &bytes).ok();
            low.set_node_labels(b, &[NodeLabel::new(1), NodeLabel::new(70)])
                .ok();
        }
    }
    low.begin_delete(NodeId::from(5)).ok();
    low.sync();
}

/// The graph's bytes with `input`'s damage.
fn damaged(input: &Input) -> Option<HeapMemory> {
    let mut bytes = pristine().to_vec();
    let len = bytes.len();
    for &(at, byte) in &input.patches {
        let at = usize::try_from(at).ok()? % len;
        *bytes.get_mut(at)? = byte;
    }
    HeapMemory::from_bytes(bytes)
}

/// Opens the damaged bytes with `open`, then reads every node and makes the input's writes.
pub fn run(input: &Input, open: fn(HeapMemory) -> Option<Graph>) {
    let Some(memory) = damaged(input) else {
        return;
    };
    let Some(mut graph) = open(memory) else {
        return;
    };
    read_all(&graph);
    for write in &input.writes {
        apply(&mut graph, write);
    }
    read_all(&graph);
}

/// Every read of every node.
fn read_all(graph: &Graph) {
    let low = LowLevel::new(graph);
    let count = u32::try_from(graph.node_count())
        .unwrap_or(u32::MAX)
        .min(2 * NODES);
    let mut sorted = Vec::new();
    let mut labels = Vec::new();
    let mut out = [0; 4];
    for n in (0..count).map(NodeId::from) {
        for label in LABELS {
            for direction in [
                Direction::Outgoing,
                Direction::Incoming,
                Direction::Undirected,
            ] {
                low.visit_values(n, label, direction, |_, _| {});
                low.sorted_neighbors_into(n, label, direction, &mut sorted);
            }
        }
        let _ = low.edge_degrees(n);
        let _ = low.node_labels_into(n, &mut labels);
        let _ = low.node_value(n, SCORE, &mut out);
    }
    let _ = graph.edge_count();
}

/// A value of the width the `l`th label was declared with.
fn value(l: u8) -> &'static [u8] {
    match usize::from(l) % LABELS.len() {
        1 => &[7; 8],
        2 => &[7; 3],
        _ => &[],
    }
}

fn node(v: u16) -> NodeId {
    NodeId::from(u32::from(v) % NODES)
}

fn apply(graph: &mut Graph, write: &Write) {
    let mut low = LowLevelMut::new(graph);
    match *write {
        Write::Edge(a, b, l) => {
            let label = LABELS[usize::from(l) % LABELS.len()];
            low.add_edge_with(node(a), node(b), label, value(l)).ok();
        }
        Write::Undirected(a, b) => {
            low.add_undirected_edge_with(node(a), node(b), BOTH, &[])
                .ok();
        }
        Write::Remove(a, b, l) => {
            let label = LABELS[usize::from(l) % LABELS.len()];
            low.remove_edge_carrying(node(a), node(b), label, value(l))
                .ok();
        }
        Write::DeleteNode(a) => {
            if low.begin_delete(node(a)).is_ok() {
                low.delete_step(node(a), u32::MAX).ok();
            }
        }
        Write::Score(a, x) => {
            low.set_node_value(node(a), SCORE, &x.to_le_bytes()).ok();
        }
        Write::Label(a, l) => {
            low.set_node_labels(node(a), &[NodeLabel::new(u16::from(l))])
                .ok();
        }
        Write::Nodes(count) => {
            graph.add_nodes(u32::from(count)).ok();
        }
    }
}
