//! What the fuzz targets share: a graph of every shape the layout has, its bytes damaged as the
//! input says, and the reads and writes run on what opens.

use arbitrary::Arbitrary;
use lara_graph::low_level::{Edge, LowLevel, LowLevelMut, Order, Width};
use lara_graph::memory::HeapMemory;
use lara_graph::{Direction, EdgeLabel, Graph, NodeId, NodeLabel, Property};
use std::ops::ControlFlow;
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
/// Edges with 32 bytes, the widest value.
const WIDEST: EdgeLabel = EdgeLabel::new(3);
const LABELS: [EdgeLabel; 6] = [PLAIN, WIDE, NARROW, BOTH, FAR, WIDEST];
/// A column of four bytes.
const SCORE: Property<()> = Property::new(3);
/// A column of 32 bytes, whose values take two extents a block.
const HASH: Property<()> = Property::new(5);
const NODES: u32 = 160;
/// The node whose heads, one for each of [`MANY`] labels, are kept in a tree of leaves.
const TREED: u32 = 1;
/// How many labels [`TREED`] has edges of, from [`FIRST_MANY`] on.
const MANY: u16 = 1200;
const FIRST_MANY: u16 = 100;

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
    /// An edge of one of the [`MANY`] labels.
    Many(u16, u16),
    RemoveNode(u16),
    ReuseNode(u16),
    Batch(Vec<(u16, u16, u8)>),
    SetValue(u16, u16, u8),
    AddLabel(u16, u8),
    RemoveLabel(u16, u8),
    RemoveBetween(u16, u16, u8),
    Recount,
    /// As many edges as the last says between two nodes, by their value.
    RemoveCarrying(u16, u16, u8, u8),
    /// The graph's memory taken back and opened again on trust.
    Reopen,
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

/// A graph with a hub, small and large buckets, values of three widths, undirected edges, a label
/// past the header's table, node labels, a column, and a node half deleted.
fn build(graph: &mut Graph) {
    graph.add_nodes(NODES).ok();
    let mut low = LowLevelMut::new(graph);
    low.declare_width(WIDE, Width::new(8).unwrap_or(Width::none()))
        .ok();
    low.declare_width(NARROW, Width::new(3).unwrap_or(Width::none()))
        .ok();
    low.declare_column(SCORE, 4).ok();
    low.declare_column(HASH, 32).ok();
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
            low.set_node_value(a, HASH, &[bytes[0]; 32]).ok();
            low.set_node_labels(b, &[NodeLabel::new(1), NodeLabel::new(70)])
                .ok();
        }
    }
    for id in FIRST_MANY..FIRST_MANY + MANY {
        let (a, b) = (NodeId::from(TREED), NodeId::from(u32::from(id) % NODES));
        low.add_edge_with(a, b, EdgeLabel::<()>::new(id), &[]).ok();
    }
    low.begin_delete(NodeId::from(5)).ok();
    // Last, so that what the inputs in `regressions` damage stays where it was.
    low.declare_width(WIDEST, Width::new(32).unwrap_or(Width::none()))
        .ok();
    for i in 0..300_u32 {
        let (a, b) = (NodeId::from(100 + i % 7), NodeId::from(i % NODES));
        low.add_edge_with(a, b, WIDEST, &[i.to_le_bytes(); 8].concat())
            .ok();
    }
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
        if matches!(write, Write::Reopen) {
            match Graph::open(graph.into_memory()) {
                Ok(again) => graph = again,
                Err(_) => return,
            }
        } else {
            apply(&mut graph, write);
        }
    }
    read_all(&graph);
}

/// Every read of every node, and the reads over the whole graph.
fn read_all(graph: &Graph) {
    read_each_node(graph);
    read_first_nodes(graph);
    read_whole(graph);
}

/// The reads of every node the graph counts, which opening bounds by the pages made.
fn read_each_node(graph: &Graph) {
    let low = LowLevel::new(graph);
    let mut labels = Vec::new();
    let mut groups = Vec::new();
    let mut out = [0; 4];
    for n in graph.node_indices() {
        let _ = low.edge_degrees(n);
        let _ = low.node_labels_into(n, &mut labels);
        let _ = low.node_value(n, SCORE, &mut out);
        let _ = low.node_value(n, HASH, &mut [0; 32]);
        for direction in DIRECTIONS {
            low.label_edges(n, direction, &mut groups);
            for group in &groups {
                let _ = group.count();
                group.visit(|_| {});
            }
        }
    }
}

/// Every read of each label's edges, for the first nodes.
fn read_first_nodes(graph: &Graph) {
    let shown = u32::try_from(graph.node_count())
        .unwrap_or(u32::MAX)
        .min(2 * NODES);
    for n in (0..shown).map(NodeId::from) {
        for label in LABELS {
            read_label(graph, n, label);
        }
        for direction in DIRECTIONS {
            for label in graph.edge_labels(n, direction) {
                let _ = graph.degree(n, label, direction);
            }
        }
    }
}

/// Every read of `n`'s edges of `label`.
fn read_label(graph: &Graph, n: NodeId, label: EdgeLabel) {
    let low = LowLevel::new(graph);
    let mut sorted = Vec::new();
    let mut bytes = Vec::new();
    for direction in DIRECTIONS {
        low.visit_values(n, label, direction, |_, _| {});
        low.sorted_neighbors_into(n, label, direction, &mut sorted);
        low.neighbors_in_range_into(
            n,
            label,
            direction,
            NodeId::from(3)..NodeId::from(90),
            &mut sorted,
        );
        let _ = low.edges_between(n, NodeId::from(0), label, direction, &mut bytes);
        let _ = low.visit_range(
            n,
            label,
            direction,
            NodeId::from(20)..,
            Order::Descending,
            |_, _| ControlFlow::<()>::Continue(()),
        );
    }
    low.common_neighbors_into(n, NodeId::from(0), label, Direction::Outgoing, &mut sorted);
    let back = (NodeId::from(0), label, Direction::Incoming);
    low.common_neighbors_along_into((n, label, Direction::Outgoing), back, &mut sorted);
    let _ = graph.contains_edge(n, NodeId::from(0), label);
}

/// The reads over the whole graph.
fn read_whole(graph: &Graph) {
    let low = LowLevel::new(graph);
    let _ = graph.edge_count();
    let _ = graph.live_node_count();
    for label in [1, 70, 9] {
        let _ = graph.nodes_with_label(NodeLabel::new(label)).count();
        let _ = low.visit_nodes_with_label(NodeLabel::new(label), Some(NodeId::from(40)), |_| {
            ControlFlow::<()>::Continue(())
        });
    }
}

const DIRECTIONS: [Direction; 3] = [
    Direction::Outgoing,
    Direction::Incoming,
    Direction::Undirected,
];

/// A value of the width the `l`th label was declared with.
fn value(l: u8) -> &'static [u8] {
    match usize::from(l) % LABELS.len() {
        1 => &[7; 8],
        2 => &[7; 3],
        5 => &[7; 32],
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
        Write::RemoveCarrying(a, b, l, count) => {
            let label = LABELS[usize::from(l) % LABELS.len()];
            let values = vec![value(l); usize::from(count)];
            low.remove_edges_carrying(node(a), node(b), label, &values)
                .ok();
            low.remove_undirected_edges_carrying(node(a), node(b), BOTH, &vec![&[][..]; 2])
                .ok();
        }
        Write::DeleteNode(a) => {
            if low.begin_delete(node(a)).is_ok() {
                low.delete_step(node(a), u32::MAX).ok();
            }
        }
        Write::Score(a, x) => {
            low.set_node_value(node(a), SCORE, &x.to_le_bytes()).ok();
            let [byte, ..] = x.to_le_bytes();
            low.set_node_value(node(a), HASH, &[byte; 32]).ok();
        }
        Write::Label(a, l) => {
            low.set_node_labels(node(a), &[NodeLabel::new(u16::from(l))])
                .ok();
        }
        Write::Nodes(count) => {
            graph.add_nodes(u32::from(count)).ok();
        }
        Write::Many(b, l) => {
            let label = EdgeLabel::<()>::new(FIRST_MANY + l % MANY);
            low.add_edge_with(NodeId::from(TREED), node(b), label, &[])
                .ok();
        }
        Write::RemoveNode(a) => {
            graph.remove_node(node(a)).ok();
        }
        Write::ReuseNode(a) => {
            graph.reuse_node(node(a)).ok();
        }
        Write::Batch(ref edges) => {
            let batch: Vec<Edge<'_>> = edges
                .iter()
                .take(64)
                .map(|&(a, b, l)| {
                    Edge::with(
                        node(a),
                        node(b),
                        LABELS[usize::from(l) % LABELS.len()],
                        value(l),
                    )
                })
                .collect();
            low.add_edges(&batch).ok();
        }
        Write::SetValue(a, b, l) => {
            let label = LABELS[usize::from(l) % LABELS.len()];
            low.set_edge_bytes(node(a), node(b), label, value(l)).ok();
        }
        Write::AddLabel(a, l) => {
            graph
                .add_node_label(node(a), NodeLabel::new(u16::from(l)))
                .ok();
        }
        Write::RemoveLabel(a, l) => {
            graph
                .remove_node_label(node(a), NodeLabel::new(u16::from(l)))
                .ok();
        }
        Write::RemoveBetween(a, b, l) => {
            let label = LABELS[usize::from(l) % LABELS.len()];
            graph.remove_edges_between(node(a), node(b), label);
        }
        Write::Recount => low.recount(),
        Write::Reopen => {}
    }
}

// The graph's own tests against plain models (`crates/lara-graph/tests/models`), taken in as
// they are, with the fuzzer drawing their steps instead of proptest.
#[path = "../../crates/lara-graph/tests/models/draws.rs"]
mod draws;
#[path = "../../crates/lara-graph/tests/models/low_level.rs"]
mod low_level;
#[path = "../../crates/lara-graph/tests/models/model.rs"]
mod model;

/// Bytes a step takes from the input.
const STEP: usize = draws::WORDS;

/// The steps `bytes` make, a step of each [`STEP`] bytes: each byte is the low byte of one of the
/// step's words, so the fuzzer chooses every small choice outright, and the step's bytes seed the
/// words' higher bits, so the large ones still differ from step to step.
fn steps(bytes: &[u8]) -> Vec<draws::Draws> {
    bytes
        .chunks_exact(STEP)
        .map(|chunk| {
            let mut seed = chunk.iter().fold(0u64, |s, &b| s << 8 | u64::from(b));
            let words = core::array::from_fn(|i| {
                seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
                let mut z = seed;
                z = (z ^ z >> 30).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                z = (z ^ z >> 27).wrapping_mul(0x94D0_49BB_1331_11EB);
                let low = chunk.get(i).copied().unwrap_or(0);
                (z ^ z >> 31) << 8 | u64::from(low)
            });
            draws::Draws::from(words)
        })
        .collect()
}

/// The steps the rest of `bytes` makes, run by the model test its first byte names: the graph
/// against its model, the same in a memory that runs out now and then, or the lower layer
/// against its own.
pub fn against_models(bytes: &[u8]) {
    let Some((&which, rest)) = bytes.split_first() else {
        return;
    };
    let steps = steps(rest);
    match which % 3 {
        0 => model::run(&steps),
        1 => model::run_capped(&steps),
        _ => low_level::run(&steps),
    }
}
