//! [`Graph::iter_neighbors`] and [`Graph::iter_edges`] hand out a node's neighbors and edges as
//! [`Graph::neighbors_directed`] and [`Graph::edges_directed`] gather them, in the same order, through every shape a bucket takes as it grows (in the head, an
//! array, a hub of leaves, a hub whose recent edges follow its sorted ones) and from a memory
//! that lends its bytes and one that only copies them out.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use core::ops::ControlFlow;
use lara_graph::low_level::LowLevel;
use lara_graph::memory::{CowMemory, GrowFailed, HeapMemory, Memory, Prefetch};
use lara_graph::{Direction, EdgeLabel, Graph, Neighbors, NodeId, NodeLabel, Property, Value};

const FOLLOWS: EdgeLabel = EdgeLabel::new(0);
const WEIGHS: EdgeLabel<u64> = EdgeLabel::new(1);

/// A memory on the heap that lends nothing, so that every read copies.
#[derive(Default)]
struct Copying(HeapMemory);

impl Memory for Copying {
    fn size(&self) -> u64 {
        self.0.size()
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        self.0.grow(pages)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        self.0.read(offset, buf);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        self.0.write(offset, buf);
    }
}

/// Checks node `v`'s neighbors handed out one at a time and walked whole against those
/// gathered, in every direction.
fn check<M: Memory>(graph: &Graph<M>, v: NodeId) {
    for direction in [Direction::Outgoing, Direction::Incoming] {
        let gathered: Vec<NodeId> = graph
            .neighbors_directed(v, FOLLOWS, direction)
            .into_iter()
            .collect();
        let one_by_one: Vec<NodeId> = graph.iter_neighbors(v, FOLLOWS, direction).collect();
        assert_eq!(one_by_one, gathered);
        let mut walked = Vec::new();
        graph
            .iter_neighbors(v, FOLLOWS, direction)
            .for_each(|n| walked.push(n));
        assert_eq!(walked, gathered);
        let sum: u64 = graph
            .iter_neighbors(v, FOLLOWS, direction)
            .map(|n| u64::try_from(n.index()).unwrap())
            .sum();
        let expected: u64 = gathered
            .iter()
            .map(|n| u64::try_from(n.index()).unwrap())
            .sum();
        assert_eq!(sum, expected);
        let gathered: Vec<(NodeId, u64)> = graph.edges_directed(v, WEIGHS, direction).collect();
        let one_by_one: Vec<(NodeId, u64)> = graph.iter_edges(v, WEIGHS, direction).collect();
        assert_eq!(one_by_one, gathered);
        let mut walked = Vec::new();
        graph
            .iter_edges(v, WEIGHS, direction)
            .for_each(|e| walked.push(e));
        assert_eq!(walked, gathered);
    }
}

/// Checks the neighbors of several nodes read at once, more than one stage of them and some that
/// the graph does not have, against those of each read alone.
fn check_each<M: Memory>(graph: &Graph<M>) {
    let nodes: Vec<NodeId> = (0..40)
        .map(NodeId::new)
        .chain([NodeId::new(u32::MAX - 1), NodeId::new(0)])
        .collect();
    for direction in [Direction::Outgoing, Direction::Incoming] {
        let (mut out, mut ends) = (Neighbors::new(), vec![7]);
        LowLevel::new(graph).neighbors_each(&nodes, FOLLOWS, direction, &mut out, &mut ends);
        let (mut alone, mut lengths) = (Vec::new(), Vec::new());
        for &v in &nodes {
            alone.extend(graph.iter_neighbors(v, FOLLOWS, direction));
            lengths.push(alone.len());
        }
        assert_eq!(out.iter().collect::<Vec<_>>(), alone);
        assert_eq!(ends, lengths);
        check_edges_each(graph, &nodes, WEIGHS, direction);
        check_edges_each(graph, &nodes, FOLLOWS, direction);
    }
}

/// Checks the edges of `nodes` read at once, each with its value, against those of each read alone.
fn check_edges_each<M: Memory, V>(
    graph: &Graph<M>,
    nodes: &[NodeId],
    label: EdgeLabel<V>,
    direction: Direction,
) {
    let graph = LowLevel::new(graph);
    let mut together = Vec::new();
    graph.edges_each(nodes, label, direction, |v, edges| {
        let mut read = Vec::new();
        edges.for_each(|other, value| read.push((other, value.to_vec())));
        together.push((v, read));
    });
    let alone = nodes.iter().map(|&v| {
        let mut read = Vec::new();
        graph.visit_values(v, label, direction, |other, value| {
            read.push((other, value.to_vec()));
        });
        (v, read)
    });
    assert_eq!(together, alone.collect::<Vec<_>>(), "{direction:?}");
}

/// Nodes read at once whose heads lie in their records, in lists that the record hints at whole
/// or in part, or in a tree. Labels 64 apart share a hint.
#[test]
fn many_nodes_of_many_labels() {
    let mut graph = Graph::new();
    graph.add_nodes(1000).unwrap();
    let label = |l: u16| EdgeLabel::<()>::new(if l % 2 == 0 { l } else { l + 63 });
    let labels = [0, 1, 2, 3, 4, 7, 8, 9, 40, 163, 164, 300];
    for (v, &most) in (0u32..).zip(labels.iter().cycle().take(60)) {
        for l in 0..most {
            for e in 0..=(v + u32::from(l)) % 7 * (v % 3) {
                let b = NodeId::new((v + 7 * u32::from(l) + 13 * e) % 1000);
                graph.add_edge(NodeId::new(v), b, label(l)).unwrap();
            }
        }
    }
    let nodes: Vec<NodeId> = (0..70).chain([5000, 9]).map(NodeId::new).collect();
    let (mut out, mut ends) = (Neighbors::new(), Vec::new());
    for l in (0..300).chain([500]) {
        for direction in [Direction::Outgoing, Direction::Incoming] {
            LowLevel::new(&graph).neighbors_each(&nodes, label(l), direction, &mut out, &mut ends);
            let (mut alone, mut lengths) = (Vec::new(), Vec::new());
            for &v in &nodes {
                alone.extend(graph.iter_neighbors(v, label(l), direction));
                lengths.push(alone.len());
            }
            assert_eq!(out.iter().collect::<Vec<_>>(), alone, "{l} {direction:?}");
            assert_eq!(ends, lengths, "{l} {direction:?}");
            check_edges_each(&graph, &nodes, label(l), direction);
        }
    }
}

/// Nodes read at once whose edges carry values of widths that place them within a cache line of
/// their targets or lines away, few enough for the head and too many for one array.
#[test]
fn many_nodes_with_values_of_many_widths() {
    fn weigh<const N: usize>(graph: &mut Graph, l: u16)
    where
        [u8; N]: Value,
    {
        let label = EdgeLabel::<[u8; N]>::new(l);
        for (v, few) in (0u32..).zip([0, 1, 2, 3, 5, 9, 17, 40, 130, 600].iter().cycle().take(50)) {
            for e in 0..*few {
                let value = [u8::try_from((v + e) % 251).unwrap(); N];
                let b = NodeId::new((v + 7 * e) % 1000);
                graph
                    .add_edge_with_value(NodeId::new(v), b, label, value)
                    .unwrap();
            }
        }
        let nodes: Vec<NodeId> = (0..60).chain([5000, 9]).map(NodeId::new).collect();
        for direction in [Direction::Outgoing, Direction::Incoming] {
            check_edges_each(graph, &nodes, label, direction);
        }
    }
    let mut graph = Graph::new();
    graph.add_nodes(1000).unwrap();
    weigh::<1>(&mut graph, 0);
    weigh::<8>(&mut graph, 1);
    weigh::<16>(&mut graph, 2);
    weigh::<32>(&mut graph, 3);
}

/// Grows node 0's edges to `most` in steps, checking it and a target at every size the bucket
/// changes shape near, with targets out of order so that a hub's recent edges follow.
fn grow<M: Memory>(mut graph: Graph<M>, most: u32) {
    graph.add_nodes(most + 1).unwrap();
    let hub = NodeId::new(0);
    let sizes = [0, 1, 4, 5, 6, 20, 64, 511, 512, 513, 1500, 4000, most];
    let mut added = 0;
    for &size in &sizes {
        while added < size {
            let b = NodeId::new(1 + (added * 7919) % most);
            graph.add_edge(hub, b, FOLLOWS).unwrap();
            graph
                .add_edge_with_value(hub, b, WEIGHS, u64::from(added) * 3 + 1)
                .unwrap();
            added += 1;
        }
        check(&graph, hub);
        check(&graph, NodeId::new(1));
        check_each(&graph);
    }
    assert_eq!(
        graph
            .iter_neighbors(hub, FOLLOWS, Direction::Outgoing)
            .count(),
        usize::try_from(added).unwrap()
    );
    assert_eq!(
        graph
            .iter_neighbors(
                NodeId::new(most),
                EdgeLabel::<()>::new(9),
                Direction::Outgoing
            )
            .next(),
        None
    );
}

#[test]
fn a_lent_memory_hands_out_what_is_gathered() {
    grow(Graph::new(), 9000);
}

#[test]
fn a_copying_memory_hands_out_what_is_gathered() {
    grow(Graph::new_in(Copying::default()).unwrap(), 9000);
}

/// The readers name themselves when debugged, and show nothing of the bytes they hold.
#[test]
fn the_readers_name_themselves_when_debugged() {
    let mut graph = Graph::new();
    graph.add_nodes(2).unwrap();
    let (a, b) = (NodeId::new(0), NodeId::new(1));
    graph.add_edge(a, b, FOLLOWS).unwrap();
    graph.add_edge_with_value(a, b, WEIGHS, 7).unwrap();
    let neighbors = format!(
        "{:?}",
        graph.iter_neighbors(a, FOLLOWS, Direction::Outgoing)
    );
    assert_eq!(neighbors, "Adjacent { .. }");
    let edges = format!("{:?}", graph.iter_edges(a, WEIGHS, Direction::Outgoing));
    assert_eq!(edges, "Edges { .. }");
}

/// A graph opened on bytes it borrows reads as the graph they were saved from, takes writes,
/// and leaves the bytes as they were.
#[test]
fn a_graph_on_borrowed_bytes_reads_and_writes_without_changing_them() {
    let mut graph = Graph::new();
    graph.add_nodes(3000).unwrap();
    let hub = NodeId::new(0);
    for i in 1..3000 {
        graph.add_edge(hub, NodeId::new(i), FOLLOWS).unwrap();
        graph
            .add_edge_with_value(hub, NodeId::new(i), WEIGHS, u64::from(i))
            .unwrap();
    }
    let bytes = graph.into_memory().into_bytes();
    let kept = bytes.clone();
    let mut opened = Graph::open_checked(CowMemory::new(&bytes[..]).unwrap()).unwrap();
    check(&opened, hub);
    check(&opened, NodeId::new(7));
    opened
        .add_edge(NodeId::new(5), NodeId::new(6), FOLLOWS)
        .unwrap();
    opened.remove_node(NodeId::new(9)).unwrap();
    check(&opened, hub);
    check(&opened, NodeId::new(5));
    assert_eq!(
        opened
            .iter_neighbors(NodeId::new(5), FOLLOWS, Direction::Outgoing)
            .collect::<Vec<_>>(),
        [NodeId::new(6)]
    );
    assert!(opened.into_memory().copied_pages() > 0);
    assert!(bytes == kept);
}

/// The values handed out as bytes are those the typed read decodes, one at a time and all at
/// once, on a memory that lends and on one that copies.
#[test]
fn values_as_bytes_are_the_values_read() {
    fn values<M: Memory>(mut graph: Graph<M>) {
        graph.add_nodes(3000).unwrap();
        let hub = NodeId::new(0);
        for i in 1..3000 {
            let b = NodeId::new(1 + (i * 7919) % 2999);
            graph
                .add_edge_with_value(hub, b, WEIGHS, u64::from(i) * 5)
                .unwrap();
        }
        let low = LowLevel::new(&graph);
        for v in [hub, NodeId::new(1), NodeId::new(2999)] {
            for direction in [Direction::Outgoing, Direction::Incoming] {
                let typed: Vec<(NodeId, u64)> =
                    graph.edges_directed(v, WEIGHS, direction).collect();
                let decode =
                    |n: NodeId, bytes: &[u8]| (n, u64::from_le_bytes(bytes.try_into().unwrap()));
                let mut one_by_one = Vec::new();
                let mut values = low.iter_values(v, WEIGHS, direction);
                while let Some((n, bytes)) = values.next_edge() {
                    one_by_one.push(decode(n, bytes));
                }
                assert_eq!(one_by_one, typed);
                let mut walked = Vec::new();
                low.iter_values(v, WEIGHS, direction)
                    .for_each(|n, bytes| walked.push(decode(n, bytes)));
                assert_eq!(walked, typed);
                let mut visited = Vec::new();
                low.visit_values(v, WEIGHS, direction, |n, bytes| {
                    visited.push(decode(n, bytes));
                });
                assert_eq!(visited, typed);
                assert_eq!(format!("{values:?}"), "ValueBytes { .. }");
            }
        }
    }
    values(Graph::new());
    values(Graph::new_in(Copying::default()).unwrap());
}

/// The nodes of a label and the values of a property read as they were written, dense and
/// sparse, on a memory that lends and on one that copies.
#[test]
fn labels_and_property_values_are_read_as_written() {
    const MANY: NodeLabel = NodeLabel::new(0);
    const FEW: NodeLabel = NodeLabel::new(1);
    const SCORE: Property<u32> = Property::new(0);
    fn read<M: Memory>(mut graph: Graph<M>) {
        let nodes = 20_000_u32;
        graph.add_nodes(nodes).unwrap();
        let many: Vec<NodeId> = (0..nodes).filter(|n| n % 3 == 0).map(NodeId::new).collect();
        let few: Vec<NodeId> = (0..nodes)
            .filter(|n| n % 997 == 5)
            .map(NodeId::new)
            .collect();
        let scored: Vec<(NodeId, u32)> = (0..nodes)
            .filter(|n| n % 5 != 1)
            .map(|n| (NodeId::new(n), n.wrapping_mul(2_654_435_761) % 1000))
            .collect();
        for &v in &many {
            graph.add_node_label(v, MANY).unwrap();
        }
        for &v in &few {
            graph.add_node_label(v, FEW).unwrap();
        }
        for &(v, score) in &scored {
            graph.set_property(v, SCORE, score).unwrap();
        }
        assert_eq!(graph.nodes_with_label(MANY).collect::<Vec<_>>(), many);
        assert_eq!(graph.nodes_with_label(FEW).collect::<Vec<_>>(), few);
        let middle: Vec<(NodeId, u32)> = scored
            .iter()
            .copied()
            .filter(|&(_, s)| (200..=600).contains(&s))
            .collect();
        assert_eq!(
            graph.nodes_in_range(SCORE, 200..=600).collect::<Vec<_>>(),
            middle
        );
        let mut visited = Vec::new();
        let low = LowLevel::new(&graph);
        let stopped = low
            .visit_node_values(SCORE, None, |v, bytes| {
                visited.push((v, bytes.to_vec()));
                ControlFlow::<()>::Continue(())
            })
            .unwrap();
        assert_eq!(stopped, None);
        assert_eq!(visited.len(), scored.len());
        assert!(visited.iter().zip(&scored).all(|((v, _), (w, _))| v == w));
    }
    read(Graph::new());
    read(Graph::new_in(Copying::default()).unwrap());
}

/// A memory on the heap that moves nothing itself, but hints: what a hint answers sets how a hub
/// is laid out.
#[derive(Default)]
struct Hinting(HeapMemory);

impl Memory for Hinting {
    fn size(&self) -> u64 {
        self.0.size()
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        self.0.grow(pages)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        self.0.read(offset, buf);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        self.0.write(offset, buf);
    }

    fn prefetch(&self, offset: u64) -> Prefetch {
        self.0.prefetch(offset)
    }
}

/// Edges added and removed one at a time leave the same bytes in a memory that copies them where
/// they lie and in one that has them read and written, whichever tier they are in.
#[test]
fn a_memory_that_moves_bytes_itself_holds_the_same() {
    fn churned<M: Memory>(mut graph: Graph<M>) -> M {
        graph.add_nodes(70_000).unwrap();
        let mut draw = 7_u32;
        let mut roll = |below: u32| {
            draw = draw.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            (draw >> 8) % below
        };
        let mut held = Vec::new();
        for step in 0..30_000_u32 {
            // Up to a few hundred edges a node, then down again.
            let adds = if step < 20_000 { 8 } else { 2 };
            if held.is_empty() || roll(10) < adds {
                let a = NodeId::new(roll(40) * roll(3));
                let b = NodeId::new(roll(400) * (1 + roll(170)));
                graph.add_edge(a, b, FOLLOWS).unwrap();
                graph
                    .add_edge_with_value(b, a, WEIGHS, u64::from(step))
                    .unwrap();
                held.push((a, b));
            } else {
                let at = roll(u32::try_from(held.len()).unwrap());
                let (a, b) = held.swap_remove(usize::try_from(at).unwrap());
                assert!(graph.remove_edge(a, b, FOLLOWS));
                assert!(graph.remove_edge(b, a, WEIGHS));
            }
        }
        graph.into_memory()
    }
    let moved = churned(Graph::new());
    let copied = churned(Graph::new_in(Hinting::default()).unwrap());
    assert!(moved == copied.0, "the two memories hold different bytes");
}
