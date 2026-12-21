//! A graph on the heap copied with `Clone`.
#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test stops at the first thing it did not expect"
)]

use lara_graph::low_level::{LowLevel, LowLevelMut, NodeState};
use lara_graph::{EdgeLabel, Graph, NodeId, NodeLabel, Property};

const KNOWS: EdgeLabel = EdgeLabel::new(0);
const ROAD: EdgeLabel<u32> = EdgeLabel::new(1);
const AGE: Property<u32> = Property::new(0);
const PERSON: NodeLabel = NodeLabel::new(0);

/// A graph of six nodes with plain and valued edges, an undirected edge, node labels and
/// properties, one edge removed and one node deleted.
fn sample() -> (Graph, Vec<NodeId>) {
    let mut graph = Graph::new();
    let nodes: Vec<NodeId> = (0..6).map(|_| graph.add_node().unwrap()).collect();
    graph.add_edge(nodes[0], nodes[1], KNOWS).unwrap();
    graph.add_edge(nodes[0], nodes[2], KNOWS).unwrap();
    graph.add_edge(nodes[1], nodes[2], KNOWS).unwrap();
    graph
        .add_undirected_edge(nodes[2], nodes[3], KNOWS)
        .unwrap();
    graph
        .add_edge_with_value(nodes[3], nodes[4], ROAD, 120)
        .unwrap();
    graph
        .add_edge_with_value(nodes[4], nodes[0], ROAD, 75)
        .unwrap();
    graph.add_edge(nodes[5], nodes[0], KNOWS).unwrap();
    assert!(graph.remove_edge(nodes[0], nodes[2], KNOWS));
    graph.remove_node(nodes[5]).unwrap();
    for (i, &v) in nodes[..4].iter().enumerate() {
        graph.add_node_label(v, PERSON).unwrap();
        graph
            .set_property(v, AGE, 20 + u32::try_from(i).unwrap())
            .unwrap();
    }
    (graph, nodes)
}

/// What a caller reads of `graph`.
fn seen(graph: &Graph, nodes: &[NodeId]) -> Vec<String> {
    let mut out = vec![
        format!(
            "{} nodes, {} live, {} edges",
            graph.node_count(),
            graph.live_node_count(),
            graph.edge_count()
        ),
        format!("{:?}", graph.nodes_with_label(PERSON).collect::<Vec<_>>()),
        format!(
            "{:?}",
            graph.nodes_in_range(AGE, 21..=22).collect::<Vec<_>>()
        ),
    ];
    for &v in nodes {
        out.push(format!(
            "{v:?}: {:?} {:?} {:?} {:?} {:?} {:?}",
            LowLevel::new(graph).node_state(v),
            graph.neighbors(v, KNOWS).into_iter().collect::<Vec<_>>(),
            graph.neighbors(v, ROAD).into_iter().collect::<Vec<_>>(),
            nodes
                .iter()
                .map(|&w| graph.edge_value(v, w, ROAD))
                .collect::<Vec<_>>(),
            graph.node_labels(v),
            graph.property(v, AGE),
        ));
    }
    out
}

#[test]
fn a_copy_reads_as_the_graph_does() {
    let (graph, nodes) = sample();
    let copy = graph.clone();
    assert_eq!(seen(&copy, &nodes), seen(&graph, &nodes));
    assert_eq!(
        LowLevel::new(&copy).node_state(nodes[5]),
        Ok(NodeState::Deleted)
    );
}

#[test]
fn changing_a_copy_leaves_the_graph_as_it_was() {
    let (mut graph, nodes) = sample();
    let before = seen(&graph, &nodes);
    let mut copy = graph.clone();
    copy.add_edge(nodes[3], nodes[0], KNOWS).unwrap();
    copy.set_edge_value(nodes[3], nodes[4], ROAD, 1).unwrap();
    copy.set_property(nodes[0], AGE, 99).unwrap();
    copy.remove_node(nodes[1]).unwrap();
    copy.add_node().unwrap();
    assert_eq!(seen(&graph, &nodes), before);
    assert_ne!(seen(&copy, &nodes), before);

    graph.remove_node(nodes[2]).unwrap();
    assert!(copy.contains_edge(nodes[3], nodes[0], KNOWS));
    assert_eq!(copy.property(nodes[2], AGE), Ok(Some(22)));
}

#[test]
fn a_copy_keeps_the_count_whether_or_not_it_was_synced() {
    let (mut graph, nodes) = sample();
    let unsynced = graph.clone();
    LowLevelMut::new(&mut graph).sync();
    let synced = graph.clone();
    for copy in [&unsynced, &synced] {
        assert_eq!(copy.edge_count(), graph.edge_count());
        assert_eq!(seen(copy, &nodes), seen(&graph, &nodes));
    }
    let mut recounted = unsynced.clone();
    LowLevelMut::new(&mut recounted).recount();
    assert_eq!(recounted.edge_count(), graph.edge_count());
}

#[test]
fn a_copy_of_a_node_being_deleted_finishes_deleting_it() {
    let (mut graph, nodes) = sample();
    LowLevelMut::new(&mut graph).begin_delete(nodes[0]).unwrap();
    let mut copy = graph.clone();
    assert_eq!(
        LowLevel::new(&copy).node_state(nodes[0]),
        Ok(NodeState::Deleting)
    );
    copy.remove_node(nodes[0]).unwrap();
    assert_eq!(
        LowLevel::new(&copy).node_state(nodes[0]),
        Ok(NodeState::Deleted)
    );
    assert_eq!(
        LowLevel::new(&graph).node_state(nodes[0]),
        Ok(NodeState::Deleting)
    );
    graph.remove_node(nodes[0]).unwrap();
    assert_eq!(seen(&copy, &nodes), seen(&graph, &nodes));
}

#[test]
fn a_copy_gives_back_a_memory_that_opens_as_the_graph() {
    let (graph, nodes) = sample();
    let reopened = Graph::open(graph.clone().into_memory()).unwrap();
    assert_eq!(seen(&reopened, &nodes), seen(&graph, &nodes));
    assert_eq!(reopened.edge_count(), graph.edge_count());
}

#[test]
fn an_empty_graph_copies() {
    let graph = Graph::new();
    let copy = graph.clone();
    assert_eq!((copy.node_count(), copy.edge_count()), (0, 0));
}

/// A memory of the caller's own that copies by `Clone`: here, a heap memory behind a wrapper.
#[derive(Clone, Default)]
struct Wrapped(lara_graph::memory::HeapMemory);

impl lara_graph::memory::Memory for Wrapped {
    fn size(&self) -> u64 {
        self.0.size()
    }

    fn grow(&mut self, pages: u64) -> Result<u64, lara_graph::memory::GrowFailed> {
        self.0.grow(pages)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        self.0.read(offset, buf);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        self.0.write(offset, buf);
    }
}

#[test]
fn a_graph_on_any_memory_that_copies_copies() {
    let mut graph = Graph::init(Wrapped::default()).unwrap();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    graph.add_edge(a, b, KNOWS).unwrap();
    let mut copy = graph.clone();
    copy.add_edge(b, a, KNOWS).unwrap();
    assert_eq!((graph.edge_count(), copy.edge_count()), (1, 2));
    assert_eq!(
        copy.neighbors(b, KNOWS).into_iter().collect::<Vec<_>>(),
        [a]
    );
    assert!(graph.neighbors(b, KNOWS).is_empty());
}
