//! A write of a value that fails changes nothing: the width of an edge label or a property,
//! declared by the first value written under it, is not left declared by a value that was not
//! written.

use lara_graph::low_level::{LowLevel, LowLevelMut, Width};
use lara_graph::memory::Memory;
use lara_graph::{EdgeLabel, Error, Graph, NodeId, Property};

const SCORE: EdgeLabel<u64> = EdgeLabel::new(3);
const SCORE_AS_U32: EdgeLabel<u32> = EdgeLabel::new(3);
/// A label past the header's table, whose byte lies on a page of its own.
const FAR: EdgeLabel<u64> = EdgeLabel::new(40_000);

fn undeclared(graph: &Graph, label: EdgeLabel<u64>) -> bool {
    LowLevel::new(graph).width(label) == Width::none()
}

#[test]
fn adding_to_an_unknown_node_declares_nothing() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let missing = NodeId::new(9);
    for label in [SCORE, FAR] {
        assert_eq!(
            graph.add_edge_with_value(a, missing, label, 1),
            Err(Error::UnknownNode)
        );
        assert_eq!(
            graph.add_undirected_edge_with_value(missing, a, label, 1),
            Err(Error::UnknownNode)
        );
        assert!(undeclared(&graph, label));
    }
    // The label is free to take another width.
    let b = graph.add_node().unwrap();
    graph.add_edge_with_value(a, b, SCORE_AS_U32, 7).unwrap();
    assert_eq!(graph.edge_value(a, b, SCORE_AS_U32).unwrap(), Some(7));
}

#[test]
fn adding_to_a_deleted_node_declares_nothing() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    graph.remove_node(b).unwrap();
    assert_eq!(
        graph.add_edge_with_value(a, b, SCORE, 1),
        Err(Error::Deleted)
    );
    assert!(undeclared(&graph, SCORE));
}

#[test]
fn setting_the_value_of_no_edge_declares_nothing() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    assert_eq!(graph.set_edge_value(a, b, SCORE, 1), Ok(false));
    assert_eq!(graph.set_undirected_edge_value(a, b, SCORE, 1), Ok(false));
    assert!(undeclared(&graph, SCORE));
    assert_eq!(graph.set_edge_value(a, NodeId::new(9), SCORE, 1), Ok(false));
    assert!(undeclared(&graph, SCORE));
}

#[test]
fn a_value_written_keeps_the_width() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    graph.add_edge_with_value(a, b, SCORE, 5).unwrap();
    assert!(!undeclared(&graph, SCORE));
    assert_eq!(
        graph.add_edge_with_value(a, NodeId::new(9), SCORE, 1),
        Err(Error::UnknownNode)
    );
    assert_eq!(graph.set_edge_value(a, b, SCORE, 6), Ok(true));
    assert_eq!(graph.edge_value(a, b, SCORE).unwrap(), Some(6));
    assert_eq!(
        graph.add_edge_with_value(a, b, SCORE_AS_U32, 1),
        Err(Error::WrongWidth)
    );
}

/// The pages the store has made: the header's count (bytes 8 to 16).
fn minted(graph: &Graph) -> u64 {
    let memory = graph.clone().into_memory();
    let mut bytes = [0; 8];
    memory.read(8, &mut bytes);
    u64::from_le_bytes(bytes)
}

#[test]
fn a_failed_first_value_of_a_far_label_takes_no_page() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    let gone = graph.add_node().unwrap();
    graph.remove_node(gone).unwrap();
    let pages = minted(&graph);
    assert_eq!(graph.set_edge_value(a, b, FAR, 1), Ok(false));
    assert_eq!(graph.set_undirected_edge_value(a, b, FAR, 1), Ok(false));
    assert_eq!(
        graph.add_edge_with_value(a, NodeId::new(9), FAR, 1),
        Err(Error::UnknownNode)
    );
    assert_eq!(
        graph.add_undirected_edge_with_value(gone, a, FAR, 1),
        Err(Error::Deleted)
    );
    assert_eq!(minted(&graph), pages);
    assert!(undeclared(&graph, FAR));
    // A first value that lands takes the label's page.
    graph.add_edge_with_value(a, b, FAR, 1).unwrap();
    assert!(minted(&graph) > pages);
    assert_eq!(graph.edge_value(a, b, FAR).unwrap(), Some(1));
}

#[test]
fn a_first_value_is_refused_as_an_edge_without_one_is() {
    let mut graph = Graph::new();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    let c = graph.add_node().unwrap();
    LowLevelMut::new(&mut graph).begin_delete(c).unwrap();
    assert_eq!(
        graph.add_edge_with_value(a, c, SCORE, 1),
        Err(Error::Deleting)
    );
    assert_eq!(
        graph.add_edge_with_value(c, NodeId::new(9), SCORE, 1),
        Err(Error::UnknownNode)
    );
    graph.add_edge(a, b, EdgeLabel::new(3)).unwrap();
    assert_eq!(graph.set_edge_value(a, b, SCORE, 1), Err(Error::LabelInUse));
    assert!(undeclared(&graph, SCORE));
}

/// A memory on the heap that refuses to grow past a cap the test sets.
struct Capped {
    inner: lara_graph::memory::HeapMemory,
    cap: u64,
}

impl Memory for Capped {
    fn size(&self) -> u64 {
        self.inner.size()
    }

    fn grow(&mut self, pages: u64) -> Result<u64, lara_graph::memory::GrowFailed> {
        if self.inner.size() + pages > self.cap {
            return Err(lara_graph::memory::GrowFailed::new(
                self.inner.size(),
                pages,
            ));
        }
        self.inner.grow(pages)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        self.inner.read(offset, buf);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        self.inner.write(offset, buf);
    }
}

/// A value of no bytes, of a kind of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Mark;

impl lara_graph::Value for Mark {
    type Bytes = [u8; 0];

    fn to_bytes(&self) -> Self::Bytes {
        []
    }

    fn from_bytes(_: &Self::Bytes) -> Self {
        Self
    }
}

const MARKED: EdgeLabel<Mark> = EdgeLabel::new(5);
const MARKED_AS_U64: EdgeLabel<u64> = EdgeLabel::new(5);

/// A label of a kind of its own and no width keeps both when its first value finds no memory.
#[test]
fn a_first_value_that_finds_no_memory_leaves_the_label_as_it_was() {
    use lara_graph::ValueKind;
    let mut graph = Graph::new_in(Capped {
        inner: lara_graph::memory::HeapMemory::default(),
        cap: u64::MAX,
    })
    .unwrap();
    graph.declare_label(MARKED).unwrap();
    let a = graph.add_node().unwrap();
    let b = graph.add_node().unwrap();
    let kind = |graph: &Graph<Capped>| LowLevel::new(graph).kind(MARKED);
    let width = |graph: &Graph<Capped>| LowLevel::new(graph).width(MARKED);
    assert_eq!(kind(&graph), ValueKind::Custom);
    // Fill the memory: the next edge needs pages it cannot have.
    let mut memory = graph.into_memory();
    memory.cap = memory.size();
    let mut graph = Graph::open(memory).unwrap();
    let failed = graph.add_edge_with_value(a, b, MARKED_AS_U64, 7);
    assert!(matches!(failed, Err(Error::OutOfMemory(_))), "{failed:?}");
    assert_eq!(kind(&graph), ValueKind::Custom);
    assert_eq!(width(&graph), Width::none());
}

const LEVEL: Property<u32> = Property::new(4);
const LEVEL_AS_U64: Property<u64> = Property::new(4);

/// A first value refused for a deleted node leaves the property free for values of any type.
#[test]
fn a_first_property_of_a_deleted_node_declares_nothing() {
    let mut graph = Graph::new();
    let gone = graph.add_node().unwrap();
    let kept = graph.add_node().unwrap();
    graph.remove_node(gone).unwrap();
    assert_eq!(graph.set_property(gone, LEVEL, 1), Err(Error::Deleted));
    graph.set_property(kept, LEVEL_AS_U64, 2).unwrap();
    assert_eq!(graph.property(kept, LEVEL_AS_U64), Ok(Some(2)));
    assert_eq!(graph.property(kept, LEVEL), Err(Error::WrongWidth));
}

/// A first value that finds no memory leaves the property free for values of any type.
#[test]
fn a_first_property_that_finds_no_memory_declares_nothing() {
    let mut graph = Graph::new_in(Capped {
        inner: lara_graph::memory::HeapMemory::default(),
        cap: u64::MAX,
    })
    .unwrap();
    let v = graph.add_node().unwrap();
    let mut memory = graph.into_memory();
    memory.cap = memory.size();
    let mut graph = Graph::open(memory).unwrap();
    // Declare properties far apart until one finds no pages for its column.
    let refused = (0..=u16::MAX).step_by(256).find_map(|column| {
        let property = Property::<u32>::new(column);
        match graph.set_property(v, property, 1) {
            Ok(()) => None,
            Err(error) => Some((column, error)),
        }
    });
    let Some((column, error)) = refused else {
        panic!("the memory never ran out");
    };
    assert!(matches!(error, Error::OutOfMemory(_)), "{error:?}");
    let mut memory = graph.into_memory();
    memory.cap = u64::MAX;
    let mut graph = Graph::open(memory).unwrap();
    let wider = Property::<u64>::new(column);
    graph.set_property(v, wider, 2).unwrap();
    assert_eq!(graph.property(v, wider), Ok(Some(2)));
}
