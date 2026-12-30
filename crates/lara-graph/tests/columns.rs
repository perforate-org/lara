//! Node columns against a model: a map from (column, node) to value.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

extern crate alloc;

use alloc::collections::BTreeMap;
use core::ops::ControlFlow;
use lara_graph::low_level::{LowLevel, LowLevelMut};
use lara_graph::memory::HeapMemory;
use lara_graph::{Error, Graph, NodeId, Property};

/// Property `c`, read and written as bytes.
const fn bytes_of(c: u16) -> Property<()> {
    Property::new(c)
}

/// A small deterministic generator (xorshift).
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// The widths of the columns the test declares, by column number.
const WIDTHS: [u8; 7] = [1, 3, 8, 8, 16, 17, 32];

type Model = BTreeMap<(u16, u32), Vec<u8>>;

/// Every value of `column` the graph visits, after `after`.
fn visited(graph: &Graph, column: u16, after: Option<NodeId>) -> Vec<(u32, Vec<u8>)> {
    let mut seen = Vec::new();
    LowLevel::new(graph)
        .visit_node_values(bytes_of(column), after, |n, value| {
            seen.push((u32::try_from(n.index()).unwrap(), value.to_vec()));
            ControlFlow::<()>::Continue(())
        })
        .unwrap();
    seen
}

/// The values of `column` from `low` to `high` the graph visits.
fn visited_in(graph: &Graph, column: u16, (low, high): (&[u8], &[u8])) -> Vec<(u32, Vec<u8>)> {
    let mut seen = Vec::new();
    LowLevel::new(graph)
        .visit_node_values_in(bytes_of(column), None, (low, high), |n, value| {
            seen.push((u32::try_from(n.index()).unwrap(), value.to_vec()));
            ControlFlow::<()>::Continue(())
        })
        .unwrap();
    seen
}

/// The graph's range scans of `column` keep what the model's values from `low` to `high` are.
fn check_range(graph: &Graph, model: &Model, column: u16, (low, high): (&[u8], &[u8])) {
    let expected: Vec<_> = model
        .iter()
        .filter(|((m, _), v)| *m == column && low <= v.as_slice() && v.as_slice() <= high)
        .map(|((_, n), v)| (*n, v.clone()))
        .collect();
    assert_eq!(visited_in(graph, column, (low, high)), expected);
}

/// The graph holds what the model holds.
fn check(graph: &Graph, model: &Model, nodes: u32) {
    for (c, width) in (0..).zip(WIDTHS) {
        let expected: Vec<_> = model
            .iter()
            .filter(|((m, _), _)| *m == c)
            .map(|((_, n), v)| (*n, v.clone()))
            .collect();
        assert_eq!(visited(graph, c, None), expected);
        if let Some((n, _)) = expected.get(expected.len() / 2) {
            let after: Vec<_> = expected.iter().filter(|(m, _)| m > n).cloned().collect();
            assert_eq!(visited(graph, c, Some(NodeId::new(*n))), after);
        }
        let (zeros, ones) = (vec![0; usize::from(width)], vec![0xFF; usize::from(width)]);
        check_range(graph, model, c, (&zeros, &ones));
        if let (Some((_, a)), Some((_, b))) = (
            expected.get(expected.len() / 3),
            expected.get(expected.len() / 2),
        ) {
            check_range(graph, model, c, (a.min(b), a.max(b)));
        }
        for n in (0..nodes).step_by(37) {
            let mut out = vec![0xAA; usize::from(width)];
            let had = LowLevel::new(graph)
                .node_value(NodeId::new(n), bytes_of(c), &mut out)
                .unwrap();
            match model.get(&(c, n)) {
                Some(v) => assert!(had && out == *v),
                None => assert!(!had && out.iter().all(|b| *b == 0xAA)),
            }
        }
    }
}

#[test]
fn columns_agree_with_a_model() {
    for seed in 1..6 {
        let mut rng = Rng(seed);
        let mut graph = Graph::new();
        let nodes = 3000;
        for _ in 0..nodes {
            graph.add_node().unwrap();
        }
        for (c, width) in (0..).zip(WIDTHS) {
            LowLevelMut::new(&mut graph)
                .declare_column(bytes_of(c), width)
                .unwrap();
        }
        let mut model = Model::new();
        for step in 0..7000 {
            let c = u16::try_from(rng.below(7)).unwrap();
            let width = WIDTHS[usize::from(c)];
            // Runs of nearby nodes, so that blocks fill and empty.
            let n = u32::try_from(rng.below(u64::from(nodes))).unwrap() / 7 * 7;
            if rng.below(3) == 0 {
                let had = LowLevelMut::new(&mut graph)
                    .clear_node_value(NodeId::new(n), bytes_of(c))
                    .unwrap();
                assert_eq!(had, model.remove(&(c, n)).is_some());
            } else {
                let value: Vec<u8> = (0..width)
                    .map(|_| u8::try_from(rng.below(256)).unwrap())
                    .collect();
                LowLevelMut::new(&mut graph)
                    .set_node_value(NodeId::new(n), bytes_of(c), &value)
                    .unwrap();
                model.insert((c, n), value);
            }
            if step % 875 == 0 {
                check(&graph, &model, nodes);
            }
        }
        check(&graph, &model, nodes);
        let graph: Graph = Graph::open(graph.into_memory()).unwrap();
        check(&graph, &model, nodes);
    }
}

/// Values that rise with the node give each block narrow bounds: a range scan passes over the
/// blocks outside it, takes those within it whole and compares the values of those across its
/// ends, and bounds left wide by values taken away still keep what is there.
#[test]
fn range_scans_pass_over_blocks_by_their_bounds() {
    let mut graph = Graph::new();
    let nodes = 2000_u32;
    for _ in 0..nodes {
        graph.add_node().unwrap();
    }
    let column = 2;
    LowLevelMut::new(&mut graph)
        .declare_column(bytes_of(column), 8)
        .unwrap();
    let mut model = Model::new();
    for n in 0..nodes {
        let value = (u64::from(n) * 3).to_be_bytes().to_vec();
        LowLevelMut::new(&mut graph)
            .set_node_value(NodeId::new(n), bytes_of(column), &value)
            .unwrap();
        model.insert((column, n), value);
    }
    let bound = |n: u64| n.to_be_bytes();
    for (low, high) in [(0, 0), (300, 1500), (767, 769), (5000, 9000), (0, u64::MAX)] {
        check_range(&graph, &model, column, (&bound(low), &bound(high)));
    }
    for n in (0..nodes).step_by(3) {
        assert!(
            LowLevelMut::new(&mut graph)
                .clear_node_value(NodeId::new(n), bytes_of(column))
                .unwrap()
        );
        model.remove(&(column, n));
    }
    let value = bound(7);
    LowLevelMut::new(&mut graph)
        .set_node_value(NodeId::new(1999), bytes_of(column), &value)
        .unwrap();
    model.insert((column, 1999), value.to_vec());
    for (low, high) in [(0, 10), (300, 1500), (767, 769), (5000, 9000)] {
        check_range(&graph, &model, column, (&bound(low), &bound(high)));
    }
}

/// A graph whose property holds a value of its own for each of 300 nodes, in both halves of a
/// block and in a second one, saved, and where a value starts there.
fn saved_with_values<const N: usize>(at: u32) -> (Vec<u8>, usize)
where
    [u8; N]: Default,
{
    let mut graph = Graph::new();
    graph.add_nodes(300).unwrap();
    let property = Property::<[u8; N]>::new(1);
    let value = |v: u32| {
        let mut bytes = [0x5A; N];
        bytes[..4].copy_from_slice(&(v + 1).to_be_bytes());
        bytes
    };
    for v in graph.node_indices().collect::<Vec<_>>() {
        graph
            .set_property(v, property, value(v.index().try_into().unwrap()))
            .unwrap();
    }
    let bytes = graph.into_memory().into_bytes();
    // The value itself, past the head's bounds where it is one of them.
    let found = bytes.windows(N).rposition(|w| w == value(at)).unwrap();
    (bytes, found)
}

/// Opening checked refuses a value past the bounds its block's head keeps, wherever in the
/// block it is, and takes the graph as it was saved.
fn refuses_values_past_their_bounds<const N: usize>()
where
    [u8; N]: Default,
{
    for at in [100, 127, 128, 200, 280] {
        let (mut bytes, found) = saved_with_values::<N>(at);
        let whole = Graph::open_checked(HeapMemory::from_bytes(bytes.clone()).unwrap()).unwrap();
        assert_eq!(
            whole
                .nodes_in_range(Property::<[u8; N]>::new(1), ..)
                .count(),
            300
        );
        let value = |bytes: &mut Vec<u8>, head: [u8; 4]| {
            let place = bytes.get_mut(found..found + 4).unwrap();
            place.copy_from_slice(&head);
        };
        value(&mut bytes, [0xFF; 4]);
        assert!(Graph::open_checked(HeapMemory::from_bytes(bytes.clone()).unwrap()).is_err());
        value(&mut bytes, [0; 4]);
        assert!(Graph::open_checked(HeapMemory::from_bytes(bytes).unwrap()).is_err());
    }
}

#[test]
fn opening_checked_refuses_values_past_their_bounds() {
    refuses_values_past_their_bounds::<8>();
    refuses_values_past_their_bounds::<16>();
    refuses_values_past_their_bounds::<17>();
    refuses_values_past_their_bounds::<32>();
}

/// A block whose last value goes gives its extents back: writing and taking away the same values
/// again takes no more memory.
#[test]
fn a_block_of_wide_values_gives_its_room_back() {
    let property = Property::<[u8; 32]>::new(0);
    let mut graph = Graph::new();
    graph.add_nodes(2000).unwrap();
    let nodes: Vec<_> = graph.node_indices().collect();
    let mut sizes = Vec::new();
    for _ in 0..4 {
        for &v in &nodes {
            graph.set_property(v, property, [7; 32]).unwrap();
        }
        for &v in &nodes {
            assert_eq!(graph.remove_property(v, property), Ok(Some([7; 32])));
        }
        sizes.push(graph.clone().into_memory().into_bytes().len());
    }
    assert!(sizes.iter().all(|size| *size == sizes[0]), "{sizes:?}");
}

#[test]
fn columns_refuse_what_they_do_not_hold() {
    let mut graph = Graph::new();
    let v = graph.add_node().unwrap();
    let c = bytes_of(9);
    assert_eq!(
        LowLevelMut::new(&mut graph).set_node_value(v, c, &[1]),
        Err(Error::UndeclaredColumn)
    );
    assert_eq!(
        LowLevelMut::new(&mut graph).declare_column(c, 0),
        Err(Error::WrongWidth)
    );
    assert_eq!(
        LowLevelMut::new(&mut graph).declare_column(c, 33),
        Err(Error::WrongWidth)
    );
    LowLevelMut::new(&mut graph).declare_column(c, 2).unwrap();
    LowLevelMut::new(&mut graph).declare_column(c, 2).unwrap();
    assert_eq!(
        LowLevelMut::new(&mut graph).declare_column(c, 4),
        Err(Error::ColumnWidthConflict)
    );
    assert_eq!(LowLevel::new(&graph).column_width(c), Some(2));
    // The widest width a column takes (32, one past it is refused above) is one it takes.
    let widest = bytes_of(40);
    LowLevelMut::new(&mut graph)
        .declare_column(widest, 32)
        .unwrap();
    assert_eq!(LowLevel::new(&graph).column_width(widest), Some(32));
    assert_eq!(LowLevel::new(&graph).column_width(bytes_of(10)), None);
    assert_eq!(
        LowLevelMut::new(&mut graph).set_node_value(v, c, &[1]),
        Err(Error::WrongWidth)
    );
    assert_eq!(
        LowLevelMut::new(&mut graph).set_node_value(NodeId::new(5), c, &[1, 2]),
        Err(Error::UnknownNode)
    );
    LowLevelMut::new(&mut graph)
        .set_node_value(v, c, &[1, 2])
        .unwrap();
    LowLevelMut::new(&mut graph)
        .set_node_value(v, c, &[3, 4])
        .unwrap();
    let mut out = [0; 2];
    assert!(LowLevel::new(&graph).node_value(v, c, &mut out).unwrap());
    assert_eq!(out, [3, 4]);
    let mut seen = Vec::new();
    LowLevel::new(&graph)
        .visit_node_values_in(c, None, (&[3, 0], &[3, 9]), |n, value| {
            seen.push((n, value.to_vec()));
            ControlFlow::<()>::Continue(())
        })
        .unwrap();
    assert_eq!(seen, vec![(v, vec![3, 4])]);
    assert!(LowLevelMut::new(&mut graph).clear_node_value(v, c).unwrap());
    assert!(!LowLevelMut::new(&mut graph).clear_node_value(v, c).unwrap());
}

#[test]
fn a_graph_kept_in_place_opens_with_its_columns() {
    let mut graph = Graph::new();
    let v = graph.add_node().unwrap();
    let column = bytes_of(7);
    LowLevelMut::new(&mut graph)
        .declare_column(column, 2)
        .unwrap();
    LowLevelMut::new(&mut graph)
        .set_node_value(v, column, &[4, 2])
        .unwrap();
    LowLevelMut::new(&mut graph).sync();
    // As a canister reopens the memory it kept, without giving it back first.
    let reopened: Graph = Graph::open(LowLevel::new(&graph).memory().clone()).unwrap();
    assert_eq!(LowLevel::new(&reopened).column_width(column), Some(2));
    assert_eq!(
        visited(&reopened, 7, None),
        vec![(u32::try_from(v.index()).unwrap(), vec![4, 2])]
    );
}

#[test]
fn a_cleared_block_gives_its_body_back_and_takes_one_again() {
    let mut graph = Graph::new();
    let nodes: Vec<NodeId> = (0..300).map(|_| graph.add_node().unwrap()).collect();
    let column = bytes_of(0);
    LowLevelMut::new(&mut graph)
        .declare_column(column, 8)
        .unwrap();
    for (i, n) in nodes.iter().enumerate() {
        LowLevelMut::new(&mut graph)
            .set_node_value(*n, column, &u64::try_from(i).unwrap().to_be_bytes())
            .unwrap();
    }
    for n in &nodes {
        assert!(
            LowLevelMut::new(&mut graph)
                .clear_node_value(*n, column)
                .unwrap()
        );
    }
    assert_eq!(visited(&graph, 0, None), Vec::new());
    LowLevelMut::new(&mut graph)
        .set_node_value(nodes[299], column, &[9; 8])
        .unwrap();
    assert_eq!(visited(&graph, 0, None), vec![(299, vec![9; 8])]);
}

/// Values in no order, so that every block's own bounds reach over a scan's and each value must be
/// compared: of every width, over blocks full, sparse and empty, for ranges that hold some, all or
/// none, from any node on and stopped after any number.
#[test]
fn values_in_no_order_are_kept_by_range() {
    let nodes = 700;
    for width in [1, 2, 3, 4, 5, 7, 8, 9, 12, 16, 17, 32] {
        let mut rng = Rng(u64::from(width) + 99);
        let mut graph = Graph::new();
        graph.add_nodes(nodes).unwrap();
        let column = bytes_of(0);
        let mut low_level = LowLevelMut::new(&mut graph);
        low_level.declare_column(column, width).unwrap();
        let mut model = Vec::new();
        // The first 256 nodes all have a value, the next 256 one in five, the last all but a few.
        for n in 0..nodes {
            let skipped = match n {
                0..256 => false,
                256..512 => n % 5 != 0,
                _ => n % 41 == 0,
            };
            if skipped {
                continue;
            }
            // Bytes from the ends of their range, so that bounds are met and orders differ late.
            let value: Vec<u8> = (0..width)
                .map(|_| [0, 1, 0x7F, 0x80, 0xFE, 0xFF][usize::try_from(rng.below(6)).unwrap()])
                .collect();
            low_level
                .set_node_value(NodeId::new(n), column, &value)
                .unwrap();
            model.push((n, value));
        }
        for _ in 0..60 {
            let mut pick = || {
                let i = rng.below(u64::try_from(model.len()).unwrap());
                model[usize::try_from(i).unwrap()].1.clone()
            };
            // Not sorted: a range whose low end is past its high one holds nothing.
            let (low, high) = (pick(), pick());
            let after = u32::try_from(rng.below(u64::from(nodes))).unwrap();
            let expected: Vec<_> = model
                .iter()
                .filter(|(n, v)| *n > after && low <= *v && *v <= high)
                .cloned()
                .collect();
            let most = usize::try_from(rng.below(300)).unwrap() + 1;
            for most in [most, usize::MAX] {
                let mut seen = Vec::new();
                let stopped = LowLevel::new(&graph)
                    .visit_node_values_in(
                        column,
                        Some(NodeId::new(after)),
                        (&low, &high),
                        |n, value| {
                            seen.push((u32::try_from(n.index()).unwrap(), value.to_vec()));
                            if seen.len() == most {
                                ControlFlow::Break(())
                            } else {
                                ControlFlow::Continue(())
                            }
                        },
                    )
                    .unwrap();
                assert_eq!(stopped.is_some(), expected.len() >= most);
                assert_eq!(seen, expected[..expected.len().min(most)]);
            }
        }
    }
}
