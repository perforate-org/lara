//! Node columns against a model: random writes, clears, fills, drops and reopens.

use super::super::model::Rng;
use super::*;
use crate::id::Column;
use core::num::NonZeroU32;
use core::ops::{Bound, RangeBounds};

fn c(i: u16) -> Column {
    Column::new(i)
}

fn w(bytes: u16) -> Width {
    Width::new(bytes).unwrap()
}

/// Every node's value in `column`, read one at a time and by a visit, agrees with `model`.
fn check_column<M: Memory, L: Layout>(
    g: &Graph<M, L>,
    column: Column,
    width: u16,
    model: &BTreeMap<u32, Vec<u8>>,
) {
    let mut out = vec![0u8; usize::from(width)];
    for i in 0..g.node_count() {
        let held = g.node_value(v(i), column, &mut out).unwrap();
        match model.get(&i) {
            Some(value) => {
                assert!(held, "node {i} lost its value in {column:?}");
                assert_eq!(&out, value, "node {i} in {column:?}");
            }
            None => assert!(!held, "node {i} has a value in {column:?}"),
        }
    }
    let mut visited = BTreeMap::new();
    g.visit_node_values(column, None, |x, value| {
        assert!(visited.insert(x.index(), value.to_vec()).is_none());
        ControlFlow::<()>::Continue(())
    })
    .unwrap();
    assert_eq!(&visited, model, "visit of {column:?}");
    check_batch(g, column, model);
    check_ranges(g, column, model);
}

/// A batch read of every node, in a scattered order and then backwards with the same batch,
/// agrees with `model`.
fn check_batch<M: Memory, L: Layout>(
    g: &Graph<M, L>,
    column: Column,
    model: &BTreeMap<u32, Vec<u8>>,
) {
    let n = g.node_count();
    let scattered: Vec<NodeId> = (0..n).map(|i| v(i * 769 % n.max(1))).collect();
    let backwards: Vec<NodeId> = (0..n).rev().map(v).collect();
    let mut batch = g.read_batch();
    for nodes in [scattered, backwards] {
        let mut read = Vec::new();
        batch
            .node_values_each(column, &nodes, |x, value| {
                read.push((x.index(), value.to_vec()));
                ControlFlow::<()>::Continue(())
            })
            .unwrap();
        let expected: Vec<(u32, Vec<u8>)> = nodes
            .iter()
            .filter_map(|x| {
                model
                    .get(&x.index())
                    .map(|value| (x.index(), value.clone()))
            })
            .collect();
        assert_eq!(read, expected, "batch read of {column:?}");
    }
    // Three nodes at a time: the batch keeps four blocks, fewer than the graph has.
    let mut read = BTreeMap::new();
    for nodes in (0..n)
        .map(|i| v(i * 769 % n.max(1)))
        .collect::<Vec<_>>()
        .chunks(3)
    {
        batch
            .node_values_each(column, nodes, |x, value| {
                assert!(read.insert(x.index(), value.to_vec()).is_none());
                ControlFlow::<()>::Continue(())
            })
            .unwrap();
    }
    assert_eq!(&read, model, "batch reads of three nodes of {column:?}");
}

/// Visits of ranges between values the column holds, each bound included and excluded, agree
/// with `model`.
fn check_ranges<M: Memory, L: Layout>(
    g: &Graph<M, L>,
    column: Column,
    model: &BTreeMap<u32, Vec<u8>>,
) {
    let values: Vec<&Vec<u8>> = model.values().collect();
    let picks = [
        0,
        values.len() / 3,
        values.len() / 2,
        values.len().saturating_sub(1),
    ];
    for (a, b) in picks.iter().zip(picks.iter().rev()) {
        let (Some(a), Some(b)) = (values.get(*a), values.get(*b)) else {
            continue;
        };
        let (low, high) = if a <= b { (a, b) } else { (b, a) };
        for range in [
            (
                Bound::Included(low.as_slice()),
                Bound::Included(high.as_slice()),
            ),
            (
                Bound::Excluded(low.as_slice()),
                Bound::Excluded(high.as_slice()),
            ),
            (Bound::Unbounded, Bound::Excluded(high.as_slice())),
            (Bound::Included(low.as_slice()), Bound::Unbounded),
        ] {
            let expected: BTreeMap<u32, Vec<u8>> = model
                .iter()
                .filter(|(_, value)| range.contains(&value.as_slice()))
                .map(|(i, value)| (*i, value.clone()))
                .collect();
            let mut visited = BTreeMap::new();
            g.visit_node_values_in(column, None, range, |x, value| {
                assert!(visited.insert(x.index(), value.to_vec()).is_none());
                ControlFlow::<()>::Continue(())
            })
            .unwrap();
            assert_eq!(visited, expected, "visit of {column:?} in {range:?}");
        }
    }
}

/// A value of `width` bytes: mostly close to a base, sometimes far, sometimes the same.
fn value(rng: &mut Rng, width: u16, base: u64) -> Vec<u8> {
    let width = usize::from(width);
    if width > 8 {
        return (0..width)
            .map(|_| u8::try_from(rng.below(256)).unwrap())
            .collect();
    }
    let n = match rng.below(10) {
        0 => base,
        1 => u64::from(rng.below(u32::MAX)) << 32 | u64::from(rng.below(u32::MAX)),
        2 => base.wrapping_sub(u64::from(rng.below(300))),
        _ => base.wrapping_add(u64::from(rng.below(300))),
    };
    let bytes = n.to_be_bytes();
    bytes[8 - width..].to_vec()
}

/// Columns of one, three, eight and twenty bytes over about six blocks of nodes.
const COLUMNS: [(u16, u16); 4] = [(0, 1), (1, 3), (7, 8), (300, 20)];

#[test]
fn node_columns_hold_what_a_model_holds() {
    for seed in [0x5EED_C010, 0xC01D_5EED, 0x0B57_AC1E] {
        run_against_model(seed);
    }
}

/// Random writes, clears, fills, reopens and drops from `seed`, checked against a model.
fn run_against_model(seed: u64) {
    let backing = Backing::default();
    let mut g = backing.create(3000);
    let mut models: BTreeMap<u16, BTreeMap<u32, Vec<u8>>> = BTreeMap::new();
    for (column, width) in COLUMNS {
        g.declare_column(c(column), w(width)).unwrap();
        models.insert(column, BTreeMap::new());
    }
    let mut rng = Rng(seed);
    for step in 0..6000u32 {
        let (column, width) = COLUMNS[usize::try_from(rng.below(4)).unwrap()];
        let model = models.get_mut(&column).unwrap();
        // Ids close together, as nodes added together are, with jumps.
        let node = match rng.below(4) {
            0 => rng.below(3000),
            _ => (step * 7 + rng.below(20)) % 3000,
        };
        match rng.below(10) {
            0..=5 => {
                let value = value(&mut rng, width, 1000);
                g.set_node_value(v(node), c(column), &value).unwrap();
                model.insert(node, value);
            }
            6 | 7 => {
                let had = g.clear_node_value(v(node), c(column)).unwrap();
                assert_eq!(had, model.remove(&node).is_some(), "clear {node}");
            }
            8 => {
                let value = value(&mut rng, width, 7);
                let nodes: Vec<NodeId> = (0..rng.below(700))
                    .map(|k| v((node + k * (1 + rng.below(3))) % 3000))
                    .collect();
                g.fill_node_values(c(column), &nodes, &value).unwrap();
                for x in nodes {
                    model.insert(x.index(), value.clone());
                }
            }
            _ => {
                drop(g);
                g = backing.open();
            }
        }
        if step % 500 == 0 {
            check(&g);
        }
    }
    check(&g);
    for (column, width) in COLUMNS {
        check_column(&g, c(column), width, &models[&column]);
    }
    // Dropping releases every block, a few at a time.
    for (column, _) in COLUMNS {
        let budget = NonZeroU32::new(2).unwrap();
        while g.drop_column(c(column), budget).unwrap() == Progress::Remaining {
            check(&g);
        }
        assert_eq!(g.column_width(c(column)), None);
        let mut out = [0u8; 1];
        assert_eq!(
            g.node_value(v(0), c(column), &mut out),
            Err(Error::UndeclaredColumn(c(column)))
        );
    }
    check(&g);
}

#[test]
fn close_values_take_a_byte_or_two_each() {
    let backing = Backing::default();
    let mut g = backing.create(4096);
    g.declare_column(c(0), w(8)).unwrap();
    for i in 0..4096u32 {
        let n = 1_700_000_000_000_000u64 + u64::from(i) * 13;
        g.set_node_value(v(i), c(0), &n.to_be_bytes()).unwrap();
    }
    check(&g);
    // 4096 values, spread 13 apart within a block of 512 (6643): two bytes each.
    let bytes: u32 = g.edges.store().allocated().iter().map(|e| e.len()).sum();
    assert!(bytes < 4096 * 3, "{bytes} bytes for 4096 values");
    let mut out = [0u8; 8];
    assert!(g.node_value(v(4095), c(0), &mut out).unwrap());
    assert_eq!(u64::from_be_bytes(out), 1_700_000_000_000_000 + 4095 * 13);
}

#[test]
fn column_writes_are_checked() {
    let backing = Backing::default();
    let mut g = backing.create(2);
    g.declare_column(c(3), w(4)).unwrap();
    g.declare_column(c(3), w(4)).unwrap();
    assert_eq!(
        g.declare_column(c(3), w(2)),
        Err(Error::ColumnWidthConflict {
            column: c(3),
            declared: w(4)
        })
    );
    assert_eq!(
        g.set_node_value(v(0), c(3), &[1, 2]),
        Err(Error::WrongColumnValueLength {
            column: c(3),
            expected: w(4),
            actual: 2
        })
    );
    assert_eq!(
        g.set_node_value(v(2), c(3), &[0; 4]),
        Err(Error::UnknownNode(v(2)))
    );
    assert_eq!(
        g.set_node_value(v(0), c(4), &[0; 4]),
        Err(Error::UndeclaredColumn(c(4)))
    );
    assert_eq!(g.clear_node_value(v(0), c(3)), Ok(false));
}

/// Ranges that start or end on a block's smallest or largest value take exactly the values in
/// them: a block is skipped only when no value can be in range, and taken whole only when every
/// value is.
#[test]
fn a_range_on_a_block_edge_takes_exactly_its_values() {
    use Bound::{Excluded, Included, Unbounded};
    let backing = Backing::default();
    let mut g = backing.create(2000);
    g.declare_column(c(0), w(2)).unwrap();
    // Block 0 holds 10..=20, block 1 holds 30..=40.
    for (i, n) in (0..=10u16)
        .map(|k| (k, 10 + k))
        .chain((0..=10).map(|k| (512 + k, 30 + k)))
    {
        g.set_node_value(v(u32::from(i)), c(0), &n.to_be_bytes())
            .unwrap();
    }
    let take = |low: Bound<u16>, high: Bound<u16>| {
        let (low, high) = (low.map(u16::to_be_bytes), high.map(u16::to_be_bytes));
        let mut out = Vec::new();
        g.visit_node_values_in(
            c(0),
            None,
            (
                low.as_ref().map(<[u8; 2]>::as_slice),
                high.as_ref().map(<[u8; 2]>::as_slice),
            ),
            |_, value| {
                out.push(u16::from_be_bytes([value[0], value[1]]));
                ControlFlow::<()>::Continue(())
            },
        )
        .unwrap();
        out
    };
    assert_eq!(take(Included(20), Included(30)), [20, 30]);
    assert_eq!(take(Excluded(20), Excluded(30)), Vec::<u16>::new());
    assert_eq!(take(Included(10), Included(10)), [10]);
    assert_eq!(take(Included(40), Unbounded), [40]);
    assert_eq!(take(Unbounded, Excluded(11)), [10]);
    assert_eq!(take(Included(10), Included(40)).len(), 22);
    assert_eq!(take(Included(11), Included(39)).len(), 20);
    assert_eq!(take(Included(21), Included(29)), Vec::<u16>::new());
}

/// One batch reads two columns in turn, each time their own values; it checks every node before
/// its first callback, and stops where the callback breaks.
#[test]
fn a_batch_reads_columns_in_turn() {
    let backing = Backing::default();
    let mut g = backing.create(1200);
    g.declare_column(c(0), w(8)).unwrap();
    g.declare_column(c(1), w(2)).unwrap();
    for i in (0..1200).step_by(3) {
        g.set_node_value(v(i), c(0), &u64::from(i).to_be_bytes())
            .unwrap();
    }
    for i in (0..1200).step_by(5) {
        let short = u16::try_from(i).unwrap();
        g.set_node_value(v(i), c(1), &short.to_le_bytes()).unwrap();
    }
    let nodes: Vec<NodeId> = (0..1200).map(|i| v(i * 7 % 1200)).collect();
    let mut batch = g.read_batch();
    for _ in 0..2 {
        for (column, step) in [(c(0), 3), (c(1), 5)] {
            let mut read = Vec::new();
            batch
                .node_values_each(column, &nodes, |x, value| {
                    read.push(x.index());
                    let expected = if column == c(0) {
                        u64::from(x.index()).to_be_bytes().to_vec()
                    } else {
                        u16::try_from(x.index()).unwrap().to_le_bytes().to_vec()
                    };
                    assert_eq!(value, expected);
                    ControlFlow::<()>::Continue(())
                })
                .unwrap();
            let held: Vec<u32> = nodes
                .iter()
                .map(|x| x.index())
                .filter(|i| i % step == 0)
                .collect();
            assert_eq!(read, held);
        }
    }
    let mut called = false;
    let unknown = [v(0), v(1200)];
    assert_eq!(
        batch.node_values_each(c(0), &unknown, |_, _| {
            called = true;
            ControlFlow::<()>::Continue(())
        }),
        Err(Error::UnknownNode(v(1200)))
    );
    assert!(!called);
    assert_eq!(
        batch.node_values_each(c(2), &nodes, |_, _| ControlFlow::<()>::Continue(())),
        Err(Error::UndeclaredColumn(c(2)))
    );
    let first = batch.node_values_each(c(0), &[v(4), v(6), v(9)], |x, _| ControlFlow::Break(x));
    assert_eq!(first, Ok(Some(v(6))));
}

/// A batch read decodes a block it reads much of, whatever the block's coding: values all the
/// same, a bit each, a few bytes each, or whole; in blocks with every id or with holes. What it
/// gives agrees with reading each node alone.
#[test]
fn a_batch_decodes_every_coding() {
    type Pattern = fn(u32) -> Vec<u8>;
    let patterns: [(u16, Pattern); 4] = [
        (8, |_| 42u64.to_be_bytes().to_vec()),
        (8, |i| u64::from(1000 + i % 2).to_be_bytes().to_vec()),
        (4, |i| (i * 7919).to_be_bytes().to_vec()),
        (12, |i| {
            [i.to_le_bytes(), i.to_be_bytes(), (!i).to_le_bytes()].concat()
        }),
    ];
    for (k, (width, pattern)) in (0u16..).zip(patterns) {
        for holes in [1, 3] {
            let backing = Backing::default();
            let mut g = backing.create(1100);
            let column = c(k);
            g.declare_column(column, w(width)).unwrap();
            for i in (0..1100).filter(|i| i % holes == 0) {
                g.set_node_value(v(i), column, &pattern(i)).unwrap();
            }
            let nodes: Vec<NodeId> = (0..1100).map(|i| v(i * 769 % 1100)).collect();
            let mut read = Vec::new();
            g.read_batch()
                .node_values_each(column, &nodes, |x, value| {
                    read.push((x.index(), value.to_vec()));
                    ControlFlow::<()>::Continue(())
                })
                .unwrap();
            let mut out = vec![0u8; usize::from(width)];
            let alone: Vec<(u32, Vec<u8>)> = nodes
                .iter()
                .filter(|x| g.node_value(**x, column, &mut out).unwrap())
                .map(|x| (x.index(), pattern(x.index())))
                .collect();
            assert_eq!(read, alone, "column {k}, a value every {holes} ids");
        }
    }
}
