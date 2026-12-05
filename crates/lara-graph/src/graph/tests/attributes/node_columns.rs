//! Node columns against a model: random writes, clears, fills, drops and reopens.

use super::super::model::Rng;
use super::*;
use crate::id::Column;
use core::num::NonZeroU32;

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
            expected: 4,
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
