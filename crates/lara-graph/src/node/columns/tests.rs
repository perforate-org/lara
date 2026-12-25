//! Values past the first index page of a column, which only node ids from 2^27 on reach.

use super::Columns;
use crate::bucket::read::sink::Stops;
use crate::edge::NodeId;
use crate::store::Store;
use crate::store::memory::HeapMemory;
use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::ControlFlow;

/// The nodes that have a value in `column` from `low` to `high`, rising, with their values.
fn listed(
    columns: &Columns,
    store: &Store<HeapMemory>,
    column: u16,
    bounds: (u128, u128),
) -> Vec<(u64, u32)> {
    let mut out = Vec::new();
    let mut sink = Stops(|n: NodeId, v: &[u8]| {
        out.push((u64::from(n.id()), u32::from_be_bytes(v.try_into().unwrap())));
        ControlFlow::<()>::Continue(())
    });
    let _ = columns.visit(store, column, 0, bounds, &mut sink);
    out
}

#[test]
fn node_ids_up_to_2_pow_32_find_their_tables_through_the_top_page() {
    let mut store = Store::format(HeapMemory::new()).unwrap();
    let mut columns = Columns::new(&mut store);
    store.ensure(2).unwrap();
    columns.declare(&mut store, 3, 4, 0);
    store.ensure(2).unwrap();
    columns.declare(&mut store, 4, 4, 2);
    // In the first index page, at its end and past it, in the second and a later one, and the
    // last node id.
    let first = 1 << 27;
    let nodes = [
        5,
        first - 1,
        first,
        first + 512 * 256 * 3 + 9,
        first * 17 + 2,
        0x1_0000_0000 - 1,
    ];
    for (i, &n) in nodes.iter().enumerate().rev() {
        store.ensure(6).unwrap();
        let value = u32::try_from(i).unwrap().to_be_bytes();
        columns.set(&mut store, 3, n, &value).unwrap();
    }
    store.ensure(6).unwrap();
    columns
        .set(&mut store, 4, first + 1, &[0, 0, 0, 9])
        .unwrap();
    let mut out = [0; 4];
    for (i, &n) in nodes.iter().enumerate() {
        assert_eq!(columns.read(&store, 3, n, &mut out), Ok(true));
        assert_eq!(u32::from_be_bytes(out), u32::try_from(i).unwrap());
    }
    assert_eq!(columns.read(&store, 3, first + 1, &mut out), Ok(false));
    let all: Vec<(u64, u32)> = nodes.iter().copied().zip(0..).collect();
    assert_eq!(listed(&columns, &store, 3, (0, u128::MAX)), all);
    assert_eq!(listed(&columns, &store, 3, (2, 4)), all[2..5]);
    assert_eq!(
        listed(&columns, &store, 4, (0, u128::MAX)),
        [(first + 1, 9)]
    );
    assert!(columns.clear(&mut store, 3, first));
    assert!(columns.clear(&mut store, 3, 0x1_0000_0000 - 1));
    assert!(!columns.clear(&mut store, 3, 0x1_0000_0000 - 1));
    assert_eq!(
        listed(&columns, &store, 3, (0, u128::MAX)),
        [all[0], all[1], all[3], all[4]]
    );
}

/// Whether the heap's copy has all that one read anew from the pages has, and nothing else.
fn copied_whole(columns: &Columns, store: &Store<HeapMemory>, declared: &[(u16, u32)]) {
    let mut anew = Columns::load(store);
    anew.fill(store);
    for &(column, _) in declared {
        let (have, want) = (columns.copies.cell(column), anew.copies.cell(column));
        assert_eq!(
            have.map(|c| (c.dir, c.width, c.index, c.top, c.kind)),
            want.map(|c| (c.dir, c.width, c.index, c.top, c.kind)),
            "the cell of column {column}"
        );
        for block in (0..8).chain((1 << 19) - 4..(1 << 19) + 4) {
            let have = columns.copies.block(column, block);
            let want = anew.copies.block(column, block);
            assert_eq!(
                have.map(|b| (b.head, b.values, b.bitmap)),
                want.map(|b| (b.head, b.values, b.bitmap)),
                "block {block} of column {column}"
            );
        }
    }
}

/// Columns under test: below and past those the copy keeps, and of blocks it keeps and does not.
const DECLARED: [(u16, u32); 6] = [(0, 8), (3, 1), (4095, 16), (4096, 8), (65535, 4), (7, 17)];

/// Which way a round of random writes goes.
#[derive(Clone, Copy, PartialEq)]
enum Round {
    /// Most writes set a value.
    Filling,
    /// Most writes take one away.
    Emptying,
}

/// Columns beside a map of the values they should hold.
struct Told {
    store: Store<HeapMemory>,
    columns: Columns,
    values: BTreeMap<(u16, u64), Vec<u8>>,
    rng: u64,
}

impl Told {
    fn new() -> Self {
        let mut store = Store::format(HeapMemory::new()).unwrap();
        let mut columns = Columns::new(&mut store);
        for (column, width) in DECLARED {
            store.ensure(2).unwrap();
            columns.declare(&mut store, column, width, 1);
        }
        Self {
            store,
            columns,
            values: BTreeMap::new(),
            rng: 0x9E37_79B9_7F4A_7C15,
        }
    }

    fn random(&mut self) -> u64 {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        self.rng
    }

    /// Sets or takes away the value of one of a few nodes of few blocks, on both sides of where
    /// the second index page begins.
    fn write(&mut self, round: Round) {
        let r = self.random();
        let (column, width) = DECLARED[usize::try_from(r % 6).unwrap()];
        let half = ((r >> 50) & 1) * ((1 << 27) - 512);
        let n = half + (r >> 8) % 1024 / 9 * 9;
        let sets = if round == Round::Filling { 6 } else { 1 };
        if (r >> 40) % 8 < sets {
            let value = vec![(r >> 20).to_le_bytes()[0]; usize::try_from(width).unwrap()];
            self.store.ensure(6).unwrap();
            self.columns
                .set(&mut self.store, column, n, &value)
                .unwrap();
            self.values.insert((column, n), value);
        } else {
            let had = self.values.remove(&(column, n)).is_some();
            assert_eq!(self.columns.clear(&mut self.store, column, n), had);
        }
    }

    fn clear_all(&mut self) {
        for (column, n) in core::mem::take(&mut self.values).into_keys() {
            assert!(self.columns.clear(&mut self.store, column, n));
        }
    }

    /// Every node written to reads as told.
    fn check(&self) {
        for (column, width) in DECLARED {
            for n in (0..1024).chain((1 << 27) - 512..(1 << 27) + 512) {
                let mut out = vec![0; usize::try_from(width).unwrap()];
                let has = self.columns.read(&self.store, column, n, &mut out).unwrap();
                assert_eq!(has.then_some(&out), self.values.get(&(column, n)));
            }
        }
    }

    /// Opens the columns again: their copy has nothing before it is filled, and all after.
    fn reopen(&mut self) {
        self.columns = Columns::load(&self.store);
        self.check();
        self.columns.fill(&self.store);
        self.check();
    }
}

#[test]
fn the_copy_in_the_heap_is_what_the_pages_say() {
    let mut told = Told::new();
    for round in [Round::Filling, Round::Emptying].repeat(4) {
        for _ in 0..3000 {
            told.write(round);
        }
        copied_whole(&told.columns, &told.store, &DECLARED);
        told.check();
        if round == Round::Emptying {
            told.clear_all();
            copied_whole(&told.columns, &told.store, &DECLARED);
        } else {
            told.reopen();
        }
    }
}
