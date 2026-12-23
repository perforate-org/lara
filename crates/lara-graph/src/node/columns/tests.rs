//! Values past the first index page of a column, which only node ids from 2^27 on reach.

use super::Columns;
use crate::bucket::read::sink::Stops;
use crate::edge::NodeId;
use crate::store::Store;
use crate::store::memory::HeapMemory;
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
