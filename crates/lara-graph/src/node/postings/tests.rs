//! Postings past the table pages a cell names, which only node ids past 14 × 2^24 reach.

use super::{Among, Postings};
use crate::bucket::read::sink::Reaches;
use crate::edge::NodeId;
use crate::store::PAGE;
use crate::store::Store;
use crate::store::memory::HeapMemory;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::ControlFlow;

/// The nodes `postings` list for `label`, rising.
fn listed(postings: &Postings, store: &Store<HeapMemory>, label: u16) -> Vec<u64> {
    let mut buffer = vec![0; usize::try_from(PAGE).unwrap()];
    let mut out = Vec::new();
    let among = Among {
        label,
        from: 0,
        upto: 0x1_0000_0000,
    };
    let mut sink = Reaches(|n: NodeId| {
        out.push(u64::from(n.id()));
        ControlFlow::<()>::Continue(())
    });
    let _ = postings.visit(store, &among, &mut buffer, &mut sink);
    out
}

#[test]
fn node_ids_up_to_2_pow_32_find_their_tables_through_the_index_page() {
    let mut store = Store::format(HeapMemory::new()).unwrap();
    let mut postings = Postings::new(&mut store);
    // Below the first table page, in the last table page a cell names, in the first and last
    // table pages the index page names, and the last node id.
    let direct = 14 << 24;
    let nodes = [
        5,
        direct - 1,
        direct,
        direct + 32_768 * 3 + 9,
        0x1_0000_0000 - 1,
    ];
    for &n in nodes.iter().rev() {
        postings.add(&mut store, 7, n).unwrap();
    }
    postings.add(&mut store, 8, direct + 1).unwrap();
    assert_eq!(postings.count(&store, 7), 5);
    assert_eq!(listed(&postings, &store, 7), nodes);
    assert_eq!(listed(&postings, &store, 8), [direct + 1]);
    postings.remove(&mut store, 7, direct);
    postings.remove(&mut store, 7, 0x1_0000_0000 - 1);
    assert_eq!(postings.count(&store, 7), 3);
    assert_eq!(
        listed(&postings, &store, 7),
        [5, direct - 1, direct + 32_768 * 3 + 9]
    );
}
