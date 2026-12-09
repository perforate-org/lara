//! Heads kept in key order, whatever order the keys come in.

use super::*;
use crate::node::Progress;

/// The label ids in an order that is neither rising nor falling.
fn scrambled(count: u16) -> Vec<u16> {
    (0..count)
        .map(|i| u16::try_from((u32::from(i) * 37 + 11) % u32::from(count)).unwrap())
        .collect()
}

#[test]
fn heads_rise_by_key_whatever_order_they_come_in() {
    for ids in [
        (0..170).rev().collect::<Vec<u16>>(),
        scrambled(170),
        vec![5, 1],
        vec![5, 9, 1],
        vec![1, 9, 5],
        vec![9, 5, 1],
        vec![1, 5, 9],
    ] {
        let mut g = Graph::new(VecMemory::new()).unwrap();
        let a = g.add_node().unwrap();
        let b = g.add_node().unwrap();
        for (seen, &id) in ids.iter().enumerate() {
            g.add_edge(a, label(id), b).unwrap();
            for &done in ids.iter().take(seen + 1) {
                assert!(g.contains_edge(a, label(done), b), "{done} after {id}");
                assert!(!g.contains_edge(b, label(done), a));
                assert_eq!(g.degree(b, label(done), Direction::In), 1);
            }
        }
        let g = Graph::open(g.into_memory()).unwrap();
        for &id in &ids {
            assert!(g.contains_edge(a, label(id), b));
            assert!(!g.contains_edge(a, label(id + 200), b));
        }
    }
}

#[test]
fn many_keys_grow_a_tree_of_leaves() {
    let mut g = Graph::new(VecMemory::new()).unwrap();
    let hub = g.add_node().unwrap();
    let other = g.add_node().unwrap();
    let count: u16 = 3000;
    let ids = scrambled(count);
    for &id in &ids {
        g.add_edge(hub, label(id), other).unwrap();
        if id % 3 == 0 {
            g.add_edge(other, label(id), hub).unwrap();
        }
    }
    let check = |g: &Graph<VecMemory>| {
        for id in 0..count {
            assert!(g.contains_edge(hub, label(id), other), "{id}");
            assert_eq!(g.contains_edge(other, label(id), hub), id % 3 == 0, "{id}");
            assert_eq!(g.degree(hub, label(id), Direction::Out), 1);
            assert!(!g.contains_edge(hub, label(id + count), other));
        }
    };
    check(&g);
    let mut g = Graph::open(g.into_memory()).unwrap();
    check(&g);
    g.begin_delete(hub).unwrap();
    while g.delete_step(hub, 64).unwrap() == Progress::Remaining {}
    for id in 0..count {
        assert!(!g.contains_edge(other, label(id), hub));
    }
}

#[test]
fn many_keys_on_one_node() {
    let mut g = Graph::new(VecMemory::new()).unwrap();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    let mut keys: u32 = 0;
    let refused = (0..=u16::MAX).find_map(|l| {
        for (from, to) in [(a, b), (b, a)] {
            match g.add_edge(from, label(l), to) {
                Ok(()) => keys += 1,
                Err(e) => return Some((l, e)),
            }
        }
        None
    });
    assert_eq!(refused.map(|(_, e)| e), Some(Error::TooManyKeys));
    assert!(keys >= 512 * 168, "{keys}");
    for l in (0..refused.unwrap().0).step_by(97) {
        assert!(g.contains_edge(a, label(l), b));
        assert!(g.contains_edge(b, label(l), a));
    }
}
