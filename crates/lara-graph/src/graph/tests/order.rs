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
        let mut g = Graph::new();
        let a = g.add_node().unwrap();
        let b = g.add_node().unwrap();
        for (seen, &id) in ids.iter().enumerate() {
            g.add_edge_inner(a, label(id), b).unwrap();
            for &done in ids.iter().take(seen + 1) {
                assert!(
                    g.contains_edge_inner(a, label(done), b),
                    "{done} after {id}"
                );
                assert!(!g.contains_edge_inner(b, label(done), a));
                assert_eq!(g.degree_inner(b, label(done), Direction::Incoming), 1);
            }
        }
        let g = Graph::open(g.into_memory()).unwrap();
        for &id in &ids {
            assert!(g.contains_edge_inner(a, label(id), b));
            assert!(!g.contains_edge_inner(a, label(id + 200), b));
        }
    }
}

#[test]
fn many_keys_grow_a_tree_of_leaves() {
    let mut g = Graph::new();
    let hub = g.add_node().unwrap();
    let other = g.add_node().unwrap();
    let count: u16 = 3000;
    let ids = scrambled(count);
    for &id in &ids {
        g.add_edge_inner(hub, label(id), other).unwrap();
        if id % 3 == 0 {
            g.add_edge_inner(other, label(id), hub).unwrap();
        }
    }
    let check = |g: &Graph| {
        for id in 0..count {
            assert!(g.contains_edge_inner(hub, label(id), other), "{id}");
            assert_eq!(
                g.contains_edge_inner(other, label(id), hub),
                id % 3 == 0,
                "{id}"
            );
            assert_eq!(g.degree_inner(hub, label(id), Direction::Outgoing), 1);
            assert!(!g.contains_edge_inner(hub, label(id + count), other));
        }
    };
    check(&g);
    let mut g = Graph::open(g.into_memory()).unwrap();
    check(&g);
    g.begin_delete(hub).unwrap();
    while g.delete_step(hub, 64).unwrap() == Progress::Remaining {}
    for id in 0..count {
        assert!(!g.contains_edge_inner(other, label(id), hub));
    }
}

#[test]
fn many_keys_on_one_node() {
    let mut g = Graph::new();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    let mut keys: u32 = 0;
    let refused = (0..=u16::MAX).find_map(|l| {
        for (from, to) in [(a, b), (b, a)] {
            match g.add_edge_inner(from, label(l), to) {
                Ok(()) => keys += 1,
                Err(e) => return Some((l, e)),
            }
        }
        None
    });
    assert_eq!(refused.map(|(_, e)| e), Some(Error::TooManyKeys));
    assert!(keys >= 512 * (u32::from(crate::record::MOST) - 2), "{keys}");
    for l in (0..refused.unwrap().0).step_by(97) {
        assert!(g.contains_edge_inner(a, label(l), b));
        assert!(g.contains_edge_inner(b, label(l), a));
    }
}

#[test]
fn a_node_takes_as_many_labels_as_it_says() {
    let mut rng = Rng(7);
    let mut g = Graph::new();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    let mut left: Vec<(u16, NodeId, NodeId)> = (0..=u16::MAX)
        .flat_map(|l| [(l, a, b), (l, b, a)])
        .collect();
    let mut promised: u32 = 0;
    for added in 0.. {
        let room = g.label_room(a).min(g.label_room(b));
        promised = promised.max(added + room);
        let pick = usize::try_from(rng.below(u64::try_from(left.len()).unwrap())).unwrap();
        let (l, from, to) = left.swap_remove(pick);
        if let Err(error) = g.add_edge_inner(from, label(l), to) {
            assert_eq!((error, room), (Error::TooManyKeys, 0));
            assert!(added >= promised, "{added} of {promised}");
            return;
        }
    }
}

#[test]
fn heads_whose_hints_collide_are_still_found() {
    // Labels 64 apart rank 256 apart: their hints, the rank's low byte, are the same.
    let ids: [u16; 6] = [0, 64, 1, 128, 65, 192];
    let mut g = Graph::new();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    for &id in &ids {
        g.add_edge_inner(a, label(id), b).unwrap();
    }
    for &id in &ids {
        assert!(g.contains_edge_inner(a, label(id), b), "{id}");
    }
    assert!(!g.contains_edge_inner(a, label(2), b));
    assert!(!g.contains_edge_inner(a, label(256), b));
    for (k, &gone) in ids.iter().enumerate() {
        assert!(g.remove_edge_inner(a, label(gone), b));
        for (j, &id) in ids.iter().enumerate() {
            assert_eq!(
                g.contains_edge_inner(a, label(id), b),
                j > k,
                "{id} after removing {gone}"
            );
        }
    }
}

/// A list of the most heads, each as wide as a head grows, still fits its extent: no edge is lost
/// on the way, and the list becomes a tree past the most.
#[test]
fn a_list_of_full_heads_keeps_every_edge() {
    let mut g = Graph::new();
    let a = g.add_node().unwrap();
    let targets: Vec<NodeId> = (0..8).map(|_| g.add_node().unwrap()).collect();
    for l in 2..180 {
        for &t in &targets {
            g.add_edge_inner(a, label(l), t).unwrap();
        }
    }
    for l in 2..180 {
        for &t in &targets {
            assert!(g.contains_edge_inner(a, label(l), t), "label {l}");
        }
        assert_eq!(g.degree_inner(a, label(l), Direction::Outgoing), 8);
    }
}
