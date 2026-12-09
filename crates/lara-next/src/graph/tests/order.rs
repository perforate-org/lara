//! Heads kept in key order, whatever order the keys come in.

use super::*;

/// The label ids in an order that is neither rising nor falling.
fn scrambled(count: u16) -> Vec<u16> {
    (0..count).map(|i| (i * 37 + 11) % count).collect()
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
