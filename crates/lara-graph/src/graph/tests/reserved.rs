//! Bits the layout leaves zero for later use: no record a graph writes has one set.

use super::*;
use crate::node::label::NodeLabel;

/// A graph whose records take every shape: empty, one head, two heads and a list of heads, with
/// inline buckets, arrays and a hub, node labels inline and spilled, and nodes deleted.
fn busy() -> Graph {
    let mut g = graph();
    let n = 2_000_u32;
    for _ in 0..n {
        g.add_node().unwrap();
    }
    let mut rng = Rng(0x5EED_1234_ABCD_0001);
    // The first 500 nodes take edges of many labels, node 0 a hub's worth.
    for i in 0..20_000_u32 {
        let u = if i % 3 == 0 {
            0
        } else {
            u32::try_from(rng.below(500)).unwrap()
        };
        let v = u32::try_from(rng.below(500)).unwrap();
        let l = u16::try_from(rng.below(if u % 7 == 0 { 12 } else { 3 })).unwrap();
        g.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v))
            .unwrap();
    }
    // A chain: its ends have one head, the nodes between two. The nodes after it have none.
    for v in 1_000..1_500_u32 {
        g.add_edge_with(node(v), label(0), node(v + 1), &[])
            .unwrap();
    }
    for v in 0..n {
        for k in 0..(v % 11) {
            g.add_node_label(node(v), NodeLabel::new(u16::try_from(k * 9).unwrap()))
                .unwrap();
        }
    }
    for v in (5..n).step_by(13) {
        g.remove_node(node(v)).unwrap();
    }
    g
}

#[test]
fn a_record_leaves_its_reserved_bits_zero() {
    let g = busy();
    let mut shapes = [0_u32; 4];
    let mut marks = [0_u32; 3];
    for id in 0..g.node_count_inner() {
        let at = g.store.record_at(id);
        let mut bytes = [0_u8; 32];
        g.store.read_record(at, 0, &mut bytes);
        // Byte 0 holds the shape in bits 0 and 1; bits 2 to 7 are reserved.
        assert_eq!(bytes[0] >> 2, 0, "node {id}");
        // Byte 24 holds the node's mark: 0, 1 or 2; other values are reserved.
        assert!(bytes[24] <= 2, "node {id}");
        shapes[usize::from(bytes[0])] += 1;
        marks[usize::from(bytes[24])] += 1;
    }
    assert!(shapes.iter().all(|&count| count > 0), "{shapes:?}");
    assert!(marks[0] > 0 && marks[2] > 0, "{marks:?}");
}
