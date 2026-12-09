//! Labels past the header's table, in pages of their own.

use super::*;

#[test]
fn labels_past_the_header_take_pages_and_survive_reopening() {
    let mut g = Graph::new(VecMemory::new()).unwrap();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    let ids = [0_u16, 1983, 1984, 6079, 6080, 40_000, 65_535];
    for (i, &id) in ids.iter().enumerate() {
        let w = u8::try_from(i % 9).unwrap();
        g.declare_width(label(id), Width::new(w).unwrap()).unwrap();
        g.add_edge_with(
            a,
            label(id),
            b,
            &vec![u8::try_from(i).unwrap(); usize::from(w)],
        )
        .unwrap();
    }
    let g = Graph::open(g.into_memory()).unwrap();
    for (i, &id) in ids.iter().enumerate() {
        let w = u8::try_from(i % 9).unwrap();
        assert_eq!(g.width(label(id)), Width::new(w).unwrap());
        let mut out = vec![0; usize::from(w)];
        assert_eq!(g.edge_value(a, label(id), b, &mut out), Ok(true));
        assert!(out.iter().all(|&x| usize::from(x) == i));
        assert!(!g.contains_edge(b, label(id), a));
    }
    assert_eq!(g.width(label(1985)), Width::new(0).unwrap());
    assert_eq!(g.width(label(30_000)), Width::new(0).unwrap());
}
