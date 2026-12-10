//! Reads across a node's buckets, checked against the model: the labels of its edges and the
//! neighbours it shares.

use super::*;

/// The labels of `u`'s edges in `direction` are those the model's ends `m` hold for it.
pub(super) fn check_labels(g: &Graph, m: &Ends, u: u32, direction: Direction) {
    let mut got = g.edge_labels(node(u), direction);
    got.sort_unstable();
    let want: Vec<Label> = (0..3_u16)
        .filter(|&l| m.get(&(u, l)).is_some_and(|ends| !ends.is_empty()))
        .map(label)
        .collect();
    assert_eq!(got, want, "edge labels {u} {direction:?}");
    for l in 0..3_u16 {
        assert_eq!(
            g.has_edges(node(u), label(l), direction),
            want.contains(&label(l))
        );
    }
}

/// The common neighbours of `u` and `v` by each label in `direction` are those the model's ends
/// `m` share.
pub(super) fn check_common(g: &Graph, m: &Ends, (u, v): (u32, u32), direction: Direction) {
    let mut out = Vec::new();
    for l in 0..3_u16 {
        let ends = |x: u32| m.get(&(x, l)).cloned().unwrap_or_default();
        let theirs = ends(v);
        let mut want: Vec<NodeId> = ends(u)
            .into_iter()
            .filter(|t| theirs.contains(t))
            .map(node)
            .collect();
        want.sort_unstable();
        want.dedup();
        g.common_neighbors(node(u), node(v), label(l), direction, &mut out);
        assert_eq!(out, want, "common {u} {v} {l} {direction:?}");
    }
}
