//! Node labels against a model: a set per node, kept while it fits the record.

use super::*;
use crate::node::Progress;
use crate::node::label::NodeLabel;
use alloc::collections::BTreeSet;

type Sets = Vec<BTreeSet<u16>>;

/// Whether `set` fits a record: up to seven labels, each below `2^(52 / n)`.
fn fits(set: &BTreeSet<u16>) -> bool {
    let n = u32::try_from(set.len()).unwrap();
    n == 0 || (n <= 7 && set.iter().all(|&l| u64::from(l) < 1_u64 << (52 / n)))
}

fn check(g: &Graph<VecMemory>, sets: &Sets) {
    let mut out = Vec::new();
    for (v, set) in sets.iter().enumerate() {
        let v = node(u32::try_from(v).unwrap());
        g.node_labels(v, &mut out).unwrap();
        let got: Vec<u16> = out.iter().map(|l| l.id()).collect();
        assert_eq!(got, set.iter().copied().collect::<Vec<_>>());
        for &l in set {
            assert_eq!(g.has_node_label(v, NodeLabel::new(l)), Ok(true));
        }
    }
}

/// A label small enough to fit often, sometimes large.
fn pick(rng: &mut Rng) -> u16 {
    let wide = rng.below(8) == 0;
    let bound = if wide { 1 << 16 } else { 1 << 7 };
    u16::try_from(rng.below(bound)).unwrap()
}

#[test]
fn labels_match_a_model_of_sets() {
    let mut rng = Rng(0x0BAD_5EED);
    let mut g = graph();
    let mut sets: Sets = Vec::new();
    for _ in 0..40 {
        g.add_node().unwrap();
        sets.push(BTreeSet::new());
    }
    for round in 0..4000 {
        let i = usize::try_from(rng.below(40)).unwrap();
        let v = node(u32::try_from(i).unwrap());
        let l = pick(&mut rng);
        let set = &mut sets[i];
        if rng.below(3) == 0 {
            let had = set.remove(&l);
            assert_eq!(g.remove_node_label(v, NodeLabel::new(l)), Ok(had));
        } else if set.contains(&l) {
            assert_eq!(g.add_node_label(v, NodeLabel::new(l)), Ok(false));
        } else {
            set.insert(l);
            if fits(set) {
                assert_eq!(g.add_node_label(v, NodeLabel::new(l)), Ok(true));
            } else {
                set.remove(&l);
                assert_eq!(
                    g.add_node_label(v, NodeLabel::new(l)),
                    Err(Error::TooManyLabels)
                );
            }
        }
        if round % 500 == 0 {
            check(&g, &sets);
        }
    }
    check(&g, &sets);
    let g = Graph::open(g.into_memory()).unwrap();
    check(&g, &sets);
}

#[test]
fn edges_and_deletion_keep_labels() {
    let mut g = graph();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    for l in [3, 9, 100] {
        assert_eq!(g.add_node_label(a, NodeLabel::new(l)), Ok(true));
    }
    assert_eq!(g.add_node_label(b, NodeLabel::new(5)), Ok(true));
    for i in 0..300 {
        g.add_edge(a, label(0), b).unwrap();
        g.add_edge_with(b, label(1), a, &value_of(1, i, 0)).unwrap();
    }
    g.remove_edge(a, label(0), b);
    g.begin_delete(b).unwrap();
    while g.delete_step(b, 64).unwrap() == Progress::Remaining {}
    let sets: Sets = vec![[3, 9, 100].into(), [5].into()];
    check(&g, &sets);
    assert_eq!(g.add_node_label(b, NodeLabel::new(1)), Err(Error::Deleted));
    assert_eq!(
        g.remove_node_label(b, NodeLabel::new(5)),
        Err(Error::Deleted)
    );
    let far = node(2);
    assert_eq!(
        g.has_node_label(far, NodeLabel::new(1)),
        Err(Error::UnknownNode)
    );
    assert_eq!(
        g.add_node_label(far, NodeLabel::new(1)),
        Err(Error::UnknownNode)
    );
    assert_eq!(g.node_labels(far, &mut Vec::new()), Err(Error::UnknownNode));
}

#[test]
fn each_count_fills_its_slots() {
    for n in 1..=7_u32 {
        let mut g = graph();
        let v = g.add_node().unwrap();
        let top = u16::try_from((1_u64 << (52 / n).min(16)) - 1).unwrap();
        let set: BTreeSet<u16> = (0..n).map(|k| top - u16::try_from(k).unwrap()).collect();
        for &l in &set {
            assert_eq!(g.add_node_label(v, NodeLabel::new(l)), Ok(true));
        }
        check(&g, &vec![set]);
    }
}
