//! Node labels against a model: a set per node, in the record while it fits, else aside.

use super::*;
use crate::node::Progress;
use crate::node::label::NodeLabel;
use alloc::collections::BTreeSet;

type Sets = Vec<BTreeSet<u16>>;

fn check(g: &Graph, sets: &Sets) {
    let mut out = Vec::new();
    for (v, set) in sets.iter().enumerate() {
        let v = node(u32::try_from(v).unwrap());
        g.node_labels_into(v, &mut out).unwrap();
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
        match rng.below(16) {
            0..=4 => {
                let had = set.remove(&l);
                assert_eq!(g.remove_node_label(v, NodeLabel::new(l)), Ok(had));
            }
            5 => {
                let ls: Vec<u16> = (0..rng.below(24)).map(|_| pick(&mut rng)).collect();
                let labels: Vec<NodeLabel> = ls.iter().map(|&l| NodeLabel::new(l)).collect();
                assert_eq!(g.set_node_labels(v, &labels), Ok(()));
                *set = ls.into_iter().collect();
            }
            _ => {
                let fresh = set.insert(l);
                assert_eq!(g.add_node_label(v, NodeLabel::new(l)), Ok(fresh));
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
        g.add_edge_inner(a, label(0), b).unwrap();
        g.add_edge_with(b, label(1), a, &value_of(1, i, 0)).unwrap();
    }
    g.remove_edge_inner(a, label(0), b);
    g.begin_delete(b).unwrap();
    while g.delete_step(b, 64).unwrap() == Progress::Remaining {}
    // Deleted nodes lose their labels.
    let sets: Sets = vec![[3, 9, 100].into(), BTreeSet::new()];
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
    assert_eq!(
        g.node_labels_into(far, &mut Vec::new()),
        Err(Error::UnknownNode)
    );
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

#[test]
fn a_node_keeps_at_most_2047_labels() {
    let mut g = graph();
    let v = g.add_node().unwrap();
    let w = g.add_node().unwrap();
    let all: Vec<NodeLabel> = (0..2047).map(|l| NodeLabel::new(l * 3)).rev().collect();
    assert_eq!(g.set_node_labels(v, &all), Ok(()));
    assert_eq!(
        g.add_node_label(v, NodeLabel::new(1)),
        Err(Error::TooManyLabels)
    );
    assert_eq!(g.add_node_label(v, NodeLabel::new(3)), Ok(false));
    let more: Vec<NodeLabel> = (0..2048).map(NodeLabel::new).collect();
    assert_eq!(g.set_node_labels(w, &more), Err(Error::TooManyLabels));
    let mut set: BTreeSet<u16> = all.iter().map(|l| l.id()).collect();
    let sets: Sets = vec![set.clone(), BTreeSet::new()];
    check(&g, &sets);
    assert_eq!(g.remove_node_label(v, NodeLabel::new(0)), Ok(true));
    set.remove(&0);
    assert_eq!(g.has_node_label(v, NodeLabel::new(0)), Ok(false));
    assert_eq!(g.has_node_label(v, NodeLabel::new(1)), Ok(false));
    let g = Graph::open(g.into_memory()).unwrap();
    check(&g, &vec![set, BTreeSet::new()]);
}

/// Gives `v` a set kept aside and `w` one past the record, then small ones, `rounds` times.
fn swap_sets(g: &mut Graph, rounds: usize) {
    let (v, w) = (node(0), node(1));
    let big: Vec<NodeLabel> = (0..300).map(|l| NodeLabel::new(l * 7)).collect();
    let small = [NodeLabel::new(9), NodeLabel::new(2), NodeLabel::new(9)];
    for _ in 0..rounds {
        assert_eq!(g.set_node_labels(v, &big), Ok(()));
        assert_eq!(g.set_node_labels(w, &big[..8]), Ok(()));
        let sets: Sets = vec![
            big.iter().map(|l| l.id()).collect(),
            big[..8].iter().map(|l| l.id()).collect(),
        ];
        check(g, &sets);
        assert_eq!(g.set_node_labels(v, &small), Ok(()));
        assert_eq!(g.set_node_labels(w, &[]), Ok(()));
        check(g, &vec![[2, 9].into(), BTreeSet::new()]);
    }
}

#[test]
fn sets_move_between_the_record_and_aside() {
    let mut g = graph();
    g.add_node().unwrap();
    let w = g.add_node().unwrap();
    swap_sets(&mut g, 10);
    let memory = g.into_memory();
    let size = memory.size();
    let mut g = Graph::open(memory).unwrap();
    swap_sets(&mut g, 200);
    let memory = g.into_memory();
    assert_eq!(memory.size(), size, "extents given back are taken again");
    let mut g = Graph::open(memory).unwrap();
    let small = [NodeLabel::new(1)];
    assert_eq!(g.set_node_labels(node(2), &small), Err(Error::UnknownNode));
    g.begin_delete(w).unwrap();
    while g.delete_step(w, 64).unwrap() == Progress::Remaining {}
    assert_eq!(g.set_node_labels(w, &small), Err(Error::Deleted));
}

#[test]
fn a_graph_kept_in_place_opens_with_its_postings() {
    let mut g = Graph::new();
    let v = g.add_node().unwrap();
    g.set_node_labels(v, &[NodeLabel::new(3)]).unwrap();
    // A canister's stable memory is never given back: it is reopened as it stands.
    let reopened: Graph = Graph::open(g.memory().clone()).unwrap();
    let mut seen = Vec::new();
    reopened.visit_nodes_with_label(NodeLabel::new(3), None, |n| {
        seen.push(n);
        core::ops::ControlFlow::<()>::Continue(())
    });
    assert_eq!(seen, vec![v]);
}
