//! The label postings against a model: which nodes have each label, rising, and how many.

use super::*;
use crate::node::Progress;
use crate::node::label::NodeLabel;
use alloc::collections::BTreeSet;
use core::ops::ControlFlow;

/// The nodes `g` visits with `l`, after `after`.
fn visited(g: &Graph<VecMemory>, l: u16, after: Option<u32>) -> Vec<u32> {
    let mut got = Vec::new();
    let done: Option<()> = g.visit_nodes_with_label(NodeLabel::new(l), after.map(node), |v| {
        got.push(v.index());
        ControlFlow::Continue(())
    });
    assert_eq!(done, None);
    got
}

fn check(g: &Graph<VecMemory>, model: &[BTreeSet<u32>]) {
    for (l, want) in model.iter().enumerate() {
        let l = u16::try_from(l).unwrap();
        let want: Vec<u32> = want.iter().copied().collect();
        assert_eq!(visited(g, l, None), want, "label {l}");
        assert_eq!(
            g.node_label_count(NodeLabel::new(l)),
            u32::try_from(want.len()).unwrap()
        );
    }
}

fn nodes(g: &mut Graph<VecMemory>, n: u32) {
    for _ in 0..n {
        g.add_node().unwrap();
    }
}

#[test]
fn postings_match_a_model() {
    let mut rng = Rng(0x5EED_1DEA);
    let mut g = graph();
    let n = 70_000;
    nodes(&mut g, n);
    let mut model = vec![BTreeSet::new(); 6];
    for round in 0..6000 {
        // Most picks crowd chunk 0, so its lists turn into bitmaps.
        let v = if rng.below(4) == 0 {
            u32::try_from(rng.below(u64::from(n))).unwrap()
        } else {
            u32::try_from(rng.below(3000)).unwrap()
        };
        let l = u16::try_from(rng.below(6)).unwrap();
        let set = &mut model[usize::from(l)];
        if rng.below(3) == 0 {
            let had = set.remove(&v);
            assert_eq!(g.remove_node_label(node(v), NodeLabel::new(l)), Ok(had));
        } else {
            let fresh = set.insert(v);
            assert_eq!(g.add_node_label(node(v), NodeLabel::new(l)), Ok(fresh));
        }
        if round % 1000 == 0 {
            check(&g, &model);
        }
    }
    check(&g, &model);
    let g = Graph::open(g.into_memory()).unwrap();
    check(&g, &model);
}

#[test]
fn a_chunk_turns_into_a_bitmap() {
    let mut g = graph();
    nodes(&mut g, 40_000);
    let l = NodeLabel::new(7);
    // Every other node of chunk 0, past 2048 of them, then some of chunk 1.
    let want: Vec<u32> = (0..5000).map(|i| 2 * i).chain(32_768..32_800).collect();
    for &v in want.iter().rev() {
        assert_eq!(g.add_node_label(node(v), l), Ok(true));
    }
    assert_eq!(visited(&g, 7, None), want);
    assert_eq!(g.node_label_count(l), 5032);
    for v in (0..10_000).step_by(4) {
        assert_eq!(g.remove_node_label(node(v), l), Ok(true));
    }
    let want: Vec<u32> = want
        .into_iter()
        .filter(|v| *v >= 10_000 || v % 4 != 0)
        .collect();
    assert_eq!(visited(&g, 7, None), want);
    assert_eq!(g.node_label_count(l), u32::try_from(want.len()).unwrap());
}

#[test]
fn visits_start_after_and_stop_on_break() {
    let mut g = graph();
    nodes(&mut g, 40_000);
    let l = NodeLabel::new(3);
    let have = [1, 5, 9, 3000, 32_767, 32_768, 39_999];
    for v in have {
        g.add_node_label(node(v), l).unwrap();
    }
    assert_eq!(visited(&g, 3, Some(5)), [9, 3000, 32_767, 32_768, 39_999]);
    assert_eq!(visited(&g, 3, Some(32_767)), [32_768, 39_999]);
    assert_eq!(visited(&g, 3, Some(39_999)), Vec::<u32>::new());
    assert_eq!(visited(&g, 3, Some(70_000)), Vec::<u32>::new());
    let mut seen = Vec::new();
    let found = g.visit_nodes_with_label(l, None, |v| {
        seen.push(v.index());
        if v.index() >= 3000 {
            ControlFlow::Break(v.index())
        } else {
            ControlFlow::Continue(())
        }
    });
    assert_eq!(found, Some(3000));
    assert_eq!(seen, [1, 5, 9, 3000]);
    assert_eq!(visited(&g, 4, None), Vec::<u32>::new());
    assert_eq!(g.node_label_count(NodeLabel::new(4)), 0);
}

#[test]
fn deleted_nodes_leave_the_postings() {
    let mut g = graph();
    nodes(&mut g, 3);
    for v in 0..3 {
        for l in [2, 8, 300] {
            g.add_node_label(node(v), NodeLabel::new(l)).unwrap();
        }
    }
    g.add_edge(node(1), label(0), node(2)).unwrap();
    g.begin_delete(node(1)).unwrap();
    // Labels stay while the node is being deleted.
    assert_eq!(visited(&g, 8, None), [0, 1, 2]);
    while g.delete_step(node(1), 1).unwrap() == Progress::Remaining {}
    for l in [2, 8, 300] {
        assert_eq!(visited(&g, l, None), [0, 2]);
        assert_eq!(g.node_label_count(NodeLabel::new(l)), 2);
    }
}
