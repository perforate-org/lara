//! Mixed buckets: a node's small buckets of labels without values gathered into one extent as
//! its list grows, keys moved out past the limit or before they take values, each key's
//! positions kept throughout.

use super::*;
use crate::bucket::mixed::LIMIT;

/// Whether `x`'s list names a mixed bucket.
fn has_mixed<M: Memory, L: Layout>(g: &Graph<M, L>, x: NodeId) -> bool {
    let list = g.label_bucket_list(x).unwrap();
    label_bucket_list::mixed_of(&g.edges.store().pages(), x, list).is_some()
}

/// Whether `x`'s bucket `label` (out) is held in its mixed bucket.
fn is_mixed<M: Memory, L: Layout>(g: &Graph<M, L>, x: NodeId, label: EdgeLabel) -> bool {
    matches!(out_bucket(g, x, label), Some(Descriptor::Mixed(_)))
}

fn width() -> Width {
    Width::new(2).unwrap()
}

#[test]
fn small_buckets_of_many_labels_gather_into_one_mixed_bucket() {
    let backing = Backing::default();
    let mut g = backing.create(8);
    for label in 0..4 {
        assert_eq!(insert(&mut g, v(0), l(label), v(1)), p(0));
        check(&g);
    }
    assert!(has_mixed(&g, v(0)));
    for label in 0..4 {
        assert!(is_mixed(&g, v(0), l(label)), "label {label}");
        assert_eq!(edges(&g, v(0), l(label)), [(0, 1)]);
        assert_eq!(edges_on(&g, v(1), l(label), Direction::Incoming), [(0, 0)]);
    }
    // A second edge of a mixed key takes its next position, whatever the other keys hold.
    assert_eq!(insert(&mut g, v(0), l(2), v(3)), p(1));
    assert_eq!(edges(&g, v(0), l(2)), [(0, 1), (1, 3)]);
    let mut labels = Vec::new();
    g.edge_labels(v(0), Direction::Outgoing, &mut labels)
        .unwrap();
    assert_eq!(labels, [l(0), l(1), l(2), l(3)], "listed in key order");
    check(&g);
    check(&backing.open());
}

#[test]
fn walks_give_mixed_keys_in_key_order_among_keys_of_their_own() {
    let backing = Backing::default();
    let mut g = backing.create(8);
    // Label 5 with values keeps a bucket of its own beside the mixed ones.
    g.declare_width(l(5), width()).unwrap();
    for label in [1, 9, 3] {
        insert(&mut g, v(0), l(label), v(1));
    }
    g.add_edge(Edge::directed(v(0), l(5), v(2)).value(&[1, 2]))
        .unwrap();
    insert(&mut g, v(0), l(7), v(1));
    check(&g);
    let mut labels = Vec::new();
    g.edge_labels(v(0), Direction::Outgoing, &mut labels)
        .unwrap();
    assert_eq!(labels, [l(1), l(3), l(5), l(7), l(9)]);
    assert!(!is_mixed(&g, v(0), l(5)));
    let mut seen = Vec::new();
    g.visit_all_neighbors(v(0), Direction::Outgoing, Order::Ascending, |label, e| {
        seen.push((label.get(), e.node().index()));
        ControlFlow::<()>::Continue(())
    })
    .unwrap();
    assert_eq!(seen, [(1, 1), (3, 1), (5, 2), (7, 1), (9, 1)]);
    check(&backing.open());
}

#[test]
fn the_largest_key_moves_out_past_the_limit_keeping_its_positions() {
    let backing = Backing::default();
    let mut g = backing.create(64);
    for label in 0..3 {
        insert(&mut g, v(0), l(label), v(1));
    }
    let mut want = vec![(0, 1)];
    let mut i = 2;
    while is_mixed(&g, v(0), l(1)) {
        let at = insert(&mut g, v(0), l(1), v(i));
        want.push((at.index(), i));
        i += 1;
        check(&g);
        assert!(i < 3 * (LIMIT + 2), "label 1 never moved out");
    }
    assert_eq!(edges(&g, v(0), l(1)), want);
    assert!(is_mixed(&g, v(0), l(0)) && is_mixed(&g, v(0), l(2)));
    // It grows on in a bucket of its own.
    let at = insert(&mut g, v(0), l(1), v(i));
    assert_eq!(at.index(), u32::try_from(want.len()).unwrap());
    check(&g);
    check(&backing.open());
}

#[test]
fn many_keys_keep_a_bounded_mixed_bucket() {
    let backing = Backing::default();
    let mut g = backing.create(4);
    for label in 0..40 {
        insert(&mut g, v(0), l(label), v(1));
        insert(&mut g, v(1), l(label), v(0));
        check(&g);
    }
    for label in 0..40 {
        assert_eq!(edges(&g, v(0), l(label)), [(0, 1)]);
        assert_eq!(edges(&g, v(1), l(label)), [(0, 0)]);
        assert_eq!(edges_on(&g, v(0), l(label), Direction::Incoming), [(0, 1)]);
    }
    check(&backing.open());
}

#[test]
fn removals_leave_tombstones_and_compaction_drops_them() {
    let backing = Backing::default();
    let mut g = backing.create(8);
    for label in 0..3 {
        for target in 1..=2 {
            insert(&mut g, v(0), l(label), v(target));
        }
    }
    assert!(is_mixed(&g, v(0), l(1)));
    assert_eq!(remove(&mut g, v(0), l(1), p(0)), Some(1));
    check(&g);
    assert_eq!(edges(&g, v(0), l(1)), [(1, 2)]);
    // Whether or not the new edge reuses the hole, the live one keeps its position.
    insert(&mut g, v(0), l(1), v(3));
    check(&g);
    assert!(edges(&g, v(0), l(1)).contains(&(1, 2)));
    while g.compact(v(0), l(1).outgoing()).unwrap().progress() == Progress::Remaining {}
    check(&g);
    let after = edges(&g, v(0), l(1));
    assert_eq!(after.len(), 2);
    let mut targets: Vec<u32> = after.iter().map(|(_, t)| *t).collect();
    targets.sort_unstable();
    assert_eq!(targets, [2, 3]);
    // Every edge of a key removed and compacted: the key goes, the others stay.
    for (at, _) in edges(&g, v(0), l(0)) {
        remove(&mut g, v(0), l(0), p(at));
    }
    while g.compact(v(0), l(0).outgoing()).unwrap().progress() == Progress::Remaining {}
    check(&g);
    // A key the mixed bucket no longer holds reads as an empty view of it.
    assert!(out_bucket(&g, v(0), l(0)).is_none_or(|d| d.stored() == 0));
    let mut labels = Vec::new();
    g.edge_labels(v(0), Direction::Outgoing, &mut labels)
        .unwrap();
    assert_eq!(labels, [l(1), l(2)]);
    assert_eq!(edges(&g, v(0), l(2)), [(0, 1), (1, 2)]);
    check(&backing.open());
}

#[test]
fn a_key_moves_out_before_it_takes_a_value() {
    let backing = Backing::default();
    let mut g = backing.create(8);
    for label in 0..3 {
        insert(&mut g, v(0), l(label), v(1));
        insert(&mut g, v(0), l(label), v(2));
    }
    assert!(is_mixed(&g, v(0), l(1)));
    g.declare_width(l(1), width()).unwrap();
    assert_eq!(
        g.edge_value(out_ref(v(0), l(1), p(1))).unwrap(),
        Some(vec![0, 0])
    );
    assert!(
        g.set_edge_value(out_ref(v(0), l(1), p(1)), &[7, 8])
            .unwrap()
    );
    check(&g);
    assert!(!is_mixed(&g, v(0), l(1)));
    assert_eq!(edges(&g, v(0), l(1)), [(0, 1), (1, 2)]);
    assert_eq!(
        g.edge_value(out_ref(v(0), l(1), p(1))).unwrap(),
        Some(vec![7, 8])
    );
    // An insert with a value into a mixed key moves it out too.
    g.declare_width(l(2), width()).unwrap();
    g.add_edge(Edge::directed(v(0), l(2), v(3)).value(&[3, 4]))
        .unwrap();
    check(&g);
    assert!(!is_mixed(&g, v(0), l(2)));
    assert_eq!(edges(&g, v(0), l(2)), [(0, 1), (1, 2), (2, 3)]);
    // In a batch as well.
    g.declare_width(l(0), width()).unwrap();
    g.set_edge_values(&[EdgeValue::new(out_ref(v(0), l(0), p(0)), &[5, 6])])
        .unwrap();
    check(&g);
    assert_eq!(
        g.edge_value(out_ref(v(0), l(0), p(0))).unwrap(),
        Some(vec![5, 6])
    );
    check(&backing.open());
}

#[test]
fn a_new_key_of_a_label_with_values_gets_a_bucket_of_its_own() {
    let backing = Backing::default();
    let mut g = backing.create(8);
    for label in 0..3 {
        insert(&mut g, v(0), l(label), v(1));
    }
    assert!(has_mixed(&g, v(0)));
    g.declare_width(l(40), width()).unwrap();
    g.add_edge(Edge::directed(v(0), l(40), v(2)).value(&[1, 1]))
        .unwrap();
    check(&g);
    assert!(!is_mixed(&g, v(0), l(40)));
    // The list's filter, once in the page store, admits the mixed labels too.
    for label in [0, 1, 2, 40] {
        assert!(
            g.label_bucket_list_for(v(0), l(label)).unwrap().is_some(),
            "label {label}"
        );
    }
    check(&backing.open());
}

#[test]
fn self_loops_and_both_directions_share_the_mixed_bucket() {
    let backing = Backing::default();
    let mut g = backing.create(4);
    for label in 0..3 {
        g.add_edge(Edge::directed(v(0), l(label), v(0))).unwrap();
        g.add_edge(Edge::undirected(v(0), l(label), v(1))).unwrap();
        check(&g);
    }
    for label in 0..3 {
        assert_eq!(edges(&g, v(0), l(label)), [(0, 0)]);
        assert_eq!(edges_on(&g, v(0), l(label), Direction::Incoming), [(0, 0)]);
        assert_eq!(
            edges_on(&g, v(0), l(label), Direction::Undirected),
            [(0, 1)]
        );
    }
    assert!(has_mixed(&g, v(0)));
    check(&backing.open());
}

#[test]
fn deleting_a_node_detaches_its_mixed_edges() {
    let backing = Backing::default();
    let mut g = backing.create(6);
    for label in 0..4 {
        for target in 1..=2 {
            insert(&mut g, v(0), l(label), v(target));
            insert(&mut g, v(target), l(label), v(0));
        }
    }
    assert!(has_mixed(&g, v(0)));
    g.begin_delete(v(0)).unwrap();
    for _ in 0..1000 {
        let step = g.delete_step(v(0), NonZeroU32::new(3).unwrap()).unwrap();
        check(&g);
        if step.progress() == Progress::Done {
            break;
        }
    }
    for target in 1..=2 {
        for label in 0..4 {
            assert_eq!(edges(&g, v(target), l(label)), []);
        }
    }
    check(&backing.open());
}

#[test]
fn a_bulk_load_gathers_small_buckets_as_inserts_would() {
    let backing = Backing::default();
    let mut g = backing.create(8);
    g.declare_width(l(5), width()).unwrap();
    let load = [
        Edge::directed(v(0), l(1), v(1)),
        Edge::directed(v(0), l(3), v(2)),
        Edge::directed(v(0), l(5), v(2)).value(&[1, 2]),
        Edge::directed(v(0), l(3), v(4)),
        Edge::directed(v(0), l(7), v(3)),
    ];
    g.bulk_load(&load).unwrap();
    check(&g);
    assert!(has_mixed(&g, v(0)));
    for label in [1, 3, 7] {
        assert!(is_mixed(&g, v(0), l(label)), "label {label}");
    }
    assert!(
        !is_mixed(&g, v(0), l(5)),
        "a label with values keeps its own bucket"
    );
    assert_eq!(
        edges(&g, v(0), l(3)),
        [(0, 2), (1, 4)],
        "positions in input order"
    );
    assert_eq!(edges_on(&g, v(4), l(3), Direction::Incoming), [(0, 0)]);
    // A later insert goes on from the loaded positions.
    assert_eq!(insert(&mut g, v(0), l(3), v(5)), p(2));
    check(&g);
    check(&backing.open());
}
