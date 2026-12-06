//! What a node's record of the inline layout keeps of its buckets beyond listed entries: its only
//! bucket packed in, up to three slots, moved into a run when it outgrows them or another bucket
//! joins it; and beside a list in the page store, a filter of its labels, so that a lookup of a
//! label the node has no bucket of reads no list.

use super::*;

type InlineGraph = Graph<VecMemory, Inline>;

/// Whether `x`'s buckets are all in its record: its list owns no extent.
fn in_record(g: &InlineGraph, x: NodeId) -> bool {
    g.label_bucket_list(x)
        .unwrap()
        .is_some_and(|list| list.first_extent().is_none())
}

fn tiny_len(d: Option<Descriptor>) -> Option<u32> {
    match d {
        Some(d @ Descriptor::Tiny(_)) => Some(d.stored()),
        Some(Descriptor::Run(_) | Descriptor::Paged(_) | Descriptor::Mixed(_)) | None => None,
    }
}

#[test]
fn a_lone_bucket_packs_its_slots_in_its_record_then_moves_to_a_run() {
    let backing = Backing::default();
    let mut g: InlineGraph = backing.create_as(8);
    for i in 1..=u32::try_from(PACKED_SLOTS).unwrap() {
        assert_eq!(insert(&mut g, v(0), l(0), v(i)), p(i - 1));
        assert_eq!(tiny_len(out_bucket(&g, v(0), l(0))), Some(i));
        assert!(in_record(&g, v(0)));
        check(&g);
    }
    // The packed bucket survives a reopen.
    let reopened: InlineGraph = backing.open_as();
    assert_eq!(tiny_len(out_bucket(&reopened, v(0), l(0))), Some(3));
    insert(&mut g, v(0), l(0), v(4));
    assert!(matches!(
        out_bucket(&g, v(0), l(0)),
        Some(Descriptor::Run(_))
    ));
    assert_eq!(
        edges(&g, v(0), l(0)),
        (1..=4).map(|i| (i - 1, i)).collect::<Vec<_>>()
    );
    check(&g);
}

#[test]
fn a_packed_bucket_moves_to_a_run_when_another_bucket_joins_it() {
    // Of another label, one with values: a label without would gather both into a mixed bucket.
    for joining in [
        Edge::directed(v(7), l(0), v(0)),
        Edge::directed(v(0), l(1), v(7)).value(&[0]),
        Edge::undirected(v(0), l(0), v(7)),
        Edge::directed(v(0), l(0), v(0)),
    ] {
        let backing = Backing::default();
        let mut g: InlineGraph = backing.create_as(8);
        g.declare_width(l(1), Width::new(1).unwrap()).unwrap();
        for i in 1..=3 {
            insert(&mut g, v(0), l(0), v(i));
        }
        assert_eq!(tiny_len(out_bucket(&g, v(0), l(0))), Some(3));
        g.add_edge(joining).unwrap();
        check(&g);
        let out = edges(&g, v(0), l(0));
        assert_eq!(&out[..3], &[(0, 1), (1, 2), (2, 3)], "{joining:?}");
        assert!(
            matches!(out_bucket(&g, v(0), l(0)), Some(Descriptor::Run(_))),
            "{joining:?}"
        );
    }
}

#[test]
fn a_packed_bucket_keeps_positions_through_removals() {
    let backing = Backing::default();
    let mut g: InlineGraph = backing.create_as(8);
    for i in 1..=3 {
        insert(&mut g, v(0), l(0), v(i));
    }
    assert_eq!(remove(&mut g, v(0), l(0), p(1)), Some(2));
    check(&g);
    assert_eq!(edges(&g, v(0), l(0)), vec![(0, 1), (2, 3)]);
    assert!(in_record(&g, v(0)));
    for i in [0, 2] {
        remove(&mut g, v(0), l(0), p(i));
    }
    check(&g);
    assert_eq!(edges(&g, v(0), l(0)), Vec::new());
}

#[test]
fn bulk_load_packs_a_lone_bucket() {
    let edges: Vec<Edge<'_>> = (1..=3)
        .map(|i| Edge::directed(v(0), l(0), v(i)))
        .chain((7..=9).map(|i| Edge::undirected(v(6), l(2), v(i))))
        .collect();
    let mut one: InlineGraph = Backing::default().create_as(10);
    let mut bulk: InlineGraph = Backing::default().create_as(10);
    one.add_edges_with(&edges, Placement::Append).unwrap();
    bulk.bulk_load(&edges).unwrap();
    check(&one);
    check(&bulk);
    for g in [&one, &bulk] {
        assert_eq!(tiny_len(out_bucket(g, v(0), l(0))), Some(3));
        assert!(in_record(g, v(0)) && in_record(g, v(6)));
    }
    for node in 0..10 {
        for direction in [
            Direction::Outgoing,
            Direction::Incoming,
            Direction::Undirected,
        ] {
            for label in [0, 2] {
                assert_eq!(
                    edges_on(&one, v(node), l(label), direction),
                    edges_on(&bulk, v(node), l(label), direction),
                );
            }
        }
    }
}

/// Inserts `from -[label]-> to` with a one-byte value, declaring the width: a label with values
/// is never mixed, so each such label keeps a bucket of its own.
fn insert_valued(g: &mut InlineGraph, from: NodeId, label: EdgeLabel, to: NodeId) -> Position {
    g.declare_width(label, Width::new(1).unwrap()).unwrap();
    g.add_edge(Edge::directed(from, label, to).value(&[0]))
        .unwrap()
        .canonical()
        .position()
}

/// Whether `x`'s record's filter admits a lookup of `label` into its list.
fn admits(g: &InlineGraph, x: NodeId, label: EdgeLabel) -> bool {
    g.label_bucket_list_for(x, label).unwrap().is_some()
}

#[test]
fn a_list_in_the_page_store_admits_only_its_labels() {
    let backing = Backing::default();
    let mut g: InlineGraph = backing.create_as(4);
    for label in [1, 2, 3] {
        insert_valued(&mut g, v(0), l(label), v(1));
    }
    check(&g);
    assert!(
        g.label_bucket_list(v(0))
            .unwrap()
            .unwrap()
            .first_extent()
            .is_some()
    );
    for label in [1, 2, 3] {
        assert!(admits(&g, v(0), l(label)));
    }
    assert!(!admits(&g, v(0), l(4)));
    assert_eq!(out_bucket(&g, v(0), l(4)), None);
    // A label of the same bit, 33 for 1, passes the filter and is looked up in the list.
    assert!(admits(&g, v(0), l(33)));
    assert_eq!(out_bucket(&g, v(0), l(33)), None);
    // The filter survives a reopen.
    let reopened: InlineGraph = backing.open_as();
    assert!(!admits(&reopened, v(0), l(4)));
    assert!(admits(&reopened, v(0), l(2)));
}

#[test]
fn a_removed_label_may_stay_in_the_filter_and_a_new_one_joins_it() {
    let backing = Backing::default();
    let mut g: InlineGraph = backing.create_as(4);
    let at: Vec<Position> = [1, 2, 3]
        .map(|label| insert_valued(&mut g, v(0), l(label), v(1)))
        .to_vec();
    assert_eq!(remove(&mut g, v(0), l(2), at[1]), Some(1));
    check(&g);
    insert_valued(&mut g, v(0), l(40), v(2));
    check(&g);
    assert!(admits(&g, v(0), l(40)));
    assert!(out_bucket(&g, v(0), l(40)).is_some());
    assert!(!admits(&g, v(0), l(5)));
}

#[test]
fn batched_reads_skip_labels_the_filter_rules_out() {
    let backing = Backing::default();
    let mut g: InlineGraph = backing.create_as(8);
    for x in 0..4 {
        for label in [1, 2, 3] {
            insert(&mut g, v(x), l(label), v(x + 4));
        }
    }
    insert(&mut g, v(1), l(7), v(6));
    let nodes: Vec<NodeId> = (0..4).map(v).collect();
    let mut seen = Vec::new();
    let mut batch = g.read_batch();
    let none = batch.visit_neighbors_each(&nodes, l(7).outgoing(), Order::Ascending, |x, e| {
        seen.push((x.index(), e.node().index()));
        ControlFlow::<()>::Continue(())
    });
    assert_eq!(none, Ok(None));
    assert_eq!(seen, vec![(1, 6)]);
}
