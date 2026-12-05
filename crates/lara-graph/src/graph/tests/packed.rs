//! A node's only bucket packed into its record of the inline layout: up to three slots, moved
//! into a run when it outgrows them or another bucket joins it.

use super::*;
use crate::node::layout::Inline;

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
        Some(Descriptor::Run(_) | Descriptor::Paged(_)) | None => None,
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
    for joining in [
        Edge::directed(v(7), l(0), v(0)),
        Edge::directed(v(0), l(1), v(7)),
        Edge::undirected(v(0), l(0), v(7)),
        Edge::directed(v(0), l(0), v(0)),
    ] {
        let backing = Backing::default();
        let mut g: InlineGraph = backing.create_as(8);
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
