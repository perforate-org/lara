//! What a node's record of the inline layout keeps of its buckets beyond listed entries: its only
//! bucket packed in, up to three slots, moved into a run when it outgrows them or another bucket
//! joins it; and beside a list in the page store, a map of its keys, so that a lookup of a key
//! the node has no bucket of reads no list, and one it has reads its entry alone.

use super::*;
use crate::node::label_bucket_list::Probe;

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
    one.add_edges(&placed(&edges, Placement::Append)).unwrap();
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

/// The outgoing bucket key of `label`.
fn key(label: u16) -> LabelBucketKey {
    LabelBucketKey {
        label: l(label),
        direction: Direction::Outgoing,
    }
}

/// Whether `x`'s record's filter admits a lookup of its outgoing `label` bucket into its list.
fn admits(g: &InlineGraph, x: NodeId, label: EdgeLabel) -> bool {
    let key = LabelBucketKey {
        label,
        direction: Direction::Outgoing,
    };
    g.label_bucket_list_for(x, key).unwrap().is_some()
}

#[test]
fn a_list_in_the_page_store_admits_only_its_labels() {
    let backing = Backing::default();
    let mut g: InlineGraph = backing.create_as(4);
    for label in [1, 2, 3] {
        insert(&mut g, v(0), l(label), v(1));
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
    // The map is exact while every label is below 32: 33, of 1's bit, is ruled out too, and
    // each label's lookup reads its entry alone.
    assert!(!admits(&g, v(0), l(33)));
    assert_eq!(out_bucket(&g, v(0), l(33)), None);
    for label in [1, 2, 3] {
        assert!(matches!(
            g.label_bucket_list_for(v(0), key(label)).unwrap(),
            Some(Probe::Entry(_))
        ));
    }
    // The filter survives a reopen.
    let reopened: InlineGraph = backing.open_as();
    assert!(!admits(&reopened, v(0), l(4)));
    assert!(admits(&reopened, v(0), l(2)));
}

#[test]
fn a_removed_label_leaves_an_exact_map_and_a_large_one_makes_it_covering() {
    let backing = Backing::default();
    let mut g: InlineGraph = backing.create_as(4);
    let at: Vec<Position> = [1, 2, 3, 4]
        .map(|label| insert(&mut g, v(0), l(label), v(1)))
        .to_vec();
    assert_eq!(remove(&mut g, v(0), l(2), at[1]), Some(1));
    g.compact(v(0), l(2).outgoing()).unwrap();
    check(&g);
    assert!(!admits(&g, v(0), l(2)));
    assert!(out_bucket(&g, v(0), l(3)).is_some());
    // 40 shares 8's bit: the map only covers the list from now on, and a lookup searches it.
    insert(&mut g, v(0), l(40), v(2));
    check(&g);
    assert!(admits(&g, v(0), l(40)));
    assert!(out_bucket(&g, v(0), l(40)).is_some());
    assert!(admits(&g, v(0), l(8)));
    assert_eq!(out_bucket(&g, v(0), l(8)), None);
    assert!(!admits(&g, v(0), l(5)));
    assert!(matches!(
        g.label_bucket_list_for(v(0), key(3)).unwrap(),
        Some(Probe::List(_))
    ));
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

#[test]
fn an_exact_map_places_every_key_of_every_direction() {
    let backing = Backing::default();
    let mut g: InlineGraph = backing.create_as(4);
    for label in [31, 0, 5, 30] {
        g.add_edge(Edge::undirected(v(0), l(label), v(2))).unwrap();
        g.add_edge(Edge::directed(v(1), l(label), v(0))).unwrap();
        g.add_edge(Edge::directed(v(0), l(label), v(3))).unwrap();
        // `check` looks every bucket of every node up through its record's map.
        check(&g);
        // A flat list's entries are placed; a tiered one's (past 8 entries in tests) are not.
        let placed = matches!(
            g.label_bucket_list_for(v(0), key(label)).unwrap(),
            Some(Probe::Entry(_))
        );
        assert_eq!(placed, label == 31 || label == 0, "label {label}");
    }
}
