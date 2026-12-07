//! Batched writes (`add_nodes`, `add_edges`, `remove_edges`, `bulk_load`) against the same
//! writes one by one, and their checks before writing.

use super::*;

#[test]
fn remove_edges_matches_one_by_one() {
    let mut batch_graph = Backing::default().create(6);
    let mut loop_graph = Backing::default().create(6);
    for g in [&mut batch_graph, &mut loop_graph] {
        insert(g, v(0), l(0), v(1));
        insert(g, v(0), l(0), v(1));
        insert(g, v(0), l(0), v(2));
        insert(g, v(0), l(0), v(3));
        insert(g, v(0), l(1), v(4));
    }
    let halves = [
        out_ref(v(0), l(0), p(0)),
        out_ref(v(0), l(0), p(2)),
        out_ref(v(0), l(0), p(1)),
        out_ref(v(0), l(1), p(0)),
    ];
    let batch = batch_graph.remove_edges(&halves).unwrap();
    let one_by_one: Vec<Removal> = halves
        .iter()
        .map(|&half| loop_graph.remove_edge(half).unwrap())
        .collect();
    assert_eq!(batch, one_by_one);
    assert_eq!(batch_graph.degree(v(0), l(0).outgoing()), Ok(1));
    assert_eq!(batch_graph.degree(v(0), l(1).outgoing()), Ok(0));
    check(&batch_graph);
}

#[test]
fn remove_edges_checks_all_nodes_before_writing() {
    let backing = Backing::default();
    let mut g = backing.create(4);
    insert(&mut g, v(0), l(0), v(1));
    insert(&mut g, v(0), l(0), v(2));
    let halves = [out_ref(v(0), l(0), p(0)), out_ref(v(9), l(0), p(0))];
    let error = g.remove_edges(&halves).unwrap_err();
    assert_eq!(error.index(), 1);
    assert_eq!(*error.error(), Error::UnknownNode(v(9)));
    assert_eq!(g.degree(v(0), l(0).outgoing()), Ok(2));
    assert_eq!(g.degree(v(1), l(0).incoming()), Ok(1));
    check(&g);
}

#[test]
fn remove_edges_reports_an_already_removed_edge_as_absent() {
    let backing = Backing::default();
    let mut g = backing.create(3);
    insert(&mut g, v(0), l(0), v(1));
    let half = out_ref(v(0), l(0), p(0));
    let first = g.remove_edges(&[half]).unwrap();
    let second = g.remove_edges(&[half]).unwrap();
    assert!(matches!(first.as_slice(), [Removal::Removed(_)]));
    assert_eq!(second, [Removal::Absent]);
    check(&g);
}

#[test]
fn add_nodes_adds_consecutive_ids() {
    let backing = Backing::default();
    let mut g = backing.create(1);
    let first = g.add_nodes(NonZeroU32::new(3).unwrap(), &[]).unwrap();
    assert_eq!(first.first(), v(1));
    assert_eq!(g.node_count(), 4);
    for node in 1..=3 {
        assert_eq!(g.node_state(v(node)).unwrap(), NodeState::Live);
    }
    insert(&mut g, v(3), l(0), v(1));
    assert_eq!(g.degree(v(3), l(0).outgoing()).unwrap(), 1);
}

#[test]
fn add_nodes_rejects_an_id_overflow_without_adding() {
    let backing = Backing::default();
    let mut g = backing.create(0);
    assert_eq!(
        g.add_nodes(NonZeroU32::MAX, &[]),
        Err(Error::AddressSpaceExhausted)
    );
    assert_eq!(g.node_count(), 0);
}

#[test]
fn add_edges_inserts_each_directed_edge() {
    let backing = Backing::default();
    let mut g = backing.create(5);
    let specs = [
        Edge::directed(v(0), l(0), v(1)),
        Edge::directed(v(0), l(0), v(2)),
        Edge::directed(v(0), l(1), v(3)),
    ];
    let halves = g.add_edges(&specs).unwrap();
    assert_eq!(halves.len(), 3);
    assert_eq!(g.other_end(halves[0].canonical()).unwrap(), Some(v(1)));
    assert_eq!(g.degree(v(0), l(0).outgoing()).unwrap(), 2);
    assert_eq!(g.degree(v(0), l(1).outgoing()).unwrap(), 1);
    assert_eq!(g.degree(v(1), l(0).incoming()).unwrap(), 1);
}

#[test]
fn add_edges_reuses_a_repeated_target() {
    let backing = Backing::default();
    let mut g = backing.create(3);
    let specs = [
        Edge::directed(v(0), l(0), v(1)),
        Edge::directed(v(0), l(0), v(2)),
        Edge::directed(v(0), l(0), v(1)),
    ];
    let halves = g.add_edges(&specs).unwrap();
    assert_eq!(halves.len(), 3);
    assert_eq!(g.degree(v(0), l(0).outgoing()).unwrap(), 3);
    assert_eq!(g.degree(v(1), l(0).incoming()).unwrap(), 2);
    assert_eq!(g.degree(v(2), l(0).incoming()).unwrap(), 1);
}

#[test]
fn add_edges_carries_directed_undirected_and_self_loops() {
    let backing = Backing::default();
    let mut g = backing.create(3);
    let specs = [
        Edge::directed(v(0), l(0), v(1)),
        Edge::undirected(v(0), l(1), v(2)),
        Edge::directed(v(0), l(0), v(1)),
        Edge::undirected(v(2), l(2), v(2)),
    ];
    let halves = g.add_edges(&specs).unwrap();
    assert_eq!(halves.len(), 4);
    assert_eq!(halves[3].canonical(), halves[3].other());
    assert_eq!(g.degree(v(0), l(0).outgoing()).unwrap(), 2);
    assert_eq!(g.degree(v(0), l(1).undirected()).unwrap(), 1);
    assert_eq!(g.degree(v(2), l(1).undirected()).unwrap(), 1);
    assert_eq!(g.degree(v(2), l(2).undirected()).unwrap(), 1);
}

#[test]
fn add_edges_caches_an_undirected_hub() {
    let backing = Backing::default();
    let mut g = backing.create(3);
    let specs = [
        Edge::undirected(v(0), l(0), v(1)),
        Edge::undirected(v(0), l(0), v(2)),
        Edge::undirected(v(0), l(0), v(1)),
    ];
    let halves = g.add_edges(&specs).unwrap();
    assert_eq!(halves.len(), 3);
    assert_eq!(g.degree(v(0), l(0).undirected()).unwrap(), 3);
    assert_eq!(g.degree(v(1), l(0).undirected()).unwrap(), 2);
    assert_eq!(g.degree(v(2), l(0).undirected()).unwrap(), 1);
}

#[test]
fn add_edges_invalidates_a_target_that_gains_a_bucket() {
    let backing = Backing::default();
    let mut g = backing.create(3);
    let specs = [
        Edge::directed(v(0), l(0), v(1)),
        Edge::directed(v(2), l(1), v(1)),
        Edge::directed(v(0), l(0), v(1)),
    ];
    let halves = g.add_edges(&specs).unwrap();
    assert_eq!(halves.len(), 3);
    assert_eq!(g.degree(v(1), l(0).incoming()).unwrap(), 2);
    assert_eq!(g.degree(v(1), l(1).incoming()).unwrap(), 1);
}

#[test]
fn add_edges_reuses_paged_holes_from_a_cursor() {
    let backing = Backing::default();
    let mut g = backing.create(1537);
    for target in 1..=1024 {
        insert(&mut g, v(0), l(0), v(target));
    }
    for position in (0..1024).step_by(2) {
        g.remove_edge(EdgeRef::new(v(0), l(0).outgoing(), Position::new(position)))
            .unwrap();
    }
    let specs: Vec<Edge<'_>> = (1025..=1536)
        .map(|target| Edge::directed(v(0), l(0), v(target)))
        .collect();
    g.add_edges(&specs).unwrap();
    assert_eq!(g.degree(v(0), l(0).outgoing()).unwrap(), 1024);
    for target in 1..=1024 {
        let want = u32::from(target % 2 == 0);
        assert_eq!(g.degree(v(target), l(0).incoming()).unwrap(), want);
    }
    for target in 1025..=1536 {
        assert_eq!(g.degree(v(target), l(0).incoming()).unwrap(), 1);
    }
}

#[test]
fn add_edges_checks_all_endpoints_before_writing() {
    let backing = Backing::default();
    let mut g = backing.create(2);
    let specs = [
        Edge::directed(v(0), l(0), v(1)),
        Edge::directed(v(0), l(0), v(9)),
    ];
    let error = g.add_edges(&specs).unwrap_err();
    assert_eq!(error.index(), 1);
    assert_eq!(*error.error(), Error::UnknownNode(v(9)));
    assert_eq!(g.degree(v(0), l(0).outgoing()).unwrap(), 0);
    assert_eq!(g.degree(v(1), l(0).incoming()).unwrap(), 0);
}

#[test]
fn add_edges_checks_value_lengths_before_writing() {
    let backing = Backing::default();
    let mut g = backing.create(2);
    g.declare_width(l(0), Width::new(2).unwrap()).unwrap();
    let specs = [
        Edge::directed(v(0), l(0), v(1)).value(&[1, 2]),
        Edge::directed(v(0), l(0), v(1)).value(&[1]),
    ];
    let error = g.add_edges(&specs).unwrap_err();
    assert_eq!(error.index(), 1);
    assert!(matches!(error.error(), Error::WrongValueLength { .. }));
    assert_eq!(g.degree(v(0), l(0).outgoing()).unwrap(), 0);
}

#[test]
fn add_edges_large_batch_indexes_every_block() {
    let backing = Backing::default();
    let mut g = backing.create(2049);
    let specs: Vec<Edge<'_>> = (1..=2048)
        .map(|target| Edge::directed(v(0), l(0), v(target)))
        .collect();
    g.add_edges(&specs).unwrap();
    check(&g);
}

#[test]
fn add_edges_keeps_a_cache_per_from_node() {
    let backing = Backing::default();
    let mut g = backing.create(4);
    let specs = [
        Edge::directed(v(0), l(0), v(1)),
        Edge::directed(v(2), l(0), v(3)),
    ];
    g.add_edges(&specs).unwrap();
    assert_eq!(g.degree(v(0), l(0).outgoing()).unwrap(), 1);
    assert_eq!(g.degree(v(2), l(0).outgoing()).unwrap(), 1);
    assert_eq!(g.degree(v(1), l(0).incoming()).unwrap(), 1);
    assert_eq!(g.degree(v(3), l(0).incoming()).unwrap(), 1);
    check(&g);
}

#[test]
fn bulk_load_matches_add_edges() {
    let edges: Vec<Edge<'_>> = (1..=1500)
        .map(|target| Edge::directed(v(0), l(0), v(target)))
        .chain([
            Edge::undirected(v(1), l(1), v(2)),
            Edge::directed(v(3), l(1), v(3)),
            Edge::undirected(v(4), l(1), v(4)),
        ])
        .collect();
    let mut one = Backing::default().create(1502);
    let mut bulk = Backing::default().create(1502);
    one.add_edges(&placed(&edges, Placement::Append)).unwrap();
    bulk.bulk_load(&edges).unwrap();
    check(&one);
    check(&bulk);
    for node in 0..1502 {
        for label in 0..2 {
            for direction in [
                Direction::Outgoing,
                Direction::Incoming,
                Direction::Undirected,
            ] {
                assert_eq!(
                    edges_on(&one, v(node), l(label), direction),
                    edges_on(&bulk, v(node), l(label), direction),
                    "node {node} label {label} {direction:?}"
                );
            }
        }
    }
}

/// Labels spread over more than bulk load groups by, and over fewer, in mixed input order: the
/// buckets and each edge's halves match edge-at-a-time adds either way.
#[test]
fn bulk_load_matches_add_edges_across_many_labels() {
    for labels in [3u16, 20] {
        let edges: Vec<Edge<'_>> = (0..600u32)
            .map(|i| {
                let label = l(u16::try_from(i * 7 % u32::from(labels)).unwrap_or(0));
                let (from, to) = (v(i * 13 % 40), v(i * 29 % 40));
                if i % 5 == 0 {
                    Edge::undirected(from, label, to)
                } else {
                    Edge::directed(from, label, to)
                }
            })
            .collect();
        let mut one = Backing::default().create(40);
        let mut bulk = Backing::default().create(40);
        let added = one.add_edges(&placed(&edges, Placement::Append)).unwrap();
        let loaded = bulk.bulk_load(&edges).unwrap();
        check(&one);
        check(&bulk);
        assert_eq!(added, loaded, "{labels} labels");
        for node in 0..40 {
            for label in 0..labels {
                for direction in [
                    Direction::Outgoing,
                    Direction::Incoming,
                    Direction::Undirected,
                ] {
                    assert_eq!(
                        edges_on(&one, v(node), l(label), direction),
                        edges_on(&bulk, v(node), l(label), direction),
                        "{labels} labels: node {node} label {label} {direction:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn bulk_load_refuses_a_graph_with_edges() {
    let backing = Backing::default();
    let mut g = backing.create(2);
    insert(&mut g, v(0), l(0), v(1));
    let error = g
        .bulk_load(&[Edge::directed(v(0), l(0), v(1))])
        .unwrap_err();
    assert_eq!(error, Error::NotEmpty);
}

#[test]
fn bulk_load_keeps_deleting_and_deleted_nodes_as_they_were() {
    let backing = Backing::default();
    let mut g = backing.create(4);
    g.begin_delete(v(2)).unwrap();
    g.begin_delete(v(3)).unwrap();
    g.delete_step(v(3), NonZeroU32::MIN).unwrap();
    assert_eq!(g.node_state(v(3)), Ok(NodeState::Deleted));
    g.bulk_load(&[Edge::directed(v(0), l(0), v(1))]).unwrap();
    assert_eq!(g.node_state(v(2)), Ok(NodeState::Deleting));
    assert_eq!(g.node_state(v(3)), Ok(NodeState::Deleted));
    assert_eq!(g.node_state(v(0)), Ok(NodeState::Live));
    check(&g);
    check(&backing.open());
}

#[test]
fn a_bulk_load_that_runs_out_of_memory_changes_nothing() {
    // Enough hubs that their buckets fill pages before the memory does.
    let edges: Vec<Edge<'_>> = (0..8)
        .flat_map(|hub| (8..2000).map(move |small| Edge::directed(v(hub), l(0), v(small))))
        .collect();
    let backing = Backing::default();
    let mut g = backing.create(2000);
    let memory = &backing.memories[1];
    memory.cap(memory.size());
    let capacity = u32::try_from(memory.size() * (PAGE_SIZE / 4096)).unwrap();
    let mut held = Vec::new();
    while capacity - g.pages.minted() > 8 {
        held.push(g.pages.allocate(ByteClass::PAGE).unwrap());
    }
    let error = g.bulk_load(&edges);
    assert!(matches!(error, Err(Error::OutOfMemory(_))), "{error:?}");
    for extent in held {
        g.pages.release(extent);
    }
    check(&g);
    assert_eq!(g.degree(v(0), l(0).outgoing()), Ok(0));
    memory.cap(u64::MAX);
    g.bulk_load(&edges).unwrap();
    check(&g);
}

#[test]
fn bulk_load_writes_values() {
    let values: Vec<Vec<u8>> = (0..1500u32)
        .map(|i| vec![u8::try_from(i % 251).unwrap_or(0); 4])
        .collect();
    let edges: Vec<Edge<'_>> = (1..=1500)
        .map(|target| {
            Edge::directed(v(0), l(0), v(target))
                .value(&values[usize::try_from(target - 1).unwrap_or(0)])
        })
        .collect();
    let mut one = Backing::default().create(1501);
    let mut bulk = Backing::default().create(1501);
    one.declare_width(l(0), Width::new(4).unwrap()).unwrap();
    bulk.declare_width(l(0), Width::new(4).unwrap()).unwrap();
    let one_halves = one.add_edges(&placed(&edges, Placement::Append)).unwrap();
    let bulk_halves = bulk.bulk_load(&edges).unwrap();
    check(&one);
    check(&bulk);
    for (a, b) in one_halves.iter().zip(bulk_halves.iter()) {
        assert_eq!(a.canonical().node(), b.canonical().node(), "canonical node");
        assert_eq!(
            a.canonical().position(),
            b.canonical().position(),
            "canonical position"
        );
        assert_eq!(
            value_of(&one, a.canonical()).unwrap(),
            value_of(&bulk, b.canonical()).unwrap(),
            "value"
        );
    }
}

/// Hubs with an index, three of them, one with holes; every edge in and out of a hub.
fn indexed_hubs() -> TestGraph {
    let mut g = Backing::default().create(2400);
    let mut setup = Vec::new();
    for hub in 0..3 {
        for small in 3..2300 {
            setup.push(Edge::directed(v(hub), l(0), v(small)));
            setup.push(Edge::directed(v(small), l(0), v(hub)));
        }
    }
    g.add_edges(&placed(&setup, Placement::Append)).unwrap();
    for position in (0..600).step_by(3) {
        g.remove_edge(EdgeRef::new(v(0), l(0).outgoing(), Position::new(position)))
            .unwrap();
    }
    g
}

/// A batch through hubs with an index, between them and beside small buckets: each edge where
/// one by one puts it, the hubs' headers written once the batch is done.
#[test]
fn add_edges_through_indexed_hubs_matches_one_by_one() {
    let edges: Vec<Edge<'_>> = (0..900u32)
        .map(|i| {
            let hub = v(i % 3);
            let small = v(2300 + i % 97);
            match i % 7 {
                0 => Edge::directed(hub, l(0), v((i + 1) % 3)),
                1 | 2 => Edge::directed(small, l(0), hub),
                3 => Edge::directed(small, l(0), v(2300 + (i * 5) % 97)),
                _ => Edge::directed(hub, l(0), small),
            }
        })
        .collect();
    let mut batch = indexed_hubs();
    let mut one = indexed_hubs();
    let batched = batch.add_edges(&edges).unwrap();
    let one_by_one: Vec<Halves> = edges.iter().map(|&e| one.add_edge(e).unwrap()).collect();
    assert_eq!(batched, one_by_one);
    check(&batch);
    for node in 0..2400 {
        for direction in [Direction::Outgoing, Direction::Incoming] {
            assert_eq!(
                edges_on(&batch, v(node), l(0), direction),
                edges_on(&one, v(node), l(0), direction),
                "node {node} {direction:?}"
            );
        }
    }
}

/// A batch that fails partway through hubs with an index leaves the edges before the failure
/// in, the hubs' headers written.
#[test]
fn add_edges_failing_beside_indexed_hubs_keeps_the_prefix() {
    let mut g = indexed_hubs();
    let gone = v(2399);
    g.begin_delete(gone).unwrap();
    let edges: Vec<Edge<'_>> = (0..40u32)
        .map(|i| Edge::directed(v(2300 + i), l(0), v(i % 3)))
        .chain([Edge::directed(gone, l(0), v(0))])
        .collect();
    let error = g.add_edges(&edges).unwrap_err();
    assert_eq!(error.index(), 40);
    assert_eq!(*error.error(), Error::Deleting(gone));
    for hub in 0..3 {
        assert_eq!(
            g.degree(v(hub), l(0).incoming()).unwrap(),
            2297 + 14 - u32::from(hub > 0)
        );
    }
    check(&g);
}

/// A batch whose targets repeat keeps the last source's bucket: the next source, another node,
/// must not take it for its own.
#[test]
fn add_edges_with_a_repeated_target_keeps_each_source_apart() {
    let backing = Backing::default();
    let mut g = backing.create(4);
    g.declare_width(l(0), Width::new(4).unwrap()).unwrap();
    let (a, b, hub, c) = (v(0), v(1), v(2), v(3));
    g.add_edge(Edge::directed(a, l(0), c).value(&[9; 4]))
        .unwrap();
    g.add_edges(&[
        Edge::directed(a, l(0), hub).value(&[1; 4]),
        Edge::directed(b, l(0), hub).value(&[2; 4]),
    ])
    .unwrap();
    check(&g);
    assert_eq!(g.degree(a, l(0).outgoing()).unwrap(), 2);
    assert_eq!(g.degree(b, l(0).outgoing()).unwrap(), 1);
}

/// A directed self-loop's in-half can add a bucket and move its node's list after the out-half
/// kept its place: the batch must not reuse that place for the next edge.
#[test]
fn add_edges_forgets_a_place_a_directed_self_loop_moved() {
    let backing = Backing::default();
    let mut g = backing.create(4);
    g.declare_width(l(0), Width::new(4).unwrap()).unwrap();
    let u = v(0);
    g.add_edge(Edge::directed(u, l(0), v(1)).value(&[9; 4]))
        .unwrap();
    g.add_edges(&[
        Edge::directed(u, l(0), u).value(&[1; 4]),
        Edge::directed(u, l(0), v(2)).value(&[2; 4]),
        Edge::directed(u, l(0), v(3)).value(&[3; 4]),
    ])
    .unwrap();
    check(&g);
    assert_eq!(g.degree(u, l(0).outgoing()).unwrap(), 4);
    assert_eq!(g.degree(u, l(0).incoming()).unwrap(), 1);
}

/// The same in a batch of both kinds.
#[test]
fn add_edges_of_both_kinds_forgets_a_place_a_directed_self_loop_moved() {
    let backing = Backing::default();
    let mut g = backing.create(4);
    let u = v(0);
    g.add_edge(Edge::directed(u, l(0), v(1))).unwrap();
    g.add_edges(&[
        Edge::directed(u, l(0), u),
        Edge::undirected(v(2), l(1), v(3)),
        Edge::directed(u, l(0), v(2)),
        Edge::directed(u, l(0), v(3)),
    ])
    .unwrap();
    check(&g);
    assert_eq!(g.degree(u, l(0).outgoing()).unwrap(), 4);
    assert_eq!(g.degree(u, l(0).incoming()).unwrap(), 1);
}

/// The halves of an undirected edge on `x`'s side.
fn undirected_on(halves: Halves, x: NodeId) -> EdgeRef {
    if halves.canonical().node() == x {
        halves.canonical()
    } else {
        halves.other()
    }
}

/// A path `0 - 1 - 2` removed in one batch, the second edge given by its half on `1`: the batch
/// must see the first removal's change to `1`'s bucket, not read the bucket as it was.
#[test]
fn remove_edges_along_a_path_sees_its_own_changes() {
    let backing = Backing::default();
    let mut g = backing.create(3);
    let first = g.add_edge(Edge::undirected(v(0), l(0), v(1))).unwrap();
    let second = g.add_edge(Edge::undirected(v(1), l(0), v(2))).unwrap();
    let removed = g
        .remove_edges(&[undirected_on(first, v(0)), undirected_on(second, v(1))])
        .unwrap();
    assert!(removed.iter().all(|r| matches!(r, Removal::Removed(_))));
    check(&g);
    for x in 0..3 {
        assert_eq!(g.degree(v(x), l(0).undirected()), Ok(0), "node {x}");
    }
}

/// Parallel edges between two nodes, removed in one batch from alternating ends.
#[test]
fn remove_edges_of_parallel_edges_from_both_ends() {
    let backing = Backing::default();
    let mut g = backing.create(2);
    let first = g.add_edge(Edge::undirected(v(0), l(0), v(1))).unwrap();
    let second = g.add_edge(Edge::undirected(v(0), l(0), v(1))).unwrap();
    let removed = g
        .remove_edges(&[undirected_on(first, v(0)), undirected_on(second, v(1))])
        .unwrap();
    assert!(removed.iter().all(|r| matches!(r, Removal::Removed(_))));
    check(&g);
    assert_eq!(g.degree(v(0), l(0).undirected()), Ok(0));
    assert_eq!(g.degree(v(1), l(0).undirected()), Ok(0));
}

/// Two parallel undirected self-loops removed in one batch.
#[test]
fn remove_edges_of_parallel_undirected_self_loops() {
    let backing = Backing::default();
    let mut g = backing.create(1);
    let u = v(0);
    let first = g.add_edge(Edge::undirected(u, l(0), u)).unwrap();
    let second = g.add_edge(Edge::undirected(u, l(0), u)).unwrap();
    let removed = g
        .remove_edges(&[first.canonical(), second.canonical()])
        .unwrap();
    assert!(removed.iter().all(|r| matches!(r, Removal::Removed(_))));
    check(&g);
    assert_eq!(g.degree(u, l(0).undirected()), Ok(0));
}

/// An undirected self-loop's value, then a value on another edge into the same bucket: the
/// second write must build on the first's bucket, not on the bucket as it was.
#[test]
fn set_edge_values_after_a_self_loop_keeps_its_value() {
    let backing = Backing::default();
    let mut g = backing.create(3);
    let (b, c) = (v(1), v(2));
    let looped = g.add_edge(Edge::undirected(b, l(0), b)).unwrap();
    let edge = g.add_edge(Edge::undirected(c, l(0), b)).unwrap();
    g.declare_width(l(0), Width::new(4).unwrap()).unwrap();
    let written = g
        .set_edge_values(&[
            EdgeValue::new(looped.canonical(), &[1, 2, 3, 4]),
            EdgeValue::new(undirected_on(edge, c), &[5, 6, 7, 8]),
        ])
        .unwrap();
    assert_eq!(written, [true, true]);
    check(&g);
    assert_eq!(value_of(&g, looped.canonical()), Ok(Some(vec![1, 2, 3, 4])));
    assert_eq!(
        value_of(&g, undirected_on(edge, b)),
        Ok(Some(vec![5, 6, 7, 8]))
    );
}

/// Values along a path `0 - 1 - 2`, the second edge given by its half on `1`.
#[test]
fn set_edge_values_along_a_path_keeps_each_value() {
    let backing = Backing::default();
    let mut g = backing.create(3);
    let first = g.add_edge(Edge::undirected(v(0), l(0), v(1))).unwrap();
    let second = g.add_edge(Edge::undirected(v(1), l(0), v(2))).unwrap();
    g.declare_width(l(0), Width::new(4).unwrap()).unwrap();
    g.set_edge_values(&[
        EdgeValue::new(undirected_on(first, v(0)), &[1; 4]),
        EdgeValue::new(undirected_on(second, v(1)), &[2; 4]),
    ])
    .unwrap();
    check(&g);
    assert_eq!(
        value_of(&g, undirected_on(first, v(1))),
        Ok(Some(vec![1; 4]))
    );
    assert_eq!(
        value_of(&g, undirected_on(second, v(2))),
        Ok(Some(vec![2; 4]))
    );
}

/// A directed self-loop's value, its two halves in two buckets of one node, then values on
/// other edges of both buckets.
#[test]
fn set_edge_values_through_a_directed_self_loop() {
    let backing = Backing::default();
    let mut g = backing.create(3);
    let u = v(0);
    let looped = g.add_edge(Edge::directed(u, l(0), u)).unwrap();
    let out = g.add_edge(Edge::directed(u, l(0), v(1))).unwrap();
    let into = g.add_edge(Edge::directed(v(2), l(0), u)).unwrap();
    g.declare_width(l(0), Width::new(4).unwrap()).unwrap();
    g.set_edge_values(&[
        EdgeValue::new(looped.other(), &[1; 4]),
        EdgeValue::new(out.canonical(), &[2; 4]),
        EdgeValue::new(into.other(), &[3; 4]),
        EdgeValue::new(looped.canonical(), &[4; 4]),
    ])
    .unwrap();
    check(&g);
    assert_eq!(value_of(&g, looped.other()), Ok(Some(vec![4; 4])));
    assert_eq!(value_of(&g, out.other()), Ok(Some(vec![2; 4])));
    assert_eq!(value_of(&g, into.canonical()), Ok(Some(vec![3; 4])));
}

/// One hub's edges over `labels` labels in every direction: a bucket per label and direction.
fn hub_of_many_buckets(labels: u16) -> Vec<Edge<'static>> {
    (0..labels)
        .flat_map(|label| {
            [
                Edge::directed(v(0), l(label), v(1)),
                Edge::directed(v(2), l(label), v(0)),
                Edge::undirected(v(0), l(label), v(3)),
            ]
        })
        .collect()
}

/// A node with as many buckets as a list holds: built whole, its list keeps to the top's leaves,
/// where one bucket at a time it outgrew them. (`add_edges` refuses these sooner: it allows for
/// the half-full leaves of a list grown one bucket at a time.)
#[test]
fn bulk_load_lists_as_many_buckets_as_a_list_holds() {
    let labels = u16::try_from(label_bucket_list::MOST_ENTRIES / 3).unwrap();
    let backing = Backing::default();
    let mut g = backing.create(4);
    g.bulk_load(&hub_of_many_buckets(labels)).unwrap();
    check(&g);
    for label in 0..labels {
        assert_eq!(edges_on(&g, v(0), l(label), Direction::Outgoing), [(0, 1)]);
        assert_eq!(edges_on(&g, v(0), l(label), Direction::Incoming), [(0, 2)]);
        assert_eq!(
            edges_on(&g, v(0), l(label), Direction::Undirected),
            [(0, 3)]
        );
    }
    // A bucket the list holds takes more edges; a new one is refused.
    insert(&mut g, v(0), l(labels - 1), v(3));
    assert_eq!(g.degree(v(0), l(labels - 1).outgoing()), Ok(2));
    let error = g.add_edge(Edge::directed(v(0), l(labels), v(1)));
    assert_eq!(error, Err(Error::TooManyLabelBuckets(v(0))));
    check(&g);
    check(&backing.open());
}

#[test]
fn bulk_load_refuses_more_buckets_than_a_list_holds() {
    let labels = u16::try_from(label_bucket_list::MOST_ENTRIES / 3 + 1).unwrap();
    let mut g = Backing::default().create(4);
    let error = g.bulk_load(&hub_of_many_buckets(labels));
    assert_eq!(error, Err(Error::TooManyLabelBuckets(v(0))));
    check(&g);
    assert_eq!(g.degree(v(0), l(0).outgoing()), Ok(0));
}

/// `bulk_load_parallel` against `bulk_load`: the same bytes in every memory and the same halves,
/// on any number of threads.
#[cfg(feature = "parallel")]
mod parallel {
    use super::*;
    use core::num::NonZeroUsize;

    /// Every byte of `backing`'s memories.
    fn bytes(backing: &Backing) -> Vec<Vec<u8>> {
        backing
            .memories
            .iter()
            .map(|memory| {
                let mut bytes = vec![0u8; usize::try_from(memory.size() * PAGE_SIZE).unwrap()];
                memory.read(0, &mut bytes);
                bytes
            })
            .collect()
    }

    /// Loads `edges` into a graph of `nodes` nodes, the first `retired` of them deleted or being
    /// deleted, with label 1's edges four bytes wide: on one thread, or on `threads` in parallel.
    fn load(nodes: u32, edges: &[Edge<'_>], threads: Option<usize>) -> (Vec<Vec<u8>>, Vec<Halves>) {
        let backing = Backing::default();
        let mut g = backing.create(nodes);
        g.declare_width(l(1), Width::new(4).unwrap()).unwrap();
        g.begin_delete(v(nodes - 1)).unwrap();
        g.begin_delete(v(nodes - 2)).unwrap();
        g.delete_step(v(nodes - 2), NonZeroU32::MIN).unwrap();
        let halves = match threads {
            None => g.bulk_load(edges),
            Some(threads) => g.bulk_load_parallel(edges, NonZeroUsize::new(threads).unwrap()),
        }
        .unwrap();
        check(&g);
        drop(g);
        (bytes(&backing), halves)
    }

    /// Edges over `nodes` nodes, two of them hubs with indexed buckets, in a mixed order: directed
    /// and undirected, self-loops of both, over `labels` labels, label 1 with values. Hubs take two
    /// labels, so that their buckets are indexed at test scale.
    fn edges(nodes: u32, labels: u16, value: &[u8; 4]) -> Vec<Edge<'_>> {
        let live = nodes - 2;
        (0..40_000u32)
            .map(|i| {
                let hub = i % 3 == 0;
                let label = if hub {
                    i / 6 % 2
                } else {
                    i * 7 % u32::from(labels)
                };
                let label = l(u16::try_from(label).unwrap());
                let from = if hub { v(i / 3 % 2) } else { v(i * 13 % live) };
                let to = if i % 97 == 0 {
                    from
                } else {
                    v(i * 7919 % live)
                };
                let edge = if i % 5 == 0 {
                    Edge::undirected(from, label, to)
                } else {
                    Edge::directed(from, label, to)
                };
                if label == l(1) {
                    edge.value(value)
                } else {
                    edge
                }
            })
            .collect()
    }

    #[test]
    fn bulk_load_parallel_matches_bulk_load() {
        let value = [1, 2, 3, 4];
        // Nodes over three ranges; labels grouped by label and not.
        for (nodes, labels) in [(9000u32, 3u16), (9000, 20), (100, 2)] {
            let edges = edges(nodes, labels, &value);
            let one = load(nodes, &edges, None);
            for threads in [1, 2, 3, 8] {
                let parallel = load(nodes, &edges, Some(threads));
                assert!(
                    one.1 == parallel.1,
                    "{nodes} nodes, {labels} labels, {threads} threads: halves"
                );
                assert!(
                    one.0 == parallel.0,
                    "{nodes} nodes, {labels} labels, {threads} threads: bytes"
                );
            }
        }
    }

    #[test]
    fn bulk_load_parallel_checks_as_bulk_load() {
        let backing = Backing::default();
        let mut g = backing.create(4);
        let threads = NonZeroUsize::new(2).unwrap();
        assert_eq!(g.bulk_load_parallel(&[], threads), Ok(Vec::new()));
        let error = g.bulk_load_parallel(&[Edge::directed(v(0), l(0), v(9))], threads);
        assert_eq!(error, Err(Error::UnknownNode(v(9))));
        insert(&mut g, v(0), l(0), v(1));
        let error = g.bulk_load_parallel(&[Edge::directed(v(0), l(0), v(1))], threads);
        assert_eq!(error, Err(Error::NotEmpty));
    }
}
