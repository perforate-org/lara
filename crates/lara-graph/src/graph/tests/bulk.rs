//! Loading edges at once into empty buckets, against adding them in a batch; and adding nodes
//! a page at a time.

use super::*;
use crate::edge::Edge;
use crate::graph::bulk::Plain;
use crate::node::label::NodeLabel;

/// What every bucket of the first `n` nodes holds, as sorted (other end, value) pairs.
fn contents<M: Memory>(g: &Graph<M>, n: u32) -> Vec<Vec<(u32, Vec<u8>)>> {
    let mut all = Vec::new();
    for u in 0..n {
        for l in 0..3_u16 {
            for direction in [
                Direction::Outgoing,
                Direction::Incoming,
                Direction::Undirected,
            ] {
                let mut pairs = Vec::new();
                g.visit_values(node(u), label(l), direction, |t, val| {
                    pairs.push((t.id(), val.to_vec()));
                });
                pairs.sort();
                all.push(pairs);
            }
        }
    }
    all
}

/// A random mix of directed and undirected edges, some self-loops, some to a few hubs.
fn random_edges(rng: &mut Rng, n: u32, len: usize) -> Vec<(u32, u16, u32, bool)> {
    (0..len)
        .map(|_| {
            let u = u32::try_from(rng.below(u64::from(n))).unwrap();
            let v = match rng.below(8) {
                0 => u,
                1 => u32::try_from(rng.below(3)).unwrap() % n,
                _ => u32::try_from(rng.below(u64::from(n))).unwrap(),
            };
            let l = u16::try_from(rng.below(3)).unwrap();
            (u, l, v, rng.below(3) == 0)
        })
        .collect()
}

fn edges_of<'a>(batch: &[(u32, u16, u32, bool)], values: &'a [Vec<u8>]) -> Vec<Edge<'a>> {
    batch
        .iter()
        .zip(values)
        .map(|(&(u, l, v, undirected), value)| {
            if undirected {
                Edge::undirected_with_inner(node(u), label(l), node(v), value)
            } else {
                Edge::with_inner(node(u), label(l), node(v), value)
            }
        })
        .collect()
}

/// Adds `edges` in batches of one, which are never sorted.
fn one_by_one<M: Memory>(g: &mut Graph<M>, edges: &[Edge<'_>]) {
    for edge in edges {
        g.add_edges(core::slice::from_ref(edge)).unwrap();
    }
}

fn nodes(n: u32) -> (Graph, Graph) {
    let mut a = graph();
    let mut b = graph();
    for _ in 0..n {
        a.add_node().unwrap();
        b.add_node().unwrap();
    }
    (a, b)
}

fn loads_as_a_batch(seed: u64, n: u32, len: usize) {
    let (mut loaded, mut added) = nodes(n);
    let mut rng = Rng(seed);
    let batch = random_edges(&mut rng, n, len);
    let values: Vec<Vec<u8>> = batch
        .iter()
        .map(|&(u, l, v, _)| value_of(l, u.min(v), u.max(v)))
        .collect();
    let edges = edges_of(&batch, &values);
    loaded.bulk_load(&edges).unwrap();
    one_by_one(&mut added, &edges);
    assert_eq!(contents(&loaded, n), contents(&added, n));
    let loaded = Graph::open(loaded.into_memory()).unwrap();
    assert_eq!(contents(&loaded, n), contents(&added, n));
}

#[test]
fn a_load_matches_a_batch() {
    loads_as_a_batch(0x2545_F491_4F6C_DD1D, 50, 3000);
    loads_as_a_batch(7, 3, 500);
    loads_as_a_batch(0xDEAD_BEEF, 2000, 6000);
    loads_as_a_batch(11, 1, 0);
    // More nodes than halves: sorted by the low and then the high 16 bits of each node.
    loads_as_a_batch(5, 100_000, 2000);
}

#[test]
fn a_load_fills_hubs() {
    let (mut loaded, mut added) = nodes(30_000);
    let batch: Vec<(u32, u16, u32, bool)> = (0..60_000_u32)
        .map(|i| {
            (
                i % 3,
                u16::try_from(i % 2).unwrap(),
                (i * 7919) % 30_000,
                i % 5 == 0,
            )
        })
        .collect();
    let values: Vec<Vec<u8>> = batch
        .iter()
        .map(|&(u, l, v, _)| value_of(l, u.min(v), u.max(v)))
        .collect();
    let edges = edges_of(&batch, &values);
    loaded.bulk_load(&edges).unwrap();
    one_by_one(&mut added, &edges);
    assert_eq!(contents(&loaded, 3), contents(&added, 3));
    for u in [0, 1, 2, 4, 29_999] {
        for l in 0..2 {
            let mut a = Vec::new();
            let mut b = Vec::new();
            loaded.sorted_neighbors_inner(node(u), label(l), Direction::Incoming, &mut a);
            added.sorted_neighbors_inner(node(u), label(l), Direction::Incoming, &mut b);
            assert_eq!(a, b);
        }
    }
}

/// The out-neighbors of node 0 and the in-neighbors of a few nodes, by each of `keys` labels.
fn around(g: &Graph, keys: u16) -> Vec<Vec<NodeId>> {
    let mut all = Vec::new();
    for l in 0..keys {
        for (u, direction) in [
            (0, Direction::Outgoing),
            (1 + u32::from(l), Direction::Incoming),
            (14, Direction::Incoming),
            (960, Direction::Incoming),
        ] {
            let mut found = Vec::new();
            g.sorted_neighbors_inner(node(u), label(l), direction, &mut found);
            all.push(found);
        }
    }
    all
}

/// A node with no bucket whose runs are loaded at once, its list laid once for all their keys,
/// holds what adding the edges gives, with one key or more than a list holds; its buckets take
/// edges afterwards, and it reads the same reopened.
#[test]
fn a_load_lays_the_buckets_of_a_node_at_once() {
    for keys in [1_u16, 2, 3, 4, 9, 20, 21, 164, 165, 300] {
        let mut edges = Vec::new();
        for l in 0..keys {
            let count = if l == 1 { 700 } else { u32::from(l % 7) + 1 };
            for t in 0..count {
                let to = 1 + (t * 13 + u32::from(l)) % 900;
                edges.push(Edge::new_inner(node(0), label(l), node(to)));
            }
        }
        let mut loaded = Graph::new();
        loaded.add_nodes_inner(1000).unwrap();
        let mut added = Graph::new();
        added.add_nodes_inner(1000).unwrap();
        loaded.bulk_load(&edges).unwrap();
        added.add_edges(&edges).unwrap();
        assert_eq!(around(&loaded, keys), around(&added, keys));
        assert_eq!(loaded.edge_count(), added.edge_count());
        let more: Vec<Edge<'_>> = (0..keys)
            .map(|l| Edge::new_inner(node(0), label(l), node(950 + u32::from(l % 40))))
            .collect();
        loaded.add_edges(&more).unwrap();
        added.add_edges(&more).unwrap();
        assert_eq!(around(&loaded, keys), around(&added, keys));
        let loaded = Graph::open(loaded.into_memory()).unwrap();
        assert_eq!(around(&loaded, keys), around(&added, keys));
    }
}

/// A node's halves are sorted by insertion when few and by counting when more: a load holds
/// what adding the edges gives with as many as the one takes, one more, and fewer or more.
#[test]
fn a_load_sorts_few_halves_and_many_alike() {
    for count in [2_u32, 47, 95, 96, 97, 98, 200] {
        let mut rng = Rng(u64::from(count));
        let mut edges = Vec::new();
        for _ in 0..count {
            let to = 1 + u32::try_from(rng.below(250)).unwrap();
            let l = u16::try_from(rng.below(3)).unwrap();
            edges.push(Edge::new_inner(node(0), label(l), node(to)));
        }
        let mut loaded = Graph::new();
        loaded.add_nodes_inner(300).unwrap();
        let mut added = Graph::new();
        added.add_nodes_inner(300).unwrap();
        loaded.bulk_load(&edges).unwrap();
        added.add_edges(&edges).unwrap();
        assert_eq!(contents(&loaded, 300), contents(&added, 300), "{count}");
    }
}

#[test]
fn a_load_that_fails_changes_nothing() {
    let (mut g, _) = nodes(4);
    g.add_edge_inner(node(0), label(0), node(1)).unwrap();
    let before = contents(&g, 4);
    let wide = [0_u8; 8];
    let cases: [(Vec<Edge<'_>>, usize, Error); 4] = [
        (
            vec![
                Edge::new_inner(node(2), label(0), node(3)),
                Edge::new_inner(node(2), label(0), node(1)),
            ],
            1,
            Error::NotEmpty,
        ),
        (
            vec![
                Edge::new_inner(node(2), label(0), node(3)),
                Edge::new_inner(node(2), label(0), node(9)),
            ],
            1,
            Error::UnknownNode,
        ),
        (
            vec![Edge::with_inner(node(2), label(2), node(3), &wide)],
            0,
            Error::WrongWidth,
        ),
        (
            vec![
                Edge::new_inner(node(3), label(1), node(2)),
                Edge::new_inner(node(0), label(0), node(3)),
            ],
            1,
            Error::NotEmpty,
        ),
    ];
    for (edges, index, error) in cases {
        let failed = g.bulk_load(&edges).unwrap_err();
        assert_eq!((failed.index(), failed.error()), (index, error));
        assert_eq!(contents(&g, 4), before);
    }
    g.bulk_load(&[Edge::new_inner(node(2), label(0), node(3))])
        .unwrap();
    assert!(g.contains_edge_inner(node(2), label(0), node(3)));
}

/// Checks that the `count` nodes from `first` are live, without labels or edges, and take edges.
fn check_blank(g: &mut Graph, first: NodeId, count: u32) {
    let mut out = Vec::new();
    let mut labels = Vec::new();
    for i in 0..count {
        let v = node(first.id() + i);
        assert_eq!(g.node_state(v), Ok(NodeState::Live));
        g.node_labels_into(v, &mut labels).unwrap();
        assert_eq!(labels, Vec::new());
        for d in [Direction::Outgoing, Direction::Incoming] {
            g.sorted_neighbors_inner(v, label(0), d, &mut out);
            assert_eq!(out, Vec::new());
        }
    }
    let last = node(first.id() + count - 1);
    g.add_edge_inner(first, label(0), last).unwrap();
    g.sorted_neighbors_inner(first, label(0), Direction::Outgoing, &mut out);
    assert_eq!(out, vec![last]);
}

/// The same nodes, one by one or all at once, leave the same bytes; all at once may grow the
/// memory further first, with pages of zeros.
#[test]
fn add_nodes_matches_add_node() {
    for count in [1, 5, 127, 128, 129, 300, 1100] {
        let mut one = Graph::new();
        let mut all = Graph::new();
        one.add_node().unwrap();
        all.add_node().unwrap();
        for _ in 0..count {
            one.add_node().unwrap();
        }
        assert_eq!(all.add_nodes_inner(count), Ok(node(1)));
        assert_eq!(all.node_count_inner(), u64::from(count) + 1);
        let (a, b) = (one.memory().as_bytes(), all.memory().as_bytes());
        let (front, rest) = b.split_at(a.len());
        assert!(front == a, "count {count}");
        assert!(rest.iter().all(|&x| x == 0), "count {count}");
    }
}

/// Adding no node adds none.
#[test]
fn add_no_nodes() {
    let mut g = Graph::new();
    g.add_node().unwrap();
    assert_eq!(g.add_nodes_inner(0), Ok(node(1)));
    assert_eq!(g.node_count_inner(), 1);
}

/// Node pages taken from those freed, or from a memory reopened, hold no leftovers.
#[test]
fn reused_and_reopened_pages_are_blank() {
    let mut g = Graph::new();
    let first = g.add_nodes_inner(4).unwrap();
    g.add_node_label(first, NodeLabel::new(3)).unwrap();
    for i in 0..3000_u32 {
        let l = label(u16::try_from(i % 3).unwrap());
        g.add_edge_inner(first, l, node(1 + i % 3)).unwrap();
    }
    for i in 0..3000_u32 {
        let l = label(u16::try_from(i % 3).unwrap());
        assert!(g.remove_edge_inner(first, l, node(1 + i % 3)));
    }
    let more = g.add_nodes_inner(400).unwrap();
    assert_eq!(more, node(4));
    check_blank(&mut g, more, 400);
    let mut g = Graph::open(g.into_memory()).unwrap();
    let again = g.add_nodes_inner(300).unwrap();
    assert_eq!(again, node(404));
    check_blank(&mut g, again, 300);
    for _ in 0..200 {
        let v = g.add_node().unwrap();
        check_blank(&mut g, v, 1);
    }
}

/// A load the memory cannot grow for leaves the edges as they were, at whichever run it stops,
/// and the same load goes through once the memory can grow; it grows the memory by about what
/// the edges take, not by the most each bucket could.
#[test]
fn a_load_the_memory_refuses_changes_nothing() {
    let mut rng = Rng(41);
    let mut edges = Vec::new();
    for _ in 0..30_000 {
        let u = u32::try_from(rng.below(300)).unwrap();
        let v = if rng.below(4) == 0 {
            0
        } else {
            u32::try_from(rng.below(300)).unwrap()
        };
        edges.push(Edge::new_inner(
            node(u),
            label(u16::try_from(rng.below(3)).unwrap()),
            node(v),
        ));
    }
    let mut reference = Graph::new();
    reference.add_nodes_inner(300).unwrap();
    reference.add_edges(&edges).unwrap();
    let want = contents(&reference, 300);
    let mut failed = 0;
    for cap in 2..40 {
        let memory = crate::store::tests::Capped::new(cap);
        let Ok(mut g) = Graph::create_in(memory.clone()) else {
            continue;
        };
        if g.add_nodes_inner(300).is_err() {
            continue;
        }
        let before = contents(&g, 300);
        match g.bulk_load(&edges) {
            Ok(()) => {
                assert_eq!(contents(&g, 300), want);
                assert!(cap < 40);
                break;
            }
            Err(error) => {
                assert!(matches!(error.error(), Error::OutOfMemory(_)));
                assert_eq!(contents(&g, 300), before);
                failed += 1;
                memory.raise(1_000);
                g.bulk_load(&edges).unwrap();
                assert_eq!(contents(&g, 300), want);
            }
        }
    }
    assert!(failed > 0);
}

/// Batches large enough to be sorted, into buckets that hold edges already, hold what the edges
/// added one at a time do.
fn merges(seed: u64, n: u32, lens: &[usize]) {
    let (mut merged, mut added) = nodes(n);
    let mut rng = Rng(seed);
    for &len in lens {
        let batch = random_edges(&mut rng, n, len);
        let values: Vec<Vec<u8>> = batch
            .iter()
            .map(|&(u, l, v, _)| value_of(l, u.min(v), u.max(v)))
            .collect();
        let edges = edges_of(&batch, &values);
        merged.add_edges(&edges).unwrap();
        one_by_one(&mut added, &edges);
        assert_eq!(contents(&merged, n), contents(&added, n));
        assert_eq!(merged.edge_count(), added.edge_count());
    }
    let merged = Graph::open_checked(merged.into_memory()).unwrap();
    assert_eq!(contents(&merged, n), contents(&added, n));
}

#[test]
fn large_batches_merge_into_what_is_there() {
    // Arrays that grow into hubs, and hubs whose leaves fill and split.
    merges(3, 4, &[100, 300, 2000, 2000, 6000]);
    // In the record, then in arrays.
    merges(4, 60, &[200, 200, 500, 1000, 4000]);
    // Some nodes with buckets, some without.
    merges(5, 1000, &[300, 3000, 5000]);
}

#[test]
fn a_large_batch_stops_at_its_first_bad_edge() {
    let (mut merged, mut added) = nodes(20);
    let mut rng = Rng(9);
    let mut batch = random_edges(&mut rng, 19, 1500);
    for (bad, error) in [(20, Error::UnknownNode), (19, Error::Deleting)] {
        batch[1000].2 = bad;
        let values: Vec<Vec<u8>> = batch
            .iter()
            .map(|&(u, l, v, _)| value_of(l, u.min(v), u.max(v)))
            .collect();
        let edges = edges_of(&batch, &values);
        let failed = merged.add_edges(&edges).unwrap_err();
        assert_eq!((failed.index(), failed.error()), (1000, error));
        one_by_one(&mut added, &edges[..1000]);
        assert_eq!(contents(&merged, 20), contents(&added, 20));
        if bad == 20 {
            merged.begin_delete(node(19)).unwrap();
            added.begin_delete(node(19)).unwrap();
        }
    }
}

#[test]
fn a_large_batch_that_runs_out_of_memory_keeps_the_edges_before() {
    let mut rng = Rng(13);
    let edges: Vec<Edge<'_>> = random_edges(&mut rng, 30, 40_000)
        .into_iter()
        .map(|(u, l, v, _)| Edge::new_inner(node(u), label(l), node(v)))
        .collect();
    let (first, more) = edges.split_at(5000);
    let mut failed = 0;
    for cap in 2..20 {
        let memory = crate::store::tests::Capped::new(cap);
        let Ok(mut g) = Graph::create_in(memory.clone()) else {
            continue;
        };
        if g.add_nodes_inner(30).is_err() || g.add_edges(first).is_err() {
            continue;
        }
        let Err(error) = g.add_edges(more) else {
            break;
        };
        assert!(matches!(error.error(), Error::OutOfMemory(_)));
        let mut reference = Graph::new();
        reference.add_nodes_inner(30).unwrap();
        one_by_one(&mut reference, &edges[..5000 + error.index()]);
        assert_eq!(contents(&g, 30), contents(&reference, 30));
        failed += 1;
        memory.raise(1_000);
        g.add_edges(&more[error.index()..]).unwrap();
        one_by_one(&mut reference, &more[error.index()..]);
        assert_eq!(contents(&g, 30), contents(&reference, 30));
    }
    assert!(failed > 0);
}

/// Plain edges among `n` nodes, some self-loops and parallel ones, of three labels.
fn plain_edges(rng: &mut Rng, n: u32, len: usize) -> Vec<Plain> {
    random_edges(rng, n, len)
        .iter()
        .map(|&(u, l, v, _)| Plain::new(node(u), label(l), node(v)))
        .collect()
}

fn with_nodes(n: u32) -> Graph<HeapMemory> {
    let mut graph = Graph::new();
    graph.add_nodes_inner(n).unwrap();
    graph
}

#[test]
fn edges_loaded_packed_are_those_loaded_whole() {
    let mut rng = Rng(23);
    for (n, len) in [(1, 1), (3, 40), (300, 20), (300, 9000), (5000, 9000)] {
        let edges = plain_edges(&mut rng, n, len);
        let packed = with_nodes(n).load_packed(&edges).unwrap();
        let mut whole = with_nodes(n);
        whole.load_plain(&edges).unwrap();
        assert_eq!(contents(&packed, n), contents(&whole, n));
        assert_eq!(packed.edge_count_inner(), whole.edge_count_inner());
    }
}

#[test]
fn edges_that_do_not_pack_are_not_loaded_packed() {
    let edge = Plain::new(node(0), label(1), node(1));
    assert!(with_nodes(2).load_packed(&[]).is_none());
    assert!(with_nodes(1).load_packed(&[edge]).is_none());
    let mut valued = with_nodes(2);
    valued
        .declare_width(label(1), Width::new(4).unwrap())
        .unwrap();
    assert!(valued.load_packed(&[edge]).is_none());
    // A node that has a bucket already.
    let linked = with_nodes(2).load_packed(&[edge]).unwrap();
    assert!(linked.load_packed(&[edge]).is_none());
}
