//! Loading edges at once into empty buckets, against adding them in a batch.

use super::*;
use crate::edge::Edge;

/// What every bucket of the first `n` nodes holds, as sorted (other end, value) pairs.
fn contents(g: &Graph<VecMemory>, n: u32) -> Vec<Vec<(u32, Vec<u8>)>> {
    let mut all = Vec::new();
    for u in 0..n {
        for l in 0..3_u16 {
            for direction in [Direction::Out, Direction::In, Direction::Undirected] {
                let mut pairs = Vec::new();
                g.visit_values(node(u), label(l), direction, |t, val| {
                    pairs.push((t.index(), val.to_vec()));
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
                Edge::undirected_with(node(u), label(l), node(v), value)
            } else {
                Edge::with(node(u), label(l), node(v), value)
            }
        })
        .collect()
}

fn nodes(n: u32) -> (Graph<VecMemory>, Graph<VecMemory>) {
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
    added.add_edges(&edges).unwrap();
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
    added.add_edges(&edges).unwrap();
    assert_eq!(contents(&loaded, 3), contents(&added, 3));
    for u in [0, 1, 2, 4, 29_999] {
        for l in 0..2 {
            let mut a = Vec::new();
            let mut b = Vec::new();
            loaded.sorted_neighbors(node(u), label(l), Direction::In, &mut a);
            added.sorted_neighbors(node(u), label(l), Direction::In, &mut b);
            assert_eq!(a, b);
        }
    }
}

#[test]
fn a_load_that_fails_changes_nothing() {
    let (mut g, _) = nodes(4);
    g.add_edge(node(0), label(0), node(1)).unwrap();
    let before = contents(&g, 4);
    let wide = [0_u8; 8];
    let cases: [(Vec<Edge<'_>>, usize, Error); 4] = [
        (
            vec![
                Edge::new(node(2), label(0), node(3)),
                Edge::new(node(2), label(0), node(1)),
            ],
            1,
            Error::NotEmpty,
        ),
        (
            vec![
                Edge::new(node(2), label(0), node(3)),
                Edge::new(node(2), label(0), node(9)),
            ],
            1,
            Error::UnknownNode,
        ),
        (
            vec![Edge::with(node(2), label(2), node(3), &wide)],
            0,
            Error::WrongWidth,
        ),
        (
            vec![
                Edge::new(node(3), label(1), node(2)),
                Edge::new(node(0), label(0), node(3)),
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
    g.bulk_load(&[Edge::new(node(2), label(0), node(3))])
        .unwrap();
    assert!(g.contains_edge(node(2), label(0), node(3)));
}
