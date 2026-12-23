//! Adding edges in batches, against the model and against adding them one at a time.

use super::*;
use crate::edge::Edge;
use crate::error::BatchError;

/// Nodes whose records alone take the memory (8 MiB) from which a batch looks ahead.
const FAR_NODES: u32 = 300_000;

/// An edge of the model as the batch takes it, with its value.
fn edge_of(u: u32, l: u16, v: u32, value: &[u8]) -> Edge<'_> {
    Edge::with_inner(node(u), label(l), node(v), value)
}

/// A batch of random runs: each run is from one source by one label, to targets that are
/// often the same few (so the bucket into each is at hand) and sometimes the source itself.
fn random_batch(rng: &mut Rng, n: u32, len: usize) -> Vec<(u32, u16, u32)> {
    let mut out = Vec::with_capacity(len);
    while out.len() < len {
        let u = u32::try_from(rng.below(u64::from(n))).unwrap();
        let l = u16::try_from(rng.below(3)).unwrap();
        let run = rng.below(40) + 1;
        let few = rng.below(4) == 0;
        for _ in 0..run {
            let v = match rng.below(10) {
                0 => u,
                _ if few => u32::try_from(rng.below(5)).unwrap() % n,
                _ => u32::try_from(rng.below(u64::from(n))).unwrap(),
            };
            out.push((u, l, v));
        }
    }
    out.truncate(len);
    out
}

fn add_batch(g: &mut Graph, batch: &[(u32, u16, u32)]) -> Result<(), BatchError> {
    let values: Vec<Vec<u8>> = batch.iter().map(|&(u, l, v)| value_of(l, u, v)).collect();
    let edges: Vec<Edge<'_>> = batch
        .iter()
        .zip(&values)
        .map(|(&(u, l, v), value)| edge_of(u, l, v, value))
        .collect();
    g.add_edges(&edges)
}

/// Adds random batches among the first `n` nodes, of a graph with `bare` nodes more.
fn batches(seed: u64, (n, bare): (u32, u32), rounds: u32) {
    let mut g = graph();
    let mut one = graph();
    for _ in 0..n {
        g.add_node().unwrap();
        one.add_node().unwrap();
    }
    g.add_nodes(bare).unwrap();
    let mut model = Model::new();
    let mut rng = Rng(seed);
    for _ in 0..rounds {
        let len = usize::try_from(rng.below(300)).unwrap();
        let batch = random_batch(&mut rng, n, len);
        add_batch(&mut g, &batch).unwrap();
        for &(u, l, v) in &batch {
            one.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v))
                .unwrap();
            *model.entry((u, l, v)).or_default() += 1;
        }
    }
    check(&g, &model, n);
    check(&one, &model, n);
    let g = Graph::open(g.into_memory()).unwrap();
    check(&g, &model, n);
}

#[test]
fn batches_match_the_model() {
    batches(0x2545_F491_4F6C_DD1D, (300, 0), 400);
    batches(7, (6, 0), 200);
    batches(0xDEAD_BEEF, (2000, 0), 100);
}

#[test]
fn batches_into_a_far_graph_match_the_model() {
    batches(0x2545_F491_4F6C_DD1D, (300, FAR_NODES), 200);
}

#[test]
fn a_batch_looks_ahead_at_a_missing_node() {
    let mut g = graph();
    g.add_nodes(FAR_NODES).unwrap();
    let batch = [(0, 1, 1), (1, 1, 2), (FAR_NODES, 1, 3), (3, 1, FAR_NODES)];
    let mut model = Model::new();
    stops_at(&mut g, &mut model, &batch, 2, Error::UnknownNode);
}

#[test]
fn a_hub_to_few_targets_in_one_batch() {
    let mut g = graph();
    let nodes: Vec<u32> = (0..20).map(|_| g.add_node().unwrap().id()).collect();
    let batch: Vec<(u32, u16, u32)> = (0..5000_u32)
        .map(|i| (nodes[0], 1, nodes[usize::try_from(i % 19).unwrap() + 1]))
        .collect();
    add_batch(&mut g, &batch).unwrap();
    let mut model = Model::new();
    for &e in &batch {
        *model.entry(e).or_default() += 1;
    }
    check(&g, &model, 20);
}

/// The batch stops at its first edge that cannot be added: those before it are added, it
/// and those after are not.
fn stops_at(g: &mut Graph, model: &mut Model, batch: &[(u32, u16, u32)], at: usize, error: Error) {
    let got = add_batch(g, batch).unwrap_err();
    assert_eq!((got.index(), got.error()), (at, error));
    for &e in &batch[..at] {
        *model.entry(e).or_default() += 1;
    }
}

#[test]
fn a_batch_stops_at_its_first_bad_edge() {
    let mut g = graph();
    for _ in 0..8 {
        g.add_node().unwrap();
    }
    let mut model = Model::new();
    stops_at(
        &mut g,
        &mut model,
        &[(0, 1, 1), (0, 1, 2), (0, 1, 9), (0, 1, 3)],
        2,
        Error::UnknownNode,
    );
    stops_at(
        &mut g,
        &mut model,
        &[(1, 0, 2), (9, 0, 2)],
        1,
        Error::UnknownNode,
    );
    g.begin_delete(node(5)).unwrap();
    stops_at(
        &mut g,
        &mut model,
        &[(2, 1, 3), (2, 1, 4), (2, 1, 5), (2, 1, 3)],
        2,
        Error::Deleting,
    );
    stops_at(
        &mut g,
        &mut model,
        &[(3, 2, 4), (3, 2, 4), (5, 2, 4)],
        2,
        Error::Deleting,
    );
    let wrong = [7_u8; 2];
    let fine = value_of(1, 4, 6);
    let edges = [edge_of(4, 1, 6, &fine), edge_of(4, 1, 7, &wrong)];
    assert_eq!(
        g.add_edges(&edges).map_err(|e| (e.index(), e.error())),
        Err((1, Error::WrongWidth))
    );
    *model.entry((4, 1, 6)).or_default() += 1;
    check(&g, &model, 8);
}

#[test]
fn edges_without_values_carry_zeros() {
    let mut g = graph();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    let edges = [
        Edge::new_inner(a, label(1), b),
        Edge::new_inner(a, label(1), a),
        Edge::new_inner(a, label(2), b),
    ];
    g.add_edges(&edges).unwrap();
    let mut pairs = Vec::new();
    g.visit_values(a, label(1), Direction::Outgoing, |t, val| {
        pairs.push((t, val.to_vec()));
    });
    pairs.sort();
    assert_eq!(pairs, vec![(a, vec![0; 8]), (b, vec![0; 8])]);
    let mut pairs = Vec::new();
    g.visit_values(b, label(2), Direction::Incoming, |t, val| {
        pairs.push((t, val.to_vec()));
    });
    assert_eq!(pairs, vec![(a, vec![0; 3])]);
    assert_eq!(g.add_edges(&[]), Ok(()));
}
