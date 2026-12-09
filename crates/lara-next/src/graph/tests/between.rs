//! Removing every edge between two nodes at once, against the model.

use super::*;

/// Removes every edge between the ends of a random edge of the model.
fn remove_all(g: &mut Graph<VecMemory>, model: &mut Model, rng: &mut Rng) {
    let k = usize::try_from(rng.below(u64::try_from(model.len()).unwrap())).unwrap();
    let e = *model.keys().nth(k).unwrap();
    let count = model.remove(&e).unwrap();
    assert_eq!(
        g.remove_edges_between(node(e.0), label(e.1), node(e.2)),
        count
    );
    assert!(!g.contains_edge(node(e.0), label(e.1), node(e.2)));
    assert_eq!(g.remove_edges_between(node(e.0), label(e.1), node(e.2)), 0);
}

/// Adds edges and removes them one at a time and all between two nodes at once.
fn run_between(seed: u64, n: u32, steps: u32) {
    let mut g = graph();
    for _ in 0..n {
        g.add_node().unwrap();
    }
    let mut model = Model::new();
    let mut rng = Rng(seed);
    for step in 0..steps {
        let (u, l, v) = pick(&mut rng, step, n);
        let roll = rng.below(64);
        if roll == 0 && !model.is_empty() {
            remove_all(&mut g, &mut model, &mut rng);
        } else if roll < 12 && !model.is_empty() {
            remove_one(&mut g, &mut model, &mut rng);
        } else {
            g.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v))
                .unwrap();
            *model.entry((u, l, v)).or_default() += 1;
        }
        if step % 7 == 0 {
            probe(&g, &model, &mut rng, n);
        }
    }
    check(&g, &model, n);
}

#[test]
fn edges_removed_between_two_nodes() {
    run_between(0x51_7CC1_B727_220A, 400, 60_000);
    run_between(77, 6, 3_000);
}

/// Parallel edges of differing values across leaves of a hub, removed between each pair at
/// once: both ends lose them all, and nothing else.
#[test]
fn parallel_runs_across_leaves_removed_at_once() {
    let mut g = Graph::new(VecMemory::new()).unwrap();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    let s = g.add_node().unwrap();
    let ts: Vec<NodeId> = (0..40).map(|_| g.add_node().unwrap()).collect();
    let mut rng = Rng(21);
    let mut model: BTreeMap<u32, u32> = BTreeMap::new();
    for round in 0..30_000_u64 {
        let t = ts[usize::try_from(rng.below(40)).unwrap()];
        g.add_edge_with(s, label(1), t, &round.to_le_bytes())
            .unwrap();
        *model.entry(t.index()).or_default() += 1;
    }
    let mut left: u32 = model.values().sum();
    for (&t, &k) in &model {
        assert_eq!(g.remove_edges_between(s, label(1), node(t)), k);
        left -= k;
        assert_eq!(g.degree(node(t), label(1), Direction::In), 0);
        assert_eq!(g.degree(s, label(1), Direction::Out), left);
        let [out, into] = both_halves(&g, s, &ts);
        assert_eq!(out, into, "{t}");
    }
}
