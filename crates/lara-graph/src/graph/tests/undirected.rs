//! Undirected edges beside directed ones, against a model of both.

use super::*;
use crate::edge::Edge;
use crate::node::Progress;

/// The value of the undirected edge between `a` and `b`: the same from either end.
fn joint_value(l: u16, a: u32, b: u32) -> Vec<u8> {
    value_of(l, a.min(b), a.max(b))
}

/// The undirected edges, each once by its ends in order, with how many there are.
type Joints = BTreeMap<(u32, u16, u32), u32>;

/// Both models: the directed edges and the undirected ones.
#[derive(Default)]
struct Models {
    directed: Model,
    joints: Joints,
}

impl Models {
    fn join(&mut self, (a, l, b): (u32, u16, u32)) {
        *self.joints.entry((a.min(b), l, a.max(b))).or_default() += 1;
    }

    /// Drops every edge at `d`.
    fn delete(&mut self, d: u32) {
        self.directed.retain(|&(u, _, v), _| u != d && v != d);
        self.joints.retain(|&(a, _, b), _| a != d && b != d);
    }
}

/// What the undirected bucket of `l` at `u` lists, ascending, with values.
fn joints_at(joints: &Joints, u: u32, l: u16) -> Vec<(u32, Vec<u8>)> {
    let mut out = Vec::new();
    for (&(a, lab, b), &k) in joints {
        if lab != l {
            continue;
        }
        for _ in 0..k {
            if a == u {
                out.push((b, joint_value(l, a, b)));
            }
            if b == u && a != b {
                out.push((a, joint_value(l, a, b)));
            }
        }
    }
    out.sort();
    out
}

fn check_all(g: &Graph, models: &Models, n: u32) {
    check(g, &models.directed, n);
    let total = models
        .directed
        .values()
        .chain(models.joints.values())
        .map(|&k| u64::from(k))
        .sum();
    check_count(g, total);
    for u in 0..n {
        for l in 0..3_u16 {
            let want = joints_at(&models.joints, u, l);
            let ids: Vec<NodeId> = want.iter().map(|&(t, _)| node(t)).collect();
            let mut got = Vec::new();
            g.sorted_neighbors_inner(node(u), label(l), Direction::Undirected, &mut got);
            assert_eq!(got, ids, "sorted {u} {l}");
            let mut pairs = Vec::new();
            g.visit_values(node(u), label(l), Direction::Undirected, |t, v| {
                pairs.push((t.id(), v.to_vec()));
            });
            pairs.sort();
            assert_eq!(pairs, want, "values {u} {l}");
            assert_eq!(
                usize::try_from(g.degree_inner(node(u), label(l), Direction::Undirected)).unwrap(),
                want.len()
            );
        }
    }
}

/// A random undirected edge is in the graph from either end exactly when it is in the model.
fn probe_joint(g: &Graph, models: &Models, rng: &mut Rng, n: u32) {
    let a = u32::try_from(rng.below(u64::from(n))).unwrap();
    let b = u32::try_from(rng.below(u64::from(n))).unwrap();
    let l = u16::try_from(rng.below(3)).unwrap();
    let there = models.joints.contains_key(&(a.min(b), l, a.max(b)));
    for (x, y) in [(a, b), (b, a)] {
        assert_eq!(
            g.contains_undirected_edge_inner(node(x), label(l), node(y)),
            there,
            "{x} {l} {y}"
        );
        let want = joint_value(l, a, b);
        let mut out = vec![0; want.len()];
        assert_eq!(
            g.undirected_edge_value_inner(node(x), label(l), node(y), &mut out),
            Ok(there)
        );
        if there {
            assert_eq!(out, want);
        }
    }
    assert_eq!(
        g.contains_edge_inner(node(a), label(l), node(b)),
        models.directed.contains_key(&(a, l, b))
    );
}

/// Removes a random undirected edge of the model, named from a random end.
fn unjoin_one(g: &mut Graph, models: &mut Models, rng: &mut Rng) {
    let k = usize::try_from(rng.below(u64::try_from(models.joints.len()).unwrap())).unwrap();
    let e = *models.joints.keys().nth(k).unwrap();
    let (x, y) = if rng.below(2) == 0 {
        (e.0, e.2)
    } else {
        (e.2, e.0)
    };
    assert!(
        g.remove_undirected_edge_inner(node(x), label(e.1), node(y)),
        "{e:?}"
    );
    let c = models.joints.get_mut(&e).unwrap();
    *c -= 1;
    if *c == 0 {
        models.joints.remove(&e);
        assert!(!g.contains_undirected_edge_inner(node(e.2), label(e.1), node(e.0)));
    }
}

/// Removes every undirected edge between the ends of a random one of the model, named from a
/// random end: both ends lose them all, and a second call finds none.
fn unjoin_all(g: &mut Graph, models: &mut Models, rng: &mut Rng) {
    let k = usize::try_from(rng.below(u64::try_from(models.joints.len()).unwrap())).unwrap();
    let e = *models.joints.keys().nth(k).unwrap();
    let (x, y) = if rng.below(2) == 0 {
        (e.0, e.2)
    } else {
        (e.2, e.0)
    };
    let count = models.joints.remove(&e).unwrap();
    assert_eq!(
        g.remove_undirected_edges_between_inner(node(x), label(e.1), node(y)),
        count,
        "{e:?}"
    );
    assert!(!g.contains_undirected_edge_inner(node(y), label(e.1), node(x)));
    assert_eq!(
        g.remove_undirected_edges_between_inner(node(y), label(e.1), node(x)),
        0
    );
}

/// Adds a batch mixing directed and undirected edges, some self-loops.
fn add_mixed(g: &mut Graph, models: &mut Models, rng: &mut Rng, n: u32) {
    let len = usize::try_from(rng.below(30) + 1).unwrap();
    let mut picks = Vec::with_capacity(len);
    for step in 0..len {
        let (u, l, v) = pick(rng, u32::try_from(step).unwrap(), (n, 3));
        let v = if rng.below(8) == 0 { u } else { v };
        let joint = rng.below(2) == 0;
        let value = if joint {
            joint_value(l, u, v)
        } else {
            value_of(l, u, v)
        };
        picks.push(((u, l, v), joint, value));
    }
    let edges: Vec<Edge<'_>> = picks
        .iter()
        .map(|&((u, l, v), joint, ref value)| {
            if joint {
                Edge::undirected_with_inner(node(u), label(l), node(v), value)
            } else {
                Edge::with_inner(node(u), label(l), node(v), value)
            }
        })
        .collect();
    g.add_edges(&edges).unwrap();
    for &(e, joint, _) in &picks {
        if joint {
            models.join(e);
        } else {
            *models.directed.entry(e).or_default() += 1;
        }
    }
}

fn run_mixed(seed: u64, n: u32, steps: u32) {
    let mut g = graph();
    for _ in 0..n {
        g.add_node().unwrap();
    }
    let mut models = Models::default();
    let mut rng = Rng(seed);
    for step in 0..steps {
        let (u, l, v) = pick(&mut rng, step, (n, 3));
        match rng.below(10) {
            0..=3 => {
                g.add_undirected_edge_with(node(u), label(l), node(v), &joint_value(l, u, v))
                    .unwrap();
                models.join((u, l, v));
            }
            4 if !models.joints.is_empty() => {
                if rng.below(4) == 0 {
                    unjoin_all(&mut g, &mut models, &mut rng);
                } else {
                    unjoin_one(&mut g, &mut models, &mut rng);
                }
            }
            5 if !models.directed.is_empty() => remove_one(&mut g, &mut models.directed, &mut rng),
            6 => add_mixed(&mut g, &mut models, &mut rng, n),
            _ => {
                g.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v))
                    .unwrap();
                *models.directed.entry((u, l, v)).or_default() += 1;
            }
        }
        if step % 5 == 0 {
            probe_joint(&g, &models, &mut rng, n);
        }
    }
    check_all(&g, &models, n);
    let g = Graph::open(g.into_memory()).unwrap();
    check_all(&g, &models, n);
}

#[test]
fn undirected_beside_directed() {
    run_mixed(0x2545_F491_4F6C_DD1D, 300, 30_000);
}

#[test]
fn undirected_into_hubs() {
    run_mixed(0x9E37_79B9_7F4A_7C15, 40, 20_000);
}

#[test]
fn a_self_loop_is_held_once() {
    let mut g = graph();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    g.add_undirected_edge_inner(a, label(0), a).unwrap();
    g.add_undirected_edge_inner(a, label(0), b).unwrap();
    let mut got = Vec::new();
    g.sorted_neighbors_inner(a, label(0), Direction::Undirected, &mut got);
    assert_eq!(got, [a, b]);
    g.sorted_neighbors_inner(b, label(0), Direction::Undirected, &mut got);
    assert_eq!(got, [a]);
    assert_eq!(g.degree_inner(a, label(0), Direction::Outgoing), 0);
    assert!(g.remove_undirected_edge_inner(a, label(0), a));
    assert!(!g.remove_undirected_edge_inner(a, label(0), a));
    assert!(g.remove_undirected_edge_inner(b, label(0), a));
    assert_eq!(g.degree_inner(a, label(0), Direction::Undirected), 0);
    assert_eq!(g.degree_inner(b, label(0), Direction::Undirected), 0);
}

#[test]
fn undirected_edges_removed_between_two_nodes_at_once() {
    let mut g = graph();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    for _ in 0..3 {
        g.add_undirected_edge_inner(a, label(0), a).unwrap();
        g.add_undirected_edge_inner(b, label(0), a).unwrap();
    }
    g.add_edge_inner(a, label(0), b).unwrap();
    assert_eq!(g.remove_undirected_edges_between_inner(a, label(0), a), 3);
    assert_eq!(g.degree_inner(a, label(0), Direction::Undirected), 3);
    assert_eq!(g.remove_undirected_edges_between_inner(a, label(0), b), 3);
    assert_eq!(g.remove_undirected_edges_between_inner(b, label(0), a), 0);
    assert_eq!(g.degree_inner(a, label(0), Direction::Undirected), 0);
    assert_eq!(g.degree_inner(b, label(0), Direction::Undirected), 0);
    assert!(g.contains_edge_inner(a, label(0), b));
}

#[test]
fn values_set_at_both_ends() {
    let mut g = graph();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    g.add_undirected_edge_with(a, label(2), b, &[1, 2, 3])
        .unwrap();
    g.add_undirected_edge_with(a, label(2), a, &[4, 5, 6])
        .unwrap();
    assert_eq!(
        g.set_undirected_edge_value_inner(b, label(2), a, &[7, 8, 9]),
        Ok(true)
    );
    assert_eq!(
        g.set_undirected_edge_value_inner(a, label(2), a, &[0, 0, 1]),
        Ok(true)
    );
    assert_eq!(
        g.set_undirected_edge_value_inner(a, label(2), b, &[1]),
        Err(Error::WrongWidth)
    );
    let mut out = [0; 3];
    for (x, y, want) in [(a, b, [7, 8, 9]), (b, a, [7, 8, 9]), (a, a, [0, 0, 1])] {
        assert_eq!(
            g.undirected_edge_value_inner(x, label(2), y, &mut out),
            Ok(true)
        );
        assert_eq!(out, want);
    }
    assert!(!g.contains_edge_inner(a, label(2), b));
    assert_eq!(
        g.set_edge_value_inner(a, label(2), b, &[1, 1, 1]),
        Ok(false)
    );
}

#[test]
fn deleting_a_node_drops_its_undirected_edges_at_both_ends() {
    let n = 60;
    let mut g = graph();
    for _ in 0..n {
        g.add_node().unwrap();
    }
    let mut models = Models::default();
    let mut rng = Rng(0x0123_4567_89AB_CDEF);
    for step in 0..4000 {
        let (u, l, v) = pick(&mut rng, step, (n, 3));
        if rng.below(2) == 0 {
            g.add_undirected_edge_with(node(u), label(l), node(v), &joint_value(l, u, v))
                .unwrap();
            models.join((u, l, v));
        } else {
            g.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v))
                .unwrap();
            *models.directed.entry((u, l, v)).or_default() += 1;
        }
    }
    for d in [0, 1, 7] {
        g.begin_delete(node(d)).unwrap();
        while g.delete_step(node(d), 5).unwrap() == Progress::Remaining {}
        models.delete(d);
        check_all(&g, &models, n);
    }
    assert_eq!(
        g.add_undirected_edge_inner(node(0), label(0), node(2)),
        Err(Error::Deleted)
    );
}
