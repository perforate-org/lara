//! Reading and removing every edge between two nodes at once, against the model.

use super::*;

/// Removes every edge between the ends of a random edge of the model.
fn remove_all(g: &mut Graph, model: &mut Model, rng: &mut Rng) {
    let k = usize::try_from(rng.below(u64::try_from(model.len()).unwrap())).unwrap();
    let e = *model.keys().nth(k).unwrap();
    let count = model.remove(&e).unwrap();
    let mut values = Vec::new();
    let read = g.edges_between(
        node(e.0),
        label(e.1),
        Direction::Outgoing,
        node(e.2),
        &mut values,
    );
    assert_eq!(read, usize::try_from(count).unwrap());
    assert_eq!(values, value_of(e.1, e.0, e.2).repeat(read));
    assert_eq!(
        g.remove_edges_between_inner(node(e.0), label(e.1), node(e.2)),
        count
    );
    assert!(!g.contains_edge_inner(node(e.0), label(e.1), node(e.2)));
    assert_eq!(
        g.remove_edges_between_inner(node(e.0), label(e.1), node(e.2)),
        0
    );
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
        let (u, l, v) = pick(&mut rng, step, (n, 3));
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
            probe(&g, &model, &mut rng, (n, 3));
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
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    let s = g.add_node().unwrap();
    let ts: Vec<NodeId> = (0..40).map(|_| g.add_node().unwrap()).collect();
    let mut rng = Rng(21);
    let mut model: BTreeMap<u32, u32> = BTreeMap::new();
    for round in 0..30_000_u64 {
        let t = ts[usize::try_from(rng.below(40)).unwrap()];
        g.add_edge_with(s, label(1), t, &round.to_le_bytes())
            .unwrap();
        *model.entry(t.id()).or_default() += 1;
    }
    let mut left: u32 = model.values().sum();
    for (&t, &k) in &model {
        assert_eq!(g.remove_edges_between_inner(s, label(1), node(t)), k);
        left -= k;
        assert_eq!(g.degree_inner(node(t), label(1), Direction::Incoming), 0);
        assert_eq!(g.degree_inner(s, label(1), Direction::Outgoing), left);
        let [out, into] = both_halves(&g, s, &ts);
        assert_eq!(out, into, "{t}");
    }
}

/// The values of the edges `read` gives, `width` bytes each, sorted.
fn sorted_values(width: usize, read: impl FnOnce(&mut Vec<u8>) -> usize) -> Vec<Vec<u8>> {
    let mut out = vec![0xEE];
    let count = read(&mut out);
    assert_eq!(out.remove(0), 0xEE);
    assert_eq!(out.len(), count * width);
    let mut values: Vec<Vec<u8>> = out.chunks(width.max(1)).map(<[u8]>::to_vec).collect();
    if width == 0 {
        values = vec![Vec::new(); count];
    }
    values.sort();
    values
}

/// Parallel edges of differing values from a hub, read between each pair: from the hub's
/// side, from the target's when it has fewer, and none the other way.
#[test]
fn parallel_edges_read_between_two_nodes() {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    let s = g.add_node().unwrap();
    let ts: Vec<NodeId> = (0..40).map(|_| g.add_node().unwrap()).collect();
    let mut rng = Rng(5);
    let mut model: BTreeMap<u32, Vec<Vec<u8>>> = BTreeMap::new();
    for round in 0..30_000_u64 {
        let t = ts[usize::try_from(rng.below(40)).unwrap()];
        let value = (round % 7).to_le_bytes();
        g.add_edge_with(s, label(1), t, &value).unwrap();
        model.entry(t.id()).or_default().push(value.to_vec());
    }
    let few = ts[0];
    g.add_edge_with(few, label(1), s, &[9; 8]).unwrap();
    for (&t, want) in &mut model {
        want.sort();
        let got = sorted_values(8, |out| {
            g.edges_between(s, label(1), Direction::Outgoing, node(t), out)
        });
        assert_eq!(&got, want, "{t}");
        let back = sorted_values(8, |out| {
            g.edges_between(node(t), label(1), Direction::Outgoing, s, out)
        });
        let into = sorted_values(8, |out| {
            g.edges_between(node(t), label(1), Direction::Incoming, s, out)
        });
        assert_eq!(&into, want, "{t}");
        let expected = if node(t) == few {
            vec![vec![9; 8]]
        } else {
            Vec::new()
        };
        assert_eq!(back, expected, "{t}");
    }
    assert_eq!(
        sorted_values(8, |out| g.edges_between(
            s,
            label(2),
            Direction::Outgoing,
            ts[1],
            out
        )),
        Vec::<Vec<u8>>::new()
    );
}

/// Edges between two hubs, read from the smaller one, which goes to thousands of other nodes:
/// only the leaves around the other end matter, wherever it falls among the targets.
#[test]
fn edges_read_between_two_hubs() {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    let s = g.add_node().unwrap();
    let all: Vec<NodeId> = (0..3000).map(|_| g.add_node().unwrap()).collect();
    let sinks: Vec<NodeId> = [0, 7, 400, 1499, 1500, 2600, 2999].map(|i| all[i]).to_vec();
    let mut rng = Rng(9);
    let mut model: BTreeMap<u32, Vec<Vec<u8>>> = BTreeMap::new();
    for (round, &o) in (0_u64..).zip(&all) {
        g.add_edge_with(s, label(1), o, &round.to_le_bytes())
            .unwrap();
        model
            .entry(o.id())
            .or_default()
            .push(round.to_le_bytes().to_vec());
        for &k in &sinks {
            if o != k {
                g.add_edge_with(o, label(1), k, &[0; 8]).unwrap();
                g.add_edge_with(o, label(1), k, &[1; 8]).unwrap();
            }
        }
    }
    for round in 0..200_u64 {
        let k = sinks[usize::try_from(rng.below(6)).unwrap()];
        let value = (round + 10_000).to_le_bytes();
        g.add_edge_with(s, label(1), k, &value).unwrap();
        model.entry(k.id()).or_default().push(value.to_vec());
    }
    for &k in &sinks {
        assert!(
            g.degree_inner(k, label(1), Direction::Incoming)
                > g.degree_inner(s, label(1), Direction::Outgoing)
        );
        let mut want = model.remove(&k.id()).unwrap_or_default();
        want.sort();
        let got = sorted_values(8, |out| {
            g.edges_between(s, label(1), Direction::Outgoing, k, out)
        });
        assert_eq!(got, want, "{}", k.id());
        let into = sorted_values(8, |out| {
            g.edges_between(k, label(1), Direction::Incoming, s, out)
        });
        assert_eq!(into, want, "{}", k.id());
    }
}

/// Edges without values between two hubs, thousands of them parallel across whole leaves
/// among edges to other nodes, are counted from either end.
#[test]
fn parallel_edges_without_values_counted_between_two_hubs() {
    let mut g = Graph::new();
    let mut others: Vec<NodeId> = (0..299).map(|_| g.add_node().unwrap()).collect();
    let [s, below, t] = [(); 3].map(|()| g.add_node().unwrap());
    others.push(below);
    others.extend((0..300).map(|_| g.add_node().unwrap()));
    let mut third: usize = 0;
    for _ in 0..40 {
        g.add_edge_inner(s, label(0), below).unwrap();
        g.add_edge_inner(s, label(0), others[3]).unwrap();
        third += 1;
    }
    let mut rng = Rng(13);
    let mut between: usize = 0;
    let mut back: usize = 0;
    for _ in 0..12_000 {
        let roll = rng.below(4);
        let o = others[usize::try_from(rng.below(600)).unwrap()];
        if roll == 0 {
            g.add_edge_inner(s, label(0), o).unwrap();
            third += usize::from(o == others[3]);
        } else if roll == 1 {
            g.add_edge_inner(o, label(0), t).unwrap();
        } else if roll == 2 {
            g.add_edge_inner(t, label(0), s).unwrap();
            back += 1;
        } else {
            g.add_edge_inner(s, label(0), t).unwrap();
            between += 1;
        }
    }
    let mut out = Vec::new();
    for d in [Direction::Outgoing, Direction::Incoming] {
        let (a, b) = if d == Direction::Outgoing {
            (s, t)
        } else {
            (t, s)
        };
        assert_eq!(g.edges_between(a, label(0), d, b, &mut out), between);
        assert_eq!(g.edges_between(b, label(0), d, a, &mut out), back);
    }
    assert_eq!(
        g.edges_between(s, label(0), Direction::Outgoing, others[3], &mut out),
        third
    );
    assert_eq!(out, Vec::<u8>::new());
}

/// Edges without values are counted, and leave nothing behind.
#[test]
fn edges_without_values_are_counted_between_two_nodes() {
    let mut g = Graph::new();
    let [a, b, c] = [(); 3].map(|()| g.add_node().unwrap());
    for _ in 0..5 {
        g.add_edge_inner(a, label(0), b).unwrap();
    }
    g.add_edge_inner(a, label(0), c).unwrap();
    let mut out = Vec::new();
    assert_eq!(
        g.edges_between(a, label(0), Direction::Outgoing, b, &mut out),
        5
    );
    assert_eq!(
        g.edges_between(a, label(0), Direction::Outgoing, c, &mut out),
        1
    );
    assert_eq!(
        g.edges_between(b, label(0), Direction::Outgoing, a, &mut out),
        0
    );
    assert_eq!(out, Vec::<u8>::new());
}

/// Undirected edges are read from either end, a self-loop once.
#[test]
fn undirected_edges_read_between_two_nodes() {
    let mut g = Graph::new();
    g.declare_width(label(2), Width::new(3).unwrap()).unwrap();
    let [a, b] = [(); 2].map(|()| g.add_node().unwrap());
    for k in 0..4_u8 {
        g.add_undirected_edge_with(a, label(2), b, &[k, k, k])
            .unwrap();
    }
    g.add_undirected_edge_with(a, label(2), a, &[7, 7, 7])
        .unwrap();
    let want: Vec<Vec<u8>> = (0..4_u8).map(|k| vec![k; 3]).collect();
    assert_eq!(
        sorted_values(3, |out| g.edges_between(
            a,
            label(2),
            Direction::Undirected,
            b,
            out
        )),
        want
    );
    assert_eq!(
        sorted_values(3, |out| g.edges_between(
            b,
            label(2),
            Direction::Undirected,
            a,
            out
        )),
        want
    );
    assert_eq!(
        sorted_values(3, |out| g.edges_between(
            a,
            label(2),
            Direction::Undirected,
            a,
            out
        )),
        vec![vec![7; 3]]
    );
    assert_eq!(
        sorted_values(3, |out| g.edges_between(
            a,
            label(2),
            Direction::Outgoing,
            b,
            out
        )),
        Vec::<Vec<u8>>::new()
    );
}

/// One edge of several between two nodes is removed or changed by its value, at both ends.
#[test]
fn an_edge_between_two_nodes_is_named_by_its_value() {
    let mut g = Graph::new();
    g.declare_width(label(2), Width::new(3).unwrap()).unwrap();
    let [a, b] = [(); 2].map(|()| g.add_node().unwrap());
    for v in [[1; 3], [2; 3], [2; 3], [3; 3]] {
        g.add_edge_with(a, label(2), b, &v).unwrap();
    }
    let between = |g: &Graph| {
        sorted_values(3, |out| {
            g.edges_between(a, label(2), Direction::Outgoing, b, out)
        })
    };
    assert_eq!(g.remove_edge_carrying(a, label(2), b, &[2; 3]), Ok(true));
    assert_eq!(between(&g), vec![vec![1; 3], vec![2; 3], vec![3; 3]]);
    assert_eq!(g.remove_edge_carrying(a, label(2), b, &[9; 3]), Ok(false));
    assert_eq!(
        g.remove_edge_carrying(a, label(2), b, &[1; 2]),
        Err(Error::WrongWidth)
    );
    assert_eq!(
        g.replace_edge_value(a, label(2), b, (&[3; 3], &[1; 3])),
        Ok(true)
    );
    assert_eq!(between(&g), vec![vec![1; 3], vec![1; 3], vec![2; 3]]);
    assert_eq!(
        g.replace_edge_value(a, label(2), b, (&[3; 3], &[1; 3])),
        Ok(false)
    );
    assert_eq!(
        g.replace_edge_value(a, label(2), b, (&[1; 3], &[1; 4])),
        Err(Error::WrongWidth)
    );
    assert_eq!(g.degree_inner(b, label(2), Direction::Incoming), 3);
    let mut into = Vec::new();
    g.visit_values(b, label(2), Direction::Incoming, |_, v| {
        into.push(v.to_vec());
    });
    into.sort();
    assert_eq!(into, between(&g));
}

/// An undirected edge, and a self-loop, is removed or changed by its value at both of its ends.
#[test]
fn an_undirected_edge_is_named_by_its_value() {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    let [a, b] = [(); 2].map(|()| g.add_node().unwrap());
    g.add_undirected_edge_with(a, label(1), b, &[1; 8]).unwrap();
    g.add_undirected_edge_with(a, label(1), b, &[2; 8]).unwrap();
    g.add_undirected_edge_with(a, label(1), a, &[3; 8]).unwrap();
    assert_eq!(
        g.replace_undirected_edge_value(b, label(1), a, (&[1; 8], &[4; 8])),
        Ok(true)
    );
    let want = vec![vec![2; 8], vec![4; 8]];
    assert_eq!(
        sorted_values(8, |out| g.edges_between(
            a,
            label(1),
            Direction::Undirected,
            b,
            out
        )),
        want
    );
    assert_eq!(
        sorted_values(8, |out| g.edges_between(
            b,
            label(1),
            Direction::Undirected,
            a,
            out
        )),
        want
    );
    assert_eq!(
        g.remove_undirected_edge_carrying(a, label(1), b, &[2; 8]),
        Ok(true)
    );
    assert_eq!(
        g.remove_undirected_edge_carrying(a, label(1), a, &[3; 8]),
        Ok(true)
    );
    assert_eq!(
        g.remove_undirected_edge_carrying(a, label(1), a, &[3; 8]),
        Ok(false)
    );
    assert_eq!(g.degree_inner(a, label(1), Direction::Undirected), 1);
    assert_eq!(g.degree_inner(b, label(1), Direction::Undirected), 1);
    assert_eq!(g.edge_count_inner(), 1);
}

/// Adding an edge among parallel ones hands back the values there were before it, as
/// `edges_between` reads them, from small buckets and from hubs at either end, self-loops too.
#[test]
fn an_edge_added_among_parallel_ones_gathers_them() {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(2).unwrap()).unwrap();
    let nodes: Vec<NodeId> = (0..6).map(|_| g.add_node().unwrap()).collect();
    let mut rng = Rng(29);
    for step in 0..6_000_u32 {
        let a = nodes[usize::try_from(rng.below(6)).unwrap()];
        let b = nodes[usize::try_from(rng.below(if step % 3 == 0 { 6 } else { 2 })).unwrap()];
        let l = u16::try_from(rng.below(2)).unwrap();
        let width = usize::from(l) * 2;
        let value = [u8::try_from(rng.below(4)).unwrap(); 2];
        let value = value.get(..width).unwrap();
        let undirected = rng.below(3) == 0;
        let d = if undirected {
            Direction::Undirected
        } else {
            Direction::Outgoing
        };
        let mut before = vec![9];
        let had = g.edges_between(a, label(l), d, b, &mut before);
        let mut out = vec![9];
        let count = if undirected {
            g.add_undirected_edge_among(a, label(l), b, value, &mut out)
        } else {
            g.add_edge_among(a, label(l), b, value, &mut out)
        }
        .unwrap();
        assert_eq!(count, had);
        assert_eq!(out.len(), before.len());
        if width > 0 {
            let sorted = |bytes: &[u8]| {
                let mut chunks: Vec<&[u8]> = bytes.chunks(width).collect();
                chunks.sort_unstable();
                chunks.concat()
            };
            assert_eq!(
                sorted(out.get(1..).unwrap()),
                sorted(before.get(1..).unwrap())
            );
        }
        let after = g.edges_between(a, label(l), d, b, &mut Vec::new());
        assert_eq!(after, count + 1);
    }
}

/// An edge that cannot be added leaves the buffer as it was.
#[test]
fn an_edge_not_added_among_parallel_ones_leaves_the_buffer() {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(2).unwrap()).unwrap();
    let [a, b] = [(); 2].map(|()| g.add_node().unwrap());
    g.add_edge_with(a, label(1), b, &[1, 2]).unwrap();
    let mut out = vec![5];
    assert_eq!(
        g.add_edge_among(a, label(1), b, &[1], &mut out),
        Err(Error::WrongWidth)
    );
    assert_eq!(
        g.add_undirected_edge_among(a, label(1), NodeId::new(99), &[1, 2], &mut out),
        Err(Error::UnknownNode)
    );
    assert_eq!(out, vec![5]);
    assert_eq!(g.add_edge_among(a, label(1), b, &[3, 4], &mut out), Ok(1));
    assert_eq!(out, vec![5, 1, 2]);
}

/// The values of the edges of label 1 `from` has with `to`, sorted.
fn values_of(g: &Graph, from: NodeId, direction: Direction, to: NodeId) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    g.visit_values(from, label(1), direction, |end, v| {
        if end == to {
            out.push(v.to_vec());
        }
    });
    out.sort();
    out
}

/// What a test adds: `count` edges carrying one of `kinds` values of `width` bytes between two
/// nodes, among as many to `others` other nodes.
struct Case {
    width: usize,
    count: u32,
    kinds: u64,
    others: u64,
}

impl Case {
    fn value(&self, rng: &mut Rng) -> Vec<u8> {
        let x = rng.below(self.kinds);
        let bytes = x.to_be_bytes().into_iter().chain(x.to_le_bytes());
        bytes.cycle().take(self.width).collect()
    }

    /// The nodes, the two of the edges first.
    fn nodes(&self, g: &mut Graph) -> Vec<NodeId> {
        g.declare_width(
            label(1),
            Width::new(self.width.try_into().unwrap()).unwrap(),
        )
        .unwrap();
        (0..self.others + 2)
            .map(|_| g.add_node().unwrap())
            .collect()
    }

    /// Every edge, by `add`, giving the values of those between the first two nodes.
    fn fill(
        &self,
        rng: &mut Rng,
        ns: &[NodeId],
        mut add: impl FnMut(NodeId, &[u8]),
    ) -> Vec<Vec<u8>> {
        let mut values = Vec::new();
        while values.len() < usize::try_from(self.count).unwrap() {
            let to = usize::try_from(1 + rng.below(self.others + 1)).unwrap();
            let value = self.value(rng);
            add(ns[to], &value);
            if to == 1 {
                values.push(value);
            }
        }
        values
    }

    /// Some of `values`, one in `of` of them, some twice, and some that no edge carries.
    fn gone(&self, rng: &mut Rng, values: &[Vec<u8>], of: u64) -> Vec<Vec<u8>> {
        let mut gone = vec![vec![0xEE; self.width]];
        for value in values {
            match rng.below(of * 8) {
                0 => gone.extend([value.clone(), value.clone()]),
                1..=7 => gone.push(value.clone()),
                _ => {}
            }
        }
        gone
    }
}

fn borrowed(values: &[Vec<u8>]) -> Vec<&[u8]> {
    values.iter().map(Vec::as_slice).collect()
}

/// `values` without one of each of `gone`, sorted, and how many there were.
fn without(mut values: Vec<Vec<u8>>, gone: &[Vec<u8>]) -> (Vec<Vec<u8>>, u32) {
    values.sort();
    let mut taken = 0;
    for value in gone {
        if let Ok(at) = values.binary_search(value) {
            values.remove(at);
            taken += 1;
        }
    }
    (values, taken)
}

const CASES: [Case; 7] = [
    Case {
        width: 8,
        count: 3,
        kinds: 1 << 40,
        others: 0,
    },
    Case {
        width: 1,
        count: 40,
        kinds: 4,
        others: 3,
    },
    Case {
        width: 0,
        count: 60,
        kinds: 1,
        others: 1,
    },
    Case {
        width: 16,
        count: 200,
        kinds: 1 << 40,
        others: 1,
    },
    Case {
        width: 8,
        count: 3000,
        kinds: 1 << 40,
        others: 0,
    },
    Case {
        width: 3,
        count: 3000,
        kinds: 300,
        others: 5,
    },
    Case {
        width: 32,
        count: 1500,
        kinds: 1 << 40,
        others: 40,
    },
];

/// Directed edges go from both ends, as many as there are of each value and no others.
#[test]
fn edges_go_by_their_values() {
    for (seed, case) in CASES.iter().enumerate() {
        for of in [1, 2, 8] {
            let mut rng = Rng(97 + u64::try_from(seed).unwrap() + of);
            let mut g = Graph::new();
            let ns = case.nodes(&mut g);
            let (a, b) = (ns[0], ns[1]);
            let values = case.fill(&mut rng, &ns, |to, v| {
                g.add_edge_with(a, label(1), to, v).unwrap();
            });
            let gone = case.gone(&mut rng, &values, of);
            let all = g.edge_count_inner();
            let (left, taken) = without(values, &gone);
            let removed = g.remove_edges_carrying_inner(a, label(1), b, &borrowed(&gone));
            assert_eq!(removed, Ok(taken));
            assert_eq!(values_of(&g, a, Direction::Outgoing, b), left);
            assert_eq!(values_of(&g, b, Direction::Incoming, a), left);
            assert_eq!(g.edge_count_inner(), all - u64::from(taken));
            assert!(Graph::open_checked(g.into_memory()).is_ok());
        }
    }
}

/// Undirected edges go from both ends, and self-loops once.
#[test]
fn undirected_edges_go_by_their_values() {
    for (seed, case) in CASES.iter().enumerate() {
        for looped in [false, true] {
            let mut rng = Rng(31 + u64::try_from(seed).unwrap());
            let mut g = Graph::new();
            let mut ns = case.nodes(&mut g);
            if looped {
                ns[1] = ns[0];
            }
            let (a, b) = (ns[0], ns[1]);
            let values = case.fill(&mut rng, &ns, |to, v| {
                g.add_undirected_edge_with(a, label(1), to, v).unwrap();
            });
            let gone = case.gone(&mut rng, &values, 2);
            let all = g.edge_count_inner();
            let (left, taken) = without(values, &gone);
            // Named from the other end than they were added from.
            let removed =
                g.remove_undirected_edges_carrying_inner(b, label(1), a, &borrowed(&gone));
            assert_eq!(removed, Ok(taken));
            assert_eq!(values_of(&g, a, Direction::Undirected, b), left);
            assert_eq!(values_of(&g, b, Direction::Undirected, a), left);
            assert_eq!(g.edge_count_inner(), all - u64::from(taken));
            assert!(Graph::open_checked(g.into_memory()).is_ok());
        }
    }
}

/// A third of the edges at a time, until a hub is an array, then in its head, then gone.
#[test]
fn edges_go_a_few_at_a_time() {
    let case = &CASES[4];
    let mut rng = Rng(5);
    let mut g = Graph::new();
    let ns = case.nodes(&mut g);
    let (a, b) = (ns[0], ns[1]);
    let mut left = case.fill(&mut rng, &ns, |to, v| {
        g.add_edge_with(a, label(1), to, v).unwrap();
    });
    while !left.is_empty() {
        let gone: Vec<_> = left.iter().step_by(3).cloned().collect();
        let (rest, taken) = without(left, &gone);
        assert_eq!(
            g.remove_edges_carrying_inner(a, label(1), b, &borrowed(&gone)),
            Ok(taken)
        );
        assert_eq!(values_of(&g, b, Direction::Incoming, a), rest);
        left = rest;
        g = Graph::open_checked(g.into_memory()).unwrap();
    }
    assert_eq!(g.degree_inner(a, label(1), Direction::Outgoing), 0);
    assert_eq!(g.edge_count_inner(), 0);
}

/// Nothing is removed for no values, for values no edge carries, between nodes no edge joins, or
/// when one value is too wide.
#[test]
fn nothing_goes_without_a_value() {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(2).unwrap()).unwrap();
    let [a, b, c] = [(); 3].map(|()| g.add_node().unwrap());
    g.add_edge_with(a, label(1), b, &[1; 2]).unwrap();
    g.add_undirected_edge_with(a, label(1), b, &[1; 2]).unwrap();
    for (from, to, values, want) in [
        (a, b, &[][..], Ok(0)),
        (a, b, &[&[2; 2][..]], Ok(0)),
        (a, c, &[&[1; 2]], Ok(0)),
        (b, a, &[&[1; 2]], Ok(0)),
        (a, b, &[&[1; 2], &[1; 3]], Err(Error::WrongWidth)),
        (a, b, &[&[], &[1; 2]], Err(Error::WrongWidth)),
    ] {
        assert_eq!(
            g.remove_edges_carrying_inner(from, label(1), to, values),
            want
        );
        if (from, to) != (b, a) {
            let removed = g.remove_undirected_edges_carrying_inner(from, label(1), to, values);
            assert_eq!(removed, want);
        }
        assert_eq!(g.edge_count_inner(), 2);
    }
    let twice: [&[u8]; 2] = [&[1; 2]; 2];
    assert_eq!(g.remove_edges_carrying_inner(a, label(1), b, &twice), Ok(1));
    assert_eq!(
        g.remove_undirected_edges_carrying_inner(b, label(1), a, &twice),
        Ok(1)
    );
    assert_eq!(g.edge_count_inner(), 0);
}

/// A run is searched in one way up to 32 targets, in another up to 64 and in a third past that:
/// each tells the same, for targets of two bytes and of four.
#[test]
fn contains_edge_at_each_length_of_a_run() {
    for first in [1, 70_000] {
        let mut g = graph();
        for _ in 0..first + 300 {
            g.add_node().unwrap();
        }
        for count in 1..=130 {
            g.add_edge_with(node(0), label(0), node(first + 2 * (count - 1)), &[])
                .unwrap();
            // The first target, the last, and what lies before, between and after them.
            for k in 0..=2 * count {
                let there = k % 2 == 1;
                assert_eq!(
                    g.contains_edge_inner(node(0), label(0), node(first + k - 1)),
                    there,
                    "{count} targets from {first}, {k}"
                );
            }
        }
    }
}
