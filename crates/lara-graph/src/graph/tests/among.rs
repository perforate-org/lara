//! Removing many parallel edges at once by the values they carry, against removing them one at a
//! time.

use super::*;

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
