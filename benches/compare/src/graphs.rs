//! The graphs compared on, and the nodes and edges each run reads and removes. Every generator
//! is seeded, so every library sees the same edges in the same order.

use rand::{Rng, SeedableRng, rngs::StdRng};

/// A directed edge with a label. Every read is of label 0, outgoing.
#[derive(Clone, Copy)]
pub struct Edge {
    pub source: u32,
    pub target: u32,
    pub label: u16,
}

/// The shape of a graph.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// Heavy-tailed degrees like a social graph's: sources drawn as `u²`, targets as `u³` of the
    /// node range, so that low ids are hubs. One label.
    Skew,
    /// `Skew`'s edges with one of four labels each, drawn uniformly.
    Labels,
    /// A Chung–Lu power-law graph (exponent 2.1), with node ids shuffled so that hubs are
    /// scattered. One label.
    Power,
    /// Every node has the same out-degree: node `i`'s `j`-th edge goes to `(i + 7919 j) mod n`.
    /// One label.
    Ring,
}

impl Shape {
    pub const NAMES: [&str; 4] = ["skew", "labels", "power", "ring"];

    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "skew" => Some(Self::Skew),
            "labels" => Some(Self::Labels),
            "power" => Some(Self::Power),
            "ring" => Some(Self::Ring),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Skew => "skew",
            Self::Labels => "labels",
            Self::Power => "power",
            Self::Ring => "ring",
        }
    }
}

/// A graph and what a run does with it.
pub struct Workload {
    pub nodes: u32,
    pub edges: Vec<Edge>,
    /// Nodes whose neighbours are read one hop out.
    pub one: Vec<u32>,
    /// Nodes from which every 2-hop path is counted.
    pub two: Vec<u32>,
    /// Nodes from which every 3-hop path is counted.
    pub three: Vec<u32>,
    /// Indexes into `edges` of the edges removed, in order.
    pub removals: Vec<usize>,
}

impl Workload {
    pub fn new(shape: Shape, nodes: u32, edges: usize) -> Self {
        let pairs = match shape {
            Shape::Skew | Shape::Labels => skewed(nodes, edges, 7),
            Shape::Power => power_law(nodes, edges, 23),
            Shape::Ring => ring(nodes, edges),
        };
        let mut labels = StdRng::seed_from_u64(19);
        let edges: Vec<Edge> = pairs
            .into_iter()
            .map(|(source, target)| Edge {
                source,
                target,
                label: if shape == Shape::Labels {
                    labels.gen_range(0..4)
                } else {
                    0
                },
            })
            .collect();
        // A power-law graph's hubs make each multi-hop start costly: fewer starts.
        let (two, three) = if shape == Shape::Power {
            (200, 5)
        } else {
            (2_000, 200)
        };
        let removals = if shape == Shape::Power {
            20_000.min(edges.len() / 10)
        } else {
            edges.len() / 10
        };
        let mut rng = StdRng::seed_from_u64(17);
        let mut order: Vec<usize> = (0..edges.len()).collect();
        for i in (1..order.len()).rev() {
            order.swap(i, rng.gen_range(0..=i));
        }
        order.truncate(removals);
        Self {
            nodes,
            one: probes(nodes, 200_000, 11),
            two: probes(nodes, two, 13),
            three: probes(nodes, three, 29),
            removals: order,
            edges,
        }
    }
}

fn probes(nodes: u32, count: usize, seed: u64) -> Vec<u32> {
    let mut rng = StdRng::seed_from_u64(seed);
    (0..count).map(|_| rng.gen_range(0..nodes)).collect()
}

/// `fraction` of the way through `0..nodes`, rounded down.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "a fraction in [0, 1) of a u32 fits a u32"
)]
fn at(fraction: f64, nodes: u32) -> u32 {
    (fraction * f64::from(nodes)) as u32 % nodes
}

fn skewed(nodes: u32, edges: usize, seed: u64) -> Vec<(u32, u32)> {
    let mut rng = StdRng::seed_from_u64(seed);
    (0..edges)
        .map(|_| {
            let a: f64 = rng.r#gen();
            let b: f64 = rng.r#gen();
            (at(a * a, nodes), at(b * b * b, nodes))
        })
        .collect()
}

fn power_law(nodes: u32, edges: usize, seed: u64) -> Vec<(u32, u32)> {
    let mut rng = StdRng::seed_from_u64(seed);
    let exponent = -1.0 / (2.1 - 1.0);
    let mut total = 0.0;
    let cumulative: Vec<f64> = (0..nodes)
        .map(|i| {
            total += f64::from(i + 1).powf(exponent);
            total
        })
        .collect();
    let mut ids: Vec<u32> = (0..nodes).collect();
    for i in (1..ids.len()).rev() {
        ids.swap(i, rng.gen_range(0..=i));
    }
    let last = ids.len().saturating_sub(1);
    let pick = |rng: &mut StdRng| {
        let x = rng.r#gen::<f64>() * total;
        let rank = cumulative.partition_point(|&c| c < x).min(last);
        ids.get(rank).copied().unwrap_or_default()
    };
    (0..edges)
        .map(|_| (pick(&mut rng), pick(&mut rng)))
        .collect()
}

fn ring(nodes: u32, edges: usize) -> Vec<(u32, u32)> {
    let per_node = edges / usize::try_from(nodes).unwrap_or(usize::MAX);
    let n = u64::from(nodes);
    (1..=u64::try_from(per_node).unwrap_or(0))
        .flat_map(|j| {
            (0..nodes).map(move |i| {
                let target = (u64::from(i) + j * 7919) % n;
                (i, u32::try_from(target).unwrap_or_default())
            })
        })
        .collect()
}
