//! The reads every library runs, written once over [`Adjacency`]: each library supplies only
//! how it visits a node's neighbours.

use crate::graphs::Workload;
use crate::measure::{found, per_path, timed};
use std::hint::black_box;
use std::time::Instant;

/// Whether a library reads many nodes in one call.
pub enum Batch {
    Read,
    Unsupported,
}

/// A graph's label-0 outgoing edges, read by node.
pub trait Adjacency {
    /// Calls `f` with the target of each of `node`'s edges.
    fn visit(&self, node: u32, f: impl FnMut(u32));

    /// Whether [`Self::visit_each`] reads in batches.
    const BATCH: Batch = Batch::Unsupported;

    /// Calls `f` with the target of each edge of each of `nodes`, in one call where the library
    /// has such a read ([`Self::BATCH`]); nothing where it has none.
    fn visit_each(&self, _nodes: &[u32], _f: impl FnMut(u32)) {}
}

/// Runs the reads: one hop from each of `workload.one`, by node and in batches, and every 2-hop
/// and 3-hop path from `workload.two` and `workload.three`.
pub fn run<G: Adjacency>(graph: &G, workload: &Workload) {
    let mut sum = 0u64;
    let edges = timed("1-hop", workload.one.len(), || {
        hops(graph, &workload.one, 1, &mut sum)
    });
    found("edges read in 1-hop", edges);
    match G::BATCH {
        Batch::Read => timed("1-hop (batch)", workload.one.len(), || {
            graph.visit_each(&workload.one, |x| sum ^= u64::from(x));
        }),
        Batch::Unsupported => {}
    }
    let paths = timed("2-hop", workload.two.len(), || {
        hops(graph, &workload.two, 2, &mut sum)
    });
    found("2-hop paths", paths);
    let start = Instant::now();
    let paths = timed("3-hop", workload.three.len(), || {
        hops(graph, &workload.three, 3, &mut sum)
    });
    per_path(start.elapsed(), paths);
    black_box(sum);
}

/// Counts the paths of `depth` edges from each of `starts`, folding their last nodes into `sum`.
/// Each level's nodes are collected before the next level is read, as a traversal that keeps
/// a frontier does.
fn hops<G: Adjacency>(graph: &G, starts: &[u32], depth: usize, sum: &mut u64) -> u64 {
    let mut levels = vec![Vec::new(); depth.saturating_sub(1)];
    starts
        .iter()
        .map(|&v| paths(graph, v, &mut levels, sum))
        .sum()
}

fn paths<G: Adjacency>(graph: &G, node: u32, levels: &mut [Vec<u32>], sum: &mut u64) -> u64 {
    let Some((level, deeper)) = levels.split_first_mut() else {
        let mut count = 0;
        graph.visit(node, |x| {
            *sum = sum.wrapping_add(u64::from(x));
            count += 1;
        });
        return count;
    };
    level.clear();
    graph.visit(node, |x| level.push(x));
    level.iter().map(|&x| paths(graph, x, deeper, sum)).sum()
}
