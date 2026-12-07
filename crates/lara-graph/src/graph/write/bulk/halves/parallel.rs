//! [`split`](super::split) on several threads, with the same result.
//!
//! The one-thread split counts each half into its group and writes it straight to its place: two
//! scattered passes over millions of groups, each step a likely cache miss. Here each thread first
//! deals its chunk of the edges to ranges of nodes, a few dozen streams written in order, and each
//! range is then split on its own, its groups' counters small enough to stay in cache. Ranges are
//! independent, so threads take runs of whole ranges, and the runs are the result: a bulk load
//! reads its nodes run after run, and no thread waits for one buffer of every half to be filled.
//!
//! A range takes its halves chunk after chunk, each in input order, as the one-thread split visits
//! them, so each half gets the same place and the same position.
//!
//! Positions are written beside the dealt halves, in order, rather than to their edges' rows, a
//! scattered write per half; each edge's row keeps where its halves were dealt, written in input
//! order, and the result reads the positions through it.

mod deal;
mod ranges;

use super::{Grouping, Half, UNASSIGNED, each_half, edge_refs};
use crate::id::Halves;
use crate::input::Edge;
use crate::store::corrupt::corrupt;
use alloc::vec::Vec;
use core::num::NonZeroUsize;

/// Groups a range holds at most: their counters, 8 bytes each, take 256 KiB, which a core's cache
/// holds.
const RANGE_GROUPS: usize = 1 << 15;

/// Where each half was dealt and its position in its bucket.
pub(in crate::graph::write::bulk) struct Dealt {
    /// Per input edge, where its `[canonical, other]` halves were dealt: an index into
    /// `positions`, or [`UNASSIGNED`] for a half it does not have.
    places: Vec<[u32; 2]>,
    /// The position of each half: chunk after chunk, each in the order it dealt them.
    positions: Vec<u32>,
}

/// How [`split`] cuts the work: nodes into ranges and edges into chunks.
struct Plan<'e, 'a> {
    /// Nodes per range, as a shift.
    shift: u32,
    ranges: usize,
    /// Each chunk's first edge and its edges.
    chunks: Vec<(usize, &'e [Edge<'a>])>,
    grouping: Grouping,
}

impl Plan<'_, '_> {
    /// The range of `half`'s node.
    fn range_of(&self, half: &Half) -> usize {
        usize::try_from(half.node_index() >> self.shift).unwrap_or(usize::MAX)
    }
}

/// [`split`](super::split) on `threads` threads: the same halves in the same order, in runs of
/// whole nodes, and the same positions.
pub(in crate::graph::write::bulk) fn split(
    edges: &[Edge<'_>],
    node_count: u32,
    threads: NonZeroUsize,
) -> (Vec<Vec<Half>>, Dealt) {
    let grouping = Grouping::of(edges);
    // The most nodes, a power of two, whose groups fit a range.
    let nodes = (RANGE_GROUPS / grouping.per_node.max(1)).max(1);
    let shift = nodes.ilog2();
    let chunk = edges.len().div_ceil(threads.get()).max(1);
    let plan = Plan {
        shift,
        ranges: usize::try_from(node_count.checked_shr(shift).unwrap_or(0))
            .unwrap_or(0)
            .saturating_add(1),
        chunks: (0..).step_by(chunk).zip(edges.chunks(chunk)).collect(),
        grouping,
    };
    let counts = deal::count(&plan);
    let totals: Vec<usize> = counts.iter().map(|row| row.iter().sum()).collect();
    // Zeroed, so that the allocations are not written here but by the threads that fill them.
    let mut places = alloc::vec![[0u32; 2]; edges.len()];
    let mut positions = alloc::vec![0u32; totals.iter().sum()];
    let dealt = deal::deal(&plan, &counts, &mut places);
    let outputs = ranges::Outputs {
        places: &places,
        positions: &mut positions,
    };
    let runs = ranges::split_ranges(&plan, (&counts, dealt), outputs, threads);
    (runs, Dealt { places, positions })
}

/// Any half of `edge`.
fn first_half(edge: &Edge<'_>) -> Option<Half> {
    let mut first = None;
    each_half(edge, 0, |half| first = first.or(Some(half)));
    first
}

/// The first `len` items of `rest` and those after: `rest` holds at least `len`, as counted.
fn take<T>(rest: &mut [T], len: usize) -> (&mut [T], &mut [T]) {
    rest.split_at_mut_checked(len)
        .unwrap_or_else(|| corrupt("a bulk range longer than counted"))
}

/// [`edge_halves`](super::edge_halves) on `threads` threads.
pub(in crate::graph::write::bulk) fn edge_halves(
    edges: &[Edge<'_>],
    dealt: &Dealt,
    threads: NonZeroUsize,
) -> Vec<Halves> {
    let chunk = edges.len().div_ceil(threads.get()).max(1);
    let mut parts: Vec<Vec<Halves>> = edges.chunks(chunk).map(|_| Vec::new()).collect();
    let position = |at: u32| {
        usize::try_from(at)
            .ok()
            .and_then(|at| dealt.positions.get(at))
            .copied()
            .unwrap_or(UNASSIGNED)
    };
    std::thread::scope(|scope| {
        for ((edges, rows), part) in edges
            .chunks(chunk)
            .zip(dealt.places.chunks(chunk))
            .zip(&mut parts)
        {
            scope.spawn(move || {
                part.reserve_exact(edges.len());
                for (edge, &[first, second]) in edges.iter().zip(rows) {
                    part.push(edge_refs(edge, position(first), position(second)));
                }
            });
        }
    });
    let mut out = Vec::with_capacity(edges.len());
    for part in parts {
        out.extend(part);
    }
    out
}
