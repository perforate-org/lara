//! Dealing each chunk's halves to ranges of nodes.

use super::{Plan, first_half, take};
use crate::graph::write::bulk::halves::{Half, UNASSIGNED, each_half};
use crate::input::Edge;
use crate::store::corrupt::corrupt;
use alloc::vec::Vec;

/// How many halves of each chunk fall in each range, a row per chunk.
pub(super) fn count(plan: &Plan<'_, '_>) -> Vec<Vec<usize>> {
    let mut counts: Vec<Vec<usize>> = plan.chunks.iter().map(|_| Vec::new()).collect();
    std::thread::scope(|scope| {
        for (&(_, chunk), row) in plan.chunks.iter().zip(&mut counts) {
            scope.spawn(move || *row = count_chunk(plan, chunk));
        }
    });
    counts
}

/// How many halves of `chunk` fall in each range.
fn count_chunk(plan: &Plan<'_, '_>, chunk: &[Edge<'_>]) -> Vec<usize> {
    let mut row = alloc::vec![0; plan.ranges];
    for edge in chunk {
        each_half(edge, 0, |half| match row.get_mut(plan.range_of(&half)) {
            Some(count) => *count += 1,
            None => corrupt("a bulk half beyond the node count"),
        });
    }
    row
}

/// A chunk of edges to deal.
struct Chunk<'e, 'a, 'c> {
    /// The index of its first edge.
    start: usize,
    edges: &'e [Edge<'a>],
    /// Its halves per range.
    counts: &'c [usize],
    /// Where its halves start among all dealt.
    base: usize,
}

/// Each chunk's halves dealt to their ranges, range after range in a buffer of the chunk's own,
/// each in input order; and each edge's row of `places`, where its halves went: chunk after
/// chunk, as `positions` lies.
pub(super) fn deal(
    plan: &Plan<'_, '_>,
    counts: &[Vec<usize>],
    places: &mut [[u32; 2]],
) -> Vec<Vec<Half>> {
    let mut dealt: Vec<Vec<Half>> = plan.chunks.iter().map(|_| Vec::new()).collect();
    let mut rows = places;
    let mut base = 0usize;
    std::thread::scope(|scope| {
        for ((&(start, edges), counts), buffer) in plan.chunks.iter().zip(counts).zip(&mut dealt) {
            let (mine, left) = take(core::mem::take(&mut rows), edges.len());
            rows = left;
            let chunk = Chunk {
                start,
                edges,
                counts,
                base,
            };
            base += counts.iter().sum::<usize>();
            scope.spawn(move || *buffer = deal_chunk(plan, &chunk, mine));
        }
    });
    dealt
}

/// Deals one chunk into a buffer of its own, writing its edges' `rows`.
fn deal_chunk(plan: &Plan<'_, '_>, chunk: &Chunk<'_, '_, '_>, rows: &mut [[u32; 2]]) -> Vec<Half> {
    let Some(placeholder) = chunk.edges.first().and_then(first_half) else {
        return Vec::new();
    };
    let mut buffer = alloc::vec![placeholder; chunk.counts.iter().sum()];
    // Where each range's next half goes in the buffer.
    let mut next: Vec<usize> = chunk
        .counts
        .iter()
        .scan(0usize, |at, &count| {
            let first = *at;
            *at += count;
            Some(first)
        })
        .collect();
    for ((index, edge), row) in (chunk.start..).zip(chunk.edges).zip(rows) {
        let index = u32::try_from(index).unwrap_or(UNASSIGNED);
        *row = [UNASSIGNED; 2];
        each_half(edge, index, |half| {
            let Some(at) = next.get_mut(plan.range_of(&half)) else {
                corrupt("a bulk half beyond the node count");
            };
            match buffer.get_mut(*at) {
                Some(slot) => *slot = half,
                None => corrupt("a bulk range fuller than counted"),
            }
            if let Some(cell) = row.get_mut(half.column()) {
                *cell = u32::try_from(chunk.base + *at).unwrap_or(UNASSIGNED);
            }
            *at += 1;
        });
    }
    buffer
}
