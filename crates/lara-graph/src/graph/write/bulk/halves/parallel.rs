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

use super::{Grouping, Half, Positions, UNASSIGNED, each_half, edge_refs, starts};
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
    let counts = count(&plan);
    let totals: Vec<usize> = counts.iter().map(|row| row.iter().sum()).collect();
    // Zeroed, so that the allocations are not written here but by the threads that fill them.
    let mut places = alloc::vec![[0u32; 2]; edges.len()];
    let mut positions = alloc::vec![0u32; totals.iter().sum()];
    let dealt = deal(&plan, &counts, &mut places);
    let runs = split_ranges(&plan, &counts, dealt, &places, &mut positions, threads);
    (runs, Dealt { places, positions })
}

/// How many halves of each chunk fall in each range, a row per chunk.
fn count(plan: &Plan<'_, '_>) -> Vec<Vec<usize>> {
    let mut counts: Vec<Vec<usize>> = plan.chunks.iter().map(|_| Vec::new()).collect();
    std::thread::scope(|scope| {
        for (&(_, chunk), row) in plan.chunks.iter().zip(&mut counts) {
            scope.spawn(move || {
                *row = alloc::vec![0; plan.ranges];
                for edge in chunk {
                    each_half(edge, 0, |half| match row.get_mut(plan.range_of(&half)) {
                        Some(count) => *count += 1,
                        None => corrupt("a bulk half beyond the node count"),
                    });
                }
            });
        }
    });
    counts
}

/// Each chunk's halves dealt to their ranges, range after range in a buffer of the chunk's own,
/// each in input order; and each edge's row of `places`, where its halves went: chunk after
/// chunk, as `positions` lies.
fn deal(plan: &Plan<'_, '_>, counts: &[Vec<usize>], places: &mut [[u32; 2]]) -> Vec<Vec<Half>> {
    let mut dealt: Vec<Vec<Half>> = plan.chunks.iter().map(|_| Vec::new()).collect();
    let mut rows = places;
    let mut first = 0usize;
    std::thread::scope(|scope| {
        for ((&(start, chunk), row_counts), buffer) in
            plan.chunks.iter().zip(counts).zip(&mut dealt)
        {
            let (mine, left) = take(core::mem::take(&mut rows), chunk.len());
            rows = left;
            let base = first;
            first += row_counts.iter().sum::<usize>();
            scope.spawn(move || deal_chunk(plan, (start, chunk), row_counts, base, buffer, mine));
        }
    });
    dealt
}

/// Deals one chunk, its edges from `start` on, into `buffer`: `counts` halves per range, the
/// chunk's halves starting at `base` among all.
fn deal_chunk(
    plan: &Plan<'_, '_>,
    (start, chunk): (usize, &[Edge<'_>]),
    counts: &[usize],
    base: usize,
    buffer: &mut Vec<Half>,
    rows: &mut [[u32; 2]],
) {
    let Some(placeholder) = chunk.first().and_then(first_half) else {
        return;
    };
    *buffer = alloc::vec![placeholder; counts.iter().sum()];
    // Where each range's next half goes in the buffer.
    let mut next: Vec<usize> = counts
        .iter()
        .scan(0usize, |at, &count| {
            let first = *at;
            *at += count;
            Some(first)
        })
        .collect();
    for ((index, edge), row) in (start..).zip(chunk).zip(rows) {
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
                *cell = u32::try_from(base + *at).unwrap_or(UNASSIGNED);
            }
            *at += 1;
        });
    }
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

/// One chunk's share of a range: its halves, where they start among all dealt, and their
/// positions.
struct Share<'a> {
    halves: &'a [Half],
    first: usize,
    positions: &'a mut [u32],
}

/// A range's halves, as shares of every chunk in order.
type Range<'a> = Vec<Share<'a>>;

/// Splits every range, threads taking runs of whole ranges of about the same number of halves;
/// each run is a buffer of its own.
fn split_ranges(
    plan: &Plan<'_, '_>,
    counts: &[Vec<usize>],
    dealt: Vec<Vec<Half>>,
    places: &[[u32; 2]],
    positions: &mut [u32],
    threads: NonZeroUsize,
) -> Vec<Vec<Half>> {
    // Each chunk's buffer and positions, cut into its shares of the ranges.
    let mut ranges: Vec<Range<'_>> = (0..plan.ranges).map(|_| Vec::new()).collect();
    let mut rest_positions = positions;
    let mut first = 0usize;
    for (buffer, row) in dealt.iter().zip(counts) {
        let mut rest: &[Half] = buffer;
        for (range, &len) in ranges.iter_mut().zip(row) {
            let (halves, left) = rest
                .split_at_checked(len)
                .unwrap_or_else(|| corrupt("a bulk range longer than counted"));
            rest = left;
            let (positions, left) = take(core::mem::take(&mut rest_positions), len);
            rest_positions = left;
            range.push(Share {
                halves,
                first,
                positions,
            });
            first += len;
        }
    }
    let total = first;
    let per_thread = total.div_ceil(threads.get()).max(1);
    // Runs of whole ranges, each with its first range.
    let mut runs: Vec<(u32, Vec<Range<'_>>)> = Vec::new();
    let mut held = per_thread;
    for (index, range) in (0u32..).zip(ranges) {
        let len: usize = range.iter().map(|share| share.halves.len()).sum();
        if held >= per_thread {
            runs.push((index, Vec::new()));
            held = 0;
        }
        if let Some((_, run)) = runs.last_mut() {
            run.push(range);
        }
        held += len;
    }
    let mut out: Vec<Vec<Half>> = runs.iter().map(|_| Vec::new()).collect();
    std::thread::scope(|scope| {
        for ((first, run), out) in runs.into_iter().zip(&mut out) {
            scope.spawn(move || {
                let mut splitter = Splitter {
                    plan,
                    places,
                    groups: Vec::new(),
                    slots: Vec::new(),
                };
                *out = splitter.split_run(first, run);
            });
        }
    });
    drop(dealt);
    out
}

/// A thread splitting a run of ranges.
struct Splitter<'p, 'e, 'a> {
    plan: &'p Plan<'e, 'a>,
    places: &'p [[u32; 2]],
    /// Each group's counters, as in [`split`](super::split), kept from one range to the next.
    groups: Vec<[u32; 2]>,
    /// The group of each of a range's halves.
    slots: Vec<usize>,
}

impl Splitter<'_, '_, '_> {
    /// Splits the ranges of a run, the first numbered `first`, into one buffer.
    fn split_run(&mut self, first: u32, mut run: Vec<Range<'_>>) -> Vec<Half> {
        let len = run.iter().flatten().map(|share| share.halves.len()).sum();
        let Some(&placeholder) = run.iter().flatten().find_map(|share| share.halves.first()) else {
            return Vec::new();
        };
        let mut out = alloc::vec![placeholder; len];
        let mut rest: &mut [Half] = &mut out;
        for (range, shares) in (first..).zip(&mut run) {
            let len = shares.iter().map(|share| share.halves.len()).sum();
            let (mine, left) = take(core::mem::take(&mut rest), len);
            rest = left;
            self.split_range(range, shares, mine);
        }
        out
    }

    /// Sorts one range's halves, in input order, into `out` by group as the one-thread split
    /// places them, and gives each its position.
    fn split_range(&mut self, range: u32, shares: &mut [Share<'_>], out: &mut [Half]) {
        let grouping = &self.plan.grouping;
        let first = range.checked_shl(self.plan.shift).unwrap_or(u32::MAX);
        let Self { groups, slots, .. } = self;
        groups.clear();
        groups.resize(grouping.per_node << self.plan.shift, [0; 2]);
        // Each half's group, found once: counted, then placed.
        slots.clear();
        for half in shares.iter().flat_map(|share| share.halves) {
            let slot = grouping
                .slot(half, first)
                .filter(|&slot| slot < groups.len())
                .unwrap_or_else(|| corrupt("a bulk half beyond its range"));
            if let Some(group) = groups.get_mut(slot) {
                group[0] += 1;
            }
            slots.push(slot);
        }
        starts(groups);
        let mut slots = slots.iter();
        for share in shares.iter_mut() {
            for ((half, position), &slot) in share
                .halves
                .iter()
                .zip(share.positions.iter_mut())
                .zip(&mut slots)
            {
                let Some(group) = groups.get_mut(slot) else {
                    continue;
                };
                let [start, at] = *group;
                group[1] = at + 1;
                if let Some(to) = usize::try_from(start + at)
                    .ok()
                    .and_then(|to| out.get_mut(to))
                {
                    *to = *half;
                }
                *position = at;
            }
        }
        let mut positions = RangePositions {
            places: self.places,
            shares,
        };
        grouping.settle(out, &mut positions);
    }
}

/// One range's positions, for [`give_positions`](super::give_positions) when the range's nodes
/// are sorted by key.
struct RangePositions<'p, 's, 'a> {
    places: &'p [[u32; 2]],
    shares: &'s mut [Share<'a>],
}

impl Positions for RangePositions<'_, '_, '_> {
    fn set(&mut self, edge: u32, column: usize, at: u32) {
        let Some(dealt) = self
            .places
            .get(usize::try_from(edge).unwrap_or(usize::MAX))
            .and_then(|row| row.get(column))
            .and_then(|&dealt| usize::try_from(dealt).ok())
        else {
            return;
        };
        let cell = self.shares.iter_mut().find_map(|share| {
            let offset = dealt.checked_sub(share.first)?;
            share.positions.get_mut(offset)
        });
        if let Some(cell) = cell {
            *cell = at;
        }
    }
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
