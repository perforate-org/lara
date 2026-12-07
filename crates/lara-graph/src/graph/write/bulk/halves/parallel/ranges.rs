//! Splitting each range of dealt halves into its groups.

use super::{Plan, take};
use crate::graph::write::bulk::halves::{Half, Positions, starts};
use crate::store::corrupt::corrupt;
use alloc::vec::Vec;
use core::num::NonZeroUsize;

/// One chunk's share of a range: its halves, where they start among all dealt, and their
/// positions.
struct Share<'a> {
    halves: &'a [Half],
    first: usize,
    positions: &'a mut [u32],
}

/// A range's halves, as shares of every chunk in order.
type Range<'a> = Vec<Share<'a>>;

/// Where splitting the ranges writes: each edge's row of where its halves were dealt, read, and
/// each dealt half's position, written.
pub(super) struct Outputs<'o> {
    pub(super) places: &'o [[u32; 2]],
    pub(super) positions: &'o mut [u32],
}

/// Splits every range of the `dealt` buffers, `counts` halves per chunk and range: threads take
/// runs of whole ranges of about the same number of halves, and each run is a buffer of its own.
pub(super) fn split_ranges(
    plan: &Plan<'_, '_>,
    (counts, dealt): (&[Vec<usize>], Vec<Vec<Half>>),
    Outputs { places, positions }: Outputs<'_>,
    threads: NonZeroUsize,
) -> Vec<Vec<Half>> {
    let ranges = shares(plan.ranges, counts, &dealt, positions);
    let runs = runs(ranges, threads);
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

/// Each chunk's buffer and positions, `counts` halves per chunk and range, cut into its shares
/// of `ranges` ranges.
fn shares<'a>(
    ranges: usize,
    counts: &[Vec<usize>],
    dealt: &'a [Vec<Half>],
    positions: &'a mut [u32],
) -> Vec<Range<'a>> {
    let mut out: Vec<Range<'a>> = (0..ranges).map(|_| Vec::new()).collect();
    let mut rest_positions = positions;
    let mut first = 0usize;
    for (buffer, row) in dealt.iter().zip(counts) {
        let mut rest: &[Half] = buffer;
        for (range, &len) in out.iter_mut().zip(row) {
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
    out
}

/// Runs of whole ranges of about the same number of halves, one per thread, each with the number
/// of its first range.
fn runs(ranges: Vec<Range<'_>>, threads: NonZeroUsize) -> Vec<(u32, Vec<Range<'_>>)> {
    let total: usize = ranges
        .iter()
        .flatten()
        .map(|share| share.halves.len())
        .sum();
    let per_thread = total.div_ceil(threads.get()).max(1);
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
    runs
}

/// A thread splitting a run of ranges.
struct Splitter<'p, 'e, 'a> {
    plan: &'p Plan<'e, 'a>,
    places: &'p [[u32; 2]],
    /// Each group's counters, as in [`split`](crate::graph::write::bulk::halves::split), kept
    /// from one range to the next.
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
        self.count_groups(range, shares);
        self.place(shares, out);
        let mut positions = RangePositions {
            places: self.places,
            shares,
        };
        self.plan.grouping.settle(out, &mut positions);
    }

    /// Finds each of a range's halves' group, and where each group starts.
    fn count_groups(&mut self, range: u32, shares: &[Share<'_>]) {
        let grouping = &self.plan.grouping;
        let first = range.checked_shl(self.plan.shift).unwrap_or(u32::MAX);
        let Self { groups, slots, .. } = self;
        groups.clear();
        groups.resize(grouping.per_node << self.plan.shift, [0; 2]);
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
    }

    /// Places each of a range's halves in its group in `out`, writing its position.
    fn place(&mut self, shares: &mut [Share<'_>], out: &mut [Half]) {
        let mut slots = self.slots.iter();
        for share in shares.iter_mut() {
            let halves = share.halves.iter().zip(share.positions.iter_mut());
            for ((half, position), &slot) in halves.zip(&mut slots) {
                let Some(group) = self.groups.get_mut(slot) else {
                    continue;
                };
                let [start, at] = *group;
                group[1] = at + 1;
                let to = usize::try_from(start + at).ok();
                if let Some(to) = to.and_then(|to| out.get_mut(to)) {
                    *to = *half;
                }
                *position = at;
            }
        }
    }
}

/// One range's positions, for
/// [`give_positions`](crate::graph::write::bulk::halves::give_positions) when the range's nodes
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
