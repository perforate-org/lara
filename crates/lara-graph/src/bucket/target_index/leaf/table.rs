//! A leaf's lookups through its table: the segment a key falls in, the totals of the segments
//! before one, the segment holding a unit of count, and the answers those give with the one
//! segment they decode. Proved against the leaf's segments (`model`); the table's reads are
//! trusted.

#[cfg(verus_keep_ghost)]
use super::model::{
    formed, lemma_before_at, lemma_from_split, lemma_picks_at, lemma_units_one, postings, seg_len,
    segment, units_in,
};
use super::{ENTRY_BYTES, Leaf, table_end};
use crate::bucket::target_index::Posting;
use crate::bucket::target_index::counted::at_or_below;
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::counted::{before, below, key as key_of, picks, precedes, units};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Table entries a sum reads at once: 320 bytes on the stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TOTALS_WINDOW: usize = 16;

/// A window of table entries.
type Window = [[u8; ENTRY_BYTES]; TOTALS_WINDOW];

/// A segment's total as its table entry stores it. Trusted: `from_le_bytes` of bytes 8..12.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == stored(*entry),
))]
#[inline]
const fn total_in(entry: &[u8; ENTRY_BYTES]) -> u32 {
    let [_, _, _, _, _, _, _, _, c0, c1, c2, c3, ..] = *entry;
    u32::from_le_bytes([c0, c1, c2, c3])
}

#[cfg(verus_keep_ghost)]
verus! {

/// The total a table entry's bytes store. Trusted: what [`total_in`] decodes.
pub(super) uninterp spec fn stored(entry: [u8; ENTRY_BYTES]) -> u32;

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Leaf<'_> {
    /// Segments in the leaf. Trusted: the header's count.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == seg_len(*self),
    ))]
    pub(super) const fn len(&self) -> usize {
        self.n
    }

    /// The first key of segment `i`, reading only it. Trusted: the entry's first key is its
    /// segment's.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
        ensures
            i < seg_len(*self) ==> r == Some(key_of(segment(*self, i as int)[0])),
            i >= seg_len(*self) ==> r is None,
    ))]
    pub(super) fn first(&self, i: usize) -> Option<(u32, u32)> {
        if i >= self.n {
            return None;
        }
        let mut bytes = [0u8; 8];
        (self.read)(table_end(i), &mut bytes);
        let [t0, t1, t2, t3, b0, b1, b2, b3] = bytes;
        Some((
            u32::from_le_bytes([t0, t1, t2, t3]),
            u32::from_le_bytes([b0, b1, b2, b3]),
        ))
    }

    /// The table entries of segments `start..start + len` into the front of `window`, with one
    /// read. Trusted: each entry's total is its segment's units.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            formed(*self),
            len <= TOTALS_WINDOW,
            start + len <= seg_len(*self),
        ensures
            forall|j: int| 0 <= j < len ==> stored(#[trigger] final(window)@[j]) as nat
                == units(segment(*self, start + j)),
    ))]
    fn read_totals(&self, start: usize, len: usize, window: &mut Window) {
        let bytes = window.get_mut(..len).unwrap_or(&mut []).as_flattened_mut();
        (self.read)(table_end(start), bytes);
    }

    /// The units before `key` in segment `s`. Trusted: its entry and slot code its postings.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
            s < seg_len(*self),
        ensures
            r as nat == before(segment(*self, s as int), key),
    ))]
    fn before_in(&self, s: usize, key: (u32, u32)) -> u32 {
        self.entry(s).map_or(0, |e| e.count_before(self.read, key))
    }

    /// The posting holding unit `rank` of segment `s`, or its units. Trusted: its entry and slot
    /// code its postings.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
            s < seg_len(*self),
        ensures
            r matches Ok((p, within)) ==> picks(segment(*self, s as int), rank as nat, p, within as nat),
            r matches Err(all) ==> all as nat == units(segment(*self, s as int)) && all <= rank,
    ))]
    fn select_in(&self, s: usize, rank: u32) -> Result<(Posting, u32), u32> {
        self.entry(s).map_or(Err(0), |e| e.select(self.read, rank))
    }

    /// The segment a key falls in: the last that starts at or below it (or the first). Probes
    /// the table entry by entry: reading the table at once and searching it in memory cost more
    /// on the IC, where a read's bytes cost more than its call (hub removals 6-13 %).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
        ensures
            seg_len(*self) == 0 ==> r == 0,
            seg_len(*self) > 0 ==> r < seg_len(*self),
            0 < r < seg_len(*self) ==> !precedes(key, key_of(segment(*self, r as int)[0])),
            r + 1 < seg_len(*self) ==> precedes(key, key_of(segment(*self, r + 1)[0])),
    ))]
    pub(super) fn segment_of(&self, key: (u32, u32)) -> usize {
        let n = self.len();
        let (mut low, mut high) = (0, n);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                formed(*self),
                n == seg_len(*self),
                low <= high <= n,
                forall|j: int| 0 <= j < low ==> !precedes(key, key_of(#[trigger] segment(*self, j)[0])),
                forall|j: int| high <= j < n ==> precedes(key, key_of(#[trigger] segment(*self, j)[0])),
            decreases
                high - low,
        ))]
        while low < high {
            let mid = low + (high - low) / 2;
            let at_or_below_key = match self.first(mid) {
                Some(f) => at_or_below(f, key),
                None => false,
            };
            if at_or_below_key {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|j: int| 0 <= j <= mid implies !precedes(key, key_of(#[trigger] segment(*self, j)[0])) by {
                        if j < mid {
                            assert(below(segment(*self, j), segment(*self, mid as int)));
                        }
                    }
                }
                low = mid + 1;
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|j: int| mid <= j < n implies precedes(key, key_of(#[trigger] segment(*self, j)[0])) by {
                        if j > mid {
                            assert(below(segment(*self, mid as int), segment(*self, j)));
                        }
                    }
                }
                high = mid;
            }
        }
        low.saturating_sub(1)
    }

    /// The units of segments `start..end`, read a window at a time.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
            start <= end <= seg_len(*self),
        ensures
            r as nat == units_in(*self, start as int, end as int),
    ))]
    fn sum(&self, start: usize, end: usize) -> u32 {
        let mut window = [[0u8; ENTRY_BYTES]; TOTALS_WINDOW];
        let mut sum = 0u32;
        let mut at = start;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_from_split(*self, start as int, start as int, start as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                formed(*self),
                start <= at <= end <= seg_len(*self),
                sum as nat == units_in(*self, start as int, at as int),
            decreases
                end - at,
        ))]
        while at < end {
            let len = if end - at < TOTALS_WINDOW {
                end - at
            } else {
                TOTALS_WINDOW
            };
            self.read_totals(at, len, &mut window);
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    formed(*self),
                    j <= len <= TOTALS_WINDOW,
                    start <= at,
                    at + len <= end <= seg_len(*self),
                    sum as nat == units_in(*self, start as int, (at + j) as int),
                    forall|m: int| 0 <= m < len ==> stored(#[trigger] window@[m]) as nat
                        == units(segment(*self, at + m)),
                decreases
                    len - j,
            ))]
            while j < len {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_from_split(*self, start as int, (at + j) as int, (at + j + 1) as int);
                    lemma_units_one(*self, (at + j) as int, (at + j + 1) as int);
                    lemma_units_one(*self, start as int, (at + j + 1) as int);
                }
                #[expect(
                    clippy::indexing_slicing,
                    reason = "Verus proves the index within the window"
                )]
                {
                    sum += total_in(&window[j]);
                }
                j += 1;
            }
            at += len;
        }
        sum
    }

    /// The total count of the segments before `s`, summed from whichever end is nearer when the
    /// leaf's total is known.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
            s <= seg_len(*self),
            total matches Some(t) ==> t as nat == units(postings(*self)),
        ensures
            r as nat == units_in(*self, 0, s as int),
    ))]
    fn before(&self, s: usize, total: Option<u32>) -> u32 {
        let n = self.len();
        match total {
            Some(total) if 2 * s > n => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_from_split(*self, 0, s as int, n as int);
                }
                total - self.sum(s, n)
            }
            Some(_) | None => self.sum(0, s),
        }
    }

    /// The segment holding unit `rank` of the leaf's count, and the unit within it, counted from
    /// the front; `None` past the leaf's units.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
        ensures
            r matches Some((s, left)) ==> s < seg_len(*self) && units_in(*self, 0, s as int) + left == rank
                && (left as nat) < units(segment(*self, s as int)),
            r is None ==> units(postings(*self)) <= rank,
    ))]
    fn front_unit(&self, rank: u32) -> Option<(usize, u32)> {
        let n = self.len();
        let mut window = [[0u8; ENTRY_BYTES]; TOTALS_WINDOW];
        let mut left = rank;
        let mut at = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_from_split(*self, 0, 0, 0);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                formed(*self),
                n == seg_len(*self),
                at <= n,
                units_in(*self, 0, at as int) + left == rank,
            decreases
                n - at,
        ))]
        while at < n {
            let len = if n - at < TOTALS_WINDOW {
                n - at
            } else {
                TOTALS_WINDOW
            };
            self.read_totals(at, len, &mut window);
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    formed(*self),
                    n == seg_len(*self),
                    j <= len <= TOTALS_WINDOW,
                    at + len <= n,
                    units_in(*self, 0, (at + j) as int) + left == rank,
                    forall|m: int| 0 <= m < len ==> stored(#[trigger] window@[m]) as nat
                        == units(segment(*self, at + m)),
                decreases
                    len - j,
            ))]
            while j < len {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_from_split(*self, 0, (at + j) as int, (at + j + 1) as int);
                    lemma_units_one(*self, (at + j) as int, (at + j + 1) as int);
                }
                #[expect(
                    clippy::indexing_slicing,
                    reason = "Verus proves the index within the window"
                )]
                let t = total_in(&window[j]);
                if left < t {
                    return Some((at + j, left));
                }
                left -= t;
                j += 1;
            }
            at += len;
        }
        None
    }

    /// The segment holding unit `back` of the leaf's count counted from its end, its units, and
    /// the unit within it counted from its end; `None` past the leaf's units.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
        ensures
            r matches Some((s, t, left)) ==> s < seg_len(*self) && t as nat == units(segment(*self, s as int))
                && units_in(*self, s + 1, seg_len(*self) as int) + left == back && left < t,
            r is None ==> units(postings(*self)) <= back,
    ))]
    fn back_unit(&self, back: u32) -> Option<(usize, u32, u32)> {
        let n = self.len();
        let mut window = [[0u8; ENTRY_BYTES]; TOTALS_WINDOW];
        let mut left = back;
        let mut end = n;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_from_split(*self, n as int, n as int, n as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                formed(*self),
                n == seg_len(*self),
                end <= n,
                units_in(*self, end as int, n as int) + left == back,
            decreases
                end,
        ))]
        while end > 0 {
            let len = if end < TOTALS_WINDOW {
                end
            } else {
                TOTALS_WINDOW
            };
            let start = end - len;
            self.read_totals(start, len, &mut window);
            let mut j = len;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    formed(*self),
                    n == seg_len(*self),
                    j <= len <= TOTALS_WINDOW,
                    start + len == end <= n,
                    units_in(*self, (start + j) as int, n as int) + left == back,
                    forall|m: int| 0 <= m < len ==> stored(#[trigger] window@[m]) as nat
                        == units(segment(*self, start + m)),
                decreases
                    j,
            ))]
            while j > 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_from_split(*self, (start + j - 1) as int, (start + j) as int, n as int);
                    lemma_units_one(*self, (start + j - 1) as int, (start + j) as int);
                }
                #[expect(
                    clippy::indexing_slicing,
                    reason = "Verus proves the index within the window"
                )]
                let t = total_in(&window[j - 1]);
                if left < t {
                    return Some((start + j - 1, t, left));
                }
                left -= t;
                j -= 1;
            }
            end = start;
        }
        None
    }

    /// The segment holding unit `rank` of the leaf's count and the unit within it; counted from
    /// the end when the rank is in the second half of a known `total`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
            total matches Some(t) ==> t as nat == units(postings(*self)),
        ensures
            r matches Some((s, left)) ==> s < seg_len(*self) && units_in(*self, 0, s as int) + left == rank
                && (left as nat) < units(segment(*self, s as int)),
            r is None ==> units(postings(*self)) <= rank,
    ))]
    fn locate(&self, rank: u32, total: Option<u32>) -> Option<(usize, u32)> {
        match total {
            Some(total) if rank < total && 2 * u64::from(rank) >= u64::from(total) => {
                let (s, t, back) = self.back_unit(total - 1 - rank)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    let n = seg_len(*self) as int;
                    lemma_from_split(*self, 0, s as int, n);
                    lemma_from_split(*self, s as int, s + 1, n);
                    lemma_units_one(*self, s as int, s + 1);
                }
                Some((s, t - 1 - back))
            }
            Some(_) | None => self.front_unit(rank),
        }
    }

    /// The total count of the postings before `key`, decoding part of one segment. `total` is
    /// the leaf's total when its parent knows it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
            total matches Some(t) ==> t as nat == units(postings(*self)),
        ensures
            r as nat == before(postings(*self), key),
    ))]
    pub(super) fn count_before(&self, key: (u32, u32), total: Option<u32>) -> u32 {
        let s = self.segment_of(key);
        if s >= self.len() {
            return 0;
        }
        let within = self.before_in(s, key);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_before_at(*self, s as int, key);
            crate::bucket::target_index::counted::lemma_before_bound(segment(*self, s as int), key);
            lemma_from_split(*self, 0, s as int, s + 1);
            lemma_units_one(*self, s as int, s + 1);
            lemma_units_one(*self, 0, s + 1);
        }
        self.before(s, total) + within
    }

    /// The posting holding the `rank`-th unit of count (0-based) and the rank within it,
    /// decoding part of one segment; `None` past the leaf's total. `total` is the leaf's total
    /// when its parent knows it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            formed(*self),
            total matches Some(t) ==> t as nat == units(postings(*self)),
        ensures
            r is Some <==> (rank as nat) < units(postings(*self)),
            r matches Some((p, within)) ==> picks(postings(*self), rank as nat, p, within as nat),
    ))]
    pub(super) fn select(&self, rank: u32, total: Option<u32>) -> Option<(Posting, u32)> {
        let (s, left) = self.locate(rank, total)?;
        match self.select_in(s, left) {
            Ok((p, within)) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_picks_at(*self, s as int, left as nat, p, within as nat);
                    crate::bucket::target_index::counted::lemma_picks_bound(postings(*self), rank as nat, p, within as nat);
                }
                Some((p, within))
            }
            Err(_) => None,
        }
    }
}
