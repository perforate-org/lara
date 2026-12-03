//! The index entries a walk reads: how many a node holds, which of them cover the data pages it
//! wants, and the windows it reads them in.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). Proved: a node's entries are at most [`FANOUT`], and a top's
//! are what its top holds (`shape::top_entries`); the entries a walk wants are among them; each
//! window lies within those, at most [`WALK_ENTRIES`]. So with the top fitting
//! (`shape::fits`), every window a walk reads lies inside its node. Trusted, not proved: that
//! `walk` passes each child the node its entry names, with the first data page under it.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::shape::span;
#[cfg(verus_keep_ghost)]
use super::shape::{
    MAX_DEPTH, MAX_PAGES, depth_spec, lemma_fan_values, lemma_top_entries, top_entries,
};
use super::{FANOUT, WALK_ENTRIES};
use crate::input::Order;
use core::ops::Range;

/// The entries of a node at `level` whose subtrees hold data pages from `first` of `total`: the
/// pages over what one entry covers, rounded up, and at most a node's. A top node's are the
/// top's (`top_entries`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= level <= MAX_DEPTH,
        first <= total,
    ensures
        r <= FANOUT,
        first == 0 && level == depth_spec(total) && total <= MAX_PAGES ==> r == top_entries(total),
))]
pub(super) fn node_entries(total: u32, first: u64, level: u32) -> u64 {
    let covered = span(level);
    let entries = ceil_div(u64::from(total) - first, covered);
    #[cfg(verus_keep_ghost)]
    proof! {
        if first == 0 && level == depth_spec(total) && total <= MAX_PAGES && total > 0 {
            lemma_fan_values();
            lemma_ceil(total as int, covered as int);
            lemma_top_entries((total - 1) as int, total);
        }
    }
    if entries < u64::from(FANOUT) {
        entries
    } else {
        u64::from(FANOUT)
    }
}

/// The entries of a node from data page `first`, `covered` pages each, whose subtrees hold data
/// pages in `pages`, as `(low, high)`: never past the node's `entries`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        covered > 0,
    ensures
        r.1 <= entries,
))]
pub(super) fn reach_entries(
    pages: &Range<u64>,
    first: u64,
    covered: u64,
    entries: u64,
) -> (u64, u64) {
    let low = pages.start.saturating_sub(first) / covered;
    let high = ceil_div(pages.end.saturating_sub(first), covered);
    (low, if high < entries { high } else { entries })
}

/// `x` over `d`, rounded up.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        d > 0,
    ensures
        r == x / d + if x % d == 0 { 0int } else { 1int },
))]
fn ceil_div(x: u64, d: u64) -> u64 {
    let (whole, rest) = (x / d, x % d);
    if rest == 0 {
        whole
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            if d == 1 {
                assert(x % 1 == 0) by (nonlinear_arith);
            }
            if x == 0 {
                assert(0u64 % d == 0) by (nonlinear_arith)
                    requires
                        d > 0,
                ;
            }
            vstd::arithmetic::div_mod::lemma_div_decreases(x as int, d as int);
        }
        whole + 1
    }
}

/// The entries a walk over `low..high` reads after `last` (`(start, end)`), in `order`: at most
/// [`WALK_ENTRIES`], from the near end, never outside `low..high`; `None` once none are left.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        high <= FANOUT,
        last matches Some(l) ==> low <= l.0 <= l.1 <= high,
    ensures
        r matches Some(w) ==> low <= w.0 < w.1 <= high && w.1 - w.0 <= WALK_ENTRIES,
))]
pub(super) fn window(
    low: u64,
    high: u64,
    order: Order,
    last: Option<(u64, u64)>,
) -> Option<(u64, u64)> {
    match order {
        Order::Ascending => {
            let start = match last {
                Some((_, end)) => end,
                None => low,
            };
            window_from(start, high)
        }
        Order::Descending => {
            let end = match last {
                Some((start, _)) => start,
                None => high,
            };
            window_to(low, end)
        }
    }
}

/// The entries from `start`, at most [`WALK_ENTRIES`] and none from `high` on.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        high <= FANOUT,
    ensures
        r matches Some(w) ==> start == w.0 < w.1 <= high && w.1 - w.0 <= WALK_ENTRIES,
))]
fn window_from(start: u64, high: u64) -> Option<(u64, u64)> {
    if start >= high {
        return None;
    }
    let end = if start + WALK_ENTRIES < high {
        start + WALK_ENTRIES
    } else {
        high
    };
    Some((start, end))
}

/// The entries up to `end`, at most [`WALK_ENTRIES`] and none below `low`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        end <= FANOUT,
    ensures
        r matches Some(w) ==> low <= w.0 < w.1 == end && w.1 - w.0 <= WALK_ENTRIES,
))]
fn window_to(low: u64, end: u64) -> Option<(u64, u64)> {
    if end <= low {
        return None;
    }
    let start = if end > low + WALK_ENTRIES {
        end - WALK_ENTRIES
    } else {
        low
    };
    Some((start, end))
}

#[cfg(verus_keep_ghost)]
verus! {

/// `x` over `d` rounded up is one past `x - 1` over `d`.
proof fn lemma_ceil(x: int, d: int)
    requires
        x > 0,
        d > 0,
    ensures
        x / d + (if x % d == 0 { 0int } else { 1int }) == (x - 1) / d + 1,
{
    let (q, r) = (x / d, x % d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, d);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(x, d);
    if r == 0 {
        assert(x - 1 == (q - 1) * d + (d - 1)) by (nonlinear_arith)
            requires
                x == d * q + r,
                r == 0,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x - 1, d, q - 1, d - 1);
    } else {
        assert(x - 1 == q * d + (r - 1)) by (nonlinear_arith)
            requires
                x == d * q + r,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x - 1, d, q, r - 1);
    }
}

} // verus!
