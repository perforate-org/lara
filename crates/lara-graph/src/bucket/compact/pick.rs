//! A paged bucket's page-level step, and the moves of packing edges to the front.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`), over the page index entries and edges as read:
//!
//! - [`page`] releases only a dead page that is not the last, and merges a page with holes with
//!   the next page that has one, every page between them hollow, only when their live edges fit
//!   one page: one step moves at most a page of edges. It absorbs the last page only while the
//!   index is one level, and asks for a demotion instead of leaving a single page.
//! - [`merged_stored`] shortens the bucket to the absorbing page's end only when the last page is
//!   absorbed, and a merged bucket keeps more than one page.
//! - [`packed_moves`] moves every edge not yet in place to the front of its range, in order, each
//!   to a lower position, so a copy in that order never overwrites a source it still needs.
//!
//! Together with `rank::lemma_replaced_keeps_live`, a step keeps the bucket's live edges in order:
//! a merge rewrites its pages' live edges packed, the hollow pages between them hold none, and a
//! released page held none either. Trusted, not proved: that the index entries' counts match the
//! pages (`paged`), and that the edges are collected in position order.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::bucket::descriptor::PAGE_SLOTS;
use crate::bucket::paged::{FANOUT, Leaf};
use crate::id::{Neighbor, Position};
use crate::outcome::Move;
use alloc::vec::Vec;

/// What one step does to a paged bucket, by data page number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Pick {
    /// Release this dead page and leave its entry hollow.
    Hollow(usize),
    /// Pack the second page's live edges into the first.
    Merge(usize, usize),
    /// Absorbing the last page into the first would leave one page: pack the bucket into a run.
    Demote,
    Nothing,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Slots data page `n` of a bucket of `stored` positions holds: all but the last page are full.
pub(crate) open spec fn page_slots(stored: u32, n: int) -> int {
    if stored - n * PAGE_SLOTS < PAGE_SLOTS {
        stored - n * PAGE_SLOTS
    } else {
        PAGE_SLOTS as int
    }
}

/// Data pages a bucket of `stored` positions uses.
pub(crate) open spec fn data_pages(stored: u32) -> int {
    (stored + PAGE_SLOTS - 1) / PAGE_SLOTS as int
}

/// The live edges of data page `n`.
pub(crate) open spec fn live_in(leaves: Seq<Leaf>, stored: u32, n: int) -> int {
    page_slots(stored, n) - leaves[n].tombstones
}

pub(crate) open spec fn present(leaves: Seq<Leaf>, n: int) -> bool {
    leaves[n].page is Some
}

/// A paged bucket's index entries as [`page`] needs them: one per data page, more than one, and
/// no page with more tombstones than slots.
pub(crate) open spec fn indexed(leaves: Seq<Leaf>, stored: u32) -> bool {
    &&& 2 <= leaves.len() <= u32::MAX
    &&& leaves.len() == data_pages(stored)
    &&& forall|n: int| 0 <= n < leaves.len() ==> #[trigger] leaves[n].tombstones <= page_slots(stored, n)
}

/// Data page `a` with holes may absorb data page `b`: every page between them is hollow and their
/// live edges fit one page.
pub(crate) open spec fn mergeable(leaves: Seq<Leaf>, stored: u32, a: int, b: int) -> bool {
    &&& 0 <= a < b < leaves.len()
    &&& present(leaves, a) && present(leaves, b)
    &&& leaves[a].tombstones > 0
    &&& forall|i: int| a < i < b ==> !present(leaves, i)
    &&& live_in(leaves, stored, a) + live_in(leaves, stored, b) <= PAGE_SLOTS
    &&& (b == leaves.len() - 1 ==> leaves.len() <= FANOUT)
}

proof fn lemma_page_slots(stored: u32, count: int, n: int)
    requires
        2 <= count,
        count == data_pages(stored),
        0 <= n < count,
    ensures
        n < count - 1 ==> page_slots(stored, n) == PAGE_SLOTS,
        n == count - 1 ==> page_slots(stored, n) == stored - n * PAGE_SLOTS,
        0 < page_slots(stored, n) <= PAGE_SLOTS,
{
    assert((count - 1) * PAGE_SLOTS < stored <= count * PAGE_SLOTS) by (nonlinear_arith)
        requires
            count == (stored + PAGE_SLOTS - 1) / PAGE_SLOTS as int,
            PAGE_SLOTS == 1024,
    ;
    assert(n * PAGE_SLOTS <= (count - 1) * PAGE_SLOTS) by (nonlinear_arith)
        requires
            n <= count - 1,
            PAGE_SLOTS == 1024,
    ;
    if n < count - 1 {
        assert((n + 1) * PAGE_SLOTS <= (count - 1) * PAGE_SLOTS) by (nonlinear_arith)
            requires
                n + 1 <= count - 1,
                PAGE_SLOTS == 1024,
        ;
    }
}

} // verus!

/// The page-level step for a paged bucket of `stored` positions with index entries `leaves`, in
/// page order: the first page with holes before the last that is dead (released) or that can
/// absorb the next page with content.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        indexed(leaves@, stored),
    ensures
        match r {
            Pick::Hollow(n) => n < leaves@.len() - 1 && present(leaves@, n as int)
                && leaves@[n as int].tombstones == PAGE_SLOTS,
            Pick::Merge(a, b) => mergeable(leaves@, stored, a as int, b as int)
                && !(a == 0 && b == leaves@.len() - 1),
            Pick::Demote => mergeable(leaves@, stored, 0, leaves@.len() - 1),
            Pick::Nothing => true,
        },
))]
pub(super) fn page(leaves: &[Leaf], stored: u32) -> Pick {
    let count = leaves.len();
    let last = count - 1;
    let Ok(last_number) = u32::try_from(last) else {
        return Pick::Nothing;
    };
    // The last page may be absorbed while the index is one level: shortening a deeper one would
    // release index nodes and could make it shallower.
    let partners = if last_number < FANOUT { count } else { last };
    let mut number = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            indexed(leaves@, stored),
            count == leaves@.len(),
            last == count - 1,
            last <= partners <= count,
            partners == count ==> count <= FANOUT,
            number <= last,
        decreases last - number,
    ))]
    while number < last {
        let pick = page_at(leaves, stored, number, partners);
        if let Pick::Nothing = pick {
            number += 1;
        } else {
            return pick;
        }
    }
    Pick::Nothing
}

/// The step data page `number` (not the last) offers: released when dead, else absorbing the next
/// page with content below `partners` when their live edges fit one page.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        indexed(leaves@, stored),
        number < leaves@.len() - 1,
        leaves@.len() - 1 <= partners <= leaves@.len(),
        partners == leaves@.len() ==> leaves@.len() <= FANOUT,
    ensures
        match r {
            Pick::Hollow(n) => n == number && present(leaves@, n as int)
                && leaves@[n as int].tombstones == PAGE_SLOTS,
            Pick::Merge(a, b) => a == number && mergeable(leaves@, stored, a as int, b as int)
                && !(a == 0 && b == leaves@.len() - 1),
            Pick::Demote => number == 0 && mergeable(leaves@, stored, 0, leaves@.len() - 1),
            Pick::Nothing => true,
        },
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
fn page_at(leaves: &[Leaf], stored: u32, number: usize, partners: usize) -> Pick {
    let leaf = leaves[number];
    if leaf.page.is_none() || leaf.tombstones == 0 {
        return Pick::Nothing;
    }
    if u32::from(leaf.tombstones) == PAGE_SLOTS {
        return Pick::Hollow(number);
    }
    let next = next_present(leaves, number + 1, partners);
    if next == partners {
        return Pick::Nothing;
    }
    if live_in_page(leaves, stored, number) + live_in_page(leaves, stored, next) > PAGE_SLOTS {
        Pick::Nothing
    } else if number == 0 && next == leaves.len() - 1 {
        Pick::Demote
    } else {
        Pick::Merge(number, next)
    }
}

/// The live edges of data page `number`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        indexed(leaves@, stored),
        number < leaves@.len(),
    ensures
        r == live_in(leaves@, stored, number as int),
        r <= PAGE_SLOTS,
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
fn live_in_page(leaves: &[Leaf], stored: u32, number: usize) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_page_slots(stored, leaves@.len() as int, number as int);
    }
    let slots = if number + 1 < leaves.len() {
        PAGE_SLOTS
    } else if let Ok(last) = u32::try_from(number) {
        stored - last * PAGE_SLOTS
    } else {
        return 0;
    };
    slots - u32::from(leaves[number].tombstones)
}

/// The first data page from `from` below `end` that is not hollow; `end` when there is none.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        from <= end <= leaves@.len(),
    ensures
        from <= r <= end,
        r < end ==> present(leaves@, r as int),
        forall|i: int| from <= i < r ==> !present(leaves@, i),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
fn next_present(leaves: &[Leaf], from: usize, end: usize) -> usize {
    let mut next = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= next <= end,
            end <= leaves@.len(),
            forall|i: int| from <= i < next ==> !present(leaves@, i),
        decreases end - next,
    ))]
    while next < end && leaves[next].page.is_none() {
        next += 1;
    }
    next
}

/// The positions a bucket of `stored` keeps after data page `first` absorbed data page `second`:
/// up to `first`'s end when `second` was the last page (every page after `first` is then hollow),
/// else all of them.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        0 < first < second,
        second * PAGE_SLOTS < stored,
    ensures
        second == data_pages(stored) - 1 ==> r == (first + 1) * PAGE_SLOTS,
        second != data_pages(stored) - 1 ==> r == stored,
        r > PAGE_SLOTS,
        r <= stored,
))]
pub(super) fn merged_stored(stored: u32, first: u32, second: u32) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((first + 1) * PAGE_SLOTS <= second * PAGE_SLOTS) by (nonlinear_arith)
            requires first + 1 <= second, PAGE_SLOTS == 1024;
        assert((stored - 1) as int / PAGE_SLOTS as int == data_pages(stored) - 1) by (nonlinear_arith)
            requires stored > 0, PAGE_SLOTS == 1024;
    }
    if second == (stored - 1) / PAGE_SLOTS {
        (first + 1) * PAGE_SLOTS
    } else {
        stored
    }
}

/// The moves of packing `edges` (in ascending position order) to consecutive positions from
/// `base`: one for each edge not already there, in order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ascending(edges@),
        edges@.len() > 0 ==> from(edges@, 0) >= base,
        base + edges@.len() <= u32::MAX,
    ensures
        // Each move takes edge `i` to `base + i`, a lower position.
        forall|k: int| 0 <= k < r@.len() ==> #[trigger] moves_an_edge(edges@, base, r@[k]),
        forall|k: int| 0 <= k < r@.len() ==> r@[k].spec_to().spec_index() < #[trigger] r@[k].spec_from().spec_index(),
        // In order, and no move writes where a later one reads.
        forall|j: int, k: int| 0 <= j < k < r@.len() ==> r@[j].spec_to().spec_index() < r@[k].spec_to().spec_index(),
        forall|j: int, k: int| 0 <= j < k < r@.len() ==> r@[j].spec_to().spec_index() < r@[k].spec_from().spec_index(),
        // Every edge not in place moves.
        forall|i: int| 0 <= i < edges@.len() && from(edges@, i) != base + i ==> exists|k: int|
            0 <= k < r@.len() && #[trigger] moved(edges@, base, r@[k], i),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
pub(super) fn packed_moves(edges: &[Neighbor], base: u32) -> Vec<Move> {
    let mut moves: Vec<Move> = Vec::new();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut index: Seq<int> = Seq::empty();
    }
    let mut to = base;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ascending(edges@),
            edges@.len() > 0 ==> from(edges@, 0) >= base,
            base + edges@.len() <= u32::MAX,
            k <= edges@.len(),
            to == base + k,
            index.len() == moves@.len(),
            forall|m: int| 0 <= m < moves@.len() ==> 0 <= #[trigger] index[m] < k
                && moved(edges@, base, moves@[m], index[m]),
            forall|j: int, m: int| 0 <= j < m < moves@.len() ==> index[j] < index[m],
            forall|i: int| 0 <= i < k && from(edges@, i) != base + i ==> exists|m: int|
                0 <= m < moves@.len() && #[trigger] moved(edges@, base, moves@[m], i),
        decreases edges@.len() - k,
    ))]
    while k < edges.len() {
        let edge = edges[k];
        let at = edge.position();
        if at.index() != to {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = moves@;
            }
            moves.push(Move::new(at, Position::new(to), edge.node()));
            #[cfg(verus_keep_ghost)]
            proof! {
                index = index.push(k as int);
                assert(moved(edges@, base, moves@[moves@.len() - 1], k as int));
                assert forall|m: int| 0 <= m < before.len() implies moves@[m] == before[m] by {}
            }
        }
        k += 1;
        to += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|m: int| 0 <= m < moves@.len() implies moves@[m].spec_to().spec_index()
            < #[trigger] moves@[m].spec_from().spec_index() by {
            assert(0 <= index[m] < k && moved(edges@, base, moves@[m], index[m]));
            lemma_rises(edges@, base, index[m]);
        }
        assert forall|j: int, m: int| 0 <= j < m < moves@.len() implies moves@[j].spec_to().spec_index()
            < moves@[m].spec_from().spec_index() && moves@[j].spec_to().spec_index() < moves@[m].spec_to().spec_index() by {
            assert(0 <= index[j] < k && moved(edges@, base, moves@[j], index[j]));
            assert(0 <= index[m] < k && moved(edges@, base, moves@[m], index[m]));
            assert(index[j] < index[m]);
            lemma_rises(edges@, base, index[m]);
        }
        assert forall|k: int| 0 <= k < moves@.len() implies #[trigger] moves_an_edge(edges@, base, moves@[k]) by {
            assert(0 <= index[k] && moved(edges@, base, moves@[k], index[k]));
        }
    }
    moves
}

#[cfg(verus_keep_ghost)]
verus! {

/// Where edge `i` is.
pub(crate) open spec fn from(edges: Seq<Neighbor>, i: int) -> u32 {
    edges[i].spec_position().spec_index()
}

pub(crate) open spec fn ascending(edges: Seq<Neighbor>) -> bool {
    forall|i: int, j: int| 0 <= i < j < edges.len() ==> from(edges, i) < from(edges, j)
}

/// `m` moves edge `i` to position `base + i`.
pub(crate) open spec fn moved(edges: Seq<Neighbor>, base: u32, m: Move, i: int) -> bool {
    &&& 0 <= i < edges.len()
    &&& m.spec_from() == edges[i].spec_position()
    &&& m.spec_node() == edges[i].spec_node()
    &&& m.spec_to().spec_index() == base + i
    &&& m.spec_to().spec_index() != from(edges, i)
}

/// `m` moves one of `edges` to the front.
pub(crate) open spec fn moves_an_edge(edges: Seq<Neighbor>, base: u32, m: Move) -> bool {
    exists|i: int| #[trigger] moved(edges, base, m, i)
}

/// Ascending positions from at least `base` rise at least one a step.
proof fn lemma_rises(edges: Seq<Neighbor>, base: u32, b: int)
    requires
        ascending(edges),
        edges.len() > 0 ==> from(edges, 0) >= base,
        0 <= b < edges.len(),
    ensures
        from(edges, b) >= base + b,
    decreases b,
{
    if b > 0 {
        lemma_rises(edges, base, b - 1);
    }
}

} // verus!
