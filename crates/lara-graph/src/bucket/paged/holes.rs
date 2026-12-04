//! The page index's hole bookkeeping: what a data page's entry says of its slots, and how a
//! change to it moves the counts above.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). A data page's entry *describes* its stored slots when its
//! tombstone count is theirs and its first hole is their first zero ([`NO_HOLE`] for none); a
//! hollow entry describes a page of holes. An entry above the bottom is *counted* when its count
//! is how many of its [`FANOUT`](crate::bucket::paged::FANOUT) children have a fillable hole below them. Proved:
//!
//! - [`removed_leaf`], [`filled_leaf`] and [`merged_holes`] give the entry that describes the page
//!   after a removal, a filled hole and a merge (`lemma_removed`, `lemma_filled`,
//!   `lemma_merged`); appending to the last page keeps its entry (`lemma_appended`), and a hollow
//!   entry describes the page of holes it stands for (`lemma_hollow`). An entry that describes
//!   its page has no more tombstones than slots, as `compact::pick` requires.
//! - [`gained`] and [`carry`], applied up a data page's path as `set_leaf` does, step each count
//!   to the one the new entries call for and carry on how its entry changed (`lemma_carry_step`);
//!   once a count neither starts nor stops being zero, none above it changes
//!   (`lemma_unchanged_above`), and no count off the path ever does (`lemma_off_path`). An entry is
//!   fillable exactly when its count is not zero, which is what lets `first_fillable` skip one;
//!   [`fillable`] reads that off an entry.
//! - [`holed`], counting a full old top's entries as deepening does, gives the count the new
//!   top's first entry calls for (`lemma_holed`), and appending a data page without a hole
//!   changes no count (`lemma_push_unfillable`).
//! - [`first_hole_in`] finds the first hole among stored slots, as `data::first_tombstone`
//!   searches each window it reads.
//!
//! Which entries lie on a page's path, and that fresh nodes start at zero, is `shape`'s; which
//! nodes appending a page makes is `growth`'s; that every entry a walk or a path names lies
//! inside its node is `window`'s and `shape`'s. An entry is the eight bytes at its offset as
//! `leaf_of` reads them: `read_entry` returns those, and `write_entry` makes them read as the
//! entry written while changing no byte apart from them. Over the index the bytes hold
//! (`model`), `start` makes a two-page index the bucket holds, nodes and data pages
//! (`model::index_held`), and `growth::append_page` adds a page to one; `path` returns a page's
//! path entries, and `set_leaf`, writing a page's new entry and carrying the change up, leaves a
//! sound index whose pages are the old ones with that one replaced. `hollow` and `set_holes`
//! read a page's path and entry (`leaf_path`) and write a hollow entry or the holes given; each
//! keeps the index held, `hollow` releasing the page it drops. `data::remove_at` and
//! `data::fill_at` change one slot with the entry [`removed_leaf`] or [`filled_leaf`] gives and
//! keep every page described as well; `data::start_from_run`, `data::append_page_of` and
//! `data::append_at` make the pages described.
//!
//! Trusted, not proved: that `decode` defines `leaf_of`, never yielding the hollow id, and
//! `encode` inverts it for every page id but that one (checked by Kani:
//! `index_entries_round_trip`, `decoded_entries_encode`); that the index is still held where
//! `path`, `set_leaf`, `append_page` and the mutators are called (`model::index_held`, made by
//! `start` and `append_page` and kept by the mutators, but not proved of the code between); and
//! that a walk reads the entries the model holds (`walk`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::bucket::descriptor::PAGE_SLOTS;
#[cfg(verus_keep_ghost)]
use crate::bucket::paged::FANOUT;
use crate::bucket::paged::{Leaf, NO_HOLE};

#[cfg(verus_keep_ghost)]
verus! {

// --- a data page's entry -------------------------------------------------------------------------

/// Zero words (holes) among `w`.
pub(crate) open spec fn holes(w: Seq<u32>) -> nat
    decreases w.len(),
{
    if w.len() == 0 {
        0
    } else {
        holes(w.drop_last()) + if w.last() == 0 { 1nat } else { 0nat }
    }
}

/// `h` is the first hole of `w`, or [`NO_HOLE`] when it has none.
pub(crate) open spec fn first_hole_is(w: Seq<u32>, h: int) -> bool {
    ||| (0 <= h < w.len() && w[h] == 0 && forall|j: int| 0 <= j < h ==> #[trigger] w[j] != 0)
    ||| (h == NO_HOLE && forall|j: int| 0 <= j < w.len() ==> #[trigger] w[j] != 0)
}

/// `leaf` describes a data page whose stored slots are `w`.
pub(crate) open spec fn describes(leaf: Leaf, w: Seq<u32>) -> bool {
    &&& w.len() <= PAGE_SLOTS
    &&& leaf.tombstones == holes(w)
    &&& first_hole_is(w, leaf.first_hole as int)
    &&& (leaf.page is None ==> w.len() == PAGE_SLOTS && forall|j: int|
        0 <= j < w.len() ==> #[trigger] w[j] == 0)
}

proof fn lemma_holes_add(a: Seq<u32>, b: Seq<u32>)
    ensures
        holes(a + b) == holes(a) + holes(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_holes_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

pub(crate) proof fn lemma_holes_bound(w: Seq<u32>)
    ensures
        holes(w) <= w.len(),
        (forall|j: int| 0 <= j < w.len() ==> #[trigger] w[j] != 0) ==> holes(w) == 0,
        (forall|j: int| 0 <= j < w.len() ==> #[trigger] w[j] == 0) ==> holes(w) == w.len(),
    decreases w.len(),
{
    if w.len() > 0 {
        lemma_holes_bound(w.drop_last());
    }
}

proof fn lemma_holes_one(x: u32)
    ensures
        holes(seq![x]) == if x == 0 { 1nat } else { 0nat },
{
    reveal_with_fuel(holes, 2);
    assert(seq![x].drop_last() =~= Seq::<u32>::empty());
}

/// Writing `x` at `s` changes the holes by that one slot.
pub(crate) proof fn lemma_holes_update(w: Seq<u32>, s: int, x: u32)
    requires
        0 <= s < w.len(),
    ensures
        holes(w.update(s, x)) + (if w[s] == 0 { 1nat } else { 0nat }) == holes(w) + (if x
            == 0 { 1nat } else { 0nat }),
{
    let w2 = w.update(s, x);
    assert(w =~= w.take(s) + seq![w[s]] + w.skip(s + 1));
    assert(w2 =~= w.take(s) + seq![x] + w.skip(s + 1));
    lemma_holes_add(w.take(s) + seq![w[s]], w.skip(s + 1));
    lemma_holes_add(w.take(s), seq![w[s]]);
    lemma_holes_add(w.take(s) + seq![x], w.skip(s + 1));
    lemma_holes_add(w.take(s), seq![x]);
    lemma_holes_one(w[s]);
    lemma_holes_one(x);
}

/// An entry that describes its page counts no more tombstones than the page has slots.
pub(crate) proof fn lemma_describes_bound(leaf: Leaf, w: Seq<u32>)
    requires
        describes(leaf, w),
    ensures
        leaf.tombstones <= w.len(),
        leaf.tombstones > 0 <==> leaf.first_hole < NO_HOLE,
{
    lemma_holes_bound(w);
    if leaf.tombstones > 0 && leaf.first_hole == NO_HOLE {
        assert(holes(w) == 0);
    }
    if leaf.first_hole < NO_HOLE {
        lemma_holes_update(w, leaf.first_hole as int, 1);
    }
}

/// A removal at `s`: the entry [`removed_leaf`] gives describes the page after it.
pub(crate) proof fn lemma_removed(leaf: Leaf, w: Seq<u32>, s: int)
    requires
        describes(leaf, w),
        0 <= s < w.len(),
        w[s] != 0,
    ensures
        leaf.tombstones < u16::MAX,
        describes(removed_spec(leaf, s as u16), w.update(s, 0)),
{
    lemma_describes_bound(leaf, w);
    lemma_holes_update(w, s, 0);
    let w2 = w.update(s, 0);
    let h = leaf.first_hole as int;
    if h < NO_HOLE {
        assert(h < w.len());
        if s < h {
            assert forall|j: int| 0 <= j < s implies #[trigger] w2[j] != 0 by {
                assert(w[j] != 0);
            }
        } else {
            assert(s != h);
            assert forall|j: int| 0 <= j < h implies #[trigger] w2[j] != 0 by {
                assert(w[j] != 0);
            }
        }
    } else {
        assert forall|j: int| 0 <= j < s implies #[trigger] w2[j] != 0 by {
            assert(w[j] != 0);
        }
    }
}

/// Filling the hole at `s` with `x`: given the first hole after `s` where [`needs_next`] asks
/// for it, the entry [`filled_leaf`] gives describes the page after it.
pub(crate) proof fn lemma_filled(leaf: Leaf, w: Seq<u32>, s: int, x: u32, next: u16)
    requires
        describes(leaf, w),
        leaf.page is Some,
        0 <= s < w.len(),
        w[s] == 0,
        x != 0,
        needs_next_spec(leaf, s as u16) ==> first_hole_after(w, s, next as int),
    ensures
        leaf.tombstones > 0,
        describes(filled_spec(leaf, s as u16, next), w.update(s, x)),
{
    lemma_describes_bound(leaf, w);
    lemma_holes_update(w, s, x);
    let w2 = w.update(s, x);
    let h = leaf.first_hole as int;
    assert(h <= s) by {
        if h > s {
            assert(w[s] != 0);
        }
    }
    if leaf.tombstones == 1 {
        lemma_holes_bound(w2);
        assert forall|j: int| 0 <= j < w2.len() implies #[trigger] w2[j] != 0 by {
            if w2[j] == 0 {
                lemma_holes_update(w2, j, 1);
            }
        }
    } else if h == s {
        assert(first_hole_after(w, s, next as int));
        assert forall|j: int| 0 <= j < next && j < w2.len() implies #[trigger] w2[j] != 0 by {
            if j < s {
                assert(w[j] != 0);
            }
        }
        if next == NO_HOLE {
            lemma_holes_bound(w2);
        }
    } else {
        assert forall|j: int| 0 <= j < h implies #[trigger] w2[j] != 0 by {
            assert(w[j] != 0);
        }
    }
}

/// `next` is the first hole of `w` after `s`, or [`NO_HOLE`] when none follows.
pub(crate) open spec fn first_hole_after(w: Seq<u32>, s: int, next: int) -> bool {
    ||| (s < next < w.len() && w[next] == 0 && forall|j: int| s < j < next ==> #[trigger] w[j] != 0)
    ||| (next == NO_HOLE && forall|j: int| s < j < w.len() ==> #[trigger] w[j] != 0)
}

/// An append to the last page: its entry still describes it.
pub(crate) proof fn lemma_appended(leaf: Leaf, w: Seq<u32>, x: u32)
    requires
        describes(leaf, w),
        leaf.page is Some,
        w.len() < PAGE_SLOTS,
        x != 0,
    ensures
        describes(leaf, w.push(x)),
{
    assert(w.push(x).drop_last() =~= w);
    assert forall|j: int| 0 <= j < w.len() implies #[trigger] w.push(x)[j] == w[j] by {}
}

/// A merge packs `live` edges at the front of a page, holes after them: an entry with the counts
/// [`merged_holes`] gives describes it.
pub(crate) proof fn lemma_merged(leaf: Leaf, live: Seq<u32>)
    requires
        leaf.page is Some,
        live.len() <= PAGE_SLOTS,
        forall|j: int| 0 <= j < live.len() ==> #[trigger] live[j] != 0,
        (leaf.tombstones, leaf.first_hole) == merged_spec(live.len() as u16),
    ensures
        describes(leaf, live + Seq::new((PAGE_SLOTS - live.len()) as nat, |j: int| 0u32)),
{
    let zeros = Seq::new((PAGE_SLOTS - live.len()) as nat, |j: int| 0u32);
    let w = live + zeros;
    lemma_holes_add(live, zeros);
    lemma_holes_bound(live);
    lemma_holes_bound(zeros);
    assert forall|j: int| 0 <= j < live.len() implies #[trigger] w[j] != 0 by {
        assert(w[j] == live[j]);
    }
    if live.len() < PAGE_SLOTS {
        assert(w[live.len() as int] == zeros[0]);
    }
}

/// A hollow entry describes the page of holes it stands for.
pub(crate) proof fn lemma_hollow()
    ensures
        describes(
            Leaf { page: None, tombstones: PAGE_SLOTS as u16, first_hole: 0 },
            Seq::new(PAGE_SLOTS as nat, |j: int| 0u32),
        ),
{
    let w = Seq::new(PAGE_SLOTS as nat, |j: int| 0u32);
    lemma_holes_bound(w);
}

pub(crate) open spec fn removed_spec(leaf: Leaf, s: u16) -> Leaf {
    Leaf {
        page: leaf.page,
        tombstones: (leaf.tombstones + 1) as u16,
        first_hole: if leaf.first_hole < s { leaf.first_hole } else { s },
    }
}

pub(crate) open spec fn needs_next_spec(leaf: Leaf, s: u16) -> bool {
    leaf.tombstones > 1 && leaf.first_hole == s
}

pub(crate) open spec fn filled_spec(leaf: Leaf, s: u16, next: u16) -> Leaf {
    Leaf {
        page: leaf.page,
        tombstones: (leaf.tombstones - 1) as u16,
        first_hole: if leaf.tombstones == 1 {
            NO_HOLE
        } else if leaf.first_hole == s {
            next
        } else {
            leaf.first_hole
        },
    }
}

pub(crate) open spec fn merged_spec(n: u16) -> (u16, u16) {
    ((PAGE_SLOTS - n) as u16, if n < NO_HOLE { n } else { NO_HOLE })
}

// --- the counts above ----------------------------------------------------------------------------

/// A data page an insert can fill a hole of: present, with a tombstone.
pub(crate) open spec fn leaf_fillable(leaf: Leaf) -> bool {
    leaf.page is Some && leaf.tombstones > 0
}

/// Entry `i` at `level` (1 is the bottom) has a fillable data page below it.
pub(crate) open spec fn fillable_at(leaves: Seq<Leaf>, level: nat, i: int) -> bool
    decreases level, 0int,
{
    if level <= 1 {
        0 <= i < leaves.len() && leaf_fillable(leaves[i])
    } else {
        fillable_in(leaves, (level - 1) as nat, i * FANOUT, i * FANOUT + FANOUT) > 0
    }
}

/// Entries `lo..hi` at `level` with a fillable page below them.
pub(crate) open spec fn fillable_in(leaves: Seq<Leaf>, level: nat, lo: int, hi: int) -> nat
    decreases level, hi - lo,
{
    if hi <= lo {
        0
    } else {
        fillable_in(leaves, level, lo, hi - 1) + if fillable_at(leaves, level, hi - 1) { 1nat } else { 0nat }
    }
}

/// What the count of entry `i` at `level` (above the bottom) should be.
pub(crate) open spec fn counted(leaves: Seq<Leaf>, level: nat, i: int) -> nat {
    fillable_in(leaves, (level - 1) as nat, i * FANOUT, i * FANOUT + FANOUT)
}

/// The entry on data page `p`'s path at `level`.
pub(crate) open spec fn on_path(p: int, level: nat) -> int
    decreases level,
{
    if level <= 1 {
        p
    } else {
        on_path(p, (level - 1) as nat) / FANOUT as int
    }
}

/// One step up the path: a count after its child gained or lost a fillable hole, and whether its
/// own entry did.
pub(crate) open spec fn step(count: nat, flip: Flip) -> (nat, Option<Flip>) {
    let after = match flip {
        Flip::Gained => count + 1,
        Flip::Lost => (count - 1) as nat,
    };
    (after, if (count == 0) != (after == 0) { Some(flip) } else { None })
}

/// The flip to an entry that is now fillable (`true`) or not.
pub(crate) open spec fn flip_to(fillable: bool) -> Flip {
    if fillable { Flip::Gained } else { Flip::Lost }
}

/// How entry `on_path(p, level)` changed between `before` and `after`.
pub(crate) open spec fn change(before: Seq<Leaf>, after: Seq<Leaf>, p: int, level: nat) -> Option<Flip> {
    if fillable_at(before, level, on_path(p, level)) != fillable_at(after, level, on_path(p, level)) {
        Some(flip_to(fillable_at(after, level, on_path(p, level))))
    } else {
        None
    }
}

proof fn lemma_fillable_in_bound(leaves: Seq<Leaf>, level: nat, lo: int, hi: int)
    ensures
        fillable_in(leaves, level, lo, hi) <= if hi > lo { hi - lo } else { 0 },
    decreases hi - lo,
{
    if hi > lo {
        lemma_fillable_in_bound(leaves, level, lo, hi - 1);
    }
}

/// An entry above the bottom is fillable exactly when its count is not zero, and its count fits
/// the fanout.
pub(crate) proof fn lemma_count_says_fillable(leaves: Seq<Leaf>, level: nat, i: int)
    requires
        level >= 2,
    ensures
        counted(leaves, level, i) > 0 <==> fillable_at(leaves, level, i),
        counted(leaves, level, i) <= FANOUT,
{
    lemma_fillable_in_bound(leaves, (level - 1) as nat, i * FANOUT, i * FANOUT + FANOUT);
}

/// Changing one data page's entry changes `fillable_in` by that page's entry at `level` alone.
pub(crate) proof fn lemma_fillable_in_one(before: Seq<Leaf>, after: Seq<Leaf>, level: nat, lo: int, hi: int, q: int)
    requires
        forall|k: int| lo <= k < hi && k != q ==> #[trigger] fillable_at(after, level, k) == fillable_at(before, level, k),
    ensures
        fillable_in(after, level, lo, hi) + (if lo <= q < hi && fillable_at(before, level, q) { 1nat } else { 0nat })
            == fillable_in(before, level, lo, hi) + (if lo <= q < hi && fillable_at(after, level, q) { 1nat } else { 0nat }),
    decreases hi - lo,
{
    if hi > lo {
        lemma_fillable_in_one(before, after, level, lo, hi - 1, q);
        if hi - 1 != q {
            assert(fillable_at(after, level, hi - 1) == fillable_at(before, level, hi - 1));
        }
    }
}

proof fn lemma_child_parent(k: int, i: int)
    requires
        i * FANOUT <= k < i * FANOUT + FANOUT,
    ensures
        k / FANOUT as int == i,
{
    assert(k / 512 == i) by (nonlinear_arith)
        requires
            i * 512 <= k < i * 512 + 512,
    ;
}

proof fn lemma_parent_child(q: int)
    requires
        q >= 0,
    ensures
        (q / FANOUT as int) * FANOUT <= q < (q / FANOUT as int) * FANOUT + FANOUT,
{
    assert((q / 512) * 512 <= q < (q / 512) * 512 + 512) by (nonlinear_arith)
        requires
            q >= 0,
    ;
}

proof fn lemma_on_path_nonnegative(p: int, level: nat)
    requires
        p >= 0,
    ensures
        on_path(p, level) >= 0,
    decreases level,
{
    if level > 1 {
        lemma_on_path_nonnegative(p, (level - 1) as nat);
    }
}

/// Off data page `p`'s path, nothing below an entry changes.
pub(crate) proof fn lemma_off_path(before: Seq<Leaf>, after: Seq<Leaf>, p: int, level: nat, i: int)
    requires
        p >= 0,
        before.len() == after.len(),
        forall|j: int| 0 <= j < before.len() && j != p ==> #[trigger] after[j] == before[j],
        level >= 1,
        i != on_path(p, level),
    ensures
        fillable_at(after, level, i) == fillable_at(before, level, i),
        level >= 2 ==> counted(after, level, i) == counted(before, level, i),
    decreases level,
{
    if level >= 2 {
        let lower = (level - 1) as nat;
        assert forall|k: int| i * FANOUT <= k < i * FANOUT + FANOUT implies
            #[trigger] fillable_at(after, lower, k) == fillable_at(before, lower, k) by {
            lemma_child_parent(k, i);
            if k == on_path(p, lower) {
                assert(on_path(p, level) == on_path(p, lower) / FANOUT as int);
            }
            if lower >= 1 {
                lemma_off_path(before, after, p, lower, k);
            }
        }
        lemma_fillable_in_one(before, after, lower, i * FANOUT, i * FANOUT + FANOUT, i * FANOUT - 1);
    }
}


/// One step up data page `p`'s path, as `set_leaf` takes it with [`carry`]: when the entry below
/// `level` changed by a flip, stepping the count by it gives the count the new entries call for,
/// the flip carried on is how the entry at `level` changed, and a lost hole leaves a count above
/// zero to take it from.
pub(crate) proof fn lemma_carry_step(before: Seq<Leaf>, after: Seq<Leaf>, p: int, level: nat)
    requires
        0 <= p < before.len(),
        before.len() == after.len(),
        forall|j: int| 0 <= j < before.len() && j != p ==> #[trigger] after[j] == before[j],
        level >= 2,
        change(before, after, p, (level - 1) as nat) is Some,
    ensures
        ({
            let g = change(before, after, p, (level - 1) as nat)->Some_0;
            let i = on_path(p, level);
            &&& step(counted(before, level, i), g).0 == counted(after, level, i)
            &&& step(counted(before, level, i), g).1 == change(before, after, p, level)
            &&& g == Flip::Lost ==> counted(before, level, i) > 0
        }),
{
    let lower = (level - 1) as nat;
    let i = on_path(p, level);
    let q = on_path(p, lower);
    lemma_on_path_nonnegative(p, lower);
    assert forall|k: int| i * FANOUT <= k < i * FANOUT + FANOUT && k != q implies
        #[trigger] fillable_at(after, lower, k) == fillable_at(before, lower, k) by {
        lemma_off_path(before, after, p, lower, k);
    }
    lemma_parent_child(q);
    lemma_fillable_in_one(before, after, lower, i * FANOUT, i * FANOUT + FANOUT, q);
    lemma_count_says_fillable(before, level, i);
    lemma_count_says_fillable(after, level, i);
}

/// Once the change below `level` stops, no count from `level` to `top` on data page `p`'s path
/// changes: `set_leaf` stops carrying there.
pub(crate) proof fn lemma_unchanged_above(before: Seq<Leaf>, after: Seq<Leaf>, p: int, level: nat, top: nat)
    requires
        0 <= p < before.len(),
        before.len() == after.len(),
        forall|j: int| 0 <= j < before.len() && j != p ==> #[trigger] after[j] == before[j],
        level >= 2,
        change(before, after, p, (level - 1) as nat) is None,
    ensures
        forall|l: nat| level <= l <= top ==> #[trigger] counted(after, l, on_path(p, l))
            == counted(before, l, on_path(p, l)),
    decreases top + 1 - level,
{
    if level <= top {
        let lower = (level - 1) as nat;
        let i = on_path(p, level);
        let q = on_path(p, lower);
        lemma_on_path_nonnegative(p, lower);
        assert forall|k: int| i * FANOUT <= k < i * FANOUT + FANOUT implies
            #[trigger] fillable_at(after, lower, k) == fillable_at(before, lower, k) by {
            if k != q {
                lemma_off_path(before, after, p, lower, k);
            }
        }
        lemma_fillable_in_one(before, after, lower, i * FANOUT, i * FANOUT + FANOUT, i * FANOUT - 1);
        assert(change(before, after, p, level) is None);
        lemma_unchanged_above(before, after, p, level + 1, top);
    }
}


// --- reading the counts back --------------------------------------------------------------------

/// Entry `e` at `level` reads as having a fillable hole below it: a present data page with a
/// tombstone, or a node with a non-zero count.
pub(crate) open spec fn reads_fillable(level: nat, e: Leaf) -> bool {
    e.tombstones > 0 && (level > 1 || e.page is Some)
}

/// Entries of `entries` that read as fillable at `level`.
pub(crate) open spec fn holed_spec(entries: Seq<Leaf>, level: nat) -> nat
    decreases entries.len(),
{
    if entries.len() == 0 {
        0
    } else {
        holed_spec(entries.drop_last(), level) + if reads_fillable(level, entries.last()) {
            1nat
        } else {
            0nat
        }
    }
}

/// `entries` are entries `0..entries.len()` at `level` of an index over `leaves` whose counts are
/// right: the data pages themselves at the bottom, nodes with their counts above it.
pub(crate) open spec fn entries_right(leaves: Seq<Leaf>, level: nat, entries: Seq<Leaf>) -> bool {
    forall|k: int|
        0 <= k < entries.len() ==> if level <= 1 {
            k < leaves.len() && #[trigger] entries[k] == leaves[k]
        } else {
            #[trigger] entries[k].page is Some && entries[k].tombstones == counted(leaves, level, k)
        }
}

/// No entry of `lo..hi` at `level` fillable: none counted.
pub(crate) proof fn lemma_none_fillable(leaves: Seq<Leaf>, level: nat, lo: int, hi: int)
    requires
        forall|k: int| lo <= k < hi ==> !#[trigger] fillable_at(leaves, level, k),
    ensures
        fillable_in(leaves, level, lo, hi) == 0,
    decreases hi - lo,
{
    if hi > lo {
        lemma_none_fillable(leaves, level, lo, hi - 1);
        assert(!fillable_at(leaves, level, hi - 1));
    }
}

/// Counting the entries that read as fillable, as deepening does with the old top, gives the
/// count those entries call for: with all [`FANOUT`] of a full top, the count of the new top's
/// first entry, which points to it.
pub(crate) proof fn lemma_holed(leaves: Seq<Leaf>, level: nat, entries: Seq<Leaf>)
    requires
        level >= 1,
        entries_right(leaves, level, entries),
    ensures
        holed_spec(entries, level) == fillable_in(leaves, level, 0, entries.len() as int),
        entries.len() == FANOUT ==> holed_spec(entries, level) == counted(leaves, level + 1, 0),
    decreases entries.len(),
{
    if entries.len() > 0 {
        let n = entries.len() - 1;
        let rest = entries.drop_last();
        assert forall|k: int| 0 <= k < rest.len() implies (if level <= 1 {
            k < leaves.len() && #[trigger] rest[k] == leaves[k]
        } else {
            #[trigger] rest[k].page is Some && rest[k].tombstones == counted(leaves, level, k)
        }) by {
            assert(rest[k] == entries[k]);
        }
        lemma_holed(leaves, level, rest);
        if level >= 2 {
            lemma_count_says_fillable(leaves, level, n);
            assert(entries[n].page is Some && entries[n].tombstones == counted(leaves, level, n));
        } else {
            assert(n < leaves.len() && entries[n] == leaves[n]);
        }
        assert(entries[n] == entries.last());
        assert(reads_fillable(level, entries[n]) == fillable_at(leaves, level, n));
    }
    assert(0 * FANOUT == 0 && ((level + 1) - 1) as nat == level);
}

/// Appending a data page without a fillable hole changes no entry's fillability, so no count.
pub(crate) proof fn lemma_push_unfillable(leaves: Seq<Leaf>, x: Leaf, level: nat, i: int)
    requires
        !leaf_fillable(x),
    ensures
        fillable_at(leaves.push(x), level, i) == fillable_at(leaves, level, i),
    decreases level,
{
    if level >= 2 {
        let lower = (level - 1) as nat;
        assert forall|k: int| i * FANOUT <= k < i * FANOUT + FANOUT implies #[trigger] fillable_at(
            leaves.push(x),
            lower,
            k,
        ) == fillable_at(leaves, lower, k) by {
            lemma_push_unfillable(leaves, x, lower, k);
        }
        lemma_fillable_in_one(leaves, leaves.push(x), lower, i * FANOUT, i * FANOUT + FANOUT, i * FANOUT - 1);
    } else if 0 <= i < leaves.len() {
        assert(leaves.push(x)[i] == leaves[i]);
    }
}


// --- finding a hole -----------------------------------------------------------------------------

/// A stored slot is a hole: its four bytes are [`TOMBSTONE`](crate::bucket::descriptor::TOMBSTONE), zero.
pub(crate) open spec fn is_hole(w: [u8; 4]) -> bool {
    w@[0] == 0 && w@[1] == 0 && w@[2] == 0 && w@[3] == 0
}

} // verus!

/// An entry gained a fillable hole below it, or lost its last.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Flip {
    Gained,
    Lost,
}

/// Whether data page entry `old` becoming `new` gains or loses a fillable hole.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (if leaf_fillable(old) != leaf_fillable(new) { Some(flip_to(leaf_fillable(new))) } else { None }),
))]
pub(super) fn gained(old: Leaf, new: Leaf) -> Option<Flip> {
    match (fillable(1, old), fillable(1, new)) {
        (false, true) => Some(Flip::Gained),
        (true, false) => Some(Flip::Lost),
        (true, true) | (false, false) => None,
    }
}

/// Whether an entry at `level` has a hole an insert can fill below it: a present data page with a
/// tombstone, or a node with such a child. A hollow page's holes are not filled: its page is gone.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == reads_fillable(level as nat, entry),
        level == 1 ==> r == leaf_fillable(entry),
))]
pub(super) fn fillable(level: u32, entry: Leaf) -> bool {
    entry.tombstones > 0 && (level > 1 || entry.page.is_some())
}

/// How many of `entries`, at `level`, have a hole an insert can fill below them.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        entries.len() <= FANOUT,
    ensures
        r == holed_spec(entries@, level as nat),
))]
pub(super) fn holed(entries: &[Leaf], level: u32) -> u16 {
    let mut holed: u16 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= entries.len() <= FANOUT,
            holed == holed_spec(entries@.take(i as int), level as nat),
            holed <= i,
        decreases
            entries.len() - i,
    ))]
    while i < entries.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(entries@.take(i as int + 1).drop_last() =~= entries@.take(i as int));
        }
        #[expect(
            clippy::indexing_slicing,
            reason = "Verus proves every index in bounds"
        )]
        if fillable(level, entries[i]) {
            holed += 1;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(entries@.take(entries.len() as int) =~= entries@);
    }
    holed
}

/// A count after its child gained or lost a fillable hole, and whether its own entry did: carried
/// further up only then. `None` past the count's range (a corrupt index).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        match r {
            Some((after, next)) => after == step(count as nat, flip).0 && next == step(count as nat, flip).1,
            None => (flip is Gained && count == u16::MAX) || (flip is Lost && count == 0),
        },
))]
pub(super) fn carry(count: u16, flip: Flip) -> Option<(u16, Option<Flip>)> {
    let after = match flip {
        Flip::Gained => count.checked_add(1)?,
        Flip::Lost => count.checked_sub(1)?,
    };
    let next = if (count == 0) == (after == 0) {
        None
    } else {
        Some(flip)
    };
    Some((after, next))
}

/// A data page's entry after the edge at `slot` was removed. `None` past the count's range.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        leaf.tombstones < u16::MAX ==> r == Some(removed_spec(leaf, slot)),
))]
pub(super) fn removed_leaf(leaf: Leaf, slot: u16) -> Option<Leaf> {
    Some(Leaf {
        page: leaf.page,
        tombstones: leaf.tombstones.checked_add(1)?,
        first_hole: leaf.first_hole.min(slot),
    })
}

/// Whether filling the hole at `slot` needs the page's next hole after it: it was the first,
/// and not the last.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == needs_next_spec(leaf, slot),
))]
pub(super) fn needs_next(leaf: Leaf, slot: u16) -> bool {
    leaf.tombstones > 1 && leaf.first_hole == slot
}

/// A data page's entry after the hole at `slot` was filled; `next` is its next hole when
/// [`needs_next`] says so. `None` when the entry had no tombstone (a corrupt index).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        leaf.tombstones > 0 ==> r == Some(filled_spec(leaf, slot, next)),
))]
pub(super) fn filled_leaf(leaf: Leaf, slot: u16, next: u16) -> Option<Leaf> {
    let tombstones = leaf.tombstones.checked_sub(1)?;
    let first_hole = if tombstones == 0 {
        NO_HOLE
    } else if leaf.first_hole == slot {
        next
    } else {
        leaf.first_hole
    };
    Some(Leaf {
        page: leaf.page,
        tombstones,
        first_hole,
    })
}

/// The tombstones and first hole of a page that a merge packed `live` edges into, holes after.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        live <= PAGE_SLOTS,
    ensures
        r == merged_spec(live),
))]
pub(crate) fn merged_holes(live: u16) -> (u16, u16) {
    (NO_HOLE - live, live.min(NO_HOLE))
}

/// The first hole among `words`, slots as stored: their first all-zero one.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        match r {
            Some(i) => i < words.len() && is_hole(words@[i as int])
                && forall|j: int| 0 <= j < i ==> !is_hole(#[trigger] words@[j]),
            None => forall|j: int| 0 <= j < words.len() ==> !is_hole(#[trigger] words@[j]),
        },
))]
pub(crate) fn first_hole_in(words: &[[u8; 4]]) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= words.len(),
            forall|j: int| 0 <= j < i ==> !is_hole(#[trigger] words@[j]),
        decreases
            words.len() - i,
    ))]
    while i < words.len() {
        #[expect(
            clippy::indexing_slicing,
            reason = "Verus proves every index in bounds"
        )]
        let w = words[i];
        if w[0] == 0 && w[1] == 0 && w[2] == 0 && w[3] == 0 {
            return Some(i);
        }
        i += 1;
    }
    None
}
