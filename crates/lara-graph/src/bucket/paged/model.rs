//! The page index as the memory's bytes hold it, for the proofs: following entries from the top
//! down to each data page, and what that reading must satisfy for the index to be sound.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). The node at each level of data page `p`'s path is where its
//! parent entry points (`node_spec`), from the top extent down; the path entry is the one
//! `holes::on_path` names inside it (`entry_spec`). Reading every data page's bottom entry gives
//! the index's pages (`leaves_spec`). An index is sound (`index_ok`) when every node entry on a
//! path points to a page (`linked`), two entries are one or lie apart (`well_placed`), and every
//! node entry's count is the one `holes::counted` calls for (`counts_hold`). Proved:
//!
//! - Two paths through the same entry follow the same nodes to it (`lemma_same_entry`).
//! - A change that keeps every byte apart from one path's entries, and the page each node entry
//!   on it points to, moves no entry of any path and changes no entry off that path
//!   (`lemma_moved`).
//! - Such a change that writes a new bottom entry and the counts it calls for up the path leaves
//!   a sound index whose pages are the old ones with that one replaced (`lemma_rewritten`).
//! - A bucket that owns its index (`owned`: its top holds its entries, and each node is a
//!   different extent the store holds) has it well placed (`lemma_owned_placed`): entries of
//!   one node lie at their own places, and different held extents lie apart
//!   (`page_store::lemma_held_apart`).
//! - A bucket owns its data pages (`pages_owned`) when each present page whole is an extent the
//!   store holds, none a node of the index and no two the same; `index_held` is all of it, the
//!   store well formed. Rewriting one page's entry, its page kept or dropped, keeps the pages
//!   owned (`lemma_pages_rewritten`); a change that keeps every node held, with its bytes
//!   (`nodes_kept`), keeps the index, owned, sound and with the same pages (`lemma_nodes_kept`);
//!   and
//!   releasing a page whose entry was made hollow keeps all of `index_held` (`lemma_hollowed`).
//!   Shortening a one-level index, still at least one page, keeps it held with its first pages
//!   (`lemma_shortened`).
//!
//! The code that makes the nodes leaves a bucket holding its index (`index_held`):
//! `paged::start` and `growth::append_page` prove it, and the paged mutators (`data::remove_at`,
//! `data::fill_at`, `data::hollow_at`, `data::merge_at`) keep it. That it stays so between their calls
//! is assumed of the code in between: it is their precondition, not yet proved of their callers.

use vstd::prelude::*;

use super::holes::{counted, lemma_off_path, on_path};
use super::shape::{
    depth_spec, fits, lemma_fan_values, lemma_fits_shorter, lemma_in_parent, lemma_top_entries,
    lemma_top_index, pages_spec,
};
use super::{FANOUT, Leaf, leaf_of};
use crate::bucket::descriptor::Paged;
use crate::store::memory::Memory;
use crate::store::page_store::{
    Extent, PageStore, apart, bytes, extent_start, lemma_held_apart, lemma_kept_within,
    lemma_whole, page_start, placed, whole_spec, window, within,
};
use crate::store::txn::{Token, contents, held, keeps_contents, sound, token};

verus! {

/// Levels of the index of `paged`.
pub(crate) open spec fn depth_of(paged: Paged) -> nat {
    depth_spec(pages_spec(paged.stored))
}

/// Data pages of `paged`.
pub(crate) open spec fn pages_of(paged: Paged) -> int {
    pages_spec(paged.stored) as int
}

/// The entry the eight bytes at `at` of `b` hold.
pub(crate) open spec fn entry_in(b: spec_fn(int) -> u8, at: int) -> Leaf {
    leaf_of(window(b, at, 8))
}

/// Where the node a node entry points to starts.
pub(crate) open spec fn child(entry: Leaf) -> int {
    match entry.page {
        Some(page) => page_start(page),
        None => 0,
    }
}

/// How far into its node data page `p`'s path entry at `level` lies.
pub(crate) open spec fn slot(p: int, level: nat) -> int {
    8 * (on_path(p, level) % FANOUT as int)
}

/// Where data page `p`'s node at `level` starts: the top, or where its parent entry points.
pub(crate) open spec fn node_spec(b: spec_fn(int) -> u8, paged: Paged, p: int, level: nat) -> int
    decreases depth_of(paged) - level,
{
    if level >= depth_of(paged) {
        extent_start(paged.index)
    } else {
        child(entry_in(b, node_spec(b, paged, p, level + 1) + slot(p, level + 1)))
    }
}

/// Where data page `p`'s path entry at `level` lies.
pub(crate) open spec fn entry_spec(b: spec_fn(int) -> u8, paged: Paged, p: int, level: nat) -> int {
    node_spec(b, paged, p, level) + slot(p, level)
}

/// Data page `p`'s bottom entry.
pub(crate) open spec fn leaf_at(b: spec_fn(int) -> u8, paged: Paged, p: int) -> Leaf {
    entry_in(b, entry_spec(b, paged, p, 1))
}

/// Every data page's bottom entry, in order.
pub(crate) open spec fn leaves_spec(b: spec_fn(int) -> u8, paged: Paged) -> Seq<Leaf> {
    Seq::new(pages_of(paged) as nat, |q: int| leaf_at(b, paged, q))
}

/// Data page `q` exists and `level` is one of the index's.
pub(crate) open spec fn in_index(paged: Paged, q: int, level: nat) -> bool {
    0 <= q < pages_of(paged) && 1 <= level <= depth_of(paged)
}

/// Every node entry on a path points to a page.
pub(crate) open spec fn linked(b: spec_fn(int) -> u8, paged: Paged) -> bool {
    forall|q: int, level: nat| in_index(paged, q, level) && level >= 2
        ==> (#[trigger] entry_in(b, entry_spec(b, paged, q, level))).page is Some
}

/// Two path entries are the same entry, or their bytes lie apart.
pub(crate) open spec fn well_placed(b: spec_fn(int) -> u8, paged: Paged) -> bool {
    forall|q1: int, l1: nat, q2: int, l2: nat| in_index(paged, q1, l1) && in_index(paged, q2, l2)
        ==> (l1 == l2 && on_path(q1, l1) == on_path(q2, l2))
            || apart(#[trigger] entry_spec(b, paged, q1, l1), 8, #[trigger] entry_spec(b, paged, q2, l2), 8)
}

/// Every node entry's count is how many of its children have a fillable hole below them.
pub(crate) open spec fn counts_hold(b: spec_fn(int) -> u8, paged: Paged) -> bool {
    forall|q: int, level: nat| in_index(paged, q, level) && level >= 2
        ==> (#[trigger] entry_in(b, entry_spec(b, paged, q, level))).tombstones
            == counted(leaves_spec(b, paged), level, on_path(q, level))
}

/// The index of `paged` that `b` holds is sound.
pub(crate) open spec fn index_ok(b: spec_fn(int) -> u8, paged: Paged) -> bool {
    &&& linked(b, paged)
    &&& well_placed(b, paged)
    &&& counts_hold(b, paged)
}

/// `(c, n)` lies apart from every entry on data page `p`'s path.
pub(crate) open spec fn off_path(b: spec_fn(int) -> u8, paged: Paged, p: int, c: int, n: nat) -> bool {
    forall|l: nat| 1 <= l <= depth_of(paged) ==> apart(#[trigger] entry_spec(b, paged, p, l), 8, c, n as int)
}

/// `b1` keeps `b0`'s bytes apart from data page `p`'s path, and the page each node entry on it
/// points to.
pub(crate) open spec fn keeps_path(b0: spec_fn(int) -> u8, b1: spec_fn(int) -> u8, paged: Paged, p: int) -> bool {
    &&& forall|c: int, n: nat| off_path(b0, paged, p, c, n) ==> #[trigger] window(b1, c, n) == window(b0, c, n)
    &&& forall|l: nat| 2 <= l <= depth_of(paged)
        ==> (#[trigger] entry_in(b1, entry_spec(b0, paged, p, l))).page == entry_in(b0, entry_spec(b0, paged, p, l)).page
}

/// Writing the entry on data page `p`'s path at `level`, keeping the page it points to above the
/// bottom, keeps the path and every other entry on it.
pub(crate) proof fn lemma_write_on_path(
    b0: spec_fn(int) -> u8,
    b1: spec_fn(int) -> u8,
    b2: spec_fn(int) -> u8,
    paged: Paged,
    p: int,
    level: nat,
)
    requires
        well_placed(b0, paged),
        in_index(paged, p, level),
        b1 == b0 || keeps_path(b0, b1, paged, p),
        forall|c: int, n: nat| #[trigger] apart(entry_spec(b0, paged, p, level), 8, c, n as int)
            ==> window(b2, c, n) == window(b1, c, n),
        level >= 2 ==> entry_in(b2, entry_spec(b0, paged, p, level)).page
            == entry_in(b1, entry_spec(b0, paged, p, level)).page,
    ensures
        keeps_path(b0, b2, paged, p),
        forall|l: nat| 1 <= l <= depth_of(paged) && l != level
            ==> #[trigger] entry_in(b2, entry_spec(b0, paged, p, l)) == entry_in(b1, entry_spec(b0, paged, p, l)),
{
    let at = entry_spec(b0, paged, p, level);
    assert forall|l: nat| 1 <= l <= depth_of(paged) && l != level implies #[trigger] entry_in(
        b2,
        entry_spec(b0, paged, p, l),
    ) == entry_in(b1, entry_spec(b0, paged, p, l)) by {
        assert(in_index(paged, p, l));
        assert(apart(at, 8, entry_spec(b0, paged, p, l), 8));
    }
    assert forall|c: int, n: nat| off_path(b0, paged, p, c, n) implies #[trigger] window(b2, c, n)
        == window(b0, c, n) by {
        assert(apart(entry_spec(b0, paged, p, level), 8, c, n as int));
    }
}

/// Two paths through the same entry follow the same nodes to it.
pub(crate) proof fn lemma_same_entry(b: spec_fn(int) -> u8, paged: Paged, q1: int, q2: int, level: nat)
    requires
        level >= 1,
        on_path(q1, level) == on_path(q2, level),
    ensures
        node_spec(b, paged, q1, level) == node_spec(b, paged, q2, level),
        entry_spec(b, paged, q1, level) == entry_spec(b, paged, q2, level),
    decreases depth_of(paged) - level,
{
    if level < depth_of(paged) {
        assert(on_path(q1, level + 1) == on_path(q1, level) / FANOUT as int);
        assert(on_path(q2, level + 1) == on_path(q2, level) / FANOUT as int);
        lemma_same_entry(b, paged, q1, q2, level + 1);
    }
}

/// An entry off data page `p`'s path at its level lies apart from every entry on it.
proof fn lemma_off_path_apart(b: spec_fn(int) -> u8, paged: Paged, p: int, q: int, level: nat)
    requires
        well_placed(b, paged),
        in_index(paged, p, 1),
        in_index(paged, q, level),
        on_path(q, level) != on_path(p, level),
    ensures
        off_path(b, paged, p, entry_spec(b, paged, q, level), 8),
{
    assert forall|l: nat| 1 <= l <= depth_of(paged) implies apart(
        #[trigger] entry_spec(b, paged, p, l),
        8,
        entry_spec(b, paged, q, level),
        8,
    ) by {
        assert(in_index(paged, p, l));
    }
}

/// A change that keeps data page `p`'s path moves no entry: each path entry lies where it did.
proof fn lemma_unmoved(b0: spec_fn(int) -> u8, b1: spec_fn(int) -> u8, paged: Paged, p: int, q: int, level: nat)
    requires
        well_placed(b0, paged),
        keeps_path(b0, b1, paged, p),
        in_index(paged, p, 1),
        in_index(paged, q, level),
    ensures
        node_spec(b1, paged, q, level) == node_spec(b0, paged, q, level),
        entry_spec(b1, paged, q, level) == entry_spec(b0, paged, q, level),
    decreases depth_of(paged) - level,
{
    if level < depth_of(paged) {
        let up = level + 1;
        lemma_unmoved(b0, b1, paged, p, q, up);
        let e = entry_spec(b0, paged, q, up);
        if on_path(q, up) == on_path(p, up) {
            lemma_same_entry(b0, paged, q, p, up);
            assert(entry_in(b1, entry_spec(b0, paged, p, up)).page == entry_in(b0, entry_spec(b0, paged, p, up)).page);
        } else {
            lemma_off_path_apart(b0, paged, p, q, up);
            assert(window(b1, e, 8) == window(b0, e, 8));
        }
        assert(child(entry_in(b1, e)) == child(entry_in(b0, e)));
    }
}

/// A change that keeps data page `p`'s path moves no entry of any path, and changes no entry off
/// it.
pub(crate) proof fn lemma_moved(b0: spec_fn(int) -> u8, b1: spec_fn(int) -> u8, paged: Paged, p: int)
    requires
        well_placed(b0, paged),
        keeps_path(b0, b1, paged, p),
        in_index(paged, p, 1),
    ensures
        forall|q: int, level: nat| in_index(paged, q, level)
            ==> #[trigger] entry_spec(b1, paged, q, level) == entry_spec(b0, paged, q, level),
        forall|q: int, level: nat| in_index(paged, q, level) && on_path(q, level) != on_path(p, level)
            ==> #[trigger] entry_in(b1, entry_spec(b0, paged, q, level)) == entry_in(b0, entry_spec(b0, paged, q, level)),
{
    assert forall|q: int, level: nat| in_index(paged, q, level) implies #[trigger] entry_spec(
        b1,
        paged,
        q,
        level,
    ) == entry_spec(b0, paged, q, level) by {
        lemma_unmoved(b0, b1, paged, p, q, level);
    }
    assert forall|q: int, level: nat| in_index(paged, q, level) && on_path(q, level) != on_path(p, level)
        implies #[trigger] entry_in(b1, entry_spec(b0, paged, q, level)) == entry_in(b0, entry_spec(b0, paged, q, level)) by {
        lemma_off_path_apart(b0, paged, p, q, level);
        let e = entry_spec(b0, paged, q, level);
        assert(window(b1, e, 8) == window(b0, e, 8));
    }
}

/// Writing data page `p`'s new bottom entry, and up its path the counts the new pages call for
/// while keeping the pages the entries point to, leaves a sound index whose pages are the old
/// ones with `p`'s replaced.
pub(crate) proof fn lemma_rewritten(b0: spec_fn(int) -> u8, b1: spec_fn(int) -> u8, paged: Paged, p: int, new: Leaf)
    requires
        index_ok(b0, paged),
        keeps_path(b0, b1, paged, p),
        in_index(paged, p, 1),
        entry_in(b1, entry_spec(b0, paged, p, 1)) == new,
        forall|l: nat| 2 <= l <= depth_of(paged)
            ==> (#[trigger] entry_in(b1, entry_spec(b0, paged, p, l))).tombstones
                == counted(leaves_spec(b0, paged).update(p, new), l, on_path(p, l)),
    ensures
        leaves_spec(b1, paged) == leaves_spec(b0, paged).update(p, new),
        index_ok(b1, paged),
{
    let before = leaves_spec(b0, paged);
    let after = before.update(p, new);
    lemma_moved(b0, b1, paged, p);
    assert forall|q: int| 0 <= q < pages_of(paged) implies #[trigger] leaves_spec(b1, paged)[q] == after[q] by {
        assert(in_index(paged, q, 1));
        if q != p {
            assert(on_path(q, 1) != on_path(p, 1));
        }
    }
    assert(leaves_spec(b1, paged) =~= after);
    // Each entry is where it was: on the path it was written as asked, off it it kept its bytes.
    assert forall|q: int, level: nat| in_index(paged, q, level) && level >= 2 implies {
        let e = #[trigger] entry_in(b1, entry_spec(b1, paged, q, level));
        &&& e.page is Some
        &&& e.tombstones == counted(after, level, on_path(q, level))
    } by {
        let at = entry_spec(b0, paged, q, level);
        assert(entry_spec(b1, paged, q, level) == at);
        let old = entry_in(b0, at);
        assert(old.page is Some && old.tombstones == counted(before, level, on_path(q, level)));
        if on_path(q, level) == on_path(p, level) {
            lemma_same_entry(b0, paged, q, p, level);
            assert(entry_in(b1, entry_spec(b0, paged, p, level)).page == entry_in(b0, entry_spec(b0, paged, p, level)).page);
        } else {
            assert(entry_in(b1, at) == old);
            lemma_off_path(before, after, p, level, on_path(q, level));
        }
    }
    assert forall|q1: int, l1: nat, q2: int, l2: nat| in_index(paged, q1, l1) && in_index(paged, q2, l2)
        implies (l1 == l2 && on_path(q1, l1) == on_path(q2, l2))
            || apart(#[trigger] entry_spec(b1, paged, q1, l1), 8, #[trigger] entry_spec(b1, paged, q2, l2), 8) by {
        assert(entry_spec(b1, paged, q1, l1) == entry_spec(b0, paged, q1, l1));
        assert(entry_spec(b1, paged, q2, l2) == entry_spec(b0, paged, q2, l2));
    }
}

// --- the bucket's own nodes ----------------------------------------------------------------------

/// The node data page `q`'s path crosses at `level`, as an extent: the top, or the whole page its
/// parent entry points to.
pub(crate) open spec fn node_extent(b: spec_fn(int) -> u8, paged: Paged, q: int, level: nat) -> Extent {
    if level >= depth_of(paged) {
        paged.index
    } else {
        whole_spec(entry_in(b, entry_spec(b, paged, q, level + 1)).page->Some_0)
    }
}

/// Which node data page `q`'s path crosses at `level`: the top, or the node its parent entry
/// names.
pub(crate) open spec fn node_id(paged: Paged, q: int, level: nat) -> (nat, int) {
    if level >= depth_of(paged) {
        (level, 0)
    } else {
        (level, on_path(q, level + 1))
    }
}

/// The bucket owns its index in `s`: the top holds its entries (`fits`), and every node is an
/// extent the store holds, a different one for each node.
pub(crate) open spec fn owned<M: Memory>(s: &PageStore<M>, paged: Paged) -> bool {
    &&& placed(paged.index)
    &&& fits(paged)
    &&& forall|q: int, level: nat| in_index(paged, q, level)
        ==> held(s).contains(token(#[trigger] node_extent(bytes(s), paged, q, level)))
    &&& forall|q1: int, l1: nat, q2: int, l2: nat| in_index(paged, q1, l1) && in_index(paged, q2, l2)
        && node_id(paged, q1, l1) != node_id(paged, q2, l2)
        ==> token(#[trigger] node_extent(bytes(s), paged, q1, l1)) != token(#[trigger] node_extent(bytes(s), paged, q2, l2))
}

/// A path entry lies inside its node.
pub(crate) proof fn lemma_in_node(b: spec_fn(int) -> u8, paged: Paged, q: int, level: nat)
    requires
        linked(b, paged),
        fits(paged),
        in_index(paged, q, level),
    ensures
        node_spec(b, paged, q, level) == extent_start(node_extent(b, paged, q, level)),
        0 <= slot(q, level),
        slot(q, level) + 8 <= node_extent(b, paged, q, level).spec_len(),
{
    lemma_fan_values();
    let d = depth_of(paged);
    if level >= d {
        lemma_top_index(q, pages_spec(paged.stored));
        lemma_top_entries(q, pages_spec(paged.stored));
    } else {
        assert(in_index(paged, q, level + 1));
        let entry = entry_in(b, entry_spec(b, paged, q, level + 1));
        assert(entry.page is Some);
        lemma_whole(entry.page->Some_0);
    }
}

/// Two entries of one node at different places lie apart.
proof fn lemma_same_node(b: spec_fn(int) -> u8, paged: Paged, q1: int, q2: int, level: nat)
    requires
        linked(b, paged),
        fits(paged),
        in_index(paged, q1, level),
        in_index(paged, q2, level),
        node_id(paged, q1, level) == node_id(paged, q2, level),
        on_path(q1, level) != on_path(q2, level),
    ensures
        apart(entry_spec(b, paged, q1, level), 8, entry_spec(b, paged, q2, level), 8),
{
    lemma_fan_values();
    let d = depth_of(paged);
    if level >= d {
        lemma_top_index(q1, pages_spec(paged.stored));
        lemma_top_index(q2, pages_spec(paged.stored));
    } else {
        lemma_same_entry(b, paged, q1, q2, level + 1);
        lemma_in_parent(q1, level);
        lemma_in_parent(q2, level);
    }
    assert(slot(q1, level) != slot(q2, level));
}

/// A path entry lies inside its node, an extent the store holds: where a write to it may go.
pub(crate) proof fn lemma_entry_held<M: Memory>(s: &PageStore<M>, paged: Paged, q: int, level: nat)
    requires
        owned(s, paged),
        linked(bytes(s), paged),
        in_index(paged, q, level),
    ensures
        held(s).contains(token(node_extent(bytes(s), paged, q, level))),
        within(node_extent(bytes(s), paged, q, level), entry_spec(bytes(s), paged, q, level), 8),
{
    let b = bytes(s);
    lemma_in_node(b, paged, q, level);
    if level < depth_of(paged) {
        assert(in_index(paged, q, level + 1));
        lemma_whole(entry_in(b, entry_spec(b, paged, q, level + 1)).page->Some_0);
    }
}

/// A change that keeps data page `p`'s path, and what the store holds, keeps the bucket owning
/// its index: every node is where it was.
pub(crate) proof fn lemma_owned_kept<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, paged: Paged, p: int)
    requires
        owned(s0, paged),
        well_placed(bytes(s0), paged),
        keeps_path(bytes(s0), bytes(s1), paged, p),
        held(s1) == held(s0),
        in_index(paged, p, 1),
    ensures
        owned(s1, paged),
        forall|q: int, level: nat| in_index(paged, q, level)
            ==> #[trigger] node_extent(bytes(s1), paged, q, level) == node_extent(bytes(s0), paged, q, level),
{
    let (b0, b1) = (bytes(s0), bytes(s1));
    lemma_moved(b0, b1, paged, p);
    assert forall|q: int, level: nat| in_index(paged, q, level) implies #[trigger] node_extent(b1, paged, q, level)
        == node_extent(b0, paged, q, level) by {
        if level < depth_of(paged) {
            let up = level + 1;
            assert(in_index(paged, q, up));
            assert(entry_spec(b1, paged, q, up) == entry_spec(b0, paged, q, up));
            if on_path(q, up) == on_path(p, up) {
                lemma_same_entry(b0, paged, q, p, up);
                assert(entry_in(b1, entry_spec(b0, paged, p, up)).page == entry_in(b0, entry_spec(b0, paged, p, up)).page);
            }
        }
    }
}

/// A bucket that owns its index has it well placed: entries of one node at their own places,
/// and different nodes different extents the store holds, which lie apart.
pub(crate) proof fn lemma_owned_placed<M: Memory>(s: &PageStore<M>, paged: Paged)
    requires
        sound(s),
        linked(bytes(s), paged),
        owned(s, paged),
    ensures
        well_placed(bytes(s), paged),
{
    let b = bytes(s);
    assert forall|q1: int, l1: nat, q2: int, l2: nat| in_index(paged, q1, l1) && in_index(paged, q2, l2)
        implies (l1 == l2 && on_path(q1, l1) == on_path(q2, l2))
            || apart(#[trigger] entry_spec(b, paged, q1, l1), 8, #[trigger] entry_spec(b, paged, q2, l2), 8) by {
        if !(l1 == l2 && on_path(q1, l1) == on_path(q2, l2)) {
            lemma_in_node(b, paged, q1, l1);
            lemma_in_node(b, paged, q2, l2);
            if node_id(paged, q1, l1) == node_id(paged, q2, l2) {
                lemma_same_node(b, paged, q1, q2, l1);
            } else {
                let (n1, n2) = (node_extent(b, paged, q1, l1), node_extent(b, paged, q2, l2));
                if l1 < depth_of(paged) {
                    lemma_whole(entry_in(b, entry_spec(b, paged, q1, l1 + 1)).page->Some_0);
                }
                if l2 < depth_of(paged) {
                    lemma_whole(entry_in(b, entry_spec(b, paged, q2, l2 + 1)).page->Some_0);
                }
                lemma_held_apart(s, n1, n2);
            }
        }
    }
}

// --- the bucket's own data pages ----------------------------------------------------------------

/// The name the store holds a present data page's entry's page whole by.
pub(crate) open spec fn page_token(leaf: Leaf) -> Token {
    token(whole_spec(leaf.page->Some_0))
}

/// The bucket owns its data pages in `s`: each present page whole is an extent the store holds,
/// none a node of the index and no two the same.
pub(crate) open spec fn pages_owned<M: Memory>(s: &PageStore<M>, paged: Paged) -> bool {
    let b = bytes(s);
    let leaves = leaves_spec(b, paged);
    &&& forall|k: int| 0 <= k < leaves.len() && (#[trigger] leaves[k]).page is Some
        ==> held(s).contains(page_token(leaves[k]))
    &&& forall|k: int, q: int, l: nat| 0 <= k < leaves.len() && (#[trigger] leaves[k]).page is Some && in_index(paged, q, l)
        ==> page_token(leaves[k]) != token(#[trigger] node_extent(b, paged, q, l))
    &&& forall|k1: int, k2: int| 0 <= k1 < leaves.len() && 0 <= k2 < leaves.len() && k1 != k2
        && (#[trigger] leaves[k1]).page is Some && (#[trigger] leaves[k2]).page is Some
        ==> page_token(leaves[k1]) != page_token(leaves[k2])
}

/// A paged bucket's index as every change to it needs it in `s`: the store well formed, and the
/// index sound, its nodes and data pages the bucket's own.
pub(crate) open spec fn index_held<M: Memory>(s: &PageStore<M>, paged: Paged) -> bool {
    &&& sound(s)
    &&& owned(s, paged)
    &&& index_ok(bytes(s), paged)
    &&& pages_owned(s, paged)
}

/// Shortening a one-level index to `stored` slots, still at least one page, keeps it held with
/// its first pages: the top stays, holding fewer entries.
pub(crate) proof fn lemma_shortened<M: Memory>(s: &PageStore<M>, paged: Paged, stored: u32)
    requires
        index_held(s, paged),
        0 < pages_spec(stored) <= pages_spec(paged.stored) <= FANOUT,
    ensures
        index_held(s, Paged { stored, ..paged }),
        forall|k: int| 0 <= k < pages_spec(stored)
            ==> #[trigger] leaves_spec(bytes(s), Paged { stored, ..paged })[k] == leaves_spec(bytes(s), paged)[k],
{
    let next = Paged { stored, ..paged };
    let b = bytes(s);
    lemma_fan_values();
    assert(depth_of(paged) == 1 && depth_of(next) == 1);
    lemma_fits_shorter(paged, stored);
    assert forall|q: int, l: nat| in_index(next, q, l)
        implies #[trigger] entry_spec(b, next, q, l) == entry_spec(b, paged, q, l)
            && node_extent(b, next, q, l) == node_extent(b, paged, q, l) && in_index(paged, q, l) by {
        assert(node_spec(b, next, q, l) == node_spec(b, paged, q, l));
    }
    let (l0, l1) = (leaves_spec(b, paged), leaves_spec(b, next));
    assert forall|k: int| 0 <= k < pages_spec(stored) implies #[trigger] l1[k] == l0[k] by {
        assert(in_index(next, k, 1));
    }
    assert forall|q: int, l: nat| in_index(next, q, l)
        implies held(s).contains(token(#[trigger] node_extent(b, next, q, l))) by {
        assert(node_extent(b, next, q, l) == node_extent(b, paged, q, l) && in_index(paged, q, l));
    }
    assert forall|q1: int, l1: nat, q2: int, l2: nat| in_index(next, q1, l1) && in_index(next, q2, l2)
        && node_id(next, q1, l1) != node_id(next, q2, l2)
        implies token(#[trigger] node_extent(b, next, q1, l1)) != token(#[trigger] node_extent(b, next, q2, l2)) by {
        assert(node_extent(b, next, q1, l1) == node_extent(b, paged, q1, l1) && in_index(paged, q1, l1));
        assert(node_extent(b, next, q2, l2) == node_extent(b, paged, q2, l2) && in_index(paged, q2, l2));
    }
    assert(owned(s, next));
    assert(linked(b, next));
    assert(counts_hold(b, next));
    assert forall|q1: int, l1: nat, q2: int, l2: nat| in_index(next, q1, l1) && in_index(next, q2, l2)
        implies (l1 == l2 && on_path(q1, l1) == on_path(q2, l2))
            || apart(#[trigger] entry_spec(b, next, q1, l1), 8, #[trigger] entry_spec(b, next, q2, l2), 8) by {
        assert(in_index(paged, q1, l1) && in_index(paged, q2, l2));
    }
    assert(well_placed(b, next));
    assert forall|k: int, q: int, l: nat| 0 <= k < l1.len() && (#[trigger] l1[k]).page is Some && in_index(next, q, l)
        implies page_token(l1[k]) != token(#[trigger] node_extent(b, next, q, l)) by {
        assert(l1[k] == l0[k]);
        assert(node_extent(b, next, q, l) == node_extent(b, paged, q, l));
    }
    assert forall|k1: int, k2: int| 0 <= k1 < l1.len() && 0 <= k2 < l1.len() && k1 != k2
        && (#[trigger] l1[k1]).page is Some && (#[trigger] l1[k2]).page is Some
        implies page_token(l1[k1]) != page_token(l1[k2]) by {
        assert(l1[k1] == l0[k1] && l1[k2] == l0[k2]);
    }
    assert(pages_owned(s, next));
}

/// Rewriting data page `p`'s entry, its page kept or dropped, keeps the data pages owned.
pub(crate) proof fn lemma_pages_rewritten<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, paged: Paged, p: int, new: Leaf)
    requires
        0 <= p < pages_of(paged),
        held(s1) == held(s0),
        leaves_spec(bytes(s1), paged) == leaves_spec(bytes(s0), paged).update(p, new),
        forall|q: int, level: nat| in_index(paged, q, level)
            ==> #[trigger] node_extent(bytes(s1), paged, q, level) == node_extent(bytes(s0), paged, q, level),
    ensures
        pages_owned(s0, paged) && (new.page is None || new.page == leaves_spec(bytes(s0), paged)[p].page)
            ==> pages_owned(s1, paged),
{
    let (l0, l1) = (leaves_spec(bytes(s0), paged), leaves_spec(bytes(s1), paged));
    if pages_owned(s0, paged) && (new.page is None || new.page == l0[p].page) {
        assert forall|k: int| 0 <= k < l1.len() && (#[trigger] l1[k]).page is Some implies page_token(l1[k]) == page_token(l0[k])
            && l0[k].page is Some by {}
        assert forall|k: int, q: int, l: nat| 0 <= k < l1.len() && (#[trigger] l1[k]).page is Some && in_index(paged, q, l)
            implies page_token(l1[k]) != token(#[trigger] node_extent(bytes(s1), paged, q, l)) by {
            assert(page_token(l1[k]) == page_token(l0[k]) && l0[k].page is Some);
            assert(node_extent(bytes(s1), paged, q, l) == node_extent(bytes(s0), paged, q, l));
        }
        assert forall|k1: int, k2: int| 0 <= k1 < l1.len() && 0 <= k2 < l1.len() && k1 != k2
            && (#[trigger] l1[k1]).page is Some && (#[trigger] l1[k2]).page is Some
            implies page_token(l1[k1]) != page_token(l1[k2]) by {
            assert(page_token(l1[k1]) == page_token(l0[k1]) && l0[k1].page is Some);
            assert(page_token(l1[k2]) == page_token(l0[k2]) && l0[k2].page is Some);
        }
    }
}

/// `s2` still holds every node of the index `s1` holds, with its bytes.
pub(crate) open spec fn nodes_kept<M: Memory>(s1: &PageStore<M>, s2: &PageStore<M>, paged: Paged) -> bool {
    forall|i: int, l: nat| in_index(paged, i, l) ==> held(s2).contains(token(#[trigger] node_extent(bytes(s1), paged, i, l)))
        && contents(s2, token(node_extent(bytes(s1), paged, i, l))) == contents(s1, token(node_extent(bytes(s1), paged, i, l)))
}

/// A change that keeps the bytes of every node finds each path's nodes where they were.
proof fn lemma_node_kept<M: Memory>(s1: &PageStore<M>, s2: &PageStore<M>, paged: Paged, q: int, level: nat)
    requires
        owned(s1, paged),
        linked(bytes(s1), paged),
        nodes_kept(s1, s2, paged),
        in_index(paged, q, level),
    ensures
        node_spec(bytes(s2), paged, q, level) == node_spec(bytes(s1), paged, q, level),
        entry_in(bytes(s2), entry_spec(bytes(s1), paged, q, level)) == entry_in(bytes(s1), entry_spec(bytes(s1), paged, q, level)),
    decreases depth_of(paged) - level,
{
    let b1 = bytes(s1);
    if level < depth_of(paged) {
        lemma_node_kept(s1, s2, paged, q, level + 1);
    }
    lemma_entry_held(s1, paged, q, level);
    let e = node_extent(b1, paged, q, level);
    assert(in_index(paged, q, level));
    lemma_kept_within(s1, s2, e, entry_spec(b1, paged, q, level), 8);
}

/// A change that keeps every node held, with its bytes, keeps the index: owned, sound if it was,
/// and with the same pages.
pub(crate) proof fn lemma_nodes_kept<M: Memory>(s1: &PageStore<M>, s2: &PageStore<M>, paged: Paged)
    requires
        owned(s1, paged),
        linked(bytes(s1), paged),
        nodes_kept(s1, s2, paged),
    ensures
        owned(s2, paged),
        index_ok(bytes(s1), paged) ==> index_ok(bytes(s2), paged),
        leaves_spec(bytes(s2), paged) == leaves_spec(bytes(s1), paged),
        forall|q: int, level: nat| in_index(paged, q, level)
            ==> #[trigger] node_extent(bytes(s2), paged, q, level) == node_extent(bytes(s1), paged, q, level),
{
    let (b1, b2) = (bytes(s1), bytes(s2));
    assert forall|q: int, level: nat| in_index(paged, q, level) implies #[trigger] entry_spec(b2, paged, q, level)
        == entry_spec(b1, paged, q, level) && entry_in(b2, entry_spec(b2, paged, q, level)) == entry_in(b1, entry_spec(b1, paged, q, level)) by {
        lemma_node_kept(s1, s2, paged, q, level);
    }
    assert forall|q: int, level: nat| in_index(paged, q, level) implies #[trigger] node_extent(b2, paged, q, level)
        == node_extent(b1, paged, q, level) by {
        if level < depth_of(paged) {
            assert(in_index(paged, q, level + 1));
            assert(entry_spec(b2, paged, q, level + 1) == entry_spec(b1, paged, q, level + 1));
        }
    }
    assert(leaves_spec(b2, paged) =~= leaves_spec(b1, paged)) by {
        assert forall|k: int| 0 <= k < pages_of(paged) implies #[trigger] leaf_at(b2, paged, k) == leaf_at(b1, paged, k) by {
            assert(in_index(paged, k, 1));
            assert(entry_spec(b2, paged, k, 1) == entry_spec(b1, paged, k, 1));
        }
    }
    assert forall|i: int, l: nat| in_index(paged, i, l) implies held(s2).contains(token(#[trigger] node_extent(b2, paged, i, l))) by {
        assert(node_extent(b2, paged, i, l) == node_extent(b1, paged, i, l));
    }
    assert forall|i1: int, l1: nat, i2: int, l2: nat| in_index(paged, i1, l1) && in_index(paged, i2, l2)
        && node_id(paged, i1, l1) != node_id(paged, i2, l2)
        implies token(#[trigger] node_extent(b2, paged, i1, l1)) != token(#[trigger] node_extent(b2, paged, i2, l2)) by {
        assert(node_extent(b2, paged, i1, l1) == node_extent(b1, paged, i1, l1));
        assert(node_extent(b2, paged, i2, l2) == node_extent(b1, paged, i2, l2));
    }
    if index_ok(b1, paged) {
        assert forall|i: int, l: nat| in_index(paged, i, l) && l >= 2
            implies (#[trigger] entry_in(b2, entry_spec(b2, paged, i, l))).page is Some by {
            assert(entry_in(b2, entry_spec(b2, paged, i, l)) == entry_in(b1, entry_spec(b1, paged, i, l)));
        }
        assert forall|i1: int, l1: nat, i2: int, l2: nat| in_index(paged, i1, l1) && in_index(paged, i2, l2)
            implies (l1 == l2 && on_path(i1, l1) == on_path(i2, l2))
                || apart(#[trigger] entry_spec(b2, paged, i1, l1), 8, #[trigger] entry_spec(b2, paged, i2, l2), 8) by {
            assert(entry_spec(b2, paged, i1, l1) == entry_spec(b1, paged, i1, l1));
            assert(entry_spec(b2, paged, i2, l2) == entry_spec(b1, paged, i2, l2));
        }
        assert forall|i: int, l: nat| in_index(paged, i, l) && l >= 2
            implies (#[trigger] entry_in(b2, entry_spec(b2, paged, i, l))).tombstones
                == counted(leaves_spec(b2, paged), l, on_path(i, l)) by {
            assert(entry_in(b2, entry_spec(b2, paged, i, l)) == entry_in(b1, entry_spec(b1, paged, i, l)));
        }
    }
}

/// Releasing a data page whose entry was made hollow keeps the index the bucket's own and sound.
pub(crate) proof fn lemma_hollowed<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, s2: &PageStore<M>, paged: Paged, p: int)
    requires
        index_held(s0, paged),
        0 <= p < pages_of(paged),
        leaves_spec(bytes(s0), paged)[p].page is Some,
        index_held(s1, paged),
        held(s1) == held(s0),
        leaves_spec(bytes(s1), paged) == leaves_spec(bytes(s0), paged).update(p, leaves_spec(bytes(s1), paged)[p]),
        leaves_spec(bytes(s1), paged)[p].page is None,
        forall|q: int, level: nat| in_index(paged, q, level)
            ==> #[trigger] node_extent(bytes(s1), paged, q, level) == node_extent(bytes(s0), paged, q, level),
        sound(s2),
        held(s2) == held(s1).remove(page_token(leaves_spec(bytes(s0), paged)[p])),
        keeps_contents(s1, s2, held(s2)),
    ensures
        index_held(s2, paged),
        leaves_spec(bytes(s2), paged) == leaves_spec(bytes(s1), paged),
{
    let (b0, b1) = (bytes(s0), bytes(s1));
    let (l0, l1) = (leaves_spec(b0, paged), leaves_spec(b1, paged));
    let t = page_token(l0[p]);
    assert forall|i: int, l: nat| in_index(paged, i, l) implies held(s2).contains(token(#[trigger] node_extent(b1, paged, i, l)))
        && contents(s2, token(node_extent(b1, paged, i, l))) == contents(s1, token(node_extent(b1, paged, i, l))) by {
        assert(node_extent(b1, paged, i, l) == node_extent(b0, paged, i, l));
        assert(t != token(node_extent(b0, paged, i, l)));
    }
    lemma_nodes_kept(s1, s2, paged);
    let l2 = leaves_spec(bytes(s2), paged);
    assert forall|k: int| 0 <= k < l2.len() && (#[trigger] l2[k]).page is Some implies held(s2).contains(page_token(l2[k])) by {
        assert(k != p);
        assert(l2[k] == l0[k]);
        assert(page_token(l0[k]) != t);
    }
    assert forall|k: int, q: int, l: nat| 0 <= k < l2.len() && (#[trigger] l2[k]).page is Some && in_index(paged, q, l)
        implies page_token(l2[k]) != token(#[trigger] node_extent(bytes(s2), paged, q, l)) by {
        assert(l2[k] == l1[k]);
    }
    assert forall|k1: int, k2: int| 0 <= k1 < l2.len() && 0 <= k2 < l2.len() && k1 != k2
        && (#[trigger] l2[k1]).page is Some && (#[trigger] l2[k2]).page is Some
        implies page_token(l2[k1]) != page_token(l2[k2]) by {
        assert(l2[k1] == l1[k1] && l2[k2] == l1[k2]);
    }
}

} // verus!
