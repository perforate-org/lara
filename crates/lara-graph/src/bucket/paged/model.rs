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
//!
//! The code that makes the nodes leaves a bucket owning its index, sound: `paged::start` and
//! `growth::append_page` prove it. That it stays so between their calls and the writes is
//! assumed of the code in between: it is the writes' precondition, not yet proved of their
//! callers.

use vstd::prelude::*;

use super::holes::{counted, lemma_off_path, on_path};
use super::shape::{
    depth_spec, fits, lemma_fan_values, lemma_in_parent, lemma_top_entries, lemma_top_index,
    pages_spec,
};
use super::{FANOUT, Leaf, leaf_of};
use crate::bucket::descriptor::Paged;
use crate::store::memory::Memory;
use crate::store::page_store::{
    Extent, PageStore, apart, bytes, extent_start, lemma_held_apart, lemma_whole, page_start,
    placed, whole_spec, window, within,
};
use crate::store::txn::{held, sound, token};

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

} // verus!
