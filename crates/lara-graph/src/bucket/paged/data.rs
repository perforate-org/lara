//! A paged bucket's data pages: the slots each stores, and the changes to one slot that keep its
//! index entry describing the page.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). Slot `j` of a page is a hole when its four bytes are zero
//! (`hole_at`); a page's first `len` slots read as `holes::describes` takes them, zero for a hole
//! and one otherwise, a hollow page all holes (`page_words`). The bucket's pages are *described*
//! (`described`) when each data page's entry describes the slots the bucket stores in it.
//! Proved, for a bucket that holds its index (`model::index_held`):
//!
//! - A write inside one data page keeps the index and every other page, and changes that page's
//!   slots just where it writes (`lemma_slot_written`).
//! - Rewriting the entries on one page's path keeps every data page (`lemma_path_keeps_pages`).
//! - [`first_tombstone`] returns the first hole among the slots it searches, or `None` when they
//!   hold none.
//! - [`remove_at`] and [`fill_at`], for a bucket whose pages are described, write one slot (a
//!   tombstone over an edge, or an edge into a hole) and the entry `holes::removed_leaf` or
//!   `holes::filled_leaf` gives, the next hole found by `first_tombstone`; the index stays held
//!   and the pages described (`lemma_slot_changed`, from `holes::lemma_removed` and
//!   `holes::lemma_filled`). `remove_at` changes nothing where no edge is.
//! - [`start_from_run`] makes a two-page bucket from a full run and a page of edges, and
//!   [`append_page_of`] appends a page of edges to a bucket of full pages; [`append_at`] appends
//!   one edge, into the last page while it has room and onto a new page otherwise. Each leaves the
//!   index held and the pages described: `paged::start` and `growth::append_page` keep the pages
//!   they do not write (`growth::keeps_untouched`), and writing the new page's edges from its start
//!   makes its slots the edges written, no hole among them (`lemma_page_written`,
//!   `lemma_new_page_described`).
//! - [`hollow_at`] releases a full data page and leaves its entry hollow, every other page's slots
//!   kept, so the pages stay described (`lemma_hollow_described`, from `holes::lemma_hollow`).
//! - [`merge_at`] writes edges from a page's start and holes after them with the entry
//!   `holes::merged_holes` gives (`lemma_packed_described`, from `holes::lemma_merged`), then
//!   makes the absorbed page hollow; absorbing the last page of a one-level index shortens the
//!   bucket to the absorbing page's end, held and described over its pages
//!   (`model::lemma_shortened`).
//!
//! Trusted, not proved: that `as_chunks` splits bytes into slots in order (`words_of`, checked by
//! Kani: `words_split_in_order`); and of the callers, that the index is held and its pages
//! described where they call the mutators (`model::index_held`, `described`: made by
//! `start_from_run`, `append_page_of` and `append_at` and kept by `remove_at`, `fill_at`,
//! `hollow_at` and `merge_at`, but not proved of the code between), that `fill_at`'s position is
//! a hole, that `hollow_at`'s page holds no live edge and `merge_at`'s edges are the two pages'
//! live ones in order (compaction picks them: `compact::pick`), that `start_from_run`'s
//! run is a whole page the caller holds and its tombstone count the run's holes, and that an
//! edge's bytes are not all zero (checked by Kani for the slot codec:
//! `descriptor::tombstones_are_zero_bytes`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::{Leaf, NO_HOLE, append_page, data_pages, holes, leaf_path, set_leaf, start};
use crate::bucket::descriptor::{PAGE_SLOTS, Paged};
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{Extent, PageId, PageStore, Pages};
use crate::store::units::ByteOffset;
#[cfg(verus_keep_ghost)]
use {
    super::FANOUT,
    super::encodes,
    super::growth::{keeps_untouched, lemma_same_q, new_leaf, untouched},
    super::holes::{
        describes, filled_spec, first_hole_after, holes as holes_of, is_hole, lemma_appended,
        lemma_filled, lemma_holes_bound, lemma_holes_update, lemma_hollow, lemma_merged,
        lemma_removed, merged_spec, needs_next_spec, removed_spec,
    },
    super::model::{
        depth_of, entry_spec, in_index, index_held, keeps_path, leaves_spec, lemma_entry_held,
        lemma_hollowed, lemma_nodes_kept, lemma_pages_rewritten, lemma_shortened, node_extent,
        nodes_kept, off_path, owned, page_token, pages_of,
    },
    super::shape::{MAX_PAGES, pages_spec},
    crate::store::page_store::{
        apart, bytes, extent_start, lemma_held_apart, lemma_held_page, lemma_held_whole,
        lemma_kept_within, lemma_page_start_bound, lemma_whole, lemma_write, lemma_write_apart,
        page_start, placed, whole_spec, window, within, written,
    },
    crate::store::txn::{contents, held, sound, token},
};

#[cfg(verus_keep_ghost)]
verus! {

/// Slot `j` of page `p` holds a hole in `b`: its four bytes are zero.
pub(crate) open spec fn hole_at(b: spec_fn(int) -> u8, p: PageId, j: int) -> bool {
    let at = page_start(p) + 4 * j;
    &&& b(at) == 0
    &&& b(at + 1) == 0
    &&& b(at + 2) == 0
    &&& b(at + 3) == 0
}

/// The first `len` slots of `leaf`'s page as `describes` reads them: zero for a hole, one for an
/// edge; a hollow page all holes.
pub(crate) open spec fn page_words(b: spec_fn(int) -> u8, leaf: Leaf, len: nat) -> Seq<u32> {
    Seq::new(len, |j: int| if leaf.page is Some && !hole_at(b, leaf.page->Some_0, j) { 1u32 } else { 0u32 })
}

/// The slots a bucket of `stored` slots stores in data page `k`.
pub(crate) open spec fn slots_of(stored: int, k: int) -> nat {
    let rest = stored - k * PAGE_SLOTS;
    if rest >= PAGE_SLOTS {
        PAGE_SLOTS as nat
    } else if rest <= 0 {
        0
    } else {
        rest as nat
    }
}

/// Each data page's entry describes the slots the bucket stores in it.
pub(crate) open spec fn described(b: spec_fn(int) -> u8, paged: Paged) -> bool {
    let leaves = leaves_spec(b, paged);
    forall|k: int| 0 <= k < leaves.len()
        ==> describes(#[trigger] leaves[k], page_words(b, leaves[k], slots_of(paged.stored as int, k)))
}

/// Bytes that keep page `p`'s whole window keep its slots.
proof fn lemma_page_kept(b0: spec_fn(int) -> u8, b1: spec_fn(int) -> u8, leaf: Leaf)
    requires
        leaf.page is Some ==> window(b1, page_start(leaf.page->Some_0), 4096) == window(b0, page_start(leaf.page->Some_0), 4096),
    ensures
        forall|len: nat| len <= PAGE_SLOTS ==> #[trigger] page_words(b1, leaf, len) == page_words(b0, leaf, len),
{
    assert forall|len: nat| len <= PAGE_SLOTS implies #[trigger] page_words(b1, leaf, len) == page_words(b0, leaf, len) by {
        if let Some(p) = leaf.page {
            let w0 = window(b0, page_start(p), 4096);
            let w1 = window(b1, page_start(p), 4096);
            assert forall|j: int| 0 <= j < len implies hole_at(b1, p, j) == hole_at(b0, p, j) by {
                assert(w1[4 * j] == w0[4 * j]);
                assert(w1[4 * j + 1] == w0[4 * j + 1]);
                assert(w1[4 * j + 2] == w0[4 * j + 2]);
                assert(w1[4 * j + 3] == w0[4 * j + 3]);
            }
        }
        assert(page_words(b1, leaf, len) =~= page_words(b0, leaf, len));
    }
}

/// A held data page lies apart from every node of the index and every other data page.
proof fn lemma_page_apart<M: Memory>(s: &PageStore<M>, paged: Paged, k: int)
    requires
        index_held(s, paged),
        0 <= k < pages_of(paged),
        leaves_spec(bytes(s), paged)[k].page is Some,
    ensures
        forall|q: int, l: nat| in_index(paged, q, l) ==> apart(
            extent_start(#[trigger] node_extent(bytes(s), paged, q, l)),
            node_extent(bytes(s), paged, q, l).spec_len() as int,
            page_start(leaves_spec(bytes(s), paged)[k].page->Some_0),
            4096,
        ),
        forall|i: int| 0 <= i < pages_of(paged) && i != k && (#[trigger] leaves_spec(bytes(s), paged)[i]).page is Some
            ==> apart(page_start(leaves_spec(bytes(s), paged)[i].page->Some_0), 4096, page_start(leaves_spec(bytes(s), paged)[k].page->Some_0), 4096),
{
    let b = bytes(s);
    let leaves = leaves_spec(b, paged);
    let p = leaves[k].page->Some_0;
    let e = whole_spec(p);
    lemma_whole(p);
    assert(held(s).contains(page_token(leaves[k])));
    assert forall|q: int, l: nat| in_index(paged, q, l) implies {
        let n = #[trigger] node_extent(b, paged, q, l);
        apart(extent_start(n), n.spec_len() as int, page_start(p), 4096)
    } by {
        let n = node_extent(b, paged, q, l);
        lemma_entry_held(s, paged, q, l);
        assert(page_token(leaves[k]) != token(n));
        lemma_held_apart(s, n, e);
    }
    assert forall|i: int| 0 <= i < leaves.len() && i != k && (#[trigger] leaves[i]).page is Some
        implies apart(page_start(leaves[i].page->Some_0), 4096, page_start(p), 4096) by {
        let pi = leaves[i].page->Some_0;
        lemma_whole(pi);
        assert(held(s).contains(page_token(leaves[i])));
        assert(page_token(leaves[i]) != page_token(leaves[k]));
        lemma_held_apart(s, whole_spec(pi), e);
    }
}

/// A write of `data` at slot `slot` of data page `k` keeps the index held and every other page's
/// slots, and sets that slot: a hole when `data` is all zero.
pub(crate) proof fn lemma_slot_written<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, paged: Paged, k: int, slot: int, data: Seq<u8>)
    requires
        index_held(s0, paged),
        0 <= k < pages_of(paged),
        leaves_spec(bytes(s0), paged)[k].page is Some,
        0 <= slot < PAGE_SLOTS,
        data.len() == 4,
        sound(s1),
        held(s1) == held(s0),
        bytes(s1) == written(bytes(s0), page_start(leaves_spec(bytes(s0), paged)[k].page->Some_0) + 4 * slot, data),
    ensures
        index_held(s1, paged),
        leaves_spec(bytes(s1), paged) == leaves_spec(bytes(s0), paged),
        forall|i: int, len: nat| 0 <= i < pages_of(paged) && i != k && len <= PAGE_SLOTS
            ==> #[trigger] page_words(bytes(s1), leaves_spec(bytes(s0), paged)[i], len)
                == page_words(bytes(s0), leaves_spec(bytes(s0), paged)[i], len),
        forall|len: nat| slot < len <= PAGE_SLOTS ==> #[trigger] page_words(bytes(s1), leaves_spec(bytes(s0), paged)[k], len)
            == page_words(bytes(s0), leaves_spec(bytes(s0), paged)[k], len)
                .update(slot, word_of(data)),
{
    let b0 = bytes(s0);
    let b1 = bytes(s1);
    let leaves = leaves_spec(b0, paged);
    let p = leaves[k].page->Some_0;
    let at = page_start(p) + 4 * slot;
    lemma_page_apart(s0, paged, k);
    assert forall|i: int, l: nat| in_index(paged, i, l) implies held(s1).contains(token(#[trigger] node_extent(b0, paged, i, l)))
        && contents(s1, token(node_extent(b0, paged, i, l))) == contents(s0, token(node_extent(b0, paged, i, l))) by {
        let n = node_extent(b0, paged, i, l);
        lemma_entry_held(s0, paged, i, l);
        assert(apart(extent_start(n), n.spec_len() as int, page_start(p), 4096));
        lemma_write_apart(s0, s1, n, at, data);
    }
    lemma_nodes_kept(s0, s1, paged);
    assert(leaves.update(k, leaves[k]) =~= leaves);
    lemma_pages_rewritten(s0, s1, paged, k, leaves[k]);
    assert forall|i: int, len: nat| 0 <= i < pages_of(paged) && i != k && len <= PAGE_SLOTS
        implies #[trigger] page_words(b1, leaves[i], len) == page_words(b0, leaves[i], len) by {
        if let Some(pi) = leaves[i].page {
            assert(window(b1, page_start(pi), 4096) =~= window(b0, page_start(pi), 4096));
        }
        lemma_page_kept(b0, b1, leaves[i]);
    }
    let x = word_of(data);
    assert forall|len: nat| slot < len <= PAGE_SLOTS implies #[trigger] page_words(b1, leaves[k], len)
        == page_words(b0, leaves[k], len).update(slot, x) by {
        assert forall|j: int| 0 <= j < len && j != slot implies hole_at(b1, p, j) == hole_at(b0, p, j) by {
            assert(j < slot || j > slot);
        }
        assert(page_words(b1, leaves[k], len) =~= page_words(b0, leaves[k], len).update(slot, x));
    }
}

/// The word `data` stores: zero for a hole, one for an edge.
pub(crate) open spec fn word_of(data: Seq<u8>) -> u32 {
    if data[0] == 0 && data[1] == 0 && data[2] == 0 && data[3] == 0 { 0u32 } else { 1u32 }
}

/// Position `at` below `stored` is a slot of a data page the bucket has, among those it stores
/// there.
proof fn lemma_position(stored: u32, at: u32)
    requires
        at < stored,
    ensures
        at / PAGE_SLOTS < pages_spec(stored),
        at % PAGE_SLOTS < slots_of(stored as int, (at / PAGE_SLOTS) as int),
{
    let n = PAGE_SLOTS as int;
    let a = at as int;
    let t = stored as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t, n);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(a, t, n);
    let (q, r) = (a / n, a % n);
    assert(0 <= r < n);
    if t % n == 0 && q == t / n {
        assert(false) by (nonlinear_arith)
            requires
                a == n * q + r,
                t == n * (t / n) + t % n,
                t % n == 0,
                q == t / n,
                a < t,
                r >= 0,
        ;
    }
    assert(t - q * n > r) by (nonlinear_arith)
        requires
            a == n * q + r,
            a < t,
    ;
}

/// The data page count of `x` slots is the one `r` whose pages hold them, the last not empty.
proof fn lemma_pages_are(x: u32, r: int)
    requires
        x >= 1,
        r * PAGE_SLOTS >= x,
        (r - 1) * PAGE_SLOTS < x,
    ensures
        pages_spec(x) == r,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, PAGE_SLOTS as int);
}

/// Appending after `stored` slots: into the last page while it has room, else into a new one,
/// the slots each earlier page stores unchanged.
proof fn lemma_append_shape(stored: u32, last: u32)
    requires
        1 <= stored < u32::MAX,
        last == pages_spec(stored) - 1,
        pages_spec(stored) * PAGE_SLOTS >= stored,
        (pages_spec(stored) - 1) * PAGE_SLOTS < stored,
    ensures
        ({
            let in_last = stored - last * PAGE_SLOTS;
            let next = (stored + 1) as u32;
            &&& 0 < in_last <= PAGE_SLOTS
            &&& in_last == slots_of(stored as int, last as int)
            &&& forall|k: int| 0 <= k < last ==> slots_of(next as int, k) == PAGE_SLOTS && #[trigger] slots_of(stored as int, k) == PAGE_SLOTS
            &&& in_last < PAGE_SLOTS ==> pages_spec(next) == pages_spec(stored) && slots_of(next as int, last as int) == in_last + 1
            &&& in_last == PAGE_SLOTS ==> {
                &&& pages_spec(next) == pages_spec(stored) + 1
                &&& pages_spec(stored) < MAX_PAGES
                &&& slots_of(next as int, last + 1) == 1
                &&& slots_of(next as int, last as int) == PAGE_SLOTS
            }
        }),
{
    let in_last = stored - last * PAGE_SLOTS;
    let next = (stored + 1) as u32;
    if in_last < PAGE_SLOTS {
        lemma_pages_are(next, pages_spec(stored) as int);
    } else {
        lemma_pages_are(next, pages_spec(stored) + 1);
    }
}

/// A page whose words have no hole counted has none.
proof fn lemma_no_hole(w: Seq<u32>)
    requires
        holes_of(w) == 0,
    ensures
        forall|j: int| 0 <= j < w.len() ==> #[trigger] w[j] != 0,
{
    assert forall|j: int| 0 <= j < w.len() implies #[trigger] w[j] != 0 by {
        if w[j] == 0 {
            lemma_holes_update(w, j, 1);
        }
    }
}

/// An untouched data page keeps its slots.
proof fn lemma_untouched_page<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, paged: Paged, leaf: Leaf)
    requires
        leaf.page is Some ==> untouched(s0, paged, whole_spec(leaf.page->Some_0))
            && contents(s1, token(whole_spec(leaf.page->Some_0))) == contents(s0, token(whole_spec(leaf.page->Some_0))),
    ensures
        forall|len: nat| len <= PAGE_SLOTS ==> #[trigger] page_words(bytes(s1), leaf, len) == page_words(bytes(s0), leaf, len),
{
    if let Some(p) = leaf.page {
        lemma_whole(p);
        lemma_kept_within(s0, s1, whole_spec(p), page_start(p), 4096);
    }
    lemma_page_kept(bytes(s0), bytes(s1), leaf);
}

/// `data` is whole slots, each an edge.
pub(crate) open spec fn all_edges(data: Seq<u8>) -> bool {
    &&& data.len() % 4 == 0
    &&& forall|j: int| 0 <= j < data.len() / 4 ==> #[trigger] word_of(data.subrange(4 * j, 4 * j + 4)) == 1u32
}

/// Writing `data` from slot `from` of data page `k` keeps the index held and every other page's
/// slots, makes the page's slots from `from` the ones `data` holds and keeps the others.
pub(crate) proof fn lemma_page_written<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, paged: Paged, k: int, from: int, data: Seq<u8>)
    requires
        index_held(s0, paged),
        0 <= k < pages_of(paged),
        leaves_spec(bytes(s0), paged)[k].page is Some,
        0 <= from,
        4 * from + data.len() <= 4096,
        sound(s1),
        held(s1) == held(s0),
        bytes(s1) == written(bytes(s0), page_start(leaves_spec(bytes(s0), paged)[k].page->Some_0) + 4 * from, data),
    ensures
        index_held(s1, paged),
        leaves_spec(bytes(s1), paged) == leaves_spec(bytes(s0), paged),
        forall|i: int, len: nat| 0 <= i < pages_of(paged) && i != k && len <= PAGE_SLOTS
            ==> #[trigger] page_words(bytes(s1), leaves_spec(bytes(s0), paged)[i], len)
                == page_words(bytes(s0), leaves_spec(bytes(s0), paged)[i], len),
        forall|j: int| from <= j < from + data.len() / 4 ==> (#[trigger] hole_at(bytes(s1), leaves_spec(bytes(s0), paged)[k].page->Some_0, j)
            <==> word_of(data.subrange(4 * (j - from), 4 * (j - from) + 4)) == 0u32),
        forall|j: int| 0 <= j < from || from + data.len() / 4 <= j && 4 * from + data.len() <= 4 * j
            ==> #[trigger] hole_at(bytes(s1), leaves_spec(bytes(s0), paged)[k].page->Some_0, j)
                == hole_at(bytes(s0), leaves_spec(bytes(s0), paged)[k].page->Some_0, j),
{
    let b0 = bytes(s0);
    let b1 = bytes(s1);
    let leaves = leaves_spec(b0, paged);
    let p = leaves[k].page->Some_0;
    let at = page_start(p) + 4 * from;
    lemma_page_apart(s0, paged, k);
    assert forall|i: int, l: nat| in_index(paged, i, l) implies held(s1).contains(token(#[trigger] node_extent(b0, paged, i, l)))
        && contents(s1, token(node_extent(b0, paged, i, l))) == contents(s0, token(node_extent(b0, paged, i, l))) by {
        let n = node_extent(b0, paged, i, l);
        lemma_entry_held(s0, paged, i, l);
        assert(apart(extent_start(n), n.spec_len() as int, page_start(p), 4096));
        lemma_write_apart(s0, s1, n, at, data);
    }
    lemma_nodes_kept(s0, s1, paged);
    assert(leaves.update(k, leaves[k]) =~= leaves);
    lemma_pages_rewritten(s0, s1, paged, k, leaves[k]);
    assert forall|i: int, len: nat| 0 <= i < pages_of(paged) && i != k && len <= PAGE_SLOTS
        implies #[trigger] page_words(b1, leaves[i], len) == page_words(b0, leaves[i], len) by {
        if let Some(pi) = leaves[i].page {
            assert(window(b1, page_start(pi), 4096) =~= window(b0, page_start(pi), 4096));
        }
        lemma_page_kept(b0, b1, leaves[i]);
    }
    assert forall|j: int| from <= j < from + data.len() / 4 implies (#[trigger] hole_at(b1, p, j)
        <==> word_of(data.subrange(4 * (j - from), 4 * (j - from) + 4)) == 0u32) by {
        let i = 4 * (j - from);
        let w = data.subrange(i, i + 4);
        assert(w[0] == data[i] && w[1] == data[i + 1] && w[2] == data[i + 2] && w[3] == data[i + 3]);
    }
}

/// A page whose first `m` slots are edges, its entry with no hole, is described up to `m`.
proof fn lemma_edges_only(leaf: Leaf, w: Seq<u32>)
    requires
        leaf.page is Some,
        leaf.tombstones == 0,
        leaf.first_hole == NO_HOLE,
        w.len() <= PAGE_SLOTS,
        forall|j: int| 0 <= j < w.len() ==> #[trigger] w[j] == 1u32,
    ensures
        describes(leaf, w),
{
    lemma_holes_bound(w);
}

/// Writing `words` as the slots of a new data page `k`, its entry with no hole, leaves every
/// page described for `stored` slots, given the earlier pages were for `before`.
proof fn lemma_new_page_described<M: Memory>(
    s0: &PageStore<M>,
    s1: &PageStore<M>,
    s2: &PageStore<M>,
    p: Paged,
    q: Paged,
    data: PageId,
    words: Seq<u8>,
)
    requires
        described(bytes(s0), p),
        index_held(s0, p),
        keeps_untouched(s0, s0, s1, p),
        index_held(s1, q),
        pages_of(q) == pages_of(p) + 1,
        leaves_spec(bytes(s1), q) == leaves_spec(bytes(s0), p).push(new_leaf(data)),
        forall|k: int| 0 <= k < pages_of(p) ==> slots_of(q.stored as int, k) == #[trigger] slots_of(p.stored as int, k) && slots_of(p.stored as int, k) == PAGE_SLOTS,
        slots_of(q.stored as int, pages_of(p)) == words.len() / 4,
        4 <= words.len() <= 4096 && all_edges(words),
        sound(s2) && held(s2) == held(s1),
        bytes(s2) == written(bytes(s1), page_start(data), words),
    ensures
        index_held(s2, q),
        described(bytes(s2), q),
{
    let n = pages_of(p);
    lemma_whole(data);
    lemma_page_written(s1, s2, q, n, 0, words);
    let b = bytes(s2);
    let leaves = leaves_spec(b, q);
    let old_leaves = leaves_spec(bytes(s0), p);
    assert forall|k: int| 0 <= k < leaves.len()
        implies describes(#[trigger] leaves[k], page_words(b, leaves[k], slots_of(q.stored as int, k))) by {
        if k < n {
            let leaf = old_leaves[k];
            assert(leaves[k] == leaf);
            assert(slots_of(p.stored as int, k) == PAGE_SLOTS);
            if let Some(pk) = leaf.page {
                lemma_whole(pk);
                assert(held(s0).contains(page_token(leaf)));
                assert(untouched(s0, p, whole_spec(pk)));
            }
            lemma_untouched_page(s0, s1, p, leaf);
        } else {
            let w = page_words(b, new_leaf(data), slots_of(q.stored as int, k));
            assert forall|j: int| 0 <= j < w.len() implies #[trigger] w[j] == 1u32 by {
                assert(word_of(words.subrange(4 * j, 4 * j + 4)) == 1u32);
                assert(!hole_at(b, data, j));
            }
            lemma_edges_only(new_leaf(data), w);
        }
    }
}

/// Rewriting data page `number`'s entry to `new`, its page kept, and then writing `data` at
/// `slot` of it keeps the index held and its pages described, given that `new` describes the
/// slots after the write.
pub(crate) proof fn lemma_slot_changed<M: Memory>(
    s0: &PageStore<M>,
    s1: &PageStore<M>,
    s2: &PageStore<M>,
    paged: Paged,
    number: int,
    slot: int,
    new: Leaf,
    data: Seq<u8>,
)
    requires
        index_held(s0, paged) && described(bytes(s0), paged),
        0 <= number < pages_of(paged),
        0 <= slot < slots_of(paged.stored as int, number),
        leaves_spec(bytes(s0), paged)[number].page is Some,
        new.page == leaves_spec(bytes(s0), paged)[number].page,
        index_held(s1, paged) && held(s1) == held(s0),
        leaves_spec(bytes(s1), paged) == leaves_spec(bytes(s0), paged).update(number, new),
        keeps_path(bytes(s0), bytes(s1), paged, number),
        data.len() == 4 && sound(s2) && held(s2) == held(s1),
        bytes(s2) == written(bytes(s1), page_start(new.page->Some_0) + 4 * slot, data),
        describes(new, page_words(bytes(s0), new, slots_of(paged.stored as int, number)).update(slot, word_of(data))),
    ensures
        index_held(s2, paged),
        described(bytes(s2), paged),
        leaves_spec(bytes(s2), paged) == leaves_spec(bytes(s1), paged),
{
    let b0 = bytes(s0);
    let b1 = bytes(s1);
    let b2 = bytes(s2);
    let l0 = leaves_spec(b0, paged);
    let l1 = leaves_spec(b1, paged);
    lemma_path_keeps_pages(s0, b1, paged, number);
    lemma_slot_written(s1, s2, paged, number, slot, data);
    let l2 = leaves_spec(b2, paged);
    assert forall|k: int| 0 <= k < l2.len()
        implies describes(#[trigger] l2[k], page_words(b2, l2[k], slots_of(paged.stored as int, k))) by {
        let len = slots_of(paged.stored as int, k);
        assert(page_words(b1, l0[k], len) == page_words(b0, l0[k], len));
        if k == number {
            assert(page_words(b1, new, len) =~= page_words(b1, l0[k], len));
            assert(page_words(b0, new, len) =~= page_words(b0, l0[k], len));
        } else {
            assert(l2[k] == l0[k]);
        }
    }
}

/// Rewriting the entries on data page `number`'s path keeps every data page's slots.
pub(crate) proof fn lemma_path_keeps_pages<M: Memory>(s0: &PageStore<M>, b1: spec_fn(int) -> u8, paged: Paged, number: int)
    requires
        index_held(s0, paged),
        0 <= number < pages_of(paged),
        keeps_path(bytes(s0), b1, paged, number),
    ensures
        forall|i: int, len: nat| 0 <= i < pages_of(paged) && len <= PAGE_SLOTS
            ==> #[trigger] page_words(b1, leaves_spec(bytes(s0), paged)[i], len)
                == page_words(bytes(s0), leaves_spec(bytes(s0), paged)[i], len),
{
    let b0 = bytes(s0);
    let leaves = leaves_spec(b0, paged);
    assert forall|i: int, len: nat| 0 <= i < pages_of(paged) && len <= PAGE_SLOTS
        implies #[trigger] page_words(b1, leaves[i], len) == page_words(b0, leaves[i], len) by {
        if let Some(p) = leaves[i].page {
            lemma_page_apart(s0, paged, i);
            assert forall|l: nat| 1 <= l <= depth_of(paged)
                implies apart(#[trigger] entry_spec(b0, paged, number, l), 8, page_start(p), 4096 as int) by {
                assert(in_index(paged, number, l));
                lemma_entry_held(s0, paged, number, l);
                let n = node_extent(b0, paged, number, l);
                assert(apart(extent_start(n), n.spec_len() as int, page_start(p), 4096));
            }
            assert(off_path(b0, paged, number, page_start(p), 4096));
        }
        lemma_page_kept(b0, b1, leaves[i]);
    }
}

/// The entry of a released data page: no page, every slot a hole.
pub(crate) open spec fn hollow_leaf() -> Leaf {
    Leaf { page: None, tombstones: PAGE_SLOTS as u16, first_hole: 0 }
}

/// Making full data page `number` hollow, every other page's slots kept, keeps the pages
/// described.
proof fn lemma_hollow_described(b0: spec_fn(int) -> u8, b1: spec_fn(int) -> u8, paged: Paged, number: int)
    requires
        described(b0, paged),
        0 <= number < pages_of(paged),
        slots_of(paged.stored as int, number) == PAGE_SLOTS,
        leaves_spec(b1, paged) == leaves_spec(b0, paged).update(number, hollow_leaf()),
        forall|k: int, len: nat| 0 <= k < pages_of(paged) && k != number && len <= PAGE_SLOTS
            ==> #[trigger] page_words(b1, leaves_spec(b0, paged)[k], len) == page_words(b0, leaves_spec(b0, paged)[k], len),
    ensures
        described(b1, paged),
{
    let (l0, l1) = (leaves_spec(b0, paged), leaves_spec(b1, paged));
    assert forall|k: int| 0 <= k < l1.len()
        implies describes(#[trigger] l1[k], page_words(b1, l1[k], slots_of(paged.stored as int, k))) by {
        let len = slots_of(paged.stored as int, k);
        if k == number {
            lemma_hollow();
            assert(page_words(b1, hollow_leaf(), len) =~= Seq::new(PAGE_SLOTS as nat, |j: int| 0u32));
        } else {
            assert(l1[k] == l0[k]);
            lemma_slots_bound(paged.stored as int, k);
        }
    }
}

/// A page stores no more than its slots.
proof fn lemma_slots_bound(stored: int, k: int)
    ensures
        slots_of(stored, k) <= PAGE_SLOTS,
{
}

/// The last data page of a bucket of `stored` slots holds its last slot; every page before it is
/// full.
proof fn lemma_last_page(stored: u32)
    requires
        stored > 0,
    ensures
        (stored - 1) as int / PAGE_SLOTS as int == pages_spec(stored) - 1,
        forall|k: int| 0 <= k < pages_spec(stored) - 1 ==> #[trigger] slots_of(stored as int, k) == PAGE_SLOTS,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(stored as int, PAGE_SLOTS as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod((stored - 1) as int, PAGE_SLOTS as int);
    let n = pages_spec(stored) as int;
    assert((n - 1) * PAGE_SLOTS < stored <= n * PAGE_SLOTS);
    assert forall|k: int| 0 <= k < n - 1 implies #[trigger] slots_of(stored as int, k) == PAGE_SLOTS by {
        assert(k * PAGE_SLOTS + PAGE_SLOTS <= (n - 1) * PAGE_SLOTS) by (nonlinear_arith)
            requires k + 1 <= n - 1, PAGE_SLOTS == 1024;
    }
}

/// Rewriting full data page `first`'s entry to `new`, then writing `live` whole slots of edges
/// from its start and holes after them, keeps the index held and its pages described, given that
/// `new` counts the holes so.
proof fn lemma_packed_described<M: Memory>(
    s0: &PageStore<M>,
    s1: &PageStore<M>,
    s2: &PageStore<M>,
    s3: &PageStore<M>,
    paged: Paged,
    first: int,
    new: Leaf,
    words: Seq<u8>,
    tail: Seq<u8>,
)
    requires
        index_held(s0, paged) && described(bytes(s0), paged),
        0 <= first < pages_of(paged),
        slots_of(paged.stored as int, first) == PAGE_SLOTS,
        leaves_spec(bytes(s0), paged)[first].page is Some,
        new.page == leaves_spec(bytes(s0), paged)[first].page,
        index_held(s1, paged) && held(s1) == held(s0),
        leaves_spec(bytes(s1), paged) == leaves_spec(bytes(s0), paged).update(first, new),
        keeps_path(bytes(s0), bytes(s1), paged, first),
        words.len() <= 4096 && all_edges(words),
        (new.tombstones, new.first_hole) == merged_spec((words.len() / 4) as u16),
        tail.len() == 4096 - words.len(),
        forall|i: int| 0 <= i < tail.len() ==> #[trigger] tail[i] == 0u8,
        sound(s2) && held(s2) == held(s1),
        bytes(s2) == written(bytes(s1), page_start(new.page->Some_0), words),
        sound(s3) && held(s3) == held(s2),
        bytes(s3) == written(bytes(s2), page_start(new.page->Some_0) + 4 * (words.len() / 4), tail),
    ensures
        index_held(s3, paged),
        described(bytes(s3), paged),
        leaves_spec(bytes(s3), paged) == leaves_spec(bytes(s1), paged),
        forall|k: int, len: nat| 0 <= k < pages_of(paged) && k != first && len <= PAGE_SLOTS
            ==> #[trigger] page_words(bytes(s3), leaves_spec(bytes(s0), paged)[k], len)
                == page_words(bytes(s0), leaves_spec(bytes(s0), paged)[k], len),
{
    let (b0, b1, b2, b3) = (bytes(s0), bytes(s1), bytes(s2), bytes(s3));
    let l0 = leaves_spec(b0, paged);
    let live = words.len() / 4;
    let p = new.page->Some_0;
    lemma_path_keeps_pages(s0, b1, paged, first);
    lemma_page_written(s1, s2, paged, first, 0, words);
    lemma_page_written(s2, s3, paged, first, live as int, tail);
    let ones = Seq::new(live, |j: int| 1u32);
    let w = page_words(b3, new, PAGE_SLOTS as nat);
    assert forall|j: int| 0 <= j < PAGE_SLOTS implies #[trigger] w[j] == (ones + Seq::new((PAGE_SLOTS - live) as nat, |i: int| 0u32))[j] by {
        if j < live {
            assert(word_of(words.subrange(4 * j, 4 * j + 4)) == 1u32);
            assert(hole_at(b3, p, j) == hole_at(b2, p, j));
        } else {
            let i = 4 * (j - live);
            assert(tail.subrange(i, i + 4)[0] == tail[i]);
            assert(tail.subrange(i, i + 4)[1] == tail[i + 1]);
            assert(tail.subrange(i, i + 4)[2] == tail[i + 2]);
            assert(tail.subrange(i, i + 4)[3] == tail[i + 3]);
        }
    }
    assert(w =~= ones + Seq::new((PAGE_SLOTS - live) as nat, |i: int| 0u32));
    lemma_merged(new, ones);
    let l3 = leaves_spec(b3, paged);
    assert forall|k: int, len: nat| 0 <= k < pages_of(paged) && k != first && len <= PAGE_SLOTS
        implies #[trigger] page_words(b3, l0[k], len) == page_words(b0, l0[k], len) by {
        assert(leaves_spec(b2, paged)[k] == l0[k]);
        assert(page_words(b3, l0[k], len) == page_words(b2, l0[k], len));
        assert(page_words(b2, l0[k], len) == page_words(b1, l0[k], len));
        assert(page_words(b1, l0[k], len) == page_words(b0, l0[k], len));
    }
    assert forall|k: int| 0 <= k < l3.len()
        implies describes(#[trigger] l3[k], page_words(b3, l3[k], slots_of(paged.stored as int, k))) by {
        if k != first {
            assert(l3[k] == l0[k]);
            lemma_slots_bound(paged.stored as int, k);
        }
    }
}

} // verus!

/// Slots read at a time while looking for a hole: a short first window, as the next hole is
/// usually near, then longer ones.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FIRST_WINDOW: u32 = 32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const NEXT_WINDOW: u32 = 256;

/// Where slot `slot` of page `page` starts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        slot <= PAGE_SLOTS,
    ensures
        r.spec_get() == page_start(page) + 4 * slot,
))]
fn slot_at(page: PageId, slot: u32) -> ByteOffset {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_page_start_bound(page);
    }
    ByteOffset::new(page.offset().get() + u64::from(slot) * 4)
}

/// Bytes of `slots` slots.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        slots <= PAGE_SLOTS,
    ensures
        r == slots * 4,
))]
fn bytes_of(slots: u32) -> usize {
    usize::try_from(slots * 4).unwrap_or(usize::MAX)
}

/// `bytes` as stored slots, four bytes each. Trusted: `as_chunks` splits in order.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@.len() == bytes@.len() / 4,
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@ == bytes@.subrange(4 * i, 4 * i + 4),
))]
fn words_of(bytes: &[u8]) -> &[[u8; 4]] {
    bytes.as_chunks::<4>().0
}

/// The first hole among slots `start..end` of `page`, read a window at a time and compared as
/// raw slot bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        end <= PAGE_SLOTS,
    ensures
        match r {
            Some(i) => start <= i < end && hole_at(view.spec_bytes(), page, i as int)
                && forall|j: int| start <= j < i ==> !#[trigger] hole_at(view.spec_bytes(), page, j),
            None => forall|j: int| start <= j < end ==> !#[trigger] hole_at(view.spec_bytes(), page, j),
        },
))]
pub(crate) fn first_tombstone<M: Memory>(
    view: &Pages<'_, M>,
    page: PageId,
    start: u32,
    end: u32,
) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b = view.spec_bytes();
    }
    let mut low = start;
    let mut window = FIRST_WINDOW;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            end <= PAGE_SLOTS && start <= low && 1 <= window <= NEXT_WINDOW,
            b == view.spec_bytes(),
            forall|j: int| start <= j < low ==> !#[trigger] hole_at(b, page, j),
        decreases
            end - low,
    ))]
    while low < end {
        let high = if low + window < end {
            low + window
        } else {
            end
        };
        window = NEXT_WINDOW;
        let bytes = view.read(slot_at(page, low), bytes_of(high - low));
        let words = words_of(&bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < words@.len() implies is_hole(#[trigger] words@[i]) == hole_at(b, page, low + i) by {
                assert(words@[i]@ == bytes@.subrange(4 * i, 4 * i + 4));
                assert(words@[i]@[0] == bytes@[4 * i]);
                assert(words@[i]@[1] == bytes@[4 * i + 1]);
                assert(words@[i]@[2] == bytes@[4 * i + 2]);
                assert(words@[i]@[3] == bytes@[4 * i + 3]);
            }
        }
        if let Some(i) = holes::first_hole_in(words) {
            let Ok(at) = u32::try_from(i) else {
                corrupt("slot index")
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| start <= j < low + at implies !#[trigger] hole_at(b, page, j) by {
                    if j >= low {
                        assert(!is_hole(words@[j - low]));
                    }
                }
            }
            return Some(low + at);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| start <= j < high implies !#[trigger] hole_at(b, page, j) by {
                if j >= low {
                    assert(!is_hole(words@[j - low]));
                }
            }
        }
        low = high;
    }
    None
}

/// Whether stored slot bytes are a hole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == is_hole(word),
))]
fn is_tombstone(word: [u8; 4]) -> bool {
    word[0] == 0 && word[1] == 0 && word[2] == 0 && word[3] == 0
}

/// The slots the bucket stores in data page `number`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        (number as int) < pages_of(*paged),
    ensures
        r == slots_of(paged.stored as int, number as int),
))]
fn stored_in(paged: &Paged, number: u32) -> u32 {
    let rest = paged.stored - number * PAGE_SLOTS;
    if rest < PAGE_SLOTS { rest } else { PAGE_SLOTS }
}

/// Removes the edge at position `at`: writes a tombstone over it and records the hole in its
/// page's entry. Returns the edge's stored bytes, or `None` (changing nothing) when no edge is
/// there.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        index_held(old(store), *paged),
        described(bytes(old(store)), *paged),
        at < paged.stored,
    ensures
        index_held(final(store), *paged),
        described(bytes(final(store)), *paged),
        held(final(store)) == held(old(store)),
        r matches Some(word) ==> !is_hole(word),
        r is None ==> *final(store) == *old(store),
))]
pub(crate) fn remove_at<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    at: u32,
) -> Option<[u8; 4]> {
    let (number, slot) = (at / PAGE_SLOTS, at % PAGE_SLOTS);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_position(paged.stored, at);
    }
    let (path, leaf) = leaf_path(&store.pages(), paged, number);
    let page = leaf.page?;
    let place = slot_at(page, slot);
    let word: [u8; 4] = store.pages().read_array(place);
    if is_tombstone(word) {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost len = slots_of(paged.stored as int, number as int);
        let ghost w = page_words(bytes(&s0), leaf, len);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(w[slot as int] == 1u32);
        assert(leaves_spec(bytes(&s0), *paged)[number as int] == leaf);
        lemma_removed(leaf, w, slot as int);
    }
    let Some(new) = holes::removed_leaf(leaf, narrow(slot)) else {
        corrupt("tombstone count")
    };
    set_leaf(store, paged, number, &path, (leaf, new));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    let tombstone = [0u8; 4];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_whole(page);
        assert(leaves_spec(bytes(store), *paged)[number as int] == new);
        assert(held(store).contains(page_token(new)));
        assert(within(whole_spec(page), place.spec_get() as int, 4));
        lemma_write(bytes(store), place.spec_get() as int, tombstone@);
    }
    store.write(place, tombstone.as_slice());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(word_of(tombstone@) == 0u32);
        assert(page_words(bytes(&s0), new, len) =~= w);
        lemma_slot_changed(&s0, &s1, store, *paged, number as int, slot as int, new, tombstone@);
    }
    Some(word)
}

/// Writes edge `word` into the hole at position `at` and records it in its page's entry, the
/// page's next hole found where the entry needs it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        index_held(old(store), *paged),
        described(bytes(old(store)), *paged),
        at < paged.stored,
        !is_hole(word),
        leaves_spec(bytes(old(store)), *paged)[(at / PAGE_SLOTS) as int].page matches Some(p)
            && hole_at(bytes(old(store)), p, (at % PAGE_SLOTS) as int),
    ensures
        index_held(final(store), *paged),
        described(bytes(final(store)), *paged),
        held(final(store)) == held(old(store)),
))]
pub(crate) fn fill_at<M: Memory>(store: &mut PageStore<M>, paged: &Paged, at: u32, word: [u8; 4]) {
    let (number, slot) = (at / PAGE_SLOTS, at % PAGE_SLOTS);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_position(paged.stored, at);
    }
    let (path, leaf) = leaf_path(&store.pages(), paged, number);
    let page = leaf.present();
    let len = stored_in(paged, number);
    let next = if holes::needs_next(leaf, narrow(slot)) {
        match first_tombstone(&store.pages(), page, slot + 1, len) {
            Some(next) => narrow(next),
            None => NO_HOLE,
        }
    } else {
        NO_HOLE
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost w = page_words(bytes(&s0), leaf, len as nat);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(w[slot as int] == 0u32);
        assert(leaves_spec(bytes(&s0), *paged)[number as int] == leaf);
        if needs_next_spec(leaf, slot as u16) {
            assert(first_hole_after(w, slot as int, next as int)) by {
                if next == NO_HOLE {
                    assert forall|j: int| slot < j < w.len() implies #[trigger] w[j] != 0 by {
                        assert(!hole_at(bytes(&s0), page, j));
                    }
                } else {
                    assert forall|j: int| slot < j < next implies #[trigger] w[j] != 0 by {
                        assert(!hole_at(bytes(&s0), page, j));
                    }
                }
            }
        }
        lemma_filled(leaf, w, slot as int, 1u32, next);
    }
    let Some(new) = holes::filled_leaf(leaf, narrow(slot), next) else {
        corrupt("tombstone count")
    };
    set_leaf(store, paged, number, &path, (leaf, new));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    let place = slot_at(page, slot);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_whole(page);
        assert(leaves_spec(bytes(store), *paged)[number as int] == new);
        assert(held(store).contains(page_token(new)));
        assert(within(whole_spec(page), place.spec_get() as int, 4));
    }
    store.write(place, word.as_slice());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(word_of(word@) == 1u32);
        assert(page_words(bytes(&s0), new, len as nat) =~= w);
        lemma_slot_changed(&s0, &s1, store, *paged, number as int, slot as int, new, word@);
    }
}

/// Releases data page `number` and leaves its entry hollow, every other page's slots kept.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        index_held(old(store), *paged),
        (number as int) < pages_of(*paged),
        leaves_spec(bytes(old(store)), *paged)[number as int].page is Some,
    ensures
        index_held(final(store), *paged),
        held(final(store)) == held(old(store)).remove(page_token(leaves_spec(bytes(old(store)), *paged)[number as int])),
        leaves_spec(bytes(final(store)), *paged) == leaves_spec(bytes(old(store)), *paged).update(number as int, hollow_leaf()),
        forall|k: int, len: nat| 0 <= k < pages_of(*paged) && k != number && len <= PAGE_SLOTS
            ==> #[trigger] page_words(bytes(final(store)), leaves_spec(bytes(old(store)), *paged)[k], len)
                == page_words(bytes(old(store)), leaves_spec(bytes(old(store)), *paged)[k], len),
))]
fn hollow_page<M: Memory>(store: &mut PageStore<M>, paged: &Paged, number: u32) {
    let (path, leaf) = leaf_path(&store.pages(), paged, number);
    let new = Leaf {
        page: None,
        tombstones: narrow(PAGE_SLOTS),
        first_hole: 0,
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
    }
    set_leaf(store, paged, number, &path, (leaf, new));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(leaves_spec(bytes(&s0), *paged)[number as int] == leaf);
        lemma_whole(leaf.page->Some_0);
    }
    store.release(Extent::whole(leaf.present()));
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_hollowed(&s0, &s1, store, *paged, number as int);
        lemma_path_keeps_pages(&s0, bytes(&s1), *paged, number as int);
        let l0 = leaves_spec(bytes(&s0), *paged);
        assert forall|k: int, len: nat| 0 <= k < pages_of(*paged) && k != number && len <= PAGE_SLOTS
            implies #[trigger] page_words(bytes(store), l0[k], len) == page_words(bytes(&s0), l0[k], len) by {
            if let Some(pk) = l0[k].page {
                lemma_whole(pk);
                assert(leaves_spec(bytes(store), *paged)[k] == l0[k]);
                assert(held(store).contains(page_token(l0[k])));
                lemma_kept_within(&s1, store, whole_spec(pk), page_start(pk), 4096);
            }
            lemma_page_kept(bytes(&s1), bytes(store), l0[k]);
            assert(page_words(bytes(&s1), l0[k], len) == page_words(bytes(&s0), l0[k], len));
        }
    }
}

/// Releases data page `number`, one the bucket fills, and leaves its entry hollow, so no later
/// position moves: every page stays described.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        index_held(old(store), *paged),
        described(bytes(old(store)), *paged),
        (number as int) < pages_of(*paged),
        leaves_spec(bytes(old(store)), *paged)[number as int].page is Some,
        slots_of(paged.stored as int, number as int) == PAGE_SLOTS,
    ensures
        index_held(final(store), *paged),
        described(bytes(final(store)), *paged),
))]
pub(crate) fn hollow_at<M: Memory>(store: &mut PageStore<M>, paged: &Paged, number: u32) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
    }
    hollow_page(store, paged, number);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_hollow_described(bytes(&s0), bytes(store), *paged, number as int);
    }
}

/// Packs data page `second`'s live edges into data page `first`, both present: writes `words`,
/// whole slots of edges, from `first`'s start and holes after them, then releases `second` and
/// leaves its entry hollow. Absorbing the last page shortens the bucket to `first`'s end, the
/// pages after it past its end. Returns the bucket.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        index_held(old(store), *paged),
        described(bytes(old(store)), *paged),
        first < second,
        (second as int) < pages_of(*paged),
        leaves_spec(bytes(old(store)), *paged)[first as int].page is Some,
        leaves_spec(bytes(old(store)), *paged)[second as int].page is Some,
        second == pages_of(*paged) - 1 ==> 0 < first && pages_of(*paged) <= FANOUT,
        words@.len() <= 4096 && all_edges(words@),
    ensures
        r == (Paged { stored: r.stored, ..*paged }),
        r.stored == if second == pages_of(*paged) - 1 { (first + 1) * PAGE_SLOTS } else { paged.stored as int },
        index_held(final(store), r),
        described(bytes(final(store)), r),
))]
pub(crate) fn merge_at<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    first: u32,
    second: u32,
    words: &[u8],
) -> Paged {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_last_page(paged.stored);
    }
    let (path, leaf) = leaf_path(&store.pages(), paged, first);
    let page = leaf.present();
    let count = slot_count(words);
    let (tombstones, first_hole) = holes::merged_holes(narrow(count));
    let new = Leaf {
        tombstones,
        first_hole,
        ..leaf
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
    }
    set_leaf(store, paged, first, &path, (leaf, new));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(leaves_spec(bytes(&s0), *paged)[first as int] == leaf);
        lemma_whole(page);
        assert(leaves_spec(bytes(store), *paged)[first as int] == new);
        assert(held(store).contains(page_token(new)));
        assert(within(whole_spec(page), page_start(page), words@.len()));
    }
    store.write(page.offset(), words);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s2 = *store;
    }
    let zeros = [0u8; 4096];
    let (tail, _) = zeros.as_slice().split_at(4096 - words.len());
    let after = slot_at(page, count);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(within(whole_spec(page), after.spec_get() as int, tail@.len()));
    }
    store.write(after, tail);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s3 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < tail@.len() implies #[trigger] tail@[i] == 0u8 by {
            assert(tail@[i] == zeros@[i]);
        }
        lemma_packed_described(&s0, &s1, &s2, &s3, *paged, first as int, new, words@, tail@);
    }
    hollow_page(store, paged, second);
    let stored = if second == (paged.stored - 1) / PAGE_SLOTS {
        (first + 1) * PAGE_SLOTS
    } else {
        paged.stored
    };
    let next = Paged { stored, ..*paged };
    #[cfg(verus_keep_ghost)]
    proof! {
        if stored == paged.stored {
            lemma_hollow_described(bytes(&s3), bytes(store), *paged, second as int);
        } else {
            let b = bytes(store);
            lemma_pages_are(stored, first + 1);
            lemma_shortened(store, *paged, stored);
            let l3 = leaves_spec(bytes(&s3), *paged);
            let l = leaves_spec(b, next);
            assert forall|k: int| 0 <= k < l.len()
                implies describes(#[trigger] l[k], page_words(b, l[k], slots_of(stored as int, k))) by {
                assert(l[k] == l3[k]);
                assert(slots_of(stored as int, k) == PAGE_SLOTS);
                assert(slots_of(paged.stored as int, k) == PAGE_SLOTS);
            }
        }
    }
    next
}

/// A slot or count within a page, as a 16-bit entry field.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count <= PAGE_SLOTS,
    ensures
        r == count,
))]
fn narrow(count: u32) -> u16 {
    match u16::try_from(count) {
        Ok(narrow) => narrow,
        Err(_) => corrupt("page slot"),
    }
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// `words_of` splits bytes into slots in order: what it is trusted with.
    #[kani::proof]
    fn words_split_in_order() {
        let bytes: [u8; 12] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 12);
        let words = words_of(&bytes[..len]);
        assert_eq!(words.len(), len / 4);
        let i: usize = kani::any();
        kani::assume(i < words.len());
        assert_eq!(
            words[i],
            [
                bytes[4 * i],
                bytes[4 * i + 1],
                bytes[4 * i + 2],
                bytes[4 * i + 3]
            ]
        );
    }
}

/// Appends edge `word` after the bucket's last slot: into its last data page while it has room,
/// else into a new one. Returns the bucket holding it, with `live` live edges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        index_held(old(store), *paged),
        described(bytes(old(store)), *paged),
        1 <= paged.stored < u32::MAX,
        !is_hole(word),
    ensures
        r matches Ok(next) ==> {
            &&& next.stored == paged.stored + 1
            &&& next.live == live
            &&& index_held(final(store), next)
            &&& described(bytes(final(store)), next)
        },
))]
pub(crate) fn append_at<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    word: [u8; 4],
    live: u32,
) -> Result<Paged, WriteError> {
    let last = data_pages(paged.stored) - 1;
    let in_last = paged.stored - last * PAGE_SLOTS;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_append_shape(paged.stored, last);
    }
    if in_last < PAGE_SLOTS {
        Ok(append_last(store, paged, last, word, live))
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(paged.stored as int, PAGE_SLOTS as int);
            assert(word@.subrange(0, 4) =~= word@);
        }
        append_page_of(store, paged, word.as_slice(), live)
    }
}

/// Appends edge `word` into the last data page, which has room.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        index_held(old(store), *paged),
        described(bytes(old(store)), *paged),
        1 <= paged.stored < u32::MAX,
        last == pages_spec(paged.stored) - 1,
        pages_spec(paged.stored) * PAGE_SLOTS >= paged.stored,
        (pages_spec(paged.stored) - 1) * PAGE_SLOTS < paged.stored,
        paged.stored - last * PAGE_SLOTS < PAGE_SLOTS,
        !is_hole(word),
    ensures
        r.stored == paged.stored + 1,
        r.live == live,
        index_held(final(store), r),
        described(bytes(final(store)), r),
))]
fn append_last<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    last: u32,
    word: [u8; 4],
    live: u32,
) -> Paged {
    let in_last = paged.stored - last * PAGE_SLOTS;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_append_shape(paged.stored, last);
    }
    let (_, leaf) = leaf_path(&store.pages(), paged, last);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost w = page_words(bytes(&s0), leaf, in_last as nat);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(leaves_spec(bytes(&s0), *paged)[last as int] == leaf);
        assert(describes(leaf, w));
    }
    let page = leaf.present();
    let place = slot_at(page, in_last);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_whole(page);
        assert(held(store).contains(page_token(leaf)));
        assert(within(whole_spec(page), place.spec_get() as int, 4));
        lemma_write(bytes(store), place.spec_get() as int, word@);
    }
    store.write(place, word.as_slice());
    let next = Paged {
        stored: paged.stored + 1,
        live,
        ..*paged
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_slot_written(&s0, store, *paged, last as int, in_last as int, word@);
        lemma_same_q(store, *paged, next);
        let b = bytes(store);
        let leaves = leaves_spec(b, next);
        assert(word_of(word@) == 1u32);
        assert(page_words(b, leaf, (in_last + 1) as nat) =~= w.push(1u32));
        lemma_appended(leaf, w, 1u32);
        assert forall|k: int| 0 <= k < leaves.len()
            implies describes(#[trigger] leaves[k], page_words(b, leaves[k], slots_of(next.stored as int, k))) by {
            assert(leaves[k] == leaves_spec(bytes(&s0), *paged)[k]);
            if k < last {
                assert(slots_of(paged.stored as int, k) == PAGE_SLOTS);
            }
        }
    }
    next
}

/// Appends `words`, whole slots of edges, as the slots of a new data page, the last one being
/// full. Returns the bucket holding them, with `live` live edges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        index_held(old(store), *paged),
        described(bytes(old(store)), *paged),
        1 <= paged.stored,
        paged.stored + words@.len() / 4 <= u32::MAX,
        paged.stored % PAGE_SLOTS == 0,
        4 <= words@.len() <= 4096 && all_edges(words@),
    ensures
        r matches Ok(next) ==> {
            &&& next.stored == paged.stored + words@.len() / 4
            &&& next.live == live
            &&& index_held(final(store), next)
            &&& described(bytes(final(store)), next)
        },
))]
pub(crate) fn append_page_of<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    words: &[u8],
    live: u32,
) -> Result<Paged, WriteError> {
    let count = slot_count(words);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost n = pages_of(*paged);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(paged.stored as int, PAGE_SLOTS as int);
        lemma_pages_are(paged.stored, paged.stored as int / PAGE_SLOTS as int);
        lemma_pages_are((paged.stored + count) as u32, n + 1);
    }
    let (index, page) = append_page(store, paged)?;
    let next = Paged {
        index,
        stored: paged.stored + count,
        live,
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(owned(store, next));
        lemma_whole(page);
        assert(leaves_spec(bytes(store), next)[n] == new_leaf(page));
        assert(held(store).contains(page_token(new_leaf(page))));
        assert(within(whole_spec(page), page_start(page), words@.len()));
    }
    store.write(page.offset(), words);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_new_page_described(&s0, &s1, store, *paged, next, page, words@);
    }
    Ok(next)
}

/// Slots `words` holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        words@.len() <= 4096,
    ensures
        r == words@.len() / 4,
))]
fn slot_count(words: &[u8]) -> u32 {
    let Ok(bytes) = u32::try_from(words.len()) else {
        corrupt("page bytes")
    };
    bytes / 4
}

/// Makes a full run's page the first data page of a new paged bucket, its `tombstones` holes
/// counted, and `words`, whole slots of edges, the slots of a second one. Returns the bucket,
/// with `live` live edges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(old(store)),
        held(old(store)).contains(token(run)),
        run.spec_class().spec_id() == 13,
        placed(run),
        tombstones as nat == holes_of(page_words(bytes(old(store)), Leaf { page: Some(run.spec_page()), tombstones: 0, first_hole: 0 }, PAGE_SLOTS as nat)),
        4 <= words@.len() <= 4096 && all_edges(words@),
    ensures
        r matches Ok(next) ==> {
            &&& next.stored == PAGE_SLOTS + words@.len() / 4
            &&& next.live == live
            &&& index_held(final(store), next)
            &&& described(bytes(final(store)), next)
        },
))]
pub(crate) fn start_from_run<M: Memory>(
    store: &mut PageStore<M>,
    run: Extent,
    tombstones: u16,
    words: &[u8],
    live: u32,
) -> Result<Paged, WriteError> {
    let count = slot_count(words);
    let first = run_leaf(store, run, tombstones);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost page = run.spec_page();
    }
    let (index, data) = start(store, first)?;
    let next = Paged {
        index,
        stored: PAGE_SLOTS + count,
        live,
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_pages_are((PAGE_SLOTS + count) as u32, 2);
        assert(owned(store, next));
        lemma_whole(data);
        assert(leaves_spec(bytes(store), next)[1] == new_leaf(data));
        assert(held(store).contains(page_token(new_leaf(data))));
        assert(within(whole_spec(data), page_start(data), words@.len()));
    }
    store.write(data.offset(), words);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_page_written(&s1, store, next, 1, 0, words@);
        let b = bytes(store);
        let leaves = leaves_spec(b, next);
        lemma_whole(page);
        lemma_kept_within(&s0, &s1, whole_spec(page), page_start(page), 4096);
        lemma_page_kept(bytes(&s0), bytes(&s1), first);
        assert forall|k: int| 0 <= k < leaves.len()
            implies describes(#[trigger] leaves[k], page_words(b, leaves[k], slots_of(next.stored as int, k))) by {
            if k == 0 {
                assert(leaves[0] == first);
            } else {
                assert(leaves[1] == new_leaf(data));
                let w = page_words(b, new_leaf(data), slots_of(next.stored as int, 1));
                assert forall|j: int| 0 <= j < w.len() implies #[trigger] w[j] == 1u32 by {
                    assert(word_of(words@.subrange(4 * j, 4 * j + 4)) == 1u32);
                    assert(!hole_at(b, data, j));
                }
                lemma_edges_only(new_leaf(data), w);
            }
        }
    }
    Ok(next)
}

/// The entry of a full run's page that becomes a data page: `tombstones` holes, the first one
/// found.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(old(store)),
        held(old(store)).contains(token(run)),
        run.spec_class().spec_id() == 13,
        placed(run),
        tombstones as nat == holes_of(page_words(bytes(old(store)), Leaf { page: Some(run.spec_page()), tombstones: 0, first_hole: 0 }, PAGE_SLOTS as nat)),
    ensures
        *final(store) == *old(store),
        r.page == Some(run.spec_page()),
        encodes(r),
        held(old(store)).contains(page_token(r)),
        describes(r, page_words(bytes(old(store)), r, PAGE_SLOTS as nat)),
))]
fn run_leaf<M: Memory>(store: &mut PageStore<M>, run: Extent, tombstones: u16) -> Leaf {
    let page = run.page();
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_held_whole(store, run);
        lemma_held_page(store, run);
    }
    let first_hole = if tombstones == 0 {
        NO_HOLE
    } else {
        match first_tombstone(&store.pages(), page, 0, PAGE_SLOTS) {
            Some(i) => narrow(i),
            None => NO_HOLE,
        }
    };
    let first = Leaf::data(page, tombstones, first_hole);
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = page_words(bytes(store), first, PAGE_SLOTS as nat);
        assert(w =~= page_words(bytes(store), Leaf { page: Some(page), tombstones: 0, first_hole: 0 }, PAGE_SLOTS as nat));
        if tombstones == 0 {
            lemma_no_hole(w);
        }
        assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j] == 0) == hole_at(bytes(store), page, j) by {}
    }
    first
}
