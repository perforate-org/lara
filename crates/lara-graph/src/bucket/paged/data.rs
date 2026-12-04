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
//!
//! Trusted, not proved: that `as_chunks` splits bytes into slots in order (`words_of`, checked by
//! Kani: `words_split_in_order`); and of the callers, that the index is held and its pages
//! described where they call (`model::index_held`, `described`: `start` and `append_page` do not
//! yet make the second), that `fill_at`'s position is a hole, and that an edge's bytes are not
//! all zero (checked by Kani for the slot codec: `descriptor::tombstones_are_zero_bytes`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::{NO_HOLE, holes, leaf_path, set_leaf};
use crate::bucket::descriptor::{PAGE_SLOTS, Paged};
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::{PageId, PageStore, Pages};
use crate::store::units::ByteOffset;
#[cfg(verus_keep_ghost)]
use {
    super::Leaf,
    super::holes::{
        describes, filled_spec, first_hole_after, is_hole, lemma_filled, lemma_removed,
        needs_next_spec, removed_spec,
    },
    super::model::{
        depth_of, entry_spec, in_index, index_held, keeps_path, leaves_spec, lemma_entry_held,
        lemma_nodes_kept, lemma_pages_rewritten, node_extent, nodes_kept, off_path, page_token,
        pages_of,
    },
    super::shape::pages_spec,
    crate::store::page_store::{
        apart, bytes, extent_start, lemma_held_apart, lemma_page_start_bound, lemma_whole,
        lemma_write, lemma_write_apart, page_start, whole_spec, window, within, written,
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
