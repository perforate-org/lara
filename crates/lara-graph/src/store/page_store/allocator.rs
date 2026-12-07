//! The allocator: which page or slot an allocation takes, and how the free list and the partial
//! lists follow. It reaches the memory only through [`Directory`], one record or list head at a
//! time.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). The model (`model`) sees the directory as a [`Directory`]'s
//! reads return it: the pages minted, the records, the list heads and the links freed slab
//! extents hold. It is *well formed* (`valid`) when the free list and the 26 partial lists can be
//! followed from their heads (the lists in `model::Lists`, not stored), with no page twice, the
//! partial lists linked both ways; every free page is on the free list and every chunk page with
//! a free extent on its own partial list, full ones on none; and each chunk page's use count is
//! the number of its extents taken, each slab's free list running through distinct extents below
//! its bump. An extent is *allocated* when its page's record says so: a whole page, or a taken
//! slot of a chunk page of its class. Proved, for every well-formed directory:
//!
//! - [`allocate`] keeps it well formed and allocates one extent more, of `class`, that was free;
//!   failing, it changes nothing.
//! - [`allocate_many`] keeps it well formed and allocates `count` extents more, each free before
//!   and none twice; after an error, it gives back those it took, so that the directory
//!   allocates what it did before.
//! - [`release`] of an allocated extent keeps it well formed and frees that extent alone; a chunk
//!   page that empties goes to the free list.
//! - Of the links freed slab extents hold (`model::DirView::cells`), allocating changes none and
//!   releasing only those inside the extent released.
//! - No `corrupt` call is reached.
//!
//! What each [`Directory`] call does to the model is proved for the page store, from its memory's
//! bytes (`directory`, which lists what that proof trusts). Trusted, not proved: that the users of
//! the store write only inside extents they hold, so the links in freed slab extents stay; and
//! that a store reopened from its memory holds a well-formed directory. A new store's does: proved
//! of `PageStore::format` (`directory`).

#[cfg(verus_keep_ghost)]
pub(super) mod batch;
#[cfg(verus_keep_ghost)]
mod close;
#[cfg(verus_keep_ghost)]
pub(super) mod model;
#[cfg(verus_keep_ghost)]
mod steps;

#[cfg(verus_keep_ghost)]
use model::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::class::{bytes, lemma_bytes, lemma_class, per};
use super::record::ChunkState;
use super::{ByteClass, Extent, PageId, PageRecord, Pool, Slots};
use crate::store::corrupt::corrupt;
use crate::store::memory::WriteError;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use batch::*;
#[cfg(verus_keep_ghost)]
use close::*;
#[cfg(verus_keep_ghost)]
pub(super) use steps::lemma_allocated;
#[cfg(verus_keep_ghost)]
use steps::*;
#[cfg(verus_keep_ghost)]
use vstd::seq::seq;

#[cfg(verus_keep_ghost)]
verus! {

/// A write error is opaque to the proofs.
#[verifier::external_type_specification]
#[verifier::external_body]
pub(crate) struct ExWriteError(WriteError);

/// Trusted: the standard library's. vstd specifies it up to 64 bits only.
#[expect(unsafe_code, reason = "Verus declares an assumed spec as an unsafe item; no code runs")]
pub assume_specification[ u128::trailing_ones ](bits: u128) -> (r: u32)
    ensures
        r <= 128,
        forall|i: u128| i < r ==> #[trigger] ((bits >> i) & 1) == 1,
        r < 128 ==> (bits >> (r as u128)) & 1 == 0,
;

} // verus!

/// The directory as the allocator sees it: page records, the list heads and the slab links, each
/// read or written whole but for a chunk page's list links, which can be set alone, and its state
/// ([`ChunkState`]: all but its kind and class), which can be read and written alone.
/// [`super::PageStore`] keeps them in its memory.
///
/// What each call does to the directory model (`model::DirView`): proved for the page store in
/// `directory`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) trait Directory {
    /// The record of `page`, a page taken from the memory before.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            page.0 < view(self).minted,
        ensures
            r == (view(self).records)(page.0),
            record_canon(r),
    ))]
    fn record(&self, page: PageId) -> PageRecord;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            page.0 < view(old(self)).minted,
            record_canon(record),
        ensures
            view(final(self)) == with_record(view(old(self)), page.0, record),
    ))]
    fn set_record(&mut self, page: PageId, record: PageRecord);

    /// Chunk page `page`'s state ([`ChunkState`]), when its record is a chunk page's of `class`:
    /// read without decoding the record whole.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            page.0 < view(self).minted,
            class.spec_id() < 13,
        ensures
            r matches Some(s) ==> (view(self).records)(page.0) == state_record(class, s) && state_canon(class, s),
    ))]
    fn state(&self, page: PageId, class: ByteClass) -> Option<ChunkState>;

    /// Sets chunk page `page`'s state, its class kept: one write, of the bytes that change.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            page.0 < view(old(self)).minted,
            (view(old(self)).records)(page.0) matches PageRecord::Chunk { class, .. } && state_canon(class, state),
        ensures
            view(final(self)) == with_record(view(old(self)), page.0, restated((view(old(self)).records)(page.0), state)),
    ))]
    fn set_state(&mut self, page: PageId, state: ChunkState);

    /// Sets one link of chunk page `page`, its record's other fields kept: on a partial list
    /// only the neighbours' links change, so writing them alone saves reading the records.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            page.0 < view(old(self)).minted,
            is_chunk((view(old(self)).records)(page.0)),
            link_canon(link_target(link)),
        ensures
            view(final(self)) == with_record(view(old(self)), page.0, relinked((view(old(self)).records)(page.0), link)),
    ))]
    fn set_link(&mut self, page: PageId, link: Link);

    /// The free list's first page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == view(self).free_head,
            link_canon(r),
    ))]
    fn free_head(&self) -> Option<PageId>;

    /// How many pages the free list holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as nat == view(self).free_count,
    ))]
    fn free_pages(&self) -> u32;

    /// Sets the free list's first page and how many pages it holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            link_canon(head),
        ensures
            view(final(self)) == (DirView { free_head: head, free_count: count as nat, ..view(old(self)) }),
    ))]
    fn set_free_list(&mut self, head: Option<PageId>, count: u32);

    /// The first page of partial list `lane` ([`lane`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            lane < lanes(),
        ensures
            r == (view(self).heads)(lane),
            link_canon(r),
    ))]
    fn partial_head(&self, lane: u64) -> Option<PageId>;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            lane < lanes(),
            link_canon(head),
        ensures
            view(final(self)) == (DirView { heads: put(view(old(self)).heads, lane, head), ..view(old(self)) }),
    ))]
    fn set_partial_head(&mut self, lane: u64, head: Option<PageId>);

    /// A page never taken before, growing the memory first if it must. Fails, changing nothing,
    /// when the memory cannot grow or every page id an extent can name is taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            match r {
                Ok(p) => p.0 == view(old(self)).minted && view(old(self)).minted < max_pages()
                    && view(final(self)) == (DirView { minted: view(old(self)).minted + 1, ..view(old(self)) }),
                Err(_) => view(final(self)) == view(old(self)),
            },
    ))]
    fn mint(&mut self) -> Result<PageId, WriteError>;

    /// The link freed extent `index` of slab `page` holds: the next freed one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            index < 256,
        ensures
            r == (view(self).links)((page.0, index)),
            r != Some(0xFFFFu16),
    ))]
    fn slab_link(&self, page: PageId, index: u16) -> Option<u16>;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            index < 256,
            link != Some(0xFFFFu16),
        ensures
            view(final(self)) == (DirView {
                links: put(view(old(self)).links, (page.0, index), link),
                cells: view(final(self)).cells,
                ..view(old(self))
            }),
            forall|k: (u32, u16)| k != (page.0, index) ==> #[trigger] (view(final(self)).cells)(k) == (view(old(self)).cells)(k),
    ))]
    fn set_slab_link(&mut self, page: PageId, index: u16, link: Option<u16>);
}

/// Allocates an extent of `class`, carving chunk extents from `pool`'s pages.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        valid(view(old(dir))),
        class.spec_id() <= 13,
    ensures
        valid(view(final(dir))),
        match r {
            Ok(e) => {
                &&& e.spec_class() == class
                &&& super::placed(e)
                &&& !allocated(view(old(dir))).contains(key(e))
                &&& allocated(view(final(dir))) == allocated(view(old(dir))).insert(key(e))
            },
            Err(_) => view(final(dir)) == view(old(dir)),
        },
        view(final(dir)).cells == view(old(dir)).cells,
))]
pub(super) fn allocate<D: Directory>(
    dir: &mut D,
    class: ByteClass,
    pool: Pool,
) -> Result<Extent, WriteError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost v0 = view(dir);
        let ghost w = choose|w: Lists| holds(v0, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_allocated(v0, w);
        lemma_bytes(class);
    }
    if class.is_page() {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_free_head(v0, w);
        }
        let page = take_page(dir)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost v1 = view(dir);
        }
        dir.set_record(page, PageRecord::Whole);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(view(dir).cells == v0.cells);
            let w2 = lemma_take_whole(v0, v1, w, page);
            lemma_grew_set(v0, w.slabs, view(dir), w2.slabs, (page.0, 13u8, 0u16));
            lemma_allocated(view(dir), w2);
        }
        let whole = Extent::whole(page);
        #[cfg(verus_keep_ghost)]
        proof! {
            super::class::lemma_same_class(whole.spec_class(), class);
        }
        return Ok(whole);
    }
    // The common case, kept apart so that it runs as straight-line code: the head of the partial
    // list has a free extent more, read and written back in its state alone.
    let lane = lane(pool, class);
    if let Some(page) = dir.partial_head(lane) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_open_head(v0, w, class, pool, page);
        }
        if let Some(state) = dir.state(page, class) {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(w));
            let extent = take_first(dir, class, lane, page, state);
            return Ok(extent);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(w));
    let mut chunk = open_chunk(dir, class, pool)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost v1 = view(dir);
        let ghost w1 = opened_lists(v0, w, chunk);
        let ghost c1 = chunk;
        let ghost free = (w1.slabs)(chunk.page.0);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_checked_slots(v1, w1, c1, class);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(chunk.used), Ghost(free) => Ghost(free2));
    let (index, slots) = take_slot(dir, chunk.page, class, chunk.slots);
    chunk.slots = slots;
    chunk.used += 1;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost c2 = chunk;
        let ghost mut w3 = w1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        w3 = lemma_settle_after_take(v0, w, v1, w1, c1, c2, class, free2, index);
    }
    settle(dir, class, &mut chunk);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_allocated(view(dir), w3);
        lemma_key_at(chunk.page, index, class);
        assert(holds(view(dir), w3));
    }
    let extent = Extent::at(chunk.page, index, class);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(index as int, bytes(class) as int);
    }
    Ok(extent)
}

/// Takes an extent of `class` from `page`, the first page of partial list `lane`, whose state is
/// `state`: [`allocate`]'s common case. One write of the state, unless the page fills.
#[cfg_attr(verus_keep_ghost, verus_spec(e =>
    with
        Ghost(w): Ghost<Lists>
    requires
        holds(view(old(dir)), w),
        class.spec_id() < 13,
        lane == lane_of(state.pool, class),
        (view(old(dir)).heads)(lane) == Some(page),
        (view(old(dir)).records)(page.0) == state_record(class, state),
    ensures
        valid(view(final(dir))),
        e.spec_class() == class,
        super::placed(e),
        !allocated(view(old(dir))).contains(key(e)),
        allocated(view(final(dir))) == allocated(view(old(dir))).insert(key(e)),
        view(final(dir)).cells == view(old(dir)).cells,
))]
#[inline]
fn take_first<D: Directory>(
    dir: &mut D,
    class: ByteClass,
    lane: u64,
    page: PageId,
    state: ChunkState,
) -> Extent {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost v0 = view(dir);
        let ghost pool = state.pool;
        let ghost c1 = head_chunk(page, (v0.records)(page.0), pool);
        let ghost free = (w.slabs)(page.0);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_allocated(v0, w);
        lemma_bytes(class);
        lemma_open_head(v0, w, class, pool, page);
        lemma_checked_slots(v0, w, c1, class);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(state.used), Ghost(free) => Ghost(free2));
    let (index, slots) = take_slot(dir, page, class, state.slots);
    let used = state.used + 1;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost c2 = OpenChunk { used, slots, ..c1 };
        let ghost mut w3 = w;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        w3 = lemma_settle_after_take(v0, w, v0, w, c1, c2, class, free2, index);
    }
    if used < class.per_page() {
        dir.set_state(
            page,
            ChunkState {
                used,
                slots,
                ..state
            },
        );
    } else {
        unlink_partial(dir, lane, state.prev, state.next);
        dir.set_record(
            page,
            PageRecord::Chunk {
                class,
                pool: state.pool,
                used,
                prev: None,
                next: None,
                slots,
            },
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(view(dir) == settled(v0, class, c2));
        lemma_allocated(view(dir), w3);
        lemma_key_at(page, index, class);
    }
    let extent = Extent::at(page, index, class);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(index as int, bytes(class) as int);
    }
    extent
}

/// Allocates `count` extents of `class`, batching the chunk-page record updates: all of them, or,
/// after an error, none, the extents taken before it given back.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        valid(view(old(dir))),
        class.spec_id() <= 13,
    ensures
        valid(view(final(dir))),
        match r {
            Ok(out) => out@.len() == count
                && added(allocated(view(old(dir))), allocated(view(final(dir))), out@, class)
                && view(final(dir)).cells == view(old(dir)).cells,
            Err(_) => allocated(view(final(dir))) == allocated(view(old(dir))),
        },
))]
pub(super) fn allocate_many<D: Directory>(
    dir: &mut D,
    class: ByteClass,
    pool: Pool,
    count: u32,
) -> Result<Vec<Extent>, WriteError> {
    let mut out = Vec::with_capacity(usize::try_from(count).unwrap_or(0));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost a0 = allocated(view(dir));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_added_none(a0, class);
    }
    if class.is_page() {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                valid(view(dir)),
                class.spec_id() == 13,
                out@.len() <= count,
                added(a0, allocated(view(dir)), out@, class),
                a0 == allocated(view(old(dir))),
                view(dir).cells == view(old(dir)).cells,
            decreases count - out@.len(),
        ))]
        while below(out.len(), count) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = allocated(view(dir));
            }
            let extent = match allocate(dir, class, pool) {
                Ok(extent) => extent,
                Err(error) => {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(a0), Ghost(class));
                    unwind(dir, out);
                    return Err(error);
                }
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_added_push(a0, before, out@, class, extent);
            }
            out.push(extent);
        }
        return Ok(out);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid(view(dir)),
            class.spec_id() < 13,
            out@.len() <= count,
            added(a0, allocated(view(dir)), out@, class),
            a0 == allocated(view(old(dir))),
            view(dir).cells == view(old(dir)).cells,
        decreases count - out@.len(),
    ))]
    while below(out.len(), count) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(a0));
        let filled = fill_chunk(dir, class, pool, count, &mut out);
        if let Err(error) = filled {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(a0), Ghost(class));
            unwind(dir, out);
            return Err(error);
        }
    }
    Ok(out)
}

/// Gives back the extents of `out`, last first, which a failed batch took: the directory holds
/// what it did before the batch.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with
        Ghost(a0): Ghost<ISet<Key>>,
        Ghost(class): Ghost<ByteClass>,
    requires
        valid(view(old(dir))),
        added(a0, allocated(view(old(dir))), out@, class),
    ensures
        valid(view(final(dir))),
        allocated(view(final(dir))) == a0,
))]
#[expect(
    clippy::while_let_loop,
    reason = "the proof names the list before each pop, which a `while let` condition leaves unnamed"
)]
fn unwind<D: Directory>(dir: &mut D, mut out: Vec<Extent>) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid(view(dir)),
            added(a0, allocated(view(dir)), out@, class),
        ensures
            allocated(view(dir)) == a0,
        decreases out@.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = out@;
            let ghost b0 = allocated(view(dir));
        }
        match out.pop() {
            Some(extent) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_added_pop(a0, b0, s0, class);
                }
                release(dir, extent);
            }
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_added_empty(a0, b0, s0, class);
                }
                break;
            }
        }
    }
}

/// Takes free extents of one partial (or fresh) chunk page into `out` until it holds `count` or
/// the page is full, writing the page's record once.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(a0): Ghost<ISet<Key>>
    requires
        valid(view(old(dir))),
        class.spec_id() < 13,
        old(out)@.len() < count,
        added(a0, allocated(view(old(dir))), old(out)@, class),
    ensures
        valid(view(final(dir))),
        match r {
            Ok(()) => old(out)@.len() < final(out)@.len() <= count
                && added(a0, allocated(view(final(dir))), final(out)@, class),
            Err(_) => view(final(dir)) == view(old(dir)) && final(out)@ == old(out)@,
        },
        view(final(dir)).cells == view(old(dir)).cells,
))]
fn fill_chunk<D: Directory>(
    dir: &mut D,
    class: ByteClass,
    pool: Pool,
    count: u32,
    out: &mut Vec<Extent>,
) -> Result<(), WriteError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost v0 = view(dir);
        let ghost w = choose|w: Lists| holds(v0, w);
        let ghost len0 = out@.len();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_allocated(v0, w);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(w));
    let mut chunk = open_chunk(dir, class, pool)?;
    let page = chunk.page;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost v1 = view(dir);
        let ghost w1 = opened_lists(v0, w, chunk);
        let ghost mut wc = w1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_kept_set(v0, w.slabs, overlay(v1, chunk, class), w1.slabs);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            view(dir) == v1,
            class.spec_id() < 13,
            chunk.page == page,
            checked_out(v1, wc, chunk, class),
            chunk_canon(chunk, class),
            len0 < out@.len() + 1,
            out@.len() <= count,
            added(a0, allocated_with(overlay(v1, chunk, class), wc.slabs), out@, class),
        invariant_except_break
            chunk.used < per(class),
            out@.len() < count,
        ensures
            1 <= chunk.used,
            len0 < out@.len(),
        decreases count - out@.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c1 = chunk;
            let ghost free = (wc.slabs)(page.0);
            let ghost before = allocated_with(overlay(v1, c1, class), wc.slabs);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_checked_slots(v1, wc, c1, class);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(chunk.used), Ghost(free) => Ghost(free2));
        let (index, slots) = take_slot(dir, page, class, chunk.slots);
        chunk.slots = slots;
        chunk.used += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_take(v1, wc, c1, chunk, class, free2, index);
            let wt = Lists { slabs: put(wc.slabs, page.0, free2), ..wc };
            lemma_grew_set(overlay(v1, c1, class), wc.slabs, overlay(v1, chunk, class), wt.slabs, (page.0, class.spec_id(), index));
            lemma_key_at(page, index, class);
            wc = wt;
        }
        let extent = Extent::at(page, index, class);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_added_push(a0, before, out@, class, extent);
        }
        out.push(extent);
        if chunk.used >= class.per_page() || !below(out.len(), count) {
            break;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost c2 = chunk;
        let ghost mut w3 = wc;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        w3 = lemma_settle(v1, wc, c2, class);
        lemma_kept_set(overlay(v1, c2, class), wc.slabs, settled(v1, class, c2), w3.slabs);
    }
    settle(dir, class, &mut chunk);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_allocated(view(dir), w3);
        assert(holds(view(dir), w3));
    }
    Ok(())
}

/// Returns an extent. A chunk page that empties goes back to the free pages.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid(view(old(dir))),
        allocated(view(old(dir))).contains(key(extent)),
    ensures
        valid(view(final(dir))),
        allocated(view(final(dir))) == allocated(view(old(dir))).remove(key(extent)),
        forall|k: (u32, u16)| !granule_in(extent, k) ==> #[trigger] (view(final(dir)).cells)(k) == (view(old(dir)).cells)(k),
))]
pub(super) fn release<D: Directory>(dir: &mut D, extent: Extent) {
    let page = extent.page();
    let class = extent.class();
    let index = extent.index();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost v0 = view(dir);
        let ghost w = choose|w: Lists| holds(v0, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_allocated(v0, w);
        lemma_free_len(v0, w.free);
        assert(owns(v0, w.slabs, key(extent)));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(w));
    let state = released_state(dir, extent);
    let Some(state) = state else {
        give_page(dir, page);
        #[cfg(verus_keep_ghost)]
        proof! {
            let w2 = lemma_give_whole(v0, w, page);
            lemma_shrank_set(v0, w.slabs, view(dir), w2.slabs, (page.0, 13u8, 0u16));
            lemma_allocated(view(dir), w2);
        }
        return;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((v0.records)(page.0) == state_record(class, state));
        lemma_release_open(v0, w, page, class);
    }
    let mut chunk = OpenChunk {
        page,
        pool: state.pool,
        used: state.used,
        prev: state.prev,
        next: state.next,
        slots: state.slots,
        listing: if state.used < class.per_page() {
            Listing::Listed
        } else {
            Listing::Unlisted
        },
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost c1 = chunk;
        let ghost free = (w.slabs)(page.0);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_checked_slots(v0, w, c1, class);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(class), Ghost(chunk.used), Ghost(free));
    let slots = free_slot(dir, page, chunk.slots, index);
    chunk.slots = slots;
    chunk.used -= 1;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost free2 = freed(c1.slots, free, index);
        let ghost v1 = view(dir);
        let ghost c2 = chunk;
        let ghost wu = Lists { slabs: put(w.slabs, page.0, free2), ..w };
        let ghost mut w3 = wu;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_freed_cells(v0, v1, extent, c1.slots);
        lemma_untake(v0, w, c1, v1, c2, class, free2, index);
        lemma_shrank_set(v0, w.slabs, overlay(v1, c2, class), wu.slabs, key(extent));
    }
    if chunk.used == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            w3 = lemma_empty(v1, wu, c2, class);
        }
        if let Listing::Listed = chunk.listing {
            unlink_partial(dir, lane(state.pool, class), state.prev, state.next);
        }
        give_page(dir, page);
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            w3 = lemma_settle(v1, wu, c2, class);
        }
        settle(dir, class, &mut chunk);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_kept_set(overlay(v1, c2, class), wu.slabs, view(dir), w3.slabs);
        lemma_allocated(view(dir), w3);
    }
}

/// The state of the chunk page an extent is returned to, read alone; `None` for a whole page.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(w): Ghost<Lists>
    requires
        holds(view(dir), w),
        owns(view(dir), w.slabs, key(extent)),
    ensures
        r matches Some(s) ==> (view(dir).records)(extent.spec_page().0) == state_record(extent.spec_class(), s)
            && state_canon(extent.spec_class(), s),
        r is None ==> extent.spec_class().spec_id() == 13 && (view(dir).records)(extent.spec_page().0) == PageRecord::Whole,
))]
#[inline]
fn released_state<D: Directory>(dir: &D, extent: Extent) -> Option<ChunkState> {
    let page = extent.page();
    let class = extent.class();
    // A chunk page's state is read alone; a whole page's record, or bytes no well-formed
    // directory holds, whole.
    if !class.is_page() {
        let state = dir.state(page, class);
        if state.is_some() {
            return state;
        }
    }
    match dir.record(page) {
        PageRecord::Whole if class.is_page() => None,
        PageRecord::Chunk {
            class: c,
            pool,
            used,
            prev,
            next,
            slots,
        } if c.id() == class.id() => {
            #[cfg(verus_keep_ghost)]
            proof! {
                super::class::lemma_same_class(c, class);
            }
            Some(ChunkState {
                pool,
                used,
                prev,
                next,
                slots,
            })
        }
        PageRecord::Free { .. } | PageRecord::Whole | PageRecord::Chunk { .. } => {
            corrupt("released extent does not match its page")
        }
    }
}

// --- pages -----------------------------------------------------------------------------------

/// A free page, or a new one. Grows the memory before changing anything.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        match view(old(dir)).free_head {
            Some(p) => p.0 < view(old(dir)).minted && is_free((view(old(dir)).records)(p.0))
                && view(old(dir)).free_count >= 1,
            None => true,
        },
    ensures
        took_page(view(old(dir)), view(final(dir)), r),
        r matches Ok(p) ==> id_canon(p),
))]
fn take_page<D: Directory>(dir: &mut D) -> Result<PageId, WriteError> {
    if let Some(page) = dir.free_head() {
        let PageRecord::Free { next } = dir.record(page) else {
            corrupt("free list holds a page in use")
        };
        let count = dir.free_pages();
        dir.set_free_list(next, count - 1);
        return Ok(page);
    }
    dir.mint()
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        page.0 < view(old(dir)).minted,
        view(old(dir)).free_count <= max_pages(),
        id_canon(page),
    ensures
        view(final(dir)) == given(view(old(dir)), page),
        view(final(dir)).cells == view(old(dir)).cells,
))]
fn give_page<D: Directory>(dir: &mut D, page: PageId) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_cells_relinked(view(dir));
    }
    let next = dir.free_head();
    let count = dir.free_pages();
    dir.set_record(page, PageRecord::Free { next });
    dir.set_free_list(Some(page), count + 1);
}

// --- chunk pages -----------------------------------------------------------------------------

/// A chunk page's record while extents are taken from or returned to it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct OpenChunk {
    page: PageId,
    pool: Pool,
    used: u16,
    prev: Option<PageId>,
    next: Option<PageId>,
    slots: Slots,
    listing: Listing,
}

/// Whether an open chunk page is on its partial list.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Listing {
    Listed,
    Unlisted,
}

/// The head of `pool`'s partial list of `class`, or a fresh empty chunk page, not yet listed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(w): Ghost<Lists>
    requires
        holds(view(old(dir)), w),
        class.spec_id() < 13,
    ensures
        match r {
            Ok(c) => {
                &&& checked_out(view(final(dir)), opened_lists(view(old(dir)), w, c), c, class)
                &&& kept(view(old(dir)), w.slabs, overlay(view(final(dir)), c, class), opened_lists(view(old(dir)), w, c).slabs)
                &&& c.used < per(class)
                &&& chunk_canon(c, class)
                &&& c.listed() ==> stated_in(view(final(dir)), c, class)
            },
            Err(_) => view(final(dir)) == view(old(dir)),
        },
        view(final(dir)).cells == view(old(dir)).cells,
))]
#[inline]
fn open_chunk<D: Directory>(
    dir: &mut D,
    class: ByteClass,
    pool: Pool,
) -> Result<OpenChunk, WriteError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost v0 = view(dir);
    }
    let lane = lane(pool, class);
    if let Some(page) = dir.partial_head(lane) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_open_head(v0, w, class, pool, page);
        }
        if let Some(state) = dir.state(page, class) {
            return Ok(OpenChunk {
                page,
                pool,
                used: state.used,
                prev: state.prev,
                next: state.next,
                slots: state.slots,
                listing: Listing::Listed,
            });
        }
        let PageRecord::Chunk {
            used,
            prev,
            next,
            slots,
            ..
        } = dir.record(page)
        else {
            corrupt("partial list holds a page that is not a chunk")
        };
        return Ok(OpenChunk {
            page,
            pool,
            used,
            prev,
            next,
            slots,
            listing: Listing::Listed,
        });
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_free_head(v0, w);
    }
    let page = take_page(dir)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_open_fresh(v0, view(dir), w, class, pool, page);
    }
    Ok(OpenChunk {
        page,
        pool,
        used: 0,
        prev: None,
        next: None,
        slots: Slots::fresh(class),
        listing: Listing::Unlisted,
    })
}

/// Writes back an open chunk page that holds an allocated extent, on its partial list exactly
/// when it has a free one too.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        class.spec_id() < 13,
        settle_ready(view(old(dir)), *old(chunk), class),
        chunk_canon(*old(chunk), class),
        old(chunk).listed() ==> stated_in(view(old(dir)), *old(chunk), class),
    ensures
        view(final(dir)) == settled(view(old(dir)), class, *old(chunk)),
        view(final(dir)).cells == view(old(dir)).cells,
        final(chunk).page == old(chunk).page,
))]
#[expect(
    clippy::inline_always,
    reason = "measured: about 4 % of `small_insert_5th` as a call"
)]
#[inline(always)]
fn settle<D: Directory>(dir: &mut D, class: ByteClass, chunk: &mut OpenChunk) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_cells_stay(view(dir), class, *chunk);
    }
    let lane = lane(chunk.pool, class);
    let room = chunk.used < class.per_page();
    match chunk.listing {
        Listing::Listed if !room => {
            unlink_partial(dir, lane, chunk.prev, chunk.next);
            chunk.prev = None;
            chunk.next = None;
        }
        Listing::Unlisted if room => push_partial(dir, lane, chunk),
        // Listed it was a chunk page of the class before: its state alone changes.
        Listing::Listed => {
            dir.set_state(
                chunk.page,
                ChunkState {
                    pool: chunk.pool,
                    used: chunk.used,
                    prev: chunk.prev,
                    next: chunk.next,
                    slots: chunk.slots,
                },
            );
            return;
        }
        Listing::Unlisted => {}
    }
    store_chunk(dir, class, chunk);
}

/// Takes a free extent of chunk page `page`, of `class`, which has one (`used` are taken): the
/// first clear bit, the slab's first freed extent (one two-byte read), or its next untouched one.
/// Returns its index and the slots after.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(used): Ghost<u16>,
        Ghost(free): Ghost<Seq<u16>> -> free2: Ghost<Seq<u16>>
    requires
        class.spec_id() < 13,
        used < per(class),
        slots_ok(view(dir), page.0, class, used, slots, free),
        slots_canon(class, slots),
    ensures
        slots_canon(class, r.1),
        r.0 < per(class),
        slots_ok(view(dir), page.0, class, (used + 1) as u16, r.1, free2@),
        !taken(slots, per(class), free, r.0),
        taken(r.1, per(class), free2@, r.0),
        forall|i: u16| i != r.0 ==> taken(r.1, per(class), free2@, i) == taken(slots, per(class), free, i),
))]
#[inline]
fn take_slot<D: Directory>(dir: &D, page: PageId, class: ByteClass, slots: Slots) -> (u16, Slots) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut free2 = free;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_class(class);
    }
    let (index, slots) = match slots {
        Slots::Bitmap(bits) => {
            let index = u16::try_from(bits.trailing_ones()).unwrap_or(u16::MAX);
            #[cfg(verus_keep_ghost)]
            proof! {
                let per = per(class);
                let old_slots = Slots::Bitmap(bits);
                if index >= per {
                    assert forall|i: u16| (i as nat) < per implies #[trigger] taken(old_slots, per, free, i) by {
                        assert((bits >> (i as u128)) & 1 == 1);
                    }
                    lemma_tally_full(old_slots, free, per, per as nat);
                }
                if index < 128 {
                    assert((bits >> (index as u128)) & 1 == 0);
                }
                lemma_set(bits, index);
                let new_slots = Slots::Bitmap(bits | (1u128 << index));
                assert forall|i: u16| i != index implies #[trigger] taken(old_slots, per, free, i) == taken(new_slots, per, free, i) by {
                    if i < 128 {
                        assert(bit(bits | (1u128 << index), i as int) == bit(bits, i as int));
                    }
                }
                assert(taken(new_slots, per, free, index));
                lemma_tally_flip(old_slots, free, new_slots, free, per, index, per as nat);
            }
            (index, Slots::Bitmap(bits | (1 << index)))
        }
        Slots::Slab {
            head: Some(index),
            bump,
        } => {
            #[cfg(verus_keep_ghost)]
            proof! {
                let per = per(class);
                lemma_slab_pop(view(dir), page.0, Some(index), bump, free);
                free2 = free.drop_first();
                let old_slots = Slots::Slab { head: Some(index), bump };
                let new_slots = Slots::Slab { head: (view(dir).links)((page.0, index)), bump };
                assert forall|i: u16| i != index implies #[trigger] taken(old_slots, per, free, i) == taken(new_slots, per, free2, i) by {}
                lemma_tally_flip(old_slots, free, new_slots, free2, per, index, per as nat);
            }
            (
                index,
                Slots::Slab {
                    head: dir.slab_link(page, index),
                    bump,
                },
            )
        }
        Slots::Slab { head: None, bump } => {
            #[cfg(verus_keep_ghost)]
            proof! {
                let per = per(class);
                let old_slots = Slots::Slab { head: None, bump };
                if bump >= per {
                    assert forall|i: u16| (i as nat) < per implies #[trigger] taken(old_slots, per, free, i) by {}
                    lemma_tally_full(old_slots, free, per, per as nat);
                }
                let new_slots = Slots::Slab { head: None, bump: (bump + 1) as u16 };
                assert forall|i: u16| i != bump implies #[trigger] taken(old_slots, per, free, i) == taken(new_slots, per, free, i) by {}
                lemma_tally_flip(old_slots, free, new_slots, free, per, bump, per as nat);
            }
            (
                bump,
                Slots::Slab {
                    head: None,
                    bump: bump + 1,
                },
            )
        }
    };
    if index >= class.per_page() {
        corrupt("partial chunk has no free slot");
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Ghost(free2));
    (index, slots)
}

/// Returns extent `index` of chunk page `page` to its free slots (`used` are taken): returns the
/// slots after.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(class): Ghost<ByteClass>,
        Ghost(used): Ghost<u16>,
        Ghost(free): Ghost<Seq<u16>>
    requires
        class.spec_id() < 13,
        slots_ok(view(old(dir)), page.0, class, used, slots, free),
        taken(slots, per(class), free, index),
        slots_canon(class, slots),
    ensures
        slots_canon(class, r),
        1 <= used,
        view(final(dir)) == match slots {
            Slots::Slab { head, .. } => DirView {
                links: put(view(old(dir)).links, (page.0, index), head),
                cells: view(final(dir)).cells,
                ..view(old(dir))
            },
            Slots::Bitmap(_) => view(old(dir)),
        },
        forall|k: (u32, u16)| k != (page.0, index) ==> #[trigger] (view(final(dir)).cells)(k) == (view(old(dir)).cells)(k),
        slots_ok(view(final(dir)), page.0, class, (used - 1) as u16, r, freed(slots, free, index)),
        !taken(r, per(class), freed(slots, free, index), index),
        forall|i: u16| i != index ==> taken(r, per(class), freed(slots, free, index), i)
            == taken(slots, per(class), free, i),
))]
#[inline]
fn free_slot<D: Directory>(dir: &mut D, page: PageId, slots: Slots, index: u16) -> Slots {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_class(class);
    }
    match slots {
        Slots::Bitmap(bits) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                let per = per(class);
                lemma_clear(bits, index);
                let old_slots = Slots::Bitmap(bits);
                let new_slots = Slots::Bitmap(bits & !(1u128 << index));
                assert forall|i: u16| i != index implies #[trigger] taken(new_slots, per, free, i) == taken(old_slots, per, free, i) by {
                    if i < 128 {
                        assert(bit(bits & !(1u128 << index), i as int) == bit(bits, i as int));
                    }
                }
                lemma_tally_flip(new_slots, free, old_slots, free, per, index, per as nat);
            }
            let bit = 1u128 << index;
            if bits & bit == 0 {
                corrupt("released extent is not allocated");
            }
            Slots::Bitmap(bits & !bit)
        }
        Slots::Slab { head, bump } => {
            if index >= bump {
                corrupt("released extent is not allocated");
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let per = per(class);
                lemma_slab_push(view(dir), page.0, head, bump, free, index);
                let free2 = seq![index] + free;
                let old_slots = Slots::Slab { head, bump };
                let new_slots = Slots::Slab { head: Some(index), bump };
                assert forall|i: u16| i != index implies #[trigger] taken(new_slots, per, free2, i) == taken(old_slots, per, free, i) by {}
                lemma_tally_flip(new_slots, free2, old_slots, free, per, index, per as nat);
            }
            dir.set_slab_link(page, index, head);
            Slots::Slab {
                head: Some(index),
                bump,
            }
        }
    }
}

/// Writes back the record of an open chunk page.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        chunk.page.0 < view(old(dir)).minted,
        record_canon(chunk_record(*chunk, class)),
    ensures
        view(final(dir)) == with_record(view(old(dir)), chunk.page.0, chunk_record(*chunk, class)),
))]
#[inline]
fn store_chunk<D: Directory>(dir: &mut D, class: ByteClass, chunk: &OpenChunk) {
    dir.set_record(
        chunk.page,
        PageRecord::Chunk {
            class,
            pool: chunk.pool,
            used: chunk.used,
            prev: chunk.prev,
            next: chunk.next,
            slots: chunk.slots,
        },
    );
}

// --- partial chunk lists ---------------------------------------------------------------------

/// Puts an open chunk page first on partial list `lane`; its record is written next.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        lane < lanes(),
        id_canon(old(chunk).page),
        match (view(old(dir)).heads)(lane) {
            Some(h) => h.0 < view(old(dir)).minted && is_chunk((view(old(dir)).records)(h.0)),
            None => true,
        },
    ensures
        view(final(dir)) == pushed(view(old(dir)), lane, old(chunk).page),
        *final(chunk) == (OpenChunk { prev: None, next: (view(old(dir)).heads)(lane), ..*old(chunk) }),
        link_canon(final(chunk).next),
))]
fn push_partial<D: Directory>(dir: &mut D, lane: u64, chunk: &mut OpenChunk) {
    let head = dir.partial_head(lane);
    if let Some(head) = head {
        dir.set_link(head, Link::Prev(Some(chunk.page)));
    }
    chunk.prev = None;
    chunk.next = head;
    dir.set_partial_head(lane, Some(chunk.page));
}

/// Takes the page linked to `prev` and `next` off partial list `lane`; its own record keeps its
/// links until it is written.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        lane < lanes(),
        match prev {
            Some(q) => q.0 < view(old(dir)).minted && is_chunk((view(old(dir)).records)(q.0)),
            None => true,
        },
        match next {
            Some(q) => q.0 < view(old(dir)).minted && is_chunk((view(old(dir)).records)(q.0)),
            None => true,
        },
        link_canon(prev),
        link_canon(next),
    ensures
        view(final(dir)) == unlinked(view(old(dir)), lane, prev, next),
        view(final(dir)).cells == view(old(dir)).cells,
))]
fn unlink_partial<D: Directory>(
    dir: &mut D,
    lane: u64,
    prev: Option<PageId>,
    next: Option<PageId>,
) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_cells_relinked(view(dir));
    }
    match prev {
        Some(prev) => dir.set_link(prev, Link::Next(next)),
        None => dir.set_partial_head(lane, next),
    }
    if let Some(next) = next {
        dir.set_link(next, Link::Prev(prev));
    }
}

/// One of a partial list page's links, set anew.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) enum Link {
    Prev(Option<PageId>),
    Next(Option<PageId>),
}

/// Whether `len` extents are fewer than `count`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (len < count),
))]
fn below(len: usize, count: u32) -> bool {
    match u32::try_from(len) {
        Ok(len) => len < count,
        Err(_) => false,
    }
}

/// The partial list of `pool`'s chunk pages of `class`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == lane_of(pool, class),
))]
pub(super) fn lane(pool: Pool, class: ByteClass) -> u64 {
    u64::from(pool.id()) * ByteClass::CHUNK_CLASSES + class.lane()
}
