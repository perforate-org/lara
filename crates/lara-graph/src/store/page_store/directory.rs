//! The directory as [`PageStore`] keeps it in its memory: the minted count, the free list's head
//! and length and the partial lists' heads in the header, a 32-byte record per page in the
//! directory pages, and the link a freed slab extent holds in its first two bytes. The store
//! mirrors the minted count, the free list's length and the partial lists' heads in the heap and
//! reads them from there; it writes them through to the memory, for reopening.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). The memory is a row of bytes (`bytes`); the directory the
//! allocator sees (`allocator::model::DirView`) is what those bytes decode to, with the minted
//! count, the free list's length and the partial lists' heads the heap's (`store_view`). A
//! well-formed directory's free list length is its list's (`holds`), which [`PageStore::reserve`]
//! counts on to mint only the pages the free list cannot give. Proved: each [`Directory`] call
//! does to that directory what the allocator's proofs take it to do. A write changes its own field
//! alone: the header fields, the records and the slab links lie apart (`layout`'s placement), and
//! a field reads back as written. Taking a page fails, changing nothing, before the page ids run
//! out. [`PageStore::format`] leaves a well-formed directory with no pages and nothing allocated
//! (`is_formatted`). As the transactions' [`Allocator`], the store keeps `txn`'s specs: its
//! allocate and release are the allocator's, with the journal set aside (`swap_journal`). A sound
//! store's open journal notes extents it holds, each once (`noted`), so a journaled write that
//! fails gives them back with the transactions' own rollback (`txn::give_back`). Two different extents it holds lie apart
//! (`lemma_held_apart`): each inside its page, and two on one page of its one class at different
//! indexes. A held extent's bytes (`txn::contents`) are the memory's under it: allocating changes
//! none of them, and releasing none but the released extent's, its slab link included; a write
//! inside a held extent changes those bytes alone ([`PageStore::write`]).
//!
//! Trusted, not proved: that the memory reads back the bytes last written and keeps them as it
//! grows (`load`, `store`, `grow_for`, `begin`, `measure`, and for page data `overwrite`,
//! `Pages::read` and `Pages::read_array`), with nothing else writing it during an allocator call;
//! that a link, a record and a slab link read back as written and decode only to values an
//! encoding can hold, that a chunk record's link or state written in place changes that link or
//! state alone (`lemma_link_in_place`, `lemma_state_in_place`), that a state read alone is its
//! record's (`ChunkState::decode`), and that the heap's mirror of the heads reads back as set
//! (`head`, `set_head`) (checked by Kani: `links_round_trip`, `records_round_trip`,
//! `records_decode_canonically`, `links_set_in_place`, `states_decode_as_records`,
//! `states_set_in_place`, `slab_links_round_trip`, `heads_read_back`); `lemma_view`, which names
//! the directory a store holds; `lemma_names`, which names what a transaction sees of it and the
//! bytes of each extent it holds; and `lemma_serves`, which names the extents it hands out for a
//! class.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::allocator::batch::{added, keys};
#[cfg(verus_keep_ghost)]
use super::allocator::model::*;
use super::allocator::{Directory, Link};
use super::class::{read_slab_link, slab_link_bytes};
#[cfg(verus_keep_ghost)]
use super::journal::distinct;
use super::journal::{Journal, Settle};
use super::layout::HEADER_BYTES;
use super::layout::{data_start, record_start};
use super::record::Pool;
use super::record::{ChunkState, NEXT_AT, PREV_AT, PageRecord, STATE_AT, decode_link, encode_link};
use super::{
    AT_FREE_COUNT, AT_FREE_HEAD, AT_MINTED, AT_PARTIAL_HEADS, ByteClass, Extent, HEADS_BYTES,
    MAGIC, MAX_PAGES, PageId, PageStore, VERSION,
};
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, Region, WriteError};
use crate::store::txn::Allocator;
#[cfg(verus_keep_ghost)]
use crate::store::txn::{contents, held, keeps_contents, kept, serves, sound, token};
use crate::store::units::{ByteOffset, Overflow};
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
mod model;
#[cfg(verus_keep_ghost)]
use super::Slots;
#[cfg(verus_keep_ghost)]
use super::allocator::lemma_allocated;
#[cfg(verus_keep_ghost)]
use super::class::{CLASS_BYTES, CLASS_PER_PAGE, lemma_class, lemma_same_class, per};
#[cfg(verus_keep_ghost)]
use super::{extent_start, placed};
#[cfg(verus_keep_ghost)]
use model::*;
#[cfg(verus_keep_ghost)]
pub(crate) use model::{apart, bytes, lemma_write, window, written};

// --- the transactions' allocator ---------------------------------------------------------------

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Allocator for PageStore<M> {
    type Request = ByteClass;
    type Extent = Extent;
    type Error = WriteError;

    fn allocate(&mut self, class: ByteClass) -> Result<Extent, WriteError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (b0, m0, v0) = (bytes(self), self.minted as nat, view(self));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            lemma_serves();
            use_type_invariant(class);
        }
        // The journal is no part of the directory: set aside, it is the same after.
        let mut journal = Journal::closed();
        self.swap_journal(&mut journal);
        let pool = self.pool;
        let r = super::allocator::allocate(self, class, pool);
        self.swap_journal(&mut journal);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            let (b1, m1) = (bytes(self), self.minted as nat);
            assert forall|k: Key| allocated(v0).contains(k) implies #[trigger] contents(self, k) == contents(old(self), k) by {
                lemma_key_in_page(v0, k);
                lemma_key_bytes(b0, b1, m0, m1, k);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        if let Ok(extent) = r {
            self.journal.allocated(extent);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            lemma_names(&mid);
            lemma_bytes(&*self);
            lemma_bytes(&mid);
            assert(view(&*self) == view(&mid));
            assert forall|k: Key| #[trigger] contents(&*self, k) == contents(&mid, k) by {}
            if let Ok(extent) = r {
                lemma_noted_push(allocated(v0), allocated(view(&*self)), mid.journal.notes(), extent);
            }
        }
        r
    }

    fn release(&mut self, extent: Extent) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (b0, m0, v0) = (bytes(self), self.minted as nat, view(self));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            assert(v0.cells == decoded(b0, m0).cells);
        }
        let mut journal = Journal::closed();
        self.swap_journal(&mut journal);
        super::allocator::release(self, extent);
        self.swap_journal(&mut journal);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            let (b1, m1) = (bytes(self), self.minted as nat);
            assert(view(self).cells == decoded(b1, m1).cells);
            let x = key(extent);
            assert forall|k: Key| allocated(view(self)).contains(k) implies #[trigger] contents(self, k) == contents(old(self), k) by {
                lemma_key_in_page(v0, k);
                lemma_key_in_page(v0, x);
                let n = key_len(k);
                assert forall|g: u16| g < 256 && k.2 * n <= 16 * g < k.2 * n + n
                    implies #[trigger] (decoded(b1, m1).cells)((k.0, g)) == (decoded(b0, m0).cells)((k.0, g)) by {
                    if granule_in(extent, (k.0, g)) {
                        lemma_keys_apart(v0, k, x);
                        let (i, j) = (k.2 as int, x.2 as int);
                        assert(false) by (nonlinear_arith)
                            requires
                                i * n <= 16 * g < i * n + n,
                                j * n <= 16 * g < j * n + n,
                                i != j,
                                n > 0,
                        ;
                    }
                }
                lemma_key_bytes(b0, b1, m0, m1, k);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        self.journal.released(extent);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            lemma_names(&mid);
            lemma_bytes(&*self);
            lemma_bytes(&mid);
            assert(view(&*self) == view(&mid));
            assert forall|k: Key| #[trigger] contents(&*self, k) == contents(&mid, k) by {}
            lemma_noted_forget(allocated(v0), allocated(view(&*self)), old(self).journal.notes(), self.journal.notes(), extent);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> PageStore<M> {
    /// Swaps the store's journal with `journal`. The journal is no part of the directory: the
    /// store holds what it did, with the same bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            view(final(self)) == view(old(self)),
            bytes(final(self)) == bytes(old(self)),
            final(self).minted == old(self).minted,
            forall|k: Key| #[trigger] contents(final(self), k) == contents(old(self), k),
            final(self).journal == *old(journal),
            *final(journal) == old(self).journal,
    ))]
    #[inline]
    fn swap_journal(&mut self, journal: &mut Journal) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        core::mem::swap(&mut self.journal, journal);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            lemma_names(&before);
            lemma_bytes(&*self);
            lemma_bytes(&before);
            assert(view(&*self) == view(&before));
        }
    }

    /// Allocates an extent of `class`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(old(self)),
        ensures
            sound(final(self)),
            keeps_contents(old(self), final(self), held(old(self))),
            match r {
                Ok(e) => serves(class, e)
                    && !held(old(self)).contains(token(e))
                    && held(final(self)) == held(old(self)).insert(token(e)),
                Err(_) => held(final(self)) == held(old(self)),
            },
    ))]
    #[inline]
    pub(crate) fn allocate(&mut self, class: ByteClass) -> Result<Extent, WriteError> {
        Allocator::allocate(self, class)
    }

    /// Allocates `count` extents of `class`, batching the chunk-page record updates: all of
    /// them, or, on an error, none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(old(self)),
        ensures
            sound(final(self)),
            match r {
                Ok(out) => out@.len() == count && kept(final(self), out@),
                Err(_) => held(final(self)) == held(old(self)),
            },
    ))]
    pub(crate) fn allocate_many(
        &mut self,
        class: ByteClass,
        count: u32,
    ) -> Result<Vec<Extent>, WriteError> {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            use_type_invariant(class);
        }
        let mut journal = Journal::closed();
        self.swap_journal(&mut journal);
        let pool = self.pool;
        let r = super::allocator::allocate_many(self, class, pool, count);
        self.swap_journal(&mut journal);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
        }
        let extents = r?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost a0 = allocated(view(old(self)));
            let ghost a1 = allocated(view(self));
            let ghost v1 = view(self);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(extents@.take(0) =~= Seq::<Extent>::empty());
            assert(a0.union(keys(Seq::<Extent>::empty())) =~= a0);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= extents@.len(),
                view(self) == v1,
                added(a0, a1, extents@, class),
                noted(a0.union(keys(extents@.take(i as int))), self.journal.notes()),
            decreases extents@.len() - i,
        ))]
        while i < extents.len() {
            if let Some(&extent) = extents.get(i) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost n = self.journal.notes();
                    let ghost mid = *self;
                }
                self.journal.allocated(extent);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_bytes(&*self);
                    lemma_bytes(&mid);
                    assert(view(&*self) == view(&mid));
                    let a = a0.union(keys(extents@.take(i as int)));
                    let b = a0.union(keys(extents@.take(i + 1)));
                    assert(extent == extents@[i as int]);
                    assert(!a.contains(key(extent))) by {
                        if a.contains(key(extent)) && !a0.contains(key(extent)) {
                            let j = choose|j: int| 0 <= j < extents@.take(i as int).len() && key(#[trigger] extents@.take(i as int)[j]) == key(extent);
                            assert(extents@.take(i as int)[j] == extents@[j]);
                        }
                    }
                    assert(b =~= a.insert(key(extent))) by {
                        assert forall|k: Key| b.contains(k) implies a.insert(key(extent)).contains(k) by {
                            if !a0.contains(k) {
                                let j = choose|j: int| 0 <= j < extents@.take(i + 1).len() && key(#[trigger] extents@.take(i + 1)[j]) == k;
                                if j < i {
                                    assert(extents@.take(i as int)[j] == extents@[j]);
                                }
                            }
                        }
                        assert forall|k: Key| a.insert(key(extent)).contains(k) implies b.contains(k) by {
                            if k == key(extent) {
                                assert(extents@.take(i + 1)[i as int] == extent);
                            } else if !a0.contains(k) {
                                let j = choose|j: int| 0 <= j < extents@.take(i as int).len() && key(#[trigger] extents@.take(i as int)[j]) == k;
                                assert(extents@.take(i + 1)[j] == extents@[j]);
                            }
                        }
                    }
                    lemma_noted_push(a, b, n, extent);
                }
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(extents@.take(extents@.len() as int) =~= extents@);
            assert(a0.union(keys(extents@)) == a1);
            lemma_names(&*self);
            assert forall|j: int| 0 <= j < extents@.len() implies a1.contains(key(#[trigger] extents@[j])) by {
                assert(keys(extents@).contains(key(extents@[j])));
            }
        }
        Ok(extents)
    }

    /// Notes every extent allocated from now on, until [`Self::settle`].
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(old(self)),
        ensures
            sound(final(self)),
            held(final(self)) == held(old(self)),
            keeps_contents(old(self), final(self), held(old(self))),
    ))]
    pub(super) fn journal(&mut self) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        self.journal.open();
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            lemma_names(&mid);
            lemma_bytes(&*self);
            lemma_bytes(&mid);
            assert(view(&*self) == view(&mid));
        }
    }

    /// Stops noting allocations; with [`Settle::GiveBack`], releases every extent allocated
    /// since [`Self::journal`] and still held, so that the store holds what it did then: the
    /// transactions' own rollback (`txn::give_back`).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(old(self)),
        ensures
            sound(final(self)),
    ))]
    pub(super) fn settle(&mut self, settle: Settle) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        let mut held = self.journal.close();
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
            lemma_names(&mid);
            lemma_bytes(&*self);
            lemma_bytes(&mid);
            assert(view(&*self) == view(&mid));
        }
        match settle {
            Settle::Keep => {}
            Settle::GiveBack => crate::store::txn::give_back(self, &mut held),
        }
    }
}

// --- the memory ----------------------------------------------------------------------------------

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> PageStore<M> {
    /// Writes `data` at `at`, inside an extent the store holds. Never grows memory. It changes
    /// those bytes alone, so neither the directory's well-formedness nor what the store holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(old(self)),
            exists|e: Extent| #[trigger] held(old(self)).contains(token(e)) && within(e, at.spec_get() as int, data@.len()),
        ensures
            bytes(final(self)) == written(bytes(old(self)), at.spec_get() as int, data@),
            sound(final(self)),
            held(final(self)) == held(old(self)),
    ))]
    pub(crate) fn write(&mut self, at: ByteOffset, data: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost e = choose|e: Extent| #[trigger] held(self).contains(token(e)) && within(e, at.spec_get() as int, data@.len());
            let ghost v0 = view(self);
            let ghost b0 = bytes(self);
            let ghost h0 = held(self);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(self);
            lemma_view(self);
        }
        self.overwrite(at, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(self);
            lemma_view(self);
            lemma_write_held(v0, view(self), e, at.spec_get() as int, data@, b0, self.minted as nat, mirrored(self.heads@), self.free as nat);
        }
    }

    /// Writes `data` at `at`. Trusted: it changes those bytes alone.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            bytes(final(self)) == written(bytes(old(self)), at.spec_get() as int, data@),
            final(self).minted == old(self).minted,
            final(self).free == old(self).free,
            final(self).heads == old(self).heads,
            final(self).journal == old(self).journal,
    ))]
    fn overwrite(&mut self, at: ByteOffset, data: &[u8]) {
        Region::new(&self.memory).overwrite(at, data);
    }

    /// Formats `memory` as an empty store, whatever it held: every header field is written, and
    /// nothing past the header is read before it is written. Constant time.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(s) ==> s.is_formatted(),
    ))]
    pub(crate) fn format(memory: M) -> Result<Self, WriteError> {
        let mut store = Self {
            memory,
            minted: 0,
            free: 0,
            room: 0,
            pool: Pool::Edges,
            heads: [0; HEADS_BYTES],
            journal: Journal::closed(),
        };
        store.begin()?;
        store.store(AT_MINTED, minted_bytes(0));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(&store);
        }
        let none = encode_link(None);
        store.store(AT_FREE_HEAD, none);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_write_free_head(b, none@, 0);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(&store);
        }
        let empty = free_bytes(0);
        store.store(AT_FREE_COUNT, empty);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_write_free_count(b, empty@, 0);
        }
        let mut lane = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                lane <= lanes(),
                store.minted == 0,
                store.free == 0,
                super::record::link_of(none@) == None::<PageId>,
                view(&store).free_head == None::<PageId>,
                forall|l: u64| l < lane ==> #[trigger] (view(&store).heads)(l) == None::<PageId>,
                forall|l: u64| l >= lanes() ==> #[trigger] (view(&store).heads)(l) == None::<PageId>,
            decreases lanes() - lane,
        ))]
        while lane < Pool::COUNT * ByteClass::CHUNK_CLASSES {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost b = bytes(&store);
                let ghost h = view(&store).heads;
            }
            store.store(AT_PARTIAL_HEADS + 4 * lane, none);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost c = store.heads@;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_bytes(&store);
            }
            set_head(&mut store.heads, lane, none);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_bytes(&store);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_write_head(b, lane, none@, 0);
                assert(c.len() == 4 * lanes());
                assert(mirrored(c) == h);
                lemma_mirror_set(c, lane, none@);
                assert(view(&store).heads == put(h, lane, None::<PageId>));
            }
            lane += 1;
        }
        store.measure();
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_formatted(&store);
        }
        Ok(store)
    }

    /// Writes the magic and the version, and grows the memory to hold the header. Trusted: it
    /// keeps the minted count.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).minted == old(self).minted,
            final(self).free == old(self).free,
            final(self).heads == old(self).heads,
            final(self).journal == old(self).journal,
    ))]
    fn begin(&mut self) -> Result<(), WriteError> {
        let region = Region::new(&self.memory);
        let [m0, m1, m2] = MAGIC;
        region.write(ByteOffset::new(0), &[m0, m1, m2, VERSION])?;
        region.reserve(ByteOffset::new(HEADER_BYTES))
    }

    /// Recomputes the pages the memory holds. Trusted: it changes neither the memory nor the
    /// minted count.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            bytes(final(self)) == bytes(old(self)),
            final(self).minted == old(self).minted,
            final(self).free == old(self).free,
            final(self).heads == old(self).heads,
            final(self).journal == old(self).journal,
    ))]
    fn measure(&mut self) {
        self.measure_room();
    }

    /// `N` bytes at `at`. Trusted: the memory reads back what was last written.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == window(bytes(self), at as int, N as nat),
    ))]
    #[expect(clippy::inline_always, reason = "every directory read; see `record`")]
    #[inline(always)]
    fn load<const N: usize>(&self, at: u64) -> [u8; N] {
        Region::new(&self.memory).read_array(ByteOffset::new(at))
    }

    /// Writes `data` at `at`, inside the memory. Trusted: it changes those bytes alone.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            bytes(final(self)) == written(bytes(old(self)), at as int, data@),
            final(self).minted == old(self).minted,
            final(self).free == old(self).free,
            final(self).heads == old(self).heads,
            final(self).journal == old(self).journal,
    ))]
    #[inline]
    fn store<const N: usize>(&mut self, at: u64, data: [u8; N]) {
        Region::new(&self.memory).overwrite(ByteOffset::new(at), &data);
    }

    /// Grows the memory to hold the first `end` data pages. Trusted: growing keeps every byte.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            bytes(final(self)) == bytes(old(self)),
            final(self).minted == old(self).minted,
            final(self).free == old(self).free,
            final(self).heads == old(self).heads,
            final(self).journal == old(self).journal,
    ))]
    fn grow_for(&mut self, end: u32) -> Result<(), WriteError> {
        Region::new(&self.memory).reserve(PageId(end).offset())?;
        self.measure();
        Ok(())
    }

    /// Grows the memory so that `pages` more pages can be taken without growing it: after
    /// this, allocations that take at most `pages` pages cannot fail. The free list's pages come
    /// first, so only those beyond it are minted, and the memory grows only for them: on the IC,
    /// stable memory never shrinks. Changes no state.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            bytes(final(self)) == bytes(old(self)),
            final(self).spec_minted() == old(self).spec_minted(),
            final(self).spec_free() == old(self).spec_free(),
            final(self).spec_heads() == old(self).spec_heads(),
            r is Ok ==> old(self).spec_minted() + pages - old(self).spec_free() <= MAX_PAGES,
    ))]
    #[inline]
    pub(crate) fn reserve(&mut self, pages: u32) -> Result<(), WriteError> {
        self.reserve_minted(pages.saturating_sub(self.free))
    }

    /// Grows the memory so that `pages` pages can be minted without growing it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            bytes(final(self)) == bytes(old(self)),
            final(self).minted == old(self).minted,
            final(self).free == old(self).free,
            final(self).heads == old(self).heads,
            r is Ok ==> old(self).minted + pages <= MAX_PAGES,
    ))]
    #[inline]
    fn reserve_minted(&mut self, pages: u32) -> Result<(), WriteError> {
        // Beyond the page ids an extent can name, nothing more is taken.
        let end = match self.minted.checked_add(pages) {
            Some(end) if end <= MAX_PAGES => end,
            _ => return Err(too_many()),
        };
        if end > self.room {
            self.grow_for(end)?;
        }
        Ok(())
    }
}

/// The error for more pages than an extent can name.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn too_many() -> WriteError {
    WriteError::Overflow(Overflow)
}

/// The free page count's bytes.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
const fn free_bytes(free: u32) -> [u8; 4] {
    free.to_le_bytes()
}

/// The minted count's bytes.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
const fn minted_bytes(minted: u32) -> [u8; 4] {
    minted.to_le_bytes()
}

/// Where extent `index` of the 16-byte class in `page` starts: its link, when freed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        index < 256,
    ensures
        r == link_spec(page.0, index),
))]
fn link_at(page: PageId, index: u16) -> u64 {
    data_start(page.0) + u64::from(index) * 16
}

/// Partial list `lane`'s head in the heap's mirror. Trusted, checked by Kani (`heads_read_back`):
/// its four bytes.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        lane < lanes(),
    ensures
        r@ == heads@.subrange(4 * lane as int, 4 * lane as int + 4),
))]
#[inline]
fn head(heads: &[u8; HEADS_BYTES], lane: u64) -> [u8; 4] {
    let at = usize::try_from(4 * lane).unwrap_or(usize::MAX);
    heads
        .get(at..at.saturating_add(4))
        .and_then(|b| <[u8; 4]>::try_from(b).ok())
        .unwrap_or_else(|| corrupt("partial list lane"))
}

/// Sets partial list `lane`'s head in the heap's mirror. Trusted, checked by Kani
/// (`heads_read_back`): its four bytes alone change.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        lane < lanes(),
    ensures
        final(heads)@ == mirror_set(old(heads)@, lane, data@),
))]
#[inline]
fn set_head(heads: &mut [u8; HEADS_BYTES], lane: u64, data: [u8; 4]) {
    let at = usize::try_from(4 * lane).unwrap_or(usize::MAX);
    match heads.get_mut(at..at.saturating_add(4)) {
        Some(slot) => slot.copy_from_slice(&data),
        None => corrupt("partial list lane"),
    }
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// A head set in the mirror reads back as set, and the others as they were.
    #[kani::proof]
    fn heads_read_back() {
        let mut heads: [u8; HEADS_BYTES] = kani::any();
        let before = heads;
        let lane: u64 = kani::any::<u64>() % 26;
        let data: [u8; 4] = kani::any();
        assert_eq!(
            head(&heads, lane),
            [0, 1, 2, 3].map(|i| before[4 * lane as usize + i])
        );
        set_head(&mut heads, lane, data);
        assert_eq!(head(&heads, lane), data);
        let other: usize = kani::any::<usize>() % HEADS_BYTES;
        kani::assume(other / 4 != lane as usize);
        assert_eq!(heads[other], before[other]);
    }
}

// --- the directory -------------------------------------------------------------------------------

#[cfg(verus_keep_ghost)]
verus! {

broadcast use lemma_view;

impl<M: Memory> PageStore<M> {
    /// Pages ever taken from the memory.
    pub(crate) closed spec fn spec_minted(&self) -> nat {
        self.minted as nat
    }

    pub(crate) closed spec fn spec_free(&self) -> nat {
        self.free as nat
    }

    /// The heap's mirror of the partial lists' heads.
    pub(crate) closed spec fn spec_heads(&self) -> Seq<u8> {
        self.heads@
    }

    /// The store is empty and well formed: no pages, no extents.
    pub(crate) closed spec fn is_formatted(&self) -> bool {
        &&& view(self).minted == 0
        &&& valid(view(self))
        &&& allocated(view(self)) == ISet::<Key>::empty()
    }
}

/// Every extent an open journal notes is one of `a`, each once.
pub(super) open spec fn noted(a: ISet<Key>, notes: Option<Seq<Extent>>) -> bool {
    match notes {
        Some(n) => distinct(n) && forall|i: int| 0 <= i < n.len() ==> a.contains(key(#[trigger] n[i])),
        None => true,
    }
}

/// Noting an extent just allocated keeps the journal noted.
proof fn lemma_noted_push(a0: ISet<Key>, a1: ISet<Key>, notes: Option<Seq<Extent>>, e: Extent)
    requires
        noted(a0, notes),
        !a0.contains(key(e)),
        a1 == a0.insert(key(e)),
    ensures
        noted(a1, match notes {
            Some(s) => Some(s.push(e)),
            None => None::<Seq<Extent>>,
        }),
{
    if let Some(s) = notes {
        let t = s.push(e);
        assert forall|i: int| 0 <= i < t.len() implies a1.contains(key(#[trigger] t[i])) by {
            if i < s.len() {
                assert(t[i] == s[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies key(#[trigger] t[i]) != key(#[trigger] t[j]) by {
            assert(t[i] == s[i]);
            if j == s.len() {
                assert(a0.contains(key(s[i])));
            } else {
                assert(t[j] == s[j]);
            }
        }
    }
}

/// Forgetting an extent just released keeps the journal noted.
proof fn lemma_noted_forget(a0: ISet<Key>, a1: ISet<Key>, before: Option<Seq<Extent>>, after: Option<Seq<Extent>>, e: Extent)
    requires
        noted(a0, before),
        a1 == a0.remove(key(e)),
        match (before, after) {
            (Some(s), Some(t)) => distinct(t)
                && (forall|i: int| 0 <= i < t.len() ==> key(#[trigger] t[i]) != key(e)
                    && exists|j: int| 0 <= j < s.len() && s[j] == t[i]),
            (None, None) => true,
            _ => false,
        },
    ensures
        noted(a1, after),
{
    if let (Some(s), Some(t)) = (before, after) {
        assert forall|i: int| 0 <= i < t.len() implies a1.contains(key(#[trigger] t[i])) by {
            let j = choose|j: int| 0 <= j < s.len() && s[j] == t[i];
            assert(a0.contains(key(s[j])));
        }
    }
}

/// Names what a transaction sees of the store: its directory, well formed, and the extents it
/// has handed out. Trusted: a definition, as `lemma_view` is.
#[verifier::external_body]
proof fn lemma_names<M: Memory>(s: &PageStore<M>)
    ensures
        sound(s) == (valid(view(s)) && noted(allocated(view(s)), s.journal.notes())),
        held(s) == allocated(view(s)),
        forall|e: Extent| #[trigger] token(e) == key(e),
        forall|k: Key| #[trigger] contents(s, k) == window(bytes(s), key_start(k), key_len(k) as nat),
{
}

/// Names which extents the store hands out for a class: that class's, starting at a multiple of
/// its bytes. Trusted: a definition, as `lemma_names` is.
#[verifier::external_body]
pub(super) proof fn lemma_serves()
    ensures
        forall|c: ByteClass, e: Extent| #[trigger] serves(c, e) == (e.spec_class() == c && placed(e)),
{
}

/// Two different extents the store holds lie apart: each lies inside its page, and two on one
/// page are of its one class at different indexes.
pub(crate) proof fn lemma_held_apart<M: Memory>(s: &PageStore<M>, a: Extent, b: Extent)
    requires
        sound(s),
        placed(a),
        placed(b),
        held(s).contains(token(a)),
        held(s).contains(token(b)),
        token(a) != token(b),
    ensures
        apart(extent_start(a), a.spec_len() as int, extent_start(b), b.spec_len() as int),
{
    lemma_names(s);
    let v = view(s);
    let w = choose|w: Lists| holds(v, w);
    lemma_in_page(v, w, a);
    lemma_in_page(v, w, b);
    let (p, q) = (a.spec_page().spec_get(), b.spec_page().spec_get());
    if p < q {
        super::layout::lemma_data_apart(p, q);
        super::layout::lemma_slots_apart(super::layout::data_slot(p), super::layout::data_slot(q));
    } else if q < p {
        super::layout::lemma_data_apart(q, p);
        super::layout::lemma_slots_apart(super::layout::data_slot(q), super::layout::data_slot(p));
    } else {
        // One page holds one class: the extents differ in their index.
        let (x, y, n) = (a.spec_start() as int, b.spec_start() as int, a.spec_len() as int);
        assert(a.spec_class().spec_id() == b.spec_class().spec_id());
        lemma_same_class(a.spec_class(), b.spec_class());
        assert(x / n != y / n);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, n);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y, n);
        assert(x + n <= y || y + n <= x) by (nonlinear_arith)
            requires
                n > 0,
                x == n * (x / n),
                y == n * (y / n),
                x / n != y / n,
        ;
    }
}

/// An extent the store holds is on a page it has taken: one whose id is never `u32::MAX`.
pub(crate) proof fn lemma_held_page<M: Memory>(s: &PageStore<M>, e: Extent)
    requires
        sound(s),
        held(s).contains(token(e)),
    ensures
        e.spec_page().spec_get() < u32::MAX,
{
    lemma_names(s);
    assert(owns(view(s), (choose|w: Lists| holds(view(s), w)).slabs, key(e)));
}

/// An extent a well-formed directory has handed out lies inside its page, its class's bytes from
/// its index on.
proof fn lemma_key_in_page(v: DirView, k: Key)
    requires
        valid(v),
        allocated(v).contains(k),
    ensures
        key_len(k) > 0,
        k.2 * key_len(k) + key_len(k) <= 4096,
{
    let w = choose|w: Lists| holds(v, w);
    let n = key_len(k);
    assert(owns(v, w.slabs, k));
    match (v.records)(k.0) {
        PageRecord::Whole => {
            assert(CLASS_BYTES[13] == 4096);
            let id = k.1;
            assert(id & 15 == 13) by (bit_vector)
                requires
                    id == 13,
            ;
        },
        PageRecord::Chunk { class, slots, .. } => {
            assert(page_ok(v, k.0, (w.slabs)(k.0), false));
            lemma_class(class);
            assert(k.2 < per(class));
            assert(n == super::class::bytes(class));
            let (i, p) = (k.2 as int, per(class) as int);
            assert(i * n + n <= p * n) by (nonlinear_arith)
                requires
                    0 <= i < p,
                    n > 0,
            ;
        },
        PageRecord::Free { .. } => {},
    }
}

/// Two different extents a well-formed directory has handed out on one page are of its one class
/// at different indexes.
proof fn lemma_keys_apart(v: DirView, a: Key, b: Key)
    requires
        valid(v),
        allocated(v).contains(a),
        allocated(v).contains(b),
        a.0 == b.0,
        a != b,
    ensures
        a.1 == b.1,
        a.2 != b.2,
{
    let w = choose|w: Lists| holds(v, w);
    assert(owns(v, w.slabs, a));
    assert(owns(v, w.slabs, b));
}

/// A whole-page extent the store holds, or one of a page's bytes, is its page whole, as
/// [`Extent::whole`] makes it.
pub(crate) proof fn lemma_held_whole<M: Memory>(s: &PageStore<M>, e: Extent)
    requires
        sound(s),
        held(s).contains(token(e)),
        e.spec_class().spec_id() == 13 || e.spec_len() >= 4096,
        placed(e),
    ensures
        token(e) == token(super::whole_spec(e.spec_page())),
        e.spec_class().spec_id() == 13,
        extent_start(e) == super::page_start(e.spec_page()),
{
    lemma_names(s);
    super::lemma_whole(e.spec_page());
    let v = view(s);
    let w = choose|w: Lists| holds(v, w);
    let k = key(e);
    assert(owns(v, w.slabs, k));
    if let PageRecord::Chunk { class, .. } = (v.records)(k.0) {
        assert(page_ok(v, k.0, (w.slabs)(k.0), false));
        lemma_class(class);
        lemma_same_class(class, e.spec_class());
        assert(super::class::bytes(class) * 2 <= 4096) by (nonlinear_arith)
            requires
                2 <= per(class),
                per(class) * super::class::bytes(class) <= 4096,
        ;
    }
    lemma_key_in_page(v, k);
    let id = e.spec_class().spec_id();
    assert(id & 15 == 13) by (bit_vector)
        requires
            id == 13,
    ;
    assert(CLASS_BYTES[13] == 4096);
    let start = e.spec_start() as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(start, 4096);
}

/// Bytes inside an extent whose contents stayed are as they were.
pub(crate) proof fn lemma_kept_within<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, e: Extent, at: int, n: nat)
    requires
        within(e, at, n),
        contents(s1, token(e)) == contents(s0, token(e)),
    ensures
        window(bytes(s1), at, n) == window(bytes(s0), at, n),
{
    lemma_names(s0);
    lemma_names(s1);
    lemma_key_of(e);
    let k = key(e);
    let (w0, w1) = (contents(s0, k), contents(s1, k));
    assert forall|i: int| 0 <= i < n implies #[trigger] window(bytes(s1), at, n)[i] == window(bytes(s0), at, n)[i] by {
        let j = at + i - extent_start(e);
        assert(w1[j] == w0[j]);
    }
    assert(window(bytes(s1), at, n) =~= window(bytes(s0), at, n));
}

/// A placed extent's key starts where the extent does and spans its bytes.
proof fn lemma_key_of(e: Extent)
    requires
        placed(e),
    ensures
        key_start(key(e)) == extent_start(e),
        key_len(key(e)) == e.spec_len(),
{
    let k = key(e);
    let len = e.spec_len() as int;
    let start = e.spec_start() as int;
    super::class::lemma_bytes(e.spec_class());
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(start, len);
    assert(key_len(k) == len);
    assert(k.2 as int == start / len) by {
        let q = start / len;
        assert(0 <= q <= start) by (nonlinear_arith)
            requires
                start == len * q + start % len,
                0 <= start % len,
                len >= 16,
                start >= 0,
        ;
    }
    assert(k.2 * len == start) by (nonlinear_arith)
        requires
            start == len * (start / len) + start % len,
            start % len == 0,
            k.2 == start / len,
    ;
}

/// A placed extent whose bytes stayed keeps its contents.
pub(crate) proof fn lemma_window_kept<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, e: Extent)
    requires
        placed(e),
        window(bytes(s1), extent_start(e), e.spec_len() as nat) == window(bytes(s0), extent_start(e), e.spec_len() as nat),
    ensures
        contents(s1, token(e)) == contents(s0, token(e)),
{
    lemma_names(s0);
    lemma_names(s1);
    lemma_key_of(e);
}

/// A write that lies apart from a placed extent keeps that extent's contents.
pub(crate) proof fn lemma_write_apart<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, e: Extent, at: int, data: Seq<u8>)
    requires
        placed(e),
        bytes(s1) == written(bytes(s0), at, data),
        apart(at, data.len() as int, extent_start(e), e.spec_len() as int),
    ensures
        contents(s1, token(e)) == contents(s0, token(e)),
{
    lemma_names(s0);
    lemma_names(s1);
    lemma_key_of(e);
    let k = key(e);
    assert(contents(s1, k) =~= contents(s0, k));
}

/// `n` bytes from `at` lie inside extent `e`, which starts where its class says.
pub(crate) open spec fn within(e: Extent, at: int, n: nat) -> bool {
    &&& placed(e)
    &&& extent_start(e) <= at
    &&& at + n <= extent_start(e) + e.spec_len()
}

/// A write inside an extent a well-formed directory has handed out leaves it well formed, with
/// the same extents handed out: it can change only that page's slab links, and a slab page's
/// list never passes through an extent in use.
proof fn lemma_write_held(
    v0: DirView,
    v1: DirView,
    e: Extent,
    at: int,
    data: Seq<u8>,
    b: spec_fn(int) -> u8,
    m: nat,
    h: spec_fn(u64) -> Option<PageId>,
    f: nat,
)
    requires
        valid(v0),
        allocated(v0).contains(key(e)),
        within(e, at, data.len()),
        v0 == (DirView { heads: h, free_count: f, ..decoded(b, m) }),
        v1 == (DirView { heads: h, free_count: f, ..decoded(written(b, at, data), m) }),
    ensures
        valid(v1),
        allocated(v1) == allocated(v0),
{
    let w = choose|w: Lists| holds(v0, w);
    let p = e.spec_page().spec_get();
    lemma_in_page(v0, w, e);
    lemma_write_data(b, p, at, data, m);
    assert(v1.records == v0.records && v1.heads == v0.heads);
    assert(free_chain(v1, w.free));
    assert forall|l: u64| l < lanes() implies lane_chain(v1, l, #[trigger] (w.lanes)(l), None) by {
        assert(lane_chain(v0, l, (w.lanes)(l), None));
    }
    assert forall|q: u32| q < v1.minted implies #[trigger] filed(v1, w, q) by {
        assert(filed(v0, w, q));
    }
    // Only an extent's own slab link can change, and a slab's list never holds one in use.
    assert forall|q: u32| q < v1.minted implies page_ok(v1, q, #[trigger] (w.slabs)(q), false) by {
        assert(page_ok(v0, q, (w.slabs)(q), false));
        match (v0.records)(q) {
            PageRecord::Chunk { class, slots, used, .. } => match slots {
                Slots::Slab { head, bump } => {
                    let free = (w.slabs)(q);
                    assert forall|k: int| 0 <= k < free.len() implies #[trigger] (v1.links)((q, free[k]))
                        == (v0.links)((q, free[k])) by {
                        if q == p {
                            assert(owns(v0, w.slabs, key(e)));
                            lemma_same_class(class, e.spec_class());
                            lemma_class(class);
                            assert(e.spec_len() == 16) by {
                                assert(CLASS_BYTES[0] == 16);
                            }
                            let i = e.spec_start() as int / 16;
                            assert(!free.contains(i as u16));
                            assert(free[k] != i);
                            assert(e.spec_start() as int == 16 * i);
                            assert(apart(link_spec(p, free[k]), 2, at, data.len() as int));
                        }
                    }
                    assert(slab_chain(v1, q, head, bump, free));
                },
                _ => {},
            },
            _ => {},
        }
    }
    assert(holds(v1, w));
    lemma_allocated(v0, w);
    lemma_allocated(v1, w);
    assert(allocated_with(v1, w.slabs) =~= allocated_with(v0, w.slabs));
}

/// An extent the store holds lies inside its page.
proof fn lemma_in_page(v: DirView, w: Lists, e: Extent)
    requires
        holds(v, w),
        w == choose|w: Lists| holds(v, w),
        placed(e),
        allocated(v).contains(key(e)),
    ensures
        e.spec_len() > 0,
        e.spec_start() + e.spec_len() <= 4096,
{
    let k = key(e);
    let (x, n) = (e.spec_start() as int, e.spec_len() as int);
    assert(owns(v, w.slabs, k));
    match (v.records)(k.0) {
        PageRecord::Whole => {
            assert(CLASS_BYTES[13] == 4096);
            let id = e.spec_class().spec_id();
            assert(id & 15 == 13) by (bit_vector)
                requires
                    id == 13,
            ;
            assert(x / 4096 == 0);
        },
        PageRecord::Chunk { class, slots, .. } => {
            assert(page_ok(v, k.0, (w.slabs)(k.0), false));
            lemma_same_class(class, e.spec_class());
            lemma_class(class);
            assert(CLASS_PER_PAGE[0] == 256);
            assert(k.2 < per(class));
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, n);
            assert(x + n <= per(class) * n) by (nonlinear_arith)
                requires
                    n > 0,
                    x == n * (x / n),
                    0 <= x / n < per(class),
            ;
        },
        PageRecord::Free { .. } => {},
    }
}

proof fn lemma_formatted<M: Memory>(s: &PageStore<M>)
    requires
        view(s).minted == 0,
        view(s).free_head == None::<PageId>,
        view(s).free_count == 0,
        forall|l: u64| #[trigger] (view(s).heads)(l) == None::<PageId>,
    ensures
        s.is_formatted(),
{
    let v = view(s);
    let w = Lists { free: Seq::empty(), lanes: |l: u64| Seq::empty(), slabs: |p: u32| Seq::empty() };
    assert(holds(v, w));
    assert(allocated(v) =~= ISet::<Key>::empty());
}

} // verus!

/// Each call one read or write of the header, a directory record or a slab link.
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Directory for PageStore<M> {
    /// Always inlined: every allocation and release reads one or more, and as a call it cost each
    /// insert about 2 % (`small_insert_*`).
    #[expect(clippy::inline_always, reason = "measured: see the doc")]
    #[inline(always)]
    fn record(&self, page: PageId) -> PageRecord {
        if page.0 >= self.minted {
            corrupt("page beyond the minted range");
        }
        PageRecord::decode(self.load(record_start(page.0)))
    }

    fn set_record(&mut self, page: PageId, record: PageRecord) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(self);
        }
        let data = record.encode();
        self.store(record_start(page.0), data);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_write_record(b, page.0, data@, self.minted as nat);
        }
    }

    /// Always inlined, as `record` is.
    #[expect(clippy::inline_always, reason = "measured: see `record`")]
    #[inline(always)]
    fn state(&self, page: PageId, class: ByteClass) -> Option<ChunkState> {
        if page.0 >= self.minted {
            corrupt("page beyond the minted range");
        }
        ChunkState::decode(self.load(record_start(page.0)), class)
    }

    fn set_state(&mut self, page: PageId, state: ChunkState) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(self);
        }
        let data = state.encode();
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_record_start_bound(page.0);
        }
        self.store(record_start(page.0) + STATE_AT, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_write_record_state(b, page.0, state, data@, self.minted as nat);
        }
    }

    fn set_link(&mut self, page: PageId, link: Link) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(self);
        }
        let (at, to) = match link {
            Link::Prev(to) => (PREV_AT, to),
            Link::Next(to) => (NEXT_AT, to),
        };
        let data = encode_link(to);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_record_start_bound(page.0);
        }
        self.store(record_start(page.0) + at, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_write_record_link(b, page.0, at as int, data@, self.minted as nat);
        }
    }

    fn free_head(&self) -> Option<PageId> {
        decode_link(self.load(AT_FREE_HEAD))
    }

    /// From the heap's mirror.
    fn free_pages(&self) -> u32 {
        self.free
    }

    /// The head written to the memory; the count to the heap's mirror and through to the memory.
    fn set_free_list(&mut self, head: Option<PageId>, count: u32) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(self);
        }
        let data = encode_link(head);
        self.store(AT_FREE_HEAD, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_write_free_head(b, data@, self.minted as nat);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b1 = bytes(self);
        }
        let counted = free_bytes(count);
        self.store(AT_FREE_COUNT, counted);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_write_free_count(b1, counted@, self.minted as nat);
            lemma_bytes(self);
        }
        self.free = count;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_bytes(self);
        }
    }

    /// From the heap's mirror.
    fn partial_head(&self, lane: u64) -> Option<PageId> {
        decode_link(head(&self.heads, lane))
    }

    /// Written to the heap's mirror and through to the memory.
    fn set_partial_head(&mut self, lane: u64, head: Option<PageId>) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(self);
            let ghost c = self.heads@;
        }
        let data = encode_link(head);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_bytes(self);
        }
        set_head(&mut self.heads, lane, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_bytes(self);
        }
        self.store(AT_PARTIAL_HEADS + 4 * lane, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = self.minted as nat;
            assert(c.len() == 4 * lanes());
            lemma_write_head(b, lane, data@, m);
            lemma_mirror_set(c, lane, data@);
            assert(self.heads@ == mirror_set(c, lane, data@));
            assert(bytes(self) == written(b, head_spec(lane), data@));
            assert(view(self) == DirView { heads: mirrored(mirror_set(c, lane, data@)), free_count: self.free as nat, ..decoded(written(b, head_spec(lane), data@), m) });
        }
    }

    fn mint(&mut self) -> Result<PageId, WriteError> {
        let page = PageId(self.minted);
        self.reserve_minted(1)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(self);
        }

        let next = self.minted + 1;
        let data = minted_bytes(next);
        self.store(AT_MINTED, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_bytes(self);
        }
        self.minted = next;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_bytes(self);
            lemma_write_minted(b, data@, self.minted as nat);
            assert(MAX_PAGES == 1073741824u32) by (compute);
        }
        Ok(page)
    }

    fn slab_link(&self, page: PageId, index: u16) -> Option<u16> {
        read_slab_link(self.load(link_at(page, index)))
    }

    fn set_slab_link(&mut self, page: PageId, index: u16, link: Option<u16>) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(self);
        }
        let data = slab_link_bytes(link);
        self.store(link_at(page, index), data);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_write_link(b, page.0, index, data@, self.minted as nat);
        }
    }
}
