//! The directory as [`PageStore`] keeps it in its memory: the minted count, the free list's and
//! the partial lists' heads in the header, a 32-byte record per page in the directory pages, and
//! the link a freed slab extent holds in its first two bytes.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). The memory is a row of bytes (`bytes`); the directory the
//! allocator sees (`allocator::model::DirView`) is what those bytes decode to (`store_view`).
//! Proved: each [`Directory`] call does to that directory what the allocator's proofs take it to
//! do. A write changes its own field alone: the header fields, the records and the slab links lie
//! apart (`layout`'s placement), and a field reads back as written. Taking a page fails, changing
//! nothing, before the page ids run out. [`PageStore::format`] leaves a well-formed directory with
//! no pages and nothing allocated (`is_formatted`). As the transactions' [`Allocator`], the store
//! keeps `txn`'s specs: its allocate and release are the allocator's. Two different extents it
//! holds lie apart (`lemma_held_apart`): each inside its page, and two on one page of its one
//! class at different indexes.
//!
//! Trusted, not proved: that the memory reads back the bytes last written and keeps them as it
//! grows (`load`, `store`, `grow_for`, `begin`, `measure`, and for page data
//! [`PageStore::write`] and `Pages::read_array`), with nothing else writing it during an
//! allocator call; that a link, a record and a slab link read back as written and decode only to
//! values an encoding can hold (checked by Kani: `links_round_trip`, `records_round_trip`,
//! `records_decode_canonically`, `slab_links_round_trip`); `lemma_view`, which names the
//! directory a store holds; `lemma_names`, which names what a transaction sees of it; and
//! `lemma_serves`, which names the extents it hands out for a class.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::allocator::Directory;
#[cfg(verus_keep_ghost)]
use super::allocator::model::*;
use super::class::{read_slab_link, slab_link_bytes};
use super::layout::HEADER_BYTES;
use super::layout::{data_start, record_start};
use super::record::Pool;
use super::record::{PageRecord, decode_link, encode_link};
use super::{
    AT_FREE_HEAD, AT_MINTED, AT_PARTIAL_HEADS, ByteClass, Extent, MAGIC, MAX_PAGES, PageId,
    PageStore, VERSION,
};
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, Region, WriteError};
use crate::store::txn::Allocator;
#[cfg(verus_keep_ghost)]
use crate::store::txn::{held, serves, sound, token};
use crate::store::units::{ByteOffset, Overflow};

#[cfg(verus_keep_ghost)]
mod model;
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
        proof! {
            lemma_names(&*self);
            lemma_serves();
            use_type_invariant(class);
        }
        let pool = self.pool;
        let r = super::allocator::allocate(self, class, pool);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
        }
        r
    }

    fn release(&mut self, extent: Extent) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
        }
        super::allocator::release(self, extent);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_names(&*self);
        }
    }
}

// --- the memory ----------------------------------------------------------------------------------

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> PageStore<M> {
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
            room: 0,
            pool: Pool::Edges,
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
        let mut lane = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                lane <= lanes(),
                store.minted == 0,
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
            }
            store.store(AT_PARTIAL_HEADS + 4 * lane, none);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_write_head(b, lane, none@, 0);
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
    ))]
    fn grow_for(&mut self, end: u32) -> Result<(), WriteError> {
        Region::new(&self.memory).reserve(PageId(end).offset())?;
        self.measure();
        Ok(())
    }

    /// Grows the memory so that `pages` more pages can be taken without growing it: after
    /// this, allocations that take at most `pages` pages cannot fail. Changes no state.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            bytes(final(self)) == bytes(old(self)),
            final(self).spec_minted() == old(self).spec_minted(),
            r is Ok ==> old(self).spec_minted() + pages <= MAX_PAGES,
    ))]
    pub(crate) fn reserve(&mut self, pages: u32) -> Result<(), WriteError> {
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

// --- the directory -------------------------------------------------------------------------------

#[cfg(verus_keep_ghost)]
verus! {

broadcast use lemma_view;

impl<M: Memory> PageStore<M> {
    /// Pages ever taken from the memory.
    pub(crate) closed spec fn spec_minted(&self) -> nat {
        self.minted as nat
    }

    /// The store is empty and well formed: no pages, no extents.
    pub(crate) closed spec fn is_formatted(&self) -> bool {
        &&& view(self).minted == 0
        &&& valid(view(self))
        &&& allocated(view(self)) == ISet::<Key>::empty()
    }
}

/// A store with no pages and no list heads is empty and well formed.
/// Names what a transaction sees of the store: its directory, well formed, and the extents it
/// has handed out. Trusted: a definition, as `lemma_view` is.
#[verifier::external_body]
proof fn lemma_names<M: Memory>(s: &PageStore<M>)
    ensures
        sound(s) == valid(view(s)),
        held(s) == allocated(view(s)),
        forall|e: Extent| #[trigger] token(e) == key(e),
{
}

/// Names which extents the store hands out for a class: that class's. Trusted: a definition, as
/// `lemma_names` is.
#[verifier::external_body]
pub(super) proof fn lemma_serves()
    ensures
        forall|c: ByteClass, e: Extent| #[trigger] serves(c, e) == (e.spec_class() == c),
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

    fn free_head(&self) -> Option<PageId> {
        decode_link(self.load(AT_FREE_HEAD))
    }

    fn set_free_head(&mut self, head: Option<PageId>) {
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
    }

    fn partial_head(&self, lane: u64) -> Option<PageId> {
        decode_link(self.load(AT_PARTIAL_HEADS + 4 * lane))
    }

    fn set_partial_head(&mut self, lane: u64, head: Option<PageId>) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b = bytes(self);
        }
        let data = encode_link(head);
        self.store(AT_PARTIAL_HEADS + 4 * lane, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_write_head(b, lane, data@, self.minted as nat);
        }
    }

    fn mint(&mut self) -> Result<PageId, WriteError> {
        let page = PageId(self.minted);
        self.reserve(1)?;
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
