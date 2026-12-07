//! The page store: every byte of adjacency lives in fixed 4096-byte pages of one memory.
//!
//! - **data pages** hold extents, so an extent reads as one contiguous range.
//! - **directory pages** hold one 32-byte record per data page: free-list links for free pages,
//!   and the class, pool, use count and slot bitmap for pages split into chunks (for the 16-byte
//!   class, a slab's free list instead: see [`Slots`]).
//!
//! The pages come in groups of 129: a directory page with the records of the group's 128 data
//! pages, then those pages. Data page `p` is at slot `p + p / 128 + 1` past the header, so a read
//! finds it with a shift and two adds and never touches a directory page; the records take as
//! much memory as a directory of its own did, a page in 129.
//!
//! Label buckets and the label bucket lists share the store. Whole pages serve either, but a
//! chunk page serves one [`Pool`]: list extents keep to pages of their own, so that the lists of
//! nodes added together stay near each other.
//!
//! The memory starts as ic-stable-structures' memories do: a 3-byte magic and a version byte.
//!
//! An allocation is an [`Extent`] of a byte class: a power of two from 16 to 4096, or three
//! quarters of one from 48 to 768 (see [`ByteClass`]). Classes below a page are carved from chunk
//! pages (one class per page, a bitmap of slots); a full-page extent is the page itself. Every
//! operation is O(1). A page that empties goes back to one free list, so space freed by one class
//! or use serves any other.
//!
//! Allocation fails only when the memory cannot grow, and grows before changing anything.
//! Release never fails.
//!
//! Chosen over a TLSF span allocator with boundary tags (32 bytes per span) and over PMA leaves:
//! per-bucket runs are mostly 8-16 slots, and counted with their metadata the page store used the
//! least memory of the three, with fewer memory calls and the same copying.
//!
//! # Memory
//!
//! ```text
//! ---------------------------------------- <- Address 0
//! Magic "LPS"                     ↕ 3 bytes
//! ----------------------------------------
//! Layout version (1)              ↕ 1 byte
//! ----------------------------------------
//! Pages minted = N                ↕ 4 bytes
//! ----------------------------------------
//! Free list head (page id)        ↕ 4 bytes
//! ---------------------------------------- <- Address 12 (AT_PARTIAL_HEADS)
//! Partial list head, edges, 16 B  ↕ 4 bytes
//! ----------------------------------------
//! ...                                             (thirteen heads, one per chunk class)
//! ----------------------------------------
//! Partial list head, lists, 16 B  ↕ 4 bytes
//! ----------------------------------------
//! ...                                             (thirteen more, for the list pool)
//! ----------------------------------------
//! Free pages = F                  ↕ 4 bytes       (how many the free list holds)
//! ----------------------------------------
//! Reserved space                  ↕ 8 bytes
//! ---------------------------------------- <- Address 128 (HEADER_BYTES)
//! Directory page of group 0       ↕ 4096 bytes    (records of pages 0 to 127, 32 bytes each)
//! ----------------------------------------
//! Data page 0                     ↕ 4096 bytes
//! ----------------------------------------
//! ...
//! ----------------------------------------
//! Data page 127                   ↕ 4096 bytes
//! ---------------------------------------- <- Address 128 + 129 × 4096
//! Directory page of group 1       ↕ 4096 bytes    (records of pages 128 to 255)
//! ----------------------------------------
//! ...
//! ----------------------------------------
//! Unallocated space
//! ```
//!
//! A page id of `u32::MAX` stands for none.
//!
//! # Extent
//!
//! Extent `index` of a class of `b` bytes in a page starts at `index × b` past its page's start
//! ([`PageId::offset`]). It encodes in 48 bits, little-endian:
//!
//! ```text
//! ---------------------------------------- <- Bit 0
//! Page id                         ↕ 30 bits       (4 TiB of pages per memory)
//! ---------------------------------------- <- Bit 30
//! Index in the page, low 7 bits   ↕ 7 bits        (below the class's extents per page)
//! ---------------------------------------- <- Bit 37
//! Class code                      ↕ 4 bits        (0 and 1: 16 B, the code being the index's
//!                                                  8th bit; 2 to 14: the 32 B to 4 KiB classes)
//! ---------------------------------------- <- Bit 41
//! Free, zero                      ↕ 5 bits
//! ---------------------------------------- <- Bit 46
//! Spare, for the holder           ↕ 2 bits
//! ----------------------------------------
//! ```

mod allocator;
mod class;
mod directory;
mod journal;
mod journaled;
mod layout;
mod record;

use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, Region, WriteError};
use crate::store::units::ByteOffset;
use alloc::vec::Vec;
#[cfg(test)]
use allocator::Directory;
use class::Code;
#[cfg(test)]
use class::decode_slab_link;
pub(crate) use class::{ByteClass, Slots};
#[cfg(verus_keep_ghost)]
pub(crate) use directory::{
    apart, bytes, lemma_held_apart, lemma_held_page, lemma_held_whole, lemma_kept_within,
    lemma_window_kept, lemma_write, lemma_write_apart, window, within, written,
};
pub(crate) use layout::PAGE_BYTES;
use layout::{GROUP_SLOTS, HEADER_BYTES, PAGES_PER_GROUP, RECORD_BYTES};
use record::PageRecord;

use journal::Journal;
pub(crate) use journaled::{HoldsPages, Journaled};
pub(crate) use record::Pool;
#[cfg(test)]
use record::decode_link;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes a stack buffer covers in [`Pages::with_read`]: 21 label bucket list entries. It is never
/// zeroed, so its size costs nothing; at 64 bytes (five entries) a node with four labels in both
/// directions searched a heap copy of its list on every insert, about 9 % of adding its edges.
const SMALL_READ: usize = 256;

/// Bytes [`PageStore::copy`] moves at a time, through a stack buffer.
const COPY_CHUNK: usize = 512;

/// The memory's magic: "lara page store".
const MAGIC: [u8; 3] = *b"LPS";
const VERSION: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const AT_MINTED: u64 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const AT_FREE_HEAD: u64 = 8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const AT_PARTIAL_HEADS: u64 = 12;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const AT_FREE_COUNT: u64 = 116;
/// Bytes of the partial lists' heads, four each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const HEADS_BYTES: usize = 104;
const _: () = assert!((GROUP_SLOTS - 1) * RECORD_BYTES == 4096 && PAGES_PER_GROUP == 128);

/// One page.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct PageId(u32);

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl PageId {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_get() == raw,
    ))]
    pub(crate) const fn new(raw: u32) -> Self {
        Self(raw)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_get(),
    ))]
    pub(crate) const fn get(self) -> u32 {
        self.0
    }

    /// Where the page's data starts: past the directory pages of its group and those before
    /// it, a shift and two adds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_get() == page_start(self),
    ))]
    pub(crate) fn offset(self) -> ByteOffset {
        ByteOffset::new(layout::data_start(self.0))
    }
}

/// An allocation: the `index`-th extent of `class` bytes in `page`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Extent {
    page: PageId,
    /// Where it starts in its page: its index times its class's bytes, so a read adds it alone.
    start: u16,
    class: ByteClass,
}

/// Bytes an encoded [`Extent`] takes: 48 bits, of which the extent uses the low 41.
pub(crate) const EXTENT_BYTES: usize = 6;
/// Bits of a page id in an encoded extent, and wherever else a page id is packed: a label bucket
/// list's leaf reference keeps a direction above them in four bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const PAGE_BITS: u32 = 30;
/// Bits of the index within the page: 128 extents of the 32-byte class. The 16-byte class's 256
/// take an eighth bit from the class code.
const INDEX_BITS: u32 = 7;
/// Bits of the class code.
const CLASS_BITS: u32 = 4;
/// Page ids an encoded extent can name: 4 TiB of pages per memory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX_PAGES: u32 = 1 << PAGE_BITS;
/// The top bits of an encoded extent's last byte, which the extent leaves zero for its holder (a
/// listed descriptor keeps its kind there).
pub(crate) const EXTENT_SPARE_BITS: u8 = 0b1100_0000;
const _: () = assert!(EXTENT_SPARE_BITS & EXTENT_FREE_BITS == 0);
/// Bits between the class code and the holder's: free, left zero.
const FREE_BITS: u32 = 5;
/// The free bits as they fall in an encoded extent's last byte: zero from [`Extent::encode`],
/// ignored by [`Extent::decode`], so whoever holds the extent may keep something there.
pub(crate) const EXTENT_FREE_BITS: u8 = 0b0011_1110;
// The free bits are bits 41-45 of the extent: bits 1-5 of its last byte.
const _: () = assert!(
    PAGE_BITS + INDEX_BITS + CLASS_BITS == 41
        && FREE_BITS == 5
        && EXTENT_FREE_BITS.trailing_zeros() == 1
        && EXTENT_FREE_BITS.count_ones() == FREE_BITS
);
const _: () =
    assert!(PAGE_BITS + INDEX_BITS + CLASS_BITS + FREE_BITS + 2 == 48 && EXTENT_BYTES == 6);

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Extent {
    /// The `index`-th extent of `class` in `page`, `index` below the class's extents per page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            class.spec_id() < 13,
            index < class::per(class),
        ensures
            r.spec_page() == page,
            r.spec_class() == class,
            r.spec_start() == index * class::bytes(class),
    ))]
    fn at(page: PageId, index: u16, class: ByteClass) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            class::lemma_class(class);
            vstd::arithmetic::mul::lemma_mul_inequality(
                index as int,
                class::per(class) as int,
                class::bytes(class) as int,
            );
        }
        let start = u32::from(index) * class.bytes();
        Self {
            page,
            start: match u16::try_from(start) {
                Ok(start) => start,
                Err(_) => corrupt("extent start"),
            },
            class,
        }
    }

    /// Which extent of its class in its page it is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_start() as int / class::bytes(self.spec_class()) as int,
    ))]
    fn index(self) -> u16 {
        #[cfg(verus_keep_ghost)]
        proof! {
            class::lemma_bytes(self.class);
        }
        let index = u32::from(self.start) / self.class.bytes();
        u16::try_from(index).unwrap_or(u16::MAX)
    }

    /// Which extent of its class in its page it is.
    pub(crate) fn index_in_page(self) -> u16 {
        self.index()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_page(),
    ))]
    pub(crate) const fn page(self) -> PageId {
        self.page
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_class(),
    ))]
    pub(crate) const fn class(self) -> ByteClass {
        self.class
    }

    /// Bytes the extent holds: its class's.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_len(),
    ))]
    pub(crate) fn len(self) -> u32 {
        self.class.bytes()
    }

    /// A whole page as an extent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_page() == page,
            r.spec_class().spec_id() == 13,
            r.spec_start() == 0,
            r == whole_spec(page),
    ))]
    pub(crate) const fn whole(page: PageId) -> Self {
        let class = ByteClass::page();
        #[cfg(verus_keep_ghost)]
        proof! {
            class::lemma_page_spec();
            class::lemma_same_class(class, class::page_spec());
        }
        Self {
            page,
            start: 0,
            class,
        }
    }
}

impl Extent {
    /// The `index`-th extent of `class` in `page`.
    pub(crate) fn new(page: PageId, index: u16, class: ByteClass) -> Self {
        if index >= class.per_page() {
            corrupt("extent index");
        }
        Self::at(page, index, class)
    }

    /// Where the extent starts in the memory.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_get() == extent_start(self),
    ))]
    pub(crate) fn offset(self) -> ByteOffset {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_page_start_bound(self.page);
        }
        ByteOffset::new(self.page.offset().get() + u64::from(self.start))
    }

    /// As the module's Extent diagram shows.
    pub(crate) fn encode(self) -> [u8; EXTENT_BYTES] {
        let code = if self.class.is_slab() {
            u64::from(self.index() >> INDEX_BITS)
        } else {
            u64::from(self.class.id()) + 1
        };
        let word = u64::from(self.page.0)
            | (u64::from(self.index() & ((1 << INDEX_BITS) - 1)) << PAGE_BITS)
            | (code << (PAGE_BITS + INDEX_BITS));
        let [b0, b1, b2, b3, b4, b5, ..] = word.to_le_bytes();
        [b0, b1, b2, b3, b4, b5]
    }

    /// Ignores the free and spare bits ([`EXTENT_SPARE_BITS`]). One table load, a minimum and a
    /// product, as every extent read goes through here; any 41 bits name a valid extent, so there
    /// is nothing to check.
    pub(crate) fn decode(bytes: [u8; EXTENT_BYTES]) -> Self {
        let [b0, b1, b2, b3, b4, b5] = bytes;
        let word = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, 0, 0]);
        let field = |at: u32, bits: u32| (word >> at) & ((1 << bits) - 1);
        let code = Code::of(field(PAGE_BITS + INDEX_BITS, CLASS_BITS));
        // An index past its class's last extent is no extent's: it clamps.
        let index =
            (u16::try_from(field(PAGE_BITS, INDEX_BITS)).unwrap_or(0) | code.high).min(code.last);
        Self {
            page: PageId(u32::try_from(field(0, PAGE_BITS)).unwrap_or(0)),
            start: index * code.bytes,
            class: code.class,
        }
    }
}

// What Verus sees of an extent (the allocator's proofs).
#[cfg(verus_keep_ghost)]
verus! {

/// Trusted: the standard library's.
#[expect(unsafe_code, reason = "Verus declares an assumed spec as an unsafe item; no code runs")]
pub assume_specification<T, E>[ Result::<T, E>::unwrap_or ](result: Result<T, E>, default: T) -> (r: T)
    ensures
        r == match result {
            Ok(v) => v,
            Err(_) => default,
        },
;

impl PageId {
    pub(crate) closed spec fn spec_get(self) -> u32 {
        self.0
    }
}

/// Where page `p`'s data starts in the memory.
pub(crate) open spec fn page_start(p: PageId) -> int {
    layout::slot_start(layout::data_slot(p.spec_get()))
}

/// Page `p` whole, as an extent.
pub(crate) closed spec fn whole_spec(p: PageId) -> Extent {
    Extent { page: p, start: 0, class: class::page_spec() }
}

/// A whole page as an extent starts where the page does and holds all of it.
pub(crate) proof fn lemma_whole(p: PageId)
    ensures
        whole_spec(p).spec_page() == p,
        whole_spec(p).spec_class().spec_id() == 13,
        whole_spec(p).spec_len() == 4096,
        placed(whole_spec(p)),
        extent_start(whole_spec(p)) == page_start(p),
{
    class::lemma_page_spec();
}

/// Extent `e` starts at a multiple of its class's bytes, as every extent the store makes does.
pub(crate) open spec fn placed(e: Extent) -> bool {
    e.spec_start() as int % class::bytes(e.spec_class()) as int == 0
}

/// Where extent `e` starts in the memory.
pub(crate) open spec fn extent_start(e: Extent) -> int {
    page_start(e.spec_page()) + e.spec_start()
}

/// Every page starts below 2^45, so offsets inside it never overflow.
pub(crate) proof fn lemma_page_start_bound(p: PageId)
    ensures
        0 < page_start(p) < 0x2000_0000_0000,
{
}

impl<M: Memory> Pages<'_, M> {
    /// The bytes the view reads: its store's.
    pub(crate) closed spec fn spec_bytes(self) -> spec_fn(int) -> u8 {
        bytes(self.store)
    }
}

impl Extent {
    pub(crate) closed spec fn spec_page(self) -> PageId {
        self.page
    }

    pub(crate) closed spec fn spec_start(self) -> u16 {
        self.start
    }

    pub(crate) closed spec fn spec_class(self) -> ByteClass {
        self.class
    }

    /// Bytes the extent holds.
    pub(crate) closed spec fn spec_len(self) -> u32 {
        class::bytes(self.class)
    }
}

/// An extent the store hands out for a class holds that class's bytes.
pub(crate) proof fn lemma_served(class: ByteClass, extent: Extent)
    requires
        crate::store::txn::serves(class, extent),
    ensures
        extent.spec_len() == class.spec_bytes(),
        extent.spec_class() == class,
        placed(extent),
{
    directory::lemma_serves();
}

} // verus!

/// Opening a page store failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OpenError {
    NotAPageStore,
    UnsupportedVersion(u8),
}

/// The store owns its memories exclusively, so it keeps header values in the heap: how many pages
/// were ever taken, how many the memory can hold without growing, and the partial lists' heads.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct PageStore<M: Memory> {
    memory: M,
    /// Mirrors the directory's minted count.
    minted: u32,
    /// Mirrors how many pages the free list holds: pages [`Self::reserve`] need not mint.
    free: u32,
    /// Data pages the memory holds at its current size: taking pages below this never grows.
    room: u32,
    /// The pool new chunk extents come from ([`Self::lists`] lends the list pool).
    pool: Pool,
    /// Mirrors the partial lists' heads, as the header holds them: every chunk allocation reads
    /// one (on the IC, a read of the memory costs about 130 instructions).
    heads: [u8; HEADS_BYTES],
    /// The extents a bulk load has allocated, while one runs.
    journal: Journal,
}

impl<M: Memory> PageStore<M> {
    /// Opens a memory written by [`Self::format`]. Reads the header only.
    pub(crate) fn open(memory: M) -> Result<Self, OpenError> {
        let version = header(&memory, MAGIC).ok_or(OpenError::NotAPageStore)?;
        if version != VERSION {
            return Err(OpenError::UnsupportedVersion(version));
        }
        let minted =
            u32::from_le_bytes(Region::new(&memory).read_array(ByteOffset::new(AT_MINTED)));
        Ok(Self::with_header(memory, minted))
    }

    /// The memory back, as it was given.
    pub(crate) fn into_memory(self) -> M {
        self.memory
    }

    fn with_header(memory: M, minted: u32) -> Self {
        // The heads and the free count after them, in one read.
        let tail: [u8; HEADS_BYTES + 4] =
            Region::new(&memory).read_array(ByteOffset::new(AT_PARTIAL_HEADS));
        let (heads, free) = tail.split_at(HEADS_BYTES);
        let heads = heads.try_into().unwrap_or([0; HEADS_BYTES]);
        let free = u32::from_le_bytes(free.try_into().unwrap_or([0; 4]));
        let mut store = Self {
            memory,
            minted,
            free,
            room: 0,
            pool: Pool::Edges,
            heads,
            journal: Journal::closed(),
        };
        store.measure_room();
        store
    }

    /// Recomputes [`Self::room`] from the memory's size: the data pages it holds with their
    /// groups' directory pages. Out of line, as it runs only when the memory grows: folded into
    /// [`Self::reserve`] it kept that from inlining into every insert (`hub_insert_1024`).
    #[cold]
    #[inline(never)]
    fn measure_room(&mut self) {
        let bytes = self
            .memory
            .size()
            .saturating_mul(crate::store::memory::PAGE_SIZE);
        let slots = bytes.saturating_sub(HEADER_BYTES) / u64::from(PAGE_BYTES);
        let pages = slots / GROUP_SLOTS * u64::from(PAGES_PER_GROUP)
            + (slots % GROUP_SLOTS).saturating_sub(1);
        self.room = u32::try_from(pages).unwrap_or(u32::MAX);
    }

    /// Read-only access to page data, never the directory pages: what a scan is given.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_bytes() == bytes(self),
    ))]
    pub(crate) fn pages(&self) -> Pages<'_, M> {
        Pages { store: self }
    }

    // The reads [`Pages`] lends out. Private: only that view reaches them, so a reader never
    // writes and never consults the directory.

    fn read_into(&self, at: ByteOffset, buf: &mut [u8]) {
        Region::new(&self.memory).read(at, buf);
    }

    fn read_array<const N: usize>(&self, at: ByteOffset) -> [u8; N] {
        Region::new(&self.memory).read_array(at)
    }

    fn prefetch(&self, at: ByteOffset) {
        Region::new(&self.memory).prefetch(at);
    }

    fn prefetch_lines(&self, at: ByteOffset, lines: u32) {
        Region::new(&self.memory).prefetch_lines(at, lines);
    }

    fn lend<R>(&self, at: ByteOffset, len: usize, f: impl FnOnce(&[u8]) -> R) -> R {
        Region::new(&self.memory).lend(at, len, f)
    }

    fn read_uninit<'b>(
        &self,
        at: ByteOffset,
        buf: &'b mut [core::mem::MaybeUninit<u8>],
    ) -> &'b mut [u8] {
        Region::new(&self.memory).read_uninit(at, buf)
    }

    /// Calls `f` with `len` bytes read at `at` and the store, to write them elsewhere: from a
    /// small stack buffer when they fit, as [`Pages::with_read`] does, else from the heap.
    pub(crate) fn with_read_mut<R>(
        &mut self,
        at: ByteOffset,
        len: usize,
        f: impl FnOnce(&mut Self, &[u8]) -> R,
    ) -> R {
        let mut small = [core::mem::MaybeUninit::<u8>::uninit(); SMALL_READ];
        if let Some(buf) = small.get_mut(..len) {
            let bytes = self.read_uninit(at, buf);
            return f(self, bytes);
        }
        let bytes = self.pages().read(at, len);
        f(self, &bytes)
    }

    /// Copies `len` bytes from `from` to `to`, a range that does not overlap them, through a
    /// stack buffer that is never zeroed: a run growing into its next class copies its slots so.
    /// A heap buffer, zeroed, cost about 300 instructions a growth.
    pub(crate) fn copy(&mut self, from: ByteOffset, to: ByteOffset, len: usize) {
        let mut buf = [core::mem::MaybeUninit::<u8>::uninit(); COPY_CHUNK];
        let mut done = 0;
        while done < len {
            let n = (len - done).min(COPY_CHUNK);
            let step = u64::try_from(done).unwrap_or_else(|_| corrupt("a copy's length"));
            let bytes = self.read_uninit(
                ByteOffset::new(from.get() + step),
                buf.get_mut(..n).unwrap_or(&mut []),
            );
            self.write(ByteOffset::new(to.get() + step), bytes);
            done += n;
        }
    }

    /// Allocates an extent of `class`.
    pub(crate) fn allocate(&mut self, class: ByteClass) -> Result<Extent, WriteError> {
        let pool = self.pool;
        let extent = allocator::allocate(self, class, pool)?;
        self.journal.allocated(extent);
        Ok(extent)
    }

    /// Allocates `count` extents of `class`, batching the chunk-page record updates: all of
    /// them, or, on an error, none.
    pub(crate) fn allocate_many(
        &mut self,
        class: ByteClass,
        count: u32,
    ) -> Result<Vec<Extent>, WriteError> {
        let pool = self.pool;
        let extents = allocator::allocate_many(self, class, pool, count)?;
        for &extent in &extents {
            self.journal.allocated(extent);
        }
        Ok(extents)
    }

    /// Notes every extent allocated from now on, until [`Self::settle`].
    fn journal(&mut self) {
        self.journal.open();
    }

    /// Stops noting allocations; with [`journal::Settle::GiveBack`], releases every extent allocated
    /// since [`Self::journal`] and still held, so that the store holds what it did then.
    fn settle(&mut self, settle: journal::Settle) {
        let held = self.journal.close();
        if settle == journal::Settle::GiveBack {
            for extent in held {
                self.release(extent);
            }
        }
    }

    /// Returns an extent. A chunk page that empties goes back to the free pages.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            crate::store::txn::sound(old(self)),
            crate::store::txn::held(old(self)).contains(crate::store::txn::token(extent)),
        ensures
            crate::store::txn::sound(final(self)),
            crate::store::txn::held(final(self)) == crate::store::txn::held(old(self)).remove(crate::store::txn::token(extent)),
            crate::store::txn::keeps_contents(old(self), final(self), crate::store::txn::held(final(self))),
    ))]
    pub(crate) fn release(&mut self, extent: Extent) {
        crate::store::txn::Allocator::release(self, extent);
    }

    // --- pages -------------------------------------------------------------------------------

    /// Pages ever taken from the memory.
    #[cfg(test)]
    pub(crate) const fn minted(&self) -> u32 {
        self.minted
    }

    // --- directory ---------------------------------------------------------------------------

    /// The memory, for the header and the directory pages.
    #[cfg(test)]
    fn directory(&self) -> Region<'_, M> {
        Region::new(&self.memory)
    }

    #[cfg(test)]
    fn link(&self, at: u64) -> Option<PageId> {
        decode_link(self.directory().read_array(ByteOffset::new(at)))
    }

    #[cfg(test)]
    fn load_u32(&self, at: u64) -> u32 {
        u32::from_le_bytes(self.directory().read_array(ByteOffset::new(at)))
    }
}

/// Read-only access to page data. It reads at extents' and pages' offsets only, which never fall
/// in a directory page, so a reader cannot consult allocation metadata.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Pages<'a, M: Memory> {
    store: &'a PageStore<M>,
}

impl<M: Memory> Pages<'_, M> {
    /// Reads `len` bytes at `at`, with one memory read. Trusted: the memory reads back what was
    /// last written.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == window(self.spec_bytes(), at.spec_get() as int, len as nat),
    ))]
    pub(crate) fn read(&self, at: ByteOffset, len: usize) -> Vec<u8> {
        let mut buf = alloc::vec![0u8; len];
        self.store.read_into(at, &mut buf);
        buf
    }

    /// `N` bytes at `at`. Trusted: the memory reads back what was last written.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == window(self.spec_bytes(), at.spec_get() as int, N as nat),
    ))]
    pub(crate) fn read_array<const N: usize>(&self, at: ByteOffset) -> [u8; N] {
        self.store.read_array(at)
    }

    /// Calls `f` with `len` bytes read at `at`: from a small stack buffer when they fit (the usual
    /// short label bucket list), else from the heap.
    pub(crate) fn with_read<R>(&self, at: ByteOffset, len: usize, f: impl FnOnce(&[u8]) -> R) -> R {
        // Never zeroed: the read fills it in place (see `Memory::read_uninit`).
        let mut small = [core::mem::MaybeUninit::<u8>::uninit(); SMALL_READ];
        if let Some(buf) = small.get_mut(..len) {
            return f(self.read_uninit(at, buf));
        }
        f(&self.read(at, len))
    }

    /// Fills `buf` from `at`, with one memory read and no allocation.
    pub(crate) fn read_into(&self, at: ByteOffset, buf: &mut [u8]) {
        self.store.read_into(at, buf);
    }

    /// Hints that the bytes at `at` will be read soon ([`crate::Memory::prefetch`]).
    pub(crate) fn prefetch(&self, at: ByteOffset) {
        self.store.prefetch(at);
    }

    /// Hints that the `lines` cache lines from `at` will be read soon ([`crate::Memory::prefetch_lines`]).
    pub(crate) fn prefetch_lines(&self, at: ByteOffset, lines: u32) {
        self.store.prefetch_lines(at, lines);
    }

    /// Calls `f` with the `len` bytes at `at` ([`crate::Memory::lend`]).
    pub(crate) fn lend<R>(&self, at: ByteOffset, len: usize, f: impl FnOnce(&[u8]) -> R) -> R {
        self.store.lend(at, len, f)
    }

    /// Fills `buf`, which need not be initialized, from `at`, and returns it.
    pub(crate) fn read_uninit<'b>(
        &self,
        at: ByteOffset,
        buf: &'b mut [core::mem::MaybeUninit<u8>],
    ) -> &'b mut [u8] {
        self.store.read_uninit(at, buf)
    }
}

impl<M: Memory> PageStore<M> {
    /// The store, allocating chunk extents from the list pool until the guard drops.
    pub(crate) fn lists(&mut self) -> ListPool<'_, M> {
        self.pool = Pool::Lists;
        ListPool { store: self }
    }
}

/// A page store lent for label bucket lists and node label data: its chunk extents come from
/// pages of their own ([`Pool::Lists`]).
pub(crate) struct ListPool<'a, M: Memory> {
    store: &'a mut PageStore<M>,
}

impl<M: Memory> core::ops::Deref for ListPool<'_, M> {
    type Target = PageStore<M>;

    fn deref(&self) -> &Self::Target {
        self.store
    }
}

impl<M: Memory> core::ops::DerefMut for ListPool<'_, M> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.store
    }
}

impl<M: Memory> Drop for ListPool<'_, M> {
    fn drop(&mut self) {
        self.store.pool = Pool::Edges;
    }
}

#[cfg(test)]
impl<M: Memory> PageStore<M> {
    /// The allocated extents' indexes of chunk `page` of `class` (test invariant checks).
    pub(crate) fn allocated_in(&self, page: PageId, class: ByteClass, slots: Slots) -> Vec<u16> {
        match slots {
            Slots::Bitmap(bits) => (0..class.per_page())
                .filter(|&i| bits & (1 << i) != 0)
                .collect(),
            Slots::Slab { head, bump } => {
                let mut free = alloc::collections::BTreeSet::new();
                let mut cursor = head;
                while let Some(index) = cursor {
                    assert!(index < bump && free.insert(index), "slab free list");
                    let link = Extent::at(page, index, class).offset();
                    cursor = decode_slab_link(u16::from_le_bytes(self.pages().read_array(link)));
                }
                (0..bump).filter(|i| !free.contains(i)).collect()
            }
        }
    }

    /// Every allocated extent (test invariant checks).
    pub(crate) fn allocated(&self) -> Vec<Extent> {
        let mut out = Vec::new();
        for page in (0..self.minted()).map(PageId) {
            match self.record(page) {
                PageRecord::Free { .. } => {}
                PageRecord::Whole => out.push(Extent::whole(page)),
                PageRecord::Chunk { class, slots, .. } => {
                    let used = self.allocated_in(page, class, slots);
                    out.extend(used.into_iter().map(|index| Extent::at(page, index, class)));
                }
            }
        }
        out
    }
}

/// The version a memory's header gives, when it starts with `magic`; `None` for an empty memory or
/// another magic.
pub(crate) fn header<M: Memory>(memory: &M, magic: [u8; 3]) -> Option<u8> {
    if memory.size() == 0 {
        return None;
    }
    let [m0, m1, m2, version] = Region::new(memory).read_array(ByteOffset::new(0));
    ([m0, m1, m2] == magic).then_some(version)
}

/// Where `page`'s record is: in its group's directory page, the group's first.
#[cfg(test)]
fn record_at(page: PageId) -> ByteOffset {
    ByteOffset::new(layout::record_start(page.0))
}

const _: () = assert!(
    AT_PARTIAL_HEADS + 4 * Pool::COUNT * ByteClass::CHUNK_CLASSES == AT_FREE_COUNT
        && AT_FREE_COUNT + 4 <= HEADER_BYTES
);

#[cfg(test)]
mod tests;

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// Any six bytes decode to an extent, and it lies within its page.
    #[kani::proof]
    fn any_bytes_decode_to_an_extent_within_its_page() {
        let extent = Extent::decode(kani::any());
        let len = u64::from(extent.len());
        assert!(u64::from(extent.start) + len <= u64::from(PAGE_BYTES));
        assert_eq!(u64::from(extent.start), u64::from(extent.index()) * len);
    }

    /// An extent encodes to bytes that decode back to it.
    #[kani::proof]
    fn extents_round_trip() {
        let extent = Extent::decode(kani::any());
        assert_eq!(Extent::decode(extent.encode()), extent);
    }
}
