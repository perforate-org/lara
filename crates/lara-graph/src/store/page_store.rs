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
//! Reserved space                  ↕ 12 bytes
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
mod layout;
mod record;

use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, Region, WriteError};
use crate::store::txn::Allocator;
use crate::store::units::ByteOffset;
use alloc::vec::Vec;
use allocator::Directory;
use class::Code;
pub(crate) use class::{ByteClass, Slots};
use class::{SLAB_LINK_BYTES, decode_slab_link, encode_slab_link};
pub(crate) use layout::PAGE_BYTES;
use layout::{GROUP_SLOTS, HEADER_BYTES, PAGES_PER_GROUP, RECORD_BYTES};
pub(crate) use record::Pool;
use record::{PageRecord, decode_link, encode_link};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes a stack buffer covers in [`Pages::with_read`]: three label bucket list entries.
const SMALL_READ: usize = 64;

/// The memory's magic: "lara page store".
const MAGIC: [u8; 3] = *b"LPS";
const VERSION: u8 = 1;
const AT_MINTED: u64 = 4;
const AT_FREE_HEAD: u64 = 8;
const AT_PARTIAL_HEADS: u64 = 12;
const _: () = assert!((GROUP_SLOTS - 1) * RECORD_BYTES == 4096 && PAGES_PER_GROUP == 128);

/// One page.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct PageId(u32);

impl PageId {
    pub(crate) const fn new(raw: u32) -> Self {
        Self(raw)
    }

    pub(crate) const fn get(self) -> u32 {
        self.0
    }

    /// Where the page's data starts: past the directory pages of its group and those before
    /// it, a shift and two adds.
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
pub(crate) const PAGE_BITS: u32 = 30;
/// Bits of the index within the page: 128 extents of the 32-byte class. The 16-byte class's 256
/// take an eighth bit from the class code.
const INDEX_BITS: u32 = 7;
/// Bits of the class code.
const CLASS_BITS: u32 = 4;
/// Page ids an encoded extent can name: 4 TiB of pages per memory.
pub(crate) const MAX_PAGES: u32 = 1 << PAGE_BITS;
/// The top bits of an encoded extent's last byte, which the extent leaves zero for its holder (a
/// node record keeps the node's state there).
pub(crate) const EXTENT_SPARE_BITS: u8 = 0b1100_0000;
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
            class.0 < 13,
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

    /// A whole page as an extent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_page() == page,
            r.spec_class().0 == 13,
            r.spec_start() == 0,
    ))]
    pub(crate) const fn whole(page: PageId) -> Self {
        Self {
            page,
            start: 0,
            class: ByteClass::PAGE,
        }
    }
}

impl Extent {
    /// The `index`-th extent of `class` in `page`.
    #[cfg(test)]
    pub(crate) fn new(page: PageId, index: u16, class: ByteClass) -> Self {
        if index >= class.per_page() {
            corrupt("extent index");
        }
        Self::at(page, index, class)
    }

    pub(crate) fn len(self) -> u32 {
        self.class.bytes()
    }

    /// Where the extent starts in the memory.
    pub(crate) fn offset(self) -> ByteOffset {
        ByteOffset::new(self.page.offset().get() + u64::from(self.start))
    }

    /// As the module's Extent diagram shows.
    pub(crate) fn encode(self) -> [u8; EXTENT_BYTES] {
        let code = if self.class.is_slab() {
            u64::from(self.index() >> INDEX_BITS)
        } else {
            u64::from(self.class.0) + 1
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
}

} // verus!

/// Opening a page store failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OpenError {
    NotAPageStore,
    UnsupportedVersion(u8),
}

/// The store owns its memories exclusively, so it keeps two header values in the heap: how many
/// pages were ever taken, and how many the memory can hold without growing.
pub(crate) struct PageStore<M: Memory> {
    memory: M,
    /// Mirrors the directory's minted count.
    minted: u32,
    /// Data pages the memory holds at its current size: taking pages below this never grows.
    room: u32,
    /// The pool new chunk extents come from ([`Self::lists`] lends the list pool).
    pool: Pool,
}

impl<M: Memory> PageStore<M> {
    /// Formats `memory` as an empty store, whatever it held: every header field is written, and
    /// nothing past the header is read before it is written. Constant time.
    pub(crate) fn format(memory: M) -> Result<Self, WriteError> {
        let region = Region::new(&memory);
        let [m0, m1, m2] = MAGIC;
        region.write(ByteOffset::new(0), &[m0, m1, m2, VERSION])?;
        region.reserve(ByteOffset::new(HEADER_BYTES))?;
        region.overwrite(ByteOffset::new(AT_MINTED), &0u32.to_le_bytes());
        region.overwrite(ByteOffset::new(AT_FREE_HEAD), &encode_link(None));
        for lane in 0..Pool::COUNT * ByteClass::CHUNK_CLASSES {
            region.overwrite(partial_head_at(lane), &encode_link(None));
        }
        Ok(Self::with_header(memory, 0))
    }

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
        let mut store = Self {
            memory,
            minted,
            room: 0,
            pool: Pool::Edges,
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

    fn read_uninit<'b>(
        &self,
        at: ByteOffset,
        buf: &'b mut [core::mem::MaybeUninit<u8>],
    ) -> &'b mut [u8] {
        Region::new(&self.memory).read_uninit(at, buf)
    }

    /// Writes inside an allocated extent. Never grows memory.
    pub(crate) fn write(&self, at: ByteOffset, bytes: &[u8]) {
        Region::new(&self.memory).overwrite(at, bytes);
    }

    /// Allocates an extent of `class`.
    pub(crate) fn allocate(&mut self, class: ByteClass) -> Result<Extent, WriteError> {
        let pool = self.pool;
        allocator::allocate(self, class, pool)
    }

    /// Allocates up to `count` extents of `class`, batching the chunk-page record updates.
    pub(crate) fn allocate_many(
        &mut self,
        class: ByteClass,
        count: u32,
    ) -> Result<Vec<Extent>, WriteError> {
        let pool = self.pool;
        allocator::allocate_many(self, class, pool, count)
    }

    /// Grows the memory so that `pages` more pages can be taken without growing it: after
    /// this, allocations that take at most `pages` pages cannot fail. Changes no state.
    pub(crate) fn reserve(&mut self, pages: u32) -> Result<(), WriteError> {
        // Beyond the page ids an extent can name, nothing more is taken.
        let end = self
            .minted
            .checked_add(pages)
            .filter(|&end| end <= MAX_PAGES)
            .ok_or(WriteError::Overflow(crate::store::units::Overflow))?;
        if end > self.room {
            // The first `end` data pages and their groups' directory pages.
            Region::new(&self.memory).reserve(PageId(end).offset())?;
            self.measure_room();
        }
        Ok(())
    }

    /// Returns an extent. A chunk page that empties goes back to the free pages.
    pub(crate) fn release(&mut self, extent: Extent) {
        allocator::release(self, extent);
    }

    // --- pages -------------------------------------------------------------------------------

    /// Pages ever taken from the memory.
    #[cfg(test)]
    pub(crate) const fn minted(&self) -> u32 {
        self.minted
    }

    // --- directory ---------------------------------------------------------------------------

    /// The memory, for the header and the directory pages.
    fn directory(&self) -> Region<'_, M> {
        Region::new(&self.memory)
    }

    fn link(&self, at: u64) -> Option<PageId> {
        decode_link(self.directory().read_array(ByteOffset::new(at)))
    }

    fn set_link(&self, at: u64, link: Option<PageId>) {
        self.directory()
            .overwrite(ByteOffset::new(at), &encode_link(link));
    }
}

/// Each call one read or write of the header, a directory record or a slab link.
impl<M: Memory> Directory for PageStore<M> {
    /// Always inlined: every allocation and release reads one or more, and as a call it cost each
    /// insert about 2 % (`small_insert_*`).
    #[expect(clippy::inline_always, reason = "measured: see the doc")]
    #[inline(always)]
    fn record(&self, page: PageId) -> PageRecord {
        if page.0 >= self.minted {
            corrupt("page beyond the minted range");
        }
        PageRecord::decode(self.directory().read_array(record_at(page)))
    }

    fn set_record(&mut self, page: PageId, record: PageRecord) {
        self.directory()
            .overwrite(record_at(page), &record.encode());
    }

    fn free_head(&self) -> Option<PageId> {
        self.link(AT_FREE_HEAD)
    }

    fn set_free_head(&mut self, head: Option<PageId>) {
        self.set_link(AT_FREE_HEAD, head);
    }

    fn partial_head(&self, lane: u64) -> Option<PageId> {
        decode_link(self.directory().read_array(partial_head_at(lane)))
    }

    fn set_partial_head(&mut self, lane: u64, head: Option<PageId>) {
        self.directory()
            .overwrite(partial_head_at(lane), &encode_link(head));
    }

    fn mint(&mut self) -> Result<PageId, WriteError> {
        let page = PageId(self.minted);
        self.reserve(1)?;
        let next = self.minted + 1;
        self.directory()
            .overwrite(ByteOffset::new(AT_MINTED), &next.to_le_bytes());
        self.minted = next;
        Ok(page)
    }

    fn slab_link(&self, page: PageId, index: u16) -> Option<u16> {
        let at = Extent::at(page, index, ByteClass::SMALLEST).offset();
        decode_slab_link(u16::from_le_bytes(self.pages().read_array(at)))
    }

    fn set_slab_link(&mut self, page: PageId, index: u16, link: Option<u16>) {
        let at = Extent::at(page, index, ByteClass::SMALLEST).offset();
        let bytes: [u8; SLAB_LINK_BYTES] = encode_slab_link(link).to_le_bytes();
        self.write(at, &bytes);
    }
}

/// Read-only access to page data. It reads at extents' and pages' offsets only, which never fall
/// in a directory page, so a reader cannot consult allocation metadata.
pub(crate) struct Pages<'a, M: Memory> {
    store: &'a PageStore<M>,
}

impl<M: Memory> Pages<'_, M> {
    /// Reads `len` bytes at `at`, with one memory read.
    pub(crate) fn read(&self, at: ByteOffset, len: usize) -> Vec<u8> {
        let mut buf = alloc::vec![0u8; len];
        self.store.read_into(at, &mut buf);
        buf
    }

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

impl<M: Memory> Allocator for PageStore<M> {
    type Request = ByteClass;
    type Extent = Extent;
    type Error = WriteError;

    fn allocate(&mut self, class: ByteClass) -> Result<Extent, WriteError> {
        Self::allocate(self, class)
    }

    fn release(&mut self, extent: Extent) {
        Self::release(self, extent);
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
fn record_at(page: PageId) -> ByteOffset {
    ByteOffset::new(layout::record_start(page.0))
}

const _: () =
    assert!(AT_PARTIAL_HEADS + 4 * Pool::COUNT * ByteClass::CHUNK_CLASSES <= HEADER_BYTES);

fn partial_head_at(lane: u64) -> ByteOffset {
    ByteOffset::new(AT_PARTIAL_HEADS + 4 * lane)
}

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
