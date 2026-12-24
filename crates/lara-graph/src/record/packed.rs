//! A packed list of heads, rising by key: first a byte for each head naming its size, then a hint
//! for each head past those the record hints at ([`HINTS`]), then the heads one after another,
//! each written in a slot of its size ([`Slot::Fit`]). The record names the list's length
//! (byte 1), class (byte 2), offset over 16 (bytes 8 to 12), the sizes of its first heads and the
//! bytes in use (bytes 16 to 23), and hints at its first heads. A hint is the low byte of a head's rank: a lookup reads only the heads whose
//! hints match.

#[cfg(verus_keep_ghost)]
use super::RECORD;
#[cfg(verus_keep_ghost)]
use super::unmake::{unmade, unmade_as};
#[cfg(verus_keep_ghost)]
use super::{
    FRONT as RECORD_FRONT, blank, contents, front_of, held, hint_of, hints_of, lacks,
    lemma_bytes_within, lemma_offset_front, lemma_offsets, lemma_offsets_swapped, list_base, made,
    made_as, middle_of, offset_in, ordered, places, prefix_of, rank_in as rank_of_bytes, rank_of,
    ranked, relisted, tail_of, tidy, width_for,
};
use super::{LIST, MOST};
#[cfg(verus_keep_ghost)]
use crate::bucket::NAME;
use crate::bucket::{Bucket, FULL, Head, Place, Slot, key_in, peek_count};
use crate::edge::Key;
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::labels::Labels;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u64_of, window};
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{NODE_RECORD, PAGE, SLAB_CLASSES, bytes_of, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod check;
mod find;

pub(super) use check::checked as checked_list;
mod lay;
mod moving;
mod named;
mod quick;
mod splice;
mod walk;

#[cfg(verus_keep_ghost)]
use find::*;
use find::{find, find_short, nth, place_of, seek, short_hit, short_nth};
pub(super) use lay::*;
use moving::move_parts;
#[cfg(verus_keep_ghost)]
use moving::*;
pub(crate) use quick::*;
#[cfg(verus_keep_ghost)]
use splice::*;
use splice::{Change, splice};

/// Bytes of the largest packed list: a page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::record) const MOST_BYTES: usize = 4096;

/// How many of a list's first heads its record hints at: one byte each, the low byte of the
/// head's rank, in the bytes the record leaves free.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const HINTS: usize = 8;

/// The hint of a head of `rank`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (rank % 256) as u8,
))]
#[expect(clippy::as_conversions, reason = "a hint keeps the rank's low byte")]
const fn hint(rank: u32) -> u8 {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rank & 0xff == rank % 256) by (bit_vector);
    }
    (rank & 0xff) as u8
}

/// A packed list as its record names it.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct List {
    /// How many heads it holds.
    pub(super) count: u8,
    /// Its extent's class.
    pub(super) class: Class,
    /// Its extent's offset.
    pub(super) base: u64,
    /// The bytes its entries take.
    pub(super) used: u16,
    /// The hints of its first [`HINTS`] heads, a byte each.
    pub(super) hints: u64,
    /// The sizes of its first [`HINTS`] heads, five bits each.
    pub(super) sizes: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

impl List {
    /// The list as a record's `bytes` name it, in three words: its length and class and first
    /// hints, its offset in sixteens and last hints, and its first sizes and the bytes it uses.
    pub(super) open spec fn named(self, bytes: Seq<u8>) -> bool {
        let (front, back) = (front_of(bytes), tail_of(bytes));
        &&& self.class.valid()
        &&& self.count == ((front >> 8u64) & 0xffu64) as u8
        &&& self.class.id() == ((front >> 16u64) & 0xffu64) as int
        &&& self.base as int == list_base(bytes)
        &&& self.used == ((back >> 40u64) & 0x1fffu64) as u16
        &&& self.sizes == back & 0xff_ffff_ffffu64
        &&& self.hints == hints_of(bytes)
    }

    /// The list's fields fit the record's words: its offset in sixteens in five bytes, its sizes
    /// in five and the bytes it uses in thirteen bits.
    pub(super) open spec fn wf(self) -> bool {
        &&& self.class.valid()
        &&& self.base % 16 == 0
        &&& self.base < 0x1000_0000_0000u64
        &&& self.used < 0x2000
        &&& self.sizes < 0x100_0000_0000u64
        &&& self.class.id() == SLAB_CLASSES ==> self.base as int % PAGE as int == 0
    }

    /// Words a record keeps name the list they were made of.
    pub(super) proof fn lemma_words(self, w: [u64; 3], bytes: Seq<u8>)
        requires
            self.wf(),
            w[0] == LIST as u64 | (self.count as u64) << 8u64 | (self.class.id() as u64) << 16u64 | self.hints << 24u64,
            w[1] == self.base / 16 | (self.hints & 0xffff_ff00_0000_0000u64),
            w[2] == self.sizes | (self.used as u64) << 40u64,
            bytes.len() >= RECORD,
            front_of(bytes) == w[0],
            middle_of(bytes) == w[1],
            tail_of(bytes) == w[2],
        ensures
            self.named(bytes),
            super::shape_of(bytes) == LIST,
            bytes[1] == self.count,
            bytes[2] as int == self.class.id(),
            super::is_packed(bytes),
    {
        self.class.lemma_valid();
        let (c, k, h, b, z, u) = (self.count as u64, self.class.id() as u64, self.hints, self.base, self.sizes, self.used as u64);
        assert(k < 256);
        let f = 3u64 | c << 8u64 | k << 16u64 | h << 24u64;
        assert(c < 256 && k < 256 ==> (f >> 8u64) & 0xffu64 == c && (f >> 16u64) & 0xffu64 == k && f & 3u64 == 3u64
            && (f >> 24u64) == h & 0xff_ffff_ffffu64) by (bit_vector)
            requires f == 3u64 | c << 8u64 | k << 16u64 | h << 24u64;
        let m = b / 16 | (h & 0xffff_ff00_0000_0000u64);
        let q = b / 16;
        assert(q < 0x100_0000_0000u64 ==> m & 0xff_ffff_ffffu64 == q
            && (h & 0xff_ffff_ffffu64) | (m & 0xffff_ff00_0000_0000u64) == h) by (bit_vector)
            requires m == q | (h & 0xffff_ff00_0000_0000u64);
        let t = z | u << 40u64;
        assert(z < 0x100_0000_0000u64 && u < 0x2000u64 ==> (t >> 40u64) & 0x1fffu64 == u && t & 0xff_ffff_ffffu64 == z)
            by (bit_vector)
            requires t == z | u << 40u64;
        super::lemma_front_bytes(bytes);
        assert(LIST == 3);
    }

    /// The size the list keeps of its `j`-th head, `j` below [`HINTS`].
    pub(super) open spec fn size_at(self, j: int) -> int {
        ((self.sizes >> (5 * j) as u64) & 31u64) as int
    }

    /// The bytes the list keeps its first `j` heads take.
    pub(super) open spec fn sizes_before(self, j: int) -> int
        decreases j,
    {
        if j <= 0 { 0 } else { self.sizes_before(j - 1) + self.size_at(j - 1) }
    }

    /// One more head's size.
    pub(super) proof fn lemma_sizes_before(self, j: int)
        requires
            0 <= j,
        ensures
            self.sizes_before(j + 1) == self.sizes_before(j) + self.size_at(j),
    {
    }

    /// In a list of at most [`HINTS`] heads, the sizes the list keeps place its heads.
    pub(super) proof fn lemma_short_offset<M: Memory>(self, store: &Store<M>, j: int)
        requires
            self.right(store),
            self.count <= HINTS,
            0 <= j <= self.count,
        ensures
            prefix_of(self.count as int) + self.sizes_before(j) == self.offset(store, j),
        decreases j,
    {
        if j > 0 {
            self.lemma_short_offset(store, j - 1);
        }
    }

    /// The sizes the list keeps are below 32 each.
    pub(super) proof fn lemma_sizes_bound(self, j: int)
        requires
            0 <= j,
        ensures
            0 <= self.sizes_before(j) <= 31 * j,
        decreases j,
    {
        if j > 0 {
            self.lemma_sizes_bound(j - 1);
            let (x, s) = (self.sizes, (5 * (j - 1)) as u64);
            assert((x >> s) & 31u64 < 32) by (bit_vector);
        }
    }

    /// The hint the list keeps of its `j`-th head, `j` below [`HINTS`].
    pub(super) open spec fn hint_at(self, j: int) -> u8 {
        ((self.hints >> (8 * j) as u64) & 0xffu64) as u8
    }

    /// The list's extent, as `store` holds it.
    pub(super) open spec fn ext<M: Memory>(self, store: &Store<M>) -> Seq<u8> {
        bytes_of(store.owned(), self.base as nat, size_of(self.class.id()))
    }

    /// The offset of the list's `i`-th head in its extent.
    pub(super) open spec fn offset<M: Memory>(self, store: &Store<M>, i: int) -> int {
        offset_in(self.ext(store), self.count as int, i)
    }

    /// The hint at the list's `j`-th head: the list's own for its first, its extent's past them.
    pub(super) open spec fn hint_of<M: Memory>(self, store: &Store<M>, j: int) -> u8 {
        if j < HINTS { self.hint_at(j) } else { self.ext(store)[self.count + j - HINTS] }
    }

    /// The list is right in `store`: an extent of its class the graph owns, its sizes first,
    /// each a head's, kept alike by the list for its first heads, and the bytes it uses fitting.
    pub(super) open spec fn right<M: Memory>(self, store: &Store<M>) -> bool {
        let (ext, count) = (self.ext(store), self.count as int);
        &&& self.class.valid()
        &&& store.owns(self.base as int, size_of(self.class.id()) as int)
        &&& self.base + size_of(self.class.id()) <= u64::MAX
        &&& count <= MOST
        &&& forall|i: int| 0 <= i < count ==> NAME <= #[trigger] ext[i] <= FULL
        &&& self.used as int == offset_in(ext, count, count)
        &&& self.used as int <= size_of(self.class.id())
        &&& forall|j: int| 0 <= j < count && j < HINTS ==> #[trigger] self.size_at(j) == ext[j]
    }

    /// The list holds `heads`, rising by key, each written in a slot of its size at its offset,
    /// with its hint.
    pub(super) open spec fn holds<M: Memory>(self, store: &Store<M>, heads: Seq<Head>) -> bool {
        let (ext, count) = (self.ext(store), self.count as int);
        &&& heads.len() == count
        &&& forall|i: int| 0 <= i < count ==> {
            &&& #[trigger] heads[i].fits(Slot::Fit(ext[i]))
            &&& heads[i].written(Slot::Fit(ext[i]), bytes_of(store.owned(), (self.base + offset_in(ext, count, i)) as nat, ext[i] as nat))
        }
        &&& forall|j: int| 0 <= j < count ==> #[trigger] self.hint_of(store, j) == hint_of(heads[j].spec_key())
        &&& ordered(heads)
    }

    /// The place of the list's `i`-th head.
    pub(super) open spec fn place_at<M: Memory>(self, store: &Store<M>, i: int) -> Place {
        let ext = self.ext(store);
        Place::Packed { at: (self.base + offset_in(ext, self.count as int, i)) as u64, size: ext[i], index: i as u8 }
    }

    /// The bytes of the list's `i`-th head, as `store` holds them.
    pub(super) open spec fn head_at<M: Memory>(self, store: &Store<M>, i: int) -> Seq<u8> {
        let ext = self.ext(store);
        bytes_of(store.owned(), (self.base + offset_in(ext, self.count as int, i)) as nat, ext[i] as nat)
    }

    /// `head` is written at the list's `i`-th place, fitting it.
    pub(super) open spec fn held_at<M: Memory>(self, store: &Store<M>, i: int, head: Head) -> bool {
        let slot = Slot::Fit(self.ext(store)[i]);
        head.fits(slot) && head.written(slot, self.head_at(store, i))
    }

    /// A list right in `before`, holding `heads`, is so in `after`, which keeps its extent.
    pub(super) proof fn lemma_owned_same<M: Memory>(self, after: &Store<M>, before: &Store<M>, heads: Seq<Head>)
        requires
            forall|a: nat| self.base <= a < self.base + size_of(self.class.id())
                ==> #[trigger] after.owned().contains_key(a) && after.owned()[a] == before.owned()[a],
            self.right(before),
            self.holds(before, heads),
        ensures
            self.ext(after) == self.ext(before),
            self.right(after),
            self.holds(after, heads),
            forall|i: int| 0 <= i < self.count ==> #[trigger] self.place_at(after, i) == self.place_at(before, i),
    {
        let len = size_of(self.class.id());
        assert forall|k: int| 0 <= k < len implies #[trigger] self.ext(after)[k] == self.ext(before)[k] by {
            assert(after.owned().contains_key((self.base + k) as nat));
        }
        assert(self.ext(after) =~= self.ext(before));
        assert forall|a: nat| self.base <= a < self.base + len implies #[trigger] after.owned().dom().contains(a) by {
            assert(after.owned().contains_key(a));
        }
        assert forall|i: int| 0 <= i < self.count implies #[trigger] bytes_of(after.owned(), (self.base + offset_in(self.ext(after), self.count as int, i)) as nat, self.ext(after)[i] as nat)
            == bytes_of(before.owned(), (self.base + offset_in(self.ext(before), self.count as int, i)) as nat, self.ext(before)[i] as nat) by {
            let o = offset_in(self.ext(before), self.count as int, i);
            lemma_offsets(self.ext(before), self.count as int, i, self.count as int);
            assert forall|k: int| 0 <= k < self.ext(before)[i] implies #[trigger] bytes_of(after.owned(), (self.base + o) as nat, self.ext(before)[i] as nat)[k]
                == bytes_of(before.owned(), (self.base + o) as nat, self.ext(before)[i] as nat)[k] by {
                assert(after.owned().contains_key((self.base + o + k) as nat));
            }
            assert(bytes_of(after.owned(), (self.base + o) as nat, self.ext(before)[i] as nat)
                =~= bytes_of(before.owned(), (self.base + o) as nat, self.ext(before)[i] as nat));
        }
        assert forall|j: int| 0 <= j < self.count implies #[trigger] self.hint_of(after, j) == self.hint_of(before, j) by {}
        let ext = self.ext(after);
        let n = self.count as int;
        assert forall|i: int| 0 <= i < n implies {
            &&& #[trigger] heads[i].fits(Slot::Fit(ext[i]))
            &&& heads[i].written(Slot::Fit(ext[i]), bytes_of(after.owned(), (self.base + offset_in(ext, n, i)) as nat, ext[i] as nat))
        } by {
            assert(heads[i].fits(Slot::Fit(self.ext(before)[i])));
            assert(bytes_of(after.owned(), (self.base + offset_in(self.ext(after), n, i)) as nat, self.ext(after)[i] as nat)
                == bytes_of(before.owned(), (self.base + offset_in(self.ext(before), n, i)) as nat, self.ext(before)[i] as nat));
        }
    }

    /// Lists a record's bytes name are one list.
    pub(super) proof fn lemma_named_same(self, other: Self, bytes: Seq<u8>)
        requires
            self.named(bytes),
            other.named(bytes),
        ensures
            self == other,
    {
        self.class.lemma_same(other.class);
    }
}

/// The bytes `len` bytes take in whole lanes.
pub(super) open spec fn in_lanes(len: int) -> int {
    (len + 15) / 16 * 16
}

/// A lane from a whole number of lanes below `len` ends within the lanes that cover it.
proof fn lemma_lane_step(k: int, len: int)
    requires
        0 <= k < len,
        k % 16 == 0,
    ensures
        k + 16 <= in_lanes(len),
        in_lanes(len) >= len,
{
    assert(k + 16 <= (len + 15) / 16 * 16 && (len + 15) / 16 * 16 >= len) by (nonlinear_arith)
        requires 0 <= k < len, k % 16 == 0;
}

/// The lanes from a lane's start `start` that cover the bytes to `end` end within `len`, a whole
/// number of lanes.
proof fn lemma_lanes_end(start: int, end: int, len: int)
    requires
        0 <= start <= end <= len,
        start % 16 == 0,
        len % 16 == 0,
    ensures
        start + in_lanes(end - start) <= len,
        end - start <= in_lanes(end - start),
        end - start <= 256 ==> in_lanes(end - start) <= 256,
{
    assert(start + (end - start + 15) / 16 * 16 <= len && end - start <= (end - start + 15) / 16 * 16
        && (end - start <= 256 ==> (end - start + 15) / 16 * 16 <= 256)) by (nonlinear_arith)
        requires 0 <= start <= end <= len, start % 16 == 0, len % 16 == 0;
}

/// Whether lane `k` of a word of lanes is set: its top bit, `8k + 7`.
pub(super) open spec fn lane(word: u64, k: u64) -> bool {
    (word >> (8 * k + 7)) & 1 == 1
}

/// Each class's extents are at most a page.
pub(super) proof fn lemma_class_page(c: int)
    requires
        0 <= c <= SLAB_CLASSES,
    ensures
        size_of(c) <= PAGE,
{
    lemma_class_bytes(c);
}

/// Each class's extents are at least the smallest's and at most a page.
proof fn lemma_class_bytes(c: int)
    requires
        0 <= c <= SLAB_CLASSES,
    ensures
        SMALLEST <= size_of(c) <= 4096,
        size_of(c) < FULL ==> size_of(c) == SMALLEST,
{
}

/// Lane `k` of five bits of `sizes` with those from lane `j` on cleared: lane `k`'s when below
/// `j`, else none.
proof fn lemma_lane(sizes: u64, j: u64, k: u64)
    requires
        j <= 8,
        k < 8,
    ensures
        ((sizes & ((1u64 << (5 * j)) - 1) as u64) >> (5 * k)) & 31u64 == if k < j { (sizes >> (5 * k)) & 31u64 } else { 0u64 },
{
    assert(j <= 8 && k < 8 ==> ((sizes & ((1u64 << (5 * j)) - 1) as u64) >> (5 * k)) & 31u64
        == if k < j { (sizes >> (5 * k)) & 31u64 } else { 0u64 }) by (bit_vector);
}

/// Each class's extents are a whole number of lanes.
proof fn lemma_class_lanes(c: int)
    ensures
        size_of(c) % 16 == 0,
{
}

/// The five bits of size `z` put at lane `i` of `sizes`: lane `k` is `z` at `i`, as it was
/// elsewhere, and the sizes still fit five bytes.
proof fn lemma_size_put(s: u64, i: int, z: u64, k: int)
    requires
        0 <= i < 8,
        0 <= k < 8,
        z < 32,
    ensures
        (((s & !(31u64 << (5 * i) as u64)) | (z << (5 * i) as u64)) >> (5 * k) as u64) & 31u64
            == if k == i { z } else { (s >> (5 * k) as u64) & 31u64 },
        s < 0x100_0000_0000u64 ==> (s & !(31u64 << (5 * i) as u64)) | (z << (5 * i) as u64) < 0x100_0000_0000u64,
{
    let (a, b) = ((5 * i) as u64, (5 * k) as u64);
    assert(a <= 35 && b <= 35 && (a == b || a + 5 <= b || b + 5 <= a) && z < 32
        ==> (((s & !(31u64 << a)) | (z << a)) >> b) & 31u64 == if a == b { z } else { (s >> b) & 31u64 }) by (bit_vector);
    assert(a <= 35 && z < 32 && s < 0x100_0000_0000u64 ==> (s & !(31u64 << a)) | (z << a) < 0x100_0000_0000u64)
        by (bit_vector);
}

/// The store `after` a splice laid `list`, as the store `before` held it, anew as `next`: the
/// records and every byte the graph owned outside the list's extent are as they were, and
/// `next`'s extent is the list's own or one the graph did not own.
pub(super) open spec fn relaid<M: Memory>(after: &Store<M>, before: &Store<M>, list: List, next: List) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.spare() + 1 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(list.base <= a < list.base + size_of(list.class.id()))
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& (next.base == list.base && next.class == list.class)
        || forall|a: nat| next.base <= a < next.base + size_of(next.class.id()) ==> !#[trigger] before.owned().contains_key(a)
}

/// `next`, in the store `after`, is `list`, as the store `before` held it, with its `e`-th head
/// swapped for `head` in a slot of `size`: the other heads, every hint and the order kept.
pub(super) open spec fn swapped<M: Memory>(after: &Store<M>, before: &Store<M>, list: List, next: List, e: int, head: Head, size: u8) -> bool {
    let (was, now) = (list.ext(before), next.ext(after));
    &&& next.wf()
    &&& next.right(after)
    &&& next.count == list.count
    &&& next.hints == list.hints
    &&& 0 <= e < list.count
    &&& now[e] == size
    &&& next.offset(after, e) == list.offset(before, e)
    &&& head.written(Slot::Fit(size), next.head_at(after, e))
    &&& forall|j: int| 0 <= j < list.count && j != e ==> #[trigger] now[j] == was[j]
    &&& forall|j: int| 0 <= j < list.count && j != e ==> #[trigger] next.head_at(after, j) == list.head_at(before, j)
    &&& forall|j: int| 0 <= j < list.count ==> #[trigger] next.hint_of(after, j) == list.hint_of(before, j)
}

/// An extent `now` that is `was` with its list's `e`-th head, at `off`, swapped for `new` bytes:
/// its sizes and hints as they were but the `e`-th, the head's bytes, and the heads past it moved
/// by the difference.
pub(super) open spec fn swapped_ext(now: Seq<u8>, was: Seq<u8>, count: int, e: int, new: int) -> bool {
    let (off, old, used) = (offset_in(was, count, e), was[e] as int, offset_in(was, count, count));
    &&& now.len() == was.len()
    &&& now[e] == new
    &&& forall|k: int| 0 <= k < off && k != e ==> #[trigger] now[k] == was[k]
    &&& forall|k: int| 0 <= k < used - off - old ==> #[trigger] now[off + new + k] == was[off + old + k]
}

/// The bytes of head `j` in the extent `ext` of a list of `count`.
pub(super) open spec fn piece(ext: Seq<u8>, count: int, j: int) -> Seq<u8> {
    ext.subrange(offset_in(ext, count, j), offset_in(ext, count, j) + ext[j])
}

/// What [`swapped_ext`] gives the heads.
proof fn lemma_swapped_ext(now: Seq<u8>, was: Seq<u8>, count: int, e: int, new: int)
    requires
        0 <= e < count <= MOST,
        swapped_ext(now, was, count, e, new),
        offset_in(was, count, count) <= was.len(),
        offset_in(was, count, count) + new - was[e] <= was.len(),
    ensures
        forall|j: int| 0 <= j < count && j != e ==> #[trigger] now[j] == was[j],
        forall|k: int| count <= k < prefix_of(count) ==> #[trigger] now[k] == was[k],
        offset_in(now, count, e) == offset_in(was, count, e),
        offset_in(now, count, count) == offset_in(was, count, count) + new - was[e],
        forall|j: int| 0 <= j < count && j != e ==> #[trigger] piece(now, count, j) == piece(was, count, j),
{
    let off = offset_in(was, count, e);
    lemma_offsets(was, count, e, count);
    assert(count <= prefix_of(count));
    assert forall|j: int| 0 <= j < count && j != e implies #[trigger] now[j] == was[j] by {}
    lemma_offsets_swapped(was, now, count, e, e);
    lemma_offsets_swapped(was, now, count, e, count);
    assert forall|j: int| 0 <= j < count && j != e implies #[trigger] piece(now, count, j) == piece(was, count, j) by {
        let (o, p) = (offset_in(now, count, j), offset_in(was, count, j));
        lemma_offsets_swapped(was, now, count, e, j);
        lemma_offsets(was, count, j, count);
        if j < e {
            lemma_offsets(was, count, j, e);
            assert(p + was[j] <= off);
            assert forall|m: int| 0 <= m < was[j] implies #[trigger] now[p + m] == was[p + m] by {}
            assert(now.subrange(o, o + now[j]) =~= was.subrange(p, p + was[j]));
        } else {
            lemma_offsets(was, count, e, j);
            lemma_offsets(was, count, j, count);
            if j + 1 < count {
                lemma_offsets(was, count, j, j + 1);
            }
            assert forall|m: int| 0 <= m < was[j] implies #[trigger] now[o + m] == was[p + m] by {
                assert(now[off + new + (p + m - off - was[e])] == was[off + was[e] + (p + m - off - was[e])]);
            }
            assert(now[e] == new);
            assert(o == p + new - was[e]);
            assert(p + was[j] <= offset_in(was, count, count));
            assert(now[j] == was[j]);
            assert(o + now[j] <= now.len());
            assert(p + was[j] <= was.len());
            assert forall|m: int| 0 <= m < was[j] implies #[trigger] now.subrange(o, o + now[j])[m] == was.subrange(p, p + was[j])[m] by {
                assert(now[o + m] == was[p + m]);
            }
            assert(now.subrange(o, o + now[j]) =~= was.subrange(p, p + was[j]));
        }
    }
}

/// A list laid in the extent of `list` as [`swapped_ext`] says, its sizes and bytes in use
/// following, is [`swapped`].
proof fn lemma_swapped<M: Memory>(after: &Store<M>, before: &Store<M>, list: List, next: List, e: int, head: Head, size: u8)
    requires
        list.wf(),
        list.right(before),
        0 <= e < list.count,
        NAME <= size <= FULL,
        next.count == list.count,
        next.class == list.class,
        next.base == list.base,
        next.hints == list.hints,
        next.used == list.used + size - list.ext(before)[e],
        next.used <= size_of(list.class.id()),
        e < HINTS ==> next.sizes == (list.sizes & !(31u64 << (5 * e) as u64)) | ((size as u64) << (5 * e) as u64),
        e >= HINTS ==> next.sizes == list.sizes,
        after.owns(list.base as int, size_of(list.class.id()) as int),
        swapped_ext(next.ext(after), list.ext(before), list.count as int, e, size as int),
        head.written(Slot::Fit(size), next.ext(after).subrange(list.offset(before, e), list.offset(before, e) + size)),
    ensures
        swapped(after, before, list, next, e, head, size),
{
    let (was, now, count) = (list.ext(before), next.ext(after), list.count as int);
    let len = size_of(list.class.id());
    lemma_swapped_ext(now, was, count, e, size as int);
    list.class.lemma_valid();
    lemma_class_bytes(list.class.id());
    if e < HINTS {
        lemma_size_put(list.sizes, e, size as u64, 0);
    }
    assert(next.wf());
    assert forall|j: int| 0 <= j < count && j < HINTS implies #[trigger] next.size_at(j) == now[j] by {
        if e < HINTS {
            lemma_size_put(list.sizes, e, size as u64, j);
        }
        if j != e {
            assert(list.size_at(j) == was[j]);
            assert(now[j] == was[j]);
        }
    }
    assert(next.right(after));
    assert forall|j: int| 0 <= j < count && j != e implies #[trigger] next.head_at(after, j) == list.head_at(before, j) by {
        let (o, p) = (offset_in(now, count, j), offset_in(was, count, j));
        lemma_offsets(now, count, j, count);
        lemma_offsets(was, count, j, count);
        lemma_bytes_within(after.owned(), next.base as nat, len, o, now[j] as int);
        lemma_bytes_within(before.owned(), list.base as nat, len, p, was[j] as int);
        assert(piece(now, count, j) == piece(was, count, j));
    }
    let off = offset_in(was, count, e);
    lemma_offsets(now, count, e, count);
    lemma_bytes_within(after.owned(), next.base as nat, len, off, size as int);
    assert(next.head_at(after, e) == now.subrange(off, off + size));
    assert forall|j: int| 0 <= j < count implies #[trigger] next.hint_of(after, j) == list.hint_of(before, j) by {
        if j >= HINTS {
            assert(now[count + j - HINTS] == was[count + j - HINTS]);
        }
    }
}

/// The bytes a [`swap_near`] lays: `from` read from the list's extent `was` at the lane `start`,
/// `to` built of them with the new head's bytes `out` at `at`, the head's own offset past
/// `start`, and `now` the extent with `to` written back over the lanes to `after` and the head's
/// size put at `e`.
#[verifier::rlimit(30)]
proof fn lemma_swap_bytes(
    now: Seq<u8>,
    was: Seq<u8>,
    from: Seq<u8>,
    to: Seq<u8>,
    out: Seq<u8>,
    count: int,
    e: int,
    start: int,
    at: int,
    old: int,
    new: int,
    used: int,
    after: int,
)
    requires
        0 <= e < count <= MOST,
        offset_in(was, count, count) == used,
        offset_in(was, count, e) == start + at,
        was[e] == old,
        0 <= at < 16,
        0 <= start,
        old >= 0,
        new >= 0,
        out.len() >= new,
        start + at + old <= used,
        after == used + new - old,
        after <= was.len(),
        now.len() == was.len(),
        used - start <= NEAR,
        after - start <= NEAR,
        to.len() >= after - start,
        forall|k: int| 0 <= k < used - start ==> #[trigger] from[k] == was[start + k],
        forall|k: int| 0 <= k < was.len() && k != e && start <= k < after ==> #[trigger] now[k] == to[k - start],
        forall|k: int| 0 <= k < was.len() && k != e && k < start ==> #[trigger] now[k] == was[k],
        now[e] == new,
        forall|x: int| 0 <= x < at ==> #[trigger] to[x] == from[x],
        forall|x: int| at <= x < at + new ==> #[trigger] to[x] == out[x - at],
        forall|m: int| 0 <= m < NEAR ==> #[trigger] to[at + new + m] == from[at + old + m],
    ensures
        swapped_ext(now, was, count, e, new),
        now.subrange(start + at, start + at + new) == out.take(new),
{
    let off = start + at;
    lemma_offsets(was, count, e, count);
    assert(count <= prefix_of(count));
    assert forall|k: int| 0 <= k < off && k != e implies #[trigger] now[k] == was[k] by {
        if k >= start {
            assert(to[k - start] == from[k - start]);
        }
    }
    assert forall|k: int| 0 <= k < used - off - old implies #[trigger] now[off + new + k] == was[off + old + k] by {
        let m = at + old + k;
        assert(to[at + new + k] == from[at + old + k]);
        assert(from[m] == was[start + m]);
        assert(now[off + new + k] == to[off + new + k - start]);
    }
    assert forall|x: int| 0 <= x < new implies #[trigger] now.subrange(off, off + new)[x] == out.take(new)[x] by {
        assert(now[off + x] == to[off + x - start]);
        assert(to[at + x] == out[at + x - at]);
    }
    assert(now.subrange(off, off + new) =~= out.take(new));
}

/// What a splice does, as a number: 0 puts a head in, 1 swaps one, 2 drops one.
spec fn kind_of(change: Change<'_>) -> int {
    match change {
        Change::Put(..) => 0,
        Change::Swap(..) => 1,
        Change::Drop => 2,
    }
}

/// The heads a list of `count` holds after a splice of `kind`.
pub(super) open spec fn count_after(kind: int, count: int) -> int {
    count + 1 - kind
}

/// The head that head `j` of a list after a splice of `kind` at `e` was, or -1 for the new.
pub(super) open spec fn source(kind: int, e: int, j: int) -> int {
    if kind == 0 {
        if j < e { j } else if j == e { -1 } else { j - 1 }
    } else if kind == 1 {
        if j == e { -1 } else { j }
    } else {
        if j < e { j } else { j + 1 }
    }
}

/// How many heads of the list before a splice of `kind` at `e` are before head `j` after it.
pub(super) open spec fn heads_before(kind: int, e: int, j: int) -> int {
    if j <= e { j } else if kind == 0 { j - 1 } else if kind == 1 { j } else { j + 1 }
}

/// The bytes the head a splice of `kind` drops or swaps out takes: none for a put.
pub(super) open spec fn gone_of(was: Seq<u8>, kind: int, e: int) -> int {
    if kind == 0 { 0 } else { was[e] as int }
}

/// An extent `now` that is `was`, of a list of `count`, after a splice of `kind` at `e` putting
/// in a head of `put` bytes (none for a drop): the sizes of the heads kept, the heads before `e`
/// past the new front, the new head's size and the heads past `e` after it.
pub(super) open spec fn spliced_ext(now: Seq<u8>, was: Seq<u8>, count: int, kind: int, e: int, put: int) -> bool {
    let (n, p, q) = (count_after(kind, count), prefix_of(count), prefix_of(count_after(kind, count)));
    let (off, used, gone) = (offset_in(was, count, e), offset_in(was, count, count), gone_of(was, kind, e));
    &&& forall|j: int| 0 <= j < n && source(kind, e, j) >= 0 ==> #[trigger] now[j] == was[source(kind, e, j)]
    &&& kind < 2 ==> now[e] == put
    &&& forall|x: int| 0 <= x < off - p ==> #[trigger] now[q + x] == was[p + x]
    &&& forall|x: int| 0 <= x < used - off - gone ==> #[trigger] now[off - p + q + put + x] == was[off + gone + x]
}

/// The offsets of the heads after a splice.
proof fn lemma_offsets_spliced(now: Seq<u8>, was: Seq<u8>, count: int, kind: int, e: int, put: int, j: int)
    requires
        0 <= kind <= 2,
        0 <= e,
        kind == 0 ==> e <= count,
        kind > 0 ==> e < count,
        0 <= j <= count_after(kind, count),
        forall|i: int| 0 <= i < count_after(kind, count) && source(kind, e, i) >= 0 ==> #[trigger] now[i] == was[source(kind, e, i)],
        kind < 2 ==> now[e] == put,
        kind == 2 ==> put == 0,
    ensures
        offset_in(now, count_after(kind, count), j) == offset_in(was, count, heads_before(kind, e, j))
            - prefix_of(count) + prefix_of(count_after(kind, count)) + if j > e { put - gone_of(was, kind, e) } else { 0 },
    decreases j,
{
    if j > 0 {
        lemma_offsets_spliced(now, was, count, kind, e, put, j - 1);
        let n = count_after(kind, count);
        if kind == 2 && j - 1 >= e {
            assert(now[j - 1] == was[j]);
            if j - 1 == e {
                assert(offset_in(was, count, j + 1) == offset_in(was, count, j) + was[j]);
                assert(offset_in(was, count, e + 1) == offset_in(was, count, e) + was[e]);
            }
        }
    }
}

/// What [`spliced_ext`] gives the heads: their offsets, the bytes of those kept and the bytes in
/// use.
proof fn lemma_spliced_ext(now: Seq<u8>, was: Seq<u8>, count: int, kind: int, e: int, put: int)
    requires
        0 <= kind <= 2,
        0 <= e,
        kind == 0 ==> e <= count,
        kind > 0 ==> e < count,
        count <= MOST,
        count_after(kind, count) <= MOST,
        kind == 2 ==> put == 0,
        put >= 0,
        spliced_ext(now, was, count, kind, e, put),
        offset_in(was, count, count) <= was.len(),
        offset_in(was, count, count) - prefix_of(count) + prefix_of(count_after(kind, count)) + put
            - gone_of(was, kind, e) <= now.len(),
    ensures
        forall|j: int| 0 <= j <= count_after(kind, count) ==> #[trigger] offset_in(now, count_after(kind, count), j)
            == offset_in(was, count, heads_before(kind, e, j)) - prefix_of(count) + prefix_of(count_after(kind, count))
            + if j > e { put - gone_of(was, kind, e) } else { 0 },
        offset_in(now, count_after(kind, count), e) == offset_in(was, count, e) - prefix_of(count) + prefix_of(count_after(kind, count)),
        offset_in(now, count_after(kind, count), count_after(kind, count)) == offset_in(was, count, count) - prefix_of(count)
            + prefix_of(count_after(kind, count)) + put - gone_of(was, kind, e),
        forall|j: int| 0 <= j < count_after(kind, count) && source(kind, e, j) >= 0
            ==> #[trigger] piece(now, count_after(kind, count), j) == piece(was, count, source(kind, e, j)),
{
    let (n, p, q) = (count_after(kind, count), prefix_of(count), prefix_of(count_after(kind, count)));
    let (off, used, gone) = (offset_in(was, count, e), offset_in(was, count, count), gone_of(was, kind, e));
    assert forall|j: int| 0 <= j <= n implies #[trigger] offset_in(now, n, j)
        == offset_in(was, count, heads_before(kind, e, j)) - p + q + if j > e { put - gone } else { 0 } by {
        lemma_offsets_spliced(now, was, count, kind, e, put, j);
    }
    lemma_offsets_spliced(now, was, count, kind, e, put, e);
    lemma_offsets_spliced(now, was, count, kind, e, put, n);
    if kind > 0 {
        lemma_offsets(was, count, e, e + 1);
    }
    lemma_offsets(was, count, e, count);
    if kind == 2 && e == count - 1 {
        assert(offset_in(was, count, count) == offset_in(was, count, e) + was[e]);
    } else {
        assert(heads_before(kind, e, n) == count);
    }
    assert forall|j: int| 0 <= j < n && source(kind, e, j) >= 0 implies #[trigger] piece(now, n, j) == piece(was, count, source(kind, e, j)) by {
        let s = source(kind, e, j);
        lemma_offsets_spliced(now, was, count, kind, e, put, j);
        let (o, r) = (offset_in(now, n, j), offset_in(was, count, s));
        assert(now[j] == was[s]);
        lemma_offsets(was, count, s, count);
        if s < e {
            lemma_offsets(was, count, s, e);
            assert(heads_before(kind, e, j) == s);
            assert(o == r - p + q);
            assert forall|m: int| 0 <= m < was[s] implies #[trigger] now.subrange(o, o + now[j])[m] == was.subrange(r, r + was[s])[m] by {
                assert(now[q + (r - p + m)] == was[p + (r - p + m)]);
            }
        } else {
            lemma_offsets(was, count, e, s);
            if kind > 0 && s > e {
                lemma_offsets(was, count, e + 1, s);
            }
            assert(heads_before(kind, e, j) == s || (kind == 2 && j == e && s == e + 1));
            assert(r >= off + gone);
            assert(o == r - p + q + put - gone);
            assert forall|m: int| 0 <= m < was[s] implies #[trigger] now.subrange(o, o + now[j])[m] == was.subrange(r, r + was[s])[m] by {
                assert(now[off - p + q + put + (r - off - gone + m)] == was[off + gone + (r - off - gone + m)]);
            }
        }
        assert(now.subrange(o, o + now[j]) =~= was.subrange(r, r + was[s]));
    }
}

/// Byte `j` of the word `w`, least significant first.
pub(super) open spec fn byte_of(w: u64, j: int) -> u8 {
    ((w >> (8 * j) as u64) & 0xffu64) as u8
}

/// The bytes of a word of hints with `mark` put in at byte `i`, those from it on moved up one.
proof fn lemma_hint_put(old: u64, i: int, mark: u64, j: int)
    requires
        0 <= i < 8,
        0 <= j < 8,
        mark < 256,
    ensures
        byte_of((old & ((1u64 << (8 * i) as u64) - 1) as u64) | ((old & !(((1u64 << (8 * i) as u64) - 1) as u64)) << 8u64)
            | (mark << (8 * i) as u64), j)
            == if j < i { byte_of(old, j) } else if j == i { mark as u8 } else { byte_of(old, j - 1) },
{
    let (a, b) = ((8 * i) as u64, (8 * j) as u64);
    let low = ((1u64 << a) - 1) as u64;
    let r = (old & low) | ((old & !low) << 8u64) | (mark << a);
    assert(a <= 56 && b <= 56 && (a == b || a + 8 <= b || b + 8 <= a) && mark < 256 && low == ((1u64 << a) - 1) as u64
        && r == (old & low) | ((old & !low) << 8u64) | (mark << a)
        ==> (r >> b) & 0xffu64 == if b + 8 <= a { (old >> b) & 0xffu64 } else if a == b { mark } else { (old >> ((b - 8) as u64)) & 0xffu64 })
        by (bit_vector);
    if j > i {
        assert((8 * (j - 1)) as u64 == (b - 8) as u64);
    }
}

/// The bytes of a word of hints with byte `i` dropped, those past it moved down one and `next`
/// put in at the top.
proof fn lemma_hint_drop(old: u64, i: int, next: u64, j: int)
    requires
        0 <= i < 8,
        0 <= j < 8,
        next < 256,
    ensures
        byte_of((old & ((1u64 << (8 * i) as u64) - 1) as u64) | ((old >> 8u64) & !(((1u64 << (8 * i) as u64) - 1) as u64))
            | (next << 56u64), j)
            == if j < i { byte_of(old, j) } else if j < 7 { byte_of(old, j + 1) } else { next as u8 },
{
    let (a, b) = ((8 * i) as u64, (8 * j) as u64);
    let low = ((1u64 << a) - 1) as u64;
    let r = (old & low) | ((old >> 8u64) & !low) | (next << 56u64);
    if j < i {
        assert(b + 8 <= a && a <= 56 && next < 256 && low == ((1u64 << a) - 1) as u64
            && r == (old & low) | ((old >> 8u64) & !low) | (next << 56u64)
            ==> (r >> b) & 0xffu64 == (old >> b) & 0xffu64) by (bit_vector);
    } else if j < 7 {
        assert(a <= b && b + 8 <= 56 && next < 256 && low == ((1u64 << a) - 1) as u64
            && r == (old & low) | ((old >> 8u64) & !low) | (next << 56u64)
            ==> (r >> b) & 0xffu64 == (old >> ((b + 8) as u64)) & 0xffu64) by (bit_vector);
        assert((8 * (j + 1)) as u64 == (b + 8) as u64);
    } else {
        assert(a <= b && b == 56 && next < 256 && low == ((1u64 << a) - 1) as u64
            && r == (old & low) | ((old >> 8u64) & !low) | (next << 56u64)
            ==> (r >> b) & 0xffu64 == next) by (bit_vector);
    }
}

/// A word of sizes with `z` put at lane `a`, below which it held lanes only.
proof fn lemma_lane_add(s: u64, k: int, z: u64, j: int)
    requires
        0 <= k < 8,
        0 <= j <= k,
        z < 32,
        s < 1u64 << (5 * k) as u64,
    ensures
        (s | (z << (5 * k) as u64)) < 1u64 << (5 * (k + 1)) as u64,
        ((s | (z << (5 * k) as u64)) >> (5 * j) as u64) & 31u64 == if j == k { z } else { (s >> (5 * j) as u64) & 31u64 },
{
    let (a, b, c) = ((5 * k) as u64, (5 * j) as u64, (5 * (k + 1)) as u64);
    assert(a <= 35 && c == a + 5 && b <= a && (b == a || b + 5 <= a) && z < 32 && s < 1u64 << a
        ==> (s | (z << a)) < 1u64 << c
            && ((s | (z << a)) >> b) & 31u64 == if b == a { z } else { (s >> b) & 31u64 }) by (bit_vector);
}

/// The size of the head `change` puts in: none for a drop.
spec fn put_of(change: Change<'_>) -> int {
    match change {
        Change::Put(_, size) | Change::Swap(_, size) => size as int,
        Change::Drop => 0,
    }
}

/// The hint the new head of `change` at `e` has: its key's for a put, the head's it swaps for
/// a swap.
spec fn new_hint<M: Memory>(before: &Store<M>, list: List, e: int, change: Change<'_>) -> u8 {
    match change {
        Change::Put(head, _) => hint_of(head.spec_key()),
        _ => list.hint_of(before, e),
    }
}

/// The hint of head `j`, past the record's, in the extent `ext` of a list of `n`.
pub(super) open spec fn ext_hint(ext: Seq<u8>, n: int, j: int) -> u8 {
    ext[n + j - HINTS]
}

/// The hint at head `j` of `list`, its extent `ext`: the record's for its first heads, the
/// extent's past them.
pub(super) open spec fn hint_from(list: List, ext: Seq<u8>, j: int) -> u8 {
    if j < HINTS { list.hint_at(j) } else { ext[list.count + j - HINTS] }
}

/// [`new_hint`] of `list`, its extent `ext`.
spec fn new_hint_from(list: List, ext: Seq<u8>, e: int, change: Change<'_>) -> u8 {
    match change {
        Change::Put(head, _) => hint_of(head.spec_key()),
        _ => hint_from(list, ext, e),
    }
}

/// `next`, in the store `after`, is `list`, as the store `before` held it, with `change` made at
/// its `e`-th head: the heads kept, with their sizes and hints, and the new one written there.
spec fn spliced<M: Memory>(after: &Store<M>, before: &Store<M>, list: List, next: List, e: int, change: Change<'_>) -> bool {
    let (was, now, kind) = (list.ext(before), next.ext(after), kind_of(change));
    &&& next.wf()
    &&& next.right(after)
    &&& next.count == count_after(kind, list.count as int)
    &&& 0 <= e
    &&& if kind == 0 { e <= list.count } else { e < list.count }
    &&& forall|j: int| 0 <= j < next.count && source(kind, e, j) >= 0 ==> {
        &&& #[trigger] next.head_at(after, j) == list.head_at(before, source(kind, e, j))
        &&& now[j] == was[source(kind, e, j)]
        &&& next.hint_of(after, j) == list.hint_of(before, source(kind, e, j))
    }
    &&& match change {
        Change::Put(head, size) | Change::Swap(head, size) => {
            &&& now[e] == size
            &&& head.written(Slot::Fit(size), next.head_at(after, e))
            &&& next.hint_of(after, e) == new_hint(before, list, e, change)
        },
        Change::Drop => true,
    }
}

/// A list laid out as [`spliced_ext`] says, its sizes, hints and bytes in use following, is
/// [`spliced`].
proof fn lemma_spliced<M: Memory>(after: &Store<M>, before: &Store<M>, list: List, next: List, e: int, change: Change<'_>)
    requires
        list.wf(),
        list.right(before),
        next.wf(),
        0 <= e,
        kind_of(change) == 0 ==> e <= list.count,
        kind_of(change) > 0 ==> e < list.count,
        count_after(kind_of(change), list.count as int) <= MOST,
        kind_of(change) < 2 ==> NAME <= put_of(change) <= FULL,
        next.count == count_after(kind_of(change), list.count as int),
        after.owns(next.base as int, size_of(next.class.id()) as int),
        next.base + size_of(next.class.id()) <= u64::MAX,
        next.used == list.used - prefix_of(list.count as int) + prefix_of(next.count as int) + put_of(change)
            - gone_of(list.ext(before), kind_of(change), e),
        next.used <= size_of(next.class.id()),
        forall|j: int| 0 <= j < next.count && j < HINTS ==> #[trigger] next.size_at(j) == next.ext(after)[j],
        spliced_ext(next.ext(after), list.ext(before), list.count as int, kind_of(change), e, put_of(change)),
        match change {
            Change::Put(head, size) | Change::Swap(head, size) => head.written(Slot::Fit(size),
                next.ext(after).subrange(list.offset(before, e) - prefix_of(list.count as int) + prefix_of(next.count as int),
                    list.offset(before, e) - prefix_of(list.count as int) + prefix_of(next.count as int) + size)),
            Change::Drop => true,
        },
        forall|j: int| 0 <= j < next.count ==> #[trigger] next.hint_of(after, j)
            == if source(kind_of(change), e, j) >= 0 { list.hint_of(before, source(kind_of(change), e, j)) } else { new_hint(before, list, e, change) },
    ensures
        spliced(after, before, list, next, e, change),
{
    let (was, now, kind, count) = (list.ext(before), next.ext(after), kind_of(change), list.count as int);
    let (n, put) = (next.count as int, put_of(change));
    let len = size_of(next.class.id());
    lemma_spliced_ext(now, was, count, kind, e, put);
    assert(next.right(after)) by {
        assert forall|i: int| 0 <= i < n implies NAME <= #[trigger] now[i] <= FULL by {
            if source(kind, e, i) >= 0 {
                assert(now[i] == was[source(kind, e, i)]);
            }
        }
    }
    assert forall|j: int| 0 <= j < n && source(kind, e, j) >= 0 implies {
        &&& #[trigger] next.head_at(after, j) == list.head_at(before, source(kind, e, j))
        &&& now[j] == was[source(kind, e, j)]
        &&& next.hint_of(after, j) == list.hint_of(before, source(kind, e, j))
    } by {
        let s = source(kind, e, j);
        let (o, r) = (offset_in(now, n, j), offset_in(was, count, s));
        lemma_offsets(now, n, j, n);
        lemma_offsets(was, count, s, count);
        lemma_bytes_within(after.owned(), next.base as nat, len, o, now[j] as int);
        lemma_bytes_within(before.owned(), list.base as nat, size_of(list.class.id()), r, was[s] as int);
        assert(piece(now, n, j) == piece(was, count, s));
    }
    if kind < 2 {
        let off = offset_in(now, n, e);
        lemma_offsets(now, n, e, n);
        lemma_bytes_within(after.owned(), next.base as nat, len, off, put);
    }
}

/// The heads of a list take three bytes each at least.
proof fn lemma_offset_least(ext: Seq<u8>, count: int, j: int)
    requires
        0 <= j <= count,
        forall|i: int| 0 <= i < count ==> NAME <= #[trigger] ext[i],
    ensures
        offset_in(ext, count, j) >= prefix_of(count) + 3 * j,
    decreases j,
{
    if j > 0 {
        lemma_offset_least(ext, count, j - 1);
    }
}

/// Each class's extents are no smaller than the class's below.
proof fn lemma_size_rises(c: int)
    requires
        0 <= c < SLAB_CLASSES,
    ensures
        size_of(c) <= size_of(c + 1),
{
}

/// [`spliced_ext`] holds of the bytes of a list in use alone.
proof fn lemma_spliced_same(now: Seq<u8>, to: Seq<u8>, was: Seq<u8>, count: int, kind: int, e: int, put: int)
    requires
        spliced_ext(to, was, count, kind, e, put),
        put >= 0,
        0 <= kind <= 2,
        0 <= e,
        kind > 0 ==> e < count,
        kind == 0 ==> e <= count,
        count <= MOST,
        offset_in(was, count, count) <= was.len(),
        forall|k: int| 0 <= k < offset_in(was, count, count) - prefix_of(count) + prefix_of(count_after(kind, count)) + put
            - gone_of(was, kind, e) ==> #[trigger] now[k] == to[k],
    ensures
        spliced_ext(now, was, count, kind, e, put),
{
    let (n, p, q) = (count_after(kind, count), prefix_of(count), prefix_of(count_after(kind, count)));
    let (off, used, gone) = (offset_in(was, count, e), offset_in(was, count, count), gone_of(was, kind, e));
    lemma_offsets(was, count, e, count);
    if kind > 0 {
        lemma_offsets(was, count, e, e + 1);
    }
    assert(count <= p);
    assert(n <= q);
    lemma_offset_front(was, count, e);
    assert(off + gone <= used);
    assert forall|j: int| 0 <= j < n && source(kind, e, j) >= 0 implies #[trigger] now[j] == was[source(kind, e, j)] by {
        assert(to[j] == was[source(kind, e, j)]);
    }
    if kind < 2 {
        assert(to[e] == put);
    }
    assert forall|x: int| 0 <= x < off - p implies #[trigger] now[q + x] == was[p + x] by {
        assert(to[q + x] == was[p + x]);
    }
    assert forall|x: int| 0 <= x < used - off - gone implies #[trigger] now[off - p + q + put + x] == was[off + gone + x] by {
        assert(to[off - p + q + put + x] == was[off + gone + x]);
    }
}

/// `after` is `before` with only the bytes it owns changed: the same well-formed store, records
/// and room.
pub(super) open spec fn only_bytes<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.spare() == before.spare()
    &&& after.nodes() == before.nodes()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
}

/// The bytes `after` a copy of `len` bytes from `from` to `to` in the bytes `before`.
pub(super) open spec fn copied(after: Map<nat, u8>, before: Map<nat, u8>, from: int, to: int, len: int) -> bool {
    &&& after.dom() == before.dom()
    &&& forall|a: nat| #[trigger] after.contains_key(a)
        ==> after[a] == if to <= a < to + len { before[(from + a - to) as nat] } else { before[a] }
}

/// The bytes `after` [`move_parts`] moved the parts `before` and `rest`, each an offset in the
/// extent at `from`, an offset in the one at `to` and a length, in the bytes `was`.
pub(super) open spec fn parts_moved(after: Map<nat, u8>, was: Map<nat, u8>, from: int, to: int, before: (u64, u64, u64), rest: (u64, u64, u64)) -> bool {
    let ((bs, bd, bl), (rs, rd, rl)) = (before, rest);
    &&& after.dom() == was.dom()
    &&& forall|a: nat| #[trigger] after.contains_key(a) ==> after[a] == if to + bd <= a < to + bd + bl {
        was[(from + bs + a - to - bd) as nat]
    } else if to + rd <= a < to + rd + rl {
        was[(from + rs + a - to - rd) as nat]
    } else {
        was[a]
    }
}

/// A swap [`swapped`] is [`spliced`].
proof fn lemma_swap_spliced<M: Memory>(after: &Store<M>, before: &Store<M>, list: List, next: List, e: int, change: Change<'_>)
    requires
        match change {
            Change::Swap(head, size) => swapped(after, before, list, next, e, *head, size),
            _ => false,
        },
    ensures
        spliced(after, before, list, next, e, change),
{
}

/// The list's first `len` bytes are in `peek`, and a full head's more fit there.
pub(super) open spec fn front_read<M: Memory>(store: &Store<M>, list: List, peek: Seq<u8>, len: int) -> bool {
    &&& prefix_of(list.count as int) <= len
    &&& len + FULL <= peek.len()
    &&& len <= size_of(list.class.id())
    &&& forall|k: int| 0 <= k < len ==> #[trigger] peek[k] == list.ext(store)[k]
}

/// `e` is where a head of rank `want` goes among the list's `heads`: past those of lower ranks,
/// before those of higher.
pub(super) open spec fn sought<M: Memory>(store: &Store<M>, list: List, heads: Seq<Head>, e: Entry, want: int) -> bool {
    &&& e.index <= list.count
    &&& e.offset == list.offset(store, e.index as int)
    &&& forall|i: int| 0 <= i < e.index ==> #[trigger] rank_of(heads[i].spec_key()) < want
    &&& forall|i: int| e.index <= i < list.count ==> #[trigger] rank_of(heads[i].spec_key()) > want
}

/// The sum of `sizes`.
pub(super) open spec fn sum_of(sizes: Seq<u8>) -> int
    decreases sizes.len(),
{
    if sizes.len() == 0 { 0 } else { sum_of(sizes.drop_last()) + sizes.last() }
}

/// The heads from `i` to `j` of a list take the sum of their sizes.
proof fn lemma_offsets_sum(ext: Seq<u8>, count: int, i: int, j: int)
    requires
        0 <= i <= j <= ext.len(),
    ensures
        offset_in(ext, count, j) - offset_in(ext, count, i) == sum_of(ext.subrange(i, j)),
    decreases j - i,
{
    if i < j {
        lemma_offsets_sum(ext, count, i, j - 1);
        assert(ext.subrange(i, j).drop_last() =~= ext.subrange(i, j - 1));
    }
}

/// Sums of the first bytes of `s`, one at a time.
proof fn lemma_sum_step(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        sum_of(s.subrange(0, k + 1)) == sum_of(s.subrange(0, k)) + s[k],
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));
}

/// The sum of a word's bytes, each below 32, by adding it to itself shifted: no sum carries
/// past its byte.
proof fn lemma_lane_sum(w: u64, x: u64, y: u64, z: u64)
    requires
        w & 0xe0e0_e0e0_e0e0_e0e0u64 == 0,
        x == w + (w >> 8u64),
        y == x + (x >> 16u64),
        z == y + (y >> 32u64),
    ensures
        z & 0xffu64 == (w & 0xffu64) + ((w >> 8u64) & 0xffu64) + ((w >> 16u64) & 0xffu64) + ((w >> 24u64) & 0xffu64)
            + ((w >> 32u64) & 0xffu64) + ((w >> 40u64) & 0xffu64) + ((w >> 48u64) & 0xffu64) + ((w >> 56u64) & 0xffu64),
{
    assert(z & 0xffu64 == (w & 0xffu64) + ((w >> 8u64) & 0xffu64) + ((w >> 16u64) & 0xffu64) + ((w >> 24u64) & 0xffu64)
        + ((w >> 32u64) & 0xffu64) + ((w >> 40u64) & 0xffu64) + ((w >> 48u64) & 0xffu64) + ((w >> 56u64) & 0xffu64))
        by (bit_vector)
        requires
            w & 0xe0e0_e0e0_e0e0_e0e0u64 == 0,
            x == w + (w >> 8u64),
            y == x + (x >> 16u64),
            z == y + (y >> 32u64);
}

/// A word of bytes below 32 has none of their top three bits.
proof fn lemma_small_lanes(w: u64, s: Seq<u8>)
    requires
        s.len() == 8,
        forall|j: int| 0 <= j < 8 ==> #[trigger] s[j] == ((w >> (8 * j) as u64) & 0xff) as u8,
        forall|j: int| 0 <= j < 8 ==> #[trigger] s[j] < 32,
    ensures
        w & 0xe0e0_e0e0_e0e0_e0e0u64 == 0,
        (w >> 0u64) & 0xffu64 == s[0] as u64,
        (w >> 8u64) & 0xffu64 == s[1] as u64,
        (w >> 16u64) & 0xffu64 == s[2] as u64,
        (w >> 24u64) & 0xffu64 == s[3] as u64,
        (w >> 32u64) & 0xffu64 == s[4] as u64,
        (w >> 40u64) & 0xffu64 == s[5] as u64,
        (w >> 48u64) & 0xffu64 == s[6] as u64,
        (w >> 56u64) & 0xffu64 == s[7] as u64,
{
    assert forall|j: int| 0 <= j < 8 implies s[j] as u64 == #[trigger] ((w >> (8 * j) as u64) & 0xffu64) by {
        let t = (8 * j) as u64;
        assert((w >> t) & 0xffu64 < 256) by (bit_vector);
    }
    assert(((w >> (8 * 0) as u64) & 0xffu64) == s[0] as u64);
    assert(((w >> (8 * 1) as u64) & 0xffu64) == s[1] as u64);
    assert(((w >> (8 * 2) as u64) & 0xffu64) == s[2] as u64);
    assert(((w >> (8 * 3) as u64) & 0xffu64) == s[3] as u64);
    assert(((w >> (8 * 4) as u64) & 0xffu64) == s[4] as u64);
    assert(((w >> (8 * 5) as u64) & 0xffu64) == s[5] as u64);
    assert(((w >> (8 * 6) as u64) & 0xffu64) == s[6] as u64);
    assert(((w >> (8 * 7) as u64) & 0xffu64) == s[7] as u64);
    let (a, b, c, d) = ((w >> 0u64) & 0xffu64, (w >> 8u64) & 0xffu64, (w >> 16u64) & 0xffu64, (w >> 24u64) & 0xffu64);
    let (e, f, g, h) = ((w >> 32u64) & 0xffu64, (w >> 40u64) & 0xffu64, (w >> 48u64) & 0xffu64, (w >> 56u64) & 0xffu64);
    assert(s[0] < 32 && s[1] < 32 && s[2] < 32 && s[3] < 32 && s[4] < 32 && s[5] < 32 && s[6] < 32 && s[7] < 32);
    assert(a < 32 && b < 32 && c < 32 && d < 32 && e < 32 && f < 32 && g < 32 && h < 32 ==> w & 0xe0e0_e0e0_e0e0_e0e0u64 == 0)
        by (bit_vector)
        requires
            a == (w >> 0u64) & 0xffu64, b == (w >> 8u64) & 0xffu64, c == (w >> 16u64) & 0xffu64, d == (w >> 24u64) & 0xffu64,
            e == (w >> 32u64) & 0xffu64, f == (w >> 40u64) & 0xffu64, g == (w >> 48u64) & 0xffu64, h == (w >> 56u64) & 0xffu64;
}

/// No sum of [`lemma_lane_sum`] overflows.
proof fn lemma_lane_bounds(w: u64, x: u64, y: u64)
    requires
        w & 0xe0e0_e0e0_e0e0_e0e0u64 == 0,
    ensures
        w + (w >> 8u64) <= 0x3f3f_3f3f_3f3f_3f3fu64,
        x <= 0x3f3f_3f3f_3f3f_3f3fu64 ==> x + (x >> 16u64) <= 0x7f7f_7f7f_7f7f_7f7fu64,
        y <= 0x7f7f_7f7f_7f7f_7f7fu64 ==> y + (y >> 32u64) <= u64::MAX,
{
    assert(w & 0xe0e0_e0e0_e0e0_e0e0u64 == 0 ==> w <= 0x1f1f_1f1f_1f1f_1f1fu64) by (bit_vector);
    assert(w <= 0x1f1f_1f1f_1f1f_1f1fu64 ==> (w >> 8u64) <= 0x1f_1f1f_1f1f_1f1fu64) by (bit_vector);
    assert(x <= 0x3f3f_3f3f_3f3f_3f3fu64 ==> (x >> 16u64) <= 0x3f3f_3f3f_3f3fu64) by (bit_vector);
    assert(y <= 0x7f7f_7f7f_7f7f_7f7fu64 ==> (y >> 32u64) <= 0x7f7f_7f7fu64) by (bit_vector);
}

/// Heads of at most [`FULL`] bytes each take at most that many apiece.
proof fn lemma_offsets_most(ext: Seq<u8>, count: int, i: int, j: int)
    requires
        0 <= i <= j <= count,
        forall|k: int| 0 <= k < count ==> #[trigger] ext[k] <= FULL,
    ensures
        offset_in(ext, count, j) - offset_in(ext, count, i) <= FULL * (j - i),
    decreases j - i,
{
    if i < j {
        lemma_offsets_most(ext, count, i, j - 1);
    }
}

/// A splice leaves a list of at most [`MOST`] heads of at most [`FULL`] bytes, which a page holds.
proof fn lemma_splice_fits(ext: Seq<u8>, count: int, kind: int, e: int, put: int)
    requires
        0 <= e,
        if kind == 0 { e <= count } else { e < count },
        0 <= kind <= 2,
        count_after(kind, count) <= MOST,
        0 <= put <= FULL,
        kind == 2 ==> put == 0,
        forall|k: int| 0 <= k < count ==> #[trigger] ext[k] <= FULL,
    ensures
        offset_in(ext, count, count) + prefix_of(count_after(kind, count)) + put - prefix_of(count) - gone_of(ext, kind, e) <= PAGE,
{
    let n = count_after(kind, count);
    lemma_offsets_most(ext, count, 0, count);
    if kind > 0 {
        lemma_offsets_most(ext, count, 0, e);
        lemma_offsets_most(ext, count, e + 1, count);
        assert(offset_in(ext, count, e + 1) == offset_in(ext, count, e) + ext[e]);
    }
    let sum = offset_in(ext, count, count) - prefix_of(count) - gone_of(ext, kind, e) + put;
    assert(FULL * n <= FULL * 164) by (nonlinear_arith)
        requires n <= 164;
    assert(FULL * (count - 1) == FULL * count - FULL) by (nonlinear_arith);
    assert(FULL * (count + 1) == FULL * count + FULL) by (nonlinear_arith);
    assert(offset_in(ext, count, 0) == prefix_of(count));
    if kind == 0 {
        assert(n == count + 1);
        assert(sum <= FULL * count + FULL);
    } else if kind == 1 {
        assert(n == count);
        assert(sum <= FULL * (count - 1) + FULL);
    } else {
        assert(n == count - 1);
        assert(sum <= FULL * (count - 1));
    }
    assert(sum <= FULL * n);
    assert(prefix_of(n) <= 320);
    assert(FULL == 23 && PAGE == 4096);
}

/// `next`, in the store `after`, is `list`, as the store `before` held it, after a splice of
/// `kind` at `e` putting in `head` in a slot of `size` (none for a drop): the heads kept, with
/// their sizes and hints, and the new one written there with its hint.
pub(super) open spec fn respliced<M: Memory>(after: &Store<M>, before: &Store<M>, list: List, next: List, kind: int, e: int, head: Head, size: u8) -> bool {
    let (was, now) = (list.ext(before), next.ext(after));
    &&& next.wf()
    &&& next.right(after)
    &&& 0 <= kind <= 2
    &&& next.count == count_after(kind, list.count as int)
    &&& 0 <= e
    &&& if kind == 0 { e <= list.count } else { e < list.count }
    &&& forall|j: int| 0 <= j < next.count && source(kind, e, j) >= 0 ==> {
        &&& #[trigger] next.head_at(after, j) == list.head_at(before, source(kind, e, j))
        &&& now[j] == was[source(kind, e, j)]
        &&& next.hint_of(after, j) == list.hint_of(before, source(kind, e, j))
    }
    &&& kind < 2 ==> {
        &&& now[e] == size
        &&& head.written(Slot::Fit(size), next.head_at(after, e))
        &&& next.hint_of(after, e) == if kind == 0 { hint_of(head.spec_key()) } else { list.hint_of(before, e) }
    }
}

/// A splice is [`respliced`].
proof fn lemma_respliced<M: Memory>(after: &Store<M>, before: &Store<M>, list: List, next: List, e: int, change: Change<'_>, head: Head, size: u8)
    requires
        spliced(after, before, list, next, e, change),
        match change {
            Change::Put(h, s) | Change::Swap(h, s) => *h == head && s == size,
            Change::Drop => true,
        },
    ensures
        respliced(after, before, list, next, kind_of(change), e, head, size),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl List {
    /// The list a record's `bytes` name, if they name one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            bytes.len() >= RECORD,
        ensures
            r matches Some(list) ==> list.named(bytes@),
            ((front_of(bytes@) >> 16u64) & 0xffu64) <= SLAB_CLASSES ==> r is Some,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no specification of `u64::to_le_bytes`; each cast keeps the bits masked"
    )]
    pub(super) fn of(bytes: &[u8]) -> Option<Self> {
        // Read a word at a time, at the words' own places: the record was written so, and a read
        // across two writes waits for both.
        let front = le::u64_at(bytes, 0);
        let middle = le::u64_at(bytes, 8);
        let back = le::u64_at(bytes, 16);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((front >> 16u64) & 0xffu64 < 256 && (front >> 8u64) & 0xffu64 < 256) by (bit_vector);
            assert((back >> 40u64) & 0x1fffu64 < 0x10000) by (bit_vector);
            assert(middle & 0xff_ffff_ffffu64 < 0x100_0000_0000) by (bit_vector);
        }
        let class = Class::of(((front >> 16) & 0xff) as u8)?;
        Some(Self {
            count: ((front >> 8) & 0xff) as u8,
            class,
            base: (middle & 0xff_ffff_ffff) * 16,
            used: ((back >> 40) & 0x1fff) as u16,
            hints: (front >> 24) | (middle & 0xffff_ff00_0000_0000),
            sizes: back & 0xff_ffff_ffff,
        })
    }

    /// The record's first three words naming the list: its length, class, hints, extent (in
    /// sixteens), the sizes of its first heads and the bytes it uses.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r[0] == LIST as u64 | (self.count as u64) << 8u64 | (self.class.id() as u64) << 16u64 | self.hints << 24u64,
            r[1] == self.base / 16 | (self.hints & 0xffff_ff00_0000_0000u64),
            r[2] == self.sizes | (self.used as u64) << 40u64,
    ))]
    fn words(&self) -> [u64; 3] {
        let hints = self.hints;
        let front = u64::from(LIST)
            | u64::from(self.count) << 8
            | u64::from(self.class.index()) << 16
            | hints << 24;
        let middle = (self.base / 16) | (hints & 0xffff_ff00_0000_0000);
        let back = self.sizes | u64::from(self.used) << 40;
        [front, middle, back]
    }

    /// The size of the `j`-th head, `j` below [`HINTS`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            j < HINTS,
        ensures
            r as int == self.size_at(j as int),
    ))]
    #[expect(clippy::as_conversions, reason = "a size is the masked five bits")]
    const fn size(&self, j: usize) -> u8 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let (h, s) = (self.sizes, (5 * j) as u64);
            assert((h >> s) & 31u64 < 32) by (bit_vector);
        }
        ((self.sizes >> (5 * j)) & 31) as u8
    }

    /// The bytes the first `j` heads take, `j` at most [`HINTS`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            j <= HINTS,
        ensures
            r as int == self.sizes_before(j as int),
    ))]
    #[expect(clippy::as_conversions, reason = "a size is the masked five bits")]
    fn before(&self, j: usize) -> usize {
        // Every lane at once, those past `j` masked off: no branch on `j`.
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = (5 * j) as u64;
            assert(s <= 40 ==> 1u64 << s >= 1) by (bit_vector);
        }
        let kept = self.sizes & ((1u64 << (5 * j)) - 1);
        let mut sum = 0;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= HINTS,
            j <= HINTS,
            kept == self.sizes & ((1u64 << (5 * j) as u64) - 1) as u64,
            sum as int == self.sizes_before(if k < j { k as int } else { j as int }),
        decreases HINTS - k,
        ))]
        while k < HINTS {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_lane(self.sizes, j as u64, k as u64);
                let (x, s) = (kept, (5 * k) as u64);
                assert((x >> s) & 31u64 < 32) by (bit_vector);
                if k < j {
                    self.lemma_sizes_before(k as int);
                }
                assert(self.sizes_before(k as int) <= 31 * k) by {
                    self.lemma_sizes_bound(k as int);
                }
            }
            sum += ((kept >> (5 * k)) & 31) as usize;
            k += 1;
        }
        sum
    }
}

/// The sizes of a list's first [`HINTS`] heads, five bits each, from the list's first `count`
/// bytes in `bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bytes.len() >= HINTS,
    ensures
        r < 0x100_0000_0000u64,
        forall|j: int| 0 <= j < HINTS ==> #[trigger] ((r >> (5 * j) as u64) & 31u64)
            == if j < count { (bytes@[j] & 31) as u64 } else { 0 },
))]
fn record_sizes(bytes: &[u8], count: usize) -> u64 {
    let mut sizes = 0u64;
    let mut k = 0;
    let mut shift = 0u64;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(0u64 < 1u64 << 0u64) by (bit_vector);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes.len() >= HINTS,
            k <= HINTS,
            shift == 5 * k,
            sizes < 1u64 << (5 * k) as u64,
            forall|j: int| 0 <= j < k ==> #[trigger] ((sizes >> (5 * j) as u64) & 31u64)
                == if j < count { (bytes@[j] & 31) as u64 } else { 0 },
        decreases HINTS - k,
    ))]
    while k < HINTS {
        let lane = match bytes.get(k) {
            Some(b) if k < count => *b & 31,
            _ => 0,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let x = bytes@[k as int];
            assert(x & 31 < 32) by (bit_vector);
            assert(lane == if k < count { x & 31 } else { 0 });
            assert forall|j: int| 0 <= j <= k implies #[trigger] (((sizes | ((lane as u64) << (5 * k) as u64)) >> (5 * j) as u64) & 31u64)
                == if j == k { lane as u64 } else { (sizes >> (5 * j) as u64) & 31u64 } by {
                lemma_lane_add(sizes, k as int, lane as u64, j);
            }
            lemma_lane_add(sizes, k as int, lane as u64, 0);
        }
        sizes |= u64::from(lane) << shift;
        k += 1;
        shift += 5;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(1u64 << 40u64 == 0x100_0000_0000u64) by (bit_vector);
    }
    sizes
}

/// An entry of a packed list: its index, where its head starts in the list and the head's size.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Entry {
    /// Its index among the heads.
    pub(super) index: u8,
    /// Its head's offset from the list's start.
    pub(super) offset: usize,
    /// Its head's size.
    pub(super) size: u8,
}

/// Bytes a lookup reads at once from a short list's start: its sizes and hints and, often, the
/// head it wants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PEEK: usize = 88;

/// Bytes of the sizes and hints of the longest list, and room past them for a head.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(clippy::as_conversions, reason = "a byte widens")]
const FRONT: usize = 2 * MOST as usize + FULL + 1;

/// Sizes a splice of a list longer than [`SPAN`](splice::SPAN) moves at once: more than the longest list has.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WIDE: usize = 176;

/// The bytes before the heads of a list of `count`: their sizes, and the hints the record lacks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count <= MOST,
    ensures
        r as int == prefix_of(count as int),
))]
const fn prefix(count: usize) -> usize {
    if count <= HINTS {
        count
    } else {
        2 * count - HINTS
    }
}

/// The rank of the head whose bytes begin `bytes`, at least three.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bytes.len() >= 3,
    ensures
        r as int == rank_of_bytes(bytes@),
))]
fn rank_in(bytes: &[u8]) -> u32 {
    let flags = match bytes.get(2) {
        Some(flags) => *flags,
        None => 0,
    };
    u32::from(le::u16_at(bytes, 0)) * 4 + u32::from(flags & 3)
}

/// The sum of `sizes`, each below 32, eight at a time.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sizes@.len() <= 0x100_0000,
        forall|k: int| 0 <= k < sizes@.len() ==> #[trigger] sizes@[k] < 32,
    ensures
        r as int == sum_of(sizes@),
))]
#[expect(clippy::as_conversions, reason = "a byte's sum widens")]
fn total(sizes: &[u8]) -> usize {
    let len = sizes.len();
    let mut sum: usize = 0;
    let mut at: usize = 0;
    // Bound: slice: `len` is the sizes' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= len,
            len == sizes@.len(),
            len <= 0x100_0000,
            sum as int == sum_of(sizes@.subrange(0, at as int)),
            sum <= 31 * at,
            forall|j: int| 0 <= j < sizes@.len() ==> #[trigger] sizes@[j] < 32,
        decreases len - at,
    ))]
    while at + 8 <= len {
        let word = le::u64_at(sizes, at);
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = window(sizes@, at as int, 8);
            le::lemma_u64_byte(s);
            lemma_small_lanes(word, s);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lane_bounds(word, 0, 0);
        }
        let pairs = word + (word >> 8);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lane_bounds(word, pairs, 0);
        }
        let quads = pairs + (pairs >> 16);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lane_bounds(word, pairs, quads);
        }
        let eights = quads + (quads >> 32);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lane_sum(word, pairs, quads, eights);
            let s = window(sizes@, at as int, 8);
            let k0 = at as int;
            assert forall|j: int| 0 <= j < 8 implies #[trigger] s[j] == sizes@[k0 + j] by {}
            lemma_sum_step(sizes@, k0);
            lemma_sum_step(sizes@, k0 + 1);
            lemma_sum_step(sizes@, k0 + 2);
            lemma_sum_step(sizes@, k0 + 3);
            lemma_sum_step(sizes@, k0 + 4);
            lemma_sum_step(sizes@, k0 + 5);
            lemma_sum_step(sizes@, k0 + 6);
            lemma_sum_step(sizes@, k0 + 7);
            assert((word >> 0u64) & 0xffu64 == word & 0xffu64) by (bit_vector);
            assert(eights & 0xffu64 < 256) by (bit_vector);
        }
        sum += (eights & 0xff) as usize;
        at += 8;
    }
    // Bound: slice: `len` is the sizes' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= len,
            len == sizes@.len(),
            len <= 0x100_0000,
            sum as int == sum_of(sizes@.subrange(0, at as int)),
            sum <= 31 * at,
            forall|j: int| 0 <= j < sizes@.len() ==> #[trigger] sizes@[j] < 32,
        decreases len - at,
    ))]
    while at < len {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_sum_step(sizes@, at as int);
        }
        if let Some(size) = sizes.get(at) {
            sum += usize::from(*size);
        }
        at += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(sizes@.subrange(0, len as int) =~= sizes@);
    }
    sum
}

/// Reads `buf.len()` bytes at `at`: a length known only at run time, kept out of line so that the
/// reads of known lengths beside it stay a few loads.
#[inline(never)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        store.owns(at as int, old(buf)@.len() as int),
    ensures
        final(buf)@ == bytes_of(store.owned(), at as nat, old(buf)@.len()),
))]
fn read_some<M: Memory>(store: &Store<M>, at: u64, buf: &mut [u8]) {
    store.read(at, buf);
}

/// The bytes of the head at `offset` of the list, of `size`: from `peek`, which holds the list's
/// first `len` bytes and a full head's more, when the head is among them, else read.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        list.right(store),
        front_read(store, *list, front.0@, front.1 as int),
        at.0 + at.1 <= size_of(list.class.id()),
        0 < at.1 <= FULL,
    ensures
        forall|k: int| 0 <= k < at.1 ==> #[trigger] r@[k] == list.ext(store)[at.0 + k],
))]
fn head_bytes<M: Memory>(
    store: &Store<M>,
    list: &List,
    at: (usize, u8),
    front: (&[u8], usize),
) -> [u8; FULL] {
    let (offset, size) = at;
    let (peek, len) = front;
    if offset + usize::from(size) <= len {
        let mut out = [0; FULL];
        let from = le::slice(peek, offset, FULL);
        le::put(&mut out, 0, from);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(from@.len() == FULL);
            assert(out@ =~= from@);
            assert forall|k: int| 0 <= k < size implies #[trigger] out@[k] == list.ext(store)[offset + k] by {
                assert(out@[k] == peek@[offset + k]);
            }
        }
        return out;
    }
    let out = read_head(store, list, offset);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < size implies #[trigger] out@[k] == list.ext(store)[offset + k] by {
            assert(offset + k < size_of(list.class.id()));
        }
    }
    out
}

/// Reads the list's first bytes into `buf`, as many as it holds but a full head's and no more than
/// `want` if the list has them, but always its sizes and hints, returning how many.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        list.right(store),
        old(buf)@.len() >= prefix_of(list.count as int) + FULL,
        old(buf)@.len() >= 32 + FULL,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        r matches Some(len) && front_read(store, *list, final(buf)@, len as int),
        want + FULL <= old(buf)@.len() && want <= size_of(list.class.id()) ==> want <= r.unwrap(),
))]
#[expect(clippy::as_conversions, reason = "a list's bytes fit a page")]
fn peek_to<M: Memory>(store: &Store<M>, list: &List, buf: &mut [u8], want: usize) -> Option<usize> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (ext, count) = (list.ext(store), list.count as int);
        list.class.lemma_valid();
        lemma_class_bytes(list.class.id());
        lemma_offsets(ext, count, count, count);
        store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
    }
    let front = prefix(usize::from(list.count));
    let room = buf.len() - FULL;
    let wanted = if want > front { want } else { front };
    let room = if room < wanted { room } else { wanted };
    // A read of a known length is a few loads; one of a computed length is a call.
    if room <= 32 && list.class.bytes() >= 32 {
        let mut first = [0; 32];
        store.read(list.base, &mut first);
        le::put(buf, 0, &first);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < 32 implies #[trigger] buf@[k] == ext[k] by {
                assert(buf@[k] == first@[k]);
            }
        }
        return Some(32);
    }
    let len = if list.class.bytes() >= room as u64 {
        room
    } else {
        usize::from(list.used)
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = buf@;
    }
    let head = buf.get_mut(..len)?;
    read_some(store, list.base, head);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < len implies #[trigger] buf@[k] == ext[k] by {}
    }
    Some(len)
}

/// The full head's bytes at `offset` of the list's extent: a read of a known length, ending at the
/// extent's end when the head is near it, zeros past it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        list.right(store),
        offset < size_of(list.class.id()),
    ensures
        forall|k: int| 0 <= k < FULL && offset + k < size_of(list.class.id())
            ==> #[trigger] r@[k] == list.ext(store)[offset + k],
))]
#[inline]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "an offset within a list is below a page"
)]
fn read_head<M: Memory>(store: &Store<M>, list: &List, offset: usize) -> [u8; FULL] {
    let end = list.class.bytes();
    let mut out = [0; FULL];
    #[cfg(verus_keep_ghost)]
    proof! {
        list.class.lemma_valid();
        lemma_class_bytes(list.class.id());
    }
    if offset as u64 + FULL as u64 <= end {
        store.read(list.base + offset as u64, &mut out);
        return out;
    }
    if end >= FULL as u64 {
        let start = end - FULL as u64;
        let mut tail = [0; FULL];
        store.read(list.base + start, &mut tail);
        let from = offset - start as usize;
        le::put(&mut out, 0, le::slice(&tail, from, FULL - from));
    } else {
        // Only the smallest class is smaller than a head.
        let mut tail = [0; SMALLEST];
        store.read(list.base, &mut tail);
        le::put(&mut out, 0, le::slice(&tail, offset, SMALLEST - offset));
    }
    out
}

/// Bytes of the smallest class's extents.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SMALLEST: usize = 16;

/// Bytes a walk keeps of a list's start: the sizes and hints of the longest list, and a full head.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(clippy::as_conversions, reason = "a byte widens")]
const KEPT: usize = 2 * MOST as usize - HINTS + FULL;

/// Bytes copied at once when entries move.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PART: usize = 256;

/// A started walk's list and its first bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Started {
    /// The list.
    list: List,
    /// Its first bytes.
    bytes: [u8; KEPT],
    /// How many of them were read.
    len: usize,
}

/// Bytes of a list of as many heads as the record hints at, each full, and a full head.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SHORT: usize = HINTS + (HINTS + 1) * FULL;

/// The heads of a short packed list, its bytes read at once: given one by one, each from its
/// bytes alone.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct ShortHeads {
    /// The list.
    list: List,
    /// Its bytes, read at once.
    bytes: [u8; SHORT],
    /// The index of the next head.
    index: usize,
    /// Its offset.
    offset: usize,
}

/// A walk over a packed list's heads in order: the list's first bytes, read once, and where the
/// next head is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Walk {
    /// The walk, once started.
    started: Option<Started>,
    /// The bytes read last past the list's first.
    further: Option<walk::Further>,
    /// The index of the head after the last one stepped to.
    index: usize,
    /// Its offset.
    offset: usize,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Walk {
    /// The walk is yet to start.
    pub(crate) closed spec fn unstarted(self) -> bool {
        self.started is None
    }

    /// The list the walk is of, once started.
    pub(super) closed spec fn list_of(self) -> List {
        self.started.unwrap().list
    }

    /// The walk, once started, is of the list a record's `bytes` name, right in `store`: it keeps
    /// the list's first bytes as `store` holds them and where its next head is.
    pub(crate) closed spec fn on<M: Memory>(self, store: &Store<M>, bytes: Seq<u8>) -> bool {
        match self.started {
            None => true,
            Some(w) => {
                let (list, ext) = (w.list, w.list.ext(store));
                &&& list.named(bytes)
                &&& list.right(store)
                &&& front_read(store, list, w.bytes@, w.len as int)
                &&& self.index <= list.count
                &&& self.offset == offset_in(ext, list.count as int, self.index as int)
                &&& self.further matches Some(f) ==> f.on(ext)
            },
        }
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

impl ShortHeads {
    /// The heads are read from the list `store` holds, `heads`, up to head `index`.
    pub(crate) closed spec fn wf<M: Memory>(self, store: &Store<M>, heads: Seq<Head>) -> bool {
        &&& self.list.right(store)
        &&& self.list.holds(store, heads)
        &&& self.list.count <= HINTS
        &&& self.index <= self.list.count
        &&& self.offset == self.list.offset(store, self.index as int)
        &&& self.whole(store)
    }

    /// The list's bytes in hand are all it uses.
    closed spec fn whole<M: Memory>(self, store: &Store<M>) -> bool {
        &&& self.list.used + FULL <= self.bytes@.len()
        &&& self.list.used <= self.list.ext(store).len()
        &&& forall|k: int| 0 <= k < self.list.used ==> #[trigger] self.bytes@[k] == self.list.ext(store)[k]
    }

    /// The next head's index.
    pub(crate) closed spec fn index_of(self) -> int {
        self.index as int
    }

    /// How many heads there are.
    pub(crate) closed spec fn count_of(self) -> int {
        self.list.count as int
    }

    /// The heads of a list the record's `bytes` name, its bytes read from `store`, none yet given.
    pub(crate) closed spec fn from<M: Memory>(self, store: &Store<M>, bytes: Seq<u8>) -> bool {
        &&& self.whole(store)
        &&& super::is_packed(bytes)
        &&& self.list.named(bytes)
        &&& self.list.count <= HINTS
        &&& self.index == 0
        &&& self.offset == prefix_of(self.list.count as int)
    }
}

impl super::Record {
    /// The heads of the short list a tidy node's record names, yet to be read, are read right.
    pub(crate) proof fn lemma_short<M: Memory>(&self, store: &Store<M>, heads: Seq<Head>, short: ShortHeads)
        requires
            self.read_from(store),
            self.lists_owned(store),
            ranked(store, self.node_of(), heads),
            short.from(store, self.front()),
        ensures
            short.wf(store, heads),
            short.index_of() == 0,
            short.count_of() == heads.len(),
    {
        self.lemma_packed(store, heads, short.list);
    }
}

} // verus!
