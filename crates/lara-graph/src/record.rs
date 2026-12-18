//! The edge part of a node's record: its first 24 bytes, naming where its buckets' heads are. The
//! last 8 of the record's 32 are left for node labels.
//!
//! The first byte is the record's shape, in its bits 0 and 1. Bits 2 to 7 are 0 in every record
//! written and are left for a later layout to use:
//!
//! - empty: no buckets;
//! - one: a full head in bytes 1 to 23;
//! - two: compact heads in bytes 1 to 11 and 12 to 22;
//! - list: the number of heads (byte 1) and the class of the extent listing them (byte 2); the
//!   extent's offset over 16 (bytes 8 to 12); the hints, a byte of each of the first [`HINTS`]
//!   heads' ranks (bytes 3 to 7 and 13 to 15); and, in bytes 16 to 23, the sizes of the first
//!   [`HINTS`] heads and how many bytes the list uses. The extent packs each head in as few bytes
//!   as it needs ([`packed`]), after a byte of each head's size and a hint for each head past the
//!   first [`HINTS`].
//!
//! A node with out- and in-edges of one label has two heads, so two keys fit the record and one
//! read finds either bucket.

use crate::bucket::{Bucket, FULL, Head, Place, Slot};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Held, NAME, in_place, names_of, rewrote, saved, span_of};
use crate::edge::Key;
#[cfg(verus_keep_ghost)]
use crate::edge::Label;
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, u16_of, u32_of, u64_bytes, u64_of, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{
    Class, NODE_RECORD, PAGE, SLAB_CLASSES, bytes_of, lemma_inside, lemma_outside, lemma_window,
    lemma_written_inside, lemma_written_outside, owned, placed_map, size_of,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod check;
mod extent;
pub(crate) use extent::rank;
mod make;
#[cfg(verus_keep_ghost)]
pub(crate) use make::laid_blank;
mod packed;
#[cfg(verus_keep_ghost)]
mod places;
#[cfg(verus_keep_ghost)]
pub(crate) use packed::_VERUS_VERIFIED_peeked;
use packed::HINTS;
pub(crate) use packed::Walk;
pub(crate) use packed::{Need, Peek, Probe, ShortHeads, peeked};
#[cfg(verus_keep_ghost)]
pub(crate) use packed::{peek_found, probe_found};
#[cfg(verus_keep_ghost)]
pub(crate) use places::*;
mod unmake;
#[cfg(verus_keep_ghost)]
pub(crate) use unmake::{unmade, unmade_as};
mod tree;
mod two;
use tree::TREE;
#[cfg(verus_keep_ghost)]
use tree::{LEAVES, dir_bytes, dir_ok, in_tree, leaf_rank, start, tree_places};

/// Bytes of a record's edge part.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const RECORD: usize = 24;

/// The byte of a node's record holding its mark ([`crate::node::NodeState`]): the first past the
/// edge part.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MARK: usize = RECORD;

/// Bytes of a record read at once: the edge part and the node's mark.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FRONT: usize = MARK + 1;

/// Bytes between a list's heads.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const STRIDE: u64 = 24;

/// The most heads a list holds: a packed list of them, each as wide as a head grows, with a size
/// byte each and a hint byte for each past the record's, fits a page (164 * 25 - 8 <= 4096), and
/// a tree's leaf holds as many full slots.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MOST: u8 = 164;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const EMPTY: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const ONE: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const TWO: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LIST: u8 = 3;

/// A record's bytes, read once: its edge part and its node's mark.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Record {
    /// The record's offset.
    at: u64,
    bytes: [u8; FRONT],
    /// The node whose record it is.
    #[cfg(verus_keep_ghost)]
    node: Ghost<int>,
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

/// A record's shape, from its first byte.
pub(crate) open spec fn shape_of(bytes: Seq<u8>) -> u8 {
    bytes[0] & 3
}

/// A list's length, from a record's bytes.
pub(crate) open spec fn len_of(bytes: Seq<u8>) -> int {
    bytes[1] as int
}

/// A list's offset, from a record's bytes.
pub(crate) open spec fn base_of(bytes: Seq<u8>) -> int {
    u64_of(window(bytes, 8, 8)) as int
}

/// Where entry `i` of the list at `base` is.
pub(crate) open spec fn entry_at(base: int, i: int) -> Place {
    Place::Listed { at: (base + STRIDE * i) as u64 }
}

/// The record's first word naming a packed list: its shape, length, class and first hints, from
/// bit 24.
pub(crate) open spec fn front_of(bytes: Seq<u8>) -> u64 {
    u64_of(window(bytes, 0, 8))
}

/// The record's middle word naming a packed list: its offset in sixteens, then its last hints,
/// from bit 40.
pub(crate) open spec fn middle_of(bytes: Seq<u8>) -> u64 {
    u64_of(window(bytes, 8, 8))
}

/// A packed list's offset, from a record's bytes: bytes 8 to 12, in sixteens.
pub(crate) open spec fn list_base(bytes: Seq<u8>) -> int {
    (middle_of(bytes) & 0xff_ffff_ffffu64) * 16
}

/// The hints a record's bytes keep of a packed list's first heads, a byte each: bytes 3 to 7,
/// then 13 to 15.
pub(crate) open spec fn hints_of(bytes: Seq<u8>) -> u64 {
    (front_of(bytes) >> 24u64) | (middle_of(bytes) & 0xffff_ff00_0000_0000u64)
}

/// The record's last word naming a packed list: the sizes of its first heads, five bits each,
/// and the bytes it uses, from bit 40.
pub(crate) open spec fn tail_of(bytes: Seq<u8>) -> u64 {
    u64_of(window(bytes, 16, 8))
}

/// The bytes a packed list uses, from a record's bytes.
pub(crate) open spec fn used_of(bytes: Seq<u8>) -> int {
    ((tail_of(bytes) >> 40u64) & 0x1fffu64) as int
}

/// The size of a packed list's head `j`, below [`HINTS`], as a record's bytes keep it.
pub(crate) open spec fn record_size(bytes: Seq<u8>, j: int) -> int {
    ((tail_of(bytes) >> (5 * j) as u64) & 31u64) as int
}

/// The hint at a packed list's head `j`, below [`HINTS`], as a record's bytes keep it: bytes 3 to
/// 7, then 13 to 15.
pub(crate) open spec fn record_hint(bytes: Seq<u8>, j: int) -> u8 {
    ((hints_of(bytes) >> (8 * j) as u64) & 0xffu64) as u8
}

/// The extent of the packed list a record's `bytes` name, as `owned` holds it.
pub(crate) open spec fn list_ext(owned: Map<nat, u8>, bytes: Seq<u8>) -> Seq<u8> {
    bytes_of(owned, list_base(bytes) as nat, size_of(bytes[2] as int) as nat)
}

/// A head of another size in place of head `e` moves the heads past it by the difference.
pub(crate) proof fn lemma_offsets_swapped(a: Seq<u8>, b: Seq<u8>, count: int, e: int, i: int)
    requires
        0 <= e < count,
        0 <= i <= count,
        forall|k: int| 0 <= k < count && k != e ==> a[k] == b[k],
    ensures
        i <= e ==> offset_in(b, count, i) == offset_in(a, count, i),
        i > e ==> offset_in(b, count, i) == offset_in(a, count, i) + b[e] - a[e],
    decreases i,
{
    if i > 0 {
        lemma_offsets_swapped(a, b, count, e, i - 1);
    }
}

/// The `len` bytes at `start + x` of a map are those at `x` of its `n` bytes at `start`.
pub(crate) proof fn lemma_bytes_within(map: Map<nat, u8>, start: nat, n: nat, x: int, len: int)
    requires
        0 <= x,
        0 <= len,
        x + len <= n,
    ensures
        bytes_of(map, (start + x) as nat, len as nat) == bytes_of(map, start, n).subrange(x, x + len),
{
    assert(bytes_of(map, (start + x) as nat, len as nat) =~= bytes_of(map, start, n).subrange(x, x + len));
}

/// The bytes before the heads of a packed list of `count`: their sizes, and the hints past the
/// record's.
pub(crate) open spec fn prefix_of(count: int) -> int {
    if count <= HINTS { count } else { 2 * count - HINTS }
}

/// The offset in a packed list's extent `ext`, of `count` heads, of head `i`.
pub(crate) open spec fn offset_in(ext: Seq<u8>, count: int, i: int) -> int
    decreases i,
{
    if i <= 0 { prefix_of(count) } else { offset_in(ext, count, i - 1) + ext[i - 1] }
}

/// Offsets never fall below the sizes and hints before the heads.
pub(crate) proof fn lemma_offset_grows(ext: Seq<u8>, count: int, i: int)
    ensures
        offset_in(ext, count, i) >= prefix_of(count),
    decreases i,
{
    if i > 0 {
        lemma_offset_grows(ext, count, i - 1);
    }
}

/// The hint at head `j` of the packed list of `count` a record's `bytes` name, its extent `ext`.
pub(crate) open spec fn hint_in(bytes: Seq<u8>, ext: Seq<u8>, count: int, j: int) -> u8 {
    if j < HINTS { record_hint(bytes, j) } else { ext[count + j - HINTS] }
}

/// The place of head `i` of the packed list at `base`, its extent `ext`, of `count` heads.
pub(crate) open spec fn packed_at(base: int, ext: Seq<u8>, count: int, i: int) -> Place {
    Place::Packed { at: (base + offset_in(ext, count, i)) as u64, size: ext[i], index: i as u8 }
}

/// Whether a record's `bytes` name a packed list rather than a tree.
pub(crate) open spec fn is_packed(bytes: Seq<u8>) -> bool {
    shape_of(bytes) == LIST && bytes[2] != TREE
}

/// A packed list a record's `bytes` name, its extent `ext`: no more heads than [`MOST`], each
/// as large as a head can be, their sizes first, as many as the record keeps beside, then the
/// hints the record lacks; the bytes it uses fit its extent.
pub(crate) open spec fn packed_ok(bytes: Seq<u8>, ext: Seq<u8>) -> bool {
    let count = len_of(bytes);
    &&& count <= MOST
    &&& forall|i: int| 0 <= i < count ==> NAME <= #[trigger] ext[i] <= FULL
    &&& used_of(bytes) == offset_in(ext, count, count)
    &&& used_of(bytes) <= ext.len()
    &&& forall|j: int| 0 <= j < count && j < HINTS ==> #[trigger] record_size(bytes, j) == ext[j]
}

/// The record's first word spells its first bytes: its shape, a list's length and class.
pub(crate) proof fn lemma_front_bytes(bytes: Seq<u8>)
    requires
        bytes.len() >= 8,
    ensures
        ((front_of(bytes) >> 8u64) & 0xffu64) as u8 == bytes[1],
        ((front_of(bytes) >> 16u64) & 0xffu64) as int == bytes[2] as int,
        bytes[0] & 3 == (front_of(bytes) & 3u64) as u8,
{
    let w = window(bytes, 0, 8);
    le::lemma_u64_byte(w);
    let f = front_of(bytes);
    assert(w[0] == bytes[0] && w[1] == bytes[1] && w[2] == bytes[2]);
    assert(w[0] == ((f >> (8 * 0) as u64) & 0xff) as u8);
    assert(w[1] == ((f >> (8 * 1) as u64) & 0xff) as u8);
    assert(w[2] == ((f >> (8 * 2) as u64) & 0xff) as u8);
    assert((f >> 16u64) & 0xffu64 < 256) by (bit_vector);
    assert((f & 0xffu64) as u8 & 3 == (f & 3u64) as u8) by (bit_vector);
    assert(((f >> 0u64) & 0xffu64) == f & 0xffu64) by (bit_vector);
}

/// Heads lie past the list's front.
pub(crate) proof fn lemma_offset_front(ext: Seq<u8>, count: int, i: int)
    requires
        0 <= i,
    ensures
        prefix_of(count) <= offset_in(ext, count, i),
    decreases i,
{
    if i > 0 {
        lemma_offset_front(ext, count, i - 1);
    }
}

/// Heads' offsets rise by the sizes between them, from past the list's front.
pub(crate) proof fn lemma_offsets(ext: Seq<u8>, count: int, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        prefix_of(count) <= offset_in(ext, count, i) <= offset_in(ext, count, j),
        i < j ==> offset_in(ext, count, i) + ext[i] <= offset_in(ext, count, j),
    decreases j - i,
{
    lemma_offset_front(ext, count, i);
    if i < j {
        lemma_offsets(ext, count, i, j - 1);
    }
}

/// A head's offset reads only the sizes before it.
pub(crate) proof fn lemma_offsets_same(a: Seq<u8>, b: Seq<u8>, count: int, i: int)
    requires
        0 <= i,
        forall|k: int| 0 <= k < i ==> a[k] == b[k],
    ensures
        offset_in(a, count, i) == offset_in(b, count, i),
    decreases i,
{
    if i > 0 {
        lemma_offsets_same(a, b, count, i - 1);
    }
}

/// Extents alike in their first sizes and their length are alike right for record `rb`.
proof fn lemma_packed_ok_same(rb: Seq<u8>, a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < len_of(rb) ==> #[trigger] a[i] == b[i],
        offset_in(a, len_of(rb), len_of(rb)) == offset_in(b, len_of(rb), len_of(rb)),
    ensures
        packed_ok(rb, a) ==> packed_ok(rb, b),
{
    if packed_ok(rb, a) {
        let count = len_of(rb);
        assert forall|i: int| 0 <= i < count implies NAME <= #[trigger] b[i] <= FULL by {
            assert(a[i] == b[i]);
        }
        assert forall|j: int| 0 <= j < count && j < HINTS implies #[trigger] record_size(rb, j) == b[j] by {
            assert(a[j] == b[j]);
        }
    }
}

/// The front of a packed list, its sizes and hints, is all its record and places read of its
/// extent: alike in two maps, they name the same places, alike right, with the same hints.
pub(crate) proof fn lemma_front_kept(after: Map<nat, u8>, before: Map<nat, u8>, rb: Seq<u8>)
    requires
        is_packed(rb),
        len_of(rb) <= MOST,
        prefix_of(len_of(rb)) <= size_of(rb[2] as int),
        forall|a: nat| list_base(rb) <= a < list_base(rb) + prefix_of(len_of(rb)) ==> #[trigger] after[a] == before[a],
    ensures
        forall|at: u64| #[trigger] places_of(rb, at, after) == places_of(rb, at, before),
        packed_ok(rb, list_ext(after, rb)) == packed_ok(rb, list_ext(before, rb)),
        forall|j: int| 0 <= j < len_of(rb) ==> #[trigger] hint_in(rb, list_ext(after, rb), len_of(rb), j)
            == hint_in(rb, list_ext(before, rb), len_of(rb), j),
{
    let (now, was) = (list_ext(after, rb), list_ext(before, rb));
    let (count, base) = (len_of(rb), list_base(rb));
    assert(base >= 0);
    assert forall|k: int| 0 <= k < prefix_of(count) implies #[trigger] now[k] == was[k] by {
        assert(after[(base + k) as nat] == before[(base + k) as nat]);
    }
    assert forall|i: int| 0 <= i <= count implies #[trigger] offset_in(now, count, i) == offset_in(was, count, i) by {
        lemma_offsets_same(now, was, count, i);
    }
    assert(now.len() == was.len());
    assert forall|i: int| 0 <= i < count implies #[trigger] now[i] == was[i] by {
        assert(i < prefix_of(count));
    }
    assert forall|j: int| 0 <= j < count implies #[trigger] hint_in(rb, now, count, j) == hint_in(rb, was, count, j) by {
        if j >= HINTS {
            assert(count + j - HINTS < prefix_of(count));
            assert(now[count + j - HINTS] == was[count + j - HINTS]);
        }
    }
    assert(offset_in(now, count, count) == offset_in(was, count, count));
    lemma_packed_ok_same(rb, now, was);
    lemma_packed_ok_same(rb, was, now);
    assert forall|at: u64| #[trigger] places_of(rb, at, after) == places_of(rb, at, before) by {
        assert(places_of(rb, at, after) =~= places_of(rb, at, before)) by {
            assert forall|i: int| 0 <= i < count implies #[trigger] packed_at(base, now, count, i) == packed_at(base, was, count, i) by {
                lemma_offsets_same(now, was, count, i);
            }
        }
    }
}

/// The hint a head of `key` has: its rank's low byte.
pub(crate) open spec fn hint_of(key: Key) -> u8 {
    (rank_of(key) % 256) as u8
}

/// Whether bucket `b`'s head is where its place says: in node `node`'s record or in the bytes
/// the graph owns.
pub(crate) open spec fn held<M: Memory>(store: &Store<M>, node: int, b: Bucket) -> bool {
    match b.place_of() {
        Place::Record { from, slot, at } => {
            &&& at == store.spec_record_at(node)
            &&& from + slot.size() <= RECORD
            &&& b.head_of().fits(slot)
            &&& b.head_of().written(slot, store.record_bytes(node).subrange(from as int, from + slot.size()))
        },
        Place::Listed { at } => {
            &&& store.owns(at as int, FULL as int)
            &&& b.head_of().fits(Slot::Full)
            &&& b.head_of().written(Slot::Full, bytes_of(store.owned(), at as nat, FULL as nat))
        },
        Place::Packed { at, size, .. } => {
            &&& store.owns(at as int, size as int)
            &&& b.head_of().fits(Slot::Fit(size))
            &&& b.head_of().written(Slot::Fit(size), bytes_of(store.owned(), at as nat, size as nat))
        },
    }
}

/// Whether a record's `bytes` name a tree of leaves ([`tree`]) rather than one list.
pub(crate) open spec fn is_tree(bytes: Seq<u8>) -> bool {
    shape_of(bytes) == LIST && bytes[2] == TREE
}

/// How many leaves the tree a record's `bytes` name has.
pub(crate) open spec fn leaves_of(bytes: Seq<u8>) -> int {
    u16_of(window(bytes, 16, 2)) as int
}

/// How many heads the tree a record's `bytes` name holds.
pub(crate) open spec fn total_of(bytes: Seq<u8>) -> int {
    u32_of(window(bytes, 4, 4)) as int
}

/// The directory of the tree a record's `bytes` name, as `owned` holds it.
pub(crate) open spec fn dir_of(owned: Map<nat, u8>, bytes: Seq<u8>) -> Seq<u8> {
    dir_bytes(owned, base_of(bytes))
}

/// The places a record's `bytes`, at `at`, names, in order, its tree's directory as `owned`
/// holds it.
pub(crate) open spec fn places_of(bytes: Seq<u8>, at: u64, owned: Map<nat, u8>) -> Seq<Place> {
    let shape = shape_of(bytes);
    if shape == ONE {
        seq![Place::Record { from: 1, slot: Slot::Full, at }]
    } else if shape == TWO {
        seq![Place::Record { from: 1, slot: Slot::Compact, at }, Place::Record { from: 12, slot: Slot::Compact, at }]
    } else if is_tree(bytes) {
        tree_places(dir_of(owned, bytes), leaves_of(bytes))
    } else if shape == LIST {
        let ext = list_ext(owned, bytes);
        Seq::new(len_of(bytes) as nat, |i: int| packed_at(list_base(bytes), ext, len_of(bytes), i))
    } else {
        Seq::empty()
    }
}

/// A place a record names outside a packed list is a full or a compact slot: any head fits it.
pub(crate) proof fn lemma_wide_place(bytes: Seq<u8>, at: u64, owned: Map<nat, u8>, i: int)
    requires
        0 <= i < places_of(bytes, at, owned).len(),
    ensures
        !(places_of(bytes, at, owned)[i] is Packed) ==> places_of(bytes, at, owned)[i].slot_of().size() >= 11,
{
    if is_tree(bytes) {
        let d = dir_of(owned, bytes);
        tree::lemma_start(d, 0, leaves_of(bytes));
        let kj = tree::lemma_tree_at(d, leaves_of(bytes), i);
    }
}

/// The places node `node`'s record names, in order.
pub(crate) open spec fn places<M: Memory>(store: &Store<M>, node: int) -> Seq<Place> {
    places_of(store.record_bytes(node), store.spec_record_at(node) as u64, store.owned())
}

/// The bytes of node `node`'s head at `place`.
pub(crate) open spec fn bytes_at<M: Memory>(store: &Store<M>, node: int, place: Place) -> Seq<u8> {
    match place {
        Place::Record { from, slot, .. } => store.record_bytes(node).subrange(from as int, from + slot.size()),
        Place::Listed { at } => bytes_of(store.owned(), at as nat, FULL as nat),
        Place::Packed { at, size, .. } => bytes_of(store.owned(), at as nat, size as nat),
    }
}

/// Where the list a record's `bytes` name lies: its class's extent at its offset, or its tree's
/// directory and leaves, as `owned` holds the directory.
pub(crate) open spec fn in_list(owned: Map<nat, u8>, bytes: Seq<u8>, a: int) -> bool {
    if is_tree(bytes) {
        in_tree(owned, base_of(bytes), leaves_of(bytes), a)
    } else {
        &&& shape_of(bytes) == LIST
        &&& list_base(bytes) <= a < list_base(bytes) + size_of(bytes[2] as int)
    }
}

/// A list the record's `bytes` name is an extent of its class the graph owns, with room for its
/// heads; a tree's directory is a page the graph owns, naming its leaves and as many heads as
/// the record counts.
pub(crate) open spec fn list_ok<M: Memory>(store: &Store<M>, bytes: Seq<u8>) -> bool {
    if is_tree(bytes) {
        &&& dir_ok(store, base_of(bytes), leaves_of(bytes))
        &&& total_of(bytes) == start(dir_of(store.owned(), bytes), leaves_of(bytes))
    } else {
        shape_of(bytes) == LIST ==> {
            let class = bytes[2] as int;
            &&& class <= SLAB_CLASSES
            &&& store.owns(list_base(bytes), size_of(class) as int)
            &&& list_base(bytes) + size_of(class) <= u64::MAX
            &&& list_base(bytes) % 16 == 0
            &&& class == SLAB_CLASSES ==> list_base(bytes) % PAGE as int == 0
            &&& packed_ok(bytes, list_ext(store.owned(), bytes))
        }
    }
}

/// The directory of a node's tree names, for each leaf, the rank of its first head; a packed
/// list hints at each head's rank.
pub(crate) open spec fn ranks_named<M: Memory>(store: &Store<M>, node: int, heads: Seq<Head>) -> bool {
    let bytes = store.record_bytes(node);
    let d = dir_of(store.owned(), bytes);
    let ext = list_ext(store.owned(), bytes);
    &&& is_tree(bytes) ==> forall|k: int| 0 <= k < leaves_of(bytes)
        ==> #[trigger] leaf_rank(d, k) == rank_of(heads[start(d, k)].spec_key())
    &&& is_packed(bytes) ==> forall|j: int| 0 <= j < len_of(bytes)
        ==> #[trigger] hint_in(bytes, ext, len_of(bytes), j) == hint_of(heads[j].spec_key())
}

/// How many keys more a record's `bytes` have room for: as many as its tree can take leaves, one
/// for each, or as a tree of two leaves could.
pub(crate) open spec fn room_of(bytes: Seq<u8>) -> int {
    if is_tree(bytes) { LEAVES - leaves_of(bytes) } else { LEAVES - 2 }
}

/// The width of `head`'s values.
pub(crate) open spec fn width_for(labels: &Labels, head: Head) -> Width {
    labels.width_of(head.spec_key().label_of())
}

/// Head `i` of `heads` fits node `node`'s place `i`, is written there and laid out for its
/// label's width.
pub(crate) open spec fn entry_ok<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int) -> bool {
    let place = places(store, node)[i];
    &&& heads[i].fits(place.slot_of())
    &&& heads[i].written(place.slot_of(), bytes_at(store, node, place))
    &&& heads[i].laid(place.slot_of(), width_for(labels, heads[i]))
}

/// A key's place in the order of a node's heads: by label, then out, in and undirected.
pub(crate) open spec fn rank_of(key: Key) -> int {
    key.label_of().number() * 4 + key.direction_of().bit_of()
}

/// The rank of the key of a head whose first bytes are `bytes`.
pub(crate) open spec fn rank_in(bytes: Seq<u8>) -> int {
    u16_of(window(bytes, 0, 2)) * 4 + (bytes[2] & 3)
}

/// `heads` rise strictly by their keys' ranks.
pub(crate) open spec fn ordered(heads: Seq<Head>) -> bool {
    forall|i: int, j: int| 0 <= i < j < heads.len()
        ==> #[trigger] rank_of(heads[i].spec_key()) < #[trigger] rank_of(heads[j].spec_key())
}

/// `heads` are written, in rising order, at the places node `node`'s record names, each fitting
/// there.
pub(crate) open spec fn ranked<M: Memory>(store: &Store<M>, node: int, heads: Seq<Head>) -> bool {
    &&& heads.len() == places(store, node).len()
    &&& forall|i: int| 0 <= i < heads.len() ==> {
        &&& #[trigger] heads[i].fits(places(store, node)[i].slot_of())
        &&& heads[i].written(places(store, node)[i].slot_of(), bytes_at(store, node, places(store, node)[i]))
    }
    &&& ordered(heads)
    &&& ranks_named(store, node, heads)
}

/// `heads` are full heads written at the entries of the list at `base`, which the graph owns.
pub(crate) open spec fn entries<M: Memory>(store: &Store<M>, base: int, heads: Seq<Head>) -> bool {
    &&& base + STRIDE * heads.len() <= u64::MAX
    &&& forall|i: int| 0 <= i < heads.len() ==> {
        &&& store.owns(base + STRIDE * i, FULL as int)
        &&& #[trigger] heads[i].fits(Slot::Full)
        &&& heads[i].written(Slot::Full, bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat))
    }
}

/// `heads` are node `node`'s: one for each place its record names, in order, each written there
/// and laid out for its label's width, no two of one key; two compact heads or a list rise by
/// their keys.
pub(crate) open spec fn tidy<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>) -> bool {
    &&& 0 <= node < store.nodes()
    &&& store.record_bytes(node).len() == NODE_RECORD
    &&& list_ok(store, store.record_bytes(node))
    &&& heads.len() == places(store, node).len()
    &&& forall|i: int| 0 <= i < heads.len() ==> #[trigger] entry_ok(store, labels, node, heads, i)
    &&& forall|i: int, j: int| 0 <= i < j < heads.len() ==> #[trigger] heads[i].spec_key() != #[trigger] heads[j].spec_key()
    &&& ordered(heads)
    &&& ranks_named(store, node, heads)
}

/// The parts of [`tidy`] give it.
pub(crate) proof fn lemma_tidy<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>)
    requires
        0 <= node < store.nodes(),
        store.record_bytes(node).len() == NODE_RECORD,
        list_ok(store, store.record_bytes(node)),
        heads.len() == places(store, node).len(),
        forall|i: int| 0 <= i < heads.len() ==> #[trigger] entry_ok(store, labels, node, heads, i),
        ordered(heads),
        ranks_named(store, node, heads),
    ensures
        tidy(store, labels, node, heads),
{
    assert forall|i: int, j: int| 0 <= i < j < heads.len() implies #[trigger] heads[i].spec_key() != #[trigger] heads[j].spec_key() by {
        assert(rank_of(heads[i].spec_key()) < rank_of(heads[j].spec_key()));
    }
}

/// A tidy node's heads are [`ranked`].
pub(crate) proof fn lemma_ranked<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>)
    requires
        tidy(store, labels, node, heads),
    ensures
        ranked(store, node, heads),
{
    assert forall|i: int| 0 <= i < heads.len() implies {
        &&& #[trigger] heads[i].fits(places(store, node)[i].slot_of())
        &&& heads[i].written(places(store, node)[i].slot_of(), bytes_at(store, node, places(store, node)[i]))
    } by {
        assert(entry_ok(store, labels, node, heads, i));
    }
}

/// What node `node`'s `heads` hold, in order.
pub(crate) open spec fn contents<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>) -> Seq<Held> {
    Seq::new(heads.len(), |i: int| heads[i].held(places(store, node)[i].slot_of(), width_for(labels, heads[i])))
}

/// The bytes the graph owned `before` are as they were `after`, but for the list a record's
/// `bytes` name.
pub(crate) open spec fn kept_apart(after: Map<nat, u8>, before: Map<nat, u8>, bytes: Seq<u8>) -> bool {
    forall|a: nat| #[trigger] before.contains_key(a) && !in_list(before, bytes, a as int)
        ==> after.contains_key(a) && after[a] == before[a]
}

/// Every byte of the list a record's bytes `now` name, as `after` holds its directory, is one of
/// the list `was` named, as `before` held it, or one the graph did not own: a new list is a new
/// extent.
pub(crate) open spec fn fresh_list(after: Map<nat, u8>, now: Seq<u8>, before: Map<nat, u8>, was: Seq<u8>) -> bool {
    forall|a: int| #[trigger] in_list(after, now, a) ==> in_list(before, was, a) || !before.contains_key(a as nat)
}

/// `head` is an empty bucket's: it fits and is laid out in any slot, and holds nothing.
pub(crate) open spec fn blank(head: Head) -> bool {
    head.blank()
}

/// `moved` are node `node`'s `heads` laid out for `slot`: of the same keys, fitting and laid out
/// there, holding the same.
pub(crate) open spec fn moves<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, moved: Seq<Head>, slot: Slot) -> bool {
    &&& moved.len() == heads.len()
    &&& forall|i: int| 0 <= i < moved.len() ==> {
        &&& #[trigger] moved[i].spec_key() == heads[i].spec_key()
        &&& moved[i].fits(slot)
        &&& moved[i].laid(slot, width_for(labels, moved[i]))
        &&& moved[i].held(slot, width_for(labels, moved[i])) == heads[i].held(places(store, node)[i].slot_of(), width_for(labels, heads[i]))
    }
}

/// The heads of a pair: the first, then the second if there is one.
pub(crate) open spec fn listed(pair: (Head, Option<Head>)) -> Seq<Head> {
    match pair.1 {
        Some(h) => seq![pair.0, h],
        None => seq![pair.0],
    }
}

/// The `len` bytes at `at` that `before` owned are as they were in `after`, when every address
/// there is.
pub(crate) proof fn lemma_kept(after: Map<nat, u8>, before: Map<nat, u8>, at: nat, len: nat)
    requires
        forall|a: nat| at <= a < at + len ==> #[trigger] before.contains_key(a) && after[a] == before[a],
    ensures
        bytes_of(after, at, len) == bytes_of(before, at, len),
{
    assert forall|i: int| 0 <= i < len implies #[trigger] bytes_of(after, at, len)[i] == bytes_of(before, at, len)[i] by {
        assert(before.contains_key((at + i) as nat));
    }
    assert(bytes_of(after, at, len) =~= bytes_of(before, at, len));
}

/// The `len` entries of a list copied from `from` to `to` are as they were.
pub(crate) proof fn lemma_entries_moved(after: Map<nat, u8>, before: Map<nat, u8>, to: int, from: int, len: int)
    requires
        0 <= len,
        0 <= to,
        0 <= from,
        bytes_of(after, to as nat, (STRIDE * len) as nat) == bytes_of(before, from as nat, (STRIDE * len) as nat),
    ensures
        forall|i: int| 0 <= i < len ==> #[trigger] bytes_of(after, (to + STRIDE * i) as nat, FULL as nat)
            == bytes_of(before, (from + STRIDE * i) as nat, FULL as nat),
{
    let n = (STRIDE * len) as nat;
    assert forall|i: int| 0 <= i < len implies #[trigger] bytes_of(after, (to + STRIDE * i) as nat, FULL as nat)
        == bytes_of(before, (from + STRIDE * i) as nat, FULL as nat) by {
        assert(STRIDE * i + FULL <= n) by (nonlinear_arith)
            requires 0 <= i < len, n == STRIDE * len;
        lemma_window(after, to as nat, n, (STRIDE * i) as nat, FULL as nat);
        lemma_window(before, from as nat, n, (STRIDE * i) as nat, FULL as nat);
    }
}

/// A full head written at `at` has the rank its first three bytes say.
pub(crate) proof fn lemma_rank_at(head: Head, owned: Map<nat, u8>, at: nat)
    requires
        head.fits(Slot::Full),
        head.written(Slot::Full, bytes_of(owned, at, FULL as nat)),
    ensures
        rank_in(bytes_of(owned, at, 3)) == rank_of(head.spec_key()),
{
    let full = bytes_of(owned, at, FULL as nat);
    let three = bytes_of(owned, at, 3);
    head.lemma_names(Slot::Full, full, head.spec_key());
    assert(three =~= full.subrange(0, 3));
    assert(window(three, 0, 2) =~= window(full, 0, 2));
    assert(three[2] == full[2]);
}

/// `key` is none of `heads`' keys.
pub(crate) open spec fn lacks(heads: Seq<Head>, key: Key) -> bool {
    forall|i: int| 0 <= i < heads.len() ==> #[trigger] heads[i].spec_key() != key
}

/// The store `after` changed node `node`'s record and list only, in place or to a new extent,
/// the store `before`'s room for keys and the record's back kept.
pub(crate) open spec fn redone<M: Memory>(after: &Store<M>, before: &Store<M>, node: int) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.spare() + 1 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& room_of(after.record_bytes(node)) == room_of(before.record_bytes(node))
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.owned(), after.record_bytes(node), before.owned(), before.record_bytes(node))
}

/// The store `after` node `node`, with `heads`, laid its list anew: only the node's record and
/// list changed, and its heads, now `later`, hold what they held, each where it was in order.
pub(crate) open spec fn relisted<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, later: Seq<Head>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.spare() + 2 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& room_of(after.record_bytes(node)) == room_of(before.record_bytes(node))
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.owned(), after.record_bytes(node), before.owned(), before.record_bytes(node))
    &&& later.len() == heads.len()
    &&& tidy(after, labels, node, later)
    &&& contents(after, labels, node, later) == contents(before, labels, node, heads)
}

/// The store `after` node `node`, with `heads`, made the bucket `b`: only the node's record and
/// list changed, and its heads hold what they held, then `b`'s, which is empty.
pub(crate) open spec fn made<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, b: Bucket) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.spare() + 3 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& room_of(after.record_bytes(node)) + 1 >= room_of(before.record_bytes(node))
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.owned(), after.record_bytes(node), before.owned(), before.record_bytes(node))
    &&& exists|at: (Seq<Head>, int)| #[trigger] made_as(after, before, labels, node, heads, b, at)
}

/// Node `node`'s heads, now `at.0`, hold what `heads` held, with `b`'s at `at.1`.
pub(crate) open spec fn made_as<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, b: Bucket, at: (Seq<Head>, int)) -> bool {
    &&& 0 <= at.1 <= heads.len()
    &&& tidy(after, labels, node, at.0)
    &&& contents(after, labels, node, at.0) == contents(before, labels, node, heads)
        .insert(at.1, b.head_of().held(b.place_of().slot_of(), width_for(labels, b.head_of())))
    &&& at.0[at.1] == b.head_of()
    &&& places(after, node)[at.1] == b.place_of()
}

/// Keys of one rank are one key.
pub(crate) proof fn lemma_rank_unique(a: Key, b: Key)
    ensures
        rank_of(a) == rank_of(b) ==> a == b,
{
    if rank_of(a) == rank_of(b) {
        let (x, y) = (a.direction_of().bit_of() as int, b.direction_of().bit_of() as int);
        assert(0 <= x <= 2 && 0 <= y <= 2);
        assert(a.label_of().number() == b.label_of().number());
        Label::lemma_numbered(a.label_of(), b.label_of());
        assert(a.direction_of() == b.direction_of());
        Key::lemma_named(a, b);
    }
}

/// `p` is where a head of `key` goes among `heads`: after those ranking below it, before those
/// ranking above.
pub(crate) open spec fn splits(heads: Seq<Head>, key: Key, p: int) -> bool {
    &&& 0 <= p <= heads.len()
    &&& forall|i: int| 0 <= i < p ==> #[trigger] rank_of(heads[i].spec_key()) < rank_of(key)
    &&& forall|i: int| p <= i < heads.len() ==> #[trigger] rank_of(heads[i].spec_key()) > rank_of(key)
}

/// Rising heads with `fresh` put where it splits them still rise.
pub(crate) proof fn lemma_split(heads: Seq<Head>, fresh: Head, p: int)
    requires
        ordered(heads),
        splits(heads, fresh.spec_key(), p),
    ensures
        ordered(heads.insert(p, fresh)),
        heads.insert(p, fresh).len() == heads.len() + 1,
        heads.insert(p, fresh)[p] == fresh,
        forall|i: int| 0 <= i < p ==> #[trigger] heads.insert(p, fresh)[i] == heads[i],
        forall|i: int| p < i <= heads.len() ==> #[trigger] heads.insert(p, fresh)[i] == heads[i - 1],
{
    heads.insert_ensures(p, fresh);
    let later = heads.insert(p, fresh);
    assert forall|i: int| p < i <= heads.len() implies #[trigger] later[i] == heads[i - 1] by {
        assert(later[(i - 1) + 1] == heads[i - 1]);
    }
    assert forall|i: int, j: int| 0 <= i < j < later.len()
        implies #[trigger] rank_of(later[i].spec_key()) < #[trigger] rank_of(later[j].spec_key()) by {
        if i == p {
            assert(later[j] == heads[j - 1]);
        } else if j == p {
            assert(later[i] == heads[i]);
        } else {
            let a = if i < p { i } else { i - 1 };
            let b = if j < p { j } else { j - 1 };
            assert(later[i] == heads[a]);
            assert(later[j] == heads[b]);
            assert(a < b);
            assert(rank_of(heads[a].spec_key()) < rank_of(heads[b].spec_key()));
        }
    }
}

/// A key none of rising `heads` has splits them where every one before ranks below it.
pub(crate) proof fn lemma_splits(heads: Seq<Head>, key: Key, p: int)
    requires
        ordered(heads),
        lacks(heads, key),
        0 <= p <= heads.len(),
        forall|i: int| 0 <= i < p ==> #[trigger] rank_of(heads[i].spec_key()) < rank_of(key),
        forall|i: int| p <= i < heads.len() ==> #[trigger] rank_of(heads[i].spec_key()) >= rank_of(key),
    ensures
        splits(heads, key, p),
{
    assert forall|i: int| p <= i < heads.len() implies #[trigger] rank_of(heads[i].spec_key()) > rank_of(key) by {
        lemma_rank_unique(heads[i].spec_key(), key);
        assert(heads[i].spec_key() != key);
    }
}

impl Record {
    /// The node whose record it is.
    pub(crate) closed spec fn node_of(&self) -> int {
        self.node@
    }

    /// Read from the store: node `node_of()`'s record, at its offset.
    pub(crate) closed spec fn read_from<M: Memory>(&self, store: &Store<M>) -> bool {
        &&& 0 <= self.node@ < store.nodes()
        &&& self.node@ <= u32::MAX
        &&& store.record_bytes(self.node@).len() == NODE_RECORD
        &&& self.at == store.spec_record_at(self.node@)
        &&& self.bytes@ == store.record_bytes(self.node@).subrange(0, FRONT as int)
    }

    /// The node has no buckets, as read.
    pub(crate) closed spec fn is_bare(&self) -> bool {
        shape_of(self.bytes@) == EMPTY
    }

    /// The node's mark, as read.
    pub(crate) closed spec fn mark_spec(&self) -> u8 {
        self.bytes@[MARK as int]
    }

    /// Read from the store, the mark is the node's.
    pub(crate) proof fn lemma_mark<M: Memory>(&self, store: &Store<M>)
        requires
            self.read_from(store),
        ensures
            self.mark_spec() == store.record_bytes(self.node_of())[MARK as int],
    {
    }

    /// A list the record names is the graph's, and its offsets fit a `u64`.
    pub(crate) closed spec fn lists_owned<M: Memory>(&self, store: &Store<M>) -> bool {
        shape_of(self.bytes@) == LIST ==> list_ok(store, self.bytes@)
    }

    /// How many keys' buckets more the node can take, as [`room_of`] says.
    pub(crate) closed spec fn room(&self) -> int {
        room_of(self.bytes@)
    }

    /// How many heads the record names.
    pub(crate) closed spec fn count(&self) -> int {
        if is_tree(self.bytes@) {
            total_of(self.bytes@)
        } else {
            places_of(self.bytes@, self.at, Map::empty()).len() as int
        }
    }

    /// Read from a store that keeps its node's record where it was, it is read from that too.
    pub(crate) proof fn lemma_read_kept<M: Memory>(&self, after: &Store<M>, before: &Store<M>)
        requires
            self.read_from(before),
            after.nodes() == before.nodes(),
            after.spec_record_at(self.node_of()) == before.spec_record_at(self.node_of()),
            after.record_bytes(self.node_of()) == before.record_bytes(self.node_of()),
        ensures
            self.read_from(after),
    {
    }

    /// The record read is a node's.
    pub(crate) proof fn lemma_node<M: Memory>(&self, store: &Store<M>)
        requires
            self.read_from(store),
        ensures
            0 <= self.node_of() < store.nodes(),
            self.node_of() <= u32::MAX,
    {
    }

    /// Read from the store, the record names as many heads as its node's record does.
    pub(crate) proof fn lemma_count<M: Memory>(&self, store: &Store<M>)
        requires
            self.read_from(store),
            list_ok(store, store.record_bytes(self.node_of())),
        ensures
            self.count() == places(store, self.node_of()).len(),
    {
        self.lemma_read(store);
        if is_tree(self.bytes@) {
            let d = dir_of(store.owned(), self.bytes@);
            tree::lemma_start(d, 0, leaves_of(self.bytes@));
        }
    }

    /// Read from the store, the record has the room its node's record has.
    pub(crate) proof fn lemma_room<M: Memory>(&self, store: &Store<M>)
        requires
            self.read_from(store),
        ensures
            self.room() == room_of(store.record_bytes(self.node_of())),
    {
        self.lemma_read(store);
    }

    /// Read from the store, the record names what its node's record does.
    proof fn lemma_read<M: Memory>(&self, store: &Store<M>)
        requires
            self.read_from(store),
        ensures
            shape_of(self.bytes@) == shape_of(store.record_bytes(self.node_of())),
            len_of(self.bytes@) == len_of(store.record_bytes(self.node_of())),
            base_of(self.bytes@) == base_of(store.record_bytes(self.node_of())),
            self.bytes@[2] == store.record_bytes(self.node_of())[2],
            is_tree(self.bytes@) == is_tree(store.record_bytes(self.node_of())),
            leaves_of(self.bytes@) == leaves_of(store.record_bytes(self.node_of())),
            total_of(self.bytes@) == total_of(store.record_bytes(self.node_of())),
            self.room() == room_of(store.record_bytes(self.node_of())),
            places_of(self.bytes@, self.at, store.owned()) == places(store, self.node_of()),
            list_ok(store, self.bytes@) == list_ok(store, store.record_bytes(self.node_of())),
            forall|a: int| #[trigger] in_list(store.owned(), self.bytes@, a) == in_list(store.owned(), store.record_bytes(self.node_of()), a),
            list_base(self.bytes@) == list_base(store.record_bytes(self.node_of())),
            list_ext(store.owned(), self.bytes@) == list_ext(store.owned(), store.record_bytes(self.node_of())),
            tail_of(self.bytes@) == tail_of(store.record_bytes(self.node_of())),
            forall|j: int| 0 <= j < HINTS ==> #[trigger] record_hint(self.bytes@, j) == record_hint(store.record_bytes(self.node_of()), j),
    {
        let rb = store.record_bytes(self.node@);
        let b = self.bytes@;
        assert(b[0] == rb[0] && b[1] == rb[1] && b[2] == rb[2]);
        assert(forall|j: int| 3 <= j < 16 ==> b[j] == rb[j]);
        assert(window(b, 8, 8) =~= window(rb, 8, 8));
        assert(window(b, 0, 8) =~= window(rb, 0, 8));
        assert(window(b, 16, 8) =~= window(rb, 16, 8));
        assert(window(b, 4, 4) =~= window(rb, 4, 4));
        assert(window(b, 16, 2) =~= window(rb, 16, 2));
        assert(list_base(b) == list_base(rb) && tail_of(b) == tail_of(rb));
        assert(list_ext(store.owned(), b) == list_ext(store.owned(), rb));
        assert(used_of(b) == used_of(rb));
        assert(forall|j: int| #[trigger] record_size(b, j) == record_size(rb, j));
        let e = list_ext(store.owned(), b);
        assert(packed_ok(b, e) ==> packed_ok(rb, e)) by {
            if packed_ok(b, e) {
                assert forall|j: int| 0 <= j < len_of(rb) && j < HINTS implies #[trigger] record_size(rb, j) == e[j] by {
                    assert(record_size(b, j) == record_size(rb, j));
                }
            }
        }
        assert(packed_ok(rb, e) ==> packed_ok(b, e)) by {
            if packed_ok(rb, e) {
                assert forall|j: int| 0 <= j < len_of(b) && j < HINTS implies #[trigger] record_size(b, j) == e[j] by {
                    assert(record_size(b, j) == record_size(rb, j));
                }
            }
        }
    }

    /// Head `i` of a tidy node, in `slot` at byte `from` of its record, is held there, and is the
    /// only head held there.
    pub(crate) proof fn lemma_found<M: Memory>(&self, store: &Store<M>, labels: &Labels, heads: Seq<Head>, i: int, from: u8, slot: Slot)
        requires
            self.read_from(store),
            tidy(store, labels, self.node_of(), heads),
            0 <= i < heads.len(),
            places(store, self.node_of())[i] == self.place_spec(from, slot),
            from + slot.size() <= RECORD,
        ensures
            Bucket::of(self.place_spec(from, slot), heads[i]).place_of() == self.place_spec(from, slot),
            held(store, self.node_of(), Bucket::of(self.place_spec(from, slot), heads[i])),
            heads[i].laid(slot, width_for(labels, heads[i])),
            forall|b: Bucket| b.place_of() == self.place_spec(from, slot) && #[trigger] held(store, self.node_of(), b)
                ==> b.head_of() == heads[i],
    {
        let place = self.place_spec(from, slot);
        let node = self.node_of();
        assert(place == (Place::Record { from, slot, at: self.at }));
        Bucket::lemma_of(place, heads[i]);
        let bytes = bytes_at(store, node, place);
        assert(entry_ok(store, labels, node, heads, i));
        assert(bytes == store.record_bytes(node).subrange(from as int, from + slot.size()));
        assert(held(store, node, Bucket::of(place, heads[i])));
        assert forall|b: Bucket| b.place_of() == place && #[trigger] held(store, node, b)
            implies b.head_of() == heads[i] by {
            assert(b.head_of().fits(slot));
            Head::lemma_unique(b.head_of(), heads[i], slot, bytes);
        }
    }

    /// The heads of a tidy node are the buckets its record names and holds: each is named and
    /// held at its place, and any bucket named and held is one of them.
    pub(crate) proof fn lemma_heads<M: Memory>(&self, store: &Store<M>, labels: &Labels, heads: Seq<Head>)
        requires
            self.read_from(store),
            tidy(store, labels, self.node_of(), heads),
        ensures
            self.lists_owned(store),
            forall|i: int| 0 <= i < heads.len() ==> {
                &&& self.names(store, #[trigger] places(store, self.node_of())[i])
                &&& held(store, self.node_of(), Bucket::of(places(store, self.node_of())[i], heads[i]))
            },
            forall|b: Bucket| self.names(store, b.place_of()) && #[trigger] held(store, self.node_of(), b)
                ==> exists|i: int| 0 <= i < heads.len() && places(store, self.node_of())[i] == b.place_of()
                    && heads[i] == b.head_of(),
    {
        let node = self.node@;
        let rb = store.record_bytes(node);
        let ps = places(store, node);
        self.lemma_read(store);
        assert forall|i: int| 0 <= i < heads.len() implies {
            &&& self.names(store, #[trigger] places(store, self.node_of())[i])
            &&& held(store, self.node_of(), Bucket::of(places(store, self.node_of())[i], heads[i]))
        } by {
            assert(entry_ok(store, labels, node, heads, i));
            Bucket::lemma_of(ps[i], heads[i]);
            if is_tree(rb) {
                tree::lemma_tree_place(store, labels, node, heads, i);
                if let Place::Listed { at } = ps[i] {
                    assert(in_place(ps[i], at as int));
                    assert forall|x: nat| at <= x < at + FULL implies #[trigger] store.owned().dom().contains(x) by {
                        assert(in_place(ps[i], x as int));
                    }
                }
            } else if shape_of(rb) == LIST {
                lemma_entry_owned(store, rb, i);
            }
        }
        assert forall|b: Bucket| self.names(store, b.place_of()) && #[trigger] held(store, node, b)
            implies exists|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of() by {
            let place = b.place_of();
            let i = if shape_of(rb) == LIST {
                choose|i: int| 0 <= i < ps.len() && place == #[trigger] ps[i]
            } else if shape_of(rb) == TWO && place == (Place::Record { from: 12, slot: Slot::Compact, at: self.at }) {
                1
            } else {
                0
            };
            assert(ps[i] == place);
            assert(entry_ok(store, labels, node, heads, i));
            let slot = place.slot_of();
            assert(b.head_of().fits(slot));
            Head::lemma_unique(b.head_of(), heads[i], slot, bytes_at(store, node, place));
        }
    }
    /// Where a head with `slot`'s room from byte `from` of the record is.
    pub(crate) closed spec fn place_spec(&self, from: u8, slot: Slot) -> Place {
        Place::Record { from, slot, at: self.at }
    }

    /// The packed list the record names is right, as long as the record says, at the places
    /// the record names.
    proof fn lemma_list_right<M: Memory>(&self, store: &Store<M>, list: packed::List)
        requires
            self.read_from(store),
            self.lists_owned(store),
            is_packed(self.bytes@),
            list.named(self.bytes@),
        ensures
            list.right(store),
            list.ext(store) == list_ext(store.owned(), self.bytes@),
            list.count as int == len_of(self.bytes@),
            list.count as int == self.count(),
            list.count as int == places(store, self.node_of()).len(),
            forall|i: int| 0 <= i < list.count ==> #[trigger] places(store, self.node_of())[i] == list.place_at(store, i),
    {
        let (b, node) = (self.bytes@, self.node@);
        let rb = store.record_bytes(node);
        let ps = places(store, node);
        self.lemma_read(store);
        lemma_front_bytes(b);
        let ext = list_ext(store.owned(), b);
        assert(list.ext(store) == ext);
        let count = len_of(b);
        assert(list.count as int == count);
        assert(list_ok(store, b));
        assert forall|j: int| 0 <= j < count && j < HINTS implies #[trigger] list.size_at(j) == ext[j] by {
            let (t, s) = (tail_of(b), (5 * j) as u64);
            assert(s <= 35 ==> ((t & 0xff_ffff_ffffu64) >> s) & 31u64 == (t >> s) & 31u64) by (bit_vector);
            assert(record_size(b, j) == ext[j]);
        }
        lemma_offsets(ext, count, count, count);
        assert forall|i: int| 0 <= i < count implies #[trigger] ps[i] == list.place_at(store, i) by {
            lemma_offsets(ext, count, i, count);
            assert(ps[i] == packed_at(list_base(b), ext, count, i));
        }
    }

    /// The packed list the record names is right and holds the node's heads, at the places the
    /// record names.
    proof fn lemma_packed<M: Memory>(&self, store: &Store<M>, heads: Seq<Head>, list: packed::List)
        requires
            self.read_from(store),
            self.lists_owned(store),
            ranked(store, self.node_of(), heads),
            is_packed(self.bytes@),
            list.named(self.bytes@),
        ensures
            list.right(store),
            list.holds(store, heads),
            list.count as int == heads.len(),
            forall|i: int| 0 <= i < list.count ==> #[trigger] places(store, self.node_of())[i] == list.place_at(store, i),
    {
        let (b, node) = (self.bytes@, self.node@);
        let rb = store.record_bytes(node);
        let ps = places(store, node);
        self.lemma_read(store);
        self.lemma_list_right(store, list);
        let ext = list_ext(store.owned(), b);
        let count = len_of(b);
        assert forall|i: int| 0 <= i < count implies {
            &&& #[trigger] heads[i].fits(Slot::Fit(ext[i]))
            &&& heads[i].written(Slot::Fit(ext[i]), bytes_of(store.owned(), (list.base + offset_in(ext, count, i)) as nat, ext[i] as nat))
        } by {
            lemma_offsets(ext, count, i, count);
            let p = ps[i];
            lemma_entry_owned(store, b, i);
            assert(p == packed_at(list_base(b), ext, count, i));
            assert(p == list.place_at(store, i));
            assert(p.slot_of() == Slot::Fit(ext[i]));
            assert(heads[i].fits(p.slot_of()));
            assert(bytes_at(store, node, p) == bytes_of(store.owned(), (list.base + offset_in(ext, count, i)) as nat, ext[i] as nat));
            assert(heads[i].written(p.slot_of(), bytes_at(store, node, p)));
        }
        assert(is_packed(rb));
        assert forall|j: int| 0 <= j < count implies #[trigger] list.hint_of(store, j) == hint_of(heads[j].spec_key()) by {
            assert(hint_in(rb, list_ext(store.owned(), rb), len_of(rb), j) == hint_of(heads[j].spec_key()));
            if j < HINTS {
                assert(record_hint(b, j) == record_hint(rb, j));
                assert(list.hint_at(j) == record_hint(b, j));
            } else {
                assert(list.ext(store) == list_ext(store.owned(), rb));
            }
        }
    }

    /// What a lookup of the packed list's `i`-th place found is what the record names there:
    /// the head held there, or none if none is.
    proof fn lemma_packed_at<M: Memory>(&self, store: &Store<M>, list: packed::List, i: int, found: Option<Bucket>)
        requires
            self.read_from(store),
            self.lists_owned(store),
            is_packed(self.bytes@),
            list.named(self.bytes@),
            0 <= i < self.count(),
            found matches Some(b) ==> b.place_of() == list.place_at(store, i) && list.held_at(store, i, b.head_of()),
            found is None ==> forall|h: Head| !#[trigger] list.held_at(store, i, h),
        ensures
            found matches Some(b) ==> b.place_of() == places(store, self.node_of())[i] && held(store, self.node_of(), b),
            found is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i]
                ==> !#[trigger] held(store, self.node_of(), b),
    {
        self.lemma_list_right(store, list);
        let ext = list.ext(store);
        lemma_offsets(ext, list.count as int, i, list.count as int);
        lemma_entry_owned(store, self.bytes@, i);
        if found is None {
            assert forall|b: Bucket| b.place_of() == places(store, self.node_of())[i]
                implies !#[trigger] held(store, self.node_of(), b) by {
                if held(store, self.node_of(), b) {
                    assert(list.held_at(store, i, b.head_of()));
                }
            }
        }
    }

    /// A bucket at a packed list's place, with the head written there, is one the record names
    /// and holds.
    proof fn lemma_packed_held<M: Memory>(&self, store: &Store<M>, heads: Seq<Head>, j: int, b: Bucket)
        requires
            self.read_from(store),
            self.lists_owned(store),
            ranked(store, self.node_of(), heads),
            is_packed(self.bytes@),
            0 <= j < heads.len(),
            b.place_of() == places(store, self.node_of())[j],
            b.head_of() == heads[j],
        ensures
            self.names(store, b.place_of()),
            held(store, self.node_of(), b),
    {
        self.lemma_read(store);
        let (b0, ps) = (self.bytes@, places(store, self.node_of()));
        lemma_entry_owned(store, b0, j);
        assert(ps[j] == packed_at(list_base(b0), list_ext(store.owned(), b0), len_of(b0), j));
        assert(heads[j].fits(ps[j].slot_of()));
        assert(heads[j].written(ps[j].slot_of(), bytes_at(store, self.node_of(), ps[j])));
    }

    /// A bucket a record naming a list names and holds is the head written at its place.
    proof fn lemma_named_held<M: Memory>(&self, store: &Store<M>, heads: Seq<Head>)
        requires
            self.read_from(store),
            self.lists_owned(store),
            shape_of(self.bytes@) == LIST,
            ranked(store, self.node_of(), heads),
        ensures
            forall|b: Bucket| self.names(store, b.place_of()) && #[trigger] held(store, self.node_of(), b)
                ==> exists|i: int| 0 <= i < heads.len() && places(store, self.node_of())[i] == b.place_of()
                    && heads[i] == b.head_of(),
    {
        let node = self.node@;
        let ps = places(store, node);
        let d = dir_bytes(store.owned(), base_of(self.bytes@));
        let n = leaves_of(self.bytes@);
        self.lemma_read(store);
        tree::lemma_start(d, 0, n);
        assert forall|b: Bucket| self.names(store, b.place_of()) && #[trigger] held(store, node, b)
            implies exists|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of() by {
            let place = b.place_of();
            let i = choose|i: int| 0 <= i < ps.len() && place == #[trigger] ps[i];
            if is_tree(self.bytes@) {
                let kj = tree::lemma_tree_at(d, n, i);
            }
            let slot = place.slot_of();
            assert(b.head_of().fits(slot));
            assert(heads[i].fits(ps[i].slot_of()));
            Head::lemma_unique(b.head_of(), heads[i], slot, bytes_at(store, node, place));
        }
    }

    /// A record whose node's heads are tidy, with a head in a packed list, names a packed list
    /// the graph owns.
    proof fn lemma_widening<M: Memory>(&self, store: &Store<M>, labels: &Labels, heads: Seq<Head>, j: int)
        requires
            self.read_from(store),
            tidy(store, labels, self.node_of(), heads),
            0 <= j < heads.len(),
            places(store, self.node_of())[j] is Packed,
        ensures
            is_packed(self.bytes@),
            self.bytes@[2] <= SLAB_CLASSES,
            self.lists_owned(store),
    {
        self.lemma_read(store);
        let b = self.bytes@;
        let ps = places_of(b, self.at, store.owned());
        assert(ps[j] is Packed);
        if is_tree(b) {
            let d = dir_of(store.owned(), b);
            tree::lemma_start(d, 0, leaves_of(b));
            let kj = tree::lemma_tree_at(d, leaves_of(b), j);
        }
    }

    /// Read from a store where its node's heads are tidy, the record's list is the graph's.
    proof fn lemma_tidy_owned<M: Memory>(&self, store: &Store<M>, labels: &Labels, heads: Seq<Head>)
        requires
            self.read_from(store),
            tidy(store, labels, self.node_of(), heads),
        ensures
            self.lists_owned(store),
    {
        self.lemma_read(store);
    }

    /// The packed list a record's bytes name, the graph owning it, fits the record's words.
    proof fn lemma_named_wf<M: Memory>(store: &Store<M>, list: packed::List, b: Seq<u8>)
        requires
            b.len() >= RECORD,
            list.named(b),
            is_packed(b),
            list_ok(store, b),
        ensures
            list.wf(),
    {
        let (m, t) = (middle_of(b), tail_of(b));
        assert((m & 0xff_ffff_ffffu64) * 16 < 0x1000_0000_0000u64) by (bit_vector);
        assert(((m & 0xff_ffff_ffffu64) * 16) % 16 == 0) by (bit_vector);
        assert((t >> 40u64) & 0x1fffu64 < 0x2000u64) by (bit_vector);
        assert(t & 0xff_ffff_ffffu64 < 0x100_0000_0000u64) by (bit_vector);
        lemma_front_bytes(b);
    }

    /// The record read from `store` names a packed list right there that holds `heads`, each
    /// laid out for its slot: the node's heads are `heads`, tidy, at the list's places.
    #[verifier::spinoff_prover]
    proof fn lemma_named_fresh<M: Memory>(&self, store: &Store<M>, labels: &Labels, list: packed::List, heads: Seq<Head>)
        requires
            self.read_from(store),
            list.named(self.bytes@),
            is_packed(self.bytes@),
            list.wf(),
            list.right(store),
            list.holds(store, heads),
            forall|i: int| 0 <= i < heads.len()
                ==> #[trigger] heads[i].laid(Slot::Fit(list.ext(store)[i]), width_for(labels, heads[i])),
        ensures
            tidy(store, labels, self.node_of(), heads),
            forall|i: int| 0 <= i < heads.len() ==> #[trigger] places(store, self.node_of())[i] == list.place_at(store, i),
    {
        let node = self.node_of();
        let rb = store.record_bytes(node);
        self.lemma_read(store);
        lemma_named_ok(store, list, self.bytes@, self.at);
        let ps = places(store, node);
        let n = list.count as int;
        assert(ps =~= Seq::new(list.count as nat, |i: int| list.place_at(store, i)));
        assert forall|i: int| 0 <= i < heads.len() implies #[trigger] entry_ok(store, labels, node, heads, i) by {
            assert(ps[i] == list.place_at(store, i));
            lemma_offsets(list.ext(store), n, i, n);
            assert(list.base + offset_in(list.ext(store), n, i) <= u64::MAX);
            assert(bytes_at(store, node, ps[i]) == list.head_at(store, i));
            assert(heads[i].fits(Slot::Fit(list.ext(store)[i])));
            assert(list.held_at(store, i, heads[i]));
            assert(heads[i].fits(ps[i].slot_of()));
            assert(heads[i].written(ps[i].slot_of(), bytes_at(store, node, ps[i])));
            assert(heads[i].laid(ps[i].slot_of(), width_for(labels, heads[i])));
        }
        assert(ranks_named(store, node, heads)) by {
            assert forall|j: int| 0 <= j < len_of(rb)
                implies #[trigger] hint_in(rb, list_ext(store.owned(), rb), len_of(rb), j) == hint_of(heads[j].spec_key()) by {
                assert(hint_in(self.bytes@, list_ext(store.owned(), self.bytes@), len_of(self.bytes@), j) == list.hint_of(store, j));
                if j < HINTS {
                    assert(record_hint(self.bytes@, j) == record_hint(rb, j));
                }
            }
        }
        lemma_tidy(store, labels, node, heads);
    }

    /// The record read `after` names the packed list `next`, the list `was` named `before`, laid
    /// anew in the store `mid` by a splice of `change` (its kind, where, the head it puts in and
    /// its size): the node's heads are `later`, each a head it had or the new one, holding what
    /// they held, the record and the rest of the graph as they were.
    proof fn lemma_respliced<M: Memory>(
        &self,
        stores: (&Store<M>, &Store<M>, &Store<M>),
        was: &Record,
        labels: &Labels,
        heads: (Seq<Head>, Seq<Head>),
        lists: (packed::List, packed::List),
        change: (int, int, Head, u8),
    )
        requires
            was.read_from(stores.2),
            tidy(stores.2, labels, was.node_of(), heads.0),
            is_packed(was.bytes@),
            lists.0.named(was.bytes@),
            packed::relaid(stores.1, stores.2, lists.0, lists.1),
            packed::respliced(stores.1, stores.2, lists.0, lists.1, change.0, change.1, change.2, change.3),
            self.read_from(stores.0),
            self.node_of() == was.node_of(),
            lists.1.named(self.bytes@),
            is_packed(self.bytes@),
            stores.0.wf(),
            stores.0.id() == stores.1.id(),
            stores.0.spare() == stores.1.spare(),
            stores.0.nodes() == stores.1.nodes(),
            stores.0.owned() == stores.1.owned(),
            forall|i: int| #[trigger] stores.0.spec_record_at(i) == stores.1.spec_record_at(i),
            forall|i: int| 0 <= i < stores.1.nodes() && i != self.node_of() ==> #[trigger] stores.0.record_bytes(i) == stores.1.record_bytes(i),
            stores.0.record_bytes(self.node_of()).subrange(RECORD as int, NODE_RECORD as int)
                == stores.1.record_bytes(self.node_of()).subrange(RECORD as int, NODE_RECORD as int),
            heads.1.len() == packed::count_after(change.0, heads.0.len() as int),
            forall|j: int| 0 <= j < heads.1.len() && packed::source(change.0, change.1, j) >= 0
                ==> #[trigger] heads.1[j] == heads.0[packed::source(change.0, change.1, j)],
            change.0 < 2 ==> heads.1[change.1] == change.2 && change.2.fits(Slot::Fit(change.3))
                && change.2.laid(Slot::Fit(change.3), width_for(labels, change.2)),
            change.0 == 1 ==> change.2.spec_key() == heads.0[change.1].spec_key(),
            ordered(heads.1),
        ensures
            redone(stores.0, stores.2, self.node_of()),
            tidy(stores.0, labels, self.node_of(), heads.1),
            forall|j: int| 0 <= j < heads.1.len() ==> #[trigger] places(stores.0, self.node_of())[j] == lists.1.place_at(stores.0, j),
            forall|j: int| 0 <= j < heads.1.len() && packed::source(change.0, change.1, j) >= 0
                ==> #[trigger] contents(stores.0, labels, self.node_of(), heads.1)[j]
                    == contents(stores.2, labels, self.node_of(), heads.0)[packed::source(change.0, change.1, j)],
            change.0 < 2 ==> contents(stores.0, labels, self.node_of(), heads.1)[change.1]
                == change.2.held(Slot::Fit(change.3), width_for(labels, change.2)),
    {
        let (after, mid, before) = stores;
        let (list, next) = lists;
        let (kind, e, head, size) = change;
        let later = heads.1;
        let heads = heads.0;
        let node = self.node_of();
        let (rb0, rb2) = (before.record_bytes(node), after.record_bytes(node));
        was.lemma_read(before);
        self.lemma_read(after);
        lemma_ranked(before, labels, node, heads);
        assert(was.lists_owned(before));
        was.lemma_packed(before, heads, list);
        lemma_front_bytes(was.bytes@);
        lemma_front_bytes(self.bytes@);
        list.class.lemma_valid();
        next.class.lemma_valid();
        assert(next.ext(after) == next.ext(mid));
        assert(next.right(after));
        lemma_named_ok(after, next, self.bytes@, self.at);
        let (was_ext, now_ext) = (list.ext(before), next.ext(after));
        let (count, n) = (list.count as int, next.count as int);
        let ps0 = places(before, node);
        let ps2 = places(after, node);
        assert(ps2 =~= Seq::new(next.count as nat, |i: int| next.place_at(after, i)));
        assert forall|i: int| 0 <= i < n implies #[trigger] next.head_at(after, i) == next.head_at(mid, i) by {}
        assert forall|j: int| 0 <= j < n implies #[trigger] next.hint_of(after, j) == next.hint_of(mid, j) by {}
        assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(after, labels, node, later, i) by {
            lemma_offsets(now_ext, n, i, n);
            assert(ps2[i] == next.place_at(after, i));
            assert(bytes_at(after, node, ps2[i]) == next.head_at(after, i));
            let k = packed::source(kind, e, i);
            if k >= 0 {
                assert(entry_ok(before, labels, node, heads, k));
                lemma_offsets(was_ext, count, k, count);
                assert(next.head_at(mid, i) == list.head_at(before, k));
                assert(ps0[k] == list.place_at(before, k));
                assert(bytes_at(before, node, ps0[k]) == list.head_at(before, k));
            }
        }
        assert(ranks_named(after, node, later)) by {
            assert forall|j: int| 0 <= j < len_of(rb2)
                implies #[trigger] hint_in(rb2, list_ext(after.owned(), rb2), len_of(rb2), j) == hint_of(later[j].spec_key()) by {
                assert(hint_in(self.bytes@, list_ext(after.owned(), self.bytes@), len_of(self.bytes@), j) == next.hint_of(after, j));
                let k = packed::source(kind, e, j);
                if k >= 0 {
                    assert(next.head_at(mid, j) == list.head_at(before, k));
                    assert(next.hint_of(mid, j) == list.hint_of(before, k));
                    assert(list.hint_of(before, k) == hint_of(heads[k].spec_key()));
                } else if kind == 1 {
                    assert(list.hint_of(before, e) == hint_of(heads[e].spec_key()));
                }
                if j < HINTS {
                    assert(record_hint(self.bytes@, j) == record_hint(rb2, j));
                }
            }
        }
        lemma_tidy(after, labels, node, later);
        assert forall|j: int| 0 <= j < later.len() && packed::source(kind, e, j) >= 0
            implies #[trigger] contents(after, labels, node, later)[j]
                == contents(before, labels, node, heads)[packed::source(kind, e, j)] by {
            let k = packed::source(kind, e, j);
            assert(ps0[k] == list.place_at(before, k));
            assert(next.head_at(mid, j) == list.head_at(before, k));
            assert(now_ext[j] == was_ext[k]);
        }
        assert(kept_apart(after.owned(), before.owned(), rb0)) by {
            assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(before.owned(), rb0, a as int)
                implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
                assert(in_list(before.owned(), was.bytes@, a as int) == in_list(before.owned(), rb0, a as int));
            }
        }
        assert(fresh_list(after.owned(), rb2, before.owned(), rb0)) by {
            assert forall|a: int| #[trigger] in_list(after.owned(), rb2, a)
                implies in_list(before.owned(), rb0, a) || !before.owned().contains_key(a as nat) by {
                assert(in_list(after.owned(), self.bytes@, a) == in_list(after.owned(), rb2, a));
                assert(in_list(before.owned(), was.bytes@, a) == in_list(before.owned(), rb0, a));
                if a >= 0 && !(next.base == list.base && next.class == list.class) {
                    assert(next.base <= a as nat ==> !before.owned().contains_key(a as nat));
                }
            }
        }
        assert(rb2.subrange(RECORD as int, NODE_RECORD as int) =~= rb0.subrange(RECORD as int, NODE_RECORD as int));
    }

    /// [`Self::lemma_respliced`] of a swap for a head holding what the swapped one held: the
    /// node's heads are relisted, `head` in place of the `e`-th.
    proof fn lemma_reswapped<M: Memory>(
        &self,
        stores: (&Store<M>, &Store<M>, &Store<M>),
        was: &Record,
        labels: &Labels,
        heads: Seq<Head>,
        lists: (packed::List, packed::List),
        change: (int, Head, u8),
    )
        requires
            was.read_from(stores.2),
            tidy(stores.2, labels, was.node_of(), heads),
            is_packed(was.bytes@),
            lists.0.named(was.bytes@),
            packed::relaid(stores.1, stores.2, lists.0, lists.1),
            packed::respliced(stores.1, stores.2, lists.0, lists.1, 1, change.0, change.1, change.2),
            self.read_from(stores.0),
            self.node_of() == was.node_of(),
            lists.1.named(self.bytes@),
            is_packed(self.bytes@),
            stores.0.wf(),
            stores.0.id() == stores.1.id(),
            stores.0.spare() == stores.1.spare(),
            stores.0.nodes() == stores.1.nodes(),
            stores.0.owned() == stores.1.owned(),
            forall|i: int| #[trigger] stores.0.spec_record_at(i) == stores.1.spec_record_at(i),
            forall|i: int| 0 <= i < stores.1.nodes() && i != self.node_of() ==> #[trigger] stores.0.record_bytes(i) == stores.1.record_bytes(i),
            stores.0.record_bytes(self.node_of()).subrange(RECORD as int, NODE_RECORD as int)
                == stores.1.record_bytes(self.node_of()).subrange(RECORD as int, NODE_RECORD as int),
            0 <= change.0 < heads.len(),
            change.1.spec_key() == heads[change.0].spec_key(),
            change.1.fits(Slot::Fit(change.2)),
            change.1.laid(Slot::Fit(change.2), width_for(labels, heads[change.0])),
            change.1.held(Slot::Fit(change.2), width_for(labels, heads[change.0]))
                == heads[change.0].held(places(stores.2, was.node_of())[change.0].slot_of(), width_for(labels, heads[change.0])),
        ensures
            relisted(stores.0, stores.2, labels, self.node_of(), heads, heads.update(change.0, change.1)),
            places(stores.0, self.node_of())[change.0] == lists.1.place_at(stores.0, change.0),
    {
        let (after, before) = (stores.0, stores.2);
        let (e, head, size) = change;
        let node = self.node_of();
        let later = heads.update(e, head);
        lemma_ranked(before, labels, node, heads);
        assert(ordered(later)) by {
            assert forall|i: int, j: int| 0 <= i < j < later.len()
                implies #[trigger] rank_of(later[i].spec_key()) < #[trigger] rank_of(later[j].spec_key()) by {
                assert(rank_of(heads[i].spec_key()) < rank_of(heads[j].spec_key()));
            }
        }
        assert forall|j: int| 0 <= j < later.len() && packed::source(1, e, j) >= 0
            implies #[trigger] later[j] == heads[packed::source(1, e, j)] by {}
        self.lemma_respliced(stores, was, labels, (heads, later), lists, (1, e, head, size));
        assert(contents(after, labels, node, later) =~= contents(before, labels, node, heads)) by {
            assert forall|i: int| 0 <= i < later.len() implies
                #[trigger] contents(after, labels, node, later)[i] == contents(before, labels, node, heads)[i] by {
                if i != e {
                    assert(packed::source(1, e, i) == i);
                }
            }
        }
    }

    /// The record's bytes, as a walk over its list knows them.
    pub(crate) closed spec fn front(&self) -> Seq<u8> {
        self.bytes@
    }

    /// Whether the record names `place` as one of its heads'.
    pub(crate) closed spec fn names<M: Memory>(&self, store: &Store<M>, place: Place) -> bool {
        let bytes = self.bytes@;
        if shape_of(bytes) == LIST {
            let ps = places_of(bytes, self.at, store.owned());
            exists|i: int| 0 <= i < ps.len() && place == #[trigger] ps[i]
        } else {
            match shape_of(bytes) {
                ONE => place == Place::Record { from: 1, slot: Slot::Full, at: self.at },
                TWO => place == Place::Record { from: 1, slot: Slot::Compact, at: self.at }
                    || place == Place::Record { from: 12, slot: Slot::Compact, at: self.at },
                _ => false,
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Node `node`'s record, if there is such a node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
        ensures
            r matches Some(record) ==> record.read_from(store) && record.node_of() == node && node < store.nodes(),
            r is None ==> node >= store.nodes(),
    ))]
    pub(crate) fn read<M: Memory>(store: &Store<M>, node: u32) -> Option<Self> {
        let id = u64::from(node);
        if id >= store.node_count() {
            return None;
        }
        let at = store.record_at(id);
        let mut bytes = [0; FRONT];
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(id));
        store.read_record(at, 0, &mut bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_record_len(id as int);
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {node: Ghost(id as int)}
        let record = Self {
            at,
            bytes,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            node: erased!(Ghost),
        };
        Some(record)
    }

    /// The bucket of `key`, if the node has one: a head of `key` held where the record names it,
    /// or none such.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            ranked(store, self.node_of(), heads),
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(store, b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(store, b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    pub(crate) fn find<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        match self.shape() {
            ONE => self.head(store, Slot::Full, 1, key),
            TWO => match self.head(store, Slot::Compact, 1, key) {
                Some(b) => Some(b),
                None => self.head(store, Slot::Compact, 12, key),
            },
            LIST if self.bytes[2] == TREE => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.leafed(store, key)
            }
            LIST => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_read(store);
                }
                let list = self.packed()?;
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.packed_find(store, list, key)
            }
            _ => None,
        }
    }

    /// The bucket of `key` in the record's tree, if its head is there: the tree finds the only
    /// place it can be.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            is_tree(self.bytes@),
            ranked(store, self.node_of(), heads),
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(store, b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(store, b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    fn leafed<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost node = self.node@;
            let ghost dir = base_of(self.bytes@);
            let ghost n = leaves_of(self.bytes@);
            let ghost ps = places(store, node);
            self.lemma_read(store);
            tree::lemma_holds_of(store, node, heads);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let found = tree::find(store, self.dir(), self.leaves(), rank(key));
        let Some(at) = found else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_named_held(store, heads);
                assert forall|b: Bucket| self.names(store, b.place_of()) && held(store, node, b)
                    implies #[trigger] b.head_of().spec_key() != key by {
                    let i = choose|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of();
                    assert(rank_of(heads[i].spec_key()) != rank_of(key));
                }
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g = choose|g: int| 0 <= g < heads.len()
                && #[trigger] tree_places(dir_bytes(store.owned(), dir), n)[g] == (Place::Listed { at })
                && forall|h: int| 0 <= h < heads.len() && h != g ==> #[trigger] rank_of(heads[h].spec_key()) != rank_of(key);
            let ghost kj = tree::lemma_holds_at(store, dir, n, heads, g);
        }
        let mut bytes = [0; FULL];
        store.read(at, &mut bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            heads[g].lemma_names(Slot::Full, bytes@, key);
            self.lemma_named_held(store, heads);
            assert forall|b: Bucket| self.names(store, b.place_of()) && held(store, node, b) && !names_of(bytes@, key)
                implies #[trigger] b.head_of().spec_key() != key by {
                let i = choose|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of();
                if i != g {
                    assert(rank_of(heads[i].spec_key()) != rank_of(key));
                }
            }
        }
        if !Head::names(&bytes, key) {
            return None;
        }
        let head = Head::decode(Slot::Full, &bytes)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            Head::lemma_unique(head, heads[g], Slot::Full, bytes@);
            assert(self.names(store, Place::Listed { at }));
        }
        Some(Bucket::new(Place::Listed { at }, head))
    }

    /// The tree's directory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == base_of(self.bytes@),
    ))]
    fn dir(&self) -> u64 {
        le::u64_at(&self.bytes, 8)
    }

    /// How many leaves the tree has.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == leaves_of(self.bytes@),
    ))]
    fn leaves(&self) -> u16 {
        le::u16_at(&self.bytes, 16)
    }

    /// How many heads the tree holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == total_of(self.bytes@),
    ))]
    fn total(&self) -> u32 {
        le::u32_at(&self.bytes, 4)
    }

    /// How many heads the record names.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == self.count(),
    ))]
    pub(crate) fn len(&self) -> u32 {
        match self.shape() {
            ONE => 1,
            TWO => 2,
            LIST if self.bytes[2] == TREE => self.total(),
            LIST => u32::from(self.list().0),
            _ => 0,
        }
    }

    /// [`Record::nth`], walking the record's places in order with `walk`, which keeps what the
    /// last call read: a walk reads a packed list's start once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            i < self.count(),
            old(walk).unstarted() || old(walk).on(store, self.front()),
        ensures
            final(walk).unstarted() || final(walk).on(store, self.front()),
            r matches Some(b) ==> b.place_of() == places(store, self.node_of())[i as int]
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    pub(crate) fn nth_on<M: Memory>(
        &self,
        store: &Store<M>,
        i: u32,
        walk: &mut Walk,
    ) -> Option<Bucket> {
        if self.is_packed() {
            self.packed_walk(store, i, walk)
        } else {
            self.nth(store, i)
        }
    }

    /// The bucket at the record's place `i`, if a head is held there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            i < self.count(),
        ensures
            r matches Some(b) ==> b.place_of() == places(store, self.node_of())[i as int]
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure"
    )]
    pub(crate) fn nth<M: Memory>(&self, store: &Store<M>, i: u32) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = store.record_bytes(self.node@);
            assert(self.bytes@[0] == rb[0] && self.bytes@[1] == rb[1]);
            assert(window(self.bytes@, 8, 8) == window(rb, 8, 8));
            assert(places(store, self.node@) == places_of(self.bytes@, self.at, store.owned()));
        }
        match self.shape() {
            ONE => self.any_head(store, Slot::Full, 1),
            TWO => {
                if i == 0 {
                    self.any_head(store, Slot::Compact, 1)
                } else {
                    self.any_head(store, Slot::Compact, 12)
                }
            }
            LIST if self.bytes[2] == TREE => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_read(store);
                    let d = dir_bytes(store.owned(), base_of(self.bytes@));
                    let kj = tree::lemma_tree_at(d, leaves_of(self.bytes@), i as int);
                    tree::lemma_leaf_base(d, kj.0);
                    tree::lemma_in_page(kj.1);
                    assert forall|a: nat| tree::leaf_base(d, kj.0) + STRIDE * kj.1 <= a < tree::leaf_base(d, kj.0) + STRIDE * kj.1 + FULL
                        implies #[trigger] store.owned().dom().contains(a) by {}
                }
                let at = tree::nth(store, self.dir(), self.leaves(), i)?;
                let mut bytes = [0; FULL];
                store.read(at, &mut bytes);
                match Head::decode(Slot::Full, &bytes) {
                    Some(h) => Some(Bucket::new(Place::Listed { at }, h)),
                    None => None,
                }
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_read(store);
                    self.lemma_count(store);
                }
                let list = self.packed()?;
                self.packed_nth(store, list, u8::try_from(i).ok()?)
            }
        }
    }

    /// The bucket in `slot` at byte `from` of the record, if a head is written there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.read_from(store),
            slot.wf(),
            from + slot.size() <= RECORD,
        ensures
            r matches Some(b) ==> b.place_of() == self.place_spec(from, slot) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == self.place_spec(from, slot)
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the store is for the proofs")
    )]
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure"
    )]
    fn any_head<M: Memory>(&self, store: &Store<M>, slot: Slot, from: u8) -> Option<Bucket> {
        let bytes = le::slice(&self.bytes, usize::from(from), slot.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= store.record_bytes(self.node@).subrange(from as int, from + slot.size()));
        }
        match Head::decode(slot, bytes) {
            Some(h) => Some(Bucket::new(self.place(from, slot), h)),
            None => None,
        }
    }

    /// The bucket of `key` in `slot` at byte `from` of the record, if its head is there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.read_from(store),
            slot.wf(),
            from + slot.size() <= RECORD,
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && b.place_of() == self.place_spec(from, slot)
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == self.place_spec(from, slot)
                && held(store, self.node_of(), b) ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    fn head<M: Memory>(&self, store: &Store<M>, slot: Slot, from: u8, key: Key) -> Option<Bucket> {
        let bytes = le::slice(&self.bytes, usize::from(from), slot.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= store.record_bytes(self.node@).subrange(from as int, from + slot.size()));
            assert forall|b: Bucket| b.place_of() == self.place_spec(from, slot)
                && held(store, self.node_of(), b) implies names_of(bytes@, key) == (#[trigger] b.head_of().spec_key() == key) by {
                b.head_of().lemma_names(slot, bytes@, key);
            }
        }
        if !Head::names(bytes, key) {
            return None;
        }
        let found = self.any_head(store, slot, from);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Some(b) = found {
                b.head_of().lemma_names(slot, bytes@, key);
            }
        }
        found
    }

    /// Where a head with `slot`'s room from byte `from` of the record is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.place_spec(from, slot),
    ))]
    const fn place(&self, from: u8, slot: Slot) -> Place {
        Place::Record {
            from,
            slot,
            at: self.at,
        }
    }

    /// The node's mark.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.mark_spec(),
    ))]
    pub(crate) const fn mark(&self) -> u8 {
        self.bytes[MARK]
    }

    /// The record's shape.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == shape_of(self.bytes@),
    ))]
    const fn shape(&self) -> u8 {
        self.bytes[0] & 3
    }

    /// A list's length, class and offset.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.0 as int == len_of(self.bytes@),
            r.1 == self.bytes@[2],
            r.2 as int == base_of(self.bytes@),
    ))]
    fn list(&self) -> (u8, u8, u64) {
        (self.bytes[1], self.bytes[2], le::u64_at(&self.bytes, 8))
    }
}
