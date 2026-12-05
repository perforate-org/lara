//! Per-node label bucket lists: which `(label, direction)` label buckets a node has, and their
//! descriptors.
//!
//! Entries are 12 bytes (label and a 10-byte listed descriptor, the direction in its free bits),
//! sorted by key. In a graph of the [`RecordLayout::Inline`] layout, a node whose buckets are at
//! most [`INLINE_ENTRIES`] of one label keeps their entries **inline**, in its record: finding a
//! bucket then reads nothing but the record. A node's only bucket, when tiny, may grow past a
//! listed descriptor's slots there, **packed** (see `inline`). Otherwise its entries are in a
//! **flat** list: one extent in the page store, read whole and searched in memory; adding a
//! bucket shifts entries in place or moves the list to the next class. A flat list whose entries
//! a record can hold again moves them back into it. A flat list that would outgrow a page becomes
//! **tiered** (`tiered`): a small top extent lists leaf pages with their first key and count, and
//! each leaf holds a page of entries. Every update copies at most one page. Lists are
//! independent: changing one never touches another node.
//!
//! # Reference
//!
//! A node's record holds it ([`LABEL_BUCKET_LIST_REF_BYTES`], of which a record of the
//! [`RecordLayout::Compact`] layout keeps the first [`PAGED_LIST_REF_BYTES`]); an empty list is
//! all zeros. Its first byte says which shape it is: the count of inline entries in its low bits,
//! 0 for a list in the page store. Its top two bits are left to the record. An inline record
//! keeps beside a list in the page store a filter of its labels: a lookup of a label whose bit is
//! clear reads no list, at the cost of one test.
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Record bits                     ↕ 2 bits
//! Reserved (packed: see below)    ↕ 4 bits
//! Inline entry count              ↕ 2 bits
//! ---------------------------------------- <- Offset 1, a list in the page store
//! Extent: the flat list or the top↕ 6 bytes
//! ----------------------------------------
//! Entry count; 0xFF if tiered     ↕ 1 byte
//! ---------------------------------------- <- Offset 8, inline layout only
//! Label filter: bit `label % 32`  ↕ 4 bytes, little-endian (every label the
//!   for each label it may hold                        list holds; a removed
//!                                                     one's may stay)
//! ---------------------------------------- <- Offset 1, inline entries
//! Their label                     ↕ 2 bytes
//! ----------------------------------------
//! Listed descriptor of entry 0,   ↕ 10 bytes each (zeros past the count; the
//!   then 1                                         direction in its free bits)
//! ----------------------------------------
//! ```
//!
//! A packed bucket's count bits are 3, and its first byte keeps more:
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Record bits                     ↕ 2 bits
//! Direction (0 out, 1 in,         ↕ 2 bits
//!   2 undirected)
//! Slots in use past three         ↕ 2 bits
//! Inline entry count: 3           ↕ 2 bits
//! ---------------------------------------- <- Offset 1
//! Label                           ↕ 2 bytes
//! ----------------------------------------
//! Slots                           ↕ 4 bytes each, `PACKED_SLOTS` of them (zeros past the
//!                                                  count)
//! ----------------------------------------
//! ```
//!
//! # Flat list
//!
//! ```text
//! ---------------------------------------- <- Extent start
//! Entry 0                         ↕ 12 bytes
//! ----------------------------------------
//! ...
//! ----------------------------------------
//! Entry count - 1                 ↕ 12 bytes
//! ----------------------------------------
//! Unused space
//! ```
//!
//! # Entry
//!
//! Entries are sorted by label, then direction.
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Label                           ↕ 2 bytes
//! ----------------------------------------
//! Stored: listed descriptor or    ↕ 10 bytes      (bits 1-2 of the last byte the direction:
//!   header ref                                     0 out, 1 in, 2 undirected)
//! ----------------------------------------
//! ```

mod inline;
mod tiered;

pub(crate) use inline::INLINE_ENTRIES;
#[cfg(kani)]
pub(crate) use inline::known_shape;

use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::{LISTED_BYTES, LISTED_FREE_BITS};
use crate::bucket::stored::Stored;
use crate::id::{Direction, EdgeLabel, NodeId};
use crate::node::layout::{
    EntriesOf, FilterOf, INLINE_REF_BYTES, InlineRef, Layout, RecordLayout, entries_of,
    filter_bits, filter_of, held_entries,
};
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, EXTENT_BYTES, Extent, PageStore, Pages};
use crate::store::units::ByteOffset;
use alloc::vec::Vec;
use core::ops::ControlFlow;
use inline::{INLINE_BYTES, INLINE_COUNT_BITS, InlineEntries};

/// Bytes per list entry.
const ENTRY_BYTES: usize = 2 + LISTED_BYTES;
/// Entries a flat list or a leaf holds: as many as a count byte can take but for 255 ([`TIERED`]),
/// 254 of the 341 a page has room for. Tests use a handful so that lists tier early.
const LEAF_ENTRIES: usize = crate::store::scale::Scale::pick(8, 254);
const _: () = assert!(LEAF_ENTRIES * ENTRY_BYTES <= 4096);
const _: () = assert!(crate::store::page_store::PAGE_BYTES == 4096);
/// Pages one [`add`] can take from the store: tiering takes two leaves and a top.
pub(crate) const PAGES_PER_ADD: u32 = 3;
/// Bytes of a list in the page store's reference: its extent and its count.
const PAGED_REF_BYTES: usize = EXTENT_BYTES + 1;
/// Bytes of a node's label bucket list reference: the shape byte, then the larger of the two
/// shapes. A record that never holds entries keeps only the first [`PAGED_LIST_REF_BYTES`].
pub(crate) const LABEL_BUCKET_LIST_REF_BYTES: usize = 1 + if INLINE_BYTES > PAGED_REF_BYTES {
    INLINE_BYTES
} else {
    PAGED_REF_BYTES
};
const _: () = assert!(LABEL_BUCKET_LIST_REF_BYTES == INLINE_REF_BYTES);
/// Bytes of a reference to a list in the page store: the shape byte, the extent and the count.
pub(crate) const PAGED_LIST_REF_BYTES: usize = 1 + PAGED_REF_BYTES;
/// The shape byte's bits a node's record keeps its own state in.
pub(crate) const RECORD_BITS: u8 = 0b1100_0000;
/// The count byte that marks a tiered list; flat counts stay below it.
const TIERED: u8 = u8::MAX;
// Flat counts never reach [`TIERED`] (0xFF).
const _: () = assert!(LEAF_ENTRIES < 0xFF);

const DIRECTION_OUTGOING: u8 = 0;
const DIRECTION_INCOMING: u8 = 1;
const DIRECTION_UNDIRECTED: u8 = 2;
/// Where an entry keeps its direction: the listed descriptor's free bits.
const DIRECTION_SHIFT: u32 = LISTED_FREE_BITS.trailing_zeros();
const _: () = assert!(DIRECTION_UNDIRECTED << DIRECTION_SHIFT & !LISTED_FREE_BITS == 0);

/// A key as the list stores and orders it.
impl LabelBucketKey {
    /// The key's place in key order: the label, then the direction.
    fn rank(self) -> u32 {
        (u32::from(self.label.get()) << 8) | u32::from(self.direction_bits())
    }

    /// The direction as an entry's last byte holds it.
    fn direction_bits(self) -> u8 {
        let [_, _, direction] = self.encode();
        direction << DIRECTION_SHIFT
    }

    fn encode(self) -> [u8; 3] {
        let [l0, l1] = self.label.get().to_le_bytes();
        let direction = match self.direction {
            Direction::Outgoing => DIRECTION_OUTGOING,
            Direction::Incoming => DIRECTION_INCOMING,
            Direction::Undirected => DIRECTION_UNDIRECTED,
        };
        [l0, l1, direction]
    }

    #[inline]
    fn decode([l0, l1, direction]: [u8; 3]) -> Self {
        let direction = match direction {
            DIRECTION_OUTGOING => Direction::Outgoing,
            DIRECTION_INCOMING => Direction::Incoming,
            DIRECTION_UNDIRECTED => Direction::Undirected,
            _ => corrupt("bucket direction"),
        };
        Self {
            label: EdgeLabel::new(u16::from_le_bytes([l0, l1])),
            direction,
        }
    }
}

/// Where a node's label bucket list is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LabelBucketList<L: Layout>(Shape<L>);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape<L: Layout> {
    /// Entries in the node's record.
    Inline(EntriesOf<L>),
    /// One extent of `count` entries.
    Flat { extent: Extent, count: u8 },
    /// A top extent listing leaf pages.
    Tiered { top: Extent },
}

/// Where a reference to a list in the page store keeps its label filter (`layout`'s
/// `LabelFilter`): after the extent and the count, in a record of the [`RecordLayout::Inline`]
/// layout.
const FILTER_AT: usize = 1 + PAGED_REF_BYTES;
const _: () = assert!(FILTER_AT + 4 <= LABEL_BUCKET_LIST_REF_BYTES);

/// A label's bit in a filter: its id modulo 32, so that a graph of up to 32 labels has no false
/// positives.
const fn label_bit(label: EdgeLabel) -> u32 {
    1 << (label.get() % 32)
}

/// The filter that admits every label: a record's until its list moves to the page store.
pub(crate) fn admit_all<L: Layout>() -> FilterOf<L> {
    filter_of::<L>(u32::MAX)
}

/// `list` for a lookup of `label`: none when `list` is in the page store and `filter`, its
/// record's, rules the label out, so that the lookup reads no list. One test, which a layout
/// without a filter folds away.
#[inline]
pub(crate) fn admitted<L: Layout>(
    list: Option<LabelBucketList<L>>,
    filter: FilterOf<L>,
    label: EdgeLabel,
) -> Option<LabelBucketList<L>> {
    match list {
        Some(LabelBucketList(Shape::Flat { .. } | Shape::Tiered { .. }))
            if L::LAYOUT == RecordLayout::Inline
                && filter_bits::<L>(filter) & label_bit(label) == 0 =>
        {
            None
        }
        list => list,
    }
}

/// The filter of a record whose list was `old`, filtered by `filter`, now that it is `new` after
/// a bucket of `added` joined it: every label the old list held, an inline list's from its
/// entries, and the new one; and the filter that admits every label when `new` is no list in the
/// page store. A removed bucket's label stays (`added` none): another label may share its bit,
/// and a stale bit costs only a read.
pub(crate) fn filter_after<L: Layout>(
    (old, new): (Option<LabelBucketList<L>>, Option<LabelBucketList<L>>),
    filter: FilterOf<L>,
    added: Option<EdgeLabel>,
) -> FilterOf<L> {
    if new.is_none_or(|list| list.first_extent().is_none()) {
        return admit_all::<L>();
    }
    let held = match old.map(|LabelBucketList(shape)| shape) {
        None => 0,
        Some(Shape::Inline(inline)) => label_bit(unpack::<L>(inline).first().0.label),
        Some(Shape::Flat { .. } | Shape::Tiered { .. }) => filter_bits::<L>(filter),
    };
    filter_of::<L>(held | added.map_or(0, label_bit))
}

/// The filter of a new list of `labels`.
pub(crate) fn filter_of_labels<L: Layout>(
    labels: impl IntoIterator<Item = EdgeLabel>,
) -> FilterOf<L> {
    filter_of::<L>(
        labels
            .into_iter()
            .fold(0, |bits, label| bits | label_bit(label)),
    )
}

/// Where an entry is, or where a new one belongs: in the page store, leaf `leaf` (0 for a flat
/// list), entry `index` in it, at byte offset `at`; or entry `index` of a node's record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct EntryAt {
    /// The leaf, and in the top two bits the key's direction, which [`set`] keeps beside the
    /// descriptor it writes: a field of its own made every lookup's copies of this larger.
    leaf_and_direction: u16,
    holder: Holder,
    index: usize,
    at: ByteOffset,
}

/// What holds an entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Holder {
    /// A list in the page store.
    Pages,
    /// The node's record.
    Record(NodeId),
}

/// Where [`EntryAt`] keeps the direction: above any leaf's index.
const LEAF_DIRECTION_SHIFT: u32 = 14;
const _: () = assert!(tiered::TOP_ENTRIES < 1 << LEAF_DIRECTION_SHIFT);

impl EntryAt {
    fn new(leaf: u16, index: usize, at: ByteOffset, key: LabelBucketKey) -> Self {
        let [_, _, direction] = key.encode();
        Self {
            leaf_and_direction: leaf | (u16::from(direction) << LEAF_DIRECTION_SHIFT),
            holder: Holder::Pages,
            index,
            at,
        }
    }

    /// Entry `index` of `node`'s record.
    fn inline(node: NodeId, index: usize, key: LabelBucketKey) -> Self {
        Self {
            holder: Holder::Record(node),
            ..Self::new(0, index, ByteOffset::new(0), key)
        }
    }

    /// The node whose record holds the entry, if a record does: publishing it rewrites that
    /// record ([`set_inline`]) rather than the page store ([`set`]).
    pub(crate) const fn in_record(self) -> Option<NodeId> {
        match self.holder {
            Holder::Pages => None,
            Holder::Record(node) => Some(node),
        }
    }

    const fn leaf(self) -> u16 {
        self.leaf_and_direction & ((1 << LEAF_DIRECTION_SHIFT) - 1)
    }

    /// The direction as the entry's last byte holds it.
    fn direction_bits(self) -> u8 {
        let direction = u8::try_from(self.leaf_and_direction >> LEAF_DIRECTION_SHIFT).unwrap_or(0);
        direction << DIRECTION_SHIFT
    }
}

/// The result of looking a key up in a list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lookup {
    /// The bucket exists.
    Present { entry: EntryAt, stored: Stored },
    /// No bucket; a new entry belongs at `gap`.
    Absent { gap: EntryAt },
}

/// As the module's Reference diagram shows, `filter` beside a list in the page store; the record
/// bits are left zero.
pub(crate) fn encode_ref<L: Layout>(
    list: Option<LabelBucketList<L>>,
    filter: FilterOf<L>,
) -> [u8; LABEL_BUCKET_LIST_REF_BYTES] {
    let mut bytes = [0; LABEL_BUCKET_LIST_REF_BYTES];
    let (extent, count) = match list.map(|LabelBucketList(shape)| shape) {
        None => return bytes,
        Some(Shape::Inline(inline)) => return held_entries::<L>(inline).bytes(),
        Some(Shape::Flat { extent, count }) => (extent, count),
        Some(Shape::Tiered { top }) => (top, TIERED),
    };
    let [e0, e1, e2, e3, e4, e5] = extent.encode();
    if let Some(to) = bytes.get_mut(1..=PAGED_REF_BYTES) {
        to.copy_from_slice(&[e0, e1, e2, e3, e4, e5, count]);
    }
    if L::LAYOUT == RecordLayout::Inline
        && let Some(to) = bytes.get_mut(FILTER_AT..FILTER_AT + 4)
    {
        to.copy_from_slice(&filter_bits::<L>(filter).to_le_bytes());
    }
    bytes
}

/// The list a reference in a record of `layout` names, ignoring the record bits. Inlined: every
/// bucket lookup starts here, after the record read, and a graph's `layout` is a constant, so a
/// compact graph's lookups do not test for inline entries.
#[inline]
pub(crate) fn decode_ref<L: Layout>(
    bytes: [u8; LABEL_BUCKET_LIST_REF_BYTES],
) -> Option<LabelBucketList<L>> {
    let (&shape, payload) = bytes.split_first()?;
    let count = shape & INLINE_COUNT_BITS;
    if L::LAYOUT == RecordLayout::Inline && count != 0 {
        let mut held = *bytes.first_chunk::<INLINE_REF_BYTES>()?;
        if let Some(held_shape) = held.first_mut() {
            *held_shape = shape & !RECORD_BITS;
        }
        return entries_of::<L>(InlineRef::new(held))
            .map(|held| LabelBucketList(Shape::Inline(held)));
    }
    let &[e0, e1, e2, e3, e4, e5, count] = payload.first_chunk::<PAGED_REF_BYTES>()?;
    (count != 0).then(|| {
        let extent = Extent::decode([e0, e1, e2, e3, e4, e5]);
        LabelBucketList(match count {
            TIERED => Shape::Tiered { top: extent },
            count => Shape::Flat { extent, count },
        })
    })
}

/// The filter a reference in a record of layout `L` keeps; what it says is only of use beside a
/// list in the page store.
#[inline]
pub(crate) fn decode_filter<L: Layout>(bytes: [u8; LABEL_BUCKET_LIST_REF_BYTES]) -> FilterOf<L> {
    let paged = bytes
        .first()
        .is_some_and(|shape| shape & INLINE_COUNT_BITS == 0)
        && bytes.get(PAGED_REF_BYTES).is_some_and(|&count| count != 0);
    match bytes.get(FILTER_AT..FILTER_AT + 4) {
        Some(&[f0, f1, f2, f3]) if L::LAYOUT == RecordLayout::Inline && paged => {
            filter_of::<L>(u32::from_le_bytes([f0, f1, f2, f3]))
        }
        _ => admit_all::<L>(),
    }
}

/// The list of inline `entries`, in a layout whose records hold them.
fn inline_list<L: Layout>(entries: InlineEntries) -> Option<LabelBucketList<L>> {
    entries_of::<L>(entries.into_ref()).map(|held| LabelBucketList(Shape::Inline(held)))
}

/// The entries an inline list holds.
fn unpack<L: Layout>(entries: EntriesOf<L>) -> InlineEntries {
    InlineEntries::of_ref(held_entries::<L>(entries))
}

/// Finds `node`'s bucket in its `list`: in the record for inline entries, with one read of a
/// flat list, or a top and a leaf read of a tiered one.
pub(crate) fn lookup<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    node: NodeId,
    list: Option<LabelBucketList<L>>,
    key: LabelBucketKey,
) -> Lookup {
    match list.map(|LabelBucketList(shape)| shape) {
        None => Lookup::Absent {
            gap: EntryAt::inline(node, 0, key),
        },
        Some(Shape::Inline(inline)) => unpack::<L>(inline).lookup(node, key),
        Some(Shape::Flat { extent, count }) => {
            search(pages, extent.offset(), usize::from(count), key, 0)
        }
        Some(Shape::Tiered { top }) => tiered::lookup(pages, top, key),
    }
}

impl<L: Layout> LabelBucketList<L> {
    /// A flat list's extent and entry count; a tiered list needs its top and a leaf.
    /// The extent a lookup reads first: a flat list's, or a tiered one's top; none for entries
    /// in the record.
    pub(crate) fn first_extent(self) -> Option<Extent> {
        match self.0 {
            Shape::Flat { extent, .. } | Shape::Tiered { top: extent } => Some(extent),
            Shape::Inline(_) => None,
        }
    }

    pub(crate) fn flat(self) -> Option<(Extent, usize)> {
        match self.0 {
            Shape::Flat { extent, count } => Some((extent, usize::from(count))),
            Shape::Inline(_) | Shape::Tiered { .. } => None,
        }
    }
}

/// Finds a bucket's stored form, without the entry's position: a read that only scans slots
/// does not build an [`EntryAt`] it will discard.
pub(crate) fn lookup_stored<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    list: Option<LabelBucketList<L>>,
    key: LabelBucketKey,
) -> Option<Stored> {
    match list.map(|LabelBucketList(shape)| shape) {
        None => None,
        Some(Shape::Inline(inline)) => InlineEntries::find_in(held_entries::<L>(inline), key),
        Some(Shape::Flat { extent, count }) => {
            search_stored(pages, extent.offset(), usize::from(count), key)
        }
        Some(Shape::Tiered { top }) => match tiered::lookup(pages, top, key) {
            Lookup::Present { stored, .. } => Some(stored),
            Lookup::Absent { .. } => None,
        },
    }
}

/// [`search`], returning only what was found.
fn search_stored<M: Memory>(
    pages: &Pages<'_, M>,
    base: ByteOffset,
    count: usize,
    key: LabelBucketKey,
) -> Option<Stored> {
    pages.with_read(base, count * ENTRY_BYTES, |bytes| {
        find_stored(bytes.as_chunks::<ENTRY_BYTES>().0, key)
    })
}

/// Entries up to which a list is searched in order rather than by halves.
const SCANNED_ENTRIES: usize = 8;

/// The bucket `key` names among sorted `entries`: a short list compared entry by entry on the
/// key's encoded bytes, a longer one searched by rank.
///
/// Inlined into every lookup: out of line, batched degrees and visits cost 2-5 % more
/// (`degree_1024_batched`).
#[expect(clippy::inline_always, reason = "measured: see the doc")]
#[inline(always)]
fn find_stored(entries: &[[u8; ENTRY_BYTES]], key: LabelBucketKey) -> Option<Stored> {
    let entry = if entries.len() <= SCANNED_ENTRIES {
        let label = key.label.get().to_le_bytes();
        let direction = key.direction_bits();
        entries
            .iter()
            .find(|&&[l0, l1, .., last]| [l0, l1] == label && last & LISTED_FREE_BITS == direction)
    } else {
        let want = key.rank();
        let found = entries.binary_search_by(|e| rank_of(e).cmp(&want));
        found.ok().and_then(|index| entries.get(index))
    };
    entry.map(|e| Stored::decode(listed_of(e)))
}

/// [`lookup_stored`] over entries already copied into `bytes`, at `offset`.
///
/// Inlined into the read batch that calls it: left to the codegen units, it kept a stack frame
/// and batched degrees and visits cost 3-5 % more (`degree_1024_batched`).
#[inline]
pub(crate) fn lookup_stored_in(
    bytes: &[u8],
    offset: usize,
    count: usize,
    key: LabelBucketKey,
) -> Option<Stored> {
    let rest = bytes.get(offset..)?;
    let entries = rest.get(..count * ENTRY_BYTES)?;
    find_stored(entries.as_chunks::<ENTRY_BYTES>().0, key)
}

/// Searches the `count` sorted entries at `base`, leaf `leaf` of their list.
fn search<M: Memory>(
    pages: &Pages<'_, M>,
    base: ByteOffset,
    count: usize,
    key: LabelBucketKey,
    leaf: u16,
) -> Lookup {
    let place = |index| EntryAt::new(leaf, index, entry_offset(base, index), key);
    // Entries are compared as encoded, and only the one found is decoded: decoding each key
    // the search probes cost about a seventh of a node visit on the IC (`degree_1024`).
    let want = key.rank();
    pages.with_read(base, count * ENTRY_BYTES, |bytes| {
        let (entries, _) = bytes.as_chunks::<ENTRY_BYTES>();
        let found = entries.binary_search_by(|e| rank_of(e).cmp(&want));
        match found {
            Ok(index) => Lookup::Present {
                entry: place(index),
                stored: entries
                    .get(index)
                    .map_or_else(|| corrupt("list entry"), |e| Stored::decode(listed_of(e))),
            },
            Err(index) => Lookup::Absent { gap: place(index) },
        }
    })
}

/// `node`'s first bucket in key order, from its record, or with one small read (two for a tiered
/// list).
pub(crate) fn first<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    node: NodeId,
    list: LabelBucketList<L>,
) -> (EntryAt, LabelBucketKey, Stored) {
    let (leaf_page, leaf) = match list.0 {
        Shape::Inline(inline) => {
            let (key, descriptor) = unpack::<L>(inline).first();
            return (EntryAt::inline(node, 0, key), key, descriptor);
        }
        Shape::Flat { extent, .. } => (extent.offset(), 0),
        Shape::Tiered { top } => (tiered::first_leaf(pages, top), 0),
    };
    let (key, descriptor) = decode_entry(pages.read_array(leaf_page));
    let entry = EntryAt::new(leaf, 0, leaf_page, key);
    (entry, key, descriptor)
}

/// Whether `adding` more buckets fit. Flat lists always make room by tiering; a tiered list
/// can split a leaf per bucket while its top has entries to spare.
pub(crate) fn has_room<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    list: Option<LabelBucketList<L>>,
    adding: usize,
) -> bool {
    match list.map(|LabelBucketList(shape)| shape) {
        None | Some(Shape::Inline(_) | Shape::Flat { .. }) => true,
        Some(Shape::Tiered { top }) => tiered::has_room(pages, top, adding),
    }
}

/// A listed bucket's stored form, decoded only when asked for: a walk that wants only the keys
/// does not decode descriptors.
#[derive(Clone, Copy)]
pub(crate) struct Listed(Held);

/// What [`Listed`] holds: a listed descriptor's bytes, or a packed bucket already decoded.
#[derive(Clone, Copy)]
enum Held {
    Bytes([u8; LISTED_BYTES]),
    Stored(Stored),
}

impl Listed {
    const fn bytes(bytes: [u8; LISTED_BYTES]) -> Self {
        Self(Held::Bytes(bytes))
    }

    const fn held(stored: Stored) -> Self {
        Self(Held::Stored(stored))
    }

    #[inline]
    pub(crate) fn stored(self) -> Stored {
        match self.0 {
            Held::Bytes(bytes) => Stored::decode(bytes),
            Held::Stored(stored) => stored,
        }
    }
}

/// Every entry of a list, in order, until `f` breaks.
#[inline]
pub(crate) fn for_each<M: Memory, B, L: Layout>(
    pages: &Pages<'_, M>,
    list: Option<LabelBucketList<L>>,
    mut f: impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
) -> Option<B> {
    match list.map(|LabelBucketList(shape)| shape) {
        None => None,
        Some(Shape::Inline(inline)) => unpack::<L>(inline).for_each(&mut f),
        Some(Shape::Flat { extent, count }) => {
            for_each_in(pages, extent.offset(), usize::from(count), &mut f)
        }
        Some(Shape::Tiered { top }) => tiered::for_each(pages, top, &mut f),
    }
}

/// [`for_each`] over `count` entries at `base`.
pub(crate) fn for_each_in<M: Memory, B>(
    pages: &Pages<'_, M>,
    base: ByteOffset,
    count: usize,
    f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
) -> Option<B> {
    pages.with_read(base, count * ENTRY_BYTES, |bytes| {
        for_each_bytes(bytes, 0, count, f)
    })
}

/// [`for_each`] over `count` encoded entries already in `bytes`, starting at `at`.
pub(crate) fn for_each_bytes<B>(
    bytes: &[u8],
    at: usize,
    count: usize,
    f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
) -> Option<B> {
    let entries = bytes.get(at..)?.get(..count * ENTRY_BYTES)?;
    let (entries, _) = entries.as_chunks::<ENTRY_BYTES>();
    for entry in entries {
        if let ControlFlow::Break(value) = f(key_of(entry), Listed::bytes(listed_of(entry))) {
            return Some(value);
        }
    }
    None
}

/// Every entry of a list, in order (test invariant checks).
#[cfg(test)]
pub(crate) fn entries<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    list: Option<LabelBucketList<L>>,
) -> Vec<(LabelBucketKey, Stored)> {
    let mut all = Vec::new();
    for_each(pages, list, |key, listed| {
        all.push((key, listed.stored()));
        ControlFlow::<()>::Continue(())
    });
    all
}

/// One-entry lists for `entries`: inline ones in records of `layout` that hold them, else flat
/// ones whose extents are allocated in one batch.
#[expect(
    clippy::indexing_slicing,
    reason = "entry offsets stay inside the page"
)]
pub(crate) fn one_batch<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    entries: &[(LabelBucketKey, Stored)],
) -> Result<Vec<LabelBucketList<L>>, WriteError> {
    if L::LAYOUT == RecordLayout::Inline {
        return Ok(entries
            .iter()
            .filter_map(|(key, stored)| InlineEntries::one(*key, stored))
            .filter_map(inline_list)
            .collect());
    }
    let class = ByteClass::for_bytes(u32::try_from(ENTRY_BYTES).unwrap_or(u32::MAX))
        .unwrap_or_else(|| corrupt("bucket list entry class"));
    let extents = store.allocate_many(class, u32::try_from(entries.len()).unwrap_or(u32::MAX))?;
    let mut out = Vec::with_capacity(entries.len());
    let mut page: Option<crate::store::page_store::PageId> = None;
    let mut buffer = [0u8; 4096];
    for (&extent, &(key, stored)) in extents.iter().zip(entries) {
        if page != Some(extent.page()) {
            if let Some(previous) = page {
                store.write(previous.offset(), &buffer);
            }
            page = Some(extent.page());
            store.pages().read_into(extent.page().offset(), &mut buffer);
        }
        let within = usize::try_from(extent.offset().get() - extent.page().offset().get())
            .unwrap_or_else(|_| corrupt("bucket list offset"));
        buffer[within..within + ENTRY_BYTES].copy_from_slice(&encode_entry(key, &stored));
        out.push(LabelBucketList(Shape::Flat { extent, count: 1 }));
    }
    if let Some(page) = page {
        store.write(page.offset(), &buffer);
    }
    Ok(out)
}

fn read_entries<M: Memory>(
    pages: &Pages<'_, M>,
    base: ByteOffset,
    count: usize,
) -> Vec<(LabelBucketKey, Stored)> {
    let bytes = pages.read(base, count * ENTRY_BYTES);
    bytes
        .as_chunks::<ENTRY_BYTES>()
        .0
        .iter()
        .map(|&entry| decode_entry(entry))
        .collect()
}

/// Every bucket of a node (test invariant checks).
#[cfg(test)]
pub(crate) fn buckets<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    list: Option<LabelBucketList<L>>,
) -> Vec<(LabelBucketKey, Stored)> {
    entries(pages, list)
}

/// Panics unless the list's shape is within its limits in a record of `layout`: inline entries
/// are ones the record holds and a flat list's are not, a flat list or each leaf holds 1 to
/// [`LEAF_ENTRIES`] entries, and a tiered list has 2 to `TOP_ENTRIES` leaves (test checks).
#[cfg(test)]
pub(crate) fn check_shape<M: Memory, L: Layout>(pages: &Pages<'_, M>, list: LabelBucketList<L>) {
    match list.0 {
        Shape::Inline(inline) => unpack::<L>(inline).check(L::LAYOUT),
        Shape::Flat { extent, count } => {
            assert!(
                (1..=LEAF_ENTRIES).contains(&usize::from(count)),
                "flat count {count}"
            );
            let bytes = pages.read(extent.offset(), usize::from(count) * ENTRY_BYTES);
            assert!(
                !inline::fits(L::LAYOUT, bytes.as_chunks::<ENTRY_BYTES>().0),
                "a flat list of entries a record holds"
            );
        }
        Shape::Tiered { top } => tiered::check_shape(pages, top),
    }
}

/// Every extent a list owns (test invariant checks).
#[cfg(test)]
pub(crate) fn extents<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    list: LabelBucketList<L>,
) -> Vec<Extent> {
    match list.0 {
        Shape::Inline(_) => Vec::new(),
        Shape::Flat { extent, .. } => alloc::vec![extent],
        Shape::Tiered { top } => tiered::extents(pages, top),
    }
}

/// An entry's place in key order, without decoding its key: the label, then the direction bits,
/// whose values follow [`Direction`]'s order (checked by a test).
#[inline]
fn rank_of(entry: &[u8; ENTRY_BYTES]) -> u32 {
    let &[l0, l1, .., last] = entry;
    (u32::from(u16::from_le_bytes([l0, l1])) << 8) | u32::from(last & LISTED_FREE_BITS)
}

#[inline]
fn key_of(entry: &[u8; ENTRY_BYTES]) -> LabelBucketKey {
    let &[l0, l1, .., last] = entry;
    LabelBucketKey::decode([l0, l1, (last & LISTED_FREE_BITS) >> DIRECTION_SHIFT])
}

/// An entry's listed descriptor, its direction bits left in: decoding ignores them.
#[inline]
const fn listed_of(entry: &[u8; ENTRY_BYTES]) -> [u8; LISTED_BYTES] {
    let &[_, _, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9] = entry;
    [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
}

#[inline]
fn decode_entry(entry: [u8; ENTRY_BYTES]) -> (LabelBucketKey, Stored) {
    (key_of(&entry), Stored::decode(listed_of(&entry)))
}

/// The listed descriptor with `direction` bits in its free ones.
#[inline]
fn with_direction(d: &Stored, direction: u8) -> [u8; LISTED_BYTES] {
    let [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9] = d.encode();
    [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9 | direction]
}

/// Laid out by hand, as are the other hot encoders: chaining parts as iterators compiles to
/// slow code on the IC (a 32-byte directory record cost about 1,500 instructions that way).
fn encode_entry(key: LabelBucketKey, d: &Stored) -> [u8; ENTRY_BYTES] {
    let [l0, l1] = key.label.get().to_le_bytes();
    let [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9] = with_direction(d, key.direction_bits());
    [l0, l1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
}

/// Publishes a bucket's new descriptor in place in the page store, keeping the entry's direction.
/// Cannot fail. An entry a record holds is published with [`set_inline`].
pub(crate) fn set<M: Memory>(store: &mut PageStore<M>, entry: EntryAt, d: &Stored) {
    if entry.in_record().is_some() {
        corrupt("an inline entry set in the page store");
    }
    store.write(
        ByteOffset::new(entry.at.get() + 2),
        &with_direction(d, entry.direction_bits()),
    );
}

/// `list`, the inline list that holds `entry`, with the bucket's new descriptor, keeping the
/// entry's direction: the caller writes it to the record.
pub(crate) fn set_inline<L: Layout>(
    list: Option<LabelBucketList<L>>,
    entry: EntryAt,
    d: &Stored,
) -> LabelBucketList<L> {
    let Some(LabelBucketList(Shape::Inline(inline))) = list else {
        corrupt("an inline entry outside an inline list");
    };
    inline_list(unpack::<L>(inline).set(entry.index, d, entry.direction_bits()))
        .unwrap_or_else(|| corrupt("an inline list of a layout without one"))
}

/// Adds a bucket for `key` at `gap` to a list in a record of `layout`. Returns the list's new
/// reference; on error the old list is unchanged. The caller checks [`has_room`] first.
pub(crate) fn add<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    list: Option<LabelBucketList<L>>,
    gap: EntryAt,
    (key, d): (LabelBucketKey, &Stored),
) -> Result<LabelBucketList<L>, WriteError> {
    let new = encode_entry(key, d);
    match list.map(|LabelBucketList(shape)| shape) {
        None => held(&[new]).map_or_else(|| add_flat(store, None, gap.index, key, d), Ok),
        Some(Shape::Inline(inline)) => {
            let all = listable::<_, L>(store, inline)?.with(gap.index, new);
            held(&all).map_or_else(|| flat_of(store, &all), Ok)
        }
        Some(Shape::Flat { extent, count }) if usize::from(count) < LEAF_ENTRIES => {
            add_flat(store, Some((extent, count)), gap.index, key, d)
        }
        Some(Shape::Flat { extent, count }) => {
            let mut all = read_entries(&store.pages(), extent.offset(), usize::from(count));
            all.insert(gap.index.min(all.len()), (key, *d));
            let list = tiered::from_entries(store, &all)?;
            store.release(extent);
            Ok(list)
        }
        Some(Shape::Tiered { top }) => tiered::add(store, top, gap, key, d),
    }
}

/// The entries of an inline list as list entries hold them: a packed bucket's slots moved into a
/// run of their own, as another bucket joins it.
fn listable<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    inline: EntriesOf<L>,
) -> Result<InlineEntries, WriteError> {
    let entries = unpack::<L>(inline);
    let Some(tiny) = entries.packed() else {
        return Ok(entries);
    };
    let run = crate::bucket::slots::moved_out(tiny, store)?;
    Ok(entries.set(0, &Stored::Plain(run), entries.direction_bits(0)))
}

/// The inline list of `all`, when a record of `layout` holds them.
fn held<L: Layout>(all: &[[u8; ENTRY_BYTES]]) -> Option<LabelBucketList<L>> {
    inline::fits(L::LAYOUT, all)
        .then(|| InlineEntries::of(all))
        .flatten()
        .and_then(inline_list)
}

/// A new flat list of `all`: entries that outgrew the record.
fn flat_of<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    all: &[[u8; ENTRY_BYTES]],
) -> Result<LabelBucketList<L>, WriteError> {
    let class = ByteClass::for_bytes(u32::try_from(all.len() * ENTRY_BYTES).unwrap_or(u32::MAX))
        .unwrap_or_else(|| corrupt("list beyond a page"));
    let extent = store.allocate(class)?;
    store.write(extent.offset(), all.as_flattened());
    Ok(flat(
        extent,
        u8::try_from(all.len()).unwrap_or_else(|_| corrupt("flat list count")),
    ))
}

fn add_flat<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    list: Option<(Extent, u8)>,
    index: usize,
    key: LabelBucketKey,
    d: &Stored,
) -> Result<LabelBucketList<L>, WriteError> {
    let count = list.map_or(0, |(_, c)| usize::from(c));
    let new_count = u8::try_from(count + 1).unwrap_or_else(|_| corrupt("flat list count"));
    let bytes = (count + 1) * ENTRY_BYTES;
    if let Some((extent, _)) = list.filter(|(e, _)| bytes <= class_len(*e)) {
        // Room in place: shift the tail up one entry and write the new one.
        shift_in(store, extent.offset(), count, index, (key, d));
        return Ok(flat(extent, new_count));
    }
    let class = ByteClass::for_bytes(u32::try_from(bytes).unwrap_or(u32::MAX))
        .unwrap_or_else(|| corrupt("list beyond a page"));
    let extent = store.allocate(class)?;
    if let Some((old, _)) = list {
        // Copy the old entries around the gap, then write the new one into it.
        let head = index * ENTRY_BYTES;
        store.with_read_mut(old.offset(), count * ENTRY_BYTES, |store, all| {
            let (before, after) = all.split_at(head.min(all.len()));
            store.write(extent.offset(), before);
            store.write(entry_offset(extent.offset(), index + 1), after);
        });
        store.release(old);
    }
    write_entry(store, entry_offset(extent.offset(), index), key, d);
    Ok(flat(extent, new_count))
}

/// Removes `entry` from a list in a record of `layout`. Returns the list's new reference, or
/// `None` when it is now empty (its extents are released). Never fails.
pub(crate) fn remove<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    list: LabelBucketList<L>,
    entry: EntryAt,
) -> Option<LabelBucketList<L>> {
    match list.0 {
        Shape::Inline(inline) => unpack::<L>(inline)
            .without(entry.index)
            .and_then(inline_list),
        Shape::Flat { extent, count } => {
            if count <= 1 {
                store.release(extent);
                return None;
            }
            shift_out(store, extent.offset(), usize::from(count), entry.index);
            Some(settle(store, flat(extent, count - 1)))
        }
        Shape::Tiered { top } => {
            let list = tiered::remove(store, top, entry);
            Some(settle(store, list))
        }
    }
}

/// `list`, its entries moved into the record when a flat list is down to what a record of
/// `layout` holds.
fn settle<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    list: LabelBucketList<L>,
) -> LabelBucketList<L> {
    match list.0 {
        Shape::Flat { extent, count } if usize::from(count) <= INLINE_ENTRIES => {
            let bytes = store
                .pages()
                .read(extent.offset(), usize::from(count) * ENTRY_BYTES);
            let (all, _) = bytes.as_chunks::<ENTRY_BYTES>();
            let Some(inline) = held(all) else {
                return list;
            };
            store.release(extent);
            inline
        }
        Shape::Inline(_) | Shape::Flat { .. } | Shape::Tiered { .. } => list,
    }
}

/// Closes the gap entry `index` leaves among `count` entries at `base`.
fn shift_out<M: Memory>(store: &mut PageStore<M>, base: ByteOffset, count: usize, index: usize) {
    let len = (count - index - 1) * ENTRY_BYTES;
    store.with_read_mut(entry_offset(base, index + 1), len, |store, tail| {
        store.write(entry_offset(base, index), tail);
    });
}

/// Opens a gap at entry `index` among `count` entries at `base` and writes the new entry there.
fn shift_in<M: Memory>(
    store: &mut PageStore<M>,
    base: ByteOffset,
    count: usize,
    index: usize,
    (key, d): (LabelBucketKey, &Stored),
) {
    let len = (count - index) * ENTRY_BYTES;
    store.with_read_mut(entry_offset(base, index), len, |store, tail| {
        store.write(entry_offset(base, index + 1), tail);
    });
    write_entry(store, entry_offset(base, index), key, d);
}

/// Writes one entry at `at`.
fn write_entry<M: Memory>(
    store: &mut PageStore<M>,
    at: ByteOffset,
    key: LabelBucketKey,
    d: &Stored,
) {
    store.write(at, &encode_entry(key, d));
}

const fn flat<L: Layout>(extent: Extent, count: u8) -> LabelBucketList<L> {
    LabelBucketList(Shape::Flat { extent, count })
}

fn class_len(extent: Extent) -> usize {
    usize::try_from(extent.len()).unwrap_or(0)
}

fn entry_offset(base: ByteOffset, index: usize) -> ByteOffset {
    ByteOffset::new(base.get() + u64::try_from(index * ENTRY_BYTES).unwrap_or(u64::MAX))
}

#[cfg(test)]
mod tests;

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    fn any_key() -> LabelBucketKey {
        let direction: u8 = kani::any();
        kani::assume(direction <= DIRECTION_UNDIRECTED);
        let [l0, l1] = kani::any::<u16>().to_le_bytes();
        LabelBucketKey::decode([l0, l1, direction])
    }

    /// Keys rank in the order they compare: a list sorted by rank is sorted by key.
    #[kani::proof]
    fn keys_rank_in_key_order() {
        let (a, b) = (any_key(), any_key());
        assert_eq!(a.rank().cmp(&b.rank()), a.cmp(&b));
    }

    /// An entry holds its key and its listed bytes apart: its rank is its key's, and the
    /// direction bits leave what the listed bytes decode to alone.
    #[kani::proof]
    fn entries_hold_key_and_descriptor_apart() {
        let key = any_key();
        let listed: [u8; LISTED_BYTES] = kani::any();
        kani::assume(crate::bucket::descriptor::listed_kind(&listed) != 2);
        let stored = Stored::decode(listed);
        let entry = encode_entry(key, &stored);
        assert_eq!(key_of(&entry), key);
        assert_eq!(rank_of(&entry), key.rank());
        assert_eq!(Stored::decode(listed_of(&entry)), stored);
    }

    /// Any reference bytes of a known shape in layout `L` decode to a list reference and a
    /// filter that encode back to themselves.
    fn references_round_trip_in<L: Layout>() {
        let bytes: [u8; LABEL_BUCKET_LIST_REF_BYTES] = kani::any();
        kani::assume(known_shape(L::LAYOUT, bytes.first().copied().unwrap_or(0)));
        let list = decode_ref::<L>(bytes);
        let filter = decode_filter::<L>(bytes);
        let again = encode_ref(list, filter);
        assert_eq!(decode_ref::<L>(again), list);
        assert_eq!(decode_filter::<L>(again), filter);
    }

    #[kani::proof]
    fn compact_references_round_trip() {
        references_round_trip_in::<crate::node::layout::Compact>();
    }

    #[kani::proof]
    fn inline_references_round_trip() {
        references_round_trip_in::<crate::node::layout::Inline>();
    }
}
