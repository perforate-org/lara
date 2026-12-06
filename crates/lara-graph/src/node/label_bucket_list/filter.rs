//! The key map a record of the [`RecordLayout::Inline`] layout keeps beside a list in the page
//! store (see the parent module's Reference diagram): a bit a label (its id modulo 32) and
//! direction, set for every key the list holds, so that a lookup of a key whose bit is clear
//! reads no list. While every label the list holds is below 32 and none has left it unmapped, the
//! map is exact: its bits are the list's keys, in the list's order, so that the bits below a
//! key's count its entry's place in a flat list, and a lookup reads that entry alone.

use super::{
    ENTRY_BYTES, INLINE_COUNT_BITS, LABEL_BUCKET_LIST_REF_BYTES, LabelBucketList, PAGED_REF_BYTES,
    Shape, decode_ref, entry_offset, listed_of, lookup_stored, rank_of, unpack,
};
use crate::bucket::LabelBucketKey;
use crate::bucket::stored::Stored;
use crate::node::layout::{FilterOf, Layout, RecordLayout, filter_bits, filter_of};
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::{Extent, Pages};
use crate::store::units::ByteOffset;
use core::ops::ControlFlow;

/// Where a reference to a list in the page store keeps its key map (`layout`'s `LabelFilter`):
/// after the extent and the count, in a record of the [`RecordLayout::Inline`] layout.
const MAP_AT: usize = 1 + PAGED_REF_BYTES;
/// Bytes of an encoded map: a word of label bits for each direction, then the [`COVERING`] byte.
const MAP_BYTES: usize = 13;
const _: () = assert!(MAP_AT + MAP_BYTES <= LABEL_BUCKET_LIST_REF_BYTES);
/// Labels a map tells apart: a label's bit is its id modulo this, in its direction's word.
const MAPPED_LABELS: u32 = u32::BITS;
/// Where a map keeps whether it only covers its list's keys: a label of 32 or more joined it, or
/// a key left it while it was. Its bits then may admit keys the list lacks, and say nothing of
/// where an entry is. Words of 32-bit bits, not one wide integer: 128-bit shifts and counts cost
/// the IC's lookups a fifth more.
const COVERING: usize = 3;
/// Its value in a covering map, which any but 0 means; 0 in an exact one.
const COVERS: u32 = 1;

/// A map's words: one of label bits a direction, in key order, then [`COVERING`].
type Words = [u32; 4];

/// A key's direction's word, and its label's bit in it.
#[inline]
fn key_bit(key: LabelBucketKey) -> (usize, u32) {
    let [.., direction] = key.encode();
    (
        usize::from(direction),
        1 << (u32::from(key.label.get()) % MAPPED_LABELS),
    )
}

/// `words` with `key`'s bit set, and covering for a label the map cannot tell apart from another.
fn with_key(mut words: Words, key: LabelBucketKey) -> Words {
    let (direction, bit) = key_bit(key);
    if let Some(word) = words.get_mut(direction) {
        *word |= bit;
    }
    if u32::from(key.label.get()) >= MAPPED_LABELS
        && let Some(covering) = words.get_mut(COVERING)
    {
        *covering = COVERS;
    }
    words
}

/// The map that admits every key: a record's until its list moves to the page store.
pub(crate) fn admit_all<L: Layout>() -> FilterOf<L> {
    filter_of::<L>([u32::MAX, u32::MAX, u32::MAX, COVERS])
}

/// Where a lookup of one key reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Probe<L: Layout> {
    /// The node's list, searched.
    List(LabelBucketList<L>),
    /// The key's entry in a flat list, which an exact map places.
    Entry(ByteOffset),
}

impl<L: Layout> Probe<L> {
    /// Where the lookup reads first.
    #[inline]
    pub(crate) fn first_offset(self) -> Option<ByteOffset> {
        match self {
            Self::List(list) => list.first_extent().map(Extent::offset),
            Self::Entry(at) => Some(at),
        }
    }
}

/// Where a lookup of `key` in `list`, whose record's map is `filter`, reads: nothing when `list`
/// is in the page store and the map rules the key out, its entry alone when the map is exact
/// and the list flat. A layout without a map folds the tests away.
#[inline]
fn probe<L: Layout>(
    list: Option<LabelBucketList<L>>,
    filter: FilterOf<L>,
    key: LabelBucketKey,
) -> Option<Probe<L>> {
    let list = list?;
    if L::LAYOUT != RecordLayout::Inline {
        return Some(Probe::List(list));
    }
    let LabelBucketList(shape) = list;
    let [out, inc, und, covering] = filter_bits::<L>(filter);
    let (direction, bit) = key_bit(key);
    let word = match direction {
        0 => out,
        1 => inc,
        _ => und,
    };
    let exact = covering == 0;
    match shape {
        // An exact map's list holds no label it cannot tell apart.
        Shape::Flat { .. } | Shape::Tiered { .. }
            if word & bit == 0 || (exact && u32::from(key.label.get()) >= MAPPED_LABELS) =>
        {
            None
        }
        Shape::Flat { extent, .. } if exact => {
            // Entries before the key's: every key of a lower label, then its label's keys of a
            // lower direction.
            let below = bit - 1;
            let has = |word: u32| u32::from(word & bit != 0);
            let before = match direction {
                0 => 0,
                1 => has(out),
                _ => has(out) + has(inc),
            };
            let rank = (out & below).count_ones()
                + (inc & below).count_ones()
                + (und & below).count_ones()
                + before;
            let index = usize::try_from(rank).unwrap_or(usize::MAX);
            Some(Probe::Entry(entry_offset(extent.offset(), index)))
        }
        Shape::Inline(_) | Shape::Flat { .. } | Shape::Tiered { .. } => Some(Probe::List(list)),
    }
}

/// [`probe`] from a record's reference `bytes`, without the rest of the record: the map is
/// decoded only beside a list in the page store, so that a read of entries in the record pays
/// nothing for it.
#[inline]
pub(crate) fn probe_ref<L: Layout>(
    bytes: [u8; LABEL_BUCKET_LIST_REF_BYTES],
    key: LabelBucketKey,
) -> Option<Probe<L>> {
    let list = decode_ref::<L>(bytes)?;
    match list.0 {
        Shape::Flat { .. } | Shape::Tiered { .. } if L::LAYOUT == RecordLayout::Inline => {
            probe(Some(list), decode_filter::<L>(bytes), key)
        }
        Shape::Inline(_) | Shape::Flat { .. } | Shape::Tiered { .. } => Some(Probe::List(list)),
    }
}

/// [`lookup_stored`] where `probe` says to read. Always inlined, as the lookup it wraps: a call
/// cost a bucket read about 60 instructions on the IC (`contains_edge_small_1024`).
#[expect(clippy::inline_always, reason = "measured: see the doc")]
#[inline(always)]
pub(crate) fn probe_stored<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    probe: Option<Probe<L>>,
    key: LabelBucketKey,
) -> Option<Stored> {
    match probe? {
        Probe::List(list) => lookup_stored(pages, Some(list), key),
        Probe::Entry(at) => Some(entry_stored(pages.read_array(at), key)),
    }
}

/// The bucket `entry`, which an exact map placed `key` at, stands for.
#[inline]
pub(crate) fn entry_stored(entry: [u8; ENTRY_BYTES], key: LabelBucketKey) -> Stored {
    if rank_of(&entry) != key.rank() {
        corrupt("a key map's entry");
    }
    Stored::decode(listed_of(&entry))
}

/// How a record's list changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Change {
    /// A bucket of this key joined it.
    Added(LabelBucketKey),
    /// The bucket of this key left it.
    Removed(LabelBucketKey),
    /// Its keys are as they were.
    Kept,
}

/// The map of a record whose list was `old`, mapped by `filter`, now that it is `new` after
/// `change`: every key the old list held, an inline list's from its entries, with the change;
/// and the map that admits every key when `new` is no list in the page store. A key that leaves
/// a covering map keeps its bit: another may share it, and a stale bit costs only a read.
pub(crate) fn filter_after<L: Layout>(
    (old, new): (Option<LabelBucketList<L>>, Option<LabelBucketList<L>>),
    filter: FilterOf<L>,
    change: Change,
) -> FilterOf<L> {
    if new.is_none_or(|list| list.first_extent().is_none()) {
        return admit_all::<L>();
    }
    let held = match old.map(|LabelBucketList(shape)| shape) {
        None => [0; 4],
        Some(Shape::Inline(inline)) => {
            let mut words = [0; 4];
            unpack::<L>(inline).for_each(&mut |key, _| {
                words = with_key(words, key);
                ControlFlow::<()>::Continue(())
            });
            words
        }
        Some(Shape::Flat { .. } | Shape::Tiered { .. }) => filter_bits::<L>(filter),
    };
    filter_of::<L>(match change {
        Change::Added(key) => with_key(held, key),
        Change::Removed(key) if held.get(COVERING) == Some(&0) => {
            let (direction, bit) = key_bit(key);
            let mut words = held;
            if let Some(word) = words.get_mut(direction) {
                *word &= !bit;
            }
            words
        }
        Change::Removed(_) | Change::Kept => held,
    })
}

/// The map of a new list of `keys`.
pub(crate) fn filter_of_keys<L: Layout>(
    keys: impl IntoIterator<Item = LabelBucketKey>,
) -> FilterOf<L> {
    filter_of::<L>(keys.into_iter().fold([0; 4], with_key))
}

/// The map a reference in a record of layout `L` keeps; what it says is only of use beside a
/// list in the page store. Read a word at a time: taken apart byte by byte, it cost a read of a
/// record a tenth more on the IC (`has_edges_1024`).
#[inline]
pub(crate) fn decode_filter<L: Layout>(bytes: [u8; LABEL_BUCKET_LIST_REF_BYTES]) -> FilterOf<L> {
    let paged = bytes
        .first()
        .is_some_and(|shape| shape & INLINE_COUNT_BITS == 0)
        && bytes.get(PAGED_REF_BYTES).is_some_and(|&count| count != 0);
    if L::LAYOUT != RecordLayout::Inline || !paged {
        return admit_all::<L>();
    }
    let word = |at: usize| {
        bytes
            .get(MAP_AT + at * 4..)
            .and_then(<[u8]>::first_chunk::<4>)
            .map_or(0, |&word| u32::from_le_bytes(word))
    };
    let covering = bytes.get(MAP_AT + COVERING * 4).copied().unwrap_or(0);
    filter_of::<L>([word(0), word(1), word(2), u32::from(covering)])
}

/// Writes `filter` into a reference's `bytes` to a list in the page store, in a layout that keeps
/// one.
pub(super) fn encode<L: Layout>(
    filter: FilterOf<L>,
    bytes: &mut [u8; LABEL_BUCKET_LIST_REF_BYTES],
) {
    let [out, inc, und, covering] = filter_bits::<L>(filter);
    if L::LAYOUT == RecordLayout::Inline
        && let Some(to) = bytes.get_mut(MAP_AT..MAP_AT + MAP_BYTES)
    {
        let [o0, o1, o2, o3] = out.to_le_bytes();
        let [i0, i1, i2, i3] = inc.to_le_bytes();
        let [u0, u1, u2, u3] = und.to_le_bytes();
        let covering = u8::try_from(covering).unwrap_or(u8::MAX);
        to.copy_from_slice(&[o0, o1, o2, o3, i0, i1, i2, i3, u0, u1, u2, u3, covering]);
    }
}

/// Whether `filter`, a list's map, is exact and so holds its `count` entries (test checks).
#[cfg(test)]
pub(crate) fn check<L: Layout>(filter: FilterOf<L>, count: usize) {
    let [out, inc, und, covering] = filter_bits::<L>(filter);
    if L::LAYOUT == RecordLayout::Inline && covering == 0 {
        assert_eq!(
            usize::try_from(out.count_ones() + inc.count_ones() + und.count_ones()).unwrap(),
            count,
            "an exact map of a list of {count} entries"
        );
    }
}
