//! Inline label bucket lists, kept in the node's record of the [`RecordLayout::Inline`] layout
//! (see the parent module's Reference diagram): up to [`INLINE_ENTRIES`] listed entries of one
//! label, or one tiny bucket **packed** with more slots than a listed descriptor holds.
//!
//! A node's only bucket, when tiny, may hold [`PACKED_SLOTS`] slots: the record's room for two
//! listed descriptors takes them. While it holds at most [`TINY_SLOTS`] it stays a listed entry,
//! so that every shape has one encoding; it is packed from its third slot on. A second bucket
//! moves a packed one's slots into a run first (the parent's `add`).

mod mixed;

use super::{
    DIRECTION_SHIFT, ENTRY_BYTES, EntryAt, LISTED_BYTES, LISTED_FREE_BITS, Listed, Lookup, key_of,
    listed_of, with_direction,
};
use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::{
    Descriptor, KIND_TINY, PACKED_BYTES, PACKED_SLOTS, Room, TINY_SLOTS, Tiny, listed_kind,
};
use crate::bucket::stored::Stored;
use crate::id::NodeId;
use crate::node::layout::{INLINE_REF_BYTES, InlineRef, RecordLayout};
use crate::store::corrupt::corrupt;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::ops::ControlFlow;
pub(super) use mixed::holds_mixed;
use mixed::{beside_mixed, label_of, one_label};

/// Buckets whose entries a record of the [`RecordLayout::Inline`] layout holds itself, when they
/// share a label: two, so that a node with one edge label, out and in, reads no list.
pub(crate) const INLINE_ENTRIES: usize = 2;
/// Bytes of the inline entries: their label once, then each listed descriptor.
pub(super) const INLINE_BYTES: usize = 2 + INLINE_ENTRIES * LISTED_BYTES;
/// Where a record's first listed descriptor starts: after the shape byte and the label.
const INLINE_LISTED_AT: usize = 1 + 2;
/// The bits of the reference's first byte that count inline entries; [`PACKED`] for a packed
/// bucket.
pub(super) const INLINE_COUNT_BITS: u8 = 0b0000_0011;
/// The count bits of a packed bucket.
const PACKED: u8 = INLINE_COUNT_BITS;
const _: () = assert!(INLINE_ENTRIES < 3 && PACKED == 3);
/// Where a packed bucket's shape byte keeps its slots in use past [`TINY_SLOTS`] + 1, and its
/// direction (as [`LabelBucketKey::direction_bits`] shifts them down).
const PACKED_LEN_SHIFT: u32 = 2;
const PACKED_DIRECTION_SHIFT: u32 = 4;
/// The lowest count a packed bucket holds: fewer stay listed.
const PACKED_MIN: u8 = 3;
const _: () = assert!(PACKED_MIN == 3 && TINY_SLOTS == 2);
// Its count past the lowest fits two bits; its label and slots fit the reference.
const _: () = assert!(PACKED_SLOTS - TINY_SLOTS - 1 < 4);
const _: () = assert!(1 + 2 + PACKED_BYTES <= INLINE_REF_BYTES);
// `Listed::decode` names each byte of two entries.
const _: () = assert!(INLINE_ENTRIES == 2);

/// What a node's record holds of its buckets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InlineEntries {
    /// One or two listed entries of one label.
    Listed(ListedEntries),
    /// One tiny bucket of more slots than a listed descriptor holds.
    Packed(Packed),
}

/// `count` entries, 1 to [`INLINE_ENTRIES`], sorted by key, held as the record holds them: their
/// label once and each listed descriptor. A lookup compares the label and the direction bits in
/// place; whole entries are put together only for updates and walks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ListedEntries {
    label: [u8; 2],
    listed: [[u8; LISTED_BYTES]; INLINE_ENTRIES],
    count: u8,
}

/// An inline list's entries with one more: on the stack, as an add builds it on every new bucket
/// (a `Vec` was a heap allocation per new bucket).
pub(super) struct Grown {
    entries: [[u8; ENTRY_BYTES]; INLINE_ENTRIES + 1],
    len: usize,
}

impl Grown {
    pub(super) fn entries(&self) -> &[[u8; ENTRY_BYTES]] {
        self.entries.get(..self.len).unwrap_or(&self.entries)
    }
}

/// A node's only bucket, tiny with [`PACKED_MIN`] to [`PACKED_SLOTS`] slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Packed {
    label: [u8; 2],
    /// The key's direction as an entry's last byte holds it.
    direction: u8,
    tiny: Tiny,
}

impl InlineEntries {
    /// The list of `all`, which [`fits`]; `None` when `all` is empty.
    pub(super) fn of(all: &[[u8; ENTRY_BYTES]]) -> Option<Self> {
        ListedEntries::of(all).map(Self::Listed)
    }

    /// The list of one bucket: packed when its slots outgrow a listed descriptor.
    pub(super) fn one(key: LabelBucketKey, stored: &Stored) -> Option<Self> {
        match stored {
            Stored::Plain(Descriptor::Tiny(tiny)) if !tiny.listable() => {
                Some(Self::Packed(Packed {
                    label: key.label.get().to_le_bytes(),
                    direction: key.direction_bits(),
                    tiny: *tiny,
                }))
            }
            Stored::Plain(_) | Stored::Extended(_) | Stored::MixedEntry(_) | Stored::Mixed(..) => {
                Self::of(&[super::encode_entry(key, stored)])
            }
        }
    }

    /// Finds `key`'s entry in `node`'s record.
    pub(super) fn lookup(&self, node: NodeId, key: LabelBucketKey) -> Lookup {
        match self.search(key) {
            Ok(index) => Lookup::Present {
                entry: EntryAt::inline(node, index, key),
                listed: self
                    .listed(index)
                    .unwrap_or_else(|| corrupt("inline entry")),
            },
            Err(index) => Lookup::Absent {
                gap: EntryAt::inline(node, index, key),
            },
        }
    }

    /// Every entry, in order, until `f` breaks.
    pub(super) fn for_each<B>(
        &self,
        f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
    ) -> Option<B> {
        match self {
            Self::Listed(listed) => listed.for_each(f),
            Self::Packed(packed) => match f(packed.key(), Listed::held(packed.stored())) {
                ControlFlow::Break(value) => Some(value),
                ControlFlow::Continue(()) => None,
            },
        }
    }

    /// The first entry in key order.
    pub(super) fn first(&self) -> (LabelBucketKey, Stored) {
        match self {
            Self::Listed(listed) => {
                let Some(entry) = listed.entries().next() else {
                    corrupt("an inline list without entries");
                };
                (
                    key_of(&entry),
                    listed.widened(Stored::decode(listed_of(&entry))),
                )
            }
            Self::Packed(packed) => (packed.key(), packed.stored()),
        }
    }

    /// Where `key`'s entry is (`Ok`) or belongs (`Err`), in key order.
    fn search(&self, key: LabelBucketKey) -> Result<usize, usize> {
        match self {
            Self::Listed(listed) => listed.search(key),
            Self::Packed(packed) => match key.rank().cmp(&packed.key().rank()) {
                Ordering::Less => Err(0),
                Ordering::Equal => Ok(0),
                Ordering::Greater => Err(1),
            },
        }
    }

    /// Entry `index`'s descriptor, as the record holds it.
    fn listed(&self, index: usize) -> Option<Listed> {
        match self {
            Self::Listed(listed) => listed.entry(index),
            Self::Packed(packed) => (index == 0).then(|| Listed::held(packed.stored())),
        }
    }

    /// The stored form of `key`'s bucket, if the list `held` names has it: a read compares the
    /// label in place, which every shape keeps first, and only then tells the shapes apart by
    /// their direction bits. The entries are never put together.
    #[expect(
        clippy::inline_always,
        reason = "with the test for a mixed entry it stopped inlining into a degree's lookup: \
                  a miss cost about 70 instructions more (`degree_absent_label_1024`)"
    )]
    #[inline(always)]
    pub(super) fn find_in(held: InlineRef, key: LabelBucketKey) -> Option<Stored> {
        let bytes = held.bytes();
        let Some((&shape, payload)) = bytes.split_first() else {
            corrupt("inline entries");
        };
        let Some((&label, rest)) = payload.split_first_chunk::<2>() else {
            corrupt("inline entries");
        };
        if label != key.label.get().to_le_bytes() {
            return beside_mixed(shape, rest, key);
        }
        let want = key.direction_bits();
        match shape & INLINE_COUNT_BITS {
            PACKED => {
                let packed = Packed::decode(shape, payload);
                (packed.direction == want).then(|| packed.stored())
            }
            count => rest
                .as_chunks::<LISTED_BYTES>()
                .0
                .iter()
                .take(usize::from(count))
                .find(|[.., last]| last & LISTED_FREE_BITS == want)
                .map(|&listed| Stored::decode(listed))
                .or_else(|| beside_mixed(shape, rest, key)),
        }
    }

    /// The index and listed bytes of `key`'s entry, when the entries `held` names list it, read in
    /// place as [`Self::find_in`] reads them. `None` for a packed bucket and for a lone tiny one,
    /// whose room in the record its bytes do not tell. Apart from [`Self::find_in`]: sharing
    /// its search cost reads 2-9 % on the IC.
    #[inline]
    pub(super) fn find_listed_in(
        held: InlineRef,
        key: LabelBucketKey,
    ) -> Option<(usize, [u8; LISTED_BYTES])> {
        let [shape, l0, l1, rest @ ..] = held.bytes();
        let count = match shape & INLINE_COUNT_BITS {
            PACKED => 0,
            count => usize::from(count),
        };
        let listed = rest.as_chunks::<LISTED_BYTES>().0;
        let want = key.direction_bits();
        let (index, &bytes) = listed
            .iter()
            .take(count)
            .enumerate()
            .find(|(_, [.., last])| last & LISTED_FREE_BITS == want)
            .filter(|_| [l0, l1] == key.label.get().to_le_bytes())?;
        (count > 1 || listed_kind(&bytes) != KIND_TINY).then_some((index, bytes))
    }

    /// A packed bucket's slots, which must move out of the record before another bucket joins.
    pub(super) const fn packed(&self) -> Option<Tiny> {
        match self {
            Self::Listed(_) => None,
            Self::Packed(packed) => Some(packed.tiny),
        }
    }

    /// The entries as a list holds them, with `new` inserted at `index`. A packed bucket's slots
    /// have moved out first ([`Self::packed`]).
    pub(super) fn with(&self, index: usize, new: [u8; ENTRY_BYTES]) -> Grown {
        let Self::Listed(listed) = self else {
            corrupt("a packed bucket beside another");
        };
        let at = index.min(usize::from(listed.count));
        let mut grown = Grown {
            entries: [[0; ENTRY_BYTES]; INLINE_ENTRIES + 1],
            len: usize::from(listed.count) + 1,
        };
        let all = listed
            .entries()
            .take(at)
            .chain(core::iter::once(new))
            .chain(listed.entries().skip(at));
        for (slot, entry) in grown.entries.iter_mut().zip(all) {
            *slot = entry;
        }
        grown
    }

    /// The direction bits of entry `index`, for [`Self::set`] in place.
    pub(super) fn direction_bits(&self, index: usize) -> u8 {
        match self {
            Self::Listed(listed) => listed
                .listed()
                .get(index)
                .map_or(0, |[.., last]| last & LISTED_FREE_BITS),
            Self::Packed(packed) => packed.direction,
        }
    }

    /// The list without entry `index`; `None` when it was the last.
    pub(super) fn without(&self, index: usize) -> Option<Self> {
        match self {
            Self::Listed(listed) => {
                let mut all: Vec<_> = listed.entries().collect();
                if index < all.len() {
                    all.remove(index);
                }
                Self::of(&all)
            }
            Self::Packed(_) => None,
        }
    }

    /// The list with entry `index`'s stored form replaced by `d`, its direction bits
    /// `direction`: packed when it is the only entry and `d` outgrew a listed descriptor.
    pub(super) fn set(self, index: usize, d: &Stored, direction: u8) -> Self {
        let listed = match self {
            Self::Listed(listed) => listed,
            Self::Packed(packed) => ListedEntries {
                label: packed.label,
                listed: [[0; LISTED_BYTES]; INLINE_ENTRIES],
                count: 1,
            },
        };
        match d {
            Stored::Plain(Descriptor::Tiny(tiny)) if !tiny.listable() => {
                if listed.count != 1 || index != 0 {
                    corrupt("a packed bucket beside another");
                }
                Self::Packed(Packed {
                    label: listed.label,
                    direction,
                    tiny: *tiny,
                })
            }
            Stored::Plain(_) | Stored::Extended(_) | Stored::MixedEntry(_) | Stored::Mixed(..) => {
                Self::Listed(listed.set(index, d, direction))
            }
        }
    }

    /// The entries `held` names.
    #[inline]
    pub(super) fn of_ref(held: InlineRef) -> Self {
        let bytes = held.bytes();
        let Some((&shape, payload)) = bytes.split_first() else {
            corrupt("inline entries");
        };
        Self::decode(shape, payload)
    }

    /// The reference bytes that name these entries.
    pub(super) fn into_ref(self) -> InlineRef {
        let mut bytes = [0; INLINE_REF_BYTES];
        if let Some((shape, payload)) = bytes.split_first_mut() {
            self.encode(shape, payload);
        }
        InlineRef::new(bytes)
    }

    /// Writes the reference's shape byte and the label and descriptors or slots after it.
    pub(super) fn encode(&self, shape: &mut u8, payload: &mut [u8]) {
        match self {
            Self::Listed(listed) => listed.encode(shape, payload),
            Self::Packed(packed) => packed.encode(shape, payload),
        }
    }

    /// The list a reference holds, `shape` its shape byte without the record bits (whose count
    /// is non-zero): the bytes as they are, decoded only when an entry is asked for.
    #[inline]
    pub(super) fn decode(shape: u8, payload: &[u8]) -> Self {
        match shape & INLINE_COUNT_BITS {
            PACKED => Self::Packed(Packed::decode(shape, payload)),
            count => Self::Listed(ListedEntries::decode(count, payload)),
        }
    }

    /// Panics unless a record of `layout` holds these entries and the rest are zeros (test
    /// checks).
    #[cfg(test)]
    pub(super) fn check(&self, layout: RecordLayout) {
        assert_eq!(
            layout,
            RecordLayout::Inline,
            "inline entries in a compact record"
        );
        match self {
            Self::Listed(listed) => listed.check(layout),
            Self::Packed(packed) => assert!(
                !packed.tiny.listable(),
                "a packed bucket a listed descriptor holds"
            ),
        }
    }
}

/// Calls `f` with each of `listed`, entries of `label`, until it breaks.
#[inline]
fn each_listed<B>(
    [l0, l1]: [u8; 2],
    listed: &[[u8; LISTED_BYTES]],
    f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
) -> Option<B> {
    for &listed in listed {
        let [.., last] = listed;
        let key = LabelBucketKey::decode([l0, l1, (last & LISTED_FREE_BITS) >> DIRECTION_SHIFT]);
        if let ControlFlow::Break(value) = f(key, Listed::bytes(listed)) {
            return Some(value);
        }
    }
    None
}

impl ListedEntries {
    fn of(all: &[[u8; ENTRY_BYTES]]) -> Option<Self> {
        let [l0, l1] = label_of(all)?;
        let mut listed = [[0; LISTED_BYTES]; INLINE_ENTRIES];
        for (to, from) in listed.iter_mut().zip(all) {
            *to = listed_of(from);
        }
        let count = u8::try_from(all.len().min(INLINE_ENTRIES)).unwrap_or(0);
        Some(Self {
            label: [l0, l1],
            listed,
            count,
        })
    }

    /// The listed descriptors in use.
    fn listed(&self) -> &[[u8; LISTED_BYTES]] {
        self.listed.get(..usize::from(self.count)).unwrap_or(&[])
    }

    /// `stored`, with the room a lone tiny bucket has in the record: it may grow packed.
    #[inline]
    fn widened(&self, stored: Stored) -> Stored {
        match stored {
            Stored::Plain(Descriptor::Tiny(tiny)) if self.count == 1 => {
                Stored::Plain(Descriptor::Tiny(tiny.in_room(Room::Packed)))
            }
            Stored::Plain(_) | Stored::Extended(_) | Stored::MixedEntry(_) | Stored::Mixed(..) => {
                stored
            }
        }
    }

    /// Every entry, in order, until `f` breaks: the entries of a record without a mixed entry.
    fn for_each<B>(
        &self,
        f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
    ) -> Option<B> {
        each_listed(self.label, self.listed(), f)
    }

    /// Where `key`'s entry is, or where it belongs: before a mixed entry, which sorts last.
    fn search(&self, key: LabelBucketKey) -> Result<usize, usize> {
        let label = key.label.get();
        let held = u16::from_le_bytes(self.label);
        let keys = self.unmixed();
        if label != held {
            return Err(if label < held { 0 } else { keys.len() });
        }
        let want = key.direction_bits();
        for (i, [.., last]) in keys.iter().enumerate() {
            match (last & LISTED_FREE_BITS).cmp(&want) {
                Ordering::Less => {}
                Ordering::Equal => return Ok(i),
                Ordering::Greater => return Err(i),
            }
        }
        Err(keys.len())
    }

    /// Entry `index`'s descriptor: the bytes, which decode with the room a lone tiny bucket
    /// has in the record (it may grow packed).
    fn entry(&self, index: usize) -> Option<Listed> {
        let &bytes = self.listed().get(index)?;
        // A lone tiny bucket decodes with the room it has in the record: it may grow packed.
        Some(if self.count == 1 && listed_kind(&bytes) == KIND_TINY {
            Listed::held(self.widened(Stored::decode(bytes)))
        } else {
            Listed::bytes(bytes)
        })
    }

    fn set(mut self, index: usize, d: &Stored, direction: u8) -> Self {
        let count = usize::from(self.count);
        match self.listed.get_mut(index).filter(|_| index < count) {
            Some(listed) => *listed = with_direction(d, direction),
            None => corrupt("an inline entry past the count"),
        }
        self
    }

    fn encode(&self, shape: &mut u8, payload: &mut [u8]) {
        *shape = self.count;
        let Some((label, listed)) = payload.split_first_chunk_mut::<2>() else {
            return;
        };
        *label = self.label;
        let (listed, _) = listed.as_chunks_mut::<LISTED_BYTES>();
        for (to, from) in listed.iter_mut().zip(&self.listed) {
            *to = *from;
        }
    }

    #[inline]
    fn decode(count: u8, payload: &[u8]) -> Self {
        if usize::from(count) > INLINE_ENTRIES {
            corrupt("inline entry count");
        }
        let Some(
            &[
                l0,
                l1,
                a0,
                a1,
                a2,
                a3,
                a4,
                a5,
                a6,
                a7,
                a8,
                a9,
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
                b8,
                b9,
            ],
        ) = payload.first_chunk::<INLINE_BYTES>()
        else {
            corrupt("inline entries");
        };
        Self {
            label: [l0, l1],
            listed: [
                [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9],
                [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9],
            ],
            count,
        }
    }

    #[cfg(test)]
    fn check(&self, layout: RecordLayout) {
        assert!(self.count != 0, "an empty inline list");
        let all: Vec<_> = self.entries().collect();
        assert!(
            fits(layout, &all),
            "inline entries a record of {layout:?} holds"
        );
        assert!(
            self.listed
                .iter()
                .skip(usize::from(self.count))
                .all(|l| *l == [0; LISTED_BYTES]),
            "inline entries past the count are zeros"
        );
    }
}

impl Packed {
    fn key(&self) -> LabelBucketKey {
        let [l0, l1] = self.label;
        key_of(&[l0, l1, 0, 0, 0, 0, 0, 0, 0, 0, 0, self.direction])
    }

    fn stored(&self) -> Stored {
        Stored::Plain(Descriptor::Tiny(self.tiny))
    }

    /// As the parent module's Reference diagram shows.
    fn encode(&self, shape: &mut u8, payload: &mut [u8]) {
        let past = self.tiny.len().saturating_sub(PACKED_MIN);
        *shape = PACKED
            | (past << PACKED_LEN_SHIFT)
            | ((self.direction >> DIRECTION_SHIFT) << PACKED_DIRECTION_SHIFT);
        let Some((label, rest)) = payload.split_first_chunk_mut::<2>() else {
            return;
        };
        *label = self.label;
        if let Some(slots) = rest.first_chunk_mut::<PACKED_BYTES>() {
            *slots = self.tiny.encode_packed();
        }
    }

    #[inline]
    fn decode(shape: u8, payload: &[u8]) -> Self {
        let Some((&label, rest)) = payload.split_first_chunk::<2>() else {
            corrupt("a packed bucket");
        };
        let Some(slots) = rest.first_chunk::<PACKED_BYTES>() else {
            corrupt("a packed bucket");
        };
        let past = (shape >> PACKED_LEN_SHIFT) & 0b11;
        let direction = (shape >> PACKED_DIRECTION_SHIFT) & 0b11;
        Self {
            label,
            direction: direction << DIRECTION_SHIFT,
            tiny: Tiny::decode_packed(PACKED_MIN + past, slots),
        }
    }
}

/// Where in a record whose first byte is `shape` its listed entry `index` lies, when the record
/// lists that many entries; `None` for a packed bucket or a shorter list.
pub(super) fn listed_at(shape: u8, index: usize) -> Option<usize> {
    match shape & INLINE_COUNT_BITS {
        PACKED => None,
        count => (index < usize::from(count)).then_some(listed_at_index(index)),
    }
}

/// Where a record that lists entry `index` keeps it.
pub(super) const fn listed_at_index(index: usize) -> usize {
    INLINE_LISTED_AT + index * LISTED_BYTES
}

/// Whether a record of `layout` can hold `all` itself as listed entries: at most
/// [`INLINE_ENTRIES`] entries, of one label.
pub(super) fn fits(layout: RecordLayout, all: &[[u8; ENTRY_BYTES]]) -> bool {
    layout == RecordLayout::Inline && all.len() <= INLINE_ENTRIES && one_label(all)
}

/// Whether a reference's shape byte names a shape in a record of `layout`: no inline entries in
/// a compact record; in an inline one no more than it holds, and a packed bucket's count and
/// direction in range.
#[cfg(kani)]
pub(crate) fn known_shape(layout: RecordLayout, shape: u8) -> bool {
    let count = shape & INLINE_COUNT_BITS;
    match layout {
        RecordLayout::Compact => count == 0,
        RecordLayout::Inline if count == PACKED => {
            let past = (shape >> PACKED_LEN_SHIFT) & 0b11;
            let direction = (shape >> PACKED_DIRECTION_SHIFT) & 0b11;
            usize::from(PACKED_MIN + past) <= PACKED_SLOTS
                && direction <= super::DIRECTION_UNDIRECTED
        }
        RecordLayout::Inline => usize::from(count) <= INLINE_ENTRIES,
    }
}
