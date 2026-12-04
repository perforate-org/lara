//! Inline label bucket lists: up to [`INLINE_ENTRIES`] entries of one label, kept in the node's
//! record of the [`RecordLayout::Inline`] layout (see the parent module's Reference diagram).

use super::{
    ENTRY_BYTES, EntryAt, LISTED_BYTES, LISTED_FREE_BITS, Listed, Lookup, key_of, listed_of,
    with_direction,
};
use crate::bucket::LabelBucketKey;
use crate::bucket::stored::Stored;
use crate::id::NodeId;
use crate::node::layout::{INLINE_REF_BYTES, InlineRef, RecordLayout};
use crate::store::corrupt::corrupt;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::ops::ControlFlow;

/// Buckets whose entries a record of the [`RecordLayout::Inline`] layout holds itself, when they
/// share a label: two, so that a node with one edge label, out and in, reads no list.
pub(crate) const INLINE_ENTRIES: usize = 2;
/// Bytes of the inline entries: their label once, then each listed descriptor.
pub(super) const INLINE_BYTES: usize = 2 + INLINE_ENTRIES * LISTED_BYTES;
/// The bits of the reference's first byte that count inline entries.
pub(super) const INLINE_COUNT_BITS: u8 = 0b0000_0011;
const _: () = assert!(INLINE_ENTRIES < 1 << INLINE_COUNT_BITS.count_ones());
// `Inline::decode` names each byte of two entries.
const _: () = assert!(INLINE_ENTRIES == 2);

/// `count` entries in a node's record, 1 to [`INLINE_ENTRIES`], sorted by key, held as the
/// record holds them: their label once and each listed descriptor. A lookup compares the label
/// and the direction bits in place; whole entries are put together only for updates and walks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct InlineEntries {
    label: [u8; 2],
    listed: [[u8; LISTED_BYTES]; INLINE_ENTRIES],
    count: u8,
}

impl InlineEntries {
    /// The list of `all`, which [`fits`]; `None` when `all` is empty.
    pub(super) fn of(all: &[[u8; ENTRY_BYTES]]) -> Option<Self> {
        let &[l0, l1, ..] = all.first()?;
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

    /// The entries in use, put together.
    pub(super) fn entries(&self) -> impl Iterator<Item = [u8; ENTRY_BYTES]> + '_ {
        let [l0, l1] = self.label;
        self.listed()
            .iter()
            .map(move |&[s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]| {
                [l0, l1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
            })
    }

    /// Finds `key`'s entry in `node`'s record.
    pub(super) fn lookup(&self, node: NodeId, key: LabelBucketKey) -> Lookup {
        match self.search(key) {
            Ok(index) => Lookup::Present {
                entry: EntryAt::inline(node, index, key),
                stored: self
                    .stored(index)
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
        for entry in self.entries() {
            if let ControlFlow::Break(value) = f(key_of(&entry), Listed(listed_of(&entry))) {
                return Some(value);
            }
        }
        None
    }

    /// Where `key`'s entry is (`Ok`) or belongs (`Err`), in key order.
    fn search(&self, key: LabelBucketKey) -> Result<usize, usize> {
        let label = key.label.get();
        let held = u16::from_le_bytes(self.label);
        if label != held {
            return Err(if label < held { 0 } else { self.listed().len() });
        }
        let want = key.direction_bits();
        for (i, [.., last]) in self.listed().iter().enumerate() {
            match (last & LISTED_FREE_BITS).cmp(&want) {
                Ordering::Less => {}
                Ordering::Equal => return Ok(i),
                Ordering::Greater => return Err(i),
            }
        }
        Err(self.listed().len())
    }

    /// Entry `index`'s stored form.
    fn stored(&self, index: usize) -> Option<Stored> {
        self.listed()
            .get(index)
            .map(|&listed| Stored::decode(listed))
    }

    /// The stored form of `key`'s bucket, if the list has it: a read compares the label, then
    /// each entry's direction bits.
    #[inline]
    pub(super) fn find(&self, key: LabelBucketKey) -> Option<Stored> {
        if key.label.get().to_le_bytes() != self.label {
            return None;
        }
        let want = key.direction_bits();
        self.listed()
            .iter()
            .find(|[.., last]| last & LISTED_FREE_BITS == want)
            .map(|&listed| Stored::decode(listed))
    }

    /// The entries in use, with `new` inserted at `index`.
    pub(super) fn with(&self, index: usize, new: [u8; ENTRY_BYTES]) -> Vec<[u8; ENTRY_BYTES]> {
        let mut all: Vec<_> = self.entries().collect();
        all.insert(index.min(all.len()), new);
        all
    }

    /// The list without entry `index`; `None` when it was the last.
    pub(super) fn without(&self, index: usize) -> Option<Self> {
        let mut all: Vec<_> = self.entries().collect();
        if index < all.len() {
            all.remove(index);
        }
        Self::of(&all)
    }

    /// The list with entry `index`'s descriptor replaced by `d`, its direction bits `direction`.
    pub(super) fn set(mut self, index: usize, d: &Stored, direction: u8) -> Self {
        let count = usize::from(self.count);
        match self.listed.get_mut(index).filter(|_| index < count) {
            Some(listed) => *listed = with_direction(d, direction),
            None => corrupt("an inline entry past the count"),
        }
        self
    }

    /// The entries `held` names.
    #[inline]
    pub(super) fn of_ref(held: InlineRef) -> Self {
        let bytes = held.bytes();
        let Some((&count, payload)) = bytes.split_first() else {
            corrupt("inline entries");
        };
        Self::decode(count & INLINE_COUNT_BITS, payload)
    }

    /// The reference bytes that name these entries.
    pub(super) fn into_ref(self) -> InlineRef {
        let mut bytes = [0; INLINE_REF_BYTES];
        if let Some((shape, payload)) = bytes.split_first_mut() {
            self.encode(shape, payload);
        }
        InlineRef::new(bytes)
    }

    /// Writes the reference's shape byte and the label and descriptors after it.
    pub(super) fn encode(&self, shape: &mut u8, payload: &mut [u8]) {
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

    /// The list a reference holds, `count` (non-zero) its shape byte's inline count: the bytes
    /// as they are, decoded only when an entry is asked for.
    #[inline]
    pub(super) fn decode(count: u8, payload: &[u8]) -> Self {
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

    /// Panics unless a record of `layout` holds these entries and the rest are zeros (test
    /// checks).
    #[cfg(test)]
    pub(super) fn check(&self, layout: RecordLayout) {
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

/// Whether a record of `layout` can hold `all` itself: at most [`INLINE_ENTRIES`] entries, of one
/// label.
pub(super) fn fits(layout: RecordLayout, all: &[[u8; ENTRY_BYTES]]) -> bool {
    layout == RecordLayout::Inline
        && all.len() <= INLINE_ENTRIES
        && all
            .windows(2)
            .all(|w| matches!(w, [[a0, a1, ..], [b0, b1, ..]] if [a0, a1] == [b0, b1]))
}

/// Whether a reference's shape byte names a shape in a record of `layout`: no inline entries in
/// a compact record, and in an inline one no more than it holds.
#[cfg(kani)]
pub(crate) fn known_shape(layout: RecordLayout, shape: u8) -> bool {
    let count = usize::from(shape & INLINE_COUNT_BITS);
    match layout {
        RecordLayout::Compact => count == 0,
        RecordLayout::Inline => count <= INLINE_ENTRIES,
    }
}
