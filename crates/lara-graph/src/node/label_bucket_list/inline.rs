//! Inline label bucket lists: up to [`INLINE_ENTRIES`] entries of one label, kept in the node's
//! record of the [`RecordLayout::Inline`] layout (see the parent module's Reference diagram).

use super::{ENTRY_BYTES, LISTED_BYTES, listed_of, with_direction};
use crate::bucket::stored::Stored;
use crate::node::layout::RecordLayout;
use crate::store::corrupt::corrupt;
use alloc::vec::Vec;

/// Buckets whose entries a record of the [`RecordLayout::Inline`] layout holds itself, when they
/// share a label: two, so that a node with one edge label, out and in, reads no list.
pub(crate) const INLINE_ENTRIES: usize = 2;
/// Bytes of the inline entries: their label once, then each listed descriptor.
pub(super) const INLINE_BYTES: usize = 2 + INLINE_ENTRIES * LISTED_BYTES;
/// The bits of the reference's first byte that count inline entries.
pub(super) const INLINE_COUNT_BITS: u8 = 0b0000_0011;
const _: () = assert!(INLINE_ENTRIES < 1 << INLINE_COUNT_BITS.count_ones());

/// `count` entries in a node's record, 1 to [`INLINE_ENTRIES`], sorted by key; the rest zeros.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Inline {
    entries: [[u8; ENTRY_BYTES]; INLINE_ENTRIES],
    count: u8,
}

impl Inline {
    /// The list of `all`, which [`fits`]; `None` when `all` is empty.
    pub(super) fn of(all: &[[u8; ENTRY_BYTES]]) -> Option<Self> {
        let mut entries = [[0; ENTRY_BYTES]; INLINE_ENTRIES];
        for (to, from) in entries.iter_mut().zip(all) {
            *to = *from;
        }
        let count = u8::try_from(all.len().min(INLINE_ENTRIES)).unwrap_or(0);
        (count != 0).then_some(Self { entries, count })
    }

    /// The entries in use.
    pub(super) fn entries(&self) -> &[[u8; ENTRY_BYTES]] {
        self.entries.get(..usize::from(self.count)).unwrap_or(&[])
    }

    /// The entries in use, with `new` inserted at `index`.
    pub(super) fn with(&self, index: usize, new: [u8; ENTRY_BYTES]) -> Vec<[u8; ENTRY_BYTES]> {
        let mut all = self.entries().to_vec();
        all.insert(index.min(all.len()), new);
        all
    }

    /// The list without entry `index`; `None` when it was the last.
    pub(super) fn without(&self, index: usize) -> Option<Self> {
        let mut all = self.entries().to_vec();
        if index < all.len() {
            all.remove(index);
        }
        Self::of(&all)
    }

    /// The list with entry `index`'s descriptor replaced by `d`, its direction bits `direction`.
    pub(super) fn set(mut self, index: usize, d: &Stored, direction: u8) -> Self {
        let Some(&[l0, l1, ..]) = self.entries().get(index) else {
            corrupt("an inline entry past the count");
        };
        let [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9] = with_direction(d, direction);
        if let Some(e) = self.entries.get_mut(index) {
            *e = [l0, l1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9];
        }
        self
    }

    /// Writes the reference's shape byte and the label and descriptors after it.
    pub(super) fn encode(&self, shape: &mut u8, payload: &mut [u8]) {
        *shape = self.count;
        let [[l0, l1, ..], ..] = self.entries;
        let Some((label, listed)) = payload.split_first_chunk_mut::<2>() else {
            return;
        };
        *label = [l0, l1];
        let (listed, _) = listed.as_chunks_mut::<LISTED_BYTES>();
        for (to, entry) in listed.iter_mut().zip(&self.entries) {
            *to = listed_of(entry);
        }
    }

    /// The list a reference holds, `count` (non-zero) its shape byte's inline count.
    ///
    /// Out of line, so that a record decode stays small enough to inline: inlined, it moved
    /// `Graph::record` out of line and a compact graph's lookups cost about 15 % more
    /// instructions.
    #[inline(never)]
    pub(super) fn decode(count: u8, payload: &[u8]) -> Self {
        if usize::from(count) > INLINE_ENTRIES {
            corrupt("inline entry count");
        }
        let Some((&[l0, l1], listed)) = payload.split_first_chunk::<2>() else {
            corrupt("inline entries");
        };
        let (listed, _) = listed.as_chunks::<LISTED_BYTES>();
        let entries = core::array::from_fn(|i| match listed.get(i) {
            Some(&[s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]) if i < usize::from(count) => {
                [l0, l1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
            }
            Some(_) | None => [0; ENTRY_BYTES],
        });
        Self { entries, count }
    }

    /// Panics unless a record of `layout` holds these entries and the rest are zeros (test
    /// checks).
    #[cfg(test)]
    pub(super) fn check(&self, layout: RecordLayout) {
        assert!(self.count != 0, "an empty inline list");
        assert!(
            fits(layout, self.entries()),
            "inline entries a record of {layout:?} holds"
        );
        assert!(
            self.entries
                .iter()
                .skip(usize::from(self.count))
                .all(|e| *e == [0; ENTRY_BYTES]),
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

/// Either layout.
#[cfg(kani)]
pub(crate) fn any_layout() -> RecordLayout {
    if kani::any() {
        RecordLayout::Compact
    } else {
        RecordLayout::Inline
    }
}
