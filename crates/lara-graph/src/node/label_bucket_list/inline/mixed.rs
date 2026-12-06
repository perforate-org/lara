//! The mixed entry of a record's inline list: always its last, standing for the keys of the
//! node's mixed bucket (see `mixed_entry`).

use super::super::mixed_entry::{MIXED_BITS, MIXED_LABEL, is_mixed, is_mixed_listed, mixed_extent};
use super::super::{ENTRY_BYTES, LISTED_FREE_BITS, Listed};
use super::{
    INLINE_COUNT_BITS, INLINE_LISTED_AT, InlineEntries, ListedEntries, PACKED, each_listed,
};
use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::LISTED_BYTES;
use crate::bucket::stored::Stored;
use crate::node::layout::InlineRef;
use crate::store::page_store::Extent;
use core::ops::ControlFlow;

/// `key`'s view of the mixed bucket the mixed `entry` names: what a record without an entry of
/// `key` holds of it. Out of line: a lookup that finds its key never calls it.
#[cold]
#[inline(never)]
fn beside(entry: [u8; LISTED_BYTES], key: LabelBucketKey) -> Stored {
    Stored::Mixed(mixed_extent(entry), key)
}

/// [`beside`], when `listed`, the entries after a record's `shape` byte and label, end in a mixed
/// entry: a lookup that misses in a record without one pays a byte's test.
#[inline]
pub(super) fn beside_mixed(shape: u8, listed: &[u8], key: LabelBucketKey) -> Option<Stored> {
    let count = match shape & INLINE_COUNT_BITS {
        PACKED => return None,
        count => usize::from(count),
    };
    listed
        .as_chunks::<LISTED_BYTES>()
        .0
        .get(count.wrapping_sub(1))
        .filter(|[.., last]| last & LISTED_FREE_BITS == MIXED_BITS)
        .map(|&entry| beside(entry, key))
}

/// The label a record's list of `all` keeps: its entries' but a mixed one's, which has none of
/// its own; `None` when `all` is empty.
pub(super) fn label_of(all: &[[u8; ENTRY_BYTES]]) -> Option<[u8; 2]> {
    let first = all.first()?;
    let &[l0, l1, ..] = all.iter().find(|e| !is_mixed(e)).unwrap_or(first);
    Some([l0, l1])
}

/// Whether the entries of `all` but a mixed one share a label, as a record's list keeps one.
pub(super) fn one_label(all: &[[u8; ENTRY_BYTES]]) -> bool {
    let mut labels = all
        .iter()
        .filter(|e| !is_mixed(e))
        .map(|&[l0, l1, ..]| [l0, l1]);
    labels
        .next()
        .is_none_or(|first| labels.all(|label| label == first))
}

/// Whether the entries `held` names end in a mixed entry: read from the reference's bytes, before
/// decoding them, so that a walk of a list without one pays a byte's test.
pub(in crate::node::label_bucket_list) fn holds_mixed(held: InlineRef) -> bool {
    let bytes = held.bytes();
    let count = bytes.first().map_or(0, |shape| shape & INLINE_COUNT_BITS);
    if count == PACKED {
        return false;
    }
    let last = INLINE_LISTED_AT + usize::from(count) * LISTED_BYTES;
    last.checked_sub(1)
        .and_then(|at| bytes.get(at))
        .is_some_and(|&byte| count > 0 && byte & LISTED_FREE_BITS == MIXED_BITS)
}

impl InlineEntries {
    /// [`Self::for_each`] over every entry but a mixed one.
    pub(in crate::node::label_bucket_list) fn for_each_unmixed<B>(
        &self,
        f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
    ) -> Option<B> {
        match self {
            Self::Listed(listed) => listed.for_each_unmixed(f),
            Self::Packed(_) => self.for_each(f),
        }
    }

    /// The node's mixed entry, if the record holds it: its index and its bucket's extent.
    pub(in crate::node::label_bucket_list) fn mixed(&self) -> Option<(usize, Extent)> {
        match self {
            Self::Listed(listed) => listed.mixed(),
            Self::Packed(_) => None,
        }
    }
}

impl ListedEntries {
    /// The entries in use, put together: a mixed entry with the label it lists under.
    pub(super) fn entries(&self) -> impl Iterator<Item = [u8; ENTRY_BYTES]> + '_ {
        self.listed().iter().map(|&listed| {
            let [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9] = listed;
            let [l0, l1] = if is_mixed_listed(&listed) {
                MIXED_LABEL
            } else {
                self.label
            };
            [l0, l1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
        })
    }

    /// The listed descriptors of keys: all but a mixed entry, which is last.
    pub(super) fn unmixed(&self) -> &[[u8; LISTED_BYTES]] {
        match self.listed().split_last() {
            Some((last, rest)) if is_mixed_listed(last) => rest,
            _ => self.listed(),
        }
    }

    /// Every entry but a mixed one, in order, until `f` breaks.
    pub(super) fn for_each_unmixed<B>(
        &self,
        f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
    ) -> Option<B> {
        each_listed(self.label, self.unmixed(), f)
    }

    /// The node's mixed entry, if the record holds it: its index and its bucket's extent.
    pub(super) fn mixed(&self) -> Option<(usize, Extent)> {
        let index = self.listed().len().checked_sub(1)?;
        let &listed = self.listed().get(index)?;
        is_mixed_listed(&listed).then(|| (index, mixed_extent(listed)))
    }
}
