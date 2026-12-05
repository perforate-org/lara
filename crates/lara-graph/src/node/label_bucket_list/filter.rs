//! The label filter a record of the [`RecordLayout::Inline`] layout keeps beside a list in the
//! page store (see the parent module's Reference diagram): a bit a label, set for every label the
//! list holds, so that a lookup of a label whose bit is clear reads no list.

use super::{
    INLINE_COUNT_BITS, LABEL_BUCKET_LIST_REF_BYTES, LabelBucketList, PAGED_REF_BYTES, Shape, unpack,
};
use crate::id::EdgeLabel;
use crate::node::layout::{FilterOf, Layout, RecordLayout, filter_bits, filter_of};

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

/// Writes `filter` into a reference's `bytes` to a list in the page store, in a layout that keeps
/// one.
pub(super) fn encode<L: Layout>(
    filter: FilterOf<L>,
    bytes: &mut [u8; LABEL_BUCKET_LIST_REF_BYTES],
) {
    if L::LAYOUT == RecordLayout::Inline
        && let Some(to) = bytes.get_mut(FILTER_AT..FILTER_AT + 4)
    {
        to.copy_from_slice(&filter_bits::<L>(filter).to_le_bytes());
    }
}
