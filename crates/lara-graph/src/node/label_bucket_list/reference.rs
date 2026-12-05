//! A list's reference in its node's record, as the parent module's Reference diagram shows.

use super::{
    INLINE_COUNT_BITS, LABEL_BUCKET_LIST_REF_BYTES, LabelBucketList, PAGED_REF_BYTES, Packing,
    RECORD_BITS, Shape, TIERED, filter,
};
use crate::node::layout::{
    FilterOf, INLINE_REF_BYTES, InlineRef, Layout, RecordLayout, entries_of, held_entries,
};
use crate::store::page_store::Extent;

/// The shape byte's bit that marks a flat list as a node block, among its reserved bits.
const BLOCK_BIT: u8 = 0b0000_0100;
const _: () = assert!(BLOCK_BIT & (RECORD_BITS | INLINE_COUNT_BITS) == 0);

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
        Some(Shape::Flat {
            extent,
            count,
            packing,
        }) => {
            if let (Packing::Block, Some(shape)) = (packing, bytes.first_mut()) {
                *shape = BLOCK_BIT;
            }
            (extent, count)
        }
        Some(Shape::Tiered { top }) => (top, TIERED),
    };
    let [e0, e1, e2, e3, e4, e5] = extent.encode();
    if let Some(to) = bytes.get_mut(1..=PAGED_REF_BYTES) {
        to.copy_from_slice(&[e0, e1, e2, e3, e4, e5, count]);
    }
    filter::encode::<L>(filter, &mut bytes);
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
        let packing = if shape & BLOCK_BIT == 0 {
            Packing::Loose
        } else {
            Packing::Block
        };
        LabelBucketList(match count {
            TIERED => Shape::Tiered { top: extent },
            count => Shape::Flat {
                extent,
                count,
                packing,
            },
        })
    })
}
