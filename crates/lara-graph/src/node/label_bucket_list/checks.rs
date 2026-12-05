//! Checks of a list's shape and contents, for the tests' invariants.

use super::{
    ENTRY_BYTES, LEAF_ENTRIES, LabelBucketList, Packing, Shape, block, for_each, inline,
    read_entries, tiered, unpack,
};
use crate::bucket::LabelBucketKey;
use crate::bucket::stored::Stored;
use crate::node::layout::Layout;
use crate::store::memory::Memory;
use crate::store::page_store::{Extent, Pages};
use alloc::vec::Vec;
use core::ops::ControlFlow;

/// Whether `list` is a node block (test checks).
pub(crate) fn is_block<L: Layout>(list: LabelBucketList<L>) -> bool {
    matches!(
        list.0,
        Shape::Flat {
            packing: Packing::Block,
            ..
        }
    )
}

/// Every extent a list owns (test invariant checks).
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

/// Every entry of a list, in order (test invariant checks).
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

/// Every bucket of a node (test invariant checks).
pub(crate) fn buckets<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    list: Option<LabelBucketList<L>>,
) -> Vec<(LabelBucketKey, Stored)> {
    entries(pages, list)
}

/// Panics unless the list's shape is within its limits in a record of `layout`: inline entries
/// are ones the record holds and a flat list's are not, a flat list or each leaf holds 1 to
/// [`LEAF_ENTRIES`] entries, and a tiered list has 2 to `TOP_ENTRIES` leaves (test checks).
pub(crate) fn check_shape<M: Memory, L: Layout>(pages: &Pages<'_, M>, list: LabelBucketList<L>) {
    match list.0 {
        Shape::Inline(inline) => unpack::<L>(inline).check(L::LAYOUT),
        Shape::Flat {
            extent,
            count,
            packing,
        } => {
            assert!(
                (1..=LEAF_ENTRIES).contains(&usize::from(count)),
                "flat count {count}"
            );
            let entries = read_entries(pages, extent.offset(), usize::from(count));
            if packing == Packing::Block {
                block::check(extent, &entries);
            } else {
                assert!(
                    !entries.iter().any(|(_, stored)| in_block(stored)),
                    "a run in a block of a loose list"
                );
            }
            let bytes = pages.read(extent.offset(), usize::from(count) * ENTRY_BYTES);
            assert!(
                packing == Packing::Block
                    || !inline::fits(L::LAYOUT, bytes.as_chunks::<ENTRY_BYTES>().0),
                "a flat list of entries a record holds"
            );
        }
        Shape::Tiered { top } => tiered::check_shape(pages, top),
    }
    if !matches!(list.0, Shape::Flat { .. }) {
        let mut stray = false;
        for_each(pages, Some(list), |_, listed| {
            stray |= in_block(&listed.stored());
            ControlFlow::<()>::Continue(())
        });
        assert!(!stray, "a run in a block outside a flat list");
    }
}

/// Whether `stored` is a run in a block (test checks).
fn in_block(stored: &Stored) -> bool {
    matches!(stored, Stored::Plain(crate::bucket::descriptor::Descriptor::Run(run))
        if run.space.home() == crate::store::page_store::Home::Block)
}
