//! A list's mixed entry as its list holds it: finding it, adding it, and finding a key in the
//! mixed bucket it names when the key has no entry of its own.

use super::inline::INLINE_ENTRIES;
use super::mixed_entry::{MIXED_BITS, MIXED_PLACEHOLDER, is_mixed, mixed_extent};
use super::{
    ENTRY_BYTES, EntryAt, LabelBucketList, Listed, Lookup, Shape, add, entry_offset, listed_of,
    tiered, unpack,
};
use crate::bucket::LabelBucketKey;
use crate::bucket::mixed;
use crate::bucket::stored::Stored;
use crate::id::NodeId;
use crate::node::layout::Layout;
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{Extent, PageStore, Pages};

/// `node`'s mixed entry, if its list has one: where it is, and its mixed bucket's extent.
#[inline]
pub(crate) fn mixed_of<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    node: NodeId,
    list: Option<LabelBucketList<L>>,
) -> Option<(EntryAt, Extent)> {
    let (entry, bytes) = match list?.0 {
        Shape::Inline(inline) => {
            let (index, extent) = unpack::<L>(inline).mixed()?;
            let entry = EntryAt::inline_of_bytes(node, index, MIXED_BITS);
            return Some((entry, extent));
        }
        Shape::Flat { extent, count } => {
            let index = usize::from(count).checked_sub(1)?;
            let at = entry_offset(extent.offset(), index);
            let bytes: [u8; ENTRY_BYTES] = pages.read_array(at);
            (EntryAt::of_bytes(0, index, at, &bytes), bytes)
        }
        Shape::Tiered { top } => tiered::last(pages, top),
    };
    is_mixed(&bytes).then(|| (entry, mixed_extent(listed_of(&bytes))))
}

/// Adds `node`'s mixed entry, for the mixed bucket in `extent`, to a list in a record of `layout`
/// that has none: last, after every key. Returns the list's new reference; on error the old list
/// is unchanged. A tiered list takes none.
pub(crate) fn add_mixed<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    list: Option<LabelBucketList<L>>,
    node: NodeId,
    extent: Extent,
) -> Result<LabelBucketList<L>, WriteError> {
    let gap = match list.map(|LabelBucketList(shape)| shape) {
        None => EntryAt::inline(node, 0, MIXED_PLACEHOLDER),
        // After every entry a record holds.
        Some(Shape::Inline(_)) => EntryAt::inline(node, INLINE_ENTRIES, MIXED_PLACEHOLDER),
        Some(Shape::Flat { extent, count }) => {
            let index = usize::from(count);
            EntryAt::new(
                0,
                index,
                entry_offset(extent.offset(), index),
                MIXED_PLACEHOLDER,
            )
        }
        Some(Shape::Tiered { .. }) => corrupt("a mixed entry added to a tiered list"),
    };
    add(
        store,
        list,
        gap,
        (MIXED_PLACEHOLDER, &Stored::MixedEntry(extent)),
    )
}

/// Whether `list` is tiered: a mixed entry joins only a list that is not.
pub(crate) fn is_tiered<L: Layout>(list: Option<LabelBucketList<L>>) -> bool {
    matches!(list, Some(LabelBucketList(Shape::Tiered { .. })))
}

/// `key`'s lookup in `node`'s mixed bucket, for a key without an entry of its own in `list`,
/// whose entry would belong at `gap`: present when the mixed bucket holds it, mixable when there
/// is a mixed bucket, else absent.
#[inline(never)]
pub(super) fn in_mixed<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    (node, list): (NodeId, Option<LabelBucketList<L>>),
    key: LabelBucketKey,
    gap: EntryAt,
) -> Lookup {
    let Some((entry, extent)) = mixed_of(pages, node, list) else {
        return Lookup::Absent { gap };
    };
    let view = mixed::resolve(pages, extent, key);
    if view.stored > 0 {
        Lookup::Present {
            entry,
            listed: Listed::mixed(view),
        }
    } else {
        Lookup::Mixable { entry, view, gap }
    }
}

/// `key`'s view of the mixed bucket the last of `entries` names, if it is a mixed entry: what a
/// list without an entry of `key` holds of it, read when resolved.
pub(super) fn beside(entries: &[[u8; ENTRY_BYTES]], key: LabelBucketKey) -> Option<Stored> {
    entries
        .last()
        .filter(|e| is_mixed(e))
        .map(|e| Stored::Mixed(mixed_extent(listed_of(e)), key))
}

/// [`beside`] for a tiered list, whose mixed entry is the last of its last leaf.
pub(super) fn beside_tiered<M: Memory>(
    pages: &Pages<'_, M>,
    top: Extent,
    key: LabelBucketKey,
) -> Option<Stored> {
    let (_, final_entry) = tiered::last(pages, top);
    beside(&[final_entry], key)
}
