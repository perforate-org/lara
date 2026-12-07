//! Building a list whole from its sorted entries, as a bulk load does, rather than one
//! [`add`](super::add) at a time.

use super::{
    ENTRY_BYTES, FLAT_ENTRIES, LEAF_ENTRIES, LabelBucketList, encode_entry, flat_of, held, tiered,
};
use crate::bucket::LabelBucketKey;
use crate::bucket::stored::Stored;
use crate::node::layout::Layout;
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::PageStore;
use alloc::vec::Vec;

/// Most entries a list holds, and so [`whole`] builds a list of: a full leaf under each of the
/// top's entries.
pub(crate) const MOST_ENTRIES: usize = tiered::TOP_ENTRIES * LEAF_ENTRIES;

/// Pages a [`whole`] list of `entries` may take.
pub(crate) const fn whole_pages(entries: usize) -> usize {
    if entries <= FLAT_ENTRIES {
        1
    } else {
        tiered::whole_pages(entries)
    }
}

/// A list of `entries`, sorted by key and at most [`MOST_ENTRIES`], built whole rather than one
/// [`add`](super::add) at a time: inline when a record of `layout` holds them, flat when a flat list does,
/// else tiered.
pub(crate) fn whole<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    entries: &[(LabelBucketKey, Stored)],
) -> Result<LabelBucketList<L>, WriteError> {
    if entries.is_empty() || entries.len() > MOST_ENTRIES {
        corrupt("a whole list of no entries or more than a list holds");
    }
    if entries.len() > FLAT_ENTRIES {
        return tiered::whole(store, entries);
    }
    let all: Vec<[u8; ENTRY_BYTES]> = entries
        .iter()
        .map(|(key, stored)| encode_entry(*key, stored))
        .collect();
    held(&all).map_or_else(|| flat_of(store, &all), Ok)
}
