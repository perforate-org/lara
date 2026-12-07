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

/// Most entries a list holds, and so [`WholeList::build`] builds a list of: a full leaf under each of the
/// top's entries.
pub(crate) const MOST_ENTRIES: usize = tiered::TOP_ENTRIES * LEAF_ENTRIES;

/// Pages a [`WholeList`] of `entries` may take.
pub(crate) const fn whole_pages(entries: usize) -> usize {
    if entries <= FLAT_ENTRIES {
        1
    } else {
        tiered::whole_pages(entries)
    }
}

/// A list built whole from its entries, sorted by key, rather than one [`add`](super::add) at a
/// time. Kept from one list to the next, so that building many small lists does not allocate for
/// each.
#[derive(Default)]
pub(crate) struct WholeList {
    entries: Vec<(LabelBucketKey, Stored)>,
    encoded: Vec<[u8; ENTRY_BYTES]>,
}

impl WholeList {
    /// Adds the entry of `key`, after every entry added before it.
    pub(crate) fn push(&mut self, key: LabelBucketKey, stored: Stored) {
        self.entries.push((key, stored));
    }

    /// The entries added since the last list was built.
    pub(crate) const fn len(&self) -> usize {
        self.entries.len()
    }

    /// The list of the entries added, at least one and at most [`MOST_ENTRIES`]: inline when a
    /// record of `L` holds them, flat when a flat list does, else tiered. Starts the next list
    /// empty.
    pub(crate) fn build<M: Memory, L: Layout>(
        &mut self,
        store: &mut PageStore<M>,
    ) -> Result<LabelBucketList<L>, WriteError> {
        let entries = &self.entries;
        if entries.is_empty() || entries.len() > MOST_ENTRIES {
            corrupt("a whole list of no entries or more than a list holds");
        }
        let built = if entries.len() > FLAT_ENTRIES {
            tiered::whole(store, entries)
        } else {
            let all = &mut self.encoded;
            all.clear();
            all.extend(
                entries
                    .iter()
                    .map(|(key, stored)| encode_entry(*key, stored)),
            );
            held(all).map_or_else(|| flat_of(store, all), Ok)
        };
        self.entries.clear();
        built
    }
}
