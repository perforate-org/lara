//! Node blocks: a flat list's extent that holds some of the node's runs after its entries, so
//! that a lookup reads the list and then the run in the same neighbourhood rather than in two
//! extents anywhere in the store.
//!
//! ```text
//! ---------------------------------------- <- Extent start
//! Entries                         ↕ 12 bytes each (as a flat list's)
//! ---------------------------------------- <- The next multiple of `SPACE_UNIT`
//! A run's slots (and values)      ↕ its stored positions' bytes, to the next multiple of
//!                                   `SPACE_UNIT`
//! ----------------------------------------
//! ...
//! ----------------------------------------
//! Unused space                    ↕ to the extent's class
//! ----------------------------------------
//! ```
//!
//! The runs' entries list them as runs in a block (see `descriptor`): a read finds a run's bytes
//! as it finds an extent's. A run that outgrows its space moves out to an extent of its own and
//! leaves its space unused; a change to the entries that would shift or move them past the first
//! run moves every run out first ([`dissolve`]).
//!
//! [`pack`] takes a run in only while the block costs at most an eighth more than the list and
//! the runs apart: a block is rounded to one class where each part was rounded to its own, and
//! runs packed to their stored positions give that back. On graphs of many labels this keeps
//! memory level while most lookups read the block alone.

use super::{ENTRY_BYTES, LabelBucketList, Packing, Shape, encode_entry, read_entries};
use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::{BLOCK_RUN_BYTES, Descriptor, Run, SLOT_BYTES};
use crate::bucket::relocate;
use crate::bucket::stored::Stored;
use crate::node::layout::Layout;
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, Extent, Home, PAGE_BYTES, PageStore, SPACE_UNIT, Space};
use alloc::vec::Vec;

/// Pages a [`dissolve`] can take from the store: an extent of their own for each run of a block,
/// at most [`BLOCK_RUN_BYTES`] each and a page in all, so a new chunk page for each class up to
/// it, and one more where a class's page fills.
pub(crate) const DISSOLVE_PAGES: u32 = 9;
const _: () = assert!(BLOCK_RUN_BYTES == 256);

/// The cost a block may add to its list and runs apart: one part in this many.
const SLACK_PARTS: u32 = 8;

/// `list` as a node block, when a flat list has runs a block can take within its cost; else
/// `list` unchanged. Takes one extent, of at most a page, from `store`; releases the list's old
/// extent and the extents of the runs it takes in.
pub(crate) fn pack<M: Memory, L: Layout>(
    store: &mut PageStore<M>,
    list: LabelBucketList<L>,
) -> Result<LabelBucketList<L>, WriteError> {
    let LabelBucketList(Shape::Flat { extent, count, .. }) = list else {
        return Ok(list);
    };
    let mut entries = read_entries(&store.pages(), extent.offset(), usize::from(count));
    let Some((inside, class)) = plan(&entries, extent) else {
        return Ok(list);
    };
    let block = store.allocate(class)?;
    let place = Space::own(block);
    let mut at = u32::from(place.start()) + entries_len(entries.len());
    for index in inside {
        let Some((_, Stored::Plain(Descriptor::Run(run)))) = entries.get_mut(index) else {
            corrupt("a planned run");
        };
        let len = packed_len(run);
        let start = u16::try_from(at).unwrap_or_else(|_| corrupt("a block past its page"));
        let moved = relocate::moved_to(*run, Space::in_block(block.page(), start, len), store);
        store.release_space(run.space);
        *run = moved;
        at += len;
    }
    write_entries(store, block, &entries);
    store.release(extent);
    Ok(LabelBucketList(Shape::Flat {
        extent: block,
        count,
        packing: Packing::Block,
    }))
}

/// Moves every run of the block at `extent`, of `count` entries, out to an extent of its own,
/// leaving a flat list of entries alone in `extent`. Takes at most [`DISSOLVE_PAGES`] pages.
pub(super) fn dissolve<M: Memory>(
    store: &mut PageStore<M>,
    extent: Extent,
    count: usize,
) -> Result<(), WriteError> {
    let mut entries = read_entries(&store.pages(), extent.offset(), count);
    for (_, stored) in &mut entries {
        if let Stored::Plain(Descriptor::Run(run)) = stored {
            *run = relocate::owned(*run, store)?;
        }
    }
    write_entries(store, extent, &entries);
    Ok(())
}

/// Which runs among `entries`, listed at `extent`, go into a block, in order, and the block's
/// class: every run a block can hold, the largest left out first until the block, with the runs
/// left out, costs at most one part in [`SLACK_PARTS`] more than the list and those runs apart.
/// None when no run goes in.
fn plan(entries: &[(LabelBucketKey, Stored)], extent: Extent) -> Option<(Vec<usize>, ByteClass)> {
    // (packed bytes, index, bytes apart), smallest first: leaving out the largest pops it.
    let mut inside: Vec<(u32, usize, u32)> = entries
        .iter()
        .enumerate()
        .filter_map(|(index, (_, stored))| match stored {
            Stored::Plain(Descriptor::Run(run)) if packed_len(run) <= BLOCK_RUN_BYTES => {
                Some((packed_len(run), index, apart_len(run)))
            }
            Stored::Plain(_) | Stored::Extended(_) => None,
        })
        .collect();
    inside.sort_unstable();
    let apart = extent.len() + inside.iter().map(|&(.., len)| len).sum::<u32>();
    let budget = apart + apart / SLACK_PARTS;
    let mut packed = entries_len(entries.len()) + inside.iter().map(|&(len, ..)| len).sum::<u32>();
    let mut left_out = 0;
    while let Some(&(len, _, apart_len)) = inside.last() {
        let class = ByteClass::for_bytes(packed).filter(|_| packed <= PAGE_BYTES);
        if let Some(class) = class.filter(|class| class.bytes() + left_out <= budget) {
            let mut indices: Vec<usize> = inside.iter().map(|&(_, index, _)| index).collect();
            indices.sort_unstable();
            return Some((indices, class));
        }
        packed -= len;
        left_out += apart_len;
        inside.pop();
    }
    None
}

/// Bytes a block gives `count` entries: to the next multiple of [`SPACE_UNIT`], where its runs
/// start.
fn entries_len(count: usize) -> u32 {
    let bytes = u32::try_from(count * ENTRY_BYTES).unwrap_or_else(|_| corrupt("list length"));
    bytes.next_multiple_of(SPACE_UNIT)
}

/// Bytes a run takes in a block: its stored positions, slots and values, to the next multiple
/// of [`SPACE_UNIT`].
fn packed_len(run: &Run) -> u32 {
    let cell = SLOT_BYTES + run.width().map_or(0, |w| u32::from(w.get()));
    (u32::from(run.stored).max(1) * cell).next_multiple_of(SPACE_UNIT)
}

/// Bytes a run takes in an extent of its own: its class's.
fn apart_len(run: &Run) -> u32 {
    match run.space.home() {
        Home::Own => run.space.len(),
        Home::Block => ByteClass::for_bytes(run.space.len()).map_or(PAGE_BYTES, ByteClass::bytes),
    }
}

/// Writes `entries` from the start of `extent`.
fn write_entries<M: Memory>(
    store: &mut PageStore<M>,
    extent: Extent,
    entries: &[(LabelBucketKey, Stored)],
) {
    let bytes: Vec<u8> = entries
        .iter()
        .flat_map(|(key, stored)| encode_entry(*key, stored))
        .collect();
    store.write(extent.offset(), &bytes);
}

/// Panics unless the runs `entries` list in a block lie in the block at `extent`, after its
/// entries, apart from one another and within [`BLOCK_RUN_BYTES`] (test checks).
#[cfg(test)]
pub(super) fn check(extent: Extent, entries: &[(LabelBucketKey, Stored)]) {
    let place = Space::own(extent);
    let mut taken: Vec<(u32, u32)> = entries
        .iter()
        .filter_map(|(_, stored)| match stored {
            Stored::Plain(Descriptor::Run(run)) if run.space.home() == Home::Block => {
                assert_eq!(run.space.page(), extent.page(), "a block's run in its page");
                assert!(
                    run.space.len() <= BLOCK_RUN_BYTES,
                    "a block's run within its largest"
                );
                assert!(
                    u32::from(run.stored) <= run.capacity(),
                    "a block's run holds its slots"
                );
                let start = u32::from(run.space.start());
                Some((start, start + run.space.len()))
            }
            Stored::Plain(_) | Stored::Extended(_) => None,
        })
        .collect();
    taken.sort_unstable();
    let first = u32::from(place.start()) + entries_len(entries.len());
    let end = u32::from(place.start()) + extent.len();
    let mut at = first;
    for (start, stop) in taken {
        assert!(
            start >= at && stop <= end,
            "a block's runs apart, after its entries"
        );
        at = stop;
    }
}
