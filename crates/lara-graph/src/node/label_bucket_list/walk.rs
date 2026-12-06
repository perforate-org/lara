//! Walking a list's entries in key order: a mixed entry's keys merged in where they sort (see
//! `mixed_entry`), and the keys of a mixed bucket by themselves.

use super::inline::holds_mixed;
use super::listed::for_each_unmixed;
use super::mixed_entry::{is_mixed, mixed_extent};
use super::{ENTRY_BYTES, EntryAt, LabelBucketList, Listed, Shape, listed_of, tiered, unpack};
use crate::bucket::LabelBucketKey;
use crate::bucket::mixed::{self, Keys};
use crate::bucket::stored::Stored;
use crate::node::layout::{Layout, held_entries};
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::Extent;
use crate::store::page_store::Pages;
#[cfg(test)]
use alloc::vec::Vec;
use core::ops::ControlFlow;

/// Every entry of a list, in order, until `f` breaks.
#[inline]
pub(crate) fn for_each<M: Memory, B, L: Layout>(
    pages: &Pages<'_, M>,
    list: Option<LabelBucketList<L>>,
    mut f: impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
) -> Option<B> {
    match list.map(|LabelBucketList(shape)| shape) {
        None => None,
        Some(Shape::Inline(inline)) => {
            if !holds_mixed(held_entries::<L>(inline)) {
                return unpack::<L>(inline).for_each(&mut f);
            }
            let entries = unpack::<L>(inline);
            let Some((_, extent)) = entries.mixed() else {
                corrupt("a mixed entry that is not");
            };
            merged(pages, extent, &mut f, |merged, f| {
                entries.for_each_unmixed(&mut |key, listed| merged.entry((key, listed), f))
            })
        }
        Some(Shape::Flat { extent, count }) => {
            let len = usize::from(count) * ENTRY_BYTES;
            pages.with_read(extent.offset(), len, |bytes| {
                for_each_bytes(pages, bytes, 0, usize::from(count), &mut f)
            })
        }
        Some(Shape::Tiered { top }) => {
            let (_, final_entry) = tiered::last(pages, top);
            if !is_mixed(&final_entry) {
                return tiered::for_each(pages, top, &mut f);
            }
            let extent = mixed_extent(listed_of(&final_entry));
            merged(pages, extent, &mut f, |merged, f| {
                tiered::for_each(pages, top, &mut |key, listed| {
                    merged.entry((key, listed), f)
                })
            })
        }
    }
}

/// `walk` over a list's entries but its mixed one, calling `f` through the merge of the keys of
/// the mixed bucket in `extent`, then `f` with the mixed keys left. The bucket is read once, and
/// the walk runs within that read. Out of line, so that a walk of a list without a mixed bucket
/// stays as small as it was.
#[cold]
#[inline(never)]
fn merged<M: Memory, B>(
    pages: &Pages<'_, M>,
    extent: Extent,
    f: &mut dyn FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
    walk: impl FnOnce(&mut Merged<'_>, &mut Visitor<'_, B>) -> Option<B>,
) -> Option<B> {
    mixed::with_bytes(pages, extent, |bytes| {
        let mut merged = Merged(Keys::of(bytes, extent));
        walk(&mut merged, f).or_else(|| merged.rest(f))
    })
}

/// What a walk calls with each entry, behind a pointer on the mixed path: a walk of a list
/// without a mixed bucket calls its closure where it always did, which keeps it inline.
type Visitor<'f, B> = dyn FnMut(LabelBucketKey, Listed) -> ControlFlow<B> + 'f;

/// [`for_each`] over `count` encoded entries of a flat list already in `bytes`, starting at
/// `at`. A mixed entry's keys come from its bucket, which `pages` holds.
pub(crate) fn for_each_bytes<M: Memory, B>(
    pages: &Pages<'_, M>,
    bytes: &[u8],
    at: usize,
    count: usize,
    f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
) -> Option<B> {
    let entries = bytes.get(at..)?.get(..count * ENTRY_BYTES)?;
    let (entries, _) = entries.as_chunks::<ENTRY_BYTES>();
    match entries.last() {
        Some(last) if is_mixed(last) => {
            merged(pages, mixed_extent(listed_of(last)), f, |merged, f| {
                for_each_unmixed(bytes, at, count, &mut |key, listed| {
                    merged.entry((key, listed), f)
                })
            })
        }
        _ => for_each_unmixed(bytes, at, count, f),
    }
}

/// Every entry of a list, in order (test invariant checks).
#[cfg(test)]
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
#[cfg(test)]
pub(crate) fn buckets<M: Memory, L: Layout>(
    pages: &Pages<'_, M>,
    list: Option<LabelBucketList<L>>,
) -> Vec<(LabelBucketKey, Stored)> {
    entries(pages, list)
}

/// A walk over a list's entries in key order, with the keys of its mixed bucket merged in where
/// they sort. The walk gives it every entry but the mixed one.
pub(super) struct Merged<'a>(Keys<'a>);

impl Merged<'_> {
    /// Calls `f` with the mixed keys before `key`, then with `key`'s entry.
    pub(super) fn entry<B>(
        &mut self,
        (key, listed): (LabelBucketKey, Listed),
        f: &mut Visitor<'_, B>,
    ) -> ControlFlow<B> {
        while let Some(view) = self.0.next_before(Some(key)) {
            f(view.key(), Listed::mixed(view))?;
        }
        f(key, listed)
    }

    /// Calls `f` with the mixed keys left, until it breaks.
    pub(super) fn rest<B>(&mut self, f: &mut Visitor<'_, B>) -> Option<B> {
        while let Some(view) = self.0.next_before(None) {
            if let ControlFlow::Break(value) = f(view.key(), Listed::mixed(view)) {
                return Some(value);
            }
        }
        None
    }
}

/// The first key of the mixed bucket in `extent`, and its bucket.
fn first_key<M: Memory>(pages: &Pages<'_, M>, extent: Extent) -> (LabelBucketKey, Stored) {
    mixed::with_bytes(pages, extent, |bytes| {
        Keys::of(bytes, extent).next_before(None)
    })
    .map_or_else(
        || corrupt("an empty mixed bucket"),
        |view| (view.key(), Listed::mixed(view).stored()),
    )
}

/// A list's first entry as [`super::first`] gives it: a mixed entry stands for its first key.
pub(super) fn first_of<M: Memory>(
    pages: &Pages<'_, M>,
    (entry, key, stored): (EntryAt, LabelBucketKey, Stored),
) -> (EntryAt, LabelBucketKey, Stored) {
    match stored {
        Stored::MixedEntry(extent) => {
            let (key, stored) = first_key(pages, extent);
            (entry, key, stored)
        }
        Stored::Plain(_) | Stored::Extended(_) | Stored::Mixed(..) => (entry, key, stored),
    }
}
