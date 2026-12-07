//! The bucket store: every label bucket's slots, header, values and target index in the graph's
//! pages, and the operations on one bucket at a time. [`BucketStore`] makes a bucket's next
//! state, which the graph publishes in the bucket's list entry; [`BucketView`] reads. Each
//! submodule applies one of the bucket's formats (`crate::bucket::compact`,
//! `crate::bucket::target_index`, `crate::bucket::values`) to the pages.

mod build;
mod compact;
mod insert;
mod migrate;
mod target_index;
mod values;

pub(crate) use build::BuiltHalf;
pub(crate) use compact::Compacted;
pub(crate) use insert::HoleCursor;
#[cfg(test)]
pub(crate) use migrate::extents as migration_extents;
pub(crate) use target_index::{Batch, Between};
pub(crate) use values::visit_joined;

use super::LabelBucket;
use super::pages_per_half;
use super::reserved;
use super::slots;
use super::stored::{HEADER_CLASS, set_migration_record};
use super::values::PAGES_PER_WRITE;
use crate::id::{Position, Width};
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::memory::WriteError;
use crate::store::page_store::{Extent, PageStore, Pages};

/// The bucket store over the graph's page store, for one write: every bucket's slots, header,
/// index and values.
pub(crate) struct BucketStore<'s, M: Memory> {
    store: &'s mut PageStore<M>,
}

/// What reads see of the bucket store: lookups by position and by target, values, and where an
/// insert would go. Nothing through it writes.
#[derive(Clone, Copy)]
pub(crate) struct BucketView<'a, M: Memory> {
    store: &'a PageStore<M>,
}

/// The pages for lookups that neither write nor read values: where an insert goes, and
/// which positions hold edges to a target. Both [`BucketStore`] and [`BucketView`] read through it.
#[derive(Clone, Copy)]
pub(crate) struct BucketReads<'a, M: Memory> {
    store: &'a PageStore<M>,
}

impl<'a, M: Memory> BucketView<'a, M> {
    pub(crate) const fn new(store: &'a PageStore<M>) -> Self {
        Self { store }
    }

    /// The lookups that read no values.
    #[inline]
    pub(crate) const fn reads(&self) -> BucketReads<'a, M> {
        BucketReads { store: self.store }
    }

    /// The pages, for reads of a bucket's slots alone (see `crate::bucket::slots`).
    #[inline]
    pub(crate) fn pages(&self) -> Pages<'a, M> {
        self.store.pages()
    }
}

/// The pages a write may take, reserved before it changes anything.
#[derive(Clone, Copy)]
pub(crate) enum Writes {
    /// `count` halves of a label of `width`, block batches of `batches` pages, and `lists`
    /// pages for the label bucket lists the halves may grow, which share the store.
    Halves {
        width: Option<Width>,
        count: u32,
        batches: u32,
        lists: u32,
    },
    /// `count` values written into existing buckets.
    Values { count: u32 },
}

impl<'s, M: Memory> BucketStore<'s, M> {
    pub(crate) const fn new(store: &'s mut PageStore<M>) -> Self {
        Self { store }
    }

    /// The lookups that read no values.
    #[inline]
    pub(crate) fn reads(&self) -> BucketReads<'_, M> {
        BucketReads { store: self.store }
    }

    /// What reads see of the store as it stands.
    #[inline]
    pub(crate) fn view(&self) -> BucketView<'_, M> {
        BucketView { store: self.store }
    }

    /// Tombstones the half at `at` of `bucket`, and its target index posting, without publishing
    /// the bucket yet. Takes no memory.
    pub(crate) fn remove(&mut self, bucket: &mut LabelBucket, at: Position) {
        let (next, target) = slots::remove(bucket.slots, at, self.store)
            .unwrap_or_else(|| corrupt("live half not in its bucket"));
        bucket.slots = next;
        self.index_removed(bucket, target, at);
    }

    /// Reserves the pages `writes` can take.
    pub(crate) fn reserve(&mut self, writes: Writes) -> Result<(), WriteError> {
        let pages = match writes {
            Writes::Halves {
                width,
                count,
                batches,
                lists,
            } => pages_per_half(width) * count + batches + lists,
            // A header, a value plane for a bucket that had none, and the value's write.
            Writes::Values { count } => (2 + PAGES_PER_WRITE) * count,
        };
        self.store.reserve(pages)
    }

    /// Stores `bucket`'s header: gives a bucket with values or an index one, releases one nothing
    /// needs any more, and writes it. Returns the bucket as its list entry is to stand. Within
    /// reserved memory.
    pub(crate) fn seal(&mut self, bucket: LabelBucket) -> LabelBucket {
        let bucket = self.settle(bucket);
        bucket.write_header(self.store);
        bucket
    }

    /// A new header, with no migration record. Kept out of line: a bucket takes one once, and
    /// inlined into the insert path it cost each insert about 40 instructions.
    #[cold]
    #[inline(never)]
    fn new_header(&mut self) -> Extent {
        let header = reserved(self.store.allocate(HEADER_CLASS));
        set_migration_record(self.store, header, None);
        header
    }

    fn settle(&mut self, bucket: LabelBucket) -> LabelBucket {
        match (bucket.extended(), bucket.header) {
            (true, None) => LabelBucket {
                header: Some(self.new_header()),
                ..bucket
            },
            (false, Some(header)) => {
                self.store.release(header);
                LabelBucket {
                    header: None,
                    ..bucket
                }
            }
            (true, Some(_)) | (false, None) => bucket,
        }
    }
}
