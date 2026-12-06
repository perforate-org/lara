//! Mixed buckets on insert (see `bucket::mixed`): a node's small buckets gathered into one as its
//! list grows past what its record holds, a key moved out to a bucket of its own once the mixed
//! bucket passes [`mixed::LIMIT`] slots, and a key moved out before it takes values.

use crate::bucket::descriptor::{Descriptor, Mixed, Slot};
use crate::bucket::mixed::{self, Image};
use crate::bucket::stored::Stored;
use crate::bucket::{LabelBucket, LabelBucketKey, reserved};
use crate::edge::Writes;
use crate::error::Error;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::NodeId;
use crate::node::label_bucket_list::{self, LabelBucketList, Labels, Lookup};
use crate::node::layout::{Layout, RecordLayout};
use crate::node::record::Record;
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::{Extent, Pages};
use alloc::vec::Vec;
use core::ops::ControlFlow;

/// A bucket a new mixed bucket takes in: its key, its descriptor and its slots.
type Taken = (LabelBucketKey, Descriptor, Vec<Slot>);

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Gathers `node`'s new `bucket` of `key` and its small buckets of labels without values into a
    /// new mixed bucket, when its list would otherwise outgrow its record (or, in a layout
    /// whose record holds no entries, reach three). Returns whether it did; else nothing changed.
    /// Within the memory the half reserved: one extent and one list entry's pages.
    pub(in crate::graph) fn mix_fresh(
        &mut self,
        (node, key): (NodeId, LabelBucketKey),
        record: Record<L>,
        bucket: LabelBucket,
    ) -> bool {
        if record.list.is_none()
            || self.widths.schema(key.label).is_some()
            || !self.crowded((node, key), record.list)
        {
            return false;
        }
        let Some(new) = self.mixable(&bucket) else {
            return false;
        };
        let taken = self.small_buckets(record.list, new.len());
        if taken.is_empty() {
            return false;
        }
        let mut image = Image::default();
        let mut keys: Vec<(LabelBucketKey, &[Slot])> = taken
            .iter()
            .map(|(key, _, slots)| (*key, slots.as_slice()))
            .chain(core::iter::once((key, new.as_slice())))
            .collect();
        keys.sort_unstable_by_key(|(each, _)| *each);
        let mut labels = Labels::NONE;
        for (each, slots) in keys {
            labels = labels.with(each.label);
            for &slot in slots {
                image.push(each, slot);
            }
        }
        let extent = reserved(image.write_new(self.edges.store_mut()));
        let mut list = record.list;
        for (each, d, _) in &taken {
            list = self.without_entry(node, list, *each);
            if let Descriptor::Run(run) = d {
                self.edges.store_mut().release(run.extent);
            }
        }
        let list = reserved(label_bucket_list::add_mixed(
            &mut self.edges.lists_mut(),
            list,
            node,
            extent,
        ));
        self.set_label_bucket_list(node, record, (Some(list), labels));
        true
    }

    /// The keys of a node's buckets that a bulk load gathers into a mixed bucket, given each
    /// bucket's key and slots in key order: as [`Self::mix_fresh`] would have gathered them one
    /// edge at a time, the small buckets of labels without values, smallest first, up to
    /// [`mixed::LIMIT`] slots, when the node's list would crowd its record. None when fewer than
    /// two would go in.
    pub(in crate::graph) fn mixed_at_load(
        &self,
        buckets: &[(LabelBucketKey, usize)],
    ) -> Vec<LabelBucketKey> {
        let crowded = buckets.len() >= 3
            || (L::LAYOUT == RecordLayout::Inline
                && buckets
                    .windows(2)
                    .any(|pair| matches!(pair, [(a, _), (b, _)] if a.label != b.label)));
        if !crowded {
            return Vec::new();
        }
        let limit = usize::try_from(mixed::LIMIT).unwrap_or(usize::MAX);
        let mut small: Vec<(LabelBucketKey, usize)> = buckets
            .iter()
            .filter(|(key, slots)| *slots <= limit && self.widths.schema(key.label).is_none())
            .copied()
            .collect();
        small.sort_unstable_by_key(|&(key, slots)| (slots, key));
        let mut held = 0;
        let taken: Vec<LabelBucketKey> = small
            .into_iter()
            .take_while(|(_, slots)| {
                held += slots;
                held <= limit
            })
            .map(|(key, _)| key)
            .collect();
        if taken.len() < 2 { Vec::new() } else { taken }
    }

    /// The slots of a new bucket a mixed bucket can take: a plain tiny one's.
    fn mixable(&self, bucket: &LabelBucket) -> Option<Vec<Slot>> {
        if bucket.header.is_some() || bucket.values.is_some() {
            return None;
        }
        match bucket.slots {
            d @ Descriptor::Tiny(_) => mixed::mixable_slots(&d, &self.edges.store().pages()),
            Descriptor::Run(_) | Descriptor::Paged(_) | Descriptor::Mixed(_) => None,
        }
    }

    /// Whether a new bucket of `key` would crowd `node`'s `list`: a list without a mixed bucket that is
    /// not tiered and has two entries, or, in a record that holds entries of one label, one
    /// entry of another label.
    fn crowded(
        &self,
        (node, key): (NodeId, LabelBucketKey),
        list: Option<LabelBucketList<L>>,
    ) -> bool {
        let pages = self.edges.store().pages();
        if label_bucket_list::is_tiered(list)
            || label_bucket_list::mixed_of(&pages, node, list).is_some()
        {
            return false;
        }
        let mut entries = 0;
        let mut other_label = false;
        label_bucket_list::for_each(&pages, list, |each, _| {
            entries += 1;
            other_label |= each.label != key.label;
            ControlFlow::<()>::Continue(())
        });
        entries >= 2 || (L::LAYOUT == RecordLayout::Inline && other_label)
    }

    /// The small buckets of labels without values in `list`, smallest first, as many as a mixed
    /// bucket holds beside `beside` slots.
    fn small_buckets(&self, list: Option<LabelBucketList<L>>, beside: usize) -> Vec<Taken> {
        let pages = self.edges.store().pages();
        let mut all: Vec<Taken> = Vec::new();
        label_bucket_list::for_each(&pages, list, |key, listed| {
            if let Stored::Plain(d) = listed.stored()
                && self.widths.schema(key.label).is_none()
                && let Some(slots) = mixed::mixable_slots(&d, &pages)
            {
                all.push((key, d, slots));
            }
            ControlFlow::<()>::Continue(())
        });
        all.sort_unstable_by_key(|(key, _, slots)| (slots.len(), *key));
        let limit = usize::try_from(mixed::LIMIT).unwrap_or(usize::MAX);
        let mut held = beside;
        all.into_iter()
            .take_while(|(_, _, slots)| {
                held += slots.len();
                held <= limit
            })
            .collect()
    }

    /// `list` without `key`'s entry, which it has.
    fn without_entry(
        &mut self,
        node: NodeId,
        list: Option<LabelBucketList<L>>,
        key: LabelBucketKey,
    ) -> Option<LabelBucketList<L>> {
        let found = label_bucket_list::lookup(&self.edges.store().pages(), node, list, key);
        let (Some(list), Lookup::Present { entry, .. }) = (list, found) else {
            corrupt("a gathered bucket without its entry");
        };
        label_bucket_list::remove(&mut self.edges.lists_mut(), list, entry)
    }

    /// After an insert into `node`'s mixed bucket `view` (`was` its key's count before): a
    /// new key's label joins the record's filter, and past [`mixed::LIMIT`] slots the largest key
    /// moves out to a bucket of its own, where its list has room for one. Within the memory the
    /// half reserved: its header's page takes the moved key's run.
    pub(in crate::graph) fn settle_mixed(&mut self, node: NodeId, view: Mixed, was: u8) {
        if was == 0 {
            let record = self.record_of(node);
            self.set_label_bucket_list(node, record, (record.list, Labels::of(view.key().label)));
        }
        let pages = self.edges.store().pages();
        if mixed::stored(&pages, view.extent) > mixed::LIMIT {
            let largest = Image::read(&pages, view.extent).largest();
            if let Some(key) = largest {
                // A list without room keeps the key mixed: the bucket fills on, and once its
                // count is full, an insert fails (see `EdgeView::plan`).
                let _ = self.move_out(node, view.extent, key);
            }
        }
    }

    /// Moves `key` out of `node`'s mixed bucket in `extent` to a bucket of its own, its
    /// positions kept. Fails, changing nothing, when the list has no room for another entry.
    /// Within reserved memory: a run and a list entry.
    fn move_out(&mut self, node: NodeId, extent: Extent, key: LabelBucketKey) -> Result<(), Error> {
        let record = self.record_of(node);
        let pages = self.edges.store().pages();
        if !label_bucket_list::has_room(&pages, record.list, 1) {
            return Err(Error::TooManyLabelBuckets(node));
        }
        let Some((entry, _)) = label_bucket_list::mixed_of(&pages, node, record.list) else {
            corrupt("a mixed bucket without its entry");
        };
        let mut image = Image::read(&pages, extent);
        let labels = self.mixed_labels(node, record.list).with(key.label);
        let slots = image.take(key);
        let own = reserved(mixed::plain_of(&slots, self.edges.store_mut()));
        let mut list = record.list;
        if image.is_empty() {
            self.edges.store_mut().release(extent);
            if let Some(held) = list {
                list = label_bucket_list::remove(&mut self.edges.lists_mut(), held, entry);
            }
        } else if reserved(image.write_over(extent, self.edges.store_mut())) != extent {
            corrupt("a mixed bucket moved as it shrank");
        }
        let gap = match label_bucket_list::lookup(&self.edges.store().pages(), node, list, key) {
            Lookup::Absent { gap } | Lookup::Mixable { gap, .. } => gap,
            Lookup::Present { .. } => corrupt("a key both mixed and on its own"),
        };
        let list = reserved(label_bucket_list::add(
            &mut self.edges.lists_mut(),
            list,
            gap,
            (key, &Stored::Plain(own)),
        ));
        self.set_label_bucket_list(node, record, (Some(list), labels));
        Ok(())
    }

    /// Moves `key` out of `node`'s mixed bucket, if it is there, before it takes values.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`], or [`Error::TooManyLabelBuckets`] when the list has no room.
    #[cold]
    #[inline(never)]
    pub(in crate::graph) fn unmix(
        &mut self,
        node: NodeId,
        key: LabelBucketKey,
    ) -> Result<(), Error> {
        let record = self.record(node)?;
        let pages = self.edges.store().pages();
        let Lookup::Present { listed, .. } =
            label_bucket_list::lookup(&pages, node, record.list, key)
        else {
            return Ok(());
        };
        let Stored::Plain(Descriptor::Mixed(view)) = listed.stored() else {
            return Ok(());
        };
        self.edges.reserve(Writes::Halves {
            width: None,
            count: 1,
            batches: 0,
            lists: label_bucket_list::PAGES_PER_ADD,
        })?;
        self.move_out(node, view.extent, key)
    }

    /// The labels of `node`'s mixed bucket, if `list` has one: they join a record's filter when
    /// its list moves to the page store.
    #[inline]
    pub(in crate::graph) fn mixed_labels(
        &self,
        node: NodeId,
        list: Option<LabelBucketList<L>>,
    ) -> Labels {
        let pages = self.edges.store().pages();
        label_bucket_list::mixed_of(&pages, node, list)
            .map_or(Labels::NONE, |(_, extent)| labels_of(&pages, extent))
    }

    /// `node`'s record, which an admitted insert proved is there.
    fn record_of(&self, node: NodeId) -> Record<L> {
        self.record(node)
            .unwrap_or_else(|_| corrupt("an admitted node without its record"))
    }
}

/// The labels of the mixed bucket in `extent`, as a filter takes them.
#[cold]
#[inline(never)]
fn labels_of<M: Memory>(pages: &Pages<'_, M>, extent: Extent) -> Labels {
    mixed::labels(pages, extent)
        .into_iter()
        .fold(Labels::NONE, Labels::with)
}
