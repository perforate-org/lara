//! Building one label bucket whole from its halves in position order: a bulk load's.

use crate::bucket::descriptor::{
    self, Beside, Descriptor, PAGE_SLOTS, Paged, Room, Run, Slot, Tiny,
};
use crate::bucket::paged;
use crate::bucket::slots;
use crate::bucket::store::BucketStore;
use crate::bucket::stored::Stored;
use crate::bucket::target_index::{self, BLOCK, Change, Plan};
use crate::bucket::values::{self, Plane};
use crate::bucket::{Index, LabelBucket, Migration, Schema, Values};
use crate::error::Error;
use crate::id::{NodeId, Width};
use crate::store::memory::Memory;
use crate::store::page_store::ByteClass;
use alloc::vec::Vec;

/// Buffers a bulk build encodes slots and values into before writing them, kept from one bucket
/// to the next so that building many small buckets does not allocate for each; and the plans of
/// the indexes it builds, when they were made beforehand.
#[derive(Default)]
pub(crate) struct BuildBuffers {
    slots: Vec<u8>,
    values: Vec<u8>,
    /// Made beforehand, last first: one for each bucket built that has an index, in the order
    /// built. Empty when each is made as its bucket is built.
    plans: Vec<Plan>,
}

impl BuildBuffers {
    /// Buffers for a build that takes the indexes' plans from `plans`, one for each bucket built
    /// that has an index, in the order built: [`index_plan`] of its halves.
    #[cfg(feature = "parallel")]
    pub(crate) fn planned(mut plans: Vec<Plan>) -> Self {
        plans.reverse();
        Self {
            plans,
            ..Self::default()
        }
    }

    /// `halves` encoded as live slots.
    fn slots_of<H: BuiltHalf>(&mut self, halves: &[H]) -> &[u8] {
        self.slots.clear();
        self.slots.reserve(halves.len() * 4);
        for half in halves {
            self.slots
                .extend_from_slice(&Slot::Live(half.target()).encode());
        }
        &self.slots
    }

    /// The values of `halves`, one after another.
    fn values_of<'e, H>(&mut self, halves: &[H], value: &impl Fn(&H) -> &'e [u8]) -> &[u8] {
        self.values.clear();
        for half in halves {
            self.values.extend_from_slice(value(half));
        }
        &self.values
    }

    /// The plan of the index of the bucket of `halves`, when it has one: the next made
    /// beforehand, or else made now.
    fn index_plan<H: BuiltHalf>(&mut self, halves: &[H]) -> Option<Plan> {
        if !has_index(halves) {
            return None;
        }
        self.plans.pop().or_else(|| index_plan(halves))
    }
}

/// Whether a bucket of `halves` built whole has a target index: one large enough.
pub(crate) fn has_index<H>(halves: &[H]) -> bool {
    u32::try_from(halves.len()).is_ok_and(|count| descriptor::indexed_end(count).is_some())
}

/// The plan of the target index of a bucket of `halves` built whole, over its full blocks; `None`
/// when it has none. It reads nothing, so builds can make it beforehand, apart from the store.
pub(crate) fn index_plan<H: BuiltHalf>(halves: &[H]) -> Option<Plan> {
    let end = descriptor::indexed_end(u32::try_from(halves.len()).ok()?)?;
    let indexed = halves.get(..usize::try_from(end).ok()?)?;
    Some(target_index::plan_new(&new_postings(indexed)))
}

/// A half a bulk build puts in a bucket: the node its entry points at.
pub(crate) trait BuiltHalf {
    fn target(&self) -> NodeId;
}

impl<M: Memory> BucketStore<'_, M> {
    /// Writes a bucket of `halves`, with `value` of each when the label has a `width`, and
    /// returns its list entry: tiny when `room`, where it will be held, has room for its slots.
    pub(crate) fn build_bucket<'e, H: BuiltHalf>(
        &mut self,
        halves: &[H],
        (schema, room): (Option<Schema>, Room),
        value: impl Fn(&H) -> &'e [u8],
        buffers: &mut BuildBuffers,
    ) -> Result<Stored, Error> {
        let width = schema.map(|s| s.width);
        let count = u32::try_from(halves.len()).map_err(|_| Error::AddressSpaceExhausted)?;
        if width.is_none() && halves.len() <= room.slots() {
            return Ok(tiny_bucket(halves, room));
        }
        // A small enough bucket keeps its values beside its slots; others in a value plane.
        let beside = schema
            .filter(|s| descriptor::beside(s.width) && count <= descriptor::max_beside(s.width))
            .map(|s| Beside::new(s.width, s.version));
        let mut bucket = self.build_slots(halves, count, beside, buffers)?;
        match (bucket.cells(), schema) {
            (Some(cells), _) => {
                if let (Descriptor::Run(run), Plane::Beside { .. }) = (bucket.slots, cells.plane) {
                    let bytes = buffers.values_of(halves, &value);
                    self.store.write(run.cells_offset(), bytes);
                }
            }
            (None, Some(schema)) => {
                let plane = self.build_values(halves, (&value, schema.width), buffers)?;
                bucket.values = Some(Values {
                    plane,
                    width: schema.width,
                    version: schema.version,
                    migration: Migration::Idle,
                });
            }
            (None, None) => {}
        }
        if let Some(plan) = buffers.index_plan(halves) {
            self.store.reserve(plan.pages())?;
            bucket.index = Index::of(target_index::commit(self.store, plan)?);
        }
        if bucket.extended() {
            let header = self.store.allocate(crate::bucket::stored::HEADER_CLASS)?;
            bucket.header = Some(header);
            bucket.write_header(self.store);
        }
        Ok(bucket.stored())
    }

    /// Writes the slots of a bucket too large to be tiny: one run (with room for values of
    /// `beside` beside them if set), or pages.
    fn build_slots<H: BuiltHalf>(
        &mut self,
        halves: &[H],
        count: u32,
        beside: Option<Beside>,
        buffers: &mut BuildBuffers,
    ) -> Result<LabelBucket, Error> {
        if count <= PAGE_SLOTS {
            let extent = self
                .store
                .allocate(descriptor::run_class(count, beside.map(|b| b.width)))?;
            self.store.write(extent.offset(), buffers.slots_of(halves));
            Ok(LabelBucket::plain(Descriptor::Run(Run {
                extent,
                stored: slots::narrow(count),
                live: slots::narrow(count),
                values: beside,
            })))
        } else {
            let paged = self.build_paged(halves, buffers)?;
            Ok(LabelBucket::plain(Descriptor::Paged(paged)))
        }
    }

    /// Writes each half's edge value at its position, a value page at a time: one walk to the
    /// page and one write for its cells, not one of each per value.
    fn build_values<'e, H: BuiltHalf>(
        &mut self,
        halves: &[H],
        (value, width): (&impl Fn(&H) -> &'e [u8], Width),
        buffers: &mut BuildBuffers,
    ) -> Result<Plane, Error> {
        let per_page = usize::try_from(values::cells_per_page(width)).unwrap_or(1);
        let mut plane = Plane::Empty;
        for (page, chunk) in (0u32..).zip(halves.chunks(per_page)) {
            let first = page
                .checked_mul(values::cells_per_page(width))
                .ok_or(Error::AddressSpaceExhausted)?;
            let cells = buffers.values_of(chunk, value);
            plane = values::write_cells(self.store, plane, width, first, cells)?;
        }
        Ok(plane)
    }

    /// A paged bucket of more than a page of halves: the first page becomes data page 0 as a full
    /// run would, and each further page of halves a data page after it.
    #[expect(
        clippy::indexing_slicing,
        reason = "a paged bucket holds more than a page of halves"
    )]
    fn build_paged<H: BuiltHalf>(
        &mut self,
        halves: &[H],
        buffers: &mut BuildBuffers,
    ) -> Result<Paged, Error> {
        let count = u32::try_from(halves.len()).map_err(|_| Error::AddressSpaceExhausted)?;
        let page_slots = usize::try_from(PAGE_SLOTS).unwrap_or(1024);
        let first = self.store.allocate(ByteClass::PAGE)?;
        self.store
            .write(first.offset(), buffers.slots_of(&halves[..page_slots]));
        let mut rest = halves[page_slots..].chunks(page_slots);
        let mut bytes = [0u8; 4096];
        let second = rest.next().unwrap_or_default();
        let len = encode_halves(second, &mut bytes);
        let mut paged = paged::start_from_run(self.store, first, 0, &bytes[..len], count)?;
        for page in rest {
            let len = encode_halves(page, &mut bytes);
            paged = paged::append_page_of(self.store, &paged, &bytes[..len], count)?;
        }
        Ok(paged)
    }
}

/// A bucket of halves without values that `room` holds, held inline.
fn tiny_bucket<H: BuiltHalf>(halves: &[H], room: Room) -> Stored {
    let mut tiny = Tiny::EMPTY.in_room(room);
    for half in halves {
        tiny = tiny.push(Slot::Live(half.target()));
    }
    LabelBucket::plain(Descriptor::Tiny(tiny)).stored()
}

/// The postings of a new index over `halves`, each a block's whole: sorted, one per target and
/// block with its count. Sorted as single words, which is several times cheaper than sorting the
/// changes themselves.
fn new_postings<H: BuiltHalf>(halves: &[H]) -> Vec<Change> {
    let blocks = (0u32..).map(|at| at / BLOCK);
    let mut keys: Vec<u64> = halves
        .iter()
        .zip(blocks)
        .map(|(half, block)| u64::from(half.target().index()) << 32 | u64::from(block))
        .collect();
    if !keys.is_sorted() {
        keys.sort_unstable();
    }
    let mut postings: Vec<Change> = Vec::with_capacity(keys.len());
    for key in keys {
        // Both halves fit: the conversions cannot fail.
        let key = (
            u32::try_from(key >> 32).unwrap_or(u32::MAX),
            u32::try_from(key & u64::from(u32::MAX)).unwrap_or(u32::MAX),
        );
        match postings.last_mut() {
            Some(last) if last.key == key => last.delta += 1,
            Some(_) | None => postings.push(Change { key, delta: 1 }),
        }
    }
    postings
}

/// Encodes at most a page of `halves` as live slots into `bytes`. Returns the bytes used.
#[expect(
    clippy::indexing_slicing,
    reason = "one page of slots bounds the slice"
)]
fn encode_halves<H: BuiltHalf>(halves: &[H], bytes: &mut [u8; 4096]) -> usize {
    let len = halves.len() * 4;
    for (dst, half) in bytes[..len].as_chunks_mut::<4>().0.iter_mut().zip(halves) {
        *dst = Slot::Live(half.target()).encode();
    }
    len
}
