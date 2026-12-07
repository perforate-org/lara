//! Building one label bucket whole from its halves in position order: a bulk load's.

use crate::bucket::descriptor::{
    self, Beside, Descriptor, PAGE_SLOTS, Paged, Room, Run, Slot, Tiny,
};
use crate::bucket::paged;
use crate::bucket::slots;
use crate::bucket::store::BucketStore;
use crate::bucket::stored::Stored;
use crate::bucket::target_index::{self, BLOCK, Change};
use crate::bucket::values::{self, Plane};
use crate::bucket::{Index, LabelBucket, Migration, Schema, Values};
use crate::error::Error;
use crate::id::{NodeId, Width};
use crate::store::memory::Memory;
use crate::store::page_store::{ByteClass, PageStore};
use crate::store::units::ByteOffset;
use alloc::vec::Vec;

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
        let mut bucket = self.build_slots(halves, count, beside)?;
        match (bucket.cells(), schema) {
            (Some(cells), _) => {
                let bytes: Vec<u8> = halves
                    .iter()
                    .flat_map(|half| value(half).iter().copied())
                    .collect();
                if let (Descriptor::Run(run), Plane::Beside { .. }) = (bucket.slots, cells.plane) {
                    self.store.write(run.cells_offset(), &bytes);
                }
            }
            (None, Some(schema)) => {
                let plane = self.build_values(halves, &value, schema.width)?;
                bucket.values = Some(Values {
                    plane,
                    width: schema.width,
                    version: schema.version,
                    migration: Migration::Idle,
                });
            }
            (None, None) => {}
        }
        if bucket.slots.indexed_end().is_some() {
            self.build_target_index(&mut bucket, halves, count)?;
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
    ) -> Result<LabelBucket, Error> {
        if count <= PAGE_SLOTS {
            let extent = self
                .store
                .allocate(descriptor::run_class(count, beside.map(|b| b.width)))?;
            write_halves(self.store, extent.offset(), halves);
            Ok(LabelBucket::plain(Descriptor::Run(Run {
                extent,
                stored: slots::narrow(count),
                live: slots::narrow(count),
                values: beside,
            })))
        } else {
            let paged = self.build_paged(halves)?;
            Ok(LabelBucket::plain(Descriptor::Paged(paged)))
        }
    }

    /// Writes each half's edge value at its position, a value page at a time: one walk to the
    /// page and one write for its cells, not one of each per value.
    fn build_values<'e, H: BuiltHalf>(
        &mut self,
        halves: &[H],
        value: &impl Fn(&H) -> &'e [u8],
        width: Width,
    ) -> Result<Plane, Error> {
        let per_page = usize::try_from(values::cells_per_page(width)).unwrap_or(1);
        let mut cells = Vec::with_capacity(per_page * usize::from(width.get()));
        let mut plane = Plane::Empty;
        for (page, chunk) in (0u32..).zip(halves.chunks(per_page)) {
            cells.clear();
            for half in chunk {
                cells.extend_from_slice(value(half));
            }
            let first = page
                .checked_mul(values::cells_per_page(width))
                .ok_or(Error::AddressSpaceExhausted)?;
            plane = values::write_cells(self.store, plane, width, first, &cells)?;
        }
        Ok(plane)
    }

    /// Builds the target index of a paged bucket over its full blocks.
    #[expect(
        clippy::indexing_slicing,
        reason = "positions stay below the slot count"
    )]
    fn build_target_index<H: BuiltHalf>(
        &mut self,
        bucket: &mut LabelBucket,
        halves: &[H],
        count: u32,
    ) -> Result<(), Error> {
        let end = count / BLOCK * BLOCK;
        if end == 0 {
            return Ok(());
        }
        let changes: Vec<Change> = (0..end)
            .map(|at| Change {
                key: (
                    halves[usize::try_from(at).unwrap_or(0)].target().index(),
                    at / BLOCK,
                ),
                delta: 1,
            })
            .collect();
        let plan = target_index::plan(&self.store.pages(), None, &changes);
        self.store.reserve(plan.pages())?;
        bucket.index = Index::of(target_index::commit(self.store, plan)?);
        Ok(())
    }

    /// A paged bucket of more than a page of halves: the first page becomes data page 0 as a full
    /// run would, and each further page of halves a data page after it.
    #[expect(
        clippy::indexing_slicing,
        reason = "a paged bucket holds more than a page of halves"
    )]
    fn build_paged<H: BuiltHalf>(&mut self, halves: &[H]) -> Result<Paged, Error> {
        let count = u32::try_from(halves.len()).map_err(|_| Error::AddressSpaceExhausted)?;
        let page_slots = usize::try_from(PAGE_SLOTS).unwrap_or(1024);
        let first = self.store.allocate(ByteClass::PAGE)?;
        write_halves(self.store, first.offset(), &halves[..page_slots]);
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

/// Writes `halves` as live slots at `at`, encoding only the bytes they take: a short run does
/// not pay for a page-sized buffer.
fn write_halves<M: Memory, H: BuiltHalf>(store: &mut PageStore<M>, at: ByteOffset, halves: &[H]) {
    let mut bytes = Vec::with_capacity(halves.len() * 4);
    for half in halves {
        bytes.extend_from_slice(&Slot::Live(half.target()).encode());
    }
    store.write(at, &bytes);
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
