//! Appending at the end of a bucket: a tiny bucket becomes a run, a run grows a class or becomes
//! the first data page, a paged bucket fills its last page or opens a new one.

use super::{byte_len, narrow, position, slot_offset, stored_u32};
use crate::bucket::descriptor::{
    Descriptor, LISTED_BYTES, ListedGrowth, Moving, PACKED_SLOTS, Paged, Run, Slot, Tiny, run_class,
};
use crate::bucket::paged;
use crate::id::{NodeId, Position, Width};
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::PageStore;
use crate::store::units::Overflow;

// --- runs --------------------------------------------------------------------------------------

#[inline]
pub(super) fn tiny_to_run<M: Memory>(
    tiny: Tiny,
    edge: Slot,
    store: &mut PageStore<M>,
) -> Result<(Descriptor, Position), WriteError> {
    let held = tiny.slots().len();
    let run = run_of_tiny(tiny, Some(edge), store)?;
    Ok((Descriptor::Run(run), position(held)))
}

/// A run of a packed bucket's slots, as another bucket joins it in its node's record and the
/// record no longer has room for them.
pub(crate) fn moved_out<M: Memory>(
    tiny: Tiny,
    store: &mut PageStore<M>,
) -> Result<Descriptor, WriteError> {
    run_of_tiny(tiny, None, store).map(Descriptor::Run)
}

/// A new run of `tiny`'s slots, then `edge`.
fn run_of_tiny<M: Memory>(
    tiny: Tiny,
    edge: Option<Slot>,
    store: &mut PageStore<M>,
) -> Result<Run, WriteError> {
    let held = tiny.slots().len();
    let stored = held + usize::from(edge.is_some());
    let extent = store.allocate(run_class(stored_u32(stored), None))?;
    let mut bytes = [0u8; (PACKED_SLOTS + 1) * 4];
    for (dst, slot) in bytes
        .as_chunks_mut::<4>()
        .0
        .iter_mut()
        .zip(tiny.slots().iter().chain(edge.as_ref()))
    {
        *dst = slot.encode();
    }
    store.write(extent.offset(), bytes.get(..stored * 4).unwrap_or(&bytes));
    let live = Descriptor::Tiny(tiny).live() + u32::from(edge.is_some());
    Ok(Run {
        extent,
        stored: narrow(stored_u32(stored)),
        live: narrow(live),
        values: None,
    })
}

/// Moves the bucket `growth` names to a new extent of its class with an edge to `target` after
/// its slots, as the listed descriptor's bytes describe it; returns the listed descriptor after.
/// One allocation, before anything changes: a failure leaves nothing behind.
#[inline]
pub(crate) fn move_listed<M: Memory>(
    growth: ListedGrowth,
    target: NodeId,
    store: &mut PageStore<M>,
) -> Result<[u8; LISTED_BYTES], WriteError> {
    let extent = store.allocate(growth.class())?;
    let [s0, s1, s2, s3] = Slot::Live(target).encode();
    match growth.moving() {
        Moving::Tiny([w0, w1, w2, w3, w4, w5, w6, w7]) => store.write(
            extent.offset(),
            &[w0, w1, w2, w3, w4, w5, w6, w7, s0, s1, s2, s3],
        ),
        Moving::Run(from) => {
            let stored = growth.position().index();
            store.copy(from.offset(), extent.offset(), byte_len(stored));
            store.write(slot_offset(extent.offset(), stored), &[s0, s1, s2, s3]);
            store.release(from);
        }
    }
    Ok(growth.listed(extent))
}

#[inline]
pub(super) fn run_append<M: Memory>(
    run: Run,
    target: NodeId,
    store: &mut PageStore<M>,
) -> Result<(Descriptor, Position), WriteError> {
    let edge = Slot::Live(target);
    let stored = u32::from(run.stored);
    let live = run.live + 1;
    let next = Run {
        stored: run.stored + 1,
        live,
        ..run
    };
    if stored < run.capacity() {
        store.write(slot_offset(run.extent.offset(), stored), &edge.encode());
        return Ok((Descriptor::Run(next), Position::new(stored)));
    }
    if run.can_grow() {
        // Move to the next class. One allocation: a failure leaves nothing behind.
        let extent = store.allocate(run_class(stored + 1, run.width()))?;
        let grown = Run { extent, ..next };
        store.copy(run.extent.offset(), extent.offset(), byte_len(stored));
        store.write(slot_offset(extent.offset(), stored), &edge.encode());
        if let Some(width) = run.width() {
            store.copy(
                run.cells_offset(),
                grown.cells_offset(),
                cells_len(stored, width),
            );
        }
        store.release(run.extent);
        return Ok((Descriptor::Run(grown), Position::new(stored)));
    }
    if run.values.is_some() {
        corrupt("a full run with values beside its slots");
    }
    // A full page: it becomes data page 0 as it is, and the new edge opens page 1.
    let tombstones = narrow(stored - u32::from(run.live));
    let paged = paged::start_from_run(
        store,
        run.extent,
        tombstones,
        &edge.encode(),
        u32::from(live),
    )?;
    Ok((Descriptor::Paged(paged), Position::new(stored)))
}

/// Bytes of `cells` values of `width`.
pub(super) fn cells_len(cells: u32, width: Width) -> usize {
    usize::try_from(cells * u32::from(width.get())).unwrap_or_else(|_| corrupt("cells length"))
}

// --- pages -------------------------------------------------------------------------------------

pub(super) fn paged_append<M: Memory>(
    paged: Paged,
    target: NodeId,
    store: &mut PageStore<M>,
) -> Result<(Descriptor, Position), WriteError> {
    let live = paged
        .live
        .checked_add(1)
        .ok_or(WriteError::Overflow(Overflow))?;
    paged
        .stored
        .checked_add(1)
        .ok_or(WriteError::Overflow(Overflow))?;
    let at = Position::new(paged.stored);
    let next = paged::append_at(store, &paged, Slot::Live(target).encode(), live)?;
    Ok((Descriptor::Paged(next), at))
}
