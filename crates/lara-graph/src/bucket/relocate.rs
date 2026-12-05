//! Moving a run's slots, and the values beside them, to another space: into a node's block, or
//! out of one into an extent of the run's own.

use crate::bucket::descriptor::{Run, SLOT_BYTES};
use crate::id::Width;
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, Home, PageStore, Space};

/// `run` with its stored slots, and their values beside them, copied to `to`, which holds at
/// least as many. The old space is the caller's to release. Within one page of copying.
pub(crate) fn moved_to<M: Memory>(run: Run, to: Space, store: &mut PageStore<M>) -> Run {
    let stored = u32::from(run.stored);
    let moved = Run { space: to, ..run };
    if moved.capacity() < stored {
        corrupt("a run moved into too little room");
    }
    let view = store.pages();
    let slots = view.read(run.space.offset(), len(stored * SLOT_BYTES));
    let cells = run
        .width()
        .map(|width: Width| view.read(run.cells_offset(), len(stored * u32::from(width.get()))));
    store.write(to.offset(), &slots);
    if let Some(cells) = cells {
        store.write(moved.cells_offset(), &cells);
    }
    moved
}

/// `run` in an extent of its own: a run in a block moves out to the smallest class that holds
/// its space. One allocation, so a failure leaves nothing behind.
pub(crate) fn owned<M: Memory>(run: Run, store: &mut PageStore<M>) -> Result<Run, WriteError> {
    if run.space.home() == Home::Own {
        return Ok(run);
    }
    let class = ByteClass::for_bytes(run.space.len())
        .unwrap_or_else(|| corrupt("a run in a block past a page"));
    let extent = store.allocate(class)?;
    Ok(moved_to(run, Space::own(extent), store))
}

/// `bytes` as a read's length.
fn len(bytes: u32) -> usize {
    usize::try_from(bytes).unwrap_or_else(|_| corrupt("a run's length"))
}
