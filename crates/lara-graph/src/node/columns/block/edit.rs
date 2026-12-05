//! Changing one value of a block in place: overwriting it, adding it, or clearing it.
//!
//! A value the block's coding holds goes in place, the values after it moved one position up
//! (at most a page); so does a clear, the values after it moved down. Only a value the coding
//! cannot hold, or a block of wide values spread over a table, is stored anew from its entries.

use super::bits::{self, Bits};
use super::{Cell, Coding, Presence, bit_cell, int, marks_of, new_marks, numeric, rank};
use crate::bucket::values::{self, Plane};
use crate::id::Width;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{Extent, PageStore, Pages};
use alloc::vec::Vec;

/// What a write did to a block.
pub(crate) enum Written {
    /// The block's new cell.
    Cell(Option<Cell>),
    /// The block must be stored anew from its entries.
    Restore,
}

/// What clearing an id's value did to a block.
pub(crate) enum Cleared {
    /// The id held no value.
    Absent,
    /// The block's new cell.
    Cell(Option<Cell>),
    /// The block must be stored anew from its entries.
    Restore,
}

/// Gives `offset` the value `value` in place where the block's coding holds it. Allocates at
/// most a bitmap's extent and [`values::PAGES_PER_WRITE`] pages: callers reserve them.
pub(crate) fn set<M: Memory>(
    store: &mut PageStore<M>,
    cell: Option<Cell>,
    width: Width,
    (offset, value): (u16, &[u8]),
) -> Result<Written, WriteError> {
    let Some(cell) = cell else {
        let mut entries = super::Entries::default();
        entries.set(width, offset, value);
        return Ok(Written::Cell(super::store(store, &entries, width)?));
    };
    let n = if numeric(width) { int(value) } else { 0 };
    if !cell.coding.holds(cell.low, n) {
        return Ok(Written::Restore);
    }
    if let Some(at) = rank(&store.pages(), cell, offset) {
        return Ok(Written::Cell(Some(put(store, cell, width, at, value)?)));
    }
    let (plan, at) = admit(&store.pages(), cell, offset);
    let Some(opened) = open_gap(store, cell, width, at) else {
        return Ok(Written::Restore);
    };
    let values = opened?;
    let presence = match plan {
        Admit::Every => Presence::Every,
        Admit::New(marks) => Presence::Marked(new_marks(store, marks)?),
        Admit::Marked(extent, marks) => {
            store.write(extent.offset(), &marks.to_bytes(bits::BYTES));
            Presence::Marked(extent)
        }
    };
    let grown = Cell {
        presence,
        values,
        first: cell.first.min(offset),
        last: cell.last.max(offset),
        count: cell.count + 1,
        ..cell
    };
    Ok(Written::Cell(Some(put(store, grown, width, at, value)?)))
}

/// How the ids present take one more.
enum Admit {
    /// Still a run of ids.
    Every,
    /// A run no more: a new bitmap.
    New(Bits),
    /// The bitmap at the extent, with the bit set.
    Marked(Extent, Bits),
}

/// How the ids present take `offset`, and its rank among them.
fn admit<M: Memory>(view: &Pages<'_, M>, cell: Cell, offset: u16) -> (Admit, u32) {
    match cell.presence {
        Presence::Every if offset == cell.last + 1 => (Admit::Every, cell.count.into()),
        Presence::Every if offset + 1 == cell.first => (Admit::Every, 0),
        Presence::Every => {
            let mut marks = Bits::span(cell.first, cell.last);
            marks.set(offset);
            (Admit::New(marks), marks.rank(offset))
        }
        Presence::Marked(extent) => {
            let mut marks = marks_of(view, extent);
            marks.set(offset);
            (Admit::Marked(extent, marks), marks.rank(offset))
        }
    }
}

/// Writes `value`, which the coding holds, at `at`.
fn put<M: Memory>(
    store: &mut PageStore<M>,
    cell: Cell,
    width: Width,
    at: u32,
    value: &[u8],
) -> Result<Cell, WriteError> {
    let n = if numeric(width) { int(value) } else { 0 };
    let plane = match cell.coding {
        Coding::Same => Ok(cell.values),
        Coding::Bit => {
            let mut byte = [0u8];
            values::read(&store.pages(), cell.values, bit_cell(), at / 8, &mut byte);
            let [b] = byte;
            let bit = 1 << (at % 8);
            let next = if n > cell.low { b | bit } else { b & !bit };
            values::write(store, cell.values, bit_cell(), at / 8, &[next])
        }
        Coding::Bytes(bytes) => {
            let delta = (n - cell.low).to_le_bytes();
            let delta = delta.get(..usize::from(bytes)).unwrap_or(&[]);
            let cw = Width::new(u16::from(bytes)).unwrap_or(width);
            values::write(store, cell.values, cw, at, delta)
        }
        Coding::Whole => values::write(store, cell.values, width, at, value),
    };
    Ok(Cell {
        values: plane?,
        high: cell.high.max(n),
        ..cell
    })
}

/// Moves the values from `at` one position up, leaving `at` to be written; `None` for values
/// over a table, which do not move in place.
fn open_gap<M: Memory>(
    store: &mut PageStore<M>,
    cell: Cell,
    width: Width,
    at: u32,
) -> Option<Result<Plane, WriteError>> {
    let count = u32::from(cell.count);
    if at >= count {
        return Some(Ok(cell.values));
    }
    shift(store, cell, width, (at, count), Shift::Up)
}

/// Which way [`shift`] moves values.
#[derive(Clone, Copy)]
enum Shift {
    /// From `at` one position up.
    Up,
    /// From `at + 1` one position down, over `at`.
    Down,
}

/// Moves the values of positions `at..count` as `way` says, within the block's one run.
fn shift<M: Memory>(
    store: &mut PageStore<M>,
    cell: Cell,
    width: Width,
    (at, count): (u32, u32),
    way: Shift,
) -> Option<Result<Plane, WriteError>> {
    match (cell.coding, cell.values) {
        (Coding::Same, _) => Some(Ok(cell.values)),
        (_, Plane::Table { .. } | Plane::Beside { .. }) => None,
        (Coding::Bit, _) => {
            let stored = values::read_cells(
                &store.pages(),
                cell.values,
                bit_cell(),
                (0, count.div_ceil(8)),
            );
            let mut bits = Bits::from_bytes(&stored);
            let at = u16::try_from(at).unwrap_or(u16::MAX);
            match way {
                Shift::Up => bits.open(at),
                Shift::Down => bits.close(at),
            }
            let bytes = bits.to_bytes(bits::BYTES);
            let keep = match way {
                Shift::Up => (count + 1).div_ceil(8),
                Shift::Down => count.div_ceil(8),
            };
            let bytes = bytes
                .get(..usize::try_from(keep).unwrap_or(0))
                .unwrap_or(&[]);
            Some(values::write_cells(
                store,
                cell.values,
                bit_cell(),
                0,
                bytes,
            ))
        }
        (Coding::Bytes(_) | Coding::Whole, _) => {
            let cw = cell.coding.cell(width).unwrap_or(width);
            let (from, to) = match way {
                Shift::Up => (at, at + 1),
                Shift::Down => (at + 1, at),
            };
            let moved: Vec<u8> = values::read_cells(&store.pages(), cell.values, cw, (from, count));
            Some(values::write_cells(store, cell.values, cw, to, &moved))
        }
    }
}

/// Clears `offset`'s value in place: the values after it move down. Allocates at most a
/// bitmap's extent (a run split by the clear); callers reserve it.
pub(crate) fn clear<M: Memory>(
    store: &mut PageStore<M>,
    cell: Option<Cell>,
    width: Width,
    offset: u16,
) -> Result<Cleared, WriteError> {
    let Some(cell) = cell else {
        return Ok(Cleared::Absent);
    };
    let Some(at) = rank(&store.pages(), cell, offset) else {
        return Ok(Cleared::Absent);
    };
    if cell.count == 1 {
        super::release(store, Some(cell));
        return Ok(Cleared::Cell(None));
    }
    let count = u32::from(cell.count);
    let values = if at + 1 == count {
        cell.values
    } else {
        match shift(store, cell, width, (at, count), Shift::Down) {
            Some(shifted) => shifted?,
            None => return Ok(Cleared::Restore),
        }
    };
    let (presence, first, last) = match cell.presence {
        Presence::Every if offset == cell.first => (Presence::Every, offset + 1, cell.last),
        Presence::Every if offset == cell.last => (Presence::Every, cell.first, offset - 1),
        Presence::Every => {
            let mut marks = Bits::span(cell.first, cell.last);
            marks.unset(offset);
            (
                Presence::Marked(new_marks(store, marks)?),
                cell.first,
                cell.last,
            )
        }
        Presence::Marked(extent) => {
            let mut marks = marks_of(&store.pages(), extent);
            marks.unset(offset);
            store.write(extent.offset(), &marks.to_bytes(bits::BYTES));
            let first = marks.next_after(offset).filter(|_| offset == cell.first);
            let last = marks.last_before(offset).filter(|_| offset == cell.last);
            (
                Presence::Marked(extent),
                first.unwrap_or(cell.first),
                last.unwrap_or(cell.last),
            )
        }
    };
    Ok(Cleared::Cell(Some(Cell {
        presence,
        values,
        first,
        last,
        count: cell.count - 1,
        ..cell
    })))
}
