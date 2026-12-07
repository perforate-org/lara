//! A block of a node column: the values of [`BLOCK_NODES`] consecutive node ids.
//!
//! A block keeps only its present values, in id order, and three facts that make them small:
//! which ids hold a value (an id range, or a bitmap when there are holes), the smallest and the
//! largest value, and how few bytes tell a value from the smallest (as Data Blocks does: a byte
//! count, not a bit count, so that one value is one aligned read and can be rewritten in place).
//! Values up to eight bytes are compared as big-endian unsigned integers, so order-preserving
//! encodings of numbers, dates and timestamps shrink to the bytes their spread needs. Wider values
//! are kept whole.
//!
//! # Cell
//!
//! The column's block plane holds one cell per block (see `super`), zeros for a block without
//! values.
//!
//! ```text
//! ---------------------------------------- <- Byte 0
//! Kind                            ↕ 1 byte    (0 empty, 1 every id in first..=last, 2 marked)
//! ----------------------------------------
//! Coding                          ↕ 1 byte    (0 same, 1 bit, 2..=9 bytes 1..=8, 10 whole)
//! ----------------------------------------
//! Values plane root               ↕ 7 bytes   (see `crate::bucket::values`)
//! ----------------------------------------
//! Marks extent                    ↕ 6 bytes   (a 64-byte bitmap of the ids present; kind 2)
//! ----------------------------------------
//! First id present, in the block  ↕ 2 bytes
//! ----------------------------------------
//! Last id present, in the block   ↕ 2 bytes
//! ----------------------------------------
//! Values present                  ↕ 2 bytes
//! ----------------------------------------
//! Smallest value                  ↕ 8 bytes   (values up to eight bytes; else zero)
//! ----------------------------------------
//! Largest value                   ↕ 8 bytes   (at least every value present)
//! ----------------------------------------
//! Reserved space                  ↕ 3 bytes
//! ----------------------------------------
//! ```
//!
//! # Values
//!
//! The k-th present value is at position k of the values plane: nothing for `same` (every value
//! is the smallest), bit k of the plane's bytes for `bit` (the value less the smallest, 0 or 1),
//! a cell of 1 to 8 bytes for `bytes` (the value less the smallest, little-endian), and the whole
//! value for `whole`. A block of values up to eight bytes thus fits one extent of a page.

use crate::bucket::values::{self, Plane, ROOT_BYTES};
use crate::id::Width;
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, EXTENT_BYTES, Extent, PageStore, Pages};
use alloc::vec::Vec;
use bits::Bits;
pub(crate) use coding::int;
use coding::{Coding, numeric, put_int};
use core::ops::ControlFlow;

mod bits;
mod coding;
mod edit;
mod visit;

pub(crate) use edit::{Cleared, Written, clear, set};
pub(crate) use visit::{Decoded, visit};

/// Node ids per block.
pub(crate) const BLOCK_NODES: u32 = 512;
/// [`BLOCK_NODES`] as a length.
const BLOCK_LEN: usize = 512;
const _: () = assert!(BLOCK_NODES == 512 && BLOCK_LEN == bits::BYTES * 8);
/// Bytes of a block's cell.
pub(crate) const CELL_BYTES: usize = 40;
/// A cell as a value width.
pub(crate) const CELL: Width = match Width::new(40) {
    Some(width) => width,
    None => panic!("a cell is forty bytes"),
};
/// Pages one block's values can take, apart from its plane's nodes: a page for values up to
/// eight bytes, else a page per `⌊4096 / width⌋` of them.
fn value_pages(width: Width) -> u32 {
    BLOCK_NODES.div_ceil(values::cells_per_page(width))
}

/// Pages storing one block can take: its bitmap's page, its values' pages and a plane's nodes.
pub(crate) fn pages_per_block(width: Width) -> u32 {
    1 + value_pages(width) + values::PAGES_PER_WRITE
}

const _: () = assert!(ROOT_BYTES == 7 && EXTENT_BYTES == 6);

const KIND_EVERY: u8 = 1;
const KIND_MARKED: u8 = 2;
/// Which of a block's ids hold a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Presence {
    /// Every id from the first to the last.
    Every,
    /// Those whose bit is set in the bitmap at the extent.
    Marked(Extent),
}

/// A block with values, as its cell tells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Cell {
    presence: Presence,
    coding: Coding,
    values: Plane,
    /// The first and last ids present, as offsets in the block.
    first: u16,
    last: u16,
    count: u16,
    /// The smallest value and a bound at least the largest, as integers; zero for values wider
    /// than eight bytes.
    low: u64,
    high: u64,
}

impl Cell {
    /// As the module's Cell diagram shows.
    pub(crate) fn encode(cell: Option<Self>) -> [u8; CELL_BYTES] {
        let mut out = [0u8; CELL_BYTES];
        let Some(cell) = cell else {
            return out;
        };
        let (kind, marks) = match cell.presence {
            Presence::Every => (KIND_EVERY, [0; EXTENT_BYTES]),
            Presence::Marked(extent) => (KIND_MARKED, extent.encode()),
        };
        let parts: [&[u8]; 9] = [
            &[kind, cell.coding.code()],
            &cell.values.encode(),
            &marks,
            &cell.first.to_le_bytes(),
            &cell.last.to_le_bytes(),
            &cell.count.to_le_bytes(),
            &cell.low.to_le_bytes(),
            &cell.high.to_le_bytes(),
            &[0; 3],
        ];
        let mut at = 0;
        for part in parts {
            if let Some(dst) = out.get_mut(at..at + part.len()) {
                dst.copy_from_slice(part);
            }
            at += part.len();
        }
        out
    }

    /// The smallest value and a bound at least the largest, as integers; zeros for values wider
    /// than eight bytes.
    pub(crate) const fn bounds(&self) -> (u64, u64) {
        (self.low, self.high)
    }

    /// The block `bytes` describe: `None` when it has no values.
    pub(crate) fn decode(bytes: [u8; CELL_BYTES]) -> Option<Self> {
        let (head, rest) = bytes.split_first_chunk::<2>()?;
        let [kind, coding] = *head;
        let (root, rest) = rest.split_first_chunk::<ROOT_BYTES>()?;
        let (marks, rest) = rest.split_first_chunk::<EXTENT_BYTES>()?;
        let (first, rest) = rest.split_first_chunk::<2>()?;
        let (last, rest) = rest.split_first_chunk::<2>()?;
        let (count, rest) = rest.split_first_chunk::<2>()?;
        let (low, rest) = rest.split_first_chunk::<8>()?;
        let (high, _) = rest.split_first_chunk::<8>()?;
        let presence = match kind {
            0 => return None,
            KIND_EVERY => Presence::Every,
            KIND_MARKED => Presence::Marked(Extent::decode(*marks)),
            _ => corrupt("column block kind"),
        };
        Some(Self {
            presence,
            coding: Coding::decode(coding),
            values: Plane::decode(*root),
            first: u16::from_le_bytes(*first),
            last: u16::from_le_bytes(*last),
            count: u16::from_le_bytes(*count),
            low: u64::from_le_bytes(*low),
            high: u64::from_le_bytes(*high),
        })
    }
}

/// A block's present values, decoded: offsets in the block, ascending, and the values back to
/// back, `width` bytes each.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Entries {
    offsets: Vec<u16>,
    values: Vec<u8>,
}

impl Entries {
    /// How many values.
    pub(crate) fn len(&self) -> usize {
        self.offsets.len()
    }

    /// Each offset and its value.
    pub(crate) fn iter(&self, width: Width) -> impl ExactSizeIterator<Item = (u16, &[u8])> {
        let w = usize::from(width.get());
        self.offsets
            .iter()
            .copied()
            .zip(self.values.chunks_exact(w))
    }

    /// Gives `offset` the value `value`, adding it if absent.
    pub(crate) fn set(&mut self, width: Width, offset: u16, value: &[u8]) {
        let w = usize::from(width.get());
        match self.offsets.binary_search(&offset) {
            Ok(i) => {
                if let Some(dst) = self.values.get_mut(i * w..(i + 1) * w) {
                    dst.copy_from_slice(value);
                }
            }
            Err(i) => {
                self.offsets.insert(i, offset);
                let at = (i * w).min(self.values.len());
                self.values.splice(at..at, value.iter().copied());
            }
        }
    }

    /// Drops `offset`'s value; whether it had one.
    pub(crate) fn remove(&mut self, width: Width, offset: u16) -> bool {
        let w = usize::from(width.get());
        let Ok(i) = self.offsets.binary_search(&offset) else {
            return false;
        };
        self.offsets.remove(i);
        let at = (i * w).min(self.values.len());
        let end = (at + w).min(self.values.len());
        self.values.drain(at..end);
        true
    }
}

/// A block's cell with its bitmap, read once: ranks for many offsets without another read.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Ranked {
    cell: Cell,
    /// The ids present, for a marked block; empty otherwise.
    marks: Bits,
}

impl Ranked {
    /// `cell`, with its bitmap when it has one.
    pub(crate) fn of<M: Memory>(view: &Pages<'_, M>, cell: Cell) -> Self {
        let marks = match cell.presence {
            Presence::Every => Bits::default(),
            Presence::Marked(extent) => marks_of(view, extent),
        };
        Self { cell, marks }
    }

    pub(crate) const fn cell(&self) -> Cell {
        self.cell
    }

    /// How many values the block holds.
    pub(crate) fn count(&self) -> u32 {
        u32::from(self.cell.count)
    }

    /// As [`rank`], without a read.
    pub(crate) fn rank(&self, offset: u16) -> Option<u32> {
        let cell = &self.cell;
        if offset < cell.first || offset > cell.last {
            return None;
        }
        match cell.presence {
            Presence::Every => Some(u32::from(offset - cell.first)),
            Presence::Marked(_) => self.marks.get(offset).then(|| self.marks.rank(offset)),
        }
    }
}

/// The k-th present value's rank for `offset`, if it holds one.
pub(crate) fn rank<M: Memory>(view: &Pages<'_, M>, cell: Cell, offset: u16) -> Option<u32> {
    if offset < cell.first || offset > cell.last {
        return None;
    }
    match cell.presence {
        Presence::Every => Some(u32::from(offset - cell.first)),
        Presence::Marked(extent) => {
            let marks = marks_of(view, extent);
            marks.get(offset).then(|| marks.rank(offset))
        }
    }
}

/// The bitmap at `extent`.
fn marks_of<M: Memory>(view: &Pages<'_, M>, extent: Extent) -> Bits {
    let bytes: [u8; bits::BYTES] = view.read_array(extent.offset());
    Bits::from_bytes(&bytes)
}

/// Fills `out` (one width long) with the value at `rank`. Always inlined: left a call once
/// batch reads shared it, a batched read cost 6 % more.
#[expect(clippy::inline_always, reason = "measured: see the doc")]
#[inline(always)]
pub(crate) fn read<M: Memory>(
    view: &Pages<'_, M>,
    cell: Cell,
    width: Width,
    rank: u32,
    out: &mut [u8],
) {
    match cell.coding {
        Coding::Same => put_int(cell.low, out),
        Coding::Bit => {
            let mut byte = [0u8];
            values::read(view, cell.values, bit_cell(), rank / 8, &mut byte);
            put_int(cell.low + u64::from(byte[0] >> (rank % 8) & 1), out);
        }
        Coding::Bytes(n) => {
            let mut delta = [0u8; 8];
            let cw = Width::new(u16::from(n)).unwrap_or(CELL);
            if let Some(dst) = delta.get_mut(..usize::from(n)) {
                values::read(view, cell.values, cw, rank, dst);
            }
            put_int(cell.low + u64::from_le_bytes(delta), out);
        }
        Coding::Whole => values::read(view, cell.values, width, rank, out),
    }
}

/// A byte of bits as a plane's width.
fn bit_cell() -> Width {
    Width::new(1).unwrap_or(CELL)
}

/// Every present value of the block, decoded.
pub(crate) fn entries<M: Memory>(view: &Pages<'_, M>, cell: Option<Cell>, width: Width) -> Entries {
    let mut entries = Entries::default();
    if let Some(cell) = cell {
        visit(view, cell, width, &mut |offset, value| {
            entries.offsets.push(offset);
            entries.values.extend_from_slice(value);
            ControlFlow::<()>::Continue(())
        });
    }
    entries
}

/// Stores `entries` as a new block, allocating at most [`pages_per_block`] pages: callers reserve
/// them first. `None` when there are no values.
pub(crate) fn store<M: Memory>(
    store: &mut PageStore<M>,
    entries: &Entries,
    width: Width,
) -> Result<Option<Cell>, WriteError> {
    let (Some(&first), Some(&last)) = (entries.offsets.first(), entries.offsets.last()) else {
        return Ok(None);
    };
    let count = u16::try_from(entries.len()).unwrap_or_else(|_| corrupt("a block's count"));
    let presence = if usize::from(last - first) + 1 == entries.len() {
        Presence::Every
    } else {
        let mut marks = Bits::default();
        for &o in &entries.offsets {
            marks.set(o);
        }
        Presence::Marked(new_marks(store, marks)?)
    };
    let (low, high, coding) = if numeric(width) {
        let ints = entries.iter(width).map(|(_, v)| int(v));
        let (low, high) = ints.fold((u64::MAX, 0), |(l, h), n| (l.min(n), h.max(n)));
        (low, high, Coding::of_spread(low, high))
    } else {
        (0, 0, Coding::Whole)
    };
    let stored = store_values(store, entries, width, (low, coding));
    let values = match stored {
        Ok(plane) => plane,
        Err(error) => {
            if let Presence::Marked(extent) = presence {
                store.release(extent);
            }
            return Err(error);
        }
    };
    Ok(Some(Cell {
        presence,
        coding,
        values,
        first,
        last,
        count,
        low,
        high,
    }))
}

/// A new bitmap extent holding `marks`.
fn new_marks<M: Memory>(store: &mut PageStore<M>, marks: Bits) -> Result<Extent, WriteError> {
    let class = ByteClass::for_bytes(64).unwrap_or_else(|| corrupt("a 64-byte class"));
    let extent = store.allocate(class)?;
    store.write(extent.offset(), &marks.to_bytes(bits::BYTES));
    Ok(extent)
}

/// The values plane of `entries` in `coding` beside the smallest `low`.
fn store_values<M: Memory>(
    store: &mut PageStore<M>,
    entries: &Entries,
    width: Width,
    (low, coding): (u64, Coding),
) -> Result<Plane, WriteError> {
    match coding {
        Coding::Same => Ok(Plane::Empty),
        Coding::Bit | Coding::Bytes(_) => {
            let ints = entries.iter(width).map(|(_, v)| int(v));
            values::run_of(store, &coding.pack(ints, low))
        }
        Coding::Whole => {
            let w = usize::from(width.get());
            let per_page = usize::try_from(values::cells_per_page(width)).unwrap_or(1);
            let mut plane = Plane::Empty;
            for (page, chunk) in entries.values.chunks(per_page * w).enumerate() {
                let first = u32::try_from(page * per_page).unwrap_or(0);
                match values::write_cells(store, plane, width, first, chunk) {
                    Ok(next) => plane = next,
                    Err(error) => {
                        values::release(store, plane);
                        return Err(error);
                    }
                }
            }
            Ok(plane)
        }
    }
}

/// Releases a block's storage.
pub(crate) fn release<M: Memory>(store: &mut PageStore<M>, cell: Option<Cell>) {
    let Some(cell) = cell else {
        return;
    };
    if let Presence::Marked(extent) = cell.presence {
        store.release(extent);
    }
    values::release(store, cell.values);
}

/// Every extent a block owns, after checking that its cell describes its values: the count,
/// the first and last ids, and the bounds (test invariant checks).
#[cfg(test)]
pub(crate) fn checked_extents<M: Memory>(
    view: &Pages<'_, M>,
    cell: Cell,
    width: Width,
) -> Vec<Extent> {
    let entries = entries(view, Some(cell), width);
    assert_eq!(entries.len(), usize::from(cell.count), "block count");
    assert_eq!(entries.offsets.first(), Some(&cell.first), "block first id");
    assert_eq!(entries.offsets.last(), Some(&cell.last), "block last id");
    if numeric(width) {
        for (_, v) in entries.iter(width) {
            assert!(cell.low <= int(v) && int(v) <= cell.high, "block bounds");
        }
    } else {
        assert_eq!(cell.coding, Coding::Whole, "wide values are whole");
    }
    let mut out = values::extents(view, cell.values);
    if let Presence::Marked(extent) = cell.presence {
        out.push(extent);
    }
    out
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// A block's cell encodes to bytes that decode back to it.
    #[kani::proof]
    fn cells_round_trip() {
        let presence = if kani::any() {
            Presence::Every
        } else {
            Presence::Marked(Extent::decode(kani::any()))
        };
        let coding = match kani::any::<u8>() % 4 {
            0 => Coding::Same,
            1 => Coding::Bit,
            2 => Coding::Bytes(kani::any::<u8>() % 8 + 1),
            _ => Coding::Whole,
        };
        let cell = Cell {
            presence,
            coding,
            values: Plane::Run(Extent::decode(kani::any())),
            first: kani::any(),
            last: kani::any(),
            count: kani::any(),
            low: kani::any(),
            high: kani::any(),
        };
        assert_eq!(Cell::decode(Cell::encode(Some(cell))), Some(cell));
    }
}
