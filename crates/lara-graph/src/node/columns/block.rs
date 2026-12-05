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
use alloc::vec;
use alloc::vec::Vec;
use bits::Bits;
use core::ops::ControlFlow;

mod bits;
mod edit;

pub(crate) use edit::{Cleared, Written, clear, set};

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
/// The widest value compared as an integer.
const NUMERIC_BYTES: u16 = 8;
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
const CODING_SAME: u8 = 0;
const CODING_BIT: u8 = 1;
const CODING_BYTES: u8 = 2;
const CODING_WHOLE: u8 = 10;

/// Which of a block's ids hold a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Presence {
    /// Every id from the first to the last.
    Every,
    /// Those whose bit is set in the bitmap at the extent.
    Marked(Extent),
}

/// How a block stores its values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Coding {
    /// All equal the smallest: nothing stored.
    Same,
    /// The smallest or one more: a bit each.
    Bit,
    /// The value less the smallest in this many bytes, 1 to 8.
    Bytes(u8),
    /// The value itself, for values wider than eight bytes.
    Whole,
}

impl Coding {
    /// The values plane's cell width, if values are stored.
    fn cell(self, width: Width) -> Option<Width> {
        match self {
            Self::Same => None,
            Self::Bit => Width::new(1),
            Self::Bytes(n) => Width::new(u16::from(n)),
            Self::Whole => Some(width),
        }
    }

    fn code(self) -> u8 {
        match self {
            Self::Same => CODING_SAME,
            Self::Bit => CODING_BIT,
            Self::Bytes(n) => CODING_BYTES + n - 1,
            Self::Whole => CODING_WHOLE,
        }
    }

    fn decode(code: u8) -> Self {
        match code {
            CODING_SAME => Self::Same,
            CODING_BIT => Self::Bit,
            CODING_WHOLE => Self::Whole,
            n if (CODING_BYTES..CODING_BYTES + 8).contains(&n) => Self::Bytes(n - CODING_BYTES + 1),
            _ => corrupt("column block coding"),
        }
    }

    /// Whether `n` (a value as an integer) is stored in this coding beside the smallest `low`.
    fn holds(self, low: u64, n: u64) -> bool {
        let Some(spread) = n.checked_sub(low) else {
            return false;
        };
        match self {
            Self::Same => spread == 0,
            Self::Bit => spread <= 1,
            Self::Bytes(bytes) => bytes >= 8 || spread >> (8 * u32::from(bytes)) == 0,
            Self::Whole => true,
        }
    }

    /// The narrowest coding of values from `low` to `high`.
    fn of_spread(low: u64, high: u64) -> Self {
        match high - low {
            0 => Self::Same,
            1 => Self::Bit,
            spread => {
                let bits = u64::BITS - spread.leading_zeros();
                Self::Bytes(u8::try_from(bits.div_ceil(8)).unwrap_or(8))
            }
        }
    }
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

/// A value up to eight bytes as a big-endian unsigned integer.
pub(crate) fn int(value: &[u8]) -> u64 {
    let mut be = [0u8; 8];
    if let Some(dst) = be.get_mut(8usize.saturating_sub(value.len())..) {
        dst.copy_from_slice(value.get(..dst.len()).unwrap_or(&[]));
    }
    u64::from_be_bytes(be)
}

/// Writes `n` big-endian into `out`, whose length is the value's width.
fn put_int(n: u64, out: &mut [u8]) {
    let be = n.to_be_bytes();
    if let Some(src) = be.get(8usize.saturating_sub(out.len())..) {
        out.copy_from_slice(src);
    }
}

/// Whether values of `width` are compared as integers.
fn numeric(width: Width) -> bool {
    width.get() <= NUMERIC_BYTES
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
    pub(crate) fn iter(&self, width: Width) -> impl Iterator<Item = (u16, &[u8])> {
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

/// Fills `out` (one width long) with the value at `rank`.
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

/// Calls `f` with each present value's offset and bytes, ascending, until it breaks; returns
/// the break value. Reads the block's bitmap and its values once.
pub(crate) fn visit<M: Memory, B>(
    view: &Pages<'_, M>,
    cell: Cell,
    width: Width,
    f: &mut impl FnMut(u16, &[u8]) -> ControlFlow<B>,
) -> Option<B> {
    let mut offsets = [0u16; BLOCK_LEN];
    let count = match cell.presence {
        Presence::Every => fill(&mut offsets, cell.first..=cell.last),
        Presence::Marked(extent) => fill(&mut offsets, marks_of(view, extent).ones()),
    };
    let offsets = offsets.get(..count).unwrap_or(&[]);
    let w = usize::from(width.get());
    let skip = 8usize.saturating_sub(w);
    let mut k = 0;
    // Each value as an integer, given to `f` as its big-endian bytes: no copy per value.
    let mut each_int = |n: u64| {
        let be = n.to_be_bytes();
        let offset = offsets.get(k).copied().unwrap_or(0);
        k += 1;
        f(offset, be.get(skip..).unwrap_or(&[]))
    };
    let count = u32::try_from(count).unwrap_or(0);
    let flow = match cell.coding {
        Coding::Same => (0..count).try_for_each(|_| each_int(cell.low)),
        Coding::Bit => {
            let stored = values::read_cells(view, cell.values, bit_cell(), (0, count.div_ceil(8)));
            let bits = Bits::from_bytes(&stored);
            (0..count).try_for_each(|i| {
                let bit = bits.get(u16::try_from(i).unwrap_or(u16::MAX));
                each_int(cell.low + u64::from(bit))
            })
        }
        Coding::Bytes(n) => {
            let cw = Width::new(u16::from(n)).unwrap_or(CELL);
            let low = cell.low;
            let found = values::visit(view, cell.values, cw, (0, count, false), |_, bytes| {
                let mut add = |delta: u64| each_int(low + delta);
                match n {
                    1 => deltas::<1, B>(bytes, &mut add),
                    2 => deltas::<2, B>(bytes, &mut add),
                    3 => deltas::<3, B>(bytes, &mut add),
                    4 => deltas::<4, B>(bytes, &mut add),
                    5 => deltas::<5, B>(bytes, &mut add),
                    6 => deltas::<6, B>(bytes, &mut add),
                    7 => deltas::<7, B>(bytes, &mut add),
                    _ => deltas::<8, B>(bytes, &mut add),
                }
            });
            found.map_or(ControlFlow::Continue(()), ControlFlow::Break)
        }
        Coding::Whole => {
            let found = values::visit(view, cell.values, width, (0, count, false), |at, bytes| {
                let base = usize::try_from(at).unwrap_or(0);
                for (i, value) in bytes.chunks_exact(w).enumerate() {
                    f(offsets.get(base + i).copied().unwrap_or(0), value)?;
                }
                ControlFlow::Continue(())
            });
            found.map_or(ControlFlow::Continue(()), ControlFlow::Break)
        }
    };
    match flow {
        ControlFlow::Break(done) => Some(done),
        ControlFlow::Continue(()) => None,
    }
}

/// Copies `items` into `out`; how many.
fn fill(out: &mut [u16], items: impl Iterator<Item = u16>) -> usize {
    out.iter_mut()
        .zip(items)
        .map(|(slot, item)| *slot = item)
        .count()
}

/// Calls `add` with each little-endian `N`-byte delta of `bytes`.
fn deltas<const N: usize, B>(
    bytes: &[u8],
    add: &mut impl FnMut(u64) -> ControlFlow<B>,
) -> ControlFlow<B> {
    for chunk in bytes.as_chunks::<N>().0 {
        let mut le = [0u8; 8];
        for (dst, src) in le.iter_mut().zip(chunk) {
            *dst = *src;
        }
        add(u64::from_le_bytes(le))?;
    }
    ControlFlow::Continue(())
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
        Coding::Bit => {
            let mut bits = vec![0u8; entries.len().div_ceil(8)];
            for (k, (_, v)) in entries.iter(width).enumerate() {
                if int(v) > low
                    && let Some(b) = bits.get_mut(k / 8)
                {
                    *b |= 1 << (k % 8);
                }
            }
            values::run_of(store, &bits)
        }
        Coding::Bytes(n) => {
            let mut cells = Vec::with_capacity(entries.len() * usize::from(n));
            for (_, v) in entries.iter(width) {
                let delta = (int(v) - low).to_le_bytes();
                cells.extend_from_slice(delta.get(..usize::from(n)).unwrap_or(&[]));
            }
            values::run_of(store, &cells)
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

    /// The narrowest coding of a spread holds both its ends.
    #[kani::proof]
    fn a_spread_coding_holds_its_ends() {
        let (low, high): (u64, u64) = (kani::any(), kani::any());
        kani::assume(low <= high);
        let coding = Coding::of_spread(low, high);
        assert!(coding.holds(low, low) && coding.holds(low, high));
    }
}
