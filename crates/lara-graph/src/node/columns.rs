//! Node columns: per column, one fixed-width value for some of the nodes.
//!
//! A column is cut into blocks of [`BLOCK_NODES`] consecutive node ids (see `block`), and its
//! block plane holds one 40-byte cell per block, read by the block's number. A point read takes
//! the block's cell, its bitmap when it has holes, and the value: three or four reads, all in the
//! page store. A scan reads a block's cell and its values at once, and can skip a block by its
//! smallest and largest value. A batch read keeps the cells and bitmaps of the blocks it read,
//! and decodes a block's values at once when it reads enough of them.
//!
//! One column per property, not per label: a node holds one value for a property whatever its
//! labels, and the nodes without one cost nothing beyond their block's bitmap. Nodes of one label
//! that were added together share blocks, so a column over a label made of runs of ids is as
//! compact as a per-label array; one whose nodes interleave with others' takes a bitmap a block.
//!
//! # Directory
//!
//! A value plane in the page store with a 12-byte cell per column: its width (two bytes, zero
//! for none), its block plane's root (six bytes) and four reserved bytes. Its root is in the
//! node labels memory's header (see `super::labels`). The graph keeps the declared columns in
//! the heap, sorted.

pub(crate) mod block;
mod within;

use crate::bucket::reserved;
use crate::bucket::values::{self, PAGES_PER_WRITE, Plane, ROOT_BYTES};
use crate::error::Error;
use crate::id::{Column, NodeId, Width};
use crate::outcome::Progress;
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::{PageStore, Pages};
use alloc::vec::Vec;
use block::{BLOCK_NODES, CELL, CELL_BYTES, Cell, Cleared, Decoded, Ranked, Written};
use core::num::NonZeroU32;
use core::ops::ControlFlow;
use within::Overlap;
pub(crate) use within::Within;

/// Blocks a column can have: local node ids are below 2^31.
const MAX_BLOCKS: u32 = (1 << 31) / BLOCK_NODES;

/// Bytes in a directory cell: the width, the block plane's root and four reserved bytes.
const ENTRY_LEN: usize = 12;

/// The directory plane's cell width.
const ENTRY: Width = match Width::new(12) {
    Some(width) => width,
    None => panic!("a directory cell is twelve bytes"),
};
const _: () = assert!(ENTRY.get() == 12 && ENTRY_LEN == 12);

/// A declared column: its width and its block plane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Declared {
    width: Width,
    blocks: Plane,
}

impl Declared {
    fn encode(self) -> [u8; ENTRY_LEN] {
        let mut out = [0u8; ENTRY_LEN];
        let [w0, w1] = self.width.get().to_le_bytes();
        let root = self.blocks.encode();
        for (dst, src) in out.iter_mut().zip([w0, w1].iter().chain(root.iter())) {
            *dst = *src;
        }
        out
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        let (&[w0, w1], rest) = bytes.split_first_chunk::<2>()?;
        let width = Width::stored(u16::from_le_bytes([w0, w1]))?;
        let (root, _) = rest.split_first_chunk::<ROOT_BYTES>()?;
        Some(Self {
            width,
            blocks: Plane::decode(*root),
        })
    }
}

/// The block holding node `index`, and its offset there. Always inlined: left a call once
/// batch reads shared it, a batched read cost 8 % more.
#[expect(clippy::inline_always, reason = "measured: see the doc")]
#[inline(always)]
fn place(index: u32) -> (u32, u16) {
    let offset = u16::try_from(index % BLOCK_NODES).unwrap_or_else(|_| corrupt("block offset"));
    (index / BLOCK_NODES, offset)
}

/// Block `b`'s cell in `blocks`.
fn cell_of<M: Memory>(view: &Pages<'_, M>, blocks: Plane, b: u32) -> Option<Cell> {
    let mut bytes = [0u8; CELL_BYTES];
    values::read(view, blocks, CELL, b, &mut bytes);
    Cell::decode(bytes)
}

/// Calls `f` with each block in `span` that has values, and its cell, ascending, until it breaks.
fn visit_cells<M: Memory, B>(
    view: &Pages<'_, M>,
    blocks: Plane,
    span: (u32, u32),
    mut f: impl FnMut(u32, Cell) -> ControlFlow<B>,
) -> Option<B> {
    values::visit_stored(view, blocks, CELL, span, |at, bytes| {
        for (b, cell) in (at..).zip(bytes.as_chunks::<CELL_BYTES>().0) {
            if let Some(cell) = Cell::decode(*cell) {
                f(b, cell)?;
            }
        }
        ControlFlow::Continue(())
    })
}

/// Blocks a batch read keeps at most, by block number modulo: a slot per node it reads, up to
/// this many (40 KiB of cells and bitmaps).
const KEPT: usize = 256;

/// The blocks of one column a batch read read lately, with their bitmaps and values, and a
/// value's buffer.
struct KeptBlocks {
    slots: Vec<Option<Kept>>,
    value: Vec<u8>,
}

/// A block a batch keeps.
struct Kept {
    block: u32,
    /// Its cell and bitmap, if it has values.
    ranked: Option<Ranked>,
    values: KeptValues,
}

/// Of a block's values, the share a batch reads one at a time before it decodes them all: one
/// in this many. Decoding a block costs about as much as reading this share of its values
/// one at a time (60 instructions a value against 300 a read on the IC), so a batch that reads
/// few values of a block never pays for the whole, and one that reads many pays at most twice.
const DECODE_AFTER: u32 = 5;

/// A kept block's values: read one at a time until enough of them were, then decoded at once.
enum KeptValues {
    /// Values read one at a time so far.
    Unread(u32),
    /// Every value, decoded.
    Decoded(Decoded),
    /// Too wide to decode: read one at a time.
    Each,
}

impl KeptBlocks {
    /// Buffers for a batch of `nodes` nodes, values of `width`.
    fn new(width: Width, nodes: usize) -> Self {
        let mut slots = Vec::new();
        slots.resize_with(nodes.next_power_of_two().clamp(1, KEPT), || None);
        Self {
            slots,
            value: alloc::vec![0; usize::from(width.get())],
        }
    }

    /// Calls `f` with the value of `offset` in block `b` of `declared`, if it holds one.
    #[inline]
    fn read<M: Memory, B>(
        &mut self,
        view: &Pages<'_, M>,
        declared: Declared,
        (b, offset): (u32, u16),
        f: impl FnOnce(&[u8]) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        let mask = self.slots.len().saturating_sub(1);
        let Some(slot) = self.slots.get_mut(usize::try_from(b).unwrap_or(0) & mask) else {
            return ControlFlow::Continue(());
        };
        let width = declared.width;
        let kept = match slot {
            Some(kept) if kept.block == b => kept,
            _ => slot.insert(Kept {
                block: b,
                ranked: cell_of(view, declared.blocks, b).map(|cell| Ranked::of(view, cell)),
                values: KeptValues::Unread(0),
            }),
        };
        let Some(ranked) = &kept.ranked else {
            return ControlFlow::Continue(());
        };
        let Some(rank) = ranked.rank(offset) else {
            return ControlFlow::Continue(());
        };
        let cell = ranked.cell();
        if let KeptValues::Unread(reads) = kept.values {
            kept.values = if reads.saturating_mul(DECODE_AFTER) < ranked.count() {
                KeptValues::Unread(reads.saturating_add(1))
            } else {
                Decoded::of(view, cell, width).map_or(KeptValues::Each, KeptValues::Decoded)
            };
        }
        match &kept.values {
            KeptValues::Decoded(decoded) => decoded.value(width, rank, f),
            KeptValues::Unread(_) | KeptValues::Each => {
                block::read(view, cell, width, rank, &mut self.value);
                f(&self.value)
            }
        }
    }
}

/// The declared columns, in column order, and the directory that stores them.
pub(crate) struct Columns {
    sorted: Vec<(Column, Declared)>,
    directory: Plane,
}

impl Columns {
    /// Reads the directory at `directory`: only its pages with storage.
    pub(crate) fn load<M: Memory>(directory: Plane, view: &Pages<'_, M>) -> Self {
        let mut sorted = Vec::new();
        if directory == Plane::Empty {
            return Self { sorted, directory };
        }
        values::visit_stored(view, directory, ENTRY, (0, 1 << 16), |at, bytes| {
            for (column, cell) in (at..).zip(bytes.as_chunks::<ENTRY_LEN>().0) {
                if let Some(declared) = Declared::decode(cell) {
                    let column = u16::try_from(column).unwrap_or_else(|_| corrupt("column"));
                    sorted.push((Column::new(column), declared));
                }
            }
            ControlFlow::<()>::Continue(())
        });
        Self { sorted, directory }
    }

    /// The directory's root, for the node labels header.
    pub(crate) const fn root(&self) -> Plane {
        self.directory
    }

    /// `column`'s declaration. Always inlined: left a call once batch reads shared it, a point
    /// read cost 2 % more.
    #[expect(clippy::inline_always, reason = "measured: see the doc")]
    #[inline(always)]
    fn find(&self, column: Column) -> Result<Declared, Error> {
        let i = self
            .sorted
            .binary_search_by_key(&column, |&(c, _)| c)
            .map_err(|_| Error::UndeclaredColumn(column))?;
        self.sorted
            .get(i)
            .map(|&(_, declared)| declared)
            .ok_or(Error::UndeclaredColumn(column))
    }

    /// `column`'s width, if declared.
    pub(crate) fn width(&self, column: Column) -> Option<Width> {
        self.find(column).ok().map(|declared| declared.width)
    }

    /// `column`'s width, checking that `value` is as long.
    pub(crate) fn check(&self, column: Column, value: &[u8]) -> Result<Width, Error> {
        let width = self.find(column)?.width;
        if usize::from(width.get()) == value.len() {
            Ok(width)
        } else {
            Err(Error::WrongColumnValueLength {
                column,
                expected: width,
                actual: value.len(),
            })
        }
    }

    /// Declares `column` with values of `width` bytes; whether the directory's root changed.
    /// Declaring the same width again changes nothing. On error nothing changes.
    pub(crate) fn declare<M: Memory>(
        &mut self,
        lists: &mut PageStore<M>,
        column: Column,
        width: Width,
    ) -> Result<(), Error> {
        let place = match self.sorted.binary_search_by_key(&column, |&(c, _)| c) {
            Ok(i) => {
                return match self.sorted.get(i) {
                    Some(&(_, declared)) if declared.width == width => Ok(()),
                    Some(&(_, declared)) => Err(Error::ColumnWidthConflict {
                        column,
                        declared: declared.width,
                    }),
                    None => corrupt("a found column"),
                };
            }
            Err(place) => place,
        };
        let declared = Declared {
            width,
            blocks: Plane::Empty,
        };
        lists.reserve(PAGES_PER_WRITE)?;
        self.write_entry(lists, column, &declared.encode());
        self.sorted.insert(place, (column, declared));
        Ok(())
    }

    /// Writes `column`'s directory cell, within reserved pages.
    fn write_entry<M: Memory>(&mut self, lists: &mut PageStore<M>, column: Column, cell: &[u8]) {
        self.directory = reserved(values::write(
            lists,
            self.directory,
            ENTRY,
            u32::from(column.get()),
            cell,
        ));
    }

    /// Records `column`'s new block plane, within reserved pages.
    fn set_blocks<M: Memory>(&mut self, lists: &mut PageStore<M>, column: Column, blocks: Plane) {
        let Ok(i) = self.sorted.binary_search_by_key(&column, |&(c, _)| c) else {
            return;
        };
        let Some(entry) = self.sorted.get_mut(i) else {
            return;
        };
        if entry.1.blocks == blocks {
            return;
        }
        entry.1.blocks = blocks;
        let cell = entry.1.encode();
        self.write_entry(lists, column, &cell);
    }

    /// Fills `out` (the column's width long) with `v`'s value; whether it has one. `v` is a local
    /// node and `column` declared with `out`'s length.
    pub(crate) fn read<M: Memory>(
        &self,
        view: &Pages<'_, M>,
        (column, v): (Column, NodeId),
        out: &mut [u8],
    ) -> Result<bool, Error> {
        let declared = self.find(column)?;
        let (b, offset) = place(v.index());
        let Some(cell) = cell_of(view, declared.blocks, b) else {
            return Ok(false);
        };
        let Some(rank) = block::rank(view, cell, offset) else {
            return Ok(false);
        };
        block::read(view, cell, declared.width, rank, out);
        Ok(true)
    }

    /// Calls `f` with each of `nodes` that has a value in `column`, and the value, in `nodes`
    /// order, until it breaks. `nodes` are local. Reads a block's cell and bitmap once while it
    /// keeps them, and decodes the block's values once it read enough of them.
    pub(crate) fn read_each<M: Memory, B>(
        &self,
        view: &Pages<'_, M>,
        (column, nodes): (Column, &[NodeId]),
        f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let declared = self.find(column)?;
        let mut kept = KeptBlocks::new(declared.width, nodes.len());
        for &v in nodes {
            if let ControlFlow::Break(found) =
                kept.read(view, declared, place(v.index()), |value| f(v, value))
            {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// Gives `v` the value `value` in `column`, checked. On error nothing changes.
    pub(crate) fn set<M: Memory>(
        &mut self,
        lists: &mut PageStore<M>,
        (column, v): (Column, NodeId),
        value: &[u8],
    ) -> Result<(), Error> {
        let declared = self.find(column)?;
        let width = declared.width;
        lists.reserve(block::pages_per_block(width) + 2 * PAGES_PER_WRITE)?;
        let (b, offset) = place(v.index());
        let old = cell_of(&lists.pages(), declared.blocks, b);
        let next = match reserved(block::set(lists, old, width, (offset, value))) {
            Written::Cell(next) => next,
            Written::Restore => {
                let mut entries = block::entries(&lists.pages(), old, width);
                entries.set(width, offset, value);
                restore(lists, old, &entries, width)
            }
        };
        self.write_cell(lists, (column, declared), b, next);
        Ok(())
    }

    /// Clears `v`'s value in `column`; whether it had one. On error nothing changes.
    pub(crate) fn clear<M: Memory>(
        &mut self,
        lists: &mut PageStore<M>,
        (column, v): (Column, NodeId),
    ) -> Result<bool, Error> {
        let declared = self.find(column)?;
        let width = declared.width;
        let (b, offset) = place(v.index());
        let old = cell_of(&lists.pages(), declared.blocks, b);
        lists.reserve(block::pages_per_block(width) + 2 * PAGES_PER_WRITE)?;
        let next = match reserved(block::clear(lists, old, width, offset)) {
            Cleared::Absent => return Ok(false),
            Cleared::Cell(next) => next,
            Cleared::Restore => {
                let mut entries = block::entries(&lists.pages(), old, width);
                entries.remove(width, offset);
                restore(lists, old, &entries, width)
            }
        };
        self.write_cell(lists, (column, declared), b, next);
        Ok(true)
    }

    /// Gives every node of `nodes` (ascending, local) the value `value` in `column`, checked:
    /// each block stored once. All or nothing: the pages every block may take are reserved first.
    pub(crate) fn fill<M: Memory>(
        &mut self,
        lists: &mut PageStore<M>,
        column: Column,
        (nodes, value): (&[NodeId], &[u8]),
    ) -> Result<(), Error> {
        let width = self.check(column, value)?;
        let mut blocks: Vec<u32> = nodes.iter().map(|v| v.index() / BLOCK_NODES).collect();
        blocks.dedup();
        let count = u32::try_from(blocks.len()).map_err(|_| Error::AddressSpaceExhausted)?;
        let per = block::pages_per_block(width) + 2 * PAGES_PER_WRITE;
        lists.reserve(count.checked_mul(per).ok_or(Error::AddressSpaceExhausted)?)?;
        for group in nodes.chunk_by(|a, b| a.index() / BLOCK_NODES == b.index() / BLOCK_NODES) {
            let Some(first) = group.first() else {
                continue;
            };
            let declared = self.find(column)?;
            let b = first.index() / BLOCK_NODES;
            let old = cell_of(&lists.pages(), declared.blocks, b);
            let mut entries = block::entries(&lists.pages(), old, width);
            for v in group {
                entries.set(width, place(v.index()).1, value);
            }
            let next = restore(lists, old, &entries, width);
            self.write_cell(lists, (column, declared), b, next);
        }
        Ok(())
    }

    /// Writes block `b`'s cell and the column's block plane, within reserved pages.
    fn write_cell<M: Memory>(
        &mut self,
        lists: &mut PageStore<M>,
        (column, declared): (Column, Declared),
        b: u32,
        cell: Option<Cell>,
    ) {
        let blocks = reserved(values::write(
            lists,
            declared.blocks,
            CELL,
            b,
            &Cell::encode(cell),
        ));
        self.set_blocks(lists, column, blocks);
    }

    /// Calls `f` with each node from `from` below `end` that has a value in `column` within
    /// `within`, and the value, ascending, until it breaks. Skips the blocks whose smallest and
    /// largest value leave them out.
    pub(crate) fn visit<M: Memory, B>(
        &self,
        view: &Pages<'_, M>,
        (column, from, end): (Column, u32, u32),
        within: &Within<'_>,
        f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let declared = self.find(column)?;
        if within.is_empty() {
            return Ok(None);
        }
        let width = declared.width;
        let span = (from / BLOCK_NODES, end.div_ceil(BLOCK_NODES));
        let wanted = from..end;
        Ok(visit_cells(view, declared.blocks, span, |b, cell| {
            let overlap = within.overlap(&cell);
            if overlap == Overlap::Nothing {
                return ControlFlow::Continue(());
            }
            let base = b * BLOCK_NODES;
            let found = block::visit(view, cell, width, &mut |offset, value| {
                let index = base + u32::from(offset);
                if wanted.contains(&index) && (overlap == Overlap::All || within.holds(value)) {
                    f(NodeId::new(index), value)
                } else {
                    ControlFlow::Continue(())
                }
            });
            found.map_or(ControlFlow::Continue(()), ControlFlow::Break)
        }))
    }

    /// Releases up to `budget` of `column`'s blocks, lowest first; once none is left, the column
    /// itself, and [`Progress::Done`]. Never allocates.
    pub(crate) fn drop_step<M: Memory>(
        &mut self,
        lists: &mut PageStore<M>,
        column: Column,
        budget: NonZeroU32,
    ) -> Result<Progress, Error> {
        let declared = self.find(column)?;
        let mut found = Vec::new();
        let limit = usize::try_from(budget.get()).unwrap_or(usize::MAX);
        visit_cells(
            &lists.pages(),
            declared.blocks,
            (0, MAX_BLOCKS),
            |b, cell| {
                found.push((b, cell));
                if found.len() >= limit {
                    ControlFlow::Break(())
                } else {
                    ControlFlow::Continue(())
                }
            },
        );
        let Some(&(last, _)) = found.last() else {
            values::release(lists, declared.blocks);
            self.write_entry(lists, column, &[0; ENTRY_LEN]);
            self.sorted.retain(|&(c, _)| c != column);
            return Ok(Progress::Done);
        };
        for &(b, cell) in &found {
            block::release(lists, Some(cell));
            // The cell is stored, so zeroing it allocates nothing.
            reserved(values::write(
                lists,
                declared.blocks,
                CELL,
                b,
                &Cell::encode(None),
            ));
        }
        let blocks = values::release_range(lists, declared.blocks, CELL, (0, last + 1));
        self.set_blocks(lists, column, blocks);
        Ok(Progress::Remaining)
    }
}

#[cfg(test)]
impl Columns {
    /// Every extent the directory and the columns own, each block checked (test invariant
    /// checks).
    pub(crate) fn checked_extents<M: Memory>(
        &self,
        view: &Pages<'_, M>,
    ) -> Vec<crate::store::page_store::Extent> {
        let mut out = values::extents(view, self.directory);
        for &(_, declared) in &self.sorted {
            out.extend(values::extents(view, declared.blocks));
            visit_cells(view, declared.blocks, (0, MAX_BLOCKS), |_, cell| {
                out.extend(block::checked_extents(view, cell, declared.width));
                ControlFlow::<()>::Continue(())
            });
        }
        out
    }
}

/// Stores `entries` as block storage in place of `old`'s, within reserved pages.
fn restore<M: Memory>(
    lists: &mut PageStore<M>,
    old: Option<Cell>,
    entries: &block::Entries,
    width: Width,
) -> Option<Cell> {
    let next = reserved(block::store(lists, entries, width));
    block::release(lists, old);
    next
}
