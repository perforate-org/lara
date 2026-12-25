//! What the heap keeps of the columns, so that a value is found without reading the pages that
//! lead to it: each column's cell, and for each of its blocks where the head and the values are
//! and the head's bitmap. A value read through it touches the value's bytes alone, and one
//! written the head, which holds the block's bounds, and the value's.
//!
//! It may lack any of them, never hold a wrong one (the proofs' `Columns::copied`): what it lacks is
//! read from the pages, as everything was before it. It lacks the columns numbered from [`SEATED`]
//! on, so that a high number costs no heap, and the blocks of values wider than 16 bytes.
//!
//! A column's blocks are kept as its table pages list them, 512 to a run: a run takes heap only
//! where a table page takes a page of the memory, and at most six times as much.

use super::{Cell, ENTRIES};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Columns whose cells and blocks the heap keeps: those numbered below it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const SEATED: usize = 4096;

/// Where a block's head and values are, and its bitmap.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) struct Block {
    /// The entry of the block's head, or 0 where the copy lacks the block.
    pub(super) head: u64,
    /// The offset of the block's values.
    pub(super) values: u64,
    /// The head's bitmap of the nodes that have a value.
    pub(super) bitmap: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Block {
    /// A block the copy lacks.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.head == 0,
    ))]
    const fn lacking() -> Self {
        Self {
            head: 0,
            values: 0,
            bitmap: [0; 32],
        }
    }
}

/// What the copy has of a column.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
struct Seat {
    /// The column's cell, of width 0 where the copy lacks it.
    cell: Cell,
    /// The column's blocks, 512 to a run as its table pages list them.
    runs: Vec<Vec<Block>>,
}

/// The heap's copy of the columns' cells and blocks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(super) struct Copies {
    /// What it has of each column, by number.
    seats: Vec<Seat>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Seat {
    /// Block `b`, if the copy has it.
    closed spec fn block_of(&self, b: int) -> Option<Block> {
        if 0 <= b / 512 < self.runs@.len() && b % 512 < self.runs@[b / 512]@.len() && self.runs@[b / 512]@[b % 512].head != 0 {
            Some(self.runs@[b / 512]@[b % 512])
        } else {
            None
        }
    }
}

impl Copies {
    /// The cell of column `c`, if the copy has it.
    pub(super) closed spec fn cell_of(&self, c: int) -> Option<Cell> {
        if 0 <= c < self.seats@.len() && self.seats@[c].cell.width != 0 { Some(self.seats@[c].cell) } else { None }
    }

    /// Block `b` of column `c`, if the copy has it.
    pub(super) closed spec fn block_of(&self, c: int, b: int) -> Option<Block> {
        if 0 <= c < self.seats@.len() { self.seats@[c].block_of(b) } else { None }
    }

    /// The copy has no block numbered -1.
    pub(super) proof fn lemma_none_below(&self, c: int)
        ensures
            self.block_of(c, -1) is None,
    {
    }

    /// A cell the copy has is of a declared column.
    pub(super) proof fn lemma_declared(&self, c: int)
        ensures
            self.cell_of(c) matches Some(cell) ==> cell.width != 0,
    {
    }

    /// The copy has the cells `before` has, and no others but maybe column `c0`'s.
    pub(super) open spec fn cells_but(&self, before: &Self, c0: int) -> bool {
        forall|c: int| c != c0 ==> #[trigger] self.cell_of(c) == before.cell_of(c)
    }

    /// The copy has the blocks `before` has, and no others but maybe column `c0`'s block `b0`.
    pub(super) open spec fn blocks_but(&self, before: &Self, c0: int, b0: int) -> bool {
        forall|c: int, b: int| 0 <= b && (c != c0 || b != b0) ==> #[trigger] self.block_of(c, b) == before.block_of(c, b)
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Seat {
    /// Takes `kept` for block `block`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            block < 0x100_0000,
        ensures
            final(self).cell == old(self).cell,
            forall|b: int| 0 <= b && b != block ==> #[trigger] final(self).block_of(b) == old(self).block_of(b),
            final(self).block_of(block as int) matches Some(now) ==> now == kept,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "below 2^24; Verus has no `usize::try_from`"
    )]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the indices")]
    fn put(&mut self, block: u64, kept: Block) {
        let (t, e) = ((block / ENTRIES) as usize, (block % ENTRIES) as usize);
        // Bound: constant: `t` is below 32768, a column's table pages.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t < 32768,
            self.cell == old(self).cell,
            forall|b: int| 0 <= b ==> #[trigger] self.block_of(b) == old(self).block_of(b),
        decreases 32768 - self.runs@.len(),
        ))]
        while self.runs.len() <= t {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost was = *self;
            }
            self.runs.push(Vec::new());
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|b: int| 0 <= b implies #[trigger] self.block_of(b) == old(self).block_of(b) by {
                    assert(was.block_of(b) == old(self).block_of(b));
                    assert(b / 512 < was.runs@.len() ==> self.runs@[b / 512] == was.runs@[b / 512]);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
        }
        let run = &mut self.runs[t];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost listed = run@;
        }
        // Bound: constant: `e` is below 512, a table page's entries.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            e < 512,
            run@.len() >= listed.len(),
            forall|i: int| 0 <= i < listed.len() ==> #[trigger] run@[i] == listed[i],
            forall|i: int| listed.len() <= i < run@.len() ==> (#[trigger] run@[i]).head == 0,
        decreases 512 - run@.len(),
        ))]
        while run.len() <= e {
            run.push(Block::lacking());
        }
        run[e] = kept;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|b: int| 0 <= b && b != block implies #[trigger] self.block_of(b) == old(self).block_of(b) by {
                assert(was.block_of(b) == old(self).block_of(b));
                assert(b / 512 != t ==> 0 <= b / 512 < was.runs@.len() ==> self.runs@[b / 512] == was.runs@[b / 512]);
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Copies {
    /// A copy that has nothing.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            forall|c: int| #[trigger] r.cell_of(c) is None,
            forall|c: int, b: int| #[trigger] r.block_of(c, b) is None,
    ))]
    pub(super) const fn new() -> Self {
        Self { seats: Vec::new() }
    }

    /// `column`'s cell, if the copy has it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.cell_of(column as int),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `usize::from` of a `u16`"
    )]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index")]
    #[inline]
    pub(super) fn cell(&self, column: u16) -> Option<Cell> {
        let c = column as usize;
        if c < self.seats.len() && self.seats[c].cell.width != 0 {
            Some(self.seats[c].cell)
        } else {
            None
        }
    }

    /// Block `block` of `column`, if the copy has it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            block < 0x100_0000,
        ensures
            r matches Some(b) ==> Some(*b) == self.block_of(column as int, block as int) && b.head != 0,
            r is None ==> self.block_of(column as int, block as int) is None,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "below 2^24; Verus has no `usize::try_from`"
    )]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the indices")]
    #[inline]
    pub(super) fn block(&self, column: u16, block: u64) -> Option<&Block> {
        let c = column as usize;
        if c >= self.seats.len() {
            return None;
        }
        let runs = &self.seats[c].runs;
        let (t, e) = ((block / ENTRIES) as usize, (block % ENTRIES) as usize);
        if t < runs.len() && e < runs[t].len() && runs[t][e].head != 0 {
            Some(&runs[t][e])
        } else {
            None
        }
    }

    /// Takes `cell` for `column`'s, if the copy keeps columns so high.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).cells_but(old(self), column as int),
            final(self).cell_of(column as int) matches Some(now) ==> now == cell,
            forall|c: int, b: int| #[trigger] final(self).block_of(c, b) == old(self).block_of(c, b),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `usize::from` of a `u16`"
    )]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index")]
    pub(super) fn seat(&mut self, column: u16, cell: Cell) {
        let c = column as usize;
        if c >= SEATED && c >= self.seats.len() {
            return;
        }
        // Bound: constant: `c` is below `SEATED`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.seats@.len() <= c ==> c < 4096,
            forall|e: int| #[trigger] self.cell_of(e) == old(self).cell_of(e),
            forall|e: int, b: int| #[trigger] self.block_of(e, b) == old(self).block_of(e, b),
        decreases 4096 - self.seats@.len(),
        ))]
        while self.seats.len() <= c {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost was = *self;
            }
            self.seats.push(Seat {
                cell: Cell::none(),
                runs: Vec::new(),
            });
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|e: int| #[trigger] self.cell_of(e) == old(self).cell_of(e) by {
                    assert(was.cell_of(e) == old(self).cell_of(e));
                    assert(0 <= e < was.seats@.len() ==> self.seats@[e] == was.seats@[e]);
                }
                assert forall|e: int, b: int| #[trigger] self.block_of(e, b) == old(self).block_of(e, b) by {
                    assert(was.block_of(e, b) == old(self).block_of(e, b));
                    assert(0 <= e < was.seats@.len() ==> self.seats@[e] == was.seats@[e]);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
        }
        self.seats[c].cell = cell;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|e: int, b: int| #[trigger] self.block_of(e, b) == old(self).block_of(e, b) by {
                assert(was.block_of(e, b) == old(self).block_of(e, b));
                assert(e != c && 0 <= e < was.seats@.len() ==> self.seats@[e] == was.seats@[e]);
                assert(self.seats@[c as int].runs == was.seats@[c as int].runs);
            }
            assert forall|e: int| e != column as int implies #[trigger] self.cell_of(e) == old(self).cell_of(e) by {
                assert(was.cell_of(e) == old(self).cell_of(e));
                assert(0 <= e < was.seats@.len() ==> self.seats@[e] == was.seats@[e]);
            }
        }
    }

    /// Takes `kept` for block `block` of `column`, if the copy has the column.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            block < 0x100_0000,
        ensures
            final(self).blocks_but(old(self), column as int, block as int),
            final(self).block_of(column as int, block as int) matches Some(now) ==> now == kept,
            forall|c: int| #[trigger] final(self).cell_of(c) == old(self).cell_of(c),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "below 2^24; Verus has no `usize::try_from`"
    )]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the indices")]
    pub(super) fn put(&mut self, column: u16, block: u64, kept: Block) {
        let c = column as usize;
        if c >= self.seats.len() {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.seats@;
        }
        self.seats[c].put(block, kept);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|d: int| #[trigger] self.cell_of(d) == old(self).cell_of(d) by {
                assert(d != c && 0 <= d < was.len() ==> self.seats@[d] == was[d]);
            }
            assert forall|d: int, b: int| 0 <= b && (d != column || b != block) implies #[trigger] self.block_of(d, b) == old(self).block_of(d, b) by {
                assert(d != c && 0 <= d < was.len() ==> self.seats@[d] == was[d]);
                assert(was[c as int].block_of(b) == old(self).block_of(c as int, b));
            }
        }
    }

    /// Makes byte `place` of the bitmap of block `block` of `column` `byte`, where the copy has
    /// the block.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            block < 0x100_0000,
            place < 32,
        ensures
            final(self).blocks_but(old(self), column as int, block as int),
            final(self).block_of(column as int, block as int) matches Some(now) ==> {
                &&& old(self).block_of(column as int, block as int) matches Some(was)
                    && now.head == was.head && now.values == was.values
                    && now.bitmap@ == was.bitmap@.update(place as int, byte)
            },
            forall|c: int| #[trigger] final(self).cell_of(c) == old(self).cell_of(c),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "below 2^24; Verus has no `usize::try_from`"
    )]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the indices")]
    #[inline]
    pub(super) fn mark(&mut self, column: u16, block: u64, place: usize, byte: u8) {
        let c = column as usize;
        let (t, e) = ((block / ENTRIES) as usize, (block % ENTRIES) as usize);
        if c < self.seats.len() && t < self.seats[c].runs.len() && e < self.seats[c].runs[t].len() {
            self.seats[c].runs[t][e].bitmap[place] = byte;
        }
    }

    /// Has block `block` of `column` no longer.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            block < 0x100_0000,
        ensures
            final(self).blocks_but(old(self), column as int, block as int),
            final(self).block_of(column as int, block as int) is None,
            forall|c: int| #[trigger] final(self).cell_of(c) == old(self).cell_of(c),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "below 2^24; Verus has no `usize::try_from`"
    )]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the indices")]
    pub(super) fn forget(&mut self, column: u16, block: u64) {
        let c = column as usize;
        let (t, e) = ((block / ENTRIES) as usize, (block % ENTRIES) as usize);
        if c < self.seats.len() && t < self.seats[c].runs.len() && e < self.seats[c].runs[t].len() {
            self.seats[c].runs[t][e] = Block::lacking();
        }
    }
}
