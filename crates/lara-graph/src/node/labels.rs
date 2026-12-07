//! Node labels as one component: each node's set in the node labels memory (see `set`)
//! and each label's nodes (see `postings`). [`LabelStore::set`] is the one writer of both,
//! so the postings are always exactly the inverse of the sets. Larger sets and the postings live
//! in the page store, which callers lend.
//!
//! # Node labels memory
//!
//! Apart from the node records, so that labels widen no record: a batch's line of eight records
//! stays 64 bytes (`Compact`) or 192 (`Inline`).
//!
//! ```text
//! ---------------------------------------- <- Address 0
//! Magic "LGL"                     ↕ 3 bytes
//! ----------------------------------------
//! Layout version                  ↕ 1 byte
//! ---------------------------------------- <- Address 4 (AT_POSTINGS)
//! Label postings directory root   ↕ 6 bytes       (a value plane root, see `postings`)
//! ---------------------------------------- <- Address 10 (AT_COLUMNS)
//! Node column directory root      ↕ 6 bytes       (a value plane root, see `super::columns`)
//! ----------------------------------------
//! Reserved space                  ↕ 8 bytes
//! ---------------------------------------- <- Address 24 (CELLS_START)
//! Labels of node 0                ↕ 6 bytes       (see `set`)
//! ----------------------------------------
//! ...
//! ----------------------------------------
//! Labels of node N - 1            ↕ 6 bytes       (N: past the last node that had labels)
//! ----------------------------------------
//! Unallocated space
//! ```
//!
//! The memory grows only for a node that gets labels: a node past its end has none.

pub(crate) mod postings;
pub(crate) mod set;

use crate::bucket::values::Plane;
use crate::id::{NodeId, NodeLabel};
use crate::store::corrupt::reservation_exceeded;
use crate::store::memory::{FrozenMemory, Memory, PAGE_SIZE, Region, WriteError};
use crate::store::page_store::{PageStore, Pages};
use crate::store::units::ByteOffset;
use alloc::vec::Vec;
use core::ops::ControlFlow;
use postings::PAGES_PER_ADD;
use set::{CELL_BYTES, LabelSet};

/// The node labels memory's magic: "lara graph labels".
pub(crate) const MAGIC: [u8; 3] = *b"LGL";
const AT_POSTINGS: u64 = 4;
const AT_COLUMNS: u64 = 10;
const CELLS_START: u64 = 24;
const _: () = assert!(AT_POSTINGS + ROOT == AT_COLUMNS && AT_COLUMNS + ROOT + 8 == CELLS_START);
/// Bytes of a plane root.
const ROOT: u64 = 6;
const _: () = assert!(crate::bucket::values::ROOT_BYTES == 6);

/// The node labels memory, with its header mirrored.
pub(crate) struct LabelStore<M: Memory> {
    memory: M,
    /// Mirrors the label postings directory's root.
    postings: Plane,
    /// Nodes whose cells the memory already covers, so that adding a node grows it only when it
    /// must.
    room: u32,
}

impl<M: Memory> LabelStore<M> {
    /// Formats `memory` as a store with no labels, overwriting whatever it held.
    pub(crate) fn format(memory: M, version: u8) -> Result<Self, WriteError> {
        let [m0, m1, m2] = MAGIC;
        let region = Region::new(&memory);
        region.write(ByteOffset::new(0), &[m0, m1, m2, version])?;
        region.overwrite(ByteOffset::new(AT_POSTINGS), &Plane::Empty.encode());
        region.overwrite(ByteOffset::new(AT_COLUMNS), &Plane::Empty.encode());
        Ok(Self::open(memory))
    }

    /// The store `memory` holds; its header was checked.
    pub(crate) fn open(memory: M) -> Self {
        let postings = Plane::decode(Region::new(&memory).read_array(ByteOffset::new(AT_POSTINGS)));
        let room = room(&memory);
        Self {
            memory,
            postings,
            room,
        }
    }

    /// A frozen copy of the memory.
    pub(crate) fn freeze(&self) -> FrozenMemory {
        FrozenMemory::copy_of(&self.memory)
    }

    pub(crate) fn into_memory(self) -> M {
        self.memory
    }

    /// Grows the memory to cover the cells of `nodes` nodes, when it does not yet. A new cell is
    /// zeros: no labels. Nodes without labels need no cell, so a graph that never labels its
    /// nodes keeps this memory at its header.
    pub(crate) fn reserve(&mut self, nodes: u32) -> Result<(), WriteError> {
        if nodes > self.room {
            Region::new(&self.memory).reserve(cell_at(nodes))?;
            self.room = room(&self.memory);
        }
        Ok(())
    }

    /// The eight cells from node `base` on, when the memory covers them all.
    fn line(&self, base: u32) -> Option<[u8; LINE_BYTES]> {
        (self.room.saturating_sub(base) >= LINE_CELLS)
            .then(|| Region::new(&self.memory).read_array(cell_at(base)))
    }

    /// `v`'s label cell.
    pub(crate) fn cell(&self, v: NodeId) -> LabelSet {
        // A proxy has no cell, and the memory covers only nodes up to the last that had labels:
        // neither has any.
        if v.is_proxy() || v.index() >= self.room {
            return LabelSet::None;
        }
        LabelSet::decode(Region::new(&self.memory).read_array::<CELL_BYTES>(cell_at(v.index())))
    }

    /// Replaces `v`'s labels with `set` (sorted, distinct) and updates each label's nodes for the
    /// labels gained and lost. On error the labels and postings are unchanged.
    pub(crate) fn set<P: Memory>(
        &mut self,
        lists: &mut PageStore<P>,
        v: NodeId,
        set: &[NodeLabel],
    ) -> Result<(), WriteError> {
        if set.is_empty() {
            self.clear(lists, v);
            return Ok(());
        }
        self.reserve(v.index().saturating_add(1))?;
        let old_cell = self.cell(v);
        let mut old = Vec::new();
        old_cell.extend_into(&lists.pages(), &mut old);
        let (gained, lost) = diff(&old, set);
        let next = LabelSet::store(lists, set)?;
        // Gains first, each with its pages reserved, undone on failure; losses never allocate.
        for (done, &label) in gained.iter().enumerate() {
            if let Err(error) = lists.reserve(PAGES_PER_ADD) {
                for &undo in gained.get(..done).unwrap_or(&[]) {
                    postings::remove(lists, self.postings, undo, v);
                }
                next.release(lists);
                self.write_postings_root();
                return Err(error);
            }
            self.postings = postings::add(lists, self.postings, label, v)
                .unwrap_or_else(|_| reservation_exceeded());
        }
        for &label in &lost {
            postings::remove(lists, self.postings, label, v);
        }
        self.write_postings_root();
        self.write_cell(v, next);
        old_cell.release(lists);
        Ok(())
    }

    /// Drops `v`'s labels and postings. Cannot fail: removals never allocate.
    pub(crate) fn clear<P: Memory>(&mut self, lists: &mut PageStore<P>, v: NodeId) {
        let old = self.cell(v);
        if old == LabelSet::None {
            return;
        }
        let mut labels = Vec::new();
        old.extend_into(&lists.pages(), &mut labels);
        for label in labels {
            postings::remove(lists, self.postings, label, v);
        }
        self.write_cell(v, LabelSet::None);
        old.release(lists);
    }

    /// Calls `f` with each node below `end` that has `label`, from `from` on, ascending, until it
    /// breaks.
    pub(crate) fn visit<P: Memory, B>(
        &self,
        lists: &Pages<'_, P>,
        (label, from, end): (NodeLabel, u32, u32),
        f: &mut impl FnMut(NodeId) -> ControlFlow<B>,
    ) -> Option<B> {
        postings::visit(lists, self.postings, (label, from, end), f)
    }

    /// How many nodes have `label`.
    pub(crate) fn count<P: Memory>(&self, lists: &Pages<'_, P>, label: NodeLabel) -> u32 {
        postings::count(lists, self.postings, label)
    }

    /// The postings directory's root (test invariant checks).
    #[cfg(test)]
    pub(crate) const fn postings(&self) -> Plane {
        self.postings
    }

    fn write_cell(&self, v: NodeId, cell: LabelSet) {
        Region::new(&self.memory).overwrite(cell_at(v.index()), &cell.encode());
    }

    /// The node column directory's root.
    pub(crate) fn columns_root(&self) -> Plane {
        Plane::decode(Region::new(&self.memory).read_array(ByteOffset::new(AT_COLUMNS)))
    }

    /// Records the node column directory's new root.
    pub(crate) fn set_columns_root(&self, root: Plane) {
        Region::new(&self.memory).overwrite(ByteOffset::new(AT_COLUMNS), &root.encode());
    }

    fn write_postings_root(&self) {
        Region::new(&self.memory).overwrite(ByteOffset::new(AT_POSTINGS), &self.postings.encode());
    }
}

/// How many nodes' cells `memory` covers as it stands.
fn room<M: Memory>(memory: &M) -> u32 {
    let bytes = memory.size().saturating_mul(PAGE_SIZE);
    let cell = u64::try_from(CELL_BYTES).unwrap_or(5);
    u32::try_from(bytes.saturating_sub(CELLS_START) / cell).unwrap_or(u32::MAX)
}

/// Cells a batch reads at once: 48 bytes for eight dense ids.
const LINE_CELLS: u32 = 8;
const LINE_BYTES: usize = CELL_BYTES * 8;

/// A batch read's line of label cells. Local to one call, so no invalidation is needed.
pub(crate) struct CellLines {
    base: u32,
    bytes: [u8; LINE_BYTES],
}

impl Default for CellLines {
    fn default() -> Self {
        Self {
            base: u32::MAX,
            bytes: [0; LINE_BYTES],
        }
    }
}

impl CellLines {
    /// `v`'s cell, reading one 48-byte line per eight dense ids. `v` is covered.
    #[inline]
    pub(crate) fn cell<M: Memory>(&mut self, store: &LabelStore<M>, v: NodeId) -> LabelSet {
        let base = v.index() / LINE_CELLS * LINE_CELLS;
        if base != self.base {
            // A line the memory does not cover whole takes the single-cell path.
            let Some(line) = store.line(base) else {
                return store.cell(v);
            };
            self.bytes = line;
            self.base = base;
        }
        let at = usize::try_from(v.index() - base).unwrap_or(0) * CELL_BYTES;
        let cell = self
            .bytes
            .get(at..at + CELL_BYTES)
            .and_then(|b| b.try_into().ok())
            .unwrap_or_else(|| crate::store::corrupt::corrupt("label cell line"));
        LabelSet::decode(cell)
    }
}

/// Where node `index`'s cell starts, and so where the cells before it end.
fn cell_at(index: u32) -> ByteOffset {
    let cell = u64::try_from(CELL_BYTES).unwrap_or(5);
    ByteOffset::new(CELLS_START + u64::from(index) * cell)
}

/// The labels of `next` not in `old`, and of `old` not in `next`; both are sorted and distinct.
fn diff(old: &[NodeLabel], next: &[NodeLabel]) -> (Vec<NodeLabel>, Vec<NodeLabel>) {
    let gained = next
        .iter()
        .filter(|l| old.binary_search(l).is_err())
        .copied()
        .collect();
    let lost = old
        .iter()
        .filter(|l| next.binary_search(l).is_err())
        .copied()
        .collect();
    (gained, lost)
}
