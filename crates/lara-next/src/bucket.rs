//! A bucket: one node's edges of one key, kept in ascending order of the other end.
//!
//! A bucket's head sits in its node's record (or in the record's list of heads) and says which of
//! three tiers holds the edges:
//!
//! - **inline**: in the head itself, up to 20 bytes of targets then values;
//! - **array**: a sorted array in one slab extent, targets then values, up to [`ARRAY_MAX`]
//!   edges;
//! - **hub**: 4 KiB leaves `[targets; L][values; L]`, each a sorted part then an unsorted tail of
//!   up to [`TAIL`], under a directory page of fences.
//!
//! Parallel edges are a multiset: a bucket holds a target as often as there are such edges.

use crate::edge::{Key, Width};
use crate::le;
use crate::store::{Class, PAGE, Store};
use alloc::vec;
use alloc::vec::Vec;
use lara_graph::Memory;

mod array;
mod head;
mod hub;
mod inline;
mod read;

pub(crate) use head::{FULL, Slot};
pub(crate) use read::Visit;

/// The most edges an array holds; one more makes the bucket a hub.
const ARRAY_MAX: u32 = 256;

/// The most edges a leaf's unsorted tail holds before it is merged into the sorted part.
const TAIL: u32 = 64;

/// [`TAIL`], as a buffer length.
const TAIL_ROOM: usize = 64;

/// Bytes of a directory page before its entries: the number of leaves.
const DIRECTORY_HEADER: u64 = 4;

/// Bytes of a directory entry: the leaf's fence, page, sorted and tail counts.
const ENTRY: u64 = 12;

/// The most entries a directory (or root) lists.
const DIRECTORY_MAX: u32 = 341;

/// The pages one edge's two halves can take at most: per half, a list of heads, an array, and a
/// hub's leaf and directory.
pub(crate) const PAGES_PER_EDGE: u64 = 8;

/// A bucket's head: its key and where its edges are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Head {
    key: Key,
    tier: Tier,
}

/// Where a bucket's edges are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tier {
    /// In the head: targets, then values from the end of the targets' room.
    Inline { count: u8, data: [u8; 20] },
    /// In the extent of `class` at `at`: `[targets; cap][values; cap]`.
    Array { count: u16, class: Class, at: u64 },
    /// Under the directory page at `directory`.
    Hub { count: u32, directory: u64 },
}

/// Buffers a write moves bytes through: a bucket's array or a leaf, targets and values.
pub(crate) struct Scratch {
    one: Vec<u8>,
    two: Vec<u8>,
}

impl Scratch {
    /// Buffers for any bucket.
    pub(crate) fn new() -> Self {
        Self {
            one: vec![0; SCRATCH],
            two: vec![0; SCRATCH],
        }
    }
}

/// Bytes of each scratch buffer: a leaf's targets and values.
const SCRATCH: usize = 2 * 4096;

/// A head and where it is stored.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Bucket {
    /// The offset of the head.
    at: u64,
    /// The room the head has.
    slot: Slot,
    head: Head,
}

/// Where one edge of a bucket is.
#[derive(Clone, Copy, Debug)]
enum Spot {
    /// At this index of an inline or array bucket.
    Index(u32),
    /// In a hub's leaf.
    Leaf {
        /// The directory listing the leaf.
        directory: u64,
        /// The leaf's entry in it.
        entry: u32,
        /// The leaf page's offset.
        leaf: u64,
        /// The edge's index in the leaf.
        index: u32,
    },
}

impl Head {
    /// An empty bucket of `key`.
    pub(crate) const fn empty(key: Key) -> Self {
        Self {
            key,
            tier: Tier::Inline {
                count: 0,
                data: [0; 20],
            },
        }
    }

    /// How many edges the bucket holds.
    fn count(&self) -> u32 {
        match self.tier {
            Tier::Inline { count, .. } => u32::from(count),
            Tier::Array { count, .. } => u32::from(count),
            Tier::Hub { count, .. } => count,
        }
    }

    /// Whether the head fits a compact slot with values of `width`.
    fn compacts(&self, width: Width) -> bool {
        match self.tier {
            Tier::Inline { count, .. } => {
                usize::from(count) * width.stride() <= Slot::Compact.data()
            }
            Tier::Array { .. } | Tier::Hub { .. } => true,
        }
    }

    /// The head moved from a slot of `from` room to one of `to`: inline values move to the end of
    /// the targets' new room.
    fn moved(mut self, from: Slot, to: Slot, width: Width) -> Self {
        if let Tier::Inline { count, data } = &mut self.tier {
            *data = inline::relaid(data, *count, from, to, width.len());
        }
        self
    }
}

impl Bucket {
    /// The head stored at `at` with `slot`'s room.
    pub(crate) const fn new(at: u64, slot: Slot, head: Head) -> Self {
        Self { at, slot, head }
    }

    /// The bucket's key.
    pub(crate) const fn key(&self) -> Key {
        self.head.key
    }

    /// How many edges the bucket holds.
    pub(crate) fn count(&self) -> u32 {
        self.head.count()
    }

    /// Whether the head fits a compact slot with values of `width`.
    pub(crate) fn compacts(&self, width: Width) -> bool {
        self.head.compacts(width)
    }

    /// The head laid out for `slot` (its values, if inline, moved to that slot's room).
    pub(crate) fn moved_to(&self, slot: Slot, width: Width) -> Head {
        self.head.moved(self.slot, slot, width)
    }

    /// Writes the head back.
    fn save<M: Memory>(&self, store: &mut Store<M>) {
        let mut bytes = [0; FULL];
        let len = self.head.encode(self.slot, &mut bytes);
        store.write(self.at, le::slice(&bytes, 0, len));
    }

    /// Inserts an edge to `target` carrying `value` (of the bucket's label's width).
    ///
    /// The caller made sure the store can take [`PAGES_PER_EDGE`] pages, and that a hub's
    /// directory has room ([`Self::has_room`]).
    pub(crate) fn insert<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        target: u32,
        value: &[u8],
    ) {
        match self.head.tier {
            Tier::Inline { .. } => self.insert_inline(store, target, value),
            Tier::Array { .. } => self.insert_array(store, scratch, target, value),
            Tier::Hub { .. } => self.insert_hub(store, scratch, target, value),
        }
    }

    /// Whether an insert has the room it may need: a hub whose root is full cannot split a
    /// directory.
    pub(crate) fn has_room<M: Memory>(&self, store: &Store<M>) -> bool {
        match self.head.tier {
            Tier::Hub { directory, .. } => hub::has_room(store, directory),
            Tier::Inline { .. } | Tier::Array { .. } => true,
        }
    }

    /// Removes one edge to `target`, if there is one.
    pub(crate) fn remove<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        target: u32,
        width: Width,
    ) -> bool {
        let Some(spot) = self.find(store, target) else {
            return false;
        };
        match self.head.tier {
            Tier::Inline { .. } => self.remove_inline(store, spot, width),
            Tier::Array { .. } => self.remove_array(store, scratch, spot, width),
            Tier::Hub { .. } => self.remove_hub(store, scratch, spot, width),
        }
        true
    }

    /// Whether the bucket holds an edge to `target`.
    pub(crate) fn contains<M: Memory>(&self, store: &Store<M>, target: u32) -> bool {
        self.find(store, target).is_some()
    }

    /// Reads the value of an edge to `target` into `out` (the label's width), if there is one.
    pub(crate) fn value<M: Memory>(&self, store: &Store<M>, target: u32, out: &mut [u8]) -> bool {
        let Some(spot) = self.find(store, target) else {
            return false;
        };
        let width = out.len();
        if width == 0 {
            return true;
        }
        match (self.head.tier, spot) {
            (Tier::Inline { data, .. }, Spot::Index(i)) => {
                let cap = self.slot.cap_bytes(width);
                le::put(out, 0, le::slice(&data, cap + index(i) * width, width));
            }
            (Tier::Array { class, at, .. }, Spot::Index(i)) => {
                store.read(array::value_at(class, at, i, width), out);
            }
            (_, Spot::Leaf { leaf, index, .. }) => {
                store.read(hub::value_at(leaf, index, width), out);
            }
            (Tier::Hub { .. }, Spot::Index(_)) => return false,
        }
        true
    }

    /// Writes `value` to one edge to `target`, if there is one.
    pub(crate) fn set_value<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        target: u32,
        value: &[u8],
    ) -> bool {
        let Some(spot) = self.find(store, target) else {
            return false;
        };
        let width = value.len();
        if width == 0 {
            return true;
        }
        match (&mut self.head.tier, spot) {
            (Tier::Inline { data, .. }, Spot::Index(i)) => {
                let cap = self.slot.cap_bytes(width);
                le::put(data, cap + index(i) * width, value);
                self.save(store);
            }
            (Tier::Array { class, at, .. }, Spot::Index(i)) => {
                store.write(array::value_at(*class, *at, i, width), value);
            }
            (_, Spot::Leaf { leaf, index, .. }) => {
                store.write(hub::value_at(leaf, index, width), value);
            }
            (Tier::Hub { .. }, Spot::Index(_)) => return false,
        }
        true
    }

    /// Where an edge to `target` is, if there is one.
    fn find<M: Memory>(&self, store: &Store<M>, target: u32) -> Option<Spot> {
        match self.head.tier {
            Tier::Inline { count, data } => le::words(le::slice(&data, 0, usize::from(count) * 4))
                .position(|t| t == target)
                .and_then(|i| u32::try_from(i).ok())
                .map(Spot::Index),
            Tier::Array { count, at, .. } => {
                array::find(store, at, u32::from(count), target).map(Spot::Index)
            }
            Tier::Hub { directory, .. } => hub::find(store, directory, target),
        }
    }
}

/// A count or index as a buffer index.
fn index(i: u32) -> usize {
    usize::try_from(i).unwrap_or(usize::MAX)
}

/// The first index of a sorted run of `count` targets at `at` whose target is not below `target`.
fn lower_bound<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> u32 {
    let (mut low, mut high) = (0, count);
    while low < high {
        let mid = low + (high - low) / 2;
        if word(store, at + u64::from(mid) * 4) < target {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    low
}

/// The `u32` at `at`.
fn word<M: Memory>(store: &Store<M>, at: u64) -> u32 {
    let mut bytes = [0; 4];
    store.read(at, &mut bytes);
    u32::from_le_bytes(bytes)
}

/// Moves `len` bytes at `from` to `to` (they may overlap), through `buffer`.
fn shift<M: Memory>(store: &mut Store<M>, buffer: &mut [u8], from: u64, to: u64, len: usize) {
    if let Some(bytes) = buffer.get_mut(..len)
        && len > 0
    {
        store.read(from, bytes);
        store.write(to, bytes);
    }
}

/// Inserts `target` and `value` at index `i` of the `count` edges of the arrays at `targets` and
/// `values`, moving the later ones up.
fn insert_at<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    (targets, values): (u64, u64),
    (count, i): (u32, u32),
    (target, value): (u32, &[u8]),
) {
    let (from, rest) = (u64::from(i), index(count - i));
    let width = value.len();
    shift(
        store,
        &mut scratch.one,
        targets + from * 4,
        targets + from * 4 + 4,
        rest * 4,
    );
    store.write(targets + from * 4, &target.to_le_bytes());
    if width > 0 {
        let w = u64::try_from(width).unwrap_or(0);
        shift(
            store,
            &mut scratch.one,
            values + from * w,
            values + (from + 1) * w,
            rest * width,
        );
        store.write(values + from * w, value);
    }
}

/// Removes edge `i` of the `count` edges of the arrays at `targets` and `values`, moving the later
/// ones down.
fn remove_at<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    (targets, values): (u64, u64),
    (count, i): (u32, u32),
    width: usize,
) {
    let (from, rest) = (u64::from(i), index(count - i - 1));
    shift(
        store,
        &mut scratch.one,
        targets + (from + 1) * 4,
        targets + from * 4,
        rest * 4,
    );
    if width > 0 {
        let w = u64::try_from(width).unwrap_or(0);
        shift(
            store,
            &mut scratch.one,
            values + (from + 1) * w,
            values + from * w,
            rest * width,
        );
    }
}

/// The page holding `PAGE`-aligned offset `at`, as a head records it.
fn page_of(at: u64) -> u32 {
    u32::try_from(at / PAGE).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    #[test]
    fn tail_room_is_the_tail() {
        assert_eq!(super::TAIL_ROOM, usize::try_from(super::TAIL).unwrap());
    }
}
