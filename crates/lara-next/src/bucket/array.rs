//! Array buckets: a sorted array in one slab extent, `[targets; cap][values; cap]`.

use super::search::{lower_bound, word};
use super::{ARRAY_MAX, Bucket, Scratch, Spot, Tier, index, insert_at, remove_at};
use crate::edge::Width;
use crate::le;
use crate::store::{Class, Store};
use lara_graph::Memory;

/// Arrays this short are read whole when searched.
const SCAN: u32 = 32;

/// Bytes of [`SCAN`] targets.
const SCAN_BYTES: usize = 128;

/// How many edges an extent of `class` holds with values of `width` bytes.
pub(super) fn cap(class: Class, width: usize) -> u32 {
    u32::try_from(class.bytes() / u64::try_from(4 + width).unwrap_or(u64::MAX)).unwrap_or(0)
}

/// Where the values of an array of `class` at `at` start.
pub(super) fn values_of(class: Class, at: u64, width: usize) -> u64 {
    at + u64::from(cap(class, width)) * 4
}

/// Where the value of edge `i` of an array of `class` at `at` is.
pub(super) fn value_at(class: Class, at: u64, i: u32, width: usize) -> u64 {
    values_of(class, at, width) + u64::from(i) * u64::try_from(width).unwrap_or(0)
}

/// How many edges an array holds before its bucket becomes a hub.
pub(super) fn most(width: usize) -> u32 {
    ARRAY_MAX.min(cap(Class::PAGE, width))
}

/// The index of an edge to `target` among the `count` sorted targets at `at`, if there is one.
pub(super) fn find<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> Option<u32> {
    if count <= SCAN {
        let mut bytes = [0; SCAN_BYTES];
        let bytes = bytes.get_mut(..index(count) * 4)?;
        store.read(at, bytes);
        return le::words(bytes)
            .position(|t| t == target)
            .and_then(|i| u32::try_from(i).ok());
    }
    let i = lower_bound(store, at, count, target);
    (i < count && word(store, at + u64::from(i) * 4) == target).then_some(i)
}

/// Where `target` goes among the `count` sorted targets at `at`: after every one not above it.
fn position_for<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> u32 {
    if count <= SCAN {
        let mut bytes = [0; SCAN_BYTES];
        let bytes = bytes.get_mut(..index(count) * 4).unwrap_or_default();
        store.read(at, bytes);
        let after = le::words(bytes).take_while(|&t| t <= target).count();
        return u32::try_from(after).unwrap_or(count);
    }
    lower_bound(store, at, count, target)
}

impl Bucket {
    /// Inserts in order, moving to a larger extent when the array is full, or to a hub when it
    /// is as large as arrays get.
    pub(super) fn insert_array<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        target: u32,
        value: &[u8],
    ) {
        let Tier::Array { count, class, at } = self.head.tier else {
            return;
        };
        let (width, n) = (value.len(), u32::from(count));
        if n >= most(width) {
            self.make_hub(store, scratch, (at, values_of(class, at, width), n), width);
            store.give(class, at);
            self.insert_hub(store, scratch, target, value);
            return;
        }
        let i = position_for(store, at, n, target);
        if n < cap(class, width) {
            insert_at(
                store,
                scratch,
                (at, values_of(class, at, width)),
                (n, i),
                (target, value),
            );
            self.head.tier = Tier::Array {
                count: count + 1,
                class,
                at,
            };
        } else {
            let Some(larger) = class.larger() else {
                return;
            };
            let moved = grown(store, scratch, (class, at, n), larger, (i, target, value));
            store.give(class, at);
            self.head.tier = Tier::Array {
                count: count + 1,
                class: larger,
                at: moved,
            };
        }
        self.save(store);
    }

    /// Removes the edge at `spot`.
    pub(super) fn remove_array<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        spot: Spot,
        width: Width,
    ) {
        let (Tier::Array { count, class, at }, Spot::Index(i)) = (self.head.tier, spot) else {
            return;
        };
        let w = width.len();
        remove_at(
            store,
            scratch,
            (at, values_of(class, at, w)),
            (u32::from(count), i),
            w,
        );
        self.head.tier = Tier::Array {
            count: count - 1,
            class,
            at,
        };
        self.save(store);
    }
}

/// Copies the `n` edges of the array of `class` at `at` into a new extent of `larger`, with
/// `target` and `value` inserted at index `i`, returning the new extent.
fn grown<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    (class, at, n): (Class, u64, u32),
    larger: Class,
    (i, target, value): (u32, u32, &[u8]),
) -> u64 {
    let moved = store.take(larger);
    let width = value.len();
    let (n, i) = (index(n), index(i));
    let buffer = &mut scratch.one;
    if let Some(bytes) = buffer.get_mut(..n * 4 + 4) {
        store.read(at, bytes.get_mut(..n * 4).unwrap_or_default());
        bytes.copy_within(i * 4..n * 4, i * 4 + 4);
        le::put_u32(bytes, i * 4, target);
        store.write(moved, bytes);
    }
    if width > 0
        && let Some(bytes) = buffer.get_mut(..(n + 1) * width)
    {
        store.read(
            values_of(class, at, width),
            bytes.get_mut(..n * width).unwrap_or_default(),
        );
        bytes.copy_within(i * width..n * width, (i + 1) * width);
        le::put(bytes, i * width, value);
        store.write(values_of(larger, moved, width), bytes);
    }
    moved
}
