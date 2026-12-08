//! The edge part of a node's record: its first 24 bytes, naming where its buckets' heads are. The
//! last 8 of the record's 32 are left for node labels.
//!
//! The first byte is the record's shape:
//!
//! - empty: no buckets;
//! - one: a full head in bytes 1 to 23;
//! - two: compact heads in bytes 1 to 11 and 12 to 22;
//! - list: the number of heads (byte 1), the class of the extent listing them (byte 2) and its
//!   offset (bytes 8 to 15); each listed head is full, 24 bytes apart.
//!
//! A node with out- and in-edges of one label has two heads, so two keys fit the record and one
//! read finds either bucket.

use crate::bucket::{Bucket, FULL, Head, Place, Slot};
use crate::edge::{Key, Width};
use crate::labels::Labels;
use crate::le;
use crate::store::{Class, Store};
use lara_graph::Memory;

/// Bytes of a record's edge part.
pub(crate) const RECORD: usize = 24;

/// Bytes between a list's heads.
const STRIDE: u64 = 24;

/// The most heads a list holds: a page of them.
const MOST: u8 = 170;

const EMPTY: u8 = 0;
const ONE: u8 = 1;
const TWO: u8 = 2;
const LIST: u8 = 3;

/// A record's bytes, read once.
pub(crate) struct Record {
    /// The record's offset.
    at: u64,
    bytes: [u8; RECORD],
}

impl Record {
    /// Node `node`'s record, if there is such a node.
    pub(crate) fn read<M: Memory>(store: &Store<M>, node: u32) -> Option<Self> {
        let id = u64::from(node);
        if id >= store.node_count() {
            return None;
        }
        let at = store.record_at(id);
        let mut bytes = [0; RECORD];
        store.read_record(at, 0, &mut bytes);
        Some(Self { at, bytes })
    }

    /// The bucket of `key`, if the node has one.
    pub(crate) fn find<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        match self.shape() {
            ONE => self.head(Slot::Full, 1, key),
            TWO => self
                .head(Slot::Compact, 1, key)
                .or_else(|| self.head(Slot::Compact, 12, key)),
            LIST => {
                let (len, _, base) = self.list();
                (0..u64::from(len)).find_map(|i| {
                    let at = base + i * STRIDE;
                    let mut bytes = [0; FULL];
                    store.read(at, &mut bytes);
                    if !Head::names(&bytes, key) {
                        return None;
                    }
                    Head::decode(Slot::Full, &bytes).map(|h| Bucket::new(Place::Listed { at }, h))
                })
            }
            _ => None,
        }
    }

    /// Whether the node can take buckets of `missing` keys more.
    pub(crate) fn has_room_for(&self, missing: usize) -> bool {
        let held = match self.shape() {
            ONE => 1,
            TWO => 2,
            LIST => usize::from(self.list().0),
            _ => 0,
        };
        held + missing <= usize::from(MOST)
    }

    /// Makes an empty bucket of `key`, which the node lacks. The caller made sure the node has
    /// room ([`Self::has_room_for`]) and the store can take a page.
    pub(crate) fn make<M: Memory>(
        mut self,
        store: &mut Store<M>,
        labels: &Labels,
        key: Key,
    ) -> Option<Bucket> {
        let fresh = Head::empty(key);
        match self.shape() {
            EMPTY => {
                self.bytes = [0; RECORD];
                self.bytes[0] = ONE;
                store.write_record(self.at, 0, &self.bytes);
                Some(Bucket::new(self.place(1, Slot::Full), fresh))
            }
            ONE => {
                let one = self.any_head(Slot::Full, 1)?;
                let width = labels.width(one.key().label());
                if one.compacts(width) {
                    let mut bytes = [0; RECORD];
                    bytes[0] = TWO;
                    put_head(
                        &mut bytes,
                        1,
                        Slot::Compact,
                        &one.moved_to(Slot::Compact, width),
                    );
                    put_head(&mut bytes, 12, Slot::Compact, &fresh);
                    store.write_record(self.at, 0, &bytes);
                    Some(Bucket::new(self.place(12, Slot::Compact), fresh))
                } else {
                    self.to_list(store, labels, &[one], fresh)
                }
            }
            TWO => {
                let a = self.any_head(Slot::Compact, 1)?;
                let b = self.any_head(Slot::Compact, 12)?;
                self.to_list(store, labels, &[a, b], fresh)
            }
            _ => self.push(store, fresh),
        }
    }

    /// Moves `heads` to a new list, with `fresh` after them.
    fn to_list<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        heads: &[Bucket],
        fresh: Head,
    ) -> Option<Bucket> {
        let class = Class::fitting(STRIDE * 4)?;
        let base = store.take(class);
        for (i, bucket) in (0..).zip(heads) {
            let width: Width = labels.width(bucket.key().label());
            write_full(
                store,
                base + i * STRIDE,
                &bucket.moved_to(Slot::Full, width),
            );
        }
        let len = u8::try_from(heads.len()).ok()?;
        let at = base + u64::from(len) * STRIDE;
        write_full(store, at, &fresh);
        let mut bytes = [0; RECORD];
        bytes[0] = LIST;
        bytes[1] = len + 1;
        bytes[2] = class.index();
        le::put_u64(&mut bytes, 8, base);
        store.write_record(self.at, 0, &bytes);
        Some(Bucket::new(Place::Listed { at }, fresh))
    }

    /// Appends `fresh` to the list, moving it to a larger extent when it is full.
    fn push<M: Memory>(&mut self, store: &mut Store<M>, fresh: Head) -> Option<Bucket> {
        let (len, class, base) = self.list();
        let class = Class::of(class)?;
        let mut base = base;
        let mut class = class;
        if u64::from(len) * STRIDE + STRIDE > class.bytes() {
            let larger = class.larger()?;
            let moved = store.take(larger);
            let mut bytes = [0; 4096];
            let used = bytes.get_mut(..usize::from(len) * 24)?;
            store.read(base, used);
            store.write(moved, used);
            store.give(class, base);
            (base, class) = (moved, larger);
            le::put_u64(&mut self.bytes, 8, base);
            self.bytes[2] = class.index();
        }
        let at = base + u64::from(len) * STRIDE;
        write_full(store, at, &fresh);
        self.bytes[1] = len + 1;
        store.write_record(self.at, 0, &self.bytes);
        Some(Bucket::new(Place::Listed { at }, fresh))
    }

    /// Where a head with `slot`'s room from byte `from` of the record is.
    const fn place(&self, from: u8, slot: Slot) -> Place {
        Place::Record {
            from,
            slot,
            at: self.at,
        }
    }

    /// The record's shape.
    fn shape(&self) -> u8 {
        self.bytes[0] & 3
    }

    /// A list's length, class and offset.
    fn list(&self) -> (u8, u8, u64) {
        (self.bytes[1], self.bytes[2], le::u64_at(&self.bytes, 8))
    }

    /// The head of `key` in `slot` at byte `from` of the record, if it is there.
    fn head(&self, slot: Slot, from: u8, key: Key) -> Option<Bucket> {
        let from_at = usize::from(from);
        let bytes = self.bytes.get(from_at..from_at + slot.len())?;
        if !Head::names(bytes, key) {
            return None;
        }
        self.any_head(slot, from)
    }

    /// The head in `slot` at byte `from` of the record.
    fn any_head(&self, slot: Slot, from: u8) -> Option<Bucket> {
        let from_at = usize::from(from);
        let bytes = self.bytes.get(from_at..from_at + slot.len())?;
        Head::decode(slot, bytes).map(|h| Bucket::new(self.place(from, slot), h))
    }
}

/// Writes `head` into `bytes` at `at` for `slot`.
fn put_head(bytes: &mut [u8; RECORD], at: usize, slot: Slot, head: &Head) {
    let mut out = [0; FULL];
    let len = head.encode(slot, &mut out);
    le::put(bytes, at, le::slice(&out, 0, len));
}

/// Writes `head` as a full head at `at`.
fn write_full<M: Memory>(store: &mut Store<M>, at: u64, head: &Head) {
    let mut out = [0; FULL];
    let len = head.encode(Slot::Full, &mut out);
    store.write(at, le::slice(&out, 0, len));
}
