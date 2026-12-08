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

#[cfg(verus_keep_ghost)]
use crate::bucket::names_of;
use crate::bucket::{Bucket, FULL, Head, Place, Slot};
use crate::edge::{Key, Width};
use crate::labels::Labels;
use crate::le;
#[cfg(verus_keep_ghost)]
use crate::le::{fits, u64_of, window};
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{NODE_RECORD, bytes_of};
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes of a record's edge part.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const RECORD: usize = 24;

/// Bytes between a list's heads.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const STRIDE: u64 = 24;

/// The most heads a list holds: a page of them.
const MOST: u8 = 170;

const EMPTY: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const ONE: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const TWO: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LIST: u8 = 3;

/// A record's bytes, read once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Record {
    /// The record's offset.
    at: u64,
    bytes: [u8; RECORD],
    /// The node whose record it is.
    #[cfg(verus_keep_ghost)]
    node: Ghost<int>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// A record's shape, from its first byte.
pub(crate) open spec fn shape_of(bytes: Seq<u8>) -> u8 {
    bytes[0] & 3
}

/// A list's length, from a record's bytes.
pub(crate) open spec fn len_of(bytes: Seq<u8>) -> int {
    bytes[1] as int
}

/// A list's offset, from a record's bytes.
pub(crate) open spec fn base_of(bytes: Seq<u8>) -> int {
    u64_of(window(bytes, 8, 8)) as int
}

/// Where entry `i` of the list at `base` is.
pub(crate) open spec fn entry_at(base: int, i: int) -> Place {
    Place::Listed { at: (base + STRIDE * i) as u64 }
}

/// Whether bucket `b`'s head is where its place says: in node `node`'s record or in the bytes
/// the graph owns.
pub(crate) open spec fn held<M>(store: &Store<M>, node: int, b: Bucket) -> bool {
    match b.place_of() {
        Place::Record { from, slot, at } => {
            &&& at == store.spec_record_at(node)
            &&& from + slot.size() <= RECORD
            &&& b.head_of().fits(slot)
            &&& b.head_of().written(slot, store.record_bytes(node).subrange(from as int, from + slot.size()))
        },
        Place::Listed { at } => {
            &&& store.owns(at as int, FULL as int)
            &&& b.head_of().fits(Slot::Full)
            &&& b.head_of().written(Slot::Full, bytes_of(store.owned(), at as nat, FULL as nat))
        },
    }
}

impl Record {
    /// The node whose record it is.
    pub(crate) closed spec fn node_of(&self) -> int {
        self.node@
    }

    /// Read from the store: node `node_of()`'s record, at its offset.
    pub(crate) closed spec fn read_from<M>(&self, store: &Store<M>) -> bool {
        &&& 0 <= self.node@ < store.nodes()
        &&& store.record_bytes(self.node@).len() == NODE_RECORD
        &&& self.at == store.spec_record_at(self.node@)
        &&& self.bytes@ == store.record_bytes(self.node@).subrange(0, RECORD as int)
    }

    /// A list the record names is the graph's, and its offsets fit a `u64`.
    pub(crate) closed spec fn lists_owned<M>(&self, store: &Store<M>) -> bool {
        shape_of(self.bytes@) == LIST ==> {
            &&& store.owns(base_of(self.bytes@), STRIDE * len_of(self.bytes@))
            &&& base_of(self.bytes@) + STRIDE * len_of(self.bytes@) <= u64::MAX
        }
    }

    /// Where a head with `slot`'s room from byte `from` of the record is.
    pub(crate) closed spec fn place_spec(&self, from: u8, slot: Slot) -> Place {
        Place::Record { from, slot, at: self.at }
    }

    /// Whether the record names `place` as one of its heads'.
    pub(crate) closed spec fn names(&self, place: Place) -> bool {
        let bytes = self.bytes@;
        match shape_of(bytes) {
            ONE => place == Place::Record { from: 1, slot: Slot::Full, at: self.at },
            TWO => place == Place::Record { from: 1, slot: Slot::Compact, at: self.at }
                || place == Place::Record { from: 12, slot: Slot::Compact, at: self.at },
            LIST => exists|i: int| 0 <= i < len_of(bytes) && place == #[trigger] entry_at(base_of(bytes), i),
            _ => false,
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Node `node`'s record, if there is such a node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
        ensures
            r matches Some(record) ==> record.read_from(store) && record.node_of() == node,
            r is None ==> node >= store.nodes(),
    ))]
    pub(crate) fn read<M: Memory>(store: &Store<M>, node: u32) -> Option<Self> {
        let id = u64::from(node);
        if id >= store.node_count() {
            return None;
        }
        let at = store.record_at(id);
        let mut bytes = [0; RECORD];
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(id));
        store.read_record(at, 0, &mut bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_record_len(id as int);
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {node: Ghost(id as int)}
        let record = Self {
            at,
            bytes,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            node: erased!(Ghost),
        };
        Some(record)
    }

    /// The bucket of `key`, if the node has one: a head of `key` held where the record names it,
    /// or none such.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    pub(crate) fn find<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        match self.shape() {
            ONE => self.head(store, Slot::Full, 1, key),
            TWO => match self.head(store, Slot::Compact, 1, key) {
                Some(b) => Some(b),
                None => self.head(store, Slot::Compact, 12, key),
            },
            LIST => self.listed(store, key),
            _ => None,
        }
    }

    /// The bucket in `slot` at byte `from` of the record, if a head is written there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.read_from(store),
            from + slot.size() <= RECORD,
        ensures
            r matches Some(b) ==> b.place_of() == self.place_spec(from, slot) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == self.place_spec(from, slot)
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the store is for the proofs")
    )]
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure"
    )]
    fn any_head<M: Memory>(&self, store: &Store<M>, slot: Slot, from: u8) -> Option<Bucket> {
        let bytes = le::slice(&self.bytes, usize::from(from), slot.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= store.record_bytes(self.node@).subrange(from as int, from + slot.size()));
        }
        match Head::decode(slot, bytes) {
            Some(h) => Some(Bucket::new(self.place(from, slot), h)),
            None => None,
        }
    }

    /// The bucket of `key` in `slot` at byte `from` of the record, if its head is there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.read_from(store),
            from + slot.size() <= RECORD,
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && b.place_of() == self.place_spec(from, slot)
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == self.place_spec(from, slot)
                && held(store, self.node_of(), b) ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    fn head<M: Memory>(&self, store: &Store<M>, slot: Slot, from: u8, key: Key) -> Option<Bucket> {
        let bytes = le::slice(&self.bytes, usize::from(from), slot.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= store.record_bytes(self.node@).subrange(from as int, from + slot.size()));
            assert forall|b: Bucket| b.place_of() == self.place_spec(from, slot)
                && held(store, self.node_of(), b) implies names_of(bytes@, key) == (#[trigger] b.head_of().spec_key() == key) by {
                b.head_of().lemma_names(slot, bytes@, key);
            }
        }
        if !Head::names(bytes, key) {
            return None;
        }
        let found = self.any_head(store, slot, from);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Some(b) = found {
                b.head_of().lemma_names(slot, bytes@, key);
            }
        }
        found
    }

    /// The bucket of `key` in the record's list, if its head is there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            shape_of(self.bytes@) == LIST,
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    #[expect(clippy::collapsible_if, reason = "Verus has no let chains")]
    fn listed<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        let (len, _, base) = self.list();
        let mut i: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf(),
                self.read_from(store),
                self.lists_owned(store),
                shape_of(self.bytes@) == LIST,
                len as int == len_of(self.bytes@),
                base as int == base_of(self.bytes@),
                i <= len,
                forall|k: int, b: Bucket| 0 <= k < i && b.place_of() == #[trigger] entry_at(base as int, k)
                    && #[trigger] held(store, self.node_of(), b) ==> b.head_of().spec_key() != key,
            decreases len - i,
        ))]
        while i < len {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(STRIDE * i + FULL <= STRIDE * len);
            }
            let at = base + u64::from(i) * STRIDE;
            let mut bytes = [0; FULL];
            store.read(at, &mut bytes);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|b: Bucket| b.place_of() == (Place::Listed { at })
                    && held(store, self.node_of(), b) implies names_of(bytes@, key) == (#[trigger] b.head_of().spec_key() == key) by {
                    b.head_of().lemma_names(Slot::Full, bytes@, key);
                }
            }
            if Head::names(&bytes, key) {
                if let Some(h) = Head::decode(Slot::Full, &bytes) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        h.lemma_names(Slot::Full, bytes@, key);
                        assert(Place::Listed { at } == entry_at(base as int, i as int));
                        assert(self.names(Place::Listed { at }));
                    }
                    return Some(Bucket::new(Place::Listed { at }, h));
                }
            }
            i += 1;
        }
        None
    }

    /// Where a head with `slot`'s room from byte `from` of the record is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.place_spec(from, slot),
    ))]
    const fn place(&self, from: u8, slot: Slot) -> Place {
        Place::Record {
            from,
            slot,
            at: self.at,
        }
    }

    /// The record's shape.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == shape_of(self.bytes@),
    ))]
    const fn shape(&self) -> u8 {
        self.bytes[0] & 3
    }

    /// A list's length, class and offset.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.0 as int == len_of(self.bytes@),
            r.2 as int == base_of(self.bytes@),
    ))]
    fn list(&self) -> (u8, u8, u64) {
        (self.bytes[1], self.bytes[2], le::u64_at(&self.bytes, 8))
    }
}

impl Record {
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
                let one = self.any_head(store, Slot::Full, 1)?;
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
                let a = self.any_head(store, Slot::Compact, 1)?;
                let b = self.any_head(store, Slot::Compact, 12)?;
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
