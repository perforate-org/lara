//! Mixed buckets: one extent holding the edges of several of a node's small label buckets,
//! grouped by key.
//!
//! A node with edges of many labels pays a list entry for each `(label, direction)` bucket, and a
//! run of its own for each that passes two edges: on a graph of a few labels most nodes do. A
//! mixed bucket holds those small buckets together, in one extent named by one list entry (see
//! `label_bucket_list`). A table at its front names each key with its counts; the slots follow,
//! each key's together, in the table's order. A key's positions are its own: its n-th slot,
//! tombstones included, is its position n. Other keys' slots coming and going move its group but
//! never renumber it, and a key moved out to a bucket of its own ([`Image::take`]) keeps them,
//! its slots copied in order.
//!
//! A [`Mixed`] descriptor is one key's view of the extent: the extent, the key, and its counts.
//! The list entry holds the extent alone; a lookup reads the table to build the view.
//!
//! # Layout
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Keys in the table               ↕ 1 byte
//! ----------------------------------------
//! Slots in use, tombstones        ↕ 1 byte
//!   included
//! ---------------------------------------- <- Offset 2
//! Table, in key order             ↕ 5 bytes a key: its label (2 bytes, little-endian), its
//!                                                  direction (0 out, 1 in, 2 undirected), its
//!                                                  slots in use and its live ones
//! ----------------------------------------
//! Slots                           ↕ 4 bytes each (as a run's), each key's together in the
//!                                   table's order, then room for more
//! ----------------------------------------
//! ```
//!
//! The capacity is what the extent has room for past the table: `(bytes - 2 - 5 * keys) / 4`.
//! A key's slots are one run of bytes, so a read of them is a run's. A key joining the table
//! moves the slots, so it, like growth, rewrites the extent whole ([`Image`]); an append to a
//! key already there shifts the groups after it by one slot, in place.

use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::{
    Descriptor, Group, Mixed, Run, SLOT_BYTES, Slot, TINY_SLOTS, Tiny, run_class,
};
use crate::bucket::rank;
use crate::id::{Direction, EdgeLabel, NodeId, Position};
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, Extent, PageStore, Pages};
use crate::store::units::ByteOffset;
use alloc::vec::Vec;

/// The most slots a mixed bucket holds, tombstones included: past it, its largest key moves to a
/// bucket of its own. Tests use a handful, so that keys move out early.
pub(crate) const LIMIT: u32 = crate::store::scale::Scale::pick(6, 32);
/// Slots a mixed bucket can hold: as many as its count byte takes.
const MAX_SLOTS: usize = 255;
#[expect(
    clippy::as_conversions,
    reason = "a u32 below 2^16 widens losslessly; `From` is not const"
)]
const _: () = assert!((LIMIT as usize) < MAX_SLOTS);
/// Bytes before the table: the key count and the slot count.
const HEAD: usize = 2;
/// Bytes a key takes in the table: its label, its direction and its two counts.
const KEY_BYTES: usize = 5;
/// Where a table entry keeps its key's slots in use; its live ones follow.
const COUNTS_AT: usize = 3;
/// Bytes a slot's word takes, as a run's.
#[expect(
    clippy::as_conversions,
    reason = "a u32 of 4 widens losslessly; `From` is not const"
)]
const WORD: usize = SLOT_BYTES as usize;

/// A mixed extent's bytes, as read.
#[derive(Clone, Copy)]
pub(crate) struct Bytes<'a>(&'a [u8]);

impl<'a> Bytes<'a> {
    fn byte(&self, at: usize) -> u8 {
        self.0
            .get(at)
            .copied()
            .unwrap_or_else(|| corrupt("mixed bucket"))
    }

    fn keys(&self) -> usize {
        usize::from(self.byte(0))
    }

    /// Slots in use, tombstones included.
    pub(crate) fn stored(&self) -> usize {
        usize::from(self.byte(1))
    }

    /// Table entry `i`: its key and counts.
    fn entry(&self, i: usize) -> (LabelBucketKey, u8, u8) {
        let at = HEAD + i * KEY_BYTES;
        let Some(&[l0, l1, direction, stored, live]) = self
            .0
            .get(at..)
            .and_then(|bytes| bytes.first_chunk::<KEY_BYTES>())
        else {
            corrupt("mixed bucket table");
        };
        let key = LabelBucketKey {
            label: EdgeLabel::new(u16::from_le_bytes([l0, l1])),
            direction: direction_of(direction),
        };
        (key, stored, live)
    }

    /// `key`'s view of these bytes, in `extent`: no slots when the table has no group of it.
    pub(crate) fn view(&self, extent: Extent, key: LabelBucketKey) -> Mixed {
        let mut start = 0;
        for index in 0..self.keys() {
            let (each, stored, live) = self.entry(index);
            if each == key {
                return self.mixed(extent, (index, start), (key, stored, live));
            }
            start += usize::from(stored);
        }
        self.mixed(extent, (self.keys(), start), (key, 0, 0))
    }

    /// The views of every key in the table, in key order.
    #[cfg(test)]
    fn views(self, extent: Extent) -> Vec<Mixed> {
        let mut keys = Keys::of(self, extent);
        core::iter::from_fn(|| keys.next_before(None)).collect()
    }

    /// The view of table entry `index`, `(key, stored, live)`, whose slots start `start` slots in.
    fn mixed(
        &self,
        extent: Extent,
        (index, start): (usize, usize),
        (key, stored, live): (LabelBucketKey, u8, u8),
    ) -> Mixed {
        Mixed {
            extent,
            label: key.label,
            direction: key.direction,
            stored,
            live,
            group: Group {
                index: count(index),
                start: count(start),
                keys: count(self.keys()),
            },
        }
    }

    /// The words of the slots in use.
    fn words(&self) -> &'a [[u8; WORD]] {
        let at = HEAD + self.keys() * KEY_BYTES;
        self.0
            .get(at..)
            .and_then(|bytes| bytes.as_chunks::<WORD>().0.get(..self.stored()))
            .unwrap_or_else(|| corrupt("mixed bucket slots"))
    }
}

/// Slots an extent of `len` bytes holds beside a table of `keys` keys.
const fn capacity(len: usize, keys: usize) -> usize {
    len.saturating_sub(HEAD + keys * KEY_BYTES) / WORD
}

const fn direction_code(direction: Direction) -> u8 {
    match direction {
        Direction::Outgoing => 0,
        Direction::Incoming => 1,
        Direction::Undirected => 2,
    }
}

fn direction_of(code: u8) -> Direction {
    match code {
        0 => Direction::Outgoing,
        1 => Direction::Incoming,
        2 => Direction::Undirected,
        _ => corrupt("mixed bucket direction"),
    }
}

fn byte_offset(extent: Extent, at: usize) -> ByteOffset {
    ByteOffset::new(extent.offset().get() + u64::try_from(at).unwrap_or(u64::MAX))
}

fn extent_len(extent: Extent) -> usize {
    usize::try_from(extent.len()).unwrap_or(0)
}

fn count(n: usize) -> u8 {
    u8::try_from(n).unwrap_or_else(|_| corrupt("mixed bucket count"))
}

/// Reads `extent` and gives its bytes to `f`.
pub(crate) fn with_bytes<M: Memory, R>(
    view: &Pages<'_, M>,
    extent: Extent,
    f: impl FnOnce(Bytes<'_>) -> R,
) -> R {
    view.with_read(extent.offset(), extent_len(extent), |bytes| f(Bytes(bytes)))
}

/// The keys of a mixed bucket's table, in key order, each read with its view as a walk comes to
/// it: a walk of a mixed list builds no list of views.
pub(crate) struct Keys<'a> {
    /// The table's entries.
    table: &'a [[u8; KEY_BYTES]],
    extent: Extent,
    /// The next key's index in the table.
    index: u8,
    /// Where the next key's slots start.
    start: u8,
}

impl<'a> Keys<'a> {
    /// The keys of `bytes`, the mixed bucket in `extent`, from the first.
    pub(crate) fn of(bytes: Bytes<'a>, extent: Extent) -> Self {
        let table = bytes
            .0
            .get(HEAD..)
            .and_then(|table| table.as_chunks::<KEY_BYTES>().0.get(..bytes.keys()))
            .unwrap_or_else(|| corrupt("mixed bucket table"));
        Self {
            table,
            extent,
            index: 0,
            start: 0,
        }
    }

    /// The next key's view, if there is a next key and it sorts before `before` (any, for `None`).
    pub(crate) fn next_before(&mut self, before: Option<LabelBucketKey>) -> Option<Mixed> {
        let &[l0, l1, direction, stored, live] = self.table.get(usize::from(self.index))?;
        let key = LabelBucketKey {
            label: EdgeLabel::new(u16::from_le_bytes([l0, l1])),
            direction: direction_of(direction),
        };
        if before.is_some_and(|before| key >= before) {
            return None;
        }
        let view = Mixed {
            extent: self.extent,
            label: key.label,
            direction: key.direction,
            stored,
            live,
            group: Group {
                index: self.index,
                start: self.start,
                keys: count(self.table.len()),
            },
        };
        // The table holds at most 255 keys (its count is a byte), and their slots at most 255.
        self.index = self.index.wrapping_add(1);
        self.start = self
            .start
            .checked_add(stored)
            .unwrap_or_else(|| corrupt("mixed bucket slots"));
        Some(view)
    }
}

/// `key`'s view of the mixed bucket in `extent`.
pub(crate) fn resolve<M: Memory>(
    view: &Pages<'_, M>,
    extent: Extent,
    key: LabelBucketKey,
) -> Mixed {
    with_bytes(view, extent, |bytes| bytes.view(extent, key))
}

/// The labels of the mixed bucket in `extent`'s keys.
pub(crate) fn labels<M: Memory>(view: &Pages<'_, M>, extent: Extent) -> Vec<EdgeLabel> {
    with_bytes(view, extent, |bytes| {
        let mut keys = Keys::of(bytes, extent);
        core::iter::from_fn(|| keys.next_before(None))
            .map(|m| m.key().label)
            .collect()
    })
}

/// Slots in use in the mixed bucket in `extent`, tombstones included.
pub(crate) fn stored<M: Memory>(view: &Pages<'_, M>, extent: Extent) -> u32 {
    let [_, stored] = view.read_array(extent.offset());
    u32::from(stored)
}

/// Whether the mixed bucket in `extent` has no room for another slot: its count byte is full.
pub(crate) fn is_full<M: Memory>(view: &Pages<'_, M>, extent: Extent) -> bool {
    usize::try_from(stored(view, extent)).unwrap_or(usize::MAX) >= MAX_SLOTS
}

/// The slots of a plain bucket a mixed bucket can take, tombstones included, in position order:
/// a tiny bucket's, or a run's without values beside them. `None` for any other.
pub(crate) fn mixable_slots<M: Memory>(d: &Descriptor, view: &Pages<'_, M>) -> Option<Vec<Slot>> {
    match d {
        Descriptor::Tiny(tiny) => Some(tiny.slots().to_vec()),
        Descriptor::Run(run) if run.values.is_none() => {
            let len = usize::from(run.stored) * WORD;
            Some(view.with_read(run.extent.offset(), len, |bytes| {
                bytes
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|&word| Slot::decode(word))
                    .collect()
            }))
        }
        Descriptor::Run(_) | Descriptor::Paged(_) | Descriptor::Mixed(_) => None,
    }
}

/// A plain bucket of `slots`, a key moved out of a mixed bucket: tiny when its list entry holds
/// them, else a run of its own.
pub(crate) fn plain_of<M: Memory>(
    slots: &[Slot],
    store: &mut PageStore<M>,
) -> Result<Descriptor, WriteError> {
    if slots.len() <= TINY_SLOTS {
        return Ok(Descriptor::Tiny(
            slots
                .iter()
                .fold(Tiny::EMPTY, |tiny, &slot| tiny.push(slot)),
        ));
    }
    let count = |n: usize| u16::try_from(n).unwrap_or_else(|_| corrupt("mixed bucket count"));
    let stored = count(slots.len());
    let extent = store.allocate(run_class(u32::from(stored), None))?;
    let bytes: Vec<u8> = slots.iter().flat_map(|slot| slot.encode()).collect();
    store.write(extent.offset(), &bytes);
    let live = slots
        .iter()
        .filter(|slot| matches!(slot, Slot::Live(_)))
        .count();
    Ok(Descriptor::Run(Run {
        extent,
        stored,
        live: count(live),
        values: None,
    }))
}

/// Where the slots of `m`'s key start.
fn words_at(m: &Mixed) -> usize {
    HEAD + usize::from(m.group.keys) * KEY_BYTES + usize::from(m.group.start) * WORD
}

/// Where `m`'s key's slots start: one run of words, read as a run's.
pub(crate) fn slots_at(m: &Mixed) -> ByteOffset {
    byte_offset(m.extent, words_at(m))
}

/// Where `m`'s key's counts are in its table entry.
fn counts_at(m: &Mixed) -> ByteOffset {
    byte_offset(
        m.extent,
        HEAD + usize::from(m.group.index) * KEY_BYTES + COUNTS_AT,
    )
}

/// Where the word of `m`'s key's position `at` is, if `at` is in use.
fn locate(m: &Mixed, at: Position) -> Option<ByteOffset> {
    if at.index() >= u32::from(m.stored) {
        return None;
    }
    let n = usize::try_from(at.index()).ok()?;
    Some(byte_offset(m.extent, words_at(m) + n * WORD))
}

/// The live edge at `at`, if any.
#[inline(never)]
pub(crate) fn get<M: Memory>(m: &Mixed, view: &Pages<'_, M>, at: Position) -> Option<NodeId> {
    let word_at = locate(m, at)?;
    match Slot::decode(view.read_array(word_at)) {
        Slot::Live(target) => Some(target),
        Slot::Tombstone => None,
    }
}

/// Removes the edge at `at`: its slot becomes a tombstone. Returns the next view and the
/// removed edge's target, or `None` when no live edge is there.
#[inline(never)]
pub(crate) fn remove<M: Memory>(
    m: Mixed,
    at: Position,
    store: &mut PageStore<M>,
) -> Option<(Mixed, NodeId)> {
    let word_at = locate(&m, at)?;
    let Slot::Live(target) = Slot::decode(store.pages().read_array(word_at)) else {
        return None;
    };
    let next = Mixed {
        live: m.live - 1,
        ..m
    };
    store.write(word_at, &Slot::Tombstone.encode());
    store.write(counts_at(&m), &[next.stored, next.live]);
    Some((next, target))
}

/// Writes `edge` into the hole at `at`, which [`hole`] found.
#[inline(never)]
pub(crate) fn fill<M: Memory>(
    m: Mixed,
    at: Position,
    edge: Slot,
    store: &mut PageStore<M>,
) -> Mixed {
    let word_at = locate(&m, at).unwrap_or_else(|| corrupt("a mixed bucket's hole"));
    let next = Mixed {
        live: m.live + 1,
        ..m
    };
    store.write(word_at, &edge.encode());
    store.write(counts_at(&m), &[next.stored, next.live]);
    next
}

/// The hole an insert of an edge to `target` may fill: the first of the key's after every
/// live edge of the key to `target` (see `rank::reusable_hole`).
#[inline(never)]
pub(crate) fn hole<M: Memory>(m: &Mixed, view: &Pages<'_, M>, target: NodeId) -> Option<Position> {
    if m.live == m.stored {
        return None;
    }
    let len = usize::from(m.stored) * WORD;
    let words: Vec<u32> = view.with_read(slots_at(m), len, |bytes| {
        bytes
            .as_chunks::<WORD>()
            .0
            .iter()
            .map(|&w| u32::from_le_bytes(w))
            .collect()
    });
    rank::reusable_hole(&words, Slot::Live(target).word())
        .map(|i| Position::new(u32::try_from(i).unwrap_or(u32::MAX)))
}

/// Appends an edge to `target` after every one of the key's positions: in place when the table
/// has the key and the extent has room, shifting the groups after it by a slot, else by
/// rewriting the extent, into a larger one when it is full (released after). Returns the next
/// view and the position.
#[inline(never)]
pub(crate) fn append<M: Memory>(
    m: Mixed,
    target: NodeId,
    store: &mut PageStore<M>,
) -> Result<(Mixed, Position), WriteError> {
    let slot = Slot::Live(target);
    let at = Position::new(u32::from(m.stored));
    let next = Mixed {
        stored: m.stored + 1,
        live: m.live + 1,
        ..m
    };
    let [_, n] = store.pages().read_array(m.extent.offset());
    let n = usize::from(n);
    let present = m.group.index < m.group.keys;
    if !present || n >= capacity(extent_len(m.extent), usize::from(m.group.keys)) {
        let extent = spliced(m, slot, store)?;
        return Ok((resolve(&store.pages(), extent, m.key()), at));
    }
    let end = usize::from(m.group.start) + usize::from(m.stored);
    let end_at = words_at(&m) + usize::from(m.stored) * WORD;
    store.with_read_mut(
        byte_offset(m.extent, end_at),
        (n - end) * WORD,
        |store, tail| {
            store.write(byte_offset(m.extent, end_at + WORD), tail);
        },
    );
    store.write(byte_offset(m.extent, end_at), &slot.encode());
    store.write(counts_at(&m), &[next.stored, next.live]);
    store.write(byte_offset(m.extent, 1), &[count(n + 1)]);
    Ok((next, at))
}

/// [`append`] where the extent's layout changes: the key joins the table, or the extent is full.
/// The bytes are spliced, the key's table entry and its new slot put in where they belong, and
/// written over the extent when they fit, else into a larger one (the old one released).
/// Returns where the bucket is.
fn spliced<M: Memory>(
    m: Mixed,
    slot: Slot,
    store: &mut PageStore<M>,
) -> Result<Extent, WriteError> {
    let len = extent_len(m.extent);
    let old = store.pages().read(m.extent.offset(), len);
    let bytes = Bytes(&old);
    let keys = bytes.keys();
    let table = old
        .get(HEAD..HEAD + keys * KEY_BYTES)
        .unwrap_or_else(|| corrupt("mixed bucket table"));
    let (table, _) = table.as_chunks::<KEY_BYTES>();
    // The key's index in the table, where it is or belongs, and where its slots end.
    let index = table
        .iter()
        .position(|&entry| key_of_entry(entry) >= m.key())
        .unwrap_or(keys);
    let present = table
        .get(index)
        .is_some_and(|&entry| key_of_entry(entry) == m.key());
    let end: usize = table
        .iter()
        .take(index + usize::from(present))
        .map(|&[.., stored, _]| usize::from(stored))
        .sum();
    let words = bytes.words();
    let mut out = Vec::with_capacity(len + KEY_BYTES + WORD);
    out.extend([count(keys + usize::from(!present)), count(words.len() + 1)]);
    for (i, &entry) in table.iter().enumerate() {
        if i == index && !present {
            out.extend(new_entry(m.key()));
        }
        if i == index && present {
            let [l0, l1, direction, stored, live] = entry;
            out.extend([
                l0,
                l1,
                direction,
                count(usize::from(stored) + 1),
                count(usize::from(live) + 1),
            ]);
        } else {
            out.extend(entry);
        }
    }
    if index == keys {
        out.extend(new_entry(m.key()));
    }
    let (before, after) = words.split_at(end.min(words.len()));
    out.extend(before.iter().flatten());
    out.extend(slot.encode());
    out.extend(after.iter().flatten());
    if out.len() <= len {
        store.write(m.extent.offset(), &out);
        return Ok(m.extent);
    }
    // Room for a slot more than it holds, as a new image's extent has.
    let class = ByteClass::for_bytes(u32::try_from(out.len() + WORD).unwrap_or(u32::MAX))
        .unwrap_or_else(|| corrupt("mixed bucket beyond a page"));
    let new = store.allocate(class)?;
    store.write(new.offset(), &out);
    store.release(m.extent);
    Ok(new)
}

/// The key a table entry names.
fn key_of_entry([l0, l1, direction, _, _]: [u8; KEY_BYTES]) -> LabelBucketKey {
    LabelBucketKey {
        label: EdgeLabel::new(u16::from_le_bytes([l0, l1])),
        direction: direction_of(direction),
    }
}

/// The table entry of a key joining with its first slot.
fn new_entry(key: LabelBucketKey) -> [u8; KEY_BYTES] {
    let [l0, l1] = key.label.get().to_le_bytes();
    [l0, l1, direction_code(key.direction), 1, 1]
}

/// The key's live edges packed to its first positions, in order, its tombstones dropped;
/// the other keys' slots stay as they are. `None` when no slot of any key is left: the
/// extent is released, and the node's mixed entry goes.
#[inline(never)]
pub(crate) fn packed<M: Memory>(
    m: Mixed,
    store: &mut PageStore<M>,
) -> Result<Option<Mixed>, WriteError> {
    let mut image = Image::read(&store.pages(), m.extent);
    image
        .slots
        .retain(|&(key, slot)| key != m.key() || slot != Slot::Tombstone);
    if image.is_empty() {
        store.release(m.extent);
        return Ok(None);
    }
    let extent = image.write_over(m.extent, store)?;
    Ok(Some(resolve(&store.pages(), extent, m.key())))
}

/// A mixed bucket decoded whole: its slots with their keys, each key's in order. Every change of
/// the table, growth, and moving keys in or out go through it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Image {
    slots: Vec<(LabelBucketKey, Slot)>,
}

impl Image {
    /// The image of a mixed bucket's bytes.
    pub(crate) fn decode(bytes: Bytes<'_>) -> Self {
        let mut slots = Vec::with_capacity(bytes.stored());
        let mut words = bytes.words().iter();
        for i in 0..bytes.keys() {
            let (key, stored, _) = bytes.entry(i);
            for &word in words.by_ref().take(usize::from(stored)) {
                slots.push((key, Slot::decode(word)));
            }
        }
        Self { slots }
    }

    /// The image of the mixed bucket in `extent`.
    pub(crate) fn read<M: Memory>(view: &Pages<'_, M>, extent: Extent) -> Self {
        with_bytes(view, extent, Self::decode)
    }

    /// Whether it holds no slots.
    pub(crate) fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Appends `slot` to `key`'s slots.
    pub(crate) fn push(&mut self, key: LabelBucketKey, slot: Slot) {
        self.slots.push((key, slot));
    }

    /// The distinct keys, in key order.
    pub(crate) fn keys(&self) -> Vec<LabelBucketKey> {
        let mut keys: Vec<LabelBucketKey> = self.slots.iter().map(|&(key, _)| key).collect();
        keys.sort_unstable();
        keys.dedup();
        keys
    }

    /// The key with the most slots in use (the first of them in key order on a tie).
    pub(crate) fn largest(&self) -> Option<LabelBucketKey> {
        let keys = self.keys();
        keys.iter()
            .map(|&key| (self.count(key), core::cmp::Reverse(key)))
            .max()
            .map(|(_, core::cmp::Reverse(key))| key)
    }

    /// `key`'s slots in use, tombstones included.
    pub(crate) fn count(&self, key: LabelBucketKey) -> usize {
        self.slots.iter().filter(|(k, _)| *k == key).count()
    }

    /// Takes `key`'s slots out, in order.
    pub(crate) fn take(&mut self, key: LabelBucketKey) -> Vec<Slot> {
        let taken = self
            .slots
            .iter()
            .filter(|(k, _)| *k == key)
            .map(|&(_, slot)| slot)
            .collect();
        self.slots.retain(|(k, _)| *k != key);
        taken
    }

    /// Bytes the image needs with room for `spare` more slots.
    fn bytes_for(&self, spare: usize) -> usize {
        HEAD + self.keys().len() * KEY_BYTES + (self.slots.len() + spare) * WORD
    }

    /// The class a new extent for the image takes: room for one more slot.
    pub(crate) fn class(&self) -> ByteClass {
        ByteClass::for_bytes(u32::try_from(self.bytes_for(1)).unwrap_or(u32::MAX))
            .unwrap_or_else(|| corrupt("mixed bucket beyond a page"))
    }

    /// The image laid out in `len` bytes.
    fn encode(&self, len: usize) -> Vec<u8> {
        let keys = self.keys();
        if self.slots.len() > capacity(len, keys.len()).min(MAX_SLOTS) {
            corrupt("mixed bucket overfilled");
        }
        let mut bytes = Vec::with_capacity(len);
        bytes.extend([count(keys.len()), count(self.slots.len())]);
        for &key in &keys {
            let [l0, l1] = key.label.get().to_le_bytes();
            let of_key = self.slots.iter().filter(|&&(k, _)| k == key);
            let live = of_key
                .clone()
                .filter(|(_, s)| *s != Slot::Tombstone)
                .count();
            let counts = [count(of_key.count()), count(live)];
            bytes.extend([l0, l1, direction_code(key.direction)]);
            bytes.extend(counts);
        }
        for &key in &keys {
            let of_key = self.slots.iter().filter(|&&(k, _)| k == key);
            bytes.extend(of_key.flat_map(|(_, slot)| slot.encode()));
        }
        bytes.resize(len, 0);
        bytes
    }

    /// Writes the image into a new extent of its [`Self::class`].
    pub(crate) fn write_new<M: Memory>(
        &self,
        store: &mut PageStore<M>,
    ) -> Result<Extent, WriteError> {
        let extent = store.allocate(self.class())?;
        store.write(extent.offset(), &self.encode(extent_len(extent)));
        Ok(extent)
    }

    /// Writes the image over `extent` when it fits there, else into a new extent, releasing
    /// `extent`. Returns where it is.
    pub(crate) fn write_over<M: Memory>(
        &self,
        extent: Extent,
        store: &mut PageStore<M>,
    ) -> Result<Extent, WriteError> {
        if self.bytes_for(0) <= extent_len(extent) {
            store.write(extent.offset(), &self.encode(extent_len(extent)));
            return Ok(extent);
        }
        let new = self.write_new(store)?;
        store.release(extent);
        Ok(new)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(label: u16, direction: Direction) -> LabelBucketKey {
        LabelBucketKey {
            label: EdgeLabel::new(label),
            direction,
        }
    }

    fn live(v: u32) -> Slot {
        Slot::Live(NodeId::new(v))
    }

    /// `m`'s key's slots `low..high` in `bytes`, as a scan reads them from [`slots_at`].
    fn words(bytes: &[u8], m: &Mixed, (low, high): (u32, u32)) -> Vec<Slot> {
        let (high, low) = (high.min(u32::from(m.stored)), low.min(u32::from(m.stored)));
        let at = words_at(m) + usize::try_from(low).unwrap() * WORD;
        let len = usize::try_from(high.saturating_sub(low)).unwrap() * WORD;
        bytes[at..at + len]
            .as_chunks::<WORD>()
            .0
            .iter()
            .map(|&w| Slot::decode(w))
            .collect()
    }

    #[test]
    fn images_round_trip_grouped_and_keep_each_keys_order() {
        let (a, b, c) = (
            key(7, Direction::Outgoing),
            key(7, Direction::Incoming),
            key(300, Direction::Undirected),
        );
        let mut image = Image::default();
        for (k, s) in [
            (c, live(4)),
            (a, live(1)),
            (b, live(2)),
            (a, Slot::Tombstone),
            (a, live(5)),
        ] {
            image.push(k, s);
        }
        let bytes = image.encode(64);
        let read = Bytes(&bytes);
        let decoded = Image::decode(read);
        for k in [a, b, c] {
            assert_eq!(decoded.clone().take(k), image.clone().take(k));
        }
        let extent = Extent::whole(crate::store::page_store::PageId::new(1));
        let views = read.views(extent);
        let counts: Vec<_> = views.iter().map(|v| (v.key(), v.stored, v.live)).collect();
        assert_eq!(counts, [(a, 3, 2), (b, 1, 1), (c, 1, 1)]);
        let view = read.view(extent, a);
        assert_eq!(words(&bytes, &view, (1, 3)), [Slot::Tombstone, live(5)]);
        let view = read.view(extent, c);
        assert_eq!(words(&bytes, &view, (0, 9)), [live(4)]);
        assert_eq!(views.get(2), Some(&view));
        assert_eq!(image.largest(), Some(a));
        assert_eq!(image.take(a), [live(1), Slot::Tombstone, live(5)]);
        assert_eq!(image.keys(), [b, c]);
    }

    #[test]
    fn views_count_their_keys_slots() {
        let (a, b) = (key(1, Direction::Outgoing), key(2, Direction::Outgoing));
        let mut image = Image::default();
        for (k, s) in [(a, live(1)), (b, live(2)), (a, Slot::Tombstone)] {
            image.push(k, s);
        }
        let bytes = image.encode(32);
        let extent = Extent::whole(crate::store::page_store::PageId::new(1));
        let view = Bytes(&bytes).view(extent, a);
        assert_eq!((view.stored, view.live), (2, 1));
        let none = Bytes(&bytes).view(extent, key(3, Direction::Incoming));
        assert_eq!((none.stored, none.live), (0, 0));
    }

    #[test]
    fn a_keys_words_are_one_run_among_others() {
        let (a, b) = (key(1, Direction::Outgoing), key(2, Direction::Incoming));
        let mut image = Image::default();
        for v in 0..40 {
            image.push(a, live(v));
            if v % 3 == 0 {
                image.push(b, live(100 + v));
            }
        }
        let bytes = image.encode(512);
        let read = Bytes(&bytes);
        let extent = Extent::whole(crate::store::page_store::PageId::new(1));
        let view = read.view(extent, a);
        for span in [(0, 40), (5, 37), (16, 32), (39, 40), (40, 40), (30, 90)] {
            let want: Vec<Slot> = (span.0..span.1.min(40)).map(live).collect();
            assert_eq!(words(&bytes, &view, span), want, "{span:?}");
        }
    }
}
