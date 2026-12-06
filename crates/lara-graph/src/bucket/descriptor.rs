//! A bucket's descriptor: where its edges live. The only place that knows its wire layouts.
//!
//! Positions count tombstones: a bucket's `stored` positions are `0..stored`, `live` of them hold
//! an edge. The three modes are exclusive, so they are one enum.
//!
//! A descriptor has two encodings. In a label bucket list entry it is **listed** (10 bytes): only a
//! tiny or run bucket's, since a paged bucket always has a header (see `stored`). In a header it is
//! **full** (14 bytes), which a paged bucket takes all of. Entries are most of a sparse graph's
//! memory once it has many labels, so they are the encoding kept short.
//!
//! In both, the kind is the top two bits of the last byte, where an extent's spare bits fall, and
//! every extent sits in the last six bytes. A slot is a node id's complement (`!index`), 0 for a
//! tombstone; all zeros is an empty tiny bucket.
//!
//! # Listed layouts
//!
//! ```text
//! ---------------------------------------- <- Tiny (kind 0)
//! Slot 0, 1                       ↕ 2 × 4 bytes
//! ----------------------------------------
//! Reserved                        ↕ 1 byte
//! ----------------------------------------
//! Reserved; bits 1-2 the entry's  ↕ 4 bits
//!   (see `LISTED_FREE_BITS`)
//! Slots in use (0 to 2)           ↕ 2 bits
//! Kind                            ↕ 2 bits
//! ---------------------------------------- <- Run (kind 1)
//! Stored positions                ↕ 11 bits
//! Live positions                  ↕ 11 bits
//! Value width beside the slots    ↕ 7 bits        (0 for none; at most 124, see `beside`)
//! Their value version, low bits   ↕ 3 bits        (see `crate::ValueVersion`)
//! ----------------------------------------
//! Extent, kind in its spare bits  ↕ 6 bytes       (bits 1-2 of its last byte the entry's)
//! ----------------------------------------
//! ```
//!
//! Kind 3 refers to a header instead (see `stored`); kind 2 is never listed.
//!
//! # Full layouts
//!
//! ```text
//! ---------------------------------------- <- Tiny (kind 0)
//! Slot 0, 1                       ↕ 2 × 4 bytes
//! ----------------------------------------
//! Reserved                        ↕ 5 bytes
//! ----------------------------------------
//! Reserved                        ↕ 4 bits
//! Slots in use (0 to 2)           ↕ 2 bits
//! Kind                            ↕ 2 bits
//! ---------------------------------------- <- Run (kind 1): slots at the front of one extent
//! Stored positions                ↕ 11 bits
//! Live positions                  ↕ 11 bits
//! Value width beside the slots    ↕ 13 bits       (0 for none)
//! Their value version, low bits   ↕ 3 bits
//! Reserved                        ↕ 26 bits
//! ----------------------------------------
//! Extent, kind in its spare bits  ↕ 6 bytes
//! ---------------------------------------- <- Paged (kind 2): 1024 slots per data page
//! Stored positions                ↕ 4 bytes
//! ----------------------------------------
//! Live positions                  ↕ 4 bytes
//! ----------------------------------------
//! Page index top extent, kind     ↕ 6 bytes
//! ----------------------------------------
//! ```

use crate::bucket::LabelBucketKey;
use crate::bucket::target_index::{BLOCK, INDEXED_FROM};
use crate::id::{Direction, EdgeLabel, NodeId, Position, Width};
use crate::store::corrupt::corrupt;
use crate::store::page_store::{ByteClass, EXTENT_BYTES, EXTENT_FREE_BITS, Extent, PAGE_BYTES};
use crate::store::units::ByteOffset;
use core::num::NonZeroU32;
#[cfg(verus_keep_ghost)]
use vstd::prelude::verus_spec;

/// Bytes per full descriptor, as a header holds it.
pub(crate) const DESCRIPTOR_BYTES: usize = 14;
/// Bytes per listed descriptor, as a label bucket list entry holds it.
pub(crate) const LISTED_BYTES: usize = 10;
/// Bits of a listed descriptor's last byte that every listed kind leaves free (a tiny one's
/// reserved bits, an extent's free bits): written zero, ignored when decoded. A list entry keeps
/// its key's direction there.
pub(crate) const LISTED_FREE_BITS: u8 = 0b0000_0110;
const _: () = assert!(LISTED_FREE_BITS & !EXTENT_FREE_BITS == 0 && LISTED_FREE_BITS < 1 << 4);
/// Slots stored inline in a tiny descriptor. Most of a sparse graph's buckets hold one or two
/// edges, so per-bucket descriptors dominate its memory: a bucket's third edge moves it to a run
/// once (about 3.5K instructions), while a third inline slot would widen every list entry by four
/// bytes.
pub(crate) const TINY_SLOTS: usize = 2;
/// Slots a tiny bucket holds when it is the only bucket of a node whose record holds its buckets
/// (`label_bucket_list::inline`): its slots then take the room of two listed descriptors. The
/// record has room for five, but a tiny bucket of more than three no longer fits the 16 bytes of
/// a run's descriptor: four made every [`Descriptor`] find its kind through a niche, and the IC's
/// reads cost 2-15 % more instructions (`canbench`), compact graphs' too.
pub(crate) const PACKED_SLOTS: usize = 3;
/// Bytes of a packed tiny bucket's slots.
pub(crate) const PACKED_BYTES: usize = PACKED_SLOTS * 4;
/// Slots in a page, and in the largest run.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) const PAGE_SLOTS: u32 = 1024;
/// Bytes per slot.
pub(crate) const SLOT_BYTES: u32 = 4;
/// The fewest slots a page-sized run with values beside them must hold: a label whose values are
/// wider keeps them in a value plane instead.
const MIN_BESIDE_CAPACITY: u32 = 32;

/// Whether a small bucket of a label of `width` keeps its values beside its slots.
pub(crate) fn beside(width: Width) -> bool {
    max_beside(width) >= MIN_BESIDE_CAPACITY
}

/// The most slots a run with values of `width` beside them holds: those of a page.
pub(crate) fn max_beside(width: Width) -> u32 {
    PAGE_BYTES / (SLOT_BYTES + u32::from(width.get()))
}

/// A stored slot: an edge, or the tombstone of a removed one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Slot {
    Live(NodeId),
    Tombstone,
}

/// The stored value of a tombstone: zero, the complement of no node's index (an edge stores its
/// target's complement), so a slot decodes with one comparison and zeroed bytes read as holes.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) const TOMBSTONE: u32 = 0;

impl Slot {
    pub(crate) fn encode(self) -> [u8; 4] {
        self.word().to_le_bytes()
    }

    /// The stored word: [`TOMBSTONE`], or the target's complement.
    pub(crate) fn word(self) -> u32 {
        match self {
            Self::Live(v) => v.complement().get(),
            Self::Tombstone => TOMBSTONE,
        }
    }

    pub(crate) fn decode(bytes: [u8; 4]) -> Self {
        match NonZeroU32::new(u32::from_le_bytes(bytes)) {
            Some(complement) => Self::Live(NodeId::from_complement(complement)),
            None => Self::Tombstone,
        }
    }

    /// Decodes consecutive slots.
    pub(crate) fn decode_all(bytes: &[u8]) -> impl Iterator<Item = Self> + '_ {
        bytes.as_chunks::<4>().0.iter().map(|&w| Self::decode(w))
    }
}

/// Where a bucket's edges live.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Descriptor {
    /// Up to [`TINY_SLOTS`] slots inside the descriptor.
    Tiny(Tiny),
    /// Slots at the front of one extent of up to one page.
    Run(Run),
    /// More than one page of slots: full pages listed by an index (see `paged`).
    Paged(Paged),
    /// One key's slots among other keys' in a node's mixed bucket (see `mixed`).
    Mixed(Mixed),
}

/// Up to [`PACKED_SLOTS`] slots held where the bucket is listed: as many as its [`Room`] has.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Tiny {
    len: u8,
    room: Room,
    slots: [Slot; PACKED_SLOTS],
}

/// Where a tiny bucket is held, which bounds its slots: a listed descriptor's two, or
/// [`PACKED_SLOTS`] in a node record when it is the node's only bucket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Room {
    Listed,
    Packed,
}

impl Room {
    /// The slots it holds.
    pub(crate) const fn slots(self) -> usize {
        match self {
            Self::Listed => TINY_SLOTS,
            Self::Packed => PACKED_SLOTS,
        }
    }
}

/// Buckets compare by their slots, wherever they are held. All of them, as fixed arrays: a
/// slice of the slots in use, of a symbolic length, kept Kani's round trip proofs from
/// finishing.
impl PartialEq for Tiny {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.slots == other.slots
    }
}

impl Eq for Tiny {}

/// Slots at the front of one extent, and when `values` is set, a value of its width per slot
/// after them: positions `0..capacity` are slots, then `capacity` cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Run {
    pub(crate) extent: Extent,
    pub(crate) stored: u16,
    pub(crate) live: u16,
    pub(crate) values: Option<Beside>,
}

/// Values beside a run's slots: their width, and the low three bits of the value version they
/// were written in (the descriptor has room for no more; see `crate::ValueVersion`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Beside {
    pub(crate) width: Width,
    pub(crate) version: u8,
}

impl Beside {
    /// Values of `width` in `version`, keeping its low bits.
    pub(crate) const fn new(width: Width, version: crate::id::ValueVersion) -> Self {
        Self {
            width,
            version: version.low_bits(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct Paged {
    /// The top level of the page index.
    pub(crate) index: Extent,
    pub(crate) stored: u32,
    pub(crate) live: u32,
}

/// One key's view of a mixed bucket (see `bucket::mixed`): the extent, the key, and the key's slots in use
/// (tombstones included) and live edges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Mixed {
    pub(crate) extent: Extent,
    /// The key, kept as its label and direction: a [`LabelBucketKey`]'s padding would make the
    /// view, and so every descriptor, larger.
    pub(crate) label: EdgeLabel,
    pub(crate) direction: Direction,
    pub(crate) stored: u8,
    pub(crate) live: u8,
    /// Where the key's slots were when the view was read: a view lasts one operation, since an
    /// append to another key can move them.
    pub(crate) group: Group,
}

impl Mixed {
    /// The key whose view it is.
    pub(crate) const fn key(&self) -> LabelBucketKey {
        LabelBucketKey {
            label: self.label,
            direction: self.direction,
        }
    }
}

/// Where a key's slots are in a mixed bucket: its table entry, the slots of the groups before
/// it, and the keys in the table, which the slots follow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Group {
    pub(crate) index: u8,
    pub(crate) start: u8,
    pub(crate) keys: u8,
}

impl Run {
    /// Slots the run's extent holds.
    pub(crate) fn capacity(&self) -> u32 {
        self.extent.len() / slot_and_cell(self.width())
    }

    /// The width of the values beside the slots, if any.
    pub(crate) fn width(&self) -> Option<Width> {
        self.values.map(|beside| beside.width)
    }

    /// Where the cells beside the slots start.
    pub(crate) fn cells_offset(&self) -> ByteOffset {
        ByteOffset::new(self.extent.offset().get() + u64::from(self.capacity() * SLOT_BYTES))
    }

    /// Whether the run can grow into a larger class.
    pub(crate) fn can_grow(&self) -> bool {
        self.extent.class() != ByteClass::PAGE
    }
}

/// Bytes a position takes in a run: its slot, and its cell when values sit beside the slots.
fn slot_and_cell(values: Option<Width>) -> u32 {
    SLOT_BYTES + values.map_or(0, |w| u32::from(w.get()))
}

/// The class of a run of `slots` slots, with values of `values` beside them if set.
pub(crate) fn run_class(slots: u32, values: Option<Width>) -> ByteClass {
    ByteClass::for_bytes(slots * slot_and_cell(values))
        .unwrap_or_else(|| corrupt("run beyond a page"))
}

impl Tiny {
    pub(crate) const EMPTY: Self = Self {
        len: 0,
        room: Room::Listed,
        slots: [Slot::Tombstone; PACKED_SLOTS],
    };

    pub(crate) fn slots(&self) -> &[Slot] {
        self.slots.get(..usize::from(self.len)).unwrap_or(&[])
    }

    pub(crate) fn is_full(&self) -> bool {
        usize::from(self.len) >= self.room.slots()
    }

    /// The bucket held in `room`. The caller checks that its slots fit.
    pub(crate) const fn in_room(self, room: Room) -> Self {
        Self { room, ..self }
    }

    /// Whether a listed descriptor holds the bucket's slots.
    pub(crate) fn listable(&self) -> bool {
        usize::from(self.len) <= TINY_SLOTS
    }

    /// The first two slots, as a listed or full descriptor holds them; corrupt past them.
    fn listed_words(&self) -> [[u8; 4]; TINY_SLOTS] {
        if !self.listable() {
            corrupt("a packed tiny bucket outside its record");
        }
        let [s0, s1, ..] = self.slots;
        [s0.encode(), s1.encode()]
    }

    /// The slots as a record holds a packed bucket: every slot, zeros past the count.
    pub(crate) fn encode_packed(&self) -> [u8; PACKED_BYTES] {
        let mut bytes = [0; PACKED_BYTES];
        for (to, slot) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(self.slots()) {
            *to = slot.encode();
        }
        bytes
    }

    /// The packed bucket of `len` (at most [`PACKED_SLOTS`]) slots in `bytes`.
    pub(crate) fn decode_packed(len: u8, bytes: &[u8; PACKED_BYTES]) -> Self {
        let mut slots = [Slot::Tombstone; PACKED_SLOTS];
        for (to, &word) in slots.iter_mut().zip(bytes.as_chunks::<4>().0) {
            *to = Slot::decode(word);
        }
        Self {
            len: len.min(u8::try_from(PACKED_SLOTS).unwrap_or(u8::MAX)),
            room: Room::Packed,
            slots,
        }
    }

    /// Positions in use, tombstones included.
    pub(crate) const fn len(&self) -> u8 {
        self.len
    }

    /// Appends a slot. The caller checks [`Self::is_full`] first.
    pub(crate) fn push(mut self, slot: Slot) -> Self {
        match self.slots.get_mut(usize::from(self.len)) {
            Some(dst) => *dst = slot,
            None => corrupt("tiny bucket overfilled"),
        }
        self.len += 1;
        self
    }

    /// Replaces the stored slot at `at`.
    pub(crate) fn set(mut self, at: usize, slot: Slot) -> Self {
        match self
            .slots
            .get_mut(at)
            .filter(|_| at < usize::from(self.len))
        {
            Some(dst) => *dst = slot,
            None => corrupt("tiny slot out of range"),
        }
        self
    }
}

pub(crate) const KIND_TINY: u8 = 0;
const KIND_RUN: u8 = 1;
const KIND_PAGED: u8 = 2;
/// A list entry's reference to a mixed bucket (see `mixed`): listed only, where no paged
/// bucket's kind is.
pub(crate) const KIND_MIXED: u8 = KIND_PAGED;
/// A list entry's reference to a header (`stored`): never a descriptor's kind.
pub(crate) const KIND_HEADER: u8 = 3;
/// A list entry's kinds below [`KIND_MIXED`] are those of a descriptor it holds itself, which
/// `Stored::decode` tests first.
const _: () = assert!(KIND_TINY < KIND_MIXED && KIND_RUN < KIND_MIXED && KIND_MIXED < KIND_HEADER);
/// Where a descriptor's kind sits: the top two bits of its last byte.
pub(crate) const KIND_SHIFT: u32 = 6;
/// Bits of a run's stored and live counts (at most a page of slots, 1024) and of its width.
const RUN_COUNT_BITS: u32 = 11;
const RUN_WIDTH_BITS: u32 = 13;
/// Bits of a listed run's width: values sit beside slots only up to 124 bytes wide.
const LISTED_WIDTH_BITS: u32 = 7;
/// Bits of a run's beside values' version, after its width.
const RUN_VERSION_BITS: u32 = 3;
const _: () = assert!(PAGE_SLOTS < 1 << RUN_COUNT_BITS);
const _: () = assert!(4096 < 1 << RUN_WIDTH_BITS);
const _: () = assert!(
    PAGE_BYTES / (SLOT_BYTES + (1 << LISTED_WIDTH_BITS)) < MIN_BESIDE_CAPACITY
        && 2 * RUN_COUNT_BITS + LISTED_WIDTH_BITS + RUN_VERSION_BITS <= 32
        && 2 * RUN_COUNT_BITS + RUN_WIDTH_BITS + RUN_VERSION_BITS <= 40
);

/// The kind of a listed descriptor or list entry.
pub(crate) const fn listed_kind(bytes: &[u8; LISTED_BYTES]) -> u8 {
    bytes[LISTED_BYTES - 1] >> KIND_SHIFT
}

impl Tiny {
    /// A listed or full descriptor's tiny bucket: its last byte and its two slots.
    #[inline]
    fn listed(last: u8, s0: [u8; 4], s1: [u8; 4]) -> Self {
        let mut slots = [Slot::Tombstone; PACKED_SLOTS];
        let [a, b, ..] = &mut slots;
        (*a, *b) = (Slot::decode(s0), Slot::decode(s1));
        Self {
            len: tiny_len(last),
            room: Room::Listed,
            slots,
        }
    }
}

/// Slots in use of a tiny descriptor's last byte: a count past [`TINY_SLOTS`] is no
/// descriptor's, and clamps.
fn tiny_len(last: u8) -> u8 {
    ((last >> 4) & 0b11).min(2)
}

/// A run's counts, width and version, packed as the layouts show (with a width field of
/// `width_bits`).
fn run_counts(run: &Run, width_bits: u32) -> u64 {
    let (width, version) = run
        .values
        .map_or((0, 0), |b| (b.width.get(), b.version & 0b111));
    u64::from(run.stored)
        | (u64::from(run.live) << RUN_COUNT_BITS)
        | (u64::from(width) << (2 * RUN_COUNT_BITS))
        | (u64::from(version) << (2 * RUN_COUNT_BITS + width_bits))
}

/// The run of packed `counts` (with a width field of `width_bits`) over `extent`.
fn run_of(counts: u64, width_bits: u32, extent: Extent) -> Run {
    let field = |shift: u32, width: u32| (counts >> shift) & ((1 << width) - 1);
    let width = Width::stored(u16::try_from(field(2 * RUN_COUNT_BITS, width_bits)).unwrap_or(0));
    let version = u8::try_from(field(2 * RUN_COUNT_BITS + width_bits, RUN_VERSION_BITS));
    Run {
        stored: u16::try_from(field(0, RUN_COUNT_BITS)).unwrap_or(0),
        live: u16::try_from(field(RUN_COUNT_BITS, RUN_COUNT_BITS)).unwrap_or(0),
        extent,
        values: width.map(|width| Beside {
            width,
            version: version.unwrap_or(0),
        }),
    }
}

/// The end of the positions the index of a paged bucket of `stored` positions covers, if it has
/// one.
pub(crate) fn indexed_end(stored: u32) -> Option<u32> {
    (stored >= INDEXED_FROM).then_some(stored / BLOCK * BLOCK)
}

impl Descriptor {
    pub(crate) const EMPTY: Self = Self::Tiny(Tiny::EMPTY);

    /// The end of the positions a bucket's index covers, its complete blocks; `None` for a bucket
    /// too small to have an index.
    pub(crate) fn indexed_end(&self) -> Option<u32> {
        // The complete blocks reach the threshold with the stored count: it is a whole block.
        self.blocks_end().filter(|&end| end >= INDEXED_FROM)
    }

    /// The end of a paged bucket's complete blocks, which an index built for lookups covers below
    /// the threshold too; `None` for a bucket that is not paged.
    pub(crate) fn blocks_end(&self) -> Option<u32> {
        match self {
            Self::Paged(_) => Some(self.stored() / BLOCK * BLOCK),
            Self::Tiny(_) | Self::Run(_) | Self::Mixed(_) => None,
        }
    }

    /// Positions in use, tombstones included.
    pub(crate) fn stored(&self) -> u32 {
        match self {
            Self::Tiny(tiny) => u32::from(tiny.len),
            Self::Run(run) => u32::from(run.stored),
            Self::Paged(paged) => paged.stored,
            Self::Mixed(mixed) => u32::from(mixed.stored),
        }
    }

    /// Live edges.
    pub(crate) fn live(&self) -> u32 {
        match self {
            Self::Tiny(tiny) => {
                let live = tiny
                    .slots()
                    .iter()
                    .filter(|s| matches!(s, Slot::Live(_)))
                    .count();
                u32::try_from(live).unwrap_or_else(|_| corrupt("tiny live count"))
            }
            Self::Run(run) => u32::from(run.live),
            Self::Paged(paged) => paged.live,
            Self::Mixed(mixed) => u32::from(mixed.live),
        }
    }

    /// As the module's layout diagrams show.
    pub(crate) fn encode(&self) -> [u8; DESCRIPTOR_BYTES] {
        match self {
            Self::Tiny(tiny) => {
                let [[s0, s1, s2, s3], [s4, s5, s6, s7]] = tiny.listed_words();
                let last = (tiny.len << 4) | (KIND_TINY << KIND_SHIFT);
                [s0, s1, s2, s3, s4, s5, s6, s7, 0, 0, 0, 0, 0, last]
            }
            Self::Run(run) => {
                let [c0, c1, c2, c3, c4, ..] = run_counts(run, RUN_WIDTH_BITS).to_le_bytes();
                let [e0, e1, e2, e3, e4, e5] = run.extent.encode();
                [
                    c0,
                    c1,
                    c2,
                    c3,
                    c4,
                    0,
                    0,
                    0,
                    e0,
                    e1,
                    e2,
                    e3,
                    e4,
                    e5 | (KIND_RUN << KIND_SHIFT),
                ]
            }
            Self::Paged(paged) => {
                let [s0, s1, s2, s3] = paged.stored.to_le_bytes();
                let [l0, l1, l2, l3] = paged.live.to_le_bytes();
                let [e0, e1, e2, e3, e4, e5] = paged.index.encode();
                [
                    s0,
                    s1,
                    s2,
                    s3,
                    l0,
                    l1,
                    l2,
                    l3,
                    e0,
                    e1,
                    e2,
                    e3,
                    e4,
                    e5 | (KIND_PAGED << KIND_SHIFT),
                ]
            }
            Self::Mixed(_) => corrupt("a mixed bucket's key in a header"),
        }
    }

    /// Shifts and masks only, as every bucket lookup goes through here.
    pub(crate) fn decode(bytes: [u8; DESCRIPTOR_BYTES]) -> Self {
        let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13] = bytes;
        match b13 >> KIND_SHIFT {
            KIND_TINY => Self::Tiny(Tiny::listed(b13, [b0, b1, b2, b3], [b4, b5, b6, b7])),
            KIND_RUN => Self::Run(run_of(
                u64::from_le_bytes([b0, b1, b2, b3, b4, 0, 0, 0]),
                RUN_WIDTH_BITS,
                Extent::decode([b8, b9, b10, b11, b12, b13]),
            )),
            KIND_PAGED => Self::Paged(Paged {
                stored: u32::from_le_bytes([b0, b1, b2, b3]),
                live: u32::from_le_bytes([b4, b5, b6, b7]),
                index: Extent::decode([b8, b9, b10, b11, b12, b13]),
            }),
            _ => corrupt("a header reference where a descriptor belongs"),
        }
    }

    /// As the module's Listed layouts show. A paged bucket is never listed: its header holds it.
    pub(crate) fn encode_listed(&self) -> [u8; LISTED_BYTES] {
        match self {
            Self::Tiny(tiny) => {
                let [[s0, s1, s2, s3], [s4, s5, s6, s7]] = tiny.listed_words();
                [
                    s0,
                    s1,
                    s2,
                    s3,
                    s4,
                    s5,
                    s6,
                    s7,
                    0,
                    (tiny.len << 4) | (KIND_TINY << KIND_SHIFT),
                ]
            }
            Self::Run(run) => {
                let [c0, c1, c2, c3, ..] = run_counts(run, LISTED_WIDTH_BITS).to_le_bytes();
                let [e0, e1, e2, e3, e4, e5] = run.extent.encode();
                [
                    c0,
                    c1,
                    c2,
                    c3,
                    e0,
                    e1,
                    e2,
                    e3,
                    e4,
                    e5 | (KIND_RUN << KIND_SHIFT),
                ]
            }
            Self::Paged(_) => corrupt("a paged bucket listed without its header"),
            Self::Mixed(mixed) => {
                let [e0, e1, e2, e3, e4, e5] = mixed.extent.encode();
                [
                    0,
                    0,
                    0,
                    0,
                    e0,
                    e1,
                    e2,
                    e3,
                    e4,
                    e5 | (KIND_MIXED << KIND_SHIFT),
                ]
            }
        }
    }

    /// Shifts and masks only, as every bucket lookup goes through here.
    pub(crate) fn decode_listed(bytes: [u8; LISTED_BYTES]) -> Self {
        let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = bytes;
        match b9 >> KIND_SHIFT {
            KIND_TINY => Self::Tiny(Tiny::listed(b9, [b0, b1, b2, b3], [b4, b5, b6, b7])),
            KIND_RUN => Self::Run(run_of(
                u64::from(u32::from_le_bytes([b0, b1, b2, b3])),
                LISTED_WIDTH_BITS,
                Extent::decode([b4, b5, b6, b7, b8, b9]),
            )),
            _ => corrupt("a listed descriptor of a paged bucket or a header"),
        }
    }
}

const _: () = assert!(4 + 4 + EXTENT_BYTES == DESCRIPTOR_BYTES);
// Every bucket read copies and matches descriptors: a tiny bucket stays within a run's size.
const _: () = assert!(size_of::<Tiny>() <= size_of::<Run>() && size_of::<Descriptor>() == 20);
const _: () = assert!(size_of::<Mixed>() <= 16);

// Appending an edge to a listed descriptor's bucket by the descriptor's bytes alone: the cheap
// case of an insert, where nothing is allocated and no hole is looked for. Decoding a listed
// descriptor, building the bucket and encoding it again cost an append about a third of its
// instructions (`add_edge`, callgrind). The bytes this changes are the ones the layouts above
// name: a tiny bucket's slot and count, a run's two counts.

/// An append to the bucket a listed descriptor names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ListedAppend {
    /// The listed descriptor after it; the bits it leaves to its entry kept as they were.
    pub(crate) listed: [u8; LISTED_BYTES],
    /// The new edge's position.
    pub(crate) position: Position,
}

// Moved whole through an insert's places: small enough to copy inline on wasm.
const _: () = assert!(size_of::<ListedAppend>() <= 16);

impl ListedAppend {
    /// Where the new slot goes in the page store: a run's position in its extent; none for a
    /// tiny bucket, whose descriptor holds it.
    #[inline]
    pub(crate) fn slot(&self) -> Option<ByteOffset> {
        let [.., e0, e1, e2, e3, e4, e5] = self.listed;
        (e5 >> KIND_SHIFT == KIND_RUN).then(|| {
            let first = Extent::decode([e0, e1, e2, e3, e4, e5]).offset().get();
            ByteOffset::new(first + u64::from(self.position.index() * SLOT_BYTES))
        })
    }
}

/// Where a tiny descriptor's count of slots in use sits in its last byte.
const TINY_LEN_SHIFT: u32 = 4;
/// One more of a run's stored and of its live positions, as its packed counts add them.
const ONE_MORE: u32 = 1 | (1 << RUN_COUNT_BITS);
const COUNT_MASK: u32 = (1 << RUN_COUNT_BITS) - 1;
const WIDTH_MASK: u32 = (1 << LISTED_WIDTH_BITS) - 1;
// A tiny descriptor's slots: bytes 0..4 and 4..8, as the append writes them.
const _: () = assert!(TINY_SLOTS == 2 && SLOT_BYTES == 4);

/// Appends an edge to `target` at the end of the bucket `listed` names, when that needs neither
/// memory nor a hole search: a tiny bucket with a free slot, or a run without values with room,
/// neither holding a tombstone (which an insert may reuse). `None` otherwise: the general path
/// decides.
#[inline]
pub(crate) fn append_listed(listed: [u8; LISTED_BYTES], target: NodeId) -> Option<ListedAppend> {
    let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = listed;
    let [s0, s1, s2, s3] = Slot::Live(target).encode();
    match b9 >> KIND_SHIFT {
        KIND_TINY => {
            let one = 1 << TINY_LEN_SHIFT;
            let (listed, at) = match (b9 >> TINY_LEN_SHIFT) & 0b11 {
                0 => ([s0, s1, s2, s3, b4, b5, b6, b7, b8, b9 + one], 0),
                1 if u32::from_le_bytes([b0, b1, b2, b3]) != TOMBSTONE => {
                    ([b0, b1, b2, b3, s0, s1, s2, s3, b8, b9 + one], 1)
                }
                _ => return None,
            };
            Some(ListedAppend {
                listed,
                position: Position::new(at),
            })
        }
        KIND_RUN => {
            let counts = u32::from_le_bytes([b0, b1, b2, b3]);
            let stored = counts & COUNT_MASK;
            let live = (counts >> RUN_COUNT_BITS) & COUNT_MASK;
            let width = (counts >> (2 * RUN_COUNT_BITS)) & WIDTH_MASK;
            let extent = Extent::decode([b4, b5, b6, b7, b8, b9]);
            if width != 0 || stored != live || stored * SLOT_BYTES >= extent.len() {
                return None;
            }
            let [c0, c1, c2, c3] = (counts + ONE_MORE).to_le_bytes();
            Some(ListedAppend {
                listed: [c0, c1, c2, c3, b4, b5, b6, b7, b8, b9],
                position: Position::new(stored),
            })
        }
        _ => None,
    }
}

/// An append that moves the bucket a listed descriptor names to a larger extent: a full tiny
/// bucket becoming a run, or a full run below a page growing a class. Neither holds a
/// tombstone, nor the run values. The move itself is the page store's (`slots::grow_listed`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ListedGrowth {
    /// The listed descriptor before it.
    from: [u8; LISTED_BYTES],
    /// The class of the extent the bucket moves to.
    class: ByteClass,
    /// Slots the bucket holds before it.
    stored: u16,
}

// Moved whole through an insert's places, as `ListedAppend` is.
const _: () = assert!(size_of::<ListedGrowth>() <= 16);

/// Where a moving bucket's slots are before the move.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Moving {
    /// A tiny bucket's two slots, from its descriptor.
    Tiny([u8; TINY_SLOTS * 4]),
    /// A run's extent, which the move releases.
    Run(Extent),
}

impl ListedGrowth {
    /// The class of the extent the bucket moves to.
    pub(crate) const fn class(&self) -> ByteClass {
        self.class
    }

    /// Where the bucket's slots are before the move.
    #[inline]
    pub(crate) fn moving(&self) -> Moving {
        let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = self.from;
        if b9 >> KIND_SHIFT == KIND_TINY {
            Moving::Tiny([b0, b1, b2, b3, b4, b5, b6, b7])
        } else {
            Moving::Run(Extent::decode([b4, b5, b6, b7, b8, b9]))
        }
    }

    /// The new edge's position: after every slot the bucket holds.
    #[inline]
    pub(crate) fn position(&self) -> Position {
        Position::new(u32::from(self.stored))
    }

    /// The listed descriptor after the move to `extent`, with the new edge; the bits it leaves to
    /// its entry kept as they were.
    #[inline]
    pub(crate) fn listed(&self, extent: Extent) -> [u8; LISTED_BYTES] {
        let stored = u32::from(self.stored) + 1;
        let [c0, c1, c2, c3] = (stored | (stored << RUN_COUNT_BITS)).to_le_bytes();
        let [e0, e1, e2, e3, e4, e5] = extent.encode();
        let kept = self.from[LISTED_BYTES - 1] & LISTED_FREE_BITS;
        [
            c0,
            c1,
            c2,
            c3,
            e0,
            e1,
            e2,
            e3,
            e4,
            e5 | (KIND_RUN << KIND_SHIFT) | kept,
        ]
    }
}

/// The move an append to the bucket `listed` names takes, when the bucket is full and the
/// append needs a larger extent and no hole search: a tiny bucket of two edges, or a run
/// without values or tombstones that fills an extent below a page. `None` otherwise.
#[inline]
pub(crate) fn grow_listed(listed: [u8; LISTED_BYTES]) -> Option<ListedGrowth> {
    let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = listed;
    let stored = match b9 >> KIND_SHIFT {
        KIND_TINY => {
            let full = usize::from(tiny_len(b9)) == TINY_SLOTS
                && u32::from_le_bytes([b0, b1, b2, b3]) != TOMBSTONE
                && u32::from_le_bytes([b4, b5, b6, b7]) != TOMBSTONE;
            full.then_some(2)?
        }
        KIND_RUN => {
            let counts = u32::from_le_bytes([b0, b1, b2, b3]);
            let stored = counts & COUNT_MASK;
            let live = (counts >> RUN_COUNT_BITS) & COUNT_MASK;
            let width = (counts >> (2 * RUN_COUNT_BITS)) & WIDTH_MASK;
            let extent = Extent::decode([b4, b5, b6, b7, b8, b9]);
            // A run that fills a page has no class to grow to.
            let full = width == 0 && stored == live && stored * SLOT_BYTES >= extent.len();
            full.then_some(stored)?
        }
        _ => return None,
    };
    Some(ListedGrowth {
        from: listed,
        class: ByteClass::for_bytes((stored + 1) * SLOT_BYTES)?,
        stored: u16::try_from(stored).ok()?,
    })
}

/// Whether the general append moves the bucket `d` to a larger extent with no hole to fill and
/// no values to move: a full tiny bucket, or a full run below a page (whose counts a page holds:
/// past that, the general append finds the run corrupt). What [`grow_listed`] is checked against.
#[cfg(any(test, kani))]
fn grows(d: Descriptor) -> bool {
    let plain = d.live() == d.stored();
    match d {
        Descriptor::Tiny(tiny) => plain && tiny.is_full(),
        Descriptor::Run(run) => {
            let next = ByteClass::for_bytes((u32::from(run.stored) + 1) * SLOT_BYTES);
            let full = u32::from(run.stored) >= run.capacity() && run.can_grow();
            plain && run.values.is_none() && full && next.is_some()
        }
        Descriptor::Paged(_) | Descriptor::Mixed(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::page_store::{ByteClass, PageId};

    #[test]
    fn descriptors_round_trip() {
        let extent = Extent::new(PageId::new(9), 3, ByteClass::for_bytes(64).unwrap());
        let tiny = Tiny::EMPTY
            .push(Slot::Live(NodeId::new(7)))
            .push(Slot::Tombstone);
        for d in [
            Descriptor::EMPTY,
            Descriptor::Tiny(tiny),
            Descriptor::Run(Run {
                extent,
                stored: 9,
                live: 4,
                values: None,
            }),
            Descriptor::Run(Run {
                extent,
                stored: 3,
                live: 2,
                values: Width::new(8).map(|width| Beside { width, version: 5 }),
            }),
            Descriptor::Paged(Paged {
                index: extent,
                stored: 5000,
                live: 4321,
            }),
        ] {
            assert_eq!(Descriptor::decode(d.encode()), d);
            if !matches!(d, Descriptor::Paged(_)) {
                assert_eq!(Descriptor::decode_listed(d.encode_listed()), d);
            }
        }
        assert_eq!(Descriptor::Tiny(tiny).live(), 1);
    }

    /// Every field round-trips at its largest value, and the kind bits never disturb the extent.
    #[test]
    fn descriptors_round_trip_at_their_limits() {
        let last = PageId::new(crate::store::page_store::MAX_PAGES - 1);
        let extent = Extent::new(last, 127, ByteClass::SMALLEST);
        let full = Tiny::EMPTY
            .push(Slot::Live(NodeId::new(u32::MAX - 1)))
            .push(Slot::Live(NodeId::new(0)));
        for d in [
            Descriptor::Tiny(full),
            Descriptor::Run(Run {
                extent,
                stored: 1024,
                live: 1024,
                values: Width::new(Width::MAX).map(|width| Beside { width, version: 7 }),
            }),
            Descriptor::Paged(Paged {
                index: Extent::whole(last),
                stored: u32::MAX,
                live: u32::MAX,
            }),
        ] {
            assert_eq!(Descriptor::decode(d.encode()), d);
        }
        let widest = Descriptor::Run(Run {
            extent,
            stored: 1024,
            live: 1024,
            values: Width::new(124).map(|width| Beside { width, version: 7 }),
        });
        for d in [Descriptor::Tiny(full), widest] {
            assert_eq!(Descriptor::decode_listed(d.encode_listed()), d);
        }
    }

    /// Listed descriptor bytes drawn from two random words: a run's counts drawn small, mostly
    /// equal and mostly without values, so that appends are often admitted and the refusals sit
    /// at their edges; the rest raw tiny or run bytes.
    fn drawn_listed(
        [w0, w1, w2, w3, w4, w5, w6, w7]: [u8; 8],
        [w8, w9, pick]: [u8; 3],
    ) -> [u8; LISTED_BYTES] {
        if pick & 1 == 0 {
            let kind = if pick & 2 == 0 { 0x3f } else { 0x7f };
            return [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9 & kind];
        }
        let stored = u32::from(w4 % 40);
        let live = if pick & 2 == 0 {
            stored
        } else {
            u32::from(w5 % 40)
        };
        let width = if pick & 4 == 0 {
            0
        } else {
            u32::from(w6 & 0x7f)
        };
        let counts = stored | live << RUN_COUNT_BITS | width << (2 * RUN_COUNT_BITS);
        let [c0, c1, c2, c3] = (counts | u32::from(w7) << 29).to_le_bytes();
        let last = (w9 & 0x3f) | 1 << KIND_SHIFT;
        [c0, c1, c2, c3, w4, w5, w6, w7, w8, last]
    }

    /// Checks [`append_listed`] on `bytes` against the general append; the kind it took, if any.
    fn check_append(bytes: [u8; LISTED_BYTES], target: NodeId) -> Option<u8> {
        let before = Descriptor::decode_listed(bytes);
        let append = append_listed(bytes, target)?;
        let free = |b: [u8; LISTED_BYTES]| b[LISTED_BYTES - 1] & LISTED_FREE_BITS;
        assert_eq!(free(append.listed), free(bytes));
        assert_eq!(append.position.index(), before.stored());
        let after = Descriptor::decode_listed(append.listed);
        match before {
            Descriptor::Tiny(tiny) => {
                assert_eq!(after, Descriptor::Tiny(tiny.push(Slot::Live(target))));
                assert_eq!(append.slot(), None);
            }
            Descriptor::Run(run) => {
                let grown = Run {
                    stored: run.stored + 1,
                    live: run.live + 1,
                    ..run
                };
                assert_eq!(after, Descriptor::Run(grown));
                let at = run.extent.offset().get() + u64::from(run.stored) * 4;
                assert_eq!(append.slot(), Some(ByteOffset::new(at)));
            }
            Descriptor::Paged(_) | Descriptor::Mixed(_) => panic!("a listed paged or mixed bucket"),
        }
        Some(bytes[LISTED_BYTES - 1] >> KIND_SHIFT)
    }

    /// Checks [`grow_listed`] on `bytes` against the general append; the kind it took, if any.
    fn check_growth(bytes: [u8; LISTED_BYTES], page: u32) -> Option<u8> {
        let before = Descriptor::decode_listed(bytes);
        let Some(growth) = grow_listed(bytes) else {
            assert!(!grows(before));
            return None;
        };
        assert!(grows(before));
        let stored = before.stored();
        assert_eq!(growth.position().index(), stored);
        assert_eq!(growth.class(), run_class(stored + 1, None));
        let extent = Extent::new(PageId::new(page), 0, growth.class());
        let listed = growth.listed(extent);
        let free = |b: [u8; LISTED_BYTES]| b[LISTED_BYTES - 1] & LISTED_FREE_BITS;
        assert_eq!(free(listed), free(bytes));
        let grown = Run {
            extent,
            stored: u16::try_from(stored + 1).unwrap(),
            live: u16::try_from(stored + 1).unwrap(),
            values: None,
        };
        assert_eq!(Descriptor::decode_listed(listed), Descriptor::Run(grown));
        match (before, growth.moving()) {
            (Descriptor::Tiny(tiny), Moving::Tiny(words)) => {
                let [a, b] = tiny.listed_words();
                assert_eq!(words, *[a, b].as_flattened().as_array().unwrap());
            }
            (Descriptor::Run(run), Moving::Run(from)) => assert_eq!(from, run.extent),
            other => panic!("moving {other:?}"),
        }
        Some(bytes[LISTED_BYTES - 1] >> KIND_SHIFT)
    }

    /// [`grow_listed`] against the general append on many byte patterns (Kani checks all).
    #[test]
    fn listed_growths_match_the_general_append() {
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state.to_le_bytes()
        };
        let mut taken = [0_u32; 2];
        for _ in 0..200_000 {
            let word = next();
            let [w8, w9, pick, p0, p1, ..] = next();
            let page = u32::from(u16::from_le_bytes([p0, p1]));
            if let Some(kind) = check_growth(drawn_listed(word, [w8, w9, pick]), page) {
                taken[usize::from(kind)] += 1;
            }
        }
        assert!(taken.iter().all(|&n| n > 100), "{taken:?}");
    }

    /// [`append_listed`] against the general append on many byte patterns (Kani checks all).
    #[test]
    fn listed_appends_match_the_general_append() {
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state.to_le_bytes()
        };
        let mut taken = [0_u32; 2];
        for _ in 0..200_000 {
            let word = next();
            let [w8, w9, pick, ..] = next();
            let [w0, w1, w2, w3, ..] = word;
            let target = NodeId::new(u32::from_le_bytes([w0, w1, w2, w3]) >> 1);
            if let Some(kind) = check_append(drawn_listed(word, [w8, w9, pick]), target) {
                taken[usize::from(kind)] += 1;
            }
        }
        assert!(taken.iter().all(|&n| n > 100), "{taken:?}");
    }

    #[test]
    fn an_unwritten_descriptor_is_an_empty_tiny_bucket() {
        assert_eq!(Descriptor::decode([0; DESCRIPTOR_BYTES]), Descriptor::EMPTY);
        assert_eq!(Descriptor::EMPTY.encode(), [0; DESCRIPTOR_BYTES]);
        assert_eq!(
            Descriptor::decode_listed([0; LISTED_BYTES]),
            Descriptor::EMPTY
        );
    }
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;
    use crate::store::page_store::PageId;

    /// Slot encoding is a bijection on four bytes: every word is an edge or a tombstone.
    #[kani::proof]
    fn slots_are_a_bijection() {
        let bytes: [u8; 4] = kani::any();
        assert_eq!(Slot::decode(bytes).encode(), bytes);
    }

    /// A slot is a tombstone exactly when its four bytes are zero: what the paged bucket's hole
    /// checks (`paged::fill_at`, `paged::remove_at`) take of an edge's bytes.
    #[kani::proof]
    fn tombstones_are_zero_bytes() {
        let bytes: [u8; 4] = kani::any();
        assert_eq!(Slot::decode(bytes) == Slot::Tombstone, bytes == [0; 4]);
    }

    /// Any thirteen bytes but a header reference decode to a descriptor that encodes back to
    /// itself.
    #[kani::proof]
    fn descriptors_round_trip() {
        let bytes: [u8; DESCRIPTOR_BYTES] = kani::any();
        kani::assume(bytes[DESCRIPTOR_BYTES - 1] >> KIND_SHIFT != KIND_HEADER);
        let descriptor = Descriptor::decode(bytes);
        assert_eq!(Descriptor::decode(descriptor.encode()), descriptor);
    }

    /// The bytes and target an append proof starts from: a listed descriptor of `kind`.
    fn any_listed(kind: u8) -> ([u8; LISTED_BYTES], NodeId, Descriptor) {
        let bytes: [u8; LISTED_BYTES] = kani::any();
        kani::assume(listed_kind(&bytes) == kind);
        (
            bytes,
            NodeId::new(kani::any_where(|index| *index != u32::MAX)),
            Descriptor::decode_listed(bytes),
        )
    }

    /// The bits a listed descriptor leaves to its entry.
    fn free(bytes: &[u8; LISTED_BYTES]) -> Option<u8> {
        bytes.last().map(|last| last & LISTED_FREE_BITS)
    }

    /// An append by a tiny descriptor's bytes ([`append_listed`]) lists what the general append
    /// makes of the decoded bucket, keeps the bits left to the entry, and is taken only where the
    /// general append finds a free slot and no hole.
    #[kani::proof]
    #[kani::unwind(4)]
    fn tiny_listed_appends_match_the_general_append() {
        let (bytes, target, before) = any_listed(KIND_TINY);
        let Descriptor::Tiny(tiny) = before else {
            unreachable!("a tiny kind decodes to a tiny bucket")
        };
        let Some(append) = append_listed(bytes, target) else {
            assert!(tiny.is_full() || before.live() != before.stored());
            return;
        };
        assert_eq!(before.live(), before.stored());
        assert_eq!(append.position.index(), before.stored());
        assert_eq!(free(&append.listed), free(&bytes));
        assert_eq!(append.slot(), None);
        assert_eq!(
            Descriptor::decode_listed(append.listed),
            Descriptor::Tiny(tiny.push(Slot::Live(target)))
        );
    }

    /// An append by a run descriptor's bytes ([`append_listed`]) counts one more stored and live
    /// position, keeps the bits left to the entry, names the slot after the last, and is taken
    /// only for a run without values, holes, or a full extent.
    #[kani::proof]
    fn run_listed_appends_match_the_general_append() {
        let (bytes, target, before) = any_listed(KIND_RUN);
        let Descriptor::Run(run) = before else {
            unreachable!("a run kind decodes to a run")
        };
        let Some(append) = append_listed(bytes, target) else {
            assert!(
                run.values.is_some()
                    || run.live != run.stored
                    || u32::from(run.stored) * SLOT_BYTES >= run.extent.len()
            );
            return;
        };
        assert!(run.values.is_none() && run.live == run.stored);
        assert_eq!(append.position.index(), u32::from(run.stored));
        assert_eq!(free(&append.listed), free(&bytes));
        let grown = Run {
            stored: run.stored + 1,
            live: run.live + 1,
            ..run
        };
        assert_eq!(
            Descriptor::decode_listed(append.listed),
            Descriptor::Run(grown)
        );
        let first = run.extent.offset().get();
        assert_eq!(
            append.slot(),
            Some(ByteOffset::new(
                first + u64::from(run.stored) * u64::from(SLOT_BYTES)
            ))
        );
    }

    /// A move by a listed descriptor's bytes ([`grow_listed`]) is taken exactly where the
    /// general append moves the bucket without a hole or values: into a run of the class one
    /// more slot needs, after the slots it held, listing that run in the new extent and keeping
    /// the bits left to the entry.
    #[kani::proof]
    #[kani::unwind(12)]
    fn listed_growths_match_the_general_append() {
        let kind: u8 = kani::any_where(|k| *k <= KIND_RUN);
        let (bytes, _, before) = any_listed(kind);
        let grows = grows(before);
        let Some(growth) = grow_listed(bytes) else {
            assert!(!grows);
            return;
        };
        assert!(grows);
        let stored = before.stored();
        assert_eq!(growth.position().index(), stored);
        assert_eq!(growth.class(), run_class(stored + 1, None));
        let extent = Extent::new(
            PageId::new(kani::any_where(|p| *p < 1 << 20)),
            0,
            growth.class(),
        );
        let listed = growth.listed(extent);
        assert_eq!(free(&listed), free(&bytes));
        let count = u16::try_from(stored + 1).unwrap_or(0);
        assert_eq!(
            Descriptor::decode_listed(listed),
            Descriptor::Run(Run {
                extent,
                stored: count,
                live: count,
                values: None,
            })
        );
        match (before, growth.moving()) {
            (Descriptor::Tiny(tiny), Moving::Tiny(words)) => {
                let [a, b] = tiny.listed_words();
                assert_eq!(Some(&words), [a, b].as_flattened().as_array());
            }
            (Descriptor::Run(run), Moving::Run(from)) => assert_eq!(from, run.extent),
            _ => unreachable!("a move of a tiny bucket or a run"),
        }
    }

    /// Any nine bytes of a tiny or run kind decode to a descriptor that lists back to itself.
    #[kani::proof]
    fn listed_descriptors_round_trip() {
        let bytes: [u8; LISTED_BYTES] = kani::any();
        kani::assume(listed_kind(&bytes) <= KIND_RUN);
        let descriptor = Descriptor::decode_listed(bytes);
        assert_eq!(
            Descriptor::decode_listed(descriptor.encode_listed()),
            descriptor
        );
    }
}
