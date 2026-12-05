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
//! ---------------------------------------- <- Block run (kind 2): a run in its node's block
//! Stored positions                ↕ 7 bits        (at most `BLOCK_RUN_BYTES` / 4)
//! Live positions                  ↕ 7 bits
//! Value width beside the slots    ↕ 7 bits
//! Their value version, low bits   ↕ 3 bits
//! Start in its page, in 16 bytes  ↕ 8 bits
//! ----------------------------------------
//! Page id                         ↕ 30 bits
//! Length in 16 bytes, less one    ↕ 4 bits
//! Reserved; bits 41-42 the        ↕ 12 bits
//!   entry's
//! Kind                            ↕ 2 bits
//! ----------------------------------------
//! ```
//!
//! A paged bucket is never listed, so a listed descriptor's kind 2 is a run in a block (see
//! `label_bucket_list::block`), which reads its bytes as a run reads its extent's. Kind 3 refers
//! to a header instead (see `stored`).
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

use crate::bucket::target_index::BLOCK;
use crate::id::{NodeId, Width};
use crate::store::corrupt::corrupt;
use crate::store::page_store::{
    ByteClass, EXTENT_BYTES, EXTENT_FREE_BITS, Extent, Home, PAGE_BITS, PAGE_BYTES, PageId,
    SPACE_UNIT, Space,
};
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

/// Slots at the front of one space, and when `values` is set, a value of its width per slot
/// after them: positions `0..capacity` are slots, then `capacity` cells. The space is an extent
/// of its own or a part of its node's block (see `Space`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Run {
    pub(crate) space: Space,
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

impl Run {
    /// Slots the run's space holds.
    pub(crate) fn capacity(&self) -> u32 {
        self.space.len() / slot_and_cell(self.width())
    }

    /// The width of the values beside the slots, if any.
    pub(crate) fn width(&self) -> Option<Width> {
        self.values.map(|beside| beside.width)
    }

    /// Where the cells beside the slots start.
    pub(crate) fn cells_offset(&self) -> ByteOffset {
        ByteOffset::new(self.space.offset().get() + u64::from(self.capacity() * SLOT_BYTES))
    }

    /// Whether the run can grow into a larger class.
    pub(crate) fn can_grow(&self) -> bool {
        self.space.len() < PAGE_BYTES
    }

    /// The extent the run's slots own: corrupt for a run in a block, which only a page-sized
    /// run (never in a block) is asked for.
    pub(crate) fn owned_extent(&self) -> Extent {
        self.space
            .owned()
            .unwrap_or_else(|| corrupt("a run in a block where its own extent belongs"))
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

const KIND_TINY: u8 = 0;
const KIND_RUN: u8 = 1;
const KIND_PAGED: u8 = 2;
/// A listed run inside its node's block: a paged bucket is never listed, so a listed
/// descriptor gives its kind to these.
const KIND_BLOCK_RUN: u8 = 2;
/// A list entry's reference to a header (`stored`): never a descriptor's kind.
pub(crate) const KIND_HEADER: u8 = 3;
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

/// The run of packed `counts` (with a width field of `width_bits`) over `space`.
fn run_of(counts: u64, width_bits: u32, space: Space) -> Run {
    let field = |shift: u32, width: u32| (counts >> shift) & ((1 << width) - 1);
    let width = Width::stored(u16::try_from(field(2 * RUN_COUNT_BITS, width_bits)).unwrap_or(0));
    let version = u8::try_from(field(2 * RUN_COUNT_BITS + width_bits, RUN_VERSION_BITS));
    Run {
        stored: u16::try_from(field(0, RUN_COUNT_BITS)).unwrap_or(0),
        live: u16::try_from(field(RUN_COUNT_BITS, RUN_COUNT_BITS)).unwrap_or(0),
        space,
        values: width.map(|width| Beside {
            width,
            version: version.unwrap_or(0),
        }),
    }
}

/// Bytes a run inside a block holds at most: its space's length takes four bits of units.
pub(crate) const BLOCK_RUN_BYTES: u32 = 16 * SPACE_UNIT;
/// Bits of a block run's counts: it holds at most [`BLOCK_RUN_BYTES`] / 4 slots.
const BLOCK_COUNT_BITS: u32 = 7;
/// Bits of a block run's space length, in units less one.
const BLOCK_UNIT_BITS: u32 = 4;
/// Where a block run's start (in units) sits in its first word, past its counts, width and
/// version.
const BLOCK_START_SHIFT: u32 = 2 * BLOCK_COUNT_BITS + LISTED_WIDTH_BITS + RUN_VERSION_BITS;
const _: () = assert!(
    BLOCK_RUN_BYTES / SLOT_BYTES < 1 << BLOCK_COUNT_BITS
        && BLOCK_START_SHIFT + 8 == 32
        && PAGE_BYTES / SPACE_UNIT <= 1 << 8
        && BLOCK_RUN_BYTES / SPACE_UNIT == 1 << BLOCK_UNIT_BITS
        && PAGE_BITS + BLOCK_UNIT_BITS <= 41
);

/// As the module's Block run layout shows. Corrupt past [`BLOCK_RUN_BYTES`].
fn encode_block_run(run: &Run) -> [u8; LISTED_BYTES] {
    let units = run.space.len() / SPACE_UNIT - 1;
    if units >= 1 << BLOCK_UNIT_BITS {
        corrupt("a run in a block past its largest");
    }
    let (width, version) = run
        .values
        .map_or((0, 0), |b| (b.width.get(), b.version & 0b111));
    let word = u32::from(run.stored)
        | (u32::from(run.live) << BLOCK_COUNT_BITS)
        | (u32::from(width) << (2 * BLOCK_COUNT_BITS))
        | (u32::from(version) << (2 * BLOCK_COUNT_BITS + LISTED_WIDTH_BITS))
        | (u32::from(run.space.start()) / SPACE_UNIT) << BLOCK_START_SHIFT;
    let place = u64::from(run.space.page().get()) | (u64::from(units) << PAGE_BITS);
    let [c0, c1, c2, c3] = word.to_le_bytes();
    let [p0, p1, p2, p3, p4, p5, ..] = place.to_le_bytes();
    [
        c0,
        c1,
        c2,
        c3,
        p0,
        p1,
        p2,
        p3,
        p4,
        p5 | (KIND_BLOCK_RUN << KIND_SHIFT),
    ]
}

/// The run inside a block that `bytes` list. Shifts and masks only.
fn decode_block_run(bytes: [u8; LISTED_BYTES]) -> Run {
    let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = bytes;
    let word = u32::from_le_bytes([b0, b1, b2, b3]);
    let place = u64::from_le_bytes([b4, b5, b6, b7, b8, b9, 0, 0]);
    let field = |shift: u32, bits: u32| (word >> shift) & ((1 << bits) - 1);
    let count = |shift| u16::try_from(field(shift, BLOCK_COUNT_BITS)).unwrap_or(0);
    let width =
        Width::stored(u16::try_from(field(2 * BLOCK_COUNT_BITS, LISTED_WIDTH_BITS)).unwrap_or(0));
    let version = u8::try_from(field(
        2 * BLOCK_COUNT_BITS + LISTED_WIDTH_BITS,
        RUN_VERSION_BITS,
    ));
    let page = PageId::new(u32::try_from(place & ((1 << PAGE_BITS) - 1)).unwrap_or(0));
    let units = u8::try_from((place >> PAGE_BITS) & ((1 << BLOCK_UNIT_BITS) - 1)).unwrap_or(0);
    let start = u8::try_from(word >> BLOCK_START_SHIFT).unwrap_or(0);
    Run {
        space: Space::from_units(page, start, units),
        stored: count(0),
        live: count(BLOCK_COUNT_BITS),
        values: width.map(|width| Beside {
            width,
            version: version.unwrap_or(0),
        }),
    }
}

impl Descriptor {
    pub(crate) const EMPTY: Self = Self::Tiny(Tiny::EMPTY);

    /// The end of the positions a bucket's index covers, its complete blocks; `None` for a bucket
    /// too small to have an index.
    pub(crate) fn indexed_end(&self) -> Option<u32> {
        match self {
            Self::Paged(_) => Some(self.stored() / BLOCK * BLOCK),
            Self::Tiny(_) | Self::Run(_) => None,
        }
    }

    /// Positions in use, tombstones included.
    pub(crate) fn stored(&self) -> u32 {
        match self {
            Self::Tiny(tiny) => u32::from(tiny.len),
            Self::Run(run) => u32::from(run.stored),
            Self::Paged(paged) => paged.stored,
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
                let [e0, e1, e2, e3, e4, e5] = run.owned_extent().encode();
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
                Space::own(Extent::decode([b8, b9, b10, b11, b12, b13])),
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
            Self::Run(run) if run.space.home() == Home::Block => encode_block_run(run),
            Self::Run(run) => {
                let [c0, c1, c2, c3, ..] = run_counts(run, LISTED_WIDTH_BITS).to_le_bytes();
                let [e0, e1, e2, e3, e4, e5] = run.owned_extent().encode();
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
                Space::own(Extent::decode([b4, b5, b6, b7, b8, b9])),
            )),
            KIND_BLOCK_RUN => Self::Run(decode_block_run(bytes)),
            _ => corrupt("a listed descriptor of a header"),
        }
    }
}

const _: () = assert!(4 + 4 + EXTENT_BYTES == DESCRIPTOR_BYTES);
// Every bucket read copies and matches descriptors: a tiny bucket stays within a run's size.
const _: () = assert!(size_of::<Tiny>() <= size_of::<Run>() && size_of::<Descriptor>() == 20);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::page_store::{ByteClass, PageId, Space};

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
                space: Space::own(extent),
                stored: 9,
                live: 4,
                values: None,
            }),
            Descriptor::Run(Run {
                space: Space::own(extent),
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
                space: Space::own(extent),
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
            space: Space::own(extent),
            stored: 1024,
            live: 1024,
            values: Width::new(124).map(|width| Beside { width, version: 7 }),
        });
        for d in [Descriptor::Tiny(full), widest] {
            assert_eq!(Descriptor::decode_listed(d.encode_listed()), d);
        }
    }

    /// A run inside a block lists with its place, at the largest values a block run takes.
    #[test]
    fn block_runs_round_trip() {
        let last = PageId::new(crate::store::page_store::MAX_PAGES - 1);
        for (page, start, len, stored, values) in [
            (PageId::new(3), 0, 16, 1, None),
            (last, 4080, BLOCK_RUN_BYTES, 64, Width::new(124)),
            (last, 2048, 96, 20, Width::new(1)),
        ] {
            let d = Descriptor::Run(Run {
                space: Space::in_block(page, start, len),
                stored,
                live: stored,
                values: values.map(|width| Beside { width, version: 7 }),
            });
            let bytes = d.encode_listed();
            assert_eq!(listed_kind(&bytes), KIND_BLOCK_RUN);
            assert_eq!(bytes[LISTED_BYTES - 1] & LISTED_FREE_BITS, 0);
            assert_eq!(Descriptor::decode_listed(bytes), d);
        }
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

    /// Any ten bytes of a tiny, run or block run kind decode to a descriptor that lists back to
    /// itself.
    #[kani::proof]
    fn listed_descriptors_round_trip() {
        let bytes: [u8; LISTED_BYTES] = kani::any();
        kani::assume(listed_kind(&bytes) <= KIND_BLOCK_RUN);
        let descriptor = Descriptor::decode_listed(bytes);
        assert_eq!(
            Descriptor::decode_listed(descriptor.encode_listed()),
            descriptor
        );
    }
}
