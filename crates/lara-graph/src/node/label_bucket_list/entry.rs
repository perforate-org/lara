//! [`EntryAt`]: where a list entry is, or where a new one belongs.

use super::DIRECTION_SHIFT;
use crate::bucket::LabelBucketKey;
use crate::id::NodeId;
use crate::store::corrupt::corrupt;
use crate::store::units::ByteOffset;

/// Where an entry is, or where a new one belongs: in the page store, leaf `leaf` (0 for a flat
/// list), entry `index` in it, at byte offset `at`; or entry `index` of a node's record. Sixteen
/// bytes, so that a found bucket with its entry stays small to copy: on wasm a copy past 64 bytes
/// is a `memory.copy`, which the IC charges several times an inline one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct EntryAt {
    /// The entry's byte offset in the page store; or, with [`IN_RECORD`] set, the node whose
    /// record holds it.
    place: u64,
    /// The leaf, and in the top two bits the key's direction, which [`set`](super::set) keeps beside the
    /// descriptor it writes: a field of its own made every lookup's copies of this larger.
    leaf_and_direction: u16,
    index: u16,
}

const _: () = assert!(size_of::<EntryAt>() == 16);

/// The bit of [`EntryAt`]'s place that marks an entry in a node's record: above any byte offset
/// a memory holds.
const IN_RECORD: u64 = 1 << 63;

/// What holds an entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Holder {
    /// A list in the page store.
    Pages,
    /// The node's record.
    Record(NodeId),
}

/// Where [`EntryAt`] keeps the direction: above any leaf's index.
const LEAF_DIRECTION_SHIFT: u32 = 14;
/// Leaves an entry can name: those below the direction's bits.
pub(super) const LEAVES: usize = 1 << LEAF_DIRECTION_SHIFT;

/// The key [`EntryAt::of_bytes`] and [`EntryAt::inline_of_bytes`] start from: its direction
/// bits are replaced by the entry's own.
const REPLACED: LabelBucketKey = LabelBucketKey {
    label: crate::id::EdgeLabel::new(0),
    direction: crate::id::Direction::Outgoing,
};

impl EntryAt {
    pub(super) fn new(leaf: u16, index: usize, at: ByteOffset, key: LabelBucketKey) -> Self {
        let [_, _, direction] = key.encode();
        if at.get() & IN_RECORD != 0 {
            corrupt("a list entry past the address space");
        }
        Self {
            place: at.get(),
            leaf_and_direction: leaf | (u16::from(direction) << LEAF_DIRECTION_SHIFT),
            index: u16::try_from(index).unwrap_or_else(|_| corrupt("a list entry's index")),
        }
    }

    /// Where an entry of `bytes` is, entry `index` of leaf `leaf` at byte offset `at`: a mixed
    /// entry's direction bits kept as they are, which no key has.
    pub(super) fn of_bytes(
        leaf: u16,
        index: usize,
        at: ByteOffset,
        bytes: &[u8; super::ENTRY_BYTES],
    ) -> Self {
        let [.., last] = *bytes;
        Self::with_direction(Self::new(leaf, index, at, REPLACED), last)
    }

    /// Entry `index` of `node`'s record, whose last byte is `last`.
    pub(super) fn inline_of_bytes(node: NodeId, index: usize, last: u8) -> Self {
        Self::with_direction(Self::inline(node, index, REPLACED), last)
    }

    /// `at` with the direction bits of an entry whose last byte is `last`.
    fn with_direction(at: Self, last: u8) -> Self {
        let bits = (last & super::LISTED_FREE_BITS) >> DIRECTION_SHIFT;
        Self {
            leaf_and_direction: at.leaf() | (u16::from(bits) << LEAF_DIRECTION_SHIFT),
            ..at
        }
    }

    /// Entry `index` of `node`'s record.
    pub(super) fn inline(node: NodeId, index: usize, key: LabelBucketKey) -> Self {
        Self {
            place: IN_RECORD | u64::from(node.index()),
            ..Self::new(0, index, ByteOffset::new(0), key)
        }
    }

    /// What holds the entry.
    pub(super) fn holder(self) -> Holder {
        if self.place & IN_RECORD == 0 {
            return Holder::Pages;
        }
        // The node's index is the low four bytes, as `inline` keeps it.
        let [v0, v1, v2, v3, ..] = self.place.to_le_bytes();
        Holder::Record(NodeId::new(u32::from_le_bytes([v0, v1, v2, v3])))
    }

    /// The entry's byte offset in the page store.
    pub(super) const fn at(self) -> ByteOffset {
        ByteOffset::new(self.place)
    }

    /// The entry's index in its leaf or record.
    pub(super) fn index(self) -> usize {
        usize::from(self.index)
    }

    /// The node whose record holds the entry, if a record does: publishing it rewrites that
    /// record ([`set_inline`](super::set_inline)) rather than the page store ([`set`](super::set)).
    pub(crate) fn in_record(self) -> Option<NodeId> {
        match self.holder() {
            Holder::Pages => None,
            Holder::Record(node) => Some(node),
        }
    }

    pub(super) const fn leaf(self) -> u16 {
        self.leaf_and_direction & ((1 << LEAF_DIRECTION_SHIFT) - 1)
    }

    /// The direction as the entry's last byte holds it.
    pub(super) fn direction_bits(self) -> u8 {
        let direction = u8::try_from(self.leaf_and_direction >> LEAF_DIRECTION_SHIFT).unwrap_or(0);
        direction << DIRECTION_SHIFT
    }
}
