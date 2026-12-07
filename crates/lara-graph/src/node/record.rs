//! A node's record: its label bucket list, or the entries it holds itself, and where the node is
//! in its life. A graph's records all have one [`crate::Layout`], chosen when it is formatted.
//!
//! # Record layout
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Label bucket list reference     ↕ 8 bytes (Compact) or 23 bytes (Inline)
//!   (the top two bits of its first byte carry the state: 0 live,
//!    1 deleting, 2 deleted)
//! ----------------------------------------
//! Zeros                           ↕ 1 byte (Inline)
//! ----------------------------------------
//! ```
use crate::bucket::LabelBucketKey;
use crate::bucket::stored::Stored;
use crate::id::NodeState;
use crate::node::label_bucket_list::{
    self, Change, InRecord, LABEL_BUCKET_LIST_REF_BYTES, LabelBucketList, PAGED_LIST_REF_BYTES,
    Probe, RECORD_BITS,
};
use crate::node::layout::{FilterOf, Layout, RecordLayout};
use crate::store::corrupt::corrupt;

/// Bytes a record of `layout` takes.
pub(crate) const fn record_bytes(layout: RecordLayout) -> usize {
    match layout {
        RecordLayout::Compact => COMPACT_BYTES,
        RecordLayout::Inline => RECORD_BYTES,
    }
}

/// Bytes of the widest record, which every record decodes from: the list reference, rounded up
/// to whole eight-byte words. A narrower record is read into its front, the rest left zero.
pub(crate) const RECORD_BYTES: usize = LABEL_BUCKET_LIST_REF_BYTES.next_multiple_of(8);
/// Bytes of a [`RecordLayout::Compact`] record: a reference to a list in the page store.
pub(crate) const COMPACT_BYTES: usize = PAGED_LIST_REF_BYTES;
const _: () = assert!(COMPACT_BYTES == 8 && RECORD_BYTES == 24);

/// The state bits: the top two of the reference's first byte, which the list leaves to the record.
const STATE_BITS: u8 = 0b1100_0000;
const DETACHING: u8 = 0b0100_0000;
const DELETED: u8 = 0b1000_0000;
const _: () = assert!(STATE_BITS == RECORD_BITS);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Record<L: Layout> {
    pub(crate) list: Option<LabelBucketList<L>>,
    pub(crate) state: NodeState,
    /// Which keys a list in the page store holds (`label_bucket_list::probe`).
    pub(crate) filter: FilterOf<L>,
}

impl<L: Layout> Record<L> {
    /// A new node's: no list, live.
    pub(crate) fn new() -> Self {
        Self {
            list: None,
            state: NodeState::Live,
            filter: label_bucket_list::admit_all::<L>(),
        }
    }

    /// The record with `list`, which replaced its list after `change`: its filter keeps every
    /// key its list holds.
    pub(crate) fn with_list(self, list: Option<LabelBucketList<L>>, change: Change) -> Self {
        Self {
            list,
            filter: label_bucket_list::filter_after((self.list, list), self.filter, change),
            ..self
        }
    }

    /// As the module's Record layout diagram shows, in the widest layout: a narrower record is
    /// its front.
    pub(crate) fn encode(self) -> [u8; RECORD_BYTES] {
        let list = label_bucket_list::encode_ref(self.list, self.filter);
        let mut bytes = [0; RECORD_BYTES];
        if let Some(to) = bytes.get_mut(..LABEL_BUCKET_LIST_REF_BYTES) {
            to.copy_from_slice(&list);
        }
        let bits = match self.state {
            NodeState::Live => 0,
            NodeState::Deleting => DETACHING,
            NodeState::Deleted => DELETED,
        };
        if let Some(flags) = bytes.first_mut() {
            *flags |= bits;
        }
        bytes
    }

    /// The record of a graph of layout `L`.
    #[inline]
    pub(crate) fn decode(bytes: [u8; RECORD_BYTES]) -> Self {
        let state = state_of(bytes);
        let Some(&list) = bytes.first_chunk::<LABEL_BUCKET_LIST_REF_BYTES>() else {
            corrupt("node record");
        };
        Self {
            list: label_bucket_list::decode_ref(list),
            state,
            filter: label_bucket_list::decode_filter::<L>(list),
        }
    }
}

/// The list of the record `bytes`, without decoding the rest of the record.
#[inline]
pub(crate) fn list_of<L: Layout>(bytes: [u8; RECORD_BYTES]) -> Option<LabelBucketList<L>> {
    let Some(&list) = bytes.first_chunk::<LABEL_BUCKET_LIST_REF_BYTES>() else {
        corrupt("node record");
    };
    label_bucket_list::decode_ref(list)
}

/// Where a lookup of `key` in the list of the record `bytes` reads, without decoding the rest of
/// the record: nowhere when its filter rules the key out (`label_bucket_list::probe`).
#[inline]
pub(crate) fn probe_of<L: Layout>(
    bytes: [u8; RECORD_BYTES],
    key: LabelBucketKey,
) -> Option<Probe<L>> {
    let Some(&list) = bytes.first_chunk::<LABEL_BUCKET_LIST_REF_BYTES>() else {
        corrupt("node record");
    };
    label_bucket_list::probe_ref(list, key)
}

/// Where a lookup of a key in a record ends: in the record, or in its list.
pub(crate) enum Lookup<L: Layout> {
    /// An inline record holding its node's entries answered in place: the bucket's stored
    /// form, if the node has it.
    Answered(Option<Stored>),
    /// Where the lookup reads in the node's list, if anywhere ([`probe_of`]).
    Probe(Option<Probe<L>>),
}

/// `key`'s bucket as the record `bytes` tells it: read from the entries in place when an inline
/// record holds them, without decoding the reference or the filter (a third fewer instructions a
/// degree), else where in the list to look ([`probe_of`]).
#[expect(
    clippy::inline_always,
    reason = "on every read of a bucket, as probe_of's callers"
)]
#[inline(always)]
pub(crate) fn lookup<L: Layout>(bytes: [u8; RECORD_BYTES], key: LabelBucketKey) -> Lookup<L> {
    if let Some(&list) = bytes.first_chunk::<LABEL_BUCKET_LIST_REF_BYTES>()
        && let InRecord::Held(found) = label_bucket_list::find_in_record::<L>(list, key)
    {
        return Lookup::Answered(found);
    }
    Lookup::Probe(probe_of(bytes, key))
}

/// A record's state alone, from the state bits: a read of a node's state decodes no list.
pub(crate) fn state_of(bytes: [u8; RECORD_BYTES]) -> NodeState {
    state_in(bytes.first().copied().unwrap_or(0))
}

/// The state a record's first byte holds.
pub(crate) fn state_in(first: u8) -> NodeState {
    match first & STATE_BITS {
        0 => NodeState::Live,
        DETACHING => NodeState::Deleting,
        DELETED => NodeState::Deleted,
        _ => corrupt("node state"),
    }
}

/// A record's first byte `first` with its state bits saying `Deleting`, the rest kept: a node
/// starts deleting with a write of this byte alone.
pub(crate) fn deleting(first: u8) -> u8 {
    (first & !STATE_BITS) | DETACHING
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::layout::{Compact, Inline};

    #[test]
    fn records_round_trip_with_their_state() {
        for state in [NodeState::Live, NodeState::Deleting, NodeState::Deleted] {
            let compact = Record::<Compact> {
                state,
                ..Record::new()
            };
            assert_eq!(Record::decode(compact.encode()), compact);
            let inline = Record::<Inline> {
                state,
                ..Record::new()
            };
            assert_eq!(Record::decode(inline.encode()), inline);
        }
    }

    /// A new node's record is the zeros memory grows with, which adding nodes leaves in place.
    #[test]
    fn new_records_are_zeros() {
        assert_eq!(Record::<Compact>::new().encode(), [0; RECORD_BYTES]);
        assert_eq!(Record::<Inline>::new().encode(), [0; RECORD_BYTES]);
    }

    #[test]
    fn layouts_have_their_codes_and_widths() {
        assert_eq!(RecordLayout::ALL.map(RecordLayout::code), [0, 1]);
        assert_eq!(RecordLayout::ALL.map(record_bytes), [8, 24]);
    }
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// Any record bytes of layout `L` with a known state and a known shape decode to a record
    /// that encodes back to itself.
    fn records_round_trip_in<L: Layout>() {
        let bytes: [u8; RECORD_BYTES] = kani::any();
        let flags = bytes.first().copied().unwrap_or(0);
        kani::assume(flags & STATE_BITS != STATE_BITS);
        kani::assume(label_bucket_list::known_shape(L::LAYOUT, flags));
        let record = Record::<L>::decode(bytes);
        assert_eq!(Record::<L>::decode(record.encode()), record);
    }

    #[kani::proof]
    fn compact_records_round_trip() {
        records_round_trip_in::<crate::node::layout::Compact>();
    }

    #[kani::proof]
    fn inline_records_round_trip() {
        records_round_trip_in::<crate::node::layout::Inline>();
    }
}
