//! A node's record: where its label bucket list is and where the node is in its life.
//!
//! # Record layout
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Label bucket list reference     ↕ LABEL_BUCKET_LIST_REF_BYTES
//!   (the top two bits of its last byte carry the state: 0 live,
//!    1 deleting, 2 deleted)
//! ----------------------------------------
//! Zeros                           ↕ to a multiple of eight bytes
//! ----------------------------------------
//! ```
use crate::id::NodeState;
use crate::node::label_bucket_list::{
    self, LABEL_BUCKET_LIST_REF_BYTES, LabelBucketList, RECORD_BITS,
};
use crate::store::corrupt::corrupt;

/// Bytes per node record: the list reference, rounded up to whole eight-byte words, so that a
/// record decodes from aligned words.
pub(crate) const RECORD_BYTES: usize = LABEL_BUCKET_LIST_REF_BYTES.next_multiple_of(8);

/// The state bits: the top two of the reference's last byte, which the list leaves to the record.
const STATE_BITS: u8 = 0b1100_0000;
const DETACHING: u8 = 0b0100_0000;
const DELETED: u8 = 0b1000_0000;
const FLAG_AT: usize = LABEL_BUCKET_LIST_REF_BYTES - 1;
const _: () = assert!(STATE_BITS == RECORD_BITS);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Record {
    pub(crate) list: Option<LabelBucketList>,
    pub(crate) state: NodeState,
}

impl Record {
    pub(crate) const NEW: Self = Self {
        list: None,
        state: NodeState::Live,
    };

    /// As the module's Record layout diagram shows.
    pub(crate) fn encode(self) -> [u8; RECORD_BYTES] {
        let list = label_bucket_list::encode_ref(self.list);
        let mut bytes = [0; RECORD_BYTES];
        if let Some(to) = bytes.get_mut(..LABEL_BUCKET_LIST_REF_BYTES) {
            to.copy_from_slice(&list);
        }
        let bits = match self.state {
            NodeState::Live => 0,
            NodeState::Deleting => DETACHING,
            NodeState::Deleted => DELETED,
        };
        if let Some(flags) = bytes.get_mut(FLAG_AT) {
            *flags |= bits;
        }
        bytes
    }

    #[inline]
    pub(crate) fn decode(bytes: [u8; RECORD_BYTES]) -> Self {
        let state = Self::state_of(bytes);
        let Some(&list) = bytes.first_chunk::<LABEL_BUCKET_LIST_REF_BYTES>() else {
            corrupt("node record");
        };
        Self {
            list: label_bucket_list::decode_ref(list),
            state,
        }
    }

    /// The state alone, from the state bits: a read of a node's state decodes no list.
    pub(crate) fn state_of(bytes: [u8; RECORD_BYTES]) -> NodeState {
        match bytes.get(FLAG_AT).map_or(0, |flags| flags & STATE_BITS) {
            0 => NodeState::Live,
            DETACHING => NodeState::Deleting,
            DELETED => NodeState::Deleted,
            _ => corrupt("node state"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_round_trip_with_their_state() {
        for state in [NodeState::Live, NodeState::Deleting, NodeState::Deleted] {
            let record = Record { list: None, state };
            assert_eq!(Record::decode(record.encode()), record);
        }
    }
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// Any record bytes with a known state and a known shape decode to a record that encodes
    /// back to itself.
    #[kani::proof]
    fn records_round_trip() {
        let bytes: [u8; RECORD_BYTES] = kani::any();
        let flags = bytes.get(FLAG_AT).copied().unwrap_or(0);
        kani::assume(flags & STATE_BITS != STATE_BITS);
        kani::assume(label_bucket_list::known_shape(flags));
        let record = Record::decode(bytes);
        assert_eq!(Record::decode(record.encode()), record);
    }
}
