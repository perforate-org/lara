//! A node's mixed entry: the list entry that names its mixed bucket (see `bucket::mixed`).
//!
//! It is no key's entry. Its direction bits are 3, which no direction has, and its label
//! `u16::MAX`, so it sorts after every key: a node's list holds at most one, as its last entry.
//! A record holds it inline beside the entries of one label, whose label the record's label field
//! keeps. A lookup that finds no entry of its key then looks in the mixed bucket (`mixed_list`); a
//! walk over the list gives each key the mixed bucket holds in its place (`walk`).

use super::{DIRECTION_SHIFT, ENTRY_BYTES, LISTED_FREE_BITS};
use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::LISTED_BYTES;
use crate::id::{Direction, EdgeLabel};
use crate::store::page_store::Extent;

/// A mixed entry's direction bits, as an entry's last byte holds them.
pub(super) const MIXED_BITS: u8 = 3 << DIRECTION_SHIFT;
const _: () = assert!(MIXED_BITS & !LISTED_FREE_BITS == 0);
/// The label a mixed entry sorts by.
pub(super) const MIXED_LABEL: [u8; 2] = u16::MAX.to_le_bytes();
/// The key a mixed entry decodes to where an entry's key is wanted: a list walk never gives it to
/// its caller, and an entry encodes a mixed bucket as the mixed entry whatever its key.
pub(super) const MIXED_PLACEHOLDER: LabelBucketKey = LabelBucketKey {
    label: EdgeLabel::new(u16::MAX),
    direction: Direction::Undirected,
};

/// Whether listed bytes, direction bits included, are a mixed entry's.
pub(super) const fn is_mixed_listed(listed: &[u8; LISTED_BYTES]) -> bool {
    listed[LISTED_BYTES - 1] & LISTED_FREE_BITS == MIXED_BITS
}

/// Whether an entry is a mixed entry.
pub(super) const fn is_mixed(entry: &[u8; ENTRY_BYTES]) -> bool {
    entry[ENTRY_BYTES - 1] & LISTED_FREE_BITS == MIXED_BITS
}

/// The extent of the mixed bucket a mixed entry's listed bytes name.
pub(super) fn mixed_extent(listed: [u8; LISTED_BYTES]) -> Extent {
    let [.., e0, e1, e2, e3, e4, e5] = listed;
    Extent::decode([e0, e1, e2, e3, e4, e5])
}
