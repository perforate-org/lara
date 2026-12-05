//! Finding a bucket's descriptor in the node record that lists it, and publishing it there, by
//! the record's bytes alone.

use super::inline::{INLINE_COUNT_BITS, InlineEntries};
use super::{
    EntryAt, Holder, LABEL_BUCKET_LIST_REF_BYTES, Listed, RECORD_BITS, inline, with_direction,
};
use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::{Descriptor, LISTED_BYTES};
use crate::bucket::stored::Stored;
use crate::id::NodeId;
use crate::node::layout::{InlineRef, Layout, RecordLayout};

/// The bytes of `entry`'s listed descriptor in its node's record once the bucket's descriptor is
/// `d`, when `d` stays listed there: publishing it then writes those bytes alone, at
/// [`listed_in_record`], as [`super::set`] does in the page store. Rewriting the whole record, decoded
/// and encoded again, cost an insert into a node with an inline entry about 1,000 instructions
/// on the IC.
pub(crate) fn listed_bytes(entry: EntryAt, d: &Stored) -> Option<[u8; LISTED_BYTES]> {
    match (entry.holder(), d) {
        (Holder::Pages, _) => None,
        (Holder::Record(_), Stored::Plain(Descriptor::Tiny(tiny))) if !tiny.listable() => None,
        (Holder::Record(_), _) => Some(with_direction(d, entry.direction_bits())),
    }
}

/// Where in its node's record `entry`'s listed descriptor lies, when the record lists it, as the
/// record's first byte, or the bucket's descriptor as last published, tells.
pub(crate) fn listed_in_record(entry: EntryAt, record: RecordHolds) -> Option<usize> {
    match record {
        RecordHolds::Shape(shape) => inline::listed_at(shape, entry.index()),
        RecordHolds::Bucket(Stored::Plain(Descriptor::Tiny(tiny))) if !tiny.listable() => None,
        RecordHolds::Bucket(_) => Some(inline::listed_at_index(entry.index())),
    }
}

/// What tells how a node's record holds an inline entry.
#[derive(Clone, Copy, Debug)]
pub(crate) enum RecordHolds {
    /// The record's first byte.
    Shape(u8),
    /// The bucket's descriptor as last published: packed if it is a packed one, else listed.
    Bucket(Stored),
}

/// `key`'s entry in `node`'s record and its listed bytes, read from the record reference `bytes`
/// in place, when the record lists it: an insert's lookup then decodes neither the record nor
/// the descriptor. `None` otherwise, for the whole lookup to decide.
#[inline]
pub(crate) fn listed_entry_in_record<L: Layout>(
    node: NodeId,
    bytes: [u8; LABEL_BUCKET_LIST_REF_BYTES],
    key: LabelBucketKey,
) -> Option<(EntryAt, Listed)> {
    let mut held = bytes;
    let shape = held.first_mut()?;
    if L::LAYOUT != RecordLayout::Inline || *shape & INLINE_COUNT_BITS == 0 {
        return None;
    }
    *shape &= !RECORD_BITS;
    let (index, listed) = InlineEntries::find_listed_in(InlineRef::new(held), key)?;
    Some((EntryAt::inline(node, index, key), Listed::bytes(listed)))
}

/// What a record's reference alone tells of a bucket.
pub(crate) enum InRecord {
    /// The record holds its node's entries: the bucket's stored form, if it has the bucket.
    Held(Option<Stored>),
    /// The node's list is in the page store, or it has none.
    Elsewhere,
}

/// `key`'s bucket as the record reference `bytes` tells it: read from the entries in place when
/// it holds them inline, without decoding the reference or the record's filter (a third fewer
/// instructions a degree).
#[inline]
pub(crate) fn find_in_record<L: Layout>(
    bytes: [u8; LABEL_BUCKET_LIST_REF_BYTES],
    key: LabelBucketKey,
) -> InRecord {
    let mut held = bytes;
    match held.first_mut() {
        Some(shape) if L::LAYOUT == RecordLayout::Inline && *shape & INLINE_COUNT_BITS != 0 => {
            *shape &= !RECORD_BITS;
            InRecord::Held(InlineEntries::find_in(InlineRef::new(held), key))
        }
        _ => InRecord::Elsewhere,
    }
}
