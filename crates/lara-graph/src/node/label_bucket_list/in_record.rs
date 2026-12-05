//! Publishing a bucket's descriptor into the node record that lists it, by its bytes alone.

use super::{EntryAt, Holder, inline, with_direction};
use crate::bucket::descriptor::{Descriptor, LISTED_BYTES};
use crate::bucket::stored::Stored;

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
