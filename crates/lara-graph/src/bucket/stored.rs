//! How a [`LabelBucket`] is stored in its label bucket list entry: a plain descriptor, or a
//! header for a bucket with more to it.
//!
//! A list entry's 10 bytes after its key hold a listed [`Descriptor`] for a plain bucket: a tiny one,
//! or a run, including one that keeps its values beside its slots (see `descriptor`). A paged
//! bucket, and one whose values are in a value plane (a run too large for its values beside it,
//! or one of a label with wide values; never tiny: two inline slots leave no room for them), holds
//! `Extended`: the extent of a 48-byte header in the page store with the full slot descriptor, the
//! value plane's root and width, and the target index's root (or a mark that it was dropped while
//! the node is deleted). Plain buckets pay nothing; an extended one costs one more 32-byte read,
//! which a paged bucket's scan of at least a page of slots does not notice.
//!
//! # Extended entry
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Reserved space                  ↕ 4 bytes
//! ----------------------------------------
//! Header extent, kind 3 in its    ↕ 6 bytes
//!   spare bits
//! ----------------------------------------
//! ```
//!
//! # Header
//!
//! A 48-byte extent in the edge store.
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Full slot descriptor            ↕ 14 bytes
//! ---------------------------------------- <- Offset 13
//! Value plane root                ↕ 6 bytes
//! ---------------------------------------- <- Offset 19
//! Value width; 0 for none         ↕ 2 bytes
//! ----------------------------------------
//! Target index root page          ↕ 4 bytes       (u32::MAX none, u32::MAX - 1 dropped)
//! ----------------------------------------
//! Target index depth              ↕ 1 byte
//! ----------------------------------------
//! Value version                   ↕ 1 byte        (see `crate::ValueVersion`)
//! ----------------------------------------
//! Young index directory page      ↕ 4 bytes       (0 for none; see `target_index::young`)
//! ----------------------------------------
//! Migration record extent         ↕ 6 bytes       (top bit set while a `migrate_values` runs;
//!                                                  zeros for none)
//! ----------------------------------------
//! ```

use crate::bucket::descriptor::{
    DESCRIPTOR_BYTES, Descriptor, KIND_HEADER, KIND_MIXED, KIND_SHIFT, LISTED_BYTES, listed_kind,
};
use crate::bucket::target_index::Young;
use crate::bucket::values::{Plane, ROOT_BYTES};
use crate::bucket::{Index, LabelBucket, Migration, Values};
use crate::bucket::{LabelBucketKey, mixed};
use crate::id::{ValueVersion, Width};
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::{ByteClass, EXTENT_BYTES, Extent, PageId, PageStore, Pages};
use crate::store::units::ByteOffset;

/// Bytes of a header: descriptor, plane root, width (0 for none), index root page (`u32::MAX`
/// for none) and depth.
const HEADER_BYTES: usize = DESCRIPTOR_BYTES + ROOT_BYTES + 2 + 4 + 1 + 1 + 4 + EXTENT_BYTES;
/// The bit of a migration record's last byte that marks it present.
const MIGRATING: u8 = 0b1000_0000;
/// Where in a header the migration record's extent is.
const AT_MIGRATION: usize = HEADER_BYTES - EXTENT_BYTES;

/// The record of the migration under way in the bucket `header` heads, if any.
pub(crate) fn migration_record<M: Memory>(view: &Pages<'_, M>, header: Extent) -> Option<Extent> {
    let bytes: [u8; EXTENT_BYTES] = view.read_array(migration_at(header));
    let [.., last] = bytes;
    (last & MIGRATING != 0).then(|| Extent::decode(bytes))
}

/// Points `header` at `record`, or at none: what a new header starts with.
pub(crate) fn set_migration_record<M: Memory>(
    store: &mut PageStore<M>,
    header: Extent,
    record: Option<Extent>,
) {
    let bytes = record.map_or([0; EXTENT_BYTES], |r| {
        let [r0, r1, r2, r3, r4, r5] = r.encode();
        [r0, r1, r2, r3, r4, r5 | MIGRATING]
    });
    store.write(migration_at(header), &bytes);
}

fn migration_at(header: Extent) -> ByteOffset {
    let within = u64::try_from(AT_MIGRATION).unwrap_or(0);
    ByteOffset::new(header.offset().get() + within)
}
const NO_INDEX: u32 = u32::MAX;
/// No young part (see `Young::raw`).
const NO_YOUNG: u32 = 0;
const DROPPED_INDEX: u32 = u32::MAX - 1;
/// The class headers are allocated in.
pub(crate) const HEADER_CLASS: ByteClass = ByteClass::B48;
const _: () = assert!(HEADER_BYTES <= 48 && HEADER_BYTES > 32);

/// A list entry's 10 bytes after its key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stored {
    Plain(Descriptor),
    Extended(Extent),
    /// A node's mixed entry: the extent of its mixed bucket (see `bucket::mixed`).
    MixedEntry(Extent),
    /// One key's bucket in the node's mixed bucket at this extent, which a read of the extent
    /// resolves: empty when the key has no slots there.
    Mixed(Extent, LabelBucketKey),
}

impl Stored {
    pub(crate) fn encode(&self) -> [u8; LISTED_BYTES] {
        match self {
            Self::Plain(d) => d.encode_listed(),
            Self::Extended(header) => {
                let [e0, e1, e2, e3, e4, e5] = header.encode();
                let last = e5 | (KIND_HEADER << KIND_SHIFT);
                [0, 0, 0, 0, e0, e1, e2, e3, e4, last]
            }
            Self::MixedEntry(extent) | Self::Mixed(extent, _) => {
                let [e0, e1, e2, e3, e4, e5] = extent.encode();
                let last = e5 | (KIND_MIXED << KIND_SHIFT);
                [0, 0, 0, 0, e0, e1, e2, e3, e4, last]
            }
        }
    }

    /// The descriptor the entry stands for: in the entry, in the header it points to, or in its
    /// mixed bucket.
    #[inline]
    pub(crate) fn slots<M: Memory>(self, edges: &Pages<'_, M>) -> Descriptor {
        match self {
            Self::Plain(slots) => slots,
            Self::Extended(_) | Self::Mixed(..) | Self::MixedEntry(_) => {
                elsewhere_slots(edges, self)
            }
        }
    }

    /// The extent a scan reads first: the header, or a run's slots; none for a tiny bucket, whose
    /// slots are in the entry.
    pub(crate) fn first_extent(self) -> Option<Extent> {
        match self {
            Self::Extended(header) => Some(header),
            Self::Plain(Descriptor::Run(run)) => Some(run.extent),
            Self::Plain(Descriptor::Mixed(mixed)) => Some(mixed.extent),
            Self::MixedEntry(extent) | Self::Mixed(extent, _) => Some(extent),
            Self::Plain(Descriptor::Tiny(_) | Descriptor::Paged(_)) => None,
        }
    }

    /// The entry `bytes` encode. A descriptor held in the entry is tested for first: the kinds
    /// below [`KIND_MIXED`] are its, and a lookup that finds a plain bucket takes one branch.
    pub(crate) fn decode(bytes: [u8; LISTED_BYTES]) -> Self {
        let kind = listed_kind(&bytes);
        if kind < KIND_MIXED {
            return Self::Plain(Descriptor::decode_listed(bytes));
        }
        let [.., e0, e1, e2, e3, e4, e5] = bytes;
        let extent = Extent::decode([e0, e1, e2, e3, e4, e5]);
        if kind == KIND_HEADER {
            Self::Extended(extent)
        } else {
            Self::MixedEntry(extent)
        }
    }
}

/// The descriptor of an entry that does not hold it: in the header it points to, or in its mixed
/// bucket. One call out of line for both, so that a plain bucket's read tests one variant.
#[inline(never)]
fn elsewhere_slots<M: Memory>(edges: &Pages<'_, M>, stored: Stored) -> Descriptor {
    match stored {
        Stored::Extended(header) => Descriptor::decode(edges.read_array(header.offset())),
        Stored::Mixed(extent, key) => mixed_slots(edges, extent, key),
        Stored::Plain(_) | Stored::MixedEntry(_) => corrupt("a mixed entry read as a bucket"),
    }
}

/// A mixed key's view of its mixed bucket (one read of its table). Out of line, as
/// [`LabelBucket::read_header`] is: a read of a plain bucket stays small.
#[cold]
#[inline(never)]
fn mixed_slots<M: Memory>(edges: &Pages<'_, M>, extent: Extent, key: LabelBucketKey) -> Descriptor {
    Descriptor::Mixed(mixed::resolve(edges, extent, key))
}

/// The bucket as its list entry and header store it.
impl LabelBucket {
    /// Reads an extended bucket's header (one read of its bytes); a plain one needs nothing.
    pub(crate) fn resolve<M: Memory>(view: &Pages<'_, M>, stored: Stored) -> Self {
        match stored {
            Stored::Plain(slots) => Self::plain(slots),
            Stored::Extended(header) => Self::read_header(view, header),
            Stored::Mixed(extent, key) => Self::plain(mixed_slots(view, extent, key)),
            Stored::MixedEntry(_) => corrupt("a mixed entry read as a bucket"),
        }
    }

    /// The extended bucket whose header is at `header`.
    #[inline(never)]
    fn read_header<M: Memory>(view: &Pages<'_, M>, header: Extent) -> Self {
        let bytes: [u8; HEADER_BYTES] = view.read_array(header.offset());
        let (d, rest) = bytes.split_at(DESCRIPTOR_BYTES);
        let (root, rest) = rest.split_at(ROOT_BYTES);
        let [
            w0,
            w1,
            i0,
            i1,
            i2,
            i3,
            depth,
            version,
            y0,
            y1,
            y2,
            y3,
            m0,
            m1,
            m2,
            m3,
            m4,
            m5,
        ] = <[u8; 12 + EXTENT_BYTES]>::try_from(rest).unwrap_or_else(|_| corrupt("header"));
        let slots = Descriptor::decode(d.try_into().unwrap_or_else(|_| corrupt("header")));
        let plane = Plane::decode(root.try_into().unwrap_or_else(|_| corrupt("header")));
        // The record's extent stays in the header (see `migration_record`).
        let _ = (m0, m1, m2, m3, m4);
        let migration = if m5 & MIGRATING == 0 {
            Migration::Idle
        } else {
            Migration::UnderWay
        };
        let values = Width::new(u16::from_le_bytes([w0, w1])).map(|width| Values {
            plane,
            width,
            version: ValueVersion::new(version),
            migration,
        });
        let index = match u32::from_le_bytes([i0, i1, i2, i3]) {
            NO_INDEX if depth == 0 => Index::Empty,
            NO_INDEX => Index::Scanned(depth),
            DROPPED_INDEX => Index::Dropped,
            page => Index::Tree {
                page: PageId::new(page),
                depth,
                young: Young::from_raw(u32::from_le_bytes([y0, y1, y2, y3])),
            },
        };
        Self {
            slots,
            header: Some(header),
            values,
            index,
        }
    }

    /// What the list entry holds for this bucket.
    pub(crate) const fn stored(&self) -> Stored {
        match self.header {
            None => Stored::Plain(self.slots),
            Some(header) => Stored::Extended(header),
        }
    }

    /// Writes the header, if the bucket has one.
    pub(crate) fn write_header<M: Memory>(&self, store: &mut PageStore<M>) {
        let Some(header) = self.header else { return };
        let (plane, width, version) = self.values.map_or((Plane::Empty, 0, 0), |v| {
            (v.plane, v.width.get(), v.version.get())
        });
        let (page, depth, young) = match self.index {
            Index::Empty => (NO_INDEX, 0, NO_YOUNG),
            // The depth byte, unused without a tree, counts the scans.
            Index::Scanned(scans) => (NO_INDEX, scans, NO_YOUNG),
            Index::Dropped => (DROPPED_INDEX, 0, NO_YOUNG),
            Index::Tree { page, depth, young } => {
                (page.get(), depth, young.map_or(NO_YOUNG, Young::raw))
            }
        };
        let mut bytes = [0u8; HEADER_BYTES];
        let (d, rest) = bytes.split_at_mut(DESCRIPTOR_BYTES);
        let (root, rest) = rest.split_at_mut(ROOT_BYTES);
        d.copy_from_slice(&self.slots.encode());
        root.copy_from_slice(&plane.encode());
        let [w0, w1] = width.to_le_bytes();
        let [i0, i1, i2, i3] = page.to_le_bytes();
        let [y0, y1, y2, y3] = young.to_le_bytes();
        let (fields, _) = rest.split_at_mut(12);
        fields.copy_from_slice(&[w0, w1, i0, i1, i2, i3, depth, version, y0, y1, y2, y3]);
        // The migration record's place is written apart (see `set_migration_record`).
        store.write(header.offset(), bytes.get(..AT_MIGRATION).unwrap_or(&[]));
    }
}

const _: () = assert!(EXTENT_BYTES < LISTED_BYTES);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bucket::descriptor::Tiny;

    #[test]
    fn entries_round_trip_plain_and_valued() {
        let plain = Stored::Plain(Descriptor::Tiny(Tiny::EMPTY));
        let valued = Stored::Extended(Extent::whole(PageId::new(7)));
        for stored in [plain, valued] {
            assert_eq!(Stored::decode(stored.encode()), stored);
        }
    }
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// Any listed bytes decode to a list entry that encodes back to itself.
    #[kani::proof]
    fn list_entries_round_trip() {
        let bytes: [u8; LISTED_BYTES] = kani::any();
        let stored = Stored::decode(bytes);
        assert_eq!(Stored::decode(stored.encode()), stored);
    }
}
