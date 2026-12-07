//! How a [`LabelBucket`] is stored in its label bucket list entry: a plain descriptor, or a
//! header for a bucket with more to it.
//!
//! A list entry's 10 bytes after its key hold a listed [`Descriptor`] for a plain bucket: a tiny one,
//! or a run, including one that keeps its values beside its slots (see `descriptor`). A paged
//! bucket, and one whose values are in a value plane (a run too large for its values beside it,
//! or one of a label with wide values; never tiny: two inline slots leave no room for them), holds
//! `Extended`: the extent of a 32-byte header in the page store with the full slot descriptor, the
//! value plane's root and width, and the target index's root (or a mark that it was dropped while
//! the node is deleted). Plain buckets pay nothing; an extended one costs one more 32-byte read,
//! which a paged bucket's scan of at least a page of slots does not notice.
//!
//! While a `migrate_values` runs, the header's plane root holds its record instead (kind 3, see
//! `bucket::values`), and the record the plane reads still use: a migrating bucket's header read
//! reads the record too.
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
//! A 32-byte extent in the bucket store.
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Full slot descriptor            ↕ 14 bytes
//! ---------------------------------------- <- Offset 14
//! Value plane root, or the        ↕ 6 bytes
//!   migration record's extent
//! ---------------------------------------- <- Offset 20
//! Value width; 0 for none         ↕ 2 bytes
//! ----------------------------------------
//! Target index root page          ↕ 4 bytes       (u32::MAX none, u32::MAX - 1 dropped)
//! ----------------------------------------
//! Target index depth              ↕ 1 byte
//! ----------------------------------------
//! Value version                   ↕ 1 byte        (see `crate::ValueVersion`)
//! ----------------------------------------
//! Young index directory half page ↕ 4 bytes       (0 for none; see `target_index::young`)
//! ----------------------------------------
//! ```

use crate::bucket::descriptor::{
    DESCRIPTOR_BYTES, Descriptor, KIND_HEADER, KIND_SHIFT, LISTED_BYTES, listed_kind,
};
use crate::bucket::target_index::Young;
use crate::bucket::values::{KIND_NO_PLANE, Plane, ROOT_BYTES, root_kind, with_root_kind};
use crate::bucket::{Index, LabelBucket, Migration, Values};
use crate::id::{ValueVersion, Width};
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::{ByteClass, EXTENT_BYTES, Extent, PageId, PageStore, Pages};
use crate::store::units::ByteOffset;

/// Bytes of a header: descriptor, plane root, width (0 for none), index root page (`u32::MAX`
/// for none), depth, value version and young directory half page.
const HEADER_BYTES: usize = DESCRIPTOR_BYTES + ROOT_BYTES + 2 + 4 + 1 + 1 + 4;
/// Where in a header the plane root, or the migration record, is.
const AT_ROOT: usize = DESCRIPTOR_BYTES;
/// Where in a header the fields after the plane root are.
const AT_FIELDS: usize = AT_ROOT + ROOT_BYTES;

/// The record of the migration under way in the bucket `header` heads, if any.
pub(crate) fn migration_record<M: Memory>(view: &Pages<'_, M>, header: Extent) -> Option<Extent> {
    let bytes: [u8; ROOT_BYTES] = view.read_array(root_at(header));
    (root_kind(bytes) == KIND_NO_PLANE).then(|| Extent::decode(bytes))
}

/// Points `header` at `record`, the migration starting in its bucket, in place of the plane root:
/// the record holds that root until the migration ends, when the header is written whole again.
pub(crate) fn set_migration_record<M: Memory>(
    store: &mut PageStore<M>,
    header: Extent,
    record: Extent,
) {
    store.write(
        root_at(header),
        &with_root_kind(record.encode(), KIND_NO_PLANE),
    );
}

fn root_at(header: Extent) -> ByteOffset {
    let within = u64::try_from(AT_ROOT).unwrap_or(0);
    ByteOffset::new(header.offset().get() + within)
}
const NO_INDEX: u32 = u32::MAX;
/// No young part (see `Young::raw`).
const NO_YOUNG: u32 = 0;
const DROPPED_INDEX: u32 = u32::MAX - 1;
/// The class headers are allocated in.
pub(crate) const HEADER_CLASS: ByteClass = ByteClass::B32;
const _: () = assert!(HEADER_BYTES == 32);

/// A list entry's 10 bytes after its key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stored {
    Plain(Descriptor),
    Extended(Extent),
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
        }
    }

    /// The descriptor the entry stands for: in the entry, or in the header it points to.
    #[inline]
    pub(crate) fn slots<M: Memory>(self, edges: &Pages<'_, M>) -> Descriptor {
        match self {
            Self::Plain(slots) => slots,
            Self::Extended(header) => header_slots(edges, header),
        }
    }

    /// The extent a scan reads first: the header, or a run's slots; none for a tiny bucket, whose
    /// slots are in the entry.
    pub(crate) fn first_extent(self) -> Option<Extent> {
        match self {
            Self::Extended(header) => Some(header),
            Self::Plain(Descriptor::Run(run)) => Some(run.extent),
            Self::Plain(Descriptor::Tiny(_) | Descriptor::Paged(_)) => None,
        }
    }

    /// Inlined off wasm only: natively it saves a bucket read about 7 instructions of 228, while
    /// on the IC, inlined into every lookup, it cost reads 2-23 % (`degree_absent_label_1024`).
    #[cfg_attr(not(target_family = "wasm"), inline)]
    pub(crate) fn decode(bytes: [u8; LISTED_BYTES]) -> Self {
        if listed_kind(&bytes) == KIND_HEADER {
            let [.., e0, e1, e2, e3, e4, e5] = bytes;
            Self::Extended(Extent::decode([e0, e1, e2, e3, e4, e5]))
        } else {
            Self::Plain(Descriptor::decode_listed(bytes))
        }
    }
}

/// The descriptor in the header at `header`. Kept out of line: inlined into every caller of
/// [`Stored::slots`], the header read made a plain bucket's path costlier too.
#[inline(never)]
fn header_slots<M: Memory>(edges: &Pages<'_, M>, header: Extent) -> Descriptor {
    Descriptor::decode(edges.read_array(header.offset()))
}

/// The bucket as its list entry and header store it.
impl LabelBucket {
    /// Reads an extended bucket's header (one read of its bytes); a plain one needs nothing.
    pub(crate) fn resolve<M: Memory>(view: &Pages<'_, M>, stored: Stored) -> Self {
        match stored {
            Stored::Plain(slots) => Self::plain(slots),
            Stored::Extended(header) => Self::read_header(view, header),
        }
    }

    /// The extended bucket whose header is at `header`.
    #[inline(never)]
    fn read_header<M: Memory>(view: &Pages<'_, M>, header: Extent) -> Self {
        let bytes: [u8; HEADER_BYTES] = view.read_array(header.offset());
        let (d, rest) = bytes.split_at(DESCRIPTOR_BYTES);
        let (root, rest) = rest.split_at(ROOT_BYTES);
        let [w0, w1, i0, i1, i2, i3, depth, version, y0, y1, y2, y3] =
            <[u8; 12]>::try_from(rest).unwrap_or_else(|_| corrupt("header"));
        let slots = Descriptor::decode(d.try_into().unwrap_or_else(|_| corrupt("header")));
        let root: [u8; ROOT_BYTES] = root.try_into().unwrap_or_else(|_| corrupt("header"));
        let (plane, migration) = if root_kind(root) == KIND_NO_PLANE {
            (old_plane(view, Extent::decode(root)), Migration::UnderWay)
        } else {
            (Plane::decode(root), Migration::Idle)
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
        let (root, fields) = rest.split_at_mut(ROOT_BYTES);
        d.copy_from_slice(&self.slots.encode());
        root.copy_from_slice(&plane.encode());
        let [w0, w1] = width.to_le_bytes();
        let [i0, i1, i2, i3] = page.to_le_bytes();
        let [y0, y1, y2, y3] = young.to_le_bytes();
        fields.copy_from_slice(&[w0, w1, i0, i1, i2, i3, depth, version, y0, y1, y2, y3]);
        if self
            .values
            .is_some_and(|v| v.migration == Migration::UnderWay)
        {
            // The plane root's place points at the migration's record (see
            // `set_migration_record`): the rest is written around it.
            let (head, tail) = bytes.split_at(AT_ROOT);
            store.write(header.offset(), head);
            let at = u64::try_from(AT_FIELDS).unwrap_or(0);
            store.write(
                ByteOffset::new(header.offset().get() + at),
                tail.get(ROOT_BYTES..).unwrap_or(&[]),
            );
        } else {
            store.write(header.offset(), &bytes);
        }
    }
}

/// The plane a migration's reads still use, as its record at `record` holds it (see
/// `store::migrate`). Out of line: only a migrating bucket's header read takes it.
#[cold]
#[inline(never)]
fn old_plane<M: Memory>(view: &Pages<'_, M>, record: Extent) -> Plane {
    let at = u64::try_from(OLD_PLANE_AT).unwrap_or(0);
    Plane::decode(view.read_array(ByteOffset::new(record.offset().get() + at)))
}

/// Where a migration record holds the plane its bucket's reads use (see `store::migrate`).
pub(crate) const OLD_PLANE_AT: usize = 13;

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

    /// Any ten bytes but a paged kind's decode to a list entry that encodes back to itself.
    #[kani::proof]
    fn list_entries_round_trip() {
        let bytes: [u8; LISTED_BYTES] = kani::any();
        kani::assume(listed_kind(&bytes) != 2);
        let stored = Stored::decode(bytes);
        assert_eq!(Stored::decode(stored.encode()), stored);
    }
}
