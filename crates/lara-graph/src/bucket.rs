//! One label bucket: [`LabelBucket`], named by its [`LabelBucketKey`], and its storage: its
//! descriptor, its slots in a run or pages, its value plane, its target index, the header that
//! ties them, and compaction. Knows nothing of nodes or graphs.

pub(crate) mod compact;
pub(crate) mod descriptor;
pub(crate) mod mixed;
pub(crate) mod paged;
pub(crate) mod rank;
pub(crate) mod slots;
pub(crate) mod stored;
pub(crate) mod target_index;
pub(crate) mod values;

use crate::bucket::descriptor::Descriptor;
use crate::bucket::target_index::{Root, Young};
use crate::bucket::values::Plane;
use crate::id::{Direction, EdgeLabel, EdgeRef, ValueVersion, Width};
use crate::store::page_store::{Extent, PageId};

/// Which label bucket of a node: a label in one direction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct LabelBucketKey {
    pub(crate) label: EdgeLabel,
    pub(crate) direction: Direction,
}

impl LabelBucketKey {
    /// The key of the bucket that holds `half`.
    pub(crate) const fn of(half: EdgeRef) -> Self {
        Self {
            label: half.label(),
            direction: half.direction(),
        }
    }

    /// The key of the bucket that holds the other halves of this one's edges.
    pub(crate) const fn opposite(self) -> Self {
        Self {
            label: self.label,
            direction: self.direction.opposite(),
        }
    }
}

/// A label's values: their width and the version of their layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Schema {
    pub(crate) width: Width,
    pub(crate) version: ValueVersion,
}

/// A bucket's values: the plane, the width, and the value version they were written in: whole in
/// a header, its low three bits beside a run's slots ([`Plane::Beside`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Values {
    pub(crate) plane: Plane,
    pub(crate) width: Width,
    pub(crate) version: ValueVersion,
    /// Whether a `migrate_values` is under way: its record is in the header (see
    /// `bucket::stored`), kept out of here so that a bucket stays as small to copy as before.
    pub(crate) migration: Migration,
}

/// Whether a bucket's values are being migrated (see `edge::migrate`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Migration {
    Idle,
    UnderWay,
}

impl Values {
    /// Whether they are in `current`, their label's version.
    pub(crate) fn is_current(&self, current: ValueVersion) -> bool {
        if matches!(self.plane, Plane::Beside { .. }) {
            self.version.get() == current.low_bits()
        } else {
            self.version == current
        }
    }

    /// Their whole version, `current` being their label's: beside a run's slots, the latest with
    /// their low bits.
    pub(crate) fn version_given(&self, current: ValueVersion) -> ValueVersion {
        if matches!(self.plane, Plane::Beside { .. }) {
            current.latest_with_low_bits(self.version.get())
        } else {
            self.version
        }
    }
}

/// A bucket's target index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Index {
    /// No postings: a bucket too small for an index, or a paged one whose complete blocks hold
    /// no live edges.
    Empty,
    /// The tree of postings, and the young part holding the latest blocks' entries apart from it
    /// (`target_index::young`).
    /// Its fields are the root's, held apart so that the index fits 12 bytes.
    Tree {
        page: PageId,
        depth: u8,
        young: Option<Young>,
    },
    /// Released while its node is being deleted, as all its edges are going: lookups scan the bucket.
    Dropped,
    /// None yet in a paged bucket below the threshold, whose removals have scanned it this many
    /// times: at [`SCANS_BEFORE_INDEX`] the next one builds its index instead.
    Scanned(u8),
}

/// Removals that scan a paged bucket below the threshold before one builds its index: building
/// costs about as much as this many scans (rent or buy), so a bucket that loses a few edges never
/// pays for an index, and one that keeps losing them pays at most about twice the best.
/// Tests build after two, so that their small hubs reach the build.
pub(crate) const SCANS_BEFORE_INDEX: u8 = crate::store::scale::Scale::pick(2, 32);

impl Index {
    /// The tree, if there is one.
    pub(crate) const fn tree(self) -> Option<Root> {
        match self {
            Self::Tree { page, depth, .. } => Some(Root { page, depth }),
            Self::Empty | Self::Dropped | Self::Scanned(_) => None,
        }
    }

    /// The young part, if there is one.
    pub(crate) const fn young(self) -> Option<Young> {
        match self {
            Self::Tree { young, .. } => young,
            Self::Empty | Self::Dropped | Self::Scanned(_) => None,
        }
    }

    /// The index holding `root` and no young part.
    pub(crate) const fn of(root: Option<Root>) -> Self {
        match root {
            Some(root) => Self::with_young(root, None),
            None => Self::Empty,
        }
    }

    /// The index holding `root` and `young`.
    pub(crate) const fn with_young(root: Root, young: Option<Young>) -> Self {
        Self::Tree {
            page: root.page,
            depth: root.depth,
            young,
        }
    }
}

/// A label bucket resolved from its label bucket list entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LabelBucket {
    pub(crate) slots: Descriptor,
    /// The header, while the bucket has values in a plane or an index.
    pub(crate) header: Option<Extent>,
    /// Values in a value plane; values beside a run's slots are not here (see [`Self::cells`]).
    pub(crate) values: Option<Values>,
    pub(crate) index: Index,
}

impl LabelBucket {
    /// The end of the positions the index covers; `None` when lookups scan the whole bucket (too
    /// small for an index, or its index dropped).
    pub(crate) fn indexed(&self) -> Option<u32> {
        self.indexed_with(&self.slots)
    }

    /// [`Self::indexed`] with `slots` for the bucket's: a tree, built at the threshold or for
    /// lookups below it, covers the complete blocks; with none, the bucket is indexed from the
    /// threshold on.
    pub(crate) fn indexed_with(&self, slots: &Descriptor) -> Option<u32> {
        match self.index {
            Index::Dropped => None,
            Index::Tree { .. } => slots.blocks_end(),
            Index::Empty | Index::Scanned(_) => slots.indexed_end(),
        }
    }

    /// The end of the complete blocks of a paged bucket below the threshold that has no index
    /// and has not dropped one: one that an index built for lookups would cover.
    #[inline]
    pub(crate) fn unindexed_blocks(&self) -> Option<u32> {
        match (self.index, self.slots) {
            (Index::Empty | Index::Scanned(_), Descriptor::Paged(_))
                if self.slots.indexed_end().is_none() =>
            {
                self.slots.blocks_end()
            }
            _ => None,
        }
    }

    /// A bucket with only slots.
    pub(crate) const fn plain(slots: Descriptor) -> Self {
        Self {
            slots,
            header: None,
            values: None,
            index: Index::Empty,
        }
    }

    /// The bucket's values: beside a run's slots, or in the value plane its header holds.
    pub(crate) fn cells(&self) -> Option<Values> {
        match self.slots {
            Descriptor::Run(run) => run.values.map_or(self.values, |beside| {
                Some(Values {
                    plane: Plane::beside(run.extent.page(), run.cells_offset(), run.stored),
                    width: beside.width,
                    version: ValueVersion::new(beside.version),
                    migration: Migration::Idle,
                })
            }),
            Descriptor::Tiny(_) | Descriptor::Paged(_) | Descriptor::Mixed(_) => self.values,
        }
    }

    /// Records the plane a value write left: values beside a run's slots never move.
    pub(crate) fn set_plane(&mut self, plane: Plane) {
        if let Some(values) = self.values.as_mut() {
            values.plane = plane;
        }
    }

    /// Whether the bucket needs a header: it is paged (a list entry has no room for it), or it
    /// has values in a plane or an index.
    pub(crate) const fn extended(&self) -> bool {
        matches!(self.slots, Descriptor::Paged(_))
            || self.values.is_some()
            || !matches!(self.index, Index::Empty | Index::Scanned(_))
    }
}

/// Pages one half can take from the edge store: its slots, a header, the target index's change,
/// and for a label with a width, a run replacing a tiny bucket and the value's write.
pub(crate) fn pages_per_half(width: Option<Width>) -> u32 {
    slots::PAGES_PER_INSERT
        + 1
        + target_index::PAGES_PER_CHANGE
        + width.map_or(0, |_| 1 + values::PAGES_PER_WRITE)
}

/// The result of an update that runs within reserved memory: [`pages_per_half`] and the other
/// reservations cover it, so running out is a bug.
pub(crate) fn reserved<T, E>(result: Result<T, E>) -> T {
    result.unwrap_or_else(|_| crate::store::corrupt::reservation_exceeded())
}

// A bucket is passed by value along the read and insert paths: past 64 bytes, wasm moves it with
// `memory.copy`, several times dearer on the IC.
const _: () = assert!(size_of::<Index>() <= 12);
const _: () = assert!(size_of::<LabelBucket>() <= 60);
