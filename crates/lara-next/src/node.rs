//! Where a node is in its life, as the mark byte of its record ([`crate::record::MARK`]) says,
//! and its labels ([`label`]).

pub(crate) mod aside;
pub(crate) mod columns;
pub(crate) mod label;
pub(crate) mod listed;
pub(crate) mod postings;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The mark of a node being deleted. A live node's is 0, as a new record's bytes are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const DELETING: u8 = 1;

/// The mark of a deleted node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const DELETED: u8 = 2;

/// Where a node is in its life. Node ids are never reused.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NodeState {
    /// Takes and holds edges.
    Live,
    /// Being deleted: its edges are removed step by step and it takes no new ones.
    Deleting,
    /// Deleted: it has no edges and takes none.
    Deleted,
}

/// How far a step of deleting a node got.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Progress {
    /// The node has no edges left and is deleted.
    Done,
    /// The node has edges left: another step removes more.
    Remaining,
}

#[cfg(verus_keep_ghost)]
verus! {

impl NodeState {
    /// The state a node's mark records: any mark past the deleting one is deleted.
    pub(crate) open spec fn of_mark(mark: u8) -> Self {
        if mark == 0 {
            NodeState::Live
        } else if mark == 1 {
            NodeState::Deleting
        } else {
            NodeState::Deleted
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NodeState {
    /// The state a node's mark records.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == Self::of_mark(mark),
    ))]
    pub(crate) const fn of(mark: u8) -> Self {
        match mark {
            0 => Self::Live,
            DELETING => Self::Deleting,
            _ => Self::Deleted,
        }
    }

    /// The mark recording the state.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            Self::of_mark(r) == self,
    ))]
    pub(crate) const fn mark(self) -> u8 {
        match self {
            Self::Live => 0,
            Self::Deleting => DELETING,
            Self::Deleted => DELETED,
        }
    }
}
