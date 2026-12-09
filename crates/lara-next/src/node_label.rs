//! Node labels: each node's set of them, kept in its record while they fit (see `inline`).

mod inline;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A node label.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeLabel(u16);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NodeLabel {
    /// The node label numbered `id`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.number() == id,
    ))]
    #[must_use]
    pub const fn new(id: u16) -> Self {
        Self(id)
    }

    /// The label's number.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.number(),
    ))]
    #[must_use]
    pub const fn id(self) -> u16 {
        self.0
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl NodeLabel {
    /// The label's number.
    pub closed spec fn number(self) -> u16 {
        self.0
    }
}

} // verus!
