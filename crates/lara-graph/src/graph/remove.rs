//! Removing edges and nodes, and the shrinking each removal does: a bucket that holds few
//! edges moves to a smaller place, and one that holds none leaves its node's record.

mod among;
mod between;
mod delete;
mod end;
mod reuse;
mod shrink;
mod unlink;

#[cfg(verus_keep_ghost)]
pub use crate::bucket::values_in;
#[cfg(verus_keep_ghost)]
pub use among::{all_wide, left_of, unjoined_carrying, without_carrying};
#[cfg(verus_keep_ghost)]
pub use between::{between, unjoined, without};
#[cfg(verus_keep_ghost)]
pub use delete::{none_at, shrunk_at};
pub(super) use shrink::Left;
#[cfg(verus_keep_ghost)]
pub(super) use shrink::lemma_kept_all;
