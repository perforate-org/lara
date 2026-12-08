//! Errors.

use core::fmt;
use lara_graph::GrowFailed;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Why a write changed nothing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The memory could not grow by the pages the write needed.
    OutOfMemory(GrowFailed),
    /// The write needed pages past the last a page id can name (16 TiB).
    AddressSpaceExhausted,
    /// Every node id is taken.
    NodeIdsExhausted,
}

/// Why a memory could not be opened as a graph.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum OpenError {
    /// The memory does not start with a graph's header.
    NotAGraph,
    /// The header's fields contradict each other or the memory's size.
    Corrupt,
}

impl fmt::Display for OpenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotAGraph => f.write_str("the memory does not hold a graph"),
            Self::Corrupt => f.write_str("the graph's header is corrupt"),
        }
    }
}

impl core::error::Error for OpenError {}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutOfMemory(failed) => write!(f, "the memory could not grow: {failed}"),
            Self::AddressSpaceExhausted => f.write_str("the store's page ids are exhausted"),
            Self::NodeIdsExhausted => f.write_str("every node id is taken"),
        }
    }
}

impl core::error::Error for Error {}
