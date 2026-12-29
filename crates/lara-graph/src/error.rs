//! Errors.

use core::fmt;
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
    /// A node named is not in the graph.
    UnknownNode,
    /// An edge's end is being deleted.
    Deleting,
    /// A node named is deleted.
    Deleted,
    /// A node was not being deleted ([`crate::low_level::LowLevelMut::begin_delete`]).
    NotDeleting,
    /// A node was not deleted ([`crate::Graph::reuse_node`]).
    NotDeleted,
    /// A value is not as wide as its label declares.
    WrongWidth,
    /// A value is not of the kind its label or property declares: a float where integers are
    /// kept, say.
    WrongKind,
    /// A node has edges of as many labels and directions as it can hold.
    TooManyKeys,
    /// A node has as many edges of one label and direction as it can hold.
    BucketFull,
    /// A node would have more labels than it keeps: 2047.
    TooManyLabels,
    /// A label's width cannot change: edges of it were added.
    LabelInUse,
    /// The graph's bytes are not what it wrote.
    Corrupt,
    /// A node already has edges of a label and direction the load would write.
    NotEmpty,
    /// A property was not declared ([`crate::low_level::LowLevelMut::declare_column`]).
    UndeclaredColumn,
    /// A property is declared with another width.
    ColumnWidthConflict,
    /// A bulk load names more edges than it numbers: `u32::MAX` or more.
    TooManyEdges,
}

/// Why [`crate::Graph::extend_with_edges`] stopped: the edge at `index` failed with `error`, and
/// the edges before it were added.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchError {
    index: usize,
    error: Error,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BatchError {
    /// The edge at `index` failed with `error`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_index() == index,
            r.spec_error() == error,
    ))]
    pub(crate) const fn new(index: usize, error: Error) -> Self {
        Self { index, error }
    }

    /// The index of the edge that failed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_index(),
    ))]
    #[must_use]
    pub const fn index(&self) -> usize {
        self.index
    }

    /// Why it failed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_error(),
    ))]
    #[must_use]
    pub const fn error(&self) -> Error {
        self.error
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl BatchError {
    /// The index of the edge that failed.
    pub closed spec fn spec_index(self) -> usize {
        self.index
    }

    /// Why it failed.
    pub closed spec fn spec_error(self) -> Error {
        self.error
    }
}

} // verus!

/// Why a memory could not be opened as a graph.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum OpenError {
    /// The memory does not start with a graph's header.
    NotAGraph,
    /// The header's fields contradict each other or the memory's size.
    Corrupt,
    /// [`crate::Graph::open_checked`] found the graph's bytes past the header inconsistent: a
    /// record, bucket, label list or index that is not right, two parts that share bytes, or an
    /// edge held at one end and not the other.
    Damaged,
    /// The memory holds a graph of another layout version, the one given.
    UnsupportedVersion(u8),
    /// [`crate::Graph::init`] found the memory empty and could not format it.
    Format(Error),
}

impl fmt::Display for OpenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotAGraph => f.write_str("the memory does not hold a graph"),
            Self::Corrupt => f.write_str("the graph's header is corrupt"),
            Self::Damaged => f.write_str("the graph's bytes are inconsistent"),
            Self::UnsupportedVersion(version) => {
                write!(
                    f,
                    "the graph is of layout version {version}, which this library does not read"
                )
            }
            Self::Format(error) => write!(f, "the empty memory could not be formatted: {error}"),
        }
    }
}

impl core::error::Error for OpenError {}

#[cfg(not(verus_keep_ghost))]
impl fmt::Display for BatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "edge {} of the batch failed: {}", self.index, self.error)
    }
}

#[cfg(not(verus_keep_ghost))]
impl core::error::Error for BatchError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// Why [`crate::Graph::load`] or [`crate::Graph::read_from`] gave no graph.
#[cfg(feature = "std")]
#[derive(Debug)]
#[non_exhaustive]
pub enum LoadError {
    /// The bytes could not be read.
    Io(std::io::Error),
    /// The bytes are not a graph's.
    Open(OpenError),
}

#[cfg(feature = "std")]
impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "the graph could not be read: {error}"),
            Self::Open(error) => write!(f, "the bytes read are no graph: {error}"),
        }
    }
}

#[cfg(all(feature = "std", not(verus_keep_ghost)))]
impl From<std::io::Error> for LoadError {
    fn from(error: std::io::Error) -> Self {
        Self::Io(error)
    }
}

#[cfg(all(feature = "std", not(verus_keep_ghost)))]
impl From<OpenError> for LoadError {
    fn from(error: OpenError) -> Self {
        Self::Open(error)
    }
}

#[cfg(feature = "std")]
impl core::error::Error for LoadError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Io(error) => Some(error),
            Self::Open(error) => Some(error),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutOfMemory(failed) => write!(f, "the memory could not grow: {failed}"),
            Self::AddressSpaceExhausted => f.write_str("the store's page ids are exhausted"),
            Self::NodeIdsExhausted => f.write_str("every node id is taken"),
            Self::UnknownNode => f.write_str("a node is not in the graph"),
            Self::Deleting => f.write_str("an edge's end is being deleted"),
            Self::Deleted => f.write_str("a node is deleted"),
            Self::NotDeleting => f.write_str("a node is not being deleted"),
            Self::NotDeleted => f.write_str("a node is not deleted"),
            Self::WrongWidth => f.write_str("a value is not as wide as its label declares"),
            Self::WrongKind => f.write_str("a value is not of the kind its label declares"),
            Self::TooManyKeys => {
                f.write_str("a node has edges of as many labels and directions as it can hold")
            }
            Self::BucketFull => {
                f.write_str("a node has as many edges of one label and direction as it can hold")
            }
            Self::TooManyLabels => f.write_str("a node would have more than 2047 labels"),
            Self::LabelInUse => f.write_str("edges of the label were added with another width"),
            Self::Corrupt => f.write_str("the graph's bytes are not what it wrote"),
            Self::NotEmpty => f.write_str("a node already has edges of a label the load adds"),
            Self::UndeclaredColumn => f.write_str("a column is not declared"),
            Self::ColumnWidthConflict => f.write_str("a column is declared with another width"),
            Self::TooManyEdges => f.write_str("a bulk load names u32::MAX edges or more"),
        }
    }
}

impl core::error::Error for Error {}

/// A backend could not grow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct GrowFailed {
    current_pages: u64,
    requested_pages: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl GrowFailed {
    /// Reports a failed request for `requested_pages` more pages on a backend of `current_pages`.
    #[must_use]
    pub const fn new(current_pages: u64, requested_pages: u64) -> Self {
        Self {
            current_pages,
            requested_pages,
        }
    }

    /// Size of the backend, in pages, when growth failed.
    #[must_use]
    pub const fn current_pages(&self) -> u64 {
        self.current_pages
    }

    /// Pages the failed request asked for.
    #[must_use]
    pub const fn requested_pages(&self) -> u64 {
        self.requested_pages
    }
}

impl fmt::Display for GrowFailed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "memory could not grow by {} pages from {} pages",
            self.requested_pages, self.current_pages
        )
    }
}

impl core::error::Error for GrowFailed {}
