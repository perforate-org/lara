//! How a graph's node records hold its nodes' label buckets (see `record` for the bytes and
//! `label_bucket_list` for what an inline list holds). A graph's layout is a type parameter
//! ([`crate::Graph`]'s `L`), so that each layout's record reads compile without the other's
//! branches.

/// How a graph's node records hold its nodes' label buckets: [`Compact`] or [`Inline`], a type
/// parameter of [`crate::Graph`], written into the nodes memory when the graph is formatted and
/// checked when it is opened.
pub trait Layout: sealed::Sealed + 'static {
    /// The layout as the code reads it.
    #[doc(hidden)]
    const LAYOUT: RecordLayout;
}

/// Eight bytes a node; every node's buckets are listed in the page store, so finding one reads
/// the record, then the list. The least memory for a graph whose nodes have buckets of several
/// labels; the default.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Compact {}

/// 24 bytes a node; a node whose buckets are at most two of one label, out and in say, keeps them
/// in its record, so finding one reads the record alone, and the list they would take is not
/// allocated. Less memory and fewer reads for a graph of few edge labels; for one whose nodes
/// have several, the wider records only add memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Inline {}

impl Layout for Compact {
    const LAYOUT: RecordLayout = RecordLayout::Compact;
}

impl Layout for Inline {
    const LAYOUT: RecordLayout = RecordLayout::Inline;
}

mod sealed {
    /// Only this crate's layouts: the record code knows each.
    pub trait Sealed {}
    impl Sealed for super::Compact {}
    impl Sealed for super::Inline {}
}

/// A [`Layout`] as a value, which the record and list code branch on: each graph's is a
/// constant, so the branches fold away.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecordLayout {
    /// [`Compact`].
    Compact,
    /// [`Inline`].
    Inline,
}

impl RecordLayout {
    /// Every layout, for tests that cover each.
    #[cfg(test)]
    pub(crate) const ALL: [Self; 2] = [Self::Compact, Self::Inline];

    /// The layout's code in the nodes memory's header.
    pub(crate) const fn code(self) -> u8 {
        match self {
            Self::Compact => 0,
            Self::Inline => 1,
        }
    }
}
