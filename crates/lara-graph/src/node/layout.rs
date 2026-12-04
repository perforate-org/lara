//! How a graph's node records hold its nodes' label buckets (see `record` for the bytes and
//! `label_bucket_list` for what an inline list holds). A graph's layout is a type parameter
//! ([`crate::Graph`]'s `L`), so that each layout's record reads compile without the other's
//! branches.

/// How a graph's node records hold its nodes' label buckets: [`Compact`] or [`Inline`], a type
/// parameter of [`crate::Graph`], written into the nodes memory when the graph is formatted and
/// checked when it is opened.
pub trait Layout: sealed::Sealed + Copy + Eq + core::fmt::Debug + 'static {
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
    /// Bytes of the entries a record of the [`super::Inline`] layout holds, as its list
    /// reference keeps them: the count, then the entries (see `label_bucket_list::inline`).
    pub(crate) const INLINE_REF_BYTES: usize = 23;

    /// The entries an [`super::Inline`] record holds, as its reference's bytes.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct InlineRef([u8; INLINE_REF_BYTES]);

    impl InlineRef {
        pub(crate) const fn new(bytes: [u8; INLINE_REF_BYTES]) -> Self {
            Self(bytes)
        }

        pub(crate) const fn bytes(self) -> [u8; INLINE_REF_BYTES] {
            self.0
        }
    }

    /// What a record holds of its node's buckets: [`InlineRef`], or [`NoEntries`] in a layout
    /// whose records hold none, so that its lists are no larger than a reference to the page
    /// store. Larger lists cost the IC's compact graphs a quarter more instructions an edge
    /// insert: every record and list is copied whole.
    pub trait RecordEntries: Copy + Eq + core::fmt::Debug + 'static {
        /// The entries.
        fn held(self) -> InlineRef;

        /// `entries`, when the layout's records hold entries.
        fn of(entries: InlineRef) -> Option<Self>;
    }

    /// No entries: a compact record's, which holds none.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum NoEntries {}

    impl RecordEntries for NoEntries {
        fn held(self) -> InlineRef {
            match self {}
        }

        fn of(_: InlineRef) -> Option<Self> {
            None
        }
    }

    impl RecordEntries for InlineRef {
        fn held(self) -> InlineRef {
            self
        }

        fn of(entries: InlineRef) -> Option<Self> {
            Some(entries)
        }
    }

    /// Only this crate's layouts: the record code knows each.
    pub trait Sealed {
        /// What a record of the layout holds of its node's buckets: nothing for [`super::Compact`],
        /// so that its lists stay as small as its records.
        type Entries: RecordEntries;
    }
    impl Sealed for super::Compact {
        type Entries = NoEntries;
    }
    impl Sealed for super::Inline {
        type Entries = InlineRef;
    }
}

pub(crate) use sealed::{INLINE_REF_BYTES, InlineRef, RecordEntries};

/// What a record of layout `L` holds of its node's buckets.
pub(crate) type EntriesOf<L> = <L as sealed::Sealed>::Entries;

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
