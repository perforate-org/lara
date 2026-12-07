//! How a graph's node records hold its nodes' label buckets (see `record` for the bytes and
//! `label_bucket_list` for what an inline list holds). A graph's layout is a type parameter
//! ([`crate::Graph`]'s `L`), so that each layout's record reads compile without the other's
//! branches.

/// How a graph's node records hold its nodes' label buckets: [`Compact`] or [`Inline`], a type
/// parameter of [`crate::Graph`], written into the nodes memory when the graph is formatted and
/// checked when it is opened.
pub trait Layout: sealed::Sealed + Copy + Eq + core::fmt::Debug + Send + Sync + 'static {}

/// Eight bytes a node; every node's buckets are listed in the page store, so finding one reads
/// the record, then the list. The least memory for a graph whose nodes have buckets of several
/// labels.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Compact {}

/// 24 bytes a node; a node whose buckets are at most two of one label, out and in say, keeps them
/// in its record, so finding one reads the record alone, and the list they would take is not
/// allocated. Less memory and fewer reads for a graph of few edge labels; for one whose nodes
/// have several, the wider records only add memory. The default.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Inline {}

impl Layout for Compact {}

impl Layout for Inline {}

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

    /// No entries: a compact record's, which holds none.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum NoEntries {}

    /// Which keys a node's list in the page store holds, a bit a label (its id modulo 32) and
    /// direction, kept in the room an [`super::Inline`] record's reference leaves beside the
    /// list's: a lookup of a key whose bit is clear reads no list, and one whose list the map
    /// holds exactly reads only the key's entry (`label_bucket_list::probe`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct LabelFilter([u32; 4]);

    impl LabelFilter {
        pub(crate) const fn new(bits: [u32; 4]) -> Self {
            Self(bits)
        }

        pub(crate) const fn bits(self) -> [u32; 4] {
            self.0
        }
    }

    /// No filter: a compact record has no room for one, and admits every label.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct NoFilter;

    /// A [`super::Layout`] as a value, which the record and list code branch on: each graph's is a
    /// constant, so the branches fold away.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum RecordLayout {
        /// [`super::Compact`].
        Compact,
        /// [`super::Inline`].
        Inline,
    }

    /// Only this crate's layouts: the record code knows each.
    pub trait Sealed {
        /// The layout as the code reads it.
        const LAYOUT: RecordLayout;

        /// What a record of the layout holds of its node's buckets: [`InlineRef`], or
        /// [`NoEntries`] for [`super::Compact`], so that its lists are no larger than a reference
        /// to the page store. Larger lists cost the IC's compact graphs a quarter more
        /// instructions an edge insert: every record and list is copied whole.
        type Entries: Copy + Eq + core::fmt::Debug + 'static;

        /// The entries `entries` holds.
        fn held(entries: Self::Entries) -> InlineRef;

        /// `entries`, when the layout's records hold entries.
        fn entries(entries: InlineRef) -> Option<Self::Entries>;

        /// What a record of the layout keeps of the labels its list in the page store holds:
        /// [`LabelFilter`], or [`NoFilter`] for [`super::Compact`].
        type Filter: Copy + Eq + core::fmt::Debug + 'static;

        /// The filter of `bits`, as far as the layout keeps one.
        fn filter(bits: [u32; 4]) -> Self::Filter;

        /// The keys' bits `filter` admits: all of them for a layout without a filter.
        fn filter_bits(filter: Self::Filter) -> [u32; 4];
    }

    impl Sealed for super::Compact {
        const LAYOUT: RecordLayout = RecordLayout::Compact;

        type Entries = NoEntries;

        fn held(entries: NoEntries) -> InlineRef {
            match entries {}
        }

        fn entries(_: InlineRef) -> Option<NoEntries> {
            None
        }

        type Filter = NoFilter;

        fn filter(_: [u32; 4]) -> NoFilter {
            NoFilter
        }

        fn filter_bits(_: NoFilter) -> [u32; 4] {
            [u32::MAX; 4]
        }
    }

    impl Sealed for super::Inline {
        const LAYOUT: RecordLayout = RecordLayout::Inline;

        type Entries = InlineRef;

        fn held(entries: InlineRef) -> InlineRef {
            entries
        }

        fn entries(entries: InlineRef) -> Option<InlineRef> {
            Some(entries)
        }

        type Filter = LabelFilter;

        fn filter(bits: [u32; 4]) -> LabelFilter {
            LabelFilter::new(bits)
        }

        fn filter_bits(filter: LabelFilter) -> [u32; 4] {
            filter.bits()
        }
    }
}

pub(crate) use sealed::{INLINE_REF_BYTES, InlineRef, RecordLayout};

/// What a record of layout `L` keeps of the labels its list in the page store holds.
pub(crate) type FilterOf<L> = <L as sealed::Sealed>::Filter;

/// The filter of `bits` in layout `L`.
pub(crate) fn filter_of<L: Layout>(bits: [u32; 4]) -> FilterOf<L> {
    <L as sealed::Sealed>::filter(bits)
}

/// The key bits `filter` admits, every one in a layout without a filter.
pub(crate) fn filter_bits<L: Layout>(filter: FilterOf<L>) -> [u32; 4] {
    <L as sealed::Sealed>::filter_bits(filter)
}

/// The inline entries `entries`, a record of layout `L`'s.
pub(crate) fn held_entries<L: Layout>(entries: EntriesOf<L>) -> InlineRef {
    <L as sealed::Sealed>::held(entries)
}

/// `entries` as a record of layout `L` holds them, if it holds entries.
pub(crate) fn entries_of<L: Layout>(entries: InlineRef) -> Option<EntriesOf<L>> {
    <L as sealed::Sealed>::entries(entries)
}

/// What a record of layout `L` holds of its node's buckets.
pub(crate) type EntriesOf<L> = <L as sealed::Sealed>::Entries;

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
