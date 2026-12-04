//! How a graph's node records hold its nodes' label buckets (see `record` for the bytes and
//! `label_bucket_list` for what an inline list holds).

/// How a graph's node records hold its nodes' label buckets: chosen when the graph is formatted
/// ([`crate::Graph::format_with`]), kept for its life.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum RecordLayout {
    /// Eight bytes a node; every node's buckets are listed in the page store, so finding one
    /// reads the record, then the list. The least memory for a graph whose nodes have buckets of
    /// several labels.
    #[default]
    Compact,
    /// 24 bytes a node; a node whose buckets are at most two of one label, out and in say,
    /// keeps them in its record, so finding one reads the record alone, and the list they would
    /// take is not allocated. Less memory and fewer reads for a graph of few edge labels; for one
    /// whose nodes have several, the wider records only add memory.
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

    /// The layout `code` names.
    pub(crate) const fn of_code(code: u8) -> Option<Self> {
        match code {
            0 => Some(Self::Compact),
            1 => Some(Self::Inline),
            _ => None,
        }
    }
}
