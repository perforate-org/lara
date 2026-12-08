//! What names a bucket of edges: a label, a direction, and the width of the values its edges
//! carry.

/// How many labels a graph can name: the header's label table has a byte for each.
pub const LABELS: u16 = 2048;

/// The widest value an edge can carry, in bytes. Wider properties belong in the key-value store
/// beside the graph.
pub const MAX_WIDTH: u8 = 16;

/// A node's id: nodes are numbered from 0 in the order they were added.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(u32);

impl NodeId {
    /// The node numbered `index`.
    #[must_use]
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// The node's number.
    #[must_use]
    pub const fn index(self) -> u32 {
        self.0
    }
}

/// An edge label, below [`LABELS`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Label(u16);

impl Label {
    /// The label numbered `id`, if it is below [`LABELS`].
    #[must_use]
    pub const fn new(id: u16) -> Option<Self> {
        if id < LABELS { Some(Self(id)) } else { None }
    }

    /// The label's number.
    #[must_use]
    pub const fn id(self) -> u16 {
        self.0
    }

    /// The label's place in the label table.
    pub(crate) fn index(self) -> usize {
        usize::from(self.0)
    }
}

/// Which end of an edge a bucket lists: a node's out-edges list their targets, its in-edges
/// their sources.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
    /// Edges leaving the node.
    Out,
    /// Edges entering the node.
    In,
}

impl Direction {
    /// The bit a bucket's head records.
    pub(crate) const fn bit(self) -> u8 {
        match self {
            Self::Out => 0,
            Self::In => 1,
        }
    }

    /// The direction a head's bit records.
    pub(crate) const fn of_bit(bit: u8) -> Self {
        if bit & 1 == 0 { Self::Out } else { Self::In }
    }
}

/// The bytes each edge of a label carries, 0 to [`MAX_WIDTH`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Width(u8);

impl Width {
    /// No value.
    pub const NONE: Self = Self(0);

    /// The width of `bytes` bytes, if it is at most [`MAX_WIDTH`].
    #[must_use]
    pub const fn new(bytes: u8) -> Option<Self> {
        if bytes <= MAX_WIDTH {
            Some(Self(bytes))
        } else {
            None
        }
    }

    /// The width in bytes.
    #[must_use]
    pub const fn bytes(self) -> u8 {
        self.0
    }

    /// The width in bytes, as a length.
    pub(crate) fn len(self) -> usize {
        usize::from(self.0)
    }

    /// Bytes per edge in a bucket: the target and the value.
    pub(crate) fn stride(self) -> usize {
        4 + usize::from(self.0)
    }
}

/// A bucket's key: the label and direction it lists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Key {
    label: Label,
    direction: Direction,
}

impl Key {
    /// The key of `label`'s edges in `direction`.
    pub(crate) const fn new(label: Label, direction: Direction) -> Self {
        Self { label, direction }
    }

    /// The label.
    pub(crate) const fn label(self) -> Label {
        self.label
    }

    /// The direction.
    pub(crate) const fn direction(self) -> Direction {
        self.direction
    }
}
