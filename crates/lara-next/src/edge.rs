//! What names a bucket of edges: a label, a direction, and the width of the values its edges
//! carry.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How many labels a graph can name: the header's label table has a byte for each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LABELS: u16 = 2048;

/// The widest value an edge can carry, in bytes. Wider properties belong in the key-value store
/// beside the graph.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_WIDTH: u8 = 16;

/// A node's id: nodes are numbered from 0 in the order they were added.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(u32);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NodeId {
    /// The node numbered `index`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.number() == index,
    ))]
    #[must_use]
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// The node's number.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.number(),
    ))]
    #[must_use]
    pub const fn index(self) -> u32 {
        self.0
    }
}

/// An edge label, below [`LABELS`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Label(u16);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Label {
    /// The label numbered `id`, if it is below [`LABELS`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(l) ==> l.number() == id,
            r is Some <==> id < LABELS,
    ))]
    #[must_use]
    pub const fn new(id: u16) -> Option<Self> {
        if id < LABELS { Some(Self(id)) } else { None }
    }

    /// The label's number.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.number(),
            r < LABELS,
    ))]
    #[must_use]
    pub const fn id(self) -> u16 {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&self);
        }
        self.0
    }

    /// The label's place in the label table.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.number(),
    ))]
    pub(crate) fn index(self) -> usize {
        usize::from(self.0)
    }
}

/// Which end of an edge a bucket lists: a node's out-edges list their targets, its in-edges
/// their sources.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
    /// Edges leaving the node.
    Out,
    /// Edges entering the node.
    In,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Direction {
    /// The bit a bucket's head records.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.bit_of(),
    ))]
    pub(crate) const fn bit(self) -> u8 {
        match self {
            Self::Out => 0,
            Self::In => 1,
        }
    }

    /// The direction a head's bit records.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.bit_of() == bit & 1,
    ))]
    pub(crate) const fn of_bit(bit: u8) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bit & 1 == 0 || bit & 1 == 1) by (bit_vector);
        }
        if bit & 1 == 0 { Self::Out } else { Self::In }
    }
}

/// The bytes each edge of a label carries, 0 to [`MAX_WIDTH`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Width(u8);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Width {
    /// No value.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.size() == 0,
    ))]
    #[must_use]
    pub const fn none() -> Self {
        Self(0)
    }

    /// The width of `bytes` bytes, if it is at most [`MAX_WIDTH`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(w) ==> w.size() == bytes,
            r is Some <==> bytes <= MAX_WIDTH,
    ))]
    #[must_use]
    pub const fn new(bytes: u8) -> Option<Self> {
        if bytes <= MAX_WIDTH {
            Some(Self(bytes))
        } else {
            None
        }
    }

    /// The width in bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.size(),
            r <= MAX_WIDTH,
    ))]
    #[must_use]
    pub const fn bytes(self) -> u8 {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&self);
        }
        self.0
    }

    /// The width in bytes, as a length.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.size(),
    ))]
    pub(crate) fn len(self) -> usize {
        usize::from(self.0)
    }

    /// Bytes per edge in a bucket: the target and the value.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == 4 + self.size(),
    ))]
    pub(crate) fn stride(self) -> usize {
        4 + usize::from(self.0)
    }
}

/// A bucket's key: the label and direction it lists.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Key {
    label: Label,
    direction: Direction,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Key {
    /// The key of `label`'s edges in `direction`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == Self::of(label, direction),
            r.label_of() == label,
            r.direction_of() == direction,
    ))]
    pub(crate) const fn new(label: Label, direction: Direction) -> Self {
        Self { label, direction }
    }

    /// The label.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.label_of(),
            r.number() < LABELS,
    ))]
    pub(crate) const fn label(self) -> Label {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&self.label);
        }
        self.label
    }

    /// The direction.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.direction_of(),
    ))]
    pub(crate) const fn direction(self) -> Direction {
        self.direction
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl NodeId {
    /// The node's number.
    pub closed spec fn number(self) -> u32 {
        self.0
    }

    /// Nodes with the same number are the same.
    pub proof fn lemma_numbered(a: Self, b: Self)
        ensures
            a.number() == b.number() ==> a == b,
    {
    }

    /// The node numbered `n`.
    pub closed spec fn numbered(n: u32) -> Self {
        Self(n)
    }

    /// The node numbered `n` has number `n`.
    pub broadcast proof fn lemma_number(n: u32)
        ensures
            #[trigger] Self::numbered(n).number() == n,
    {
    }
}

impl Label {
    /// The label's number.
    pub closed spec fn number(self) -> u16 {
        self.0
    }

    /// A label is below [`LABELS`].
    #[verifier::type_invariant]
    closed spec fn below(self) -> bool {
        self.0 < LABELS
    }

    /// Labels with the same number are the same.
    pub proof fn lemma_numbered(a: Self, b: Self)
        ensures
            a.number() == b.number() ==> a == b,
    {
    }
}

impl Width {
    /// The width in bytes.
    pub closed spec fn size(self) -> u8 {
        self.0
    }

    /// A width is at most [`MAX_WIDTH`].
    #[verifier::type_invariant]
    closed spec fn narrow(self) -> bool {
        self.0 <= MAX_WIDTH
    }

    /// The width of `bytes` bytes.
    pub closed spec fn of_size(bytes: u8) -> Self {
        Self(bytes)
    }

    /// A width's size is its bytes, and a width is the width of its size.
    pub proof fn lemma_of_size(bytes: u8)
        ensures
            Self::of_size(bytes).size() == bytes,
            forall|w: Self| #[trigger] Self::of_size(w.size()) == w,
    {
    }
}

impl Direction {
    /// The bit a bucket's head records.
    pub(crate) open spec fn bit_of(self) -> u8 {
        match self {
            Direction::Out => 0,
            Direction::In => 1,
        }
    }
}

impl Key {
    /// The key of `label`'s edges in `direction`.
    pub(crate) closed spec fn of(label: Label, direction: Direction) -> Self {
        Key { label, direction }
    }

    /// The key of a label and direction has them, and a key is the key of its own.
    pub(crate) proof fn lemma_of(label: Label, direction: Direction)
        ensures
            Self::of(label, direction).label_of() == label,
            Self::of(label, direction).direction_of() == direction,
            forall|k: Self| #[trigger] Self::of(k.label_of(), k.direction_of()) == k,
    {
    }

    /// The label.
    pub(crate) closed spec fn label_of(self) -> Label {
        self.label
    }

    /// The direction.
    pub(crate) closed spec fn direction_of(self) -> Direction {
        self.direction
    }

    /// Keys with the same label and direction are the same.
    pub(crate) proof fn lemma_named(a: Self, b: Self)
        ensures
            a.label_of() == b.label_of() && a.direction_of() == b.direction_of() ==> a == b,
    {
    }
}

} // verus!
