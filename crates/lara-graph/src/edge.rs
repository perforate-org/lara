//! What names a bucket of edges: a label, a direction, and the width of the values its edges
//! carry.

use core::ops::Bound;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::convert::FromSpecImpl;

/// The widest value an edge can carry, in bytes: values of 0 to 16 bytes, and of 20, 24, 28 and
/// 32. Wider properties belong in the key-value store beside the graph.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_WIDTH: u8 = 32;

/// [`MAX_WIDTH`], as a buffer length: room for any value.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX_LEN: usize = 32;

const _: () = assert!(MAX_WIDTH == 32 && MAX_LEN == 32);

/// The widest value of those of every width: past it, widths go by [`WIDE_STEP`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const NARROW: u8 = 16;

/// What the widths past [`NARROW`] are multiples of.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const WIDE_STEP: u8 = 4;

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
    pub(crate) const fn id(self) -> u32 {
        self.0
    }

    /// The first and last node `range` holds, both kept, or none when it holds no node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(ends) ==> ends.0.number() <= ends.1.number(),
            r matches Some(ends) ==> forall|n: u32| #[trigger] Self::holds(range, n)
                <==> ends.0.number() <= n <= ends.1.number(),
            r is None ==> forall|n: u32| !#[trigger] Self::holds(range, n),
    ))]
    pub(crate) fn ends(range: (Bound<Self>, Bound<Self>)) -> Option<(Self, Self)> {
        let first = match range.0 {
            Bound::Included(v) => v.0,
            Bound::Excluded(v) => {
                if v.0 == u32::MAX {
                    return None;
                }
                v.0 + 1
            }
            Bound::Unbounded => 0,
        };
        let last = match range.1 {
            Bound::Included(v) => v.0,
            Bound::Excluded(v) => {
                if v.0 == 0 {
                    return None;
                }
                v.0 - 1
            }
            Bound::Unbounded => u32::MAX,
        };
        if first <= last {
            Some((Self(first), Self(last)))
        } else {
            None
        }
    }
}

numbered!(
    /// An edge label, one of the 65,536 a `u16` numbers: the label table has a byte for each.
    /// The public name of a label is [`crate::EdgeLabel`], which adds its values' type.
    Label,
    "label",
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unreachable_pub, reason = "exported to the proofs only; callers name EdgeLabel")
    )]
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Label {
    /// Label 0: the one to use when a graph needs no other.
    #[cfg(test)]
    pub(crate) const DEFAULT: Self = Self(0);

    /// The label's place in the label table.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.number(),
    ))]
    pub(crate) fn index(self) -> usize {
        usize::from(self.0)
    }
}

/// An edge to add: from `source` to `target` by `label`, or between them when undirected,
/// carrying a value, or zeros when it has none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edge<'a> {
    source: NodeId,
    label: Label,
    target: NodeId,
    value: Option<&'a [u8]>,
    /// [`Direction::Outgoing`] for a directed edge, [`Direction::Undirected`] for an undirected
    /// one.
    direction: Direction,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Edge<'a> {
    /// An edge from `source` to `target`, with a value of zeros if `label` carries values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.source_of() == source,
            r.label_of() == label,
            r.target_of() == target,
            r.value_of() is None,
            r.direction_of() == Direction::Outgoing,
            r == Self::plain(source, label, target),
    ))]
    #[must_use]
    pub(crate) const fn new_inner(source: NodeId, label: Label, target: NodeId) -> Self {
        Self {
            source,
            label,
            target,
            value: None,
            direction: Direction::Outgoing,
        }
    }

    /// An edge from `source` to `target` carrying `value`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.source_of() == source,
            r.label_of() == label,
            r.target_of() == target,
            r.value_of() == Some(value@),
            r.direction_of() == Direction::Outgoing,
    ))]
    #[must_use]
    pub(crate) const fn with_inner(
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &'a [u8],
    ) -> Self {
        Self {
            source,
            label,
            target,
            value: Some(value),
            direction: Direction::Outgoing,
        }
    }

    /// An undirected edge between `a` and `b`, with a value of zeros if `label` carries values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.source_of() == a,
            r.label_of() == label,
            r.target_of() == b,
            r.value_of() is None,
            r.direction_of() == Direction::Undirected,
    ))]
    #[must_use]
    pub(crate) const fn undirected_inner(a: NodeId, label: Label, b: NodeId) -> Self {
        Self {
            source: a,
            label,
            target: b,
            value: None,
            direction: Direction::Undirected,
        }
    }

    /// An undirected edge between `a` and `b` carrying `value`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.source_of() == a,
            r.label_of() == label,
            r.target_of() == b,
            r.value_of() == Some(value@),
            r.direction_of() == Direction::Undirected,
    ))]
    #[must_use]
    pub(crate) const fn undirected_with_inner(
        a: NodeId,
        label: Label,
        b: NodeId,
        value: &'a [u8],
    ) -> Self {
        Self {
            source: a,
            label,
            target: b,
            value: Some(value),
            direction: Direction::Undirected,
        }
    }

    /// [`Direction::Undirected`] for an undirected edge, else [`Direction::Outgoing`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == if self.direction_of() == Direction::Undirected { Direction::Undirected } else { Direction::Outgoing },
    ))]
    pub(crate) const fn kind(&self) -> Direction {
        match self.direction {
            Direction::Undirected => Direction::Undirected,
            Direction::Outgoing | Direction::Incoming => Direction::Outgoing,
        }
    }

    /// The node the edge leaves.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.source_of(),
    ))]
    pub(crate) const fn source(&self) -> NodeId {
        self.source
    }

    /// The edge's label.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.label_of(),
    ))]
    pub(crate) const fn label(&self) -> Label {
        self.label
    }

    /// The node the edge enters.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.target_of(),
    ))]
    pub(crate) const fn target(&self) -> NodeId {
        self.target
    }

    /// The value, if one was given.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(v) ==> self.value_of() == Some(v@),
            r is None ==> self.value_of() is None,
    ))]
    pub(crate) const fn value(&self) -> Option<&'a [u8]> {
        self.value
    }
}

/// Which way a read goes through a range of nodes
/// ([`LowLevel::visit_range`](crate::low_level::LowLevel::visit_range)).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Order {
    /// From the lowest node up.
    Ascending,
    /// From the highest node down: the newest first, when nodes are numbered in time order.
    Descending,
}

/// Which end of an edge a bucket lists: a node's out-edges list their targets, its in-edges
/// their sources, its undirected edges their other ends.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
    /// Edges leaving the node.
    Outgoing,
    /// Edges entering the node.
    Incoming,
    /// Undirected edges at the node.
    Undirected,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Direction {
    /// The bits a bucket's head records.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.bit_of(),
    ))]
    pub(crate) const fn bit(self) -> u8 {
        match self {
            Self::Outgoing => 0,
            Self::Incoming => 1,
            Self::Undirected => 2,
        }
    }

    /// The direction a head's flags record in their low two bits, if they record one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(d) ==> d.bit_of() == flags & 3,
            r is None <==> flags & 3 == 3,
    ))]
    pub(crate) const fn of_bit(flags: u8) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(flags & 3 <= 3) by (bit_vector);
        }
        match flags & 3 {
            0 => Some(Self::Outgoing),
            1 => Some(Self::Incoming),
            2 => Some(Self::Undirected),
            _ => None,
        }
    }

    /// The direction the other half of an edge is in.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.opposite_of(),
    ))]
    pub(crate) const fn opposite(self) -> Self {
        match self {
            Self::Outgoing => Self::Incoming,
            Self::Incoming => Self::Outgoing,
            Self::Undirected => Self::Undirected,
        }
    }
}

/// What the values of a label or of a property are, kept beside their width so that a value
/// written as one type is not read as another of the same width.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ValueKind {
    /// Bytes as they are: `()`, byte arrays, and what the low-level interface declares.
    RawBytes,
    /// `bool`.
    Bool,
    /// An unsigned integer.
    Unsigned,
    /// A signed integer.
    Signed,
    /// A float.
    Float,
    /// A type of the caller's own.
    Custom,
}

/// Kinds of value: a kind and a width fill the low seven bits of a label's byte.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const KINDS: u8 = 6;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ValueKind {
    /// Whether `self` is `other`: `==`, which the proofs see through.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self == other),
    ))]
    pub(crate) const fn is(self, other: Self) -> bool {
        self.tag() == other.tag()
    }

    /// The number the kind is kept as.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r < KINDS,
            Self::tagged(r) == self,
    ))]
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::RawBytes => 0,
            Self::Bool => 1,
            Self::Unsigned => 2,
            Self::Signed => 3,
            Self::Float => 4,
            Self::Custom => 5,
        }
    }

    /// The kind kept as `tag`: raw bytes for a tag no kind has.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == Self::tagged(tag),
    ))]
    pub(crate) const fn of_tag(tag: u8) -> Self {
        match tag {
            1 => Self::Bool,
            2 => Self::Unsigned,
            3 => Self::Signed,
            4 => Self::Float,
            5 => Self::Custom,
            _ => Self::RawBytes,
        }
    }
}

/// The bytes each edge of a label carries: 0 to 16, or 20, 24, 28 or 32 ([`MAX_WIDTH`]).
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

    /// The width of `bytes` bytes, if values may be as wide: 0 to 16, or 20, 24, 28 or 32.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(w) ==> w.size() == bytes,
            r is Some <==> Self::allows(bytes),
    ))]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `u8::is_multiple_of`"
    )]
    #[must_use]
    pub const fn new(bytes: u8) -> Option<Self> {
        if bytes <= NARROW || (bytes <= MAX_WIDTH && bytes % WIDE_STEP == 0) {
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
            Self::allows(r),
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
            r <= MAX_WIDTH,
    ))]
    pub(crate) fn len(self) -> usize {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&self);
        }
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
    ))]
    pub(crate) const fn label(self) -> Label {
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<u32> for NodeId {
    fn from(index: u32) -> Self {
        Self(index)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// A node's id converts from its number.
impl FromSpecImpl<u32> for NodeId {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    closed spec fn from_spec(v: u32) -> Self {
        Self(v)
    }
}

impl<'a> Edge<'a> {
    /// The node the edge leaves.
    pub closed spec fn source_of(self) -> NodeId {
        self.source
    }

    /// The edge's label.
    pub closed spec fn label_of(self) -> Label {
        self.label
    }

    /// The node the edge enters.
    pub closed spec fn target_of(self) -> NodeId {
        self.target
    }

    /// The value, if one was given.
    pub closed spec fn value_of(self) -> Option<Seq<u8>> {
        match self.value {
            Some(v) => Some(v@),
            None => None,
        }
    }

    /// [`Direction::Undirected`] for an undirected edge, else [`Direction::Outgoing`].
    pub closed spec fn direction_of(self) -> Direction {
        self.direction
    }

    /// The directed edge from `source` to `target` by `label` that carries no value of its own.
    pub closed spec fn plain(source: NodeId, label: Label, target: NodeId) -> Self {
        Edge { source, label, target, value: None, direction: Direction::Outgoing }
    }

    /// A plain edge carries no value of its own.
    pub proof fn lemma_plain(source: NodeId, label: Label, target: NodeId)
        ensures
            Self::plain(source, label, target).value_of() is None,
            Self::plain(source, label, target).direction_of() == Direction::Outgoing,
    {
    }
}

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

impl ValueKind {
    /// The kind kept as `tag`: raw bytes for a tag no kind has.
    pub open spec fn tagged(tag: u8) -> Self {
        if tag == 1 { Self::Bool }
        else if tag == 2 { Self::Unsigned }
        else if tag == 3 { Self::Signed }
        else if tag == 4 { Self::Float }
        else if tag == 5 { Self::Custom }
        else { Self::RawBytes }
    }
}

impl NodeId {
    /// Whether `range` holds the node numbered `n`.
    pub open spec fn holds(range: (Bound<Self>, Bound<Self>), n: u32) -> bool {
        &&& match range.0 {
            Bound::Included(v) => v.number() <= n,
            Bound::Excluded(v) => v.number() < n,
            Bound::Unbounded => true,
        }
        &&& match range.1 {
            Bound::Included(v) => n <= v.number(),
            Bound::Excluded(v) => n < v.number(),
            Bound::Unbounded => true,
        }
    }
}

impl Label {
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

    /// Whether values may be `bytes` bytes wide.
    pub open spec fn allows(bytes: u8) -> bool {
        bytes <= 16 || (bytes <= MAX_WIDTH && bytes % 4 == 0)
    }

    /// A width is one that values may have.
    #[verifier::type_invariant]
    closed spec fn allowed(self) -> bool {
        Self::allows(self.0)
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
    /// The bits a bucket's head records.
    pub(crate) open spec fn bit_of(self) -> u8 {
        match self {
            Direction::Outgoing => 0,
            Direction::Incoming => 1,
            Direction::Undirected => 2,
        }
    }

    /// The direction the other half of an edge is in.
    pub(crate) open spec fn opposite_of(self) -> Direction {
        match self {
            Direction::Outgoing => Direction::Incoming,
            Direction::Incoming => Direction::Outgoing,
            Direction::Undirected => Direction::Undirected,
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

    /// The keys of `label` both ways, `direction` and its opposite, are made of their parts.
    pub(crate) proof fn lemma_both(label: Label, direction: Direction)
        ensures
            Self::of(label, direction).label_of() == label,
            Self::of(label, direction).direction_of() == direction,
            Self::of(label, direction.opposite_of()).label_of() == label,
            Self::of(label, direction.opposite_of()).direction_of() == direction.opposite_of(),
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
