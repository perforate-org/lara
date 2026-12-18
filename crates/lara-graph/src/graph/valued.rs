//! Labels of a type: an [`EdgeLabel`] names a label whose edges carry values of one [`Value`]
//! type, and a [`Property`] a value of one type that nodes carry; the graph reads and writes
//! them as that type.
//!
//! This is a thin layer over the byte-level methods, which the proofs cover; it adds no state and
//! nothing the proofs rely on. A label's width and kind are its type's, so a value of the wrong width,
//! or of another kind as wide, cannot be written through it.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use crate::edge::{Label, NodeId, ValueKind, Width};
use crate::error::Error;
use crate::node::columns::Column;
use crate::store::spell::Spelled;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::marker::PhantomData;

/// A type edges carry as their value, kept as [`Value::Bytes`].
///
/// Implemented for the integers, `f32`, `f64`, `bool`, `()` and byte arrays of up to
/// [`MAX_WIDTH`](crate::MAX_WIDTH) bytes; numbers are kept little-endian.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait Value: Sized {
    /// The value as stored: as many bytes as the label is wide, at most
    /// [`MAX_WIDTH`](crate::MAX_WIDTH).
    type Bytes: AsRef<[u8]> + AsMut<[u8]> + Default;

    /// What the values are, kept with their label or property so that it is not read as
    /// another type of the same width: [`ValueKind::Custom`] unless the type says otherwise.
    const KIND: ValueKind = ValueKind::Custom;

    /// The bytes that keep the value.
    fn to_bytes(&self) -> Self::Bytes;

    /// The value `bytes` keep.
    fn from_bytes(bytes: &Self::Bytes) -> Self;

    /// The value as a node's [`Property`] keeps it: bytes that compare, byte by byte, in the
    /// order of the values, so that [`Graph::nodes_in_range`](crate::Graph::nodes_in_range)
    /// reads a range of values. The numbers are big-endian, with the sign flipped (and, for
    /// floats, the other bits of a negative number), so that they sort as numbers; floats in
    /// the order of `total_cmp`. By default, [`Value::to_bytes`].
    fn to_sortable_bytes(&self) -> Self::Bytes {
        self.to_bytes()
    }

    /// The value that [`Value::to_sortable_bytes`] gave as `bytes`. By default,
    /// [`Value::from_bytes`].
    fn from_sortable_bytes(bytes: &Self::Bytes) -> Self {
        Self::from_bytes(bytes)
    }
}

/// Implements [`Value`] for numbers and `bool` through their proved spellings
/// ([`Spelled`]): little-endian bytes, and sortable ones (big-endian, signed numbers shifted up by
/// half their range, floats ordered as `total_cmp` orders them).
macro_rules! spelled {
    ($($kind:ident { $($t:ty: $n:literal),* })*) => {$($(
        impl Value for $t {
            type Bytes = [u8; $n];

            const KIND: ValueKind = ValueKind::$kind;

            fn to_bytes(&self) -> Self::Bytes {
                Spelled::spelled(*self)
            }

            fn from_bytes(bytes: &Self::Bytes) -> Self {
                <Self as Spelled>::of_spelled(bytes)
            }

            fn to_sortable_bytes(&self) -> Self::Bytes {
                Spelled::sortable(*self)
            }

            fn from_sortable_bytes(bytes: &Self::Bytes) -> Self {
                <Self as Spelled>::of_sortable(bytes)
            }
        }
    )*)*};
}

spelled!(
    Unsigned { u8: 1, u16: 2, u32: 4, u64: 8, u128: 16 }
    Signed { i8: 1, i16: 2, i32: 4, i64: 8, i128: 16 }
    Float { f32: 4, f64: 8 }
    Bool { bool: 1 }
);

impl Value for () {
    type Bytes = [u8; 0];

    const KIND: ValueKind = ValueKind::RawBytes;

    fn to_bytes(&self) -> Self::Bytes {
        []
    }

    fn from_bytes(_: &Self::Bytes) -> Self {}
}

impl<const N: usize> Value for [u8; N]
where
    [u8; N]: Default,
{
    type Bytes = Self;

    const KIND: ValueKind = ValueKind::RawBytes;

    fn to_bytes(&self) -> Self::Bytes {
        *self
    }

    fn from_bytes(bytes: &Self::Bytes) -> Self {
        *bytes
    }
}

/// A mark of the type `V` that a label's or a property's values are of, holding none: it is
/// `Send`, `Sync` and `Copy` whatever `V` is, as `fn() -> V` is. The proofs see it as a
/// mark of no content, which they need not look into.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(V))]
struct Of<V>(PhantomData<fn() -> V>);

impl<V> Of<V> {
    /// The mark.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    const fn new() -> Self {
        Self(PhantomData)
    }
}

impl<V> Clone for Of<V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<V> Copy for Of<V> {}

/// An edge label: one of 65,536, numbered by a `u16`, whose edges carry values of type `V`
/// (none for the default `()`).
///
/// Labels are named as constants. A label of values has its values' width fixed by the first
/// value written under it, and keeps it in the graph; a label read before any value is written
/// under it has no values to read.
///
/// ```
/// use lara_graph::EdgeLabel;
///
/// const KNOWS: EdgeLabel = EdgeLabel::new(0);
/// const WEIGHT: EdgeLabel<f32> = EdgeLabel::new(1);
/// # let _ = (KNOWS, WEIGHT);
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(V))]
pub struct EdgeLabel<V = ()> {
    label: Label,
    value: Of<V>,
}

impl<V> Clone for EdgeLabel<V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<V> Copy for EdgeLabel<V> {}

impl<V> PartialEq for EdgeLabel<V> {
    fn eq(&self, other: &Self) -> bool {
        self.label == other.label
    }
}

impl<V> Eq for EdgeLabel<V> {}

impl<V> PartialOrd for EdgeLabel<V> {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<V> Ord for EdgeLabel<V> {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.label.cmp(&other.label)
    }
}

impl<V> core::hash::Hash for EdgeLabel<V> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.label.hash(state);
    }
}

impl<V> fmt::Debug for EdgeLabel<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("EdgeLabel").field(&self.label.id()).finish()
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<V> EdgeLabel<V> {
    /// The label as the store names it.
    pub closed spec fn named(self) -> Label {
        self.label
    }
}

impl<V> Property<V> {
    /// The property as the store names it.
    pub closed spec fn named(self) -> Column {
        self.column
    }
}

/// `AsRef`, as the proofs see it: a call that answers a slice, which they know nothing of.
#[verifier::external_trait_specification]
#[expect(unreachable_pub, reason = "Verus takes a trait's specification only as visible as the trait")]
pub trait ExAsRef<T: core::marker::PointeeSized>: core::marker::PointeeSized {
    type ExternalTraitSpecificationFor: AsRef<T>;

    fn as_ref(&self) -> &T;
}

/// `AsMut`, as the proofs see it: a call that answers a slice, which they know nothing of.
#[verifier::external_trait_specification]
#[expect(unreachable_pub, reason = "Verus takes a trait's specification only as visible as the trait")]
pub trait ExAsMut<T: core::marker::PointeeSized>: core::marker::PointeeSized {
    type ExternalTraitSpecificationFor: AsMut<T>;

    fn as_mut(&mut self) -> &mut T;
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> EdgeLabel<V> {
    /// The label numbered `id`.
    #[must_use]
    pub const fn new(id: u16) -> Self {
        Self::of(Label::new(id))
    }

    /// The label's number.
    #[must_use]
    pub const fn id(self) -> u16 {
        self.label.id()
    }

    /// The label as the store names it.
    pub(crate) const fn of(label: Label) -> Self {
        Self {
            label,
            value: Of::new(),
        }
    }

    /// The label as the store names it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.named(),
    ))]
    pub(crate) const fn label(self) -> Label {
        self.label
    }
}

/// The width of `V`'s bytes, if it is at most [`MAX_WIDTH`](crate::MAX_WIDTH).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn width_of<V: Value>() -> Option<Width> {
    u8::try_from(V::Bytes::default().as_ref().len())
        .ok()
        .and_then(Width::new)
}

/// The value of type `V` that `bytes` keep, when they are as many as `V` keeps itself in.
pub(crate) fn decoded<V: Value>(bytes: &[u8]) -> Option<V> {
    let mut kept = V::Bytes::default();
    if kept.as_ref().len() != bytes.len() {
        return None;
    }
    for (to, from) in kept.as_mut().iter_mut().zip(bytes) {
        *to = *from;
    }
    Some(V::from_bytes(&kept))
}

/// The other ends and values that `visit` hands to the closure it is given, as `V`s: those whose
/// bytes are not a `V` are left out. What [`Graph::edges_directed`](crate::Graph::edges_directed)
/// and [`Graph::edges_in_range`](crate::Graph::edges_in_range) share.
pub(super) fn values_of<V: Value>(
    visit: impl FnOnce(&mut dyn FnMut(NodeId, &[u8])),
) -> vec::IntoIter<(NodeId, V)> {
    let mut found = Vec::new();
    visit(&mut |other, bytes| {
        if let Some(value) = decoded(bytes) {
            found.push((other, value));
        }
    });
    found.into_iter()
}

/// A node property: one of 65,536, numbered by a `u16`, under which a node keeps at most one
/// value of type `V`, as [`Graph::property`](crate::Graph::property) reads it. A property's
/// values are at most 16 bytes wide.
///
/// Properties are named as constants. A property has its values' width fixed by the first value
/// written under it, and keeps it in the graph; a property read before any value is written
/// under it has no values to read.
///
/// ```
/// use lara_graph::{Graph, Property};
///
/// const AGE: Property<u32> = Property::new(0);
///
/// let mut graph = Graph::new();
/// let alice = graph.add_node()?;
/// graph.set_property(alice, AGE, 31)?;
/// assert_eq!(graph.property(alice, AGE)?, Some(31));
/// # Ok::<(), lara_graph::Error>(())
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(V))]
pub struct Property<V> {
    column: Column,
    value: Of<V>,
}

impl<V> Clone for Property<V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<V> Copy for Property<V> {}

impl<V> PartialEq for Property<V> {
    fn eq(&self, other: &Self) -> bool {
        self.column == other.column
    }
}

impl<V> Eq for Property<V> {}

impl<V> PartialOrd for Property<V> {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<V> Ord for Property<V> {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.column.cmp(&other.column)
    }
}

impl<V> core::hash::Hash for Property<V> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.column.hash(state);
    }
}

impl<V> fmt::Debug for Property<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Property").field(&self.column.id()).finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> Property<V> {
    /// The property numbered `id`.
    #[must_use]
    pub const fn new(id: u16) -> Self {
        Self {
            column: Column::new(id),
            value: Of::new(),
        }
    }

    /// The property's number.
    #[must_use]
    pub const fn id(self) -> u16 {
        self.column.id()
    }

    /// The property as the store names it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.named(),
    ))]
    pub(crate) const fn column(self) -> Column {
        self.column
    }
}

pub mod low_level;
#[cfg(feature = "petgraph")]
pub mod petgraph;
mod properties;
mod range;
mod surface;
