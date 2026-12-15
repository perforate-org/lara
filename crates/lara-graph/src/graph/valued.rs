//! Labels of a type: an [`EdgeLabel`] names a label whose edges carry values of one [`Value`]
//! type, and a [`Property`] a value of one type that nodes carry; the graph reads and writes
//! them as that type.
//!
//! This is a thin layer over the byte-level methods, which the proofs cover; it adds no state and
//! nothing the proofs rely on. A label's width is its type's, so a value of the wrong width cannot
//! be written through it.

use crate::edge::{Label, NodeId, Width};
use crate::error::Error;
use crate::node::columns::Column;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::marker::PhantomData;

/// A type edges carry as their value, kept as [`Value::Bytes`].
///
/// Implemented for the integers, `f32`, `f64`, `bool`, `()` and byte arrays of up to
/// [`MAX_WIDTH`](crate::MAX_WIDTH) bytes; numbers are kept little-endian.
pub trait Value: Sized {
    /// The value as stored: as many bytes as the label is wide, at most
    /// [`MAX_WIDTH`](crate::MAX_WIDTH).
    type Bytes: AsRef<[u8]> + AsMut<[u8]> + Default;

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

/// Implements [`Value`] for numbers through their little-endian bytes; `$sortable` and
/// `$unsortable` turn the big-endian bytes into the sortable ones and back.
macro_rules! numbers {
    ($sortable:expr, $unsortable:expr; $($t:ty),*) => {$(
        impl Value for $t {
            type Bytes = [u8; core::mem::size_of::<$t>()];

            fn to_bytes(&self) -> Self::Bytes {
                self.to_le_bytes()
            }

            fn from_bytes(bytes: &Self::Bytes) -> Self {
                Self::from_le_bytes(*bytes)
            }

            fn to_sortable_bytes(&self) -> Self::Bytes {
                let mut bytes = self.to_be_bytes();
                $sortable(&mut bytes);
                bytes
            }

            fn from_sortable_bytes(bytes: &Self::Bytes) -> Self {
                let mut bytes = *bytes;
                $unsortable(&mut bytes);
                Self::from_be_bytes(bytes)
            }
        }
    )*};
}

/// Unsigned numbers sort as their big-endian bytes.
fn unsigned(_: &mut [u8]) {}

/// Signed numbers sort as their big-endian bytes with the sign bit flipped.
fn signed(bytes: &mut [u8]) {
    if let Some(first) = bytes.first_mut() {
        *first ^= 0x80;
    }
}

/// A float's big-endian bytes, made to sort as `total_cmp` orders the floats: a positive float
/// gets its sign bit set, a negative one all its bits flipped.
fn float(bytes: &mut [u8]) {
    if bytes.first().is_some_and(|first| first & 0x80 != 0) {
        invert(bytes);
    } else {
        signed(bytes);
    }
}

/// A float back from [`float`]'s bytes: the sign bit set means a positive float.
fn unfloat(bytes: &mut [u8]) {
    if bytes.first().is_some_and(|first| first & 0x80 != 0) {
        signed(bytes);
    } else {
        invert(bytes);
    }
}

/// Flips every bit of `bytes`.
fn invert(bytes: &mut [u8]) {
    for byte in bytes.iter_mut() {
        *byte = !*byte;
    }
}

numbers!(unsigned, unsigned; u8, u16, u32, u64, u128);
numbers!(signed, signed; i8, i16, i32, i64, i128);
numbers!(float, unfloat; f32, f64);

impl Value for bool {
    type Bytes = [u8; 1];

    fn to_bytes(&self) -> Self::Bytes {
        [u8::from(*self)]
    }

    fn from_bytes(bytes: &Self::Bytes) -> Self {
        bytes != &[0]
    }
}

impl Value for () {
    type Bytes = [u8; 0];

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

    fn to_bytes(&self) -> Self::Bytes {
        *self
    }

    fn from_bytes(bytes: &Self::Bytes) -> Self {
        *bytes
    }
}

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
pub struct EdgeLabel<V = ()> {
    label: Label,
    value: PhantomData<fn() -> V>,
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
            value: PhantomData,
        }
    }

    /// The label as the store names it.
    pub(crate) const fn label(self) -> Label {
        self.label
    }
}

/// The width of `V`'s bytes, if it is at most [`MAX_WIDTH`](crate::MAX_WIDTH).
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

/// The value of type `V` that `read` finds, reading its bytes into the room given.
pub(super) fn read_into<V: Value>(
    read: impl FnOnce(&mut [u8]) -> Result<bool, Error>,
) -> Result<Option<V>, Error> {
    let mut bytes = V::Bytes::default();
    let found = read(bytes.as_mut())?;
    Ok(found.then(|| V::from_bytes(&bytes)))
}

/// A node property: one of 65,536, numbered by a `u16`, under which a node keeps at most one
/// value of type `V`, as [`Graph::property`](crate::Graph::property) reads it. A property's
/// values are at most 8 bytes wide.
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
pub struct Property<V> {
    column: Column,
    value: PhantomData<fn() -> V>,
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

impl<V> Property<V> {
    /// The property numbered `id`.
    #[must_use]
    pub const fn new(id: u16) -> Self {
        Self {
            column: Column::new(id),
            value: PhantomData,
        }
    }

    /// The property's number.
    #[must_use]
    pub const fn id(self) -> u16 {
        self.column.id()
    }

    /// The property as the store names it.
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
