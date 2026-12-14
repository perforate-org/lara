//! Labels of a type: an [`EdgeLabel`] names a label whose edges carry values of one [`Value`]
//! type, and the graph reads and writes them as that type.
//!
//! This is a thin layer over the byte-level methods, which the proofs cover; it adds no state and
//! nothing the proofs rely on. A label's width is its type's, so a value of the wrong width cannot
//! be written through it.

use crate::edge::{Label, Width};
use crate::error::Error;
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
}

/// Implements [`Value`] for numbers through their little-endian bytes.
macro_rules! numbers {
    ($($t:ty),*) => {$(
        impl Value for $t {
            type Bytes = [u8; core::mem::size_of::<$t>()];

            fn to_bytes(&self) -> Self::Bytes {
                self.to_le_bytes()
            }

            fn from_bytes(bytes: &Self::Bytes) -> Self {
                Self::from_le_bytes(*bytes)
            }
        }
    )*};
}

numbers!(u8, u16, u32, u64, u128, i8, i16, i32, i64, i128, f32, f64);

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

/// The value of type `V` that `read` finds, reading its bytes into the room given.
pub(super) fn read_into<V: Value>(
    read: impl FnOnce(&mut [u8]) -> Result<bool, Error>,
) -> Result<Option<V>, Error> {
    let mut bytes = V::Bytes::default();
    let found = read(bytes.as_mut())?;
    Ok(found.then(|| V::from_bytes(&bytes)))
}

pub mod low_level;
#[cfg(feature = "petgraph")]
pub mod petgraph;
mod surface;
