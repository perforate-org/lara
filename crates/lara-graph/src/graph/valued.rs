//! Values of a type rather than bytes: a [`Relation`] names a label whose edges carry values of
//! one [`Value`] type, and the graph reads and writes them as that type.
//!
//! This is a thin layer over the byte-level methods ([`Graph::add_edge_with`],
//! [`Graph::edge_value`], [`Graph::visit_values`], ...), which the proofs cover; it adds no
//! state and nothing the proofs rely on. A relation's width is its type's, so a value of the
//! wrong width cannot be written through it.

use super::Graph;
use crate::edge::{Direction, Label, NodeId, Width};
use crate::error::Error;
use crate::store::memory::Memory;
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

/// A label whose edges carry values of type `V`, as [`Graph::relation`] declared it.
pub struct Relation<V> {
    label: Label,
    value: PhantomData<fn() -> V>,
}

impl<V> Clone for Relation<V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<V> Copy for Relation<V> {}

impl<V> PartialEq for Relation<V> {
    fn eq(&self, other: &Self) -> bool {
        self.label == other.label
    }
}

impl<V> Eq for Relation<V> {}

impl<V> fmt::Debug for Relation<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Relation").field(&self.label).finish()
    }
}

impl<V> Relation<V> {
    /// `label`, taken to carry values of type `V`.
    #[cfg(feature = "petgraph")]
    pub(super) const fn of(label: Label) -> Self {
        Self {
            label,
            value: PhantomData,
        }
    }

    /// The label.
    #[must_use]
    pub const fn label(self) -> Label {
        self.label
    }
}

/// The width of `V`'s bytes, if it is at most [`MAX_WIDTH`](crate::MAX_WIDTH).
fn width_of<V: Value>() -> Option<Width> {
    u8::try_from(V::Bytes::default().as_ref().len())
        .ok()
        .and_then(Width::new)
}

/// The value of type `V` that `bytes` keep, when they are as many as `V` keeps itself in.
fn decoded<V: Value>(bytes: &[u8]) -> Option<V> {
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
fn read_into<V: Value>(
    read: impl FnOnce(&mut [u8]) -> Result<bool, Error>,
) -> Result<Option<V>, Error> {
    let mut bytes = V::Bytes::default();
    let found = read(bytes.as_mut())?;
    Ok(found.then(|| V::from_bytes(&bytes)))
}

impl<M: Memory> Graph<M> {
    /// Declares that `label`'s edges carry values of type `V`, returning the relation to read
    /// and write them through. Declaring a label again with a type of the same width is allowed.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `V` is wider than [`MAX_WIDTH`](crate::MAX_WIDTH), and
    /// [`Self::declare_width`]'s errors.
    pub fn relation<V: Value>(&mut self, label: Label) -> Result<Relation<V>, Error> {
        let width = width_of::<V>().ok_or(Error::WrongWidth)?;
        self.declare_width(label, width)?;
        Ok(Relation {
            label,
            value: PhantomData,
        })
    }

    /// Adds an edge of `relation` from `source` to `target` carrying `value`.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    pub fn add_edge_valued<V: Value>(
        &mut self,
        source: NodeId,
        relation: Relation<V>,
        target: NodeId,
        value: &V,
    ) -> Result<(), Error> {
        self.add_edge_with(source, relation.label, target, value.to_bytes().as_ref())
    }

    /// Adds an undirected edge of `relation` between `a` and `b` carrying `value`.
    ///
    /// # Errors
    ///
    /// As [`Self::add_undirected_edge_with`].
    pub fn add_undirected_edge_valued<V: Value>(
        &mut self,
        a: NodeId,
        relation: Relation<V>,
        b: NodeId,
        value: &V,
    ) -> Result<(), Error> {
        self.add_undirected_edge_with(a, relation.label, b, value.to_bytes().as_ref())
    }

    /// The value of an edge of `relation` from `source` to `target`, if there is one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when the label was declared again with another width since.
    pub fn value<V: Value>(
        &self,
        source: NodeId,
        relation: Relation<V>,
        target: NodeId,
    ) -> Result<Option<V>, Error> {
        read_into(|out| self.edge_value(source, relation.label, target, out))
    }

    /// The value of an undirected edge of `relation` between `a` and `b`, if there is one.
    ///
    /// # Errors
    ///
    /// As [`Self::value`].
    pub fn undirected_value<V: Value>(
        &self,
        a: NodeId,
        relation: Relation<V>,
        b: NodeId,
    ) -> Result<Option<V>, Error> {
        read_into(|out| self.undirected_edge_value(a, relation.label, b, out))
    }

    /// Sets the value of an edge of `relation` from `source` to `target` to `value`, returning
    /// whether there is such an edge.
    ///
    /// # Errors
    ///
    /// As [`Self::set_edge_value`].
    pub fn set_value<V: Value>(
        &mut self,
        source: NodeId,
        relation: Relation<V>,
        target: NodeId,
        value: &V,
    ) -> Result<bool, Error> {
        self.set_edge_value(source, relation.label, target, value.to_bytes().as_ref())
    }

    /// Sets the value of an undirected edge of `relation` between `a` and `b` to `value`,
    /// returning whether there is such an edge.
    ///
    /// # Errors
    ///
    /// As [`Self::set_undirected_edge_value`].
    pub fn set_undirected_value<V: Value>(
        &mut self,
        a: NodeId,
        relation: Relation<V>,
        b: NodeId,
        value: &V,
    ) -> Result<bool, Error> {
        self.set_undirected_edge_value(a, relation.label, b, value.to_bytes().as_ref())
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `relation` in `direction`
    /// and the edge's value, in storage order. A label declared again with another width since
    /// calls nothing.
    pub fn visit_valued<V: Value>(
        &self,
        node: NodeId,
        relation: Relation<V>,
        direction: Direction,
        mut f: impl FnMut(NodeId, V),
    ) {
        self.visit_values(node, relation.label, direction, |other, bytes| {
            if let Some(value) = decoded(bytes) {
                f(other, value);
            }
        });
    }

    /// The nodes at the other end of `node`'s edges of `relation` in `direction`, each with the
    /// edge's value, in storage order.
    #[must_use]
    pub fn valued_neighbors<V: Value>(
        &self,
        node: NodeId,
        relation: Relation<V>,
        direction: Direction,
    ) -> Vec<(NodeId, V)> {
        let mut found = Vec::new();
        self.visit_valued(node, relation, direction, |other, value| {
            found.push((other, value));
        });
        found
    }
}
