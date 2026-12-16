//! The graph's top layer for nodes: their labels, and their properties as values of a type
//! rather than bytes.
//!
//! A thin layer over the methods the proofs cover, as [`super::surface`] is for edges. A
//! property's width and kind are its values' type's, declared at the first value written under it; its
//! values are kept as [`Value::to_sortable_bytes`] gives them, so that a range of values is a
//! range of bytes.

use super::{Property, Value};
use crate::edge::{NodeId, ValueKind};
use crate::error::Error;
use crate::graph::Graph;
use crate::node::NodeState;
use crate::node::columns::{Column, MAX_COLUMN_WIDTH};
use crate::node::label::NodeLabel;
use crate::store::memory::Memory;
use crate::store::spell;
use alloc::vec;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::ops::{Bound, ControlFlow, RangeBounds};

impl<M: Memory> Graph<M> {
    /// The ids of the nodes that are not deleted, ascending, as `petgraph` names them.
    pub fn node_indices(&self) -> impl Iterator<Item = NodeId> + '_ {
        (0..=u32::MAX)
            .take(self.node_count())
            .map(NodeId::new)
            .filter(|&v| self.node_state(v) != Ok(NodeState::Deleted))
    }

    /// `v`'s value of `property`, if it has one: none once `v` is deleted.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::WrongWidth`] or
    /// [`Error::WrongKind`] when values of another type were written under `property`: of
    /// another width, or as wide and of another kind.
    pub fn property<V: Value>(&self, v: NodeId, property: Property<V>) -> Result<Option<V>, Error> {
        if self.undeclared(v, property)?.is_some() {
            return Ok(None);
        }
        let mut bytes = V::Bytes::default();
        let found = self.node_value(v, property.column(), bytes.as_mut())?;
        Ok(found.then(|| V::from_sortable_bytes(&bytes)))
    }

    /// Gives `v` the value `value` of `property`, replacing any it had.
    ///
    /// ```
    /// use lara_graph::{Graph, Property};
    ///
    /// const SCORE: Property<f64> = Property::new(0);
    ///
    /// let mut graph = Graph::new();
    /// let v = graph.add_node()?;
    /// graph.set_property(v, SCORE, 0.5)?;
    /// assert_eq!(graph.remove_property(v, SCORE)?, Some(0.5));
    /// assert_eq!(graph.property(v, SCORE)?, None);
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted (a
    /// deleted node has no values: [`Self::remove_node`] takes them away),
    /// [`Error::WrongWidth`] when `V` is wider than 16 bytes or values of another width were
    /// written under `property`,
    /// [`Error::WrongKind`] when values as wide and of another kind were, [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when there is no room for it.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "a value is taken as petgraph takes a weight"
    )]
    pub fn set_property<V: Value>(
        &mut self,
        v: NodeId,
        property: Property<V>,
        value: V,
    ) -> Result<(), Error> {
        if let Some(width) = self.undeclared(v, property)? {
            self.declare_column_kind(property.column(), width, V::KIND)?;
        }
        self.set_node_value(v, property.column(), value.to_sortable_bytes().as_ref())
    }

    /// Takes away `v`'s value of `property`, returning it.
    ///
    /// # Errors
    ///
    /// As [`Self::property`].
    pub fn remove_property<V: Value>(
        &mut self,
        v: NodeId,
        property: Property<V>,
    ) -> Result<Option<V>, Error> {
        let had = self.property(v, property)?;
        if had.is_some() {
            self.clear_node_value(v, property.column())?;
        }
        Ok(had)
    }

    /// The nodes whose value of `property` is in `range`, with the value, ascending by node:
    /// never a deleted node, which has no values. Values compare as [`Value::to_sortable_bytes`] orders them: numbers as numbers. None when
    /// no value was written under `property`, or values of another type were.
    ///
    /// ```
    /// use lara_graph::{Graph, Property};
    ///
    /// const AGE: Property<u32> = Property::new(0);
    ///
    /// let mut graph = Graph::new();
    /// let nodes = graph.add_nodes(3)?;
    /// for (v, age) in (nodes.start.index()..nodes.end.index()).zip([17, 25, 40]) {
    ///     graph.set_property(u32::try_from(v).unwrap().into(), AGE, age)?;
    /// }
    /// let adults: Vec<u32> = graph.nodes_in_range(AGE, 20..=30).map(|(_, age)| age).collect();
    /// assert_eq!(adults, [25]);
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    pub fn nodes_in_range<V: Value>(
        &self,
        property: Property<V>,
        range: impl RangeBounds<V>,
    ) -> vec::IntoIter<(NodeId, V)> {
        let mut found = Vec::new();
        let Ok(width) = sortable_width::<V>() else {
            return found.into_iter();
        };
        if !matches!(self.kept_as(property, width), Ok(None)) {
            return found.into_iter();
        }
        let low = match range.start_bound() {
            Bound::Unbounded => Some(filled::<V>(0)),
            Bound::Included(low) => Some(low.to_sortable_bytes()),
            Bound::Excluded(low) => after(low.to_sortable_bytes()),
        };
        let high = match range.end_bound() {
            Bound::Unbounded => Some(filled::<V>(u8::MAX)),
            Bound::Included(high) => Some(high.to_sortable_bytes()),
            Bound::Excluded(high) => before(high.to_sortable_bytes()),
        };
        let (Some(low), Some(high)) = (low, high) else {
            return found.into_iter();
        };
        if low.as_ref() > high.as_ref() {
            return found.into_iter();
        }
        let _ = self.visit_node_values_in(
            property.column(),
            None,
            (low.as_ref(), high.as_ref()),
            |v, bytes| {
                let mut kept = V::Bytes::default();
                kept.as_mut().copy_from_slice(bytes);
                found.push((v, V::from_sortable_bytes(&kept)));
                ControlFlow::<Infallible>::Continue(())
            },
        );
        found.into_iter()
    }

    /// The nodes that have `label`, ascending. A node keeps its labels while it is being
    /// deleted and loses them once deleted.
    ///
    /// ```
    /// use lara_graph::{Graph, NodeLabel};
    ///
    /// const PERSON: NodeLabel = NodeLabel::new(0);
    ///
    /// let mut graph = Graph::new();
    /// let alice = graph.add_node()?;
    /// let _rock = graph.add_node()?;
    /// graph.add_node_label(alice, PERSON)?;
    /// assert_eq!(graph.nodes_with_label(PERSON).collect::<Vec<_>>(), [alice]);
    /// assert_eq!(graph.node_labels(alice)?, [PERSON]);
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    pub fn nodes_with_label(&self, label: NodeLabel) -> vec::IntoIter<NodeId> {
        let mut found = Vec::new();
        self.visit_nodes_with_label(label, None, |v| {
            found.push(v);
            ControlFlow::<Infallible>::Continue(())
        });
        found.into_iter()
    }

    /// `v`'s labels, ascending.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node.
    pub fn node_labels(&self, v: NodeId) -> Result<Vec<NodeLabel>, Error> {
        let mut labels = Vec::new();
        self.node_labels_into(v, &mut labels)?;
        Ok(labels)
    }

    /// Declares that `property`'s values are of type `V`, as the first value written under it
    /// does: for a property whose values are then written as bytes through the low-level
    /// interface, which keeps the kind declared.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `V` is wider than 16 bytes or `property` is declared with
    /// another width, [`Error::WrongKind`] when it is declared as wide with another kind,
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when there is no room for it.
    pub fn declare_property<V: Value>(&mut self, property: Property<V>) -> Result<(), Error> {
        let width = sortable_width::<V>()?;
        match self.kept_as(property, width)? {
            Some(width) => self.declare_column_kind(property.column(), width, V::KIND),
            None => Ok(()),
        }
    }

    /// Declares `column` with values `width` bytes wide, as raw bytes:
    /// [`Self::declare_column_kind`], which leaves the kind of a column already declared.
    pub(crate) fn declare_column(&mut self, column: Column, width: u8) -> Result<(), Error> {
        self.declare_column_kind(column, width, ValueKind::RawBytes)
    }

    /// Checks that `v` is a node and that `property` holds values of `V`'s width and kind:
    /// returns the width to declare when no value was written under `property` yet, and none
    /// otherwise.
    fn undeclared<V: Value>(&self, v: NodeId, property: Property<V>) -> Result<Option<u8>, Error> {
        self.known_node(v)?;
        self.kept_as(property, sortable_width::<V>()?)
    }

    /// Checks that `property` holds values of `width` bytes and of `V`'s kind, or that `V` is
    /// raw bytes, which any kind is read as: returns the width to declare when it is not
    /// declared yet, and none otherwise.
    fn kept_as<V: Value>(&self, property: Property<V>, width: u8) -> Result<Option<u8>, Error> {
        match self.column_shape(property.column()) {
            None => Ok(Some(width)),
            Some((have, _)) if have != width => Err(Error::WrongWidth),
            Some((_, kind)) if V::KIND == ValueKind::RawBytes || kind == V::KIND => Ok(None),
            Some(_) => Err(Error::WrongKind),
        }
    }

    /// Fails with [`Error::UnknownNode`] unless `v` is a node.
    fn known_node(&self, v: NodeId) -> Result<(), Error> {
        if u64::from(v.id()) < self.node_count_inner() {
            Ok(())
        } else {
            Err(Error::UnknownNode)
        }
    }
}

/// The width of `V`'s bytes as a property keeps them, 1 to 16.
fn sortable_width<V: Value>() -> Result<u8, Error> {
    u8::try_from(V::Bytes::default().as_ref().len())
        .ok()
        .filter(|width| (1..=MAX_COLUMN_WIDTH).contains(width))
        .ok_or(Error::WrongWidth)
}

/// `V`'s bytes, each `byte`: the least or the greatest value.
fn filled<V: Value>(byte: u8) -> V::Bytes {
    let mut bytes = V::Bytes::default();
    bytes.as_mut().fill(byte);
    bytes
}

/// The bytes just after `bytes`, as big-endian numbers; none after the greatest.
fn after<B: AsMut<[u8]>>(mut bytes: B) -> Option<B> {
    spell::step(bytes.as_mut(), spell::Way::Up).then_some(bytes)
}

/// The bytes just before `bytes`, as big-endian numbers; none before the least.
fn before<B: AsMut<[u8]>>(mut bytes: B) -> Option<B> {
    spell::step(bytes.as_mut(), spell::Way::Down).then_some(bytes)
}
