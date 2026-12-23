//! The graph's top layer for nodes: their labels, and their properties as values of a type
//! rather than bytes.
//!
//! A thin layer over the methods the proofs cover, as [`super::surface`] is for edges. A
//! property's width and kind are its values' type's, declared at the first value written under it; its
//! values are kept as [`Value::to_sortable_bytes`] gives them, so that a range of values is a
//! range of bytes.

use super::{Decoded, Form, Property, Value};
#[cfg(verus_keep_ghost)]
use crate::bucket::read::sink::SeenNodes;
use crate::bucket::read::sink::{Never, Reach};
#[cfg(verus_keep_ghost)]
use crate::bucket::read::{numbers, targets};
use crate::edge::{NodeId, ValueKind};
use crate::error::Error;
use crate::graph::Graph;
use crate::node::NodeState;
use crate::node::columns::{Column, MAX_COLUMN_WIDTH};
use crate::node::label::NodeLabel;
#[cfg(verus_keep_ghost)]
use crate::node::label::label_numbers;
#[cfg(verus_keep_ghost)]
use crate::node::postings::visited;
use crate::store::memory::Memory;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::{Bound, ControlFlow, RangeBounds};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::vec::into_iter_elts;

/// The nodes a read hands out, in turn.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Gathered {
    found: Vec<NodeId>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl View for Gathered {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Seq<u32> {
        numbers(self.found@)
    }
}

impl SeenNodes for Gathered {
    closed spec fn ok(&self) -> bool {
        true
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Gathered {
    /// A sink that took nothing.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.ok(),
            r@.len() == 0,
    ))]
    fn new() -> Self {
        Self { found: Vec::new() }
    }

    /// The nodes taken, in turn.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            numbers(r@) == self@,
    ))]
    fn nodes(self) -> Vec<NodeId> {
        self.found
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Reach<Never> for Gathered {
    #[inline]
    fn reach(&mut self, node: NodeId) -> ControlFlow<Never> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.found@;
        }
        self.found.push(node);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(numbers(self.found@) =~= numbers(before).push(node.number()));
        }
        ControlFlow::Continue(())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The ids of the nodes that are not deleted, ascending, as `petgraph` names them.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(Some(_)) ==> self.value_of(v, property.named()) is Some,
            r matches Ok(None) ==> self.value_of(v, property.named()) is None,
    ))]
    pub fn property<V: Value>(&self, v: NodeId, property: Property<V>) -> Result<Option<V>, Error> {
        let shape = self.shape_of::<V>(v)?;
        let mut bytes = V::Bytes::default();
        let found = self.property_into(v, property.column(), shape, bytes.as_mut())?;
        Ok(if found {
            Some(V::from_sortable_bytes(&bytes))
        } else {
            None
        })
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
    /// [`Error::WrongWidth`] when `V` is wider than 32 bytes or values of another width were
    /// written under `property`,
    /// [`Error::WrongKind`] when values as wide and of another kind were, [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when there is no room for it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_but_columns(old(self)),
            forall|c: Column, n: NodeId| c != property.named() || n != v ==> #[trigger] final(self).value_of(n, c) == old(self).value_of(n, c),
            r is Ok ==> final(self).value_of(v, property.named()) is Some,
            r is Err ==> final(self).value_of(v, property.named()) == old(self).value_of(v, property.named()),
    ))]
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
        let shape = self.shape_of::<V>(v)?;
        let bytes = value.to_sortable_bytes();
        self.put_property(v, property.column(), shape, bytes.as_ref())
    }

    /// Takes away `v`'s value of `property`, returning it.
    ///
    /// # Errors
    ///
    /// As [`Self::property`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).revalued(old(self), v, property.named()),
            r is Ok ==> final(self).value_of(v, property.named()) is None,
            r matches Ok(had) ==> had is Some == old(self).value_of(v, property.named()) is Some,
    ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            forall|i: int| 0 <= i < into_iter_elts(r).len()
                ==> self.value_of(#[trigger] into_iter_elts(r)[i].0, property.named()) is Some,
    ))]
    pub fn nodes_in_range<V: Value>(
        &self,
        property: Property<V>,
        range: impl RangeBounds<V>,
    ) -> vec::IntoIter<(NodeId, V)> {
        let Ok(width) = sortable_width::<V>() else {
            return Vec::new().into_iter();
        };
        let Ok(None) = self.column_typed(property.column(), (width, V::KIND)) else {
            return Vec::new().into_iter();
        };
        let low = sortable(range.start_bound());
        let high = sortable(range.end_bound());
        let Ok((stopped, found)) = self.visit_node_values_within_into(
            property.column(),
            (spelled(&low), spelled(&high)),
            Decoded::new(Form::Sortable),
        ) else {
            return Vec::new().into_iter();
        };
        if let Some(never) = stopped {
            never.absurd();
        }
        let r = found.into_iter();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < into_iter_elts(r).len()
                implies self.value_of(#[trigger] into_iter_elts(r)[i].0, property.named()) is Some by {
                let v = into_iter_elts(r)[i].0;
                let ns = targets(found@);
                assert(ns.contains(v.number()));
                let j = choose|j: int| 0 <= j < ns.len() && ns[j] == v.number();
                NodeId::lemma_number(ns[j]);
                NodeId::lemma_numbered(NodeId::numbered(ns[j]), v);
            }
        }
        r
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            visited(numbers(into_iter_elts(r)), |n: int| n < self.nodes() && self.carries(n, label.number()),
                0, self.nodes() as int, false),
    ))]
    pub fn nodes_with_label(&self, label: NodeLabel) -> vec::IntoIter<NodeId> {
        let (stopped, gathered) = self.nodes_with_label_into(label, None, Gathered::new());
        if let Some(never) = stopped {
            never.absurd();
        }
        gathered.nodes().into_iter()
    }

    /// `v`'s labels, ascending.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(labels) ==> v.number() < self.nodes() && label_numbers(labels@) == self.labels_of(v),
            r is Err ==> v.number() >= self.nodes(),
    ))]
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
    /// [`Error::WrongWidth`] when `V` is wider than 32 bytes or `property` is declared with
    /// another width, [`Error::WrongKind`] when it is declared as wide with another kind,
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when there is no room for it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|c: Column| c != property.named() ==> #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            final(self).inv(),
            final(self).same_but_columns(old(self)),
            forall|c: Column, n: NodeId| #[trigger] final(self).value_of(n, c) == old(self).value_of(n, c),
            forall|c: Column| c != property.named() ==> #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
    ))]
    pub fn declare_property<V: Value>(&mut self, property: Property<V>) -> Result<(), Error> {
        let width = sortable_width::<V>()?;
        self.declare_column_shape(property.column(), (width, V::KIND))
    }

    /// Declares `column` with values of `shape`'s width and kind, unless they are of another:
    /// what [`Self::declare_property`] and
    /// [`LowLevelMut::declare_column_kind`](crate::low_level::LowLevelMut::declare_column_kind)
    /// do.
    ///
    /// # Errors
    ///
    /// [`Self::declare_property`]'s.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|c: Column| c != column ==> #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            final(self).inv(),
            final(self).same_but_columns(old(self)),
            forall|c: Column, n: NodeId| #[trigger] final(self).value_of(n, c) == old(self).value_of(n, c),
            forall|c: Column| c != column ==> #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            r is Ok ==> final(self).column_width_of(column) == shape.0,
            r is Ok ==> shape.1 == ValueKind::RawBytes || final(self).column_kind_of(column) == shape.1,
    ))]
    pub(crate) fn declare_column_shape(
        &mut self,
        column: Column,
        shape: (u8, ValueKind),
    ) -> Result<(), Error> {
        match self.column_typed(column, shape)? {
            Some(width) => self.declare_column_kind(column, width, shape.1),
            None => Ok(()),
        }
    }

    /// Declares `column` with values `width` bytes wide, as raw bytes:
    /// [`Self::declare_column_kind`], which leaves the kind of a column already declared.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|c: Column| c != column ==> #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            final(self).inv(),
            final(self).same_but_columns(old(self)),
            forall|c: Column, n: NodeId| #[trigger] final(self).value_of(n, c) == old(self).value_of(n, c),
            forall|c: Column| c != column ==> #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            r is Ok ==> final(self).column_width_of(column) == width,
            r is Err ==> final(self).column_width_of(column) == old(self).column_width_of(column),
    ))]
    pub(crate) fn declare_column(&mut self, column: Column, width: u8) -> Result<(), Error> {
        self.declare_column_kind(column, width, ValueKind::RawBytes)
    }

    /// The width and kind of `V`'s values as a property keeps them, for a read or write of
    /// node `v`'s: an error of `v`'s, which is not a node, before one of `V`'s, which is too wide.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(shape) ==> 1 <= shape.0 <= MAX_COLUMN_WIDTH,
            v.number() >= self.nodes() && r is Err ==> r == Err::<(u8, ValueKind), Error>(Error::UnknownNode),
    ))]
    fn shape_of<V: Value>(&self, v: NodeId) -> Result<(u8, ValueKind), Error> {
        match sortable_width::<V>() {
            Ok(width) => Ok((width, V::KIND)),
            Err(e) if u64::from(v.id()) < self.node_count_inner() => Err(e),
            Err(_) => Err(Error::UnknownNode),
        }
    }
}

/// `bound`, spelled as a property keeps its values.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sortable<V: Value>(bound: Bound<&V>) -> Bound<V::Bytes> {
    match bound {
        Bound::Included(v) => Bound::Included(v.to_sortable_bytes()),
        Bound::Excluded(v) => Bound::Excluded(v.to_sortable_bytes()),
        Bound::Unbounded => Bound::Unbounded,
    }
}

/// `bound`'s bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn spelled<B: AsRef<[u8]>>(bound: &Bound<B>) -> Bound<&[u8]> {
    match bound {
        Bound::Included(v) => Bound::Included(v.as_ref()),
        Bound::Excluded(v) => Bound::Excluded(v.as_ref()),
        Bound::Unbounded => Bound::Unbounded,
    }
}

/// The width of `V`'s bytes as a property keeps them, 1 to 16.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Ok(w) ==> 1 <= w <= MAX_COLUMN_WIDTH,
))]
fn sortable_width<V: Value>() -> Result<u8, Error> {
    let bytes = V::Bytes::default();
    match u8::try_from(bytes.as_ref().len()) {
        Ok(width) if width != 0 && width <= MAX_COLUMN_WIDTH => Ok(width),
        _ => Err(Error::WrongWidth),
    }
}
