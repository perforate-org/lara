//! The graph: nodes, and labeled edges kept in buckets sorted by their other end.

#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
use crate::bucket::{Bucket, PAGES_PER_EDGE, Scratch, Visit, Want};
use crate::edge::{Direction, Key, Label, NodeId, Width};
use crate::error::{Error, OpenError};
use crate::labels::Labels;
use crate::record::Record;
use crate::store::{NODE_RECORD, Store};
use alloc::vec::Vec;
use core::cell::Cell;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A labeled multigraph on one memory.
///
/// Every edge is kept twice, as an out-edge of its source and an in-edge of its target, each in
/// the bucket of its node, label and direction, sorted by the other end. Parallel edges are a
/// multiset: removing an edge removes one of them. Edges have no ids or positions; a caller that
/// tells parallel edges apart keeps that apart (a key-value store, or a discriminator at the start
/// of the edge's value).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
pub struct Graph<M: Memory> {
    store: Store<M>,
    labels: Labels,
    scratch: Scratch,
    buffer: Buffer,
    /// Each node's heads, in the order its record names them.
    #[cfg(verus_keep_ghost)]
    heads: Ghost<Seq<Seq<Head>>>,
}

/// Pages a read moves leaves through, taken while a read runs.
///
/// Opaque to the proofs, which nothing they check reads: a read only borrows it as room.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
struct Buffer(Cell<Vec<u8>>);

/// Out-buckets this small are searched without reading the target's record.
const SMALL_SIDE: u32 = 32;

impl<M: Memory> Graph<M> {
    /// An empty graph in `memory`, which it formats.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] when an empty memory cannot grow to its first page.
    pub fn new(memory: M) -> Result<Self, Error> {
        let mut store = Store::format(memory)?;
        let labels = Labels::format(&mut store);
        Ok(Self::with(store, labels))
    }

    /// The graph a memory holds: one that [`Self::into_memory`] gave back, unchanged since.
    ///
    /// The proofs take that as a precondition rather than check it: they hand what the graph saved
    /// of itself back to the store. Only the header is checked here, cheaply, so that a memory
    /// holding something else is refused.
    ///
    /// # Errors
    ///
    /// [`OpenError::NotAGraph`] when the memory does not hold one, [`OpenError::Corrupt`] when its
    /// header is inconsistent.
    pub fn open(memory: M) -> Result<Self, OpenError> {
        let store = Store::open(memory)?;
        let labels = Labels::load(&store);
        Ok(Self::with(store, labels))
    }

    /// The graph a memory holds, checked through: unlike [`Self::open`], nothing is taken on
    /// trust. Every free list and the node table are read and checked, so a memory that another
    /// program wrote, or that changed since [`Self::into_memory`] gave it back, opens only if
    /// the store's structures in it are sound. It reads every page those structures hold, and
    /// takes one byte of the heap for every 128 of the memory while it runs.
    ///
    /// # Errors
    ///
    /// [`OpenError::NotAGraph`] when the memory does not hold one, [`OpenError::Corrupt`] when its
    /// header is inconsistent or its structures overlap, name the header, or run past the memory.
    pub fn open_checked(memory: M) -> Result<Self, OpenError> {
        let store = Store::open_checked(memory)?;
        let labels = Labels::load(&store);
        Ok(Self::with(store, labels))
    }

    fn with(store: Store<M>, labels: Labels) -> Self {
        Self {
            store,
            labels,
            scratch: Scratch::new(),
            buffer: Buffer(Cell::new(Vec::new())),
            #[cfg(verus_keep_ghost)]
            heads: Ghost::assume_new_fallback(|| unreachable!()),
        }
    }

    /// The memory back.
    pub fn into_memory(self) -> M {
        self.store.into_memory()
    }

    /// How many nodes there are.
    #[must_use]
    pub const fn node_count(&self) -> u64 {
        self.store.node_count()
    }

    /// Adds a node, returning its id.
    ///
    /// # Errors
    ///
    /// [`Error::NodeIdsExhausted`] when every id is taken, [`Error::OutOfMemory`] when the memory
    /// cannot grow.
    pub fn add_node(&mut self) -> Result<NodeId, Error> {
        let id = self.store.add_node()?;
        let node = u32::try_from(id).map_err(|_| Error::NodeIdsExhausted)?;
        let at = self.store.record_at(id);
        self.store.write_record(at, 0, &[0; NODE_RECORD]);
        Ok(NodeId::new(node))
    }

    /// Declares that `label`'s edges carry values of `width` bytes (none until declared).
    ///
    /// # Errors
    ///
    /// [`Error::LabelInUse`] when edges of `label` were added with another width.
    pub fn declare_width(&mut self, label: Label, width: Width) -> Result<(), Error> {
        self.labels.declare(&mut self.store, label, width)
    }

    /// The width of `label`'s values.
    #[must_use]
    pub fn width(&self, label: Label) -> Width {
        self.labels.width(label)
    }

    /// Adds an edge from `source` to `target`, with a value of zeros if `label` carries values.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    pub fn add_edge(&mut self, source: NodeId, label: Label, target: NodeId) -> Result<(), Error> {
        let zeros = [0; 16];
        let width = self.labels.width(label).len();
        self.add_edge_with(
            source,
            label,
            target,
            zeros.get(..width).unwrap_or_default(),
        )
    }

    /// Adds an edge from `source` to `target` carrying `value`. Nothing changes when it fails.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label` declares,
    /// [`Error::UnknownNode`] when an end is not a node, [`Error::TooManyKeys`] when an end has
    /// buckets of as many keys as a node can, [`Error::BucketFull`] when a bucket can grow no more,
    /// and [`Error::OutOfMemory`] when the memory cannot grow.
    pub fn add_edge_with(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &[u8],
    ) -> Result<(), Error> {
        if value.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        let (out, into) = (
            Key::new(label, Direction::Out),
            Key::new(label, Direction::In),
        );
        let from = self.record(source).ok_or(Error::UnknownNode)?;
        let to = self.record(target).ok_or(Error::UnknownNode)?;
        self.store.ensure(PAGES_PER_EDGE)?;
        let loop_edge = source == target;
        let found_out = from.find(&self.store, out);
        let found_in = if loop_edge { &from } else { &to }.find(&self.store, into);
        let (lack_out, lack_in) = (
            usize::from(found_out.is_none()),
            usize::from(found_in.is_none()),
        );
        let room = if loop_edge {
            from.has_room_for(lack_out + lack_in)
        } else {
            from.has_room_for(lack_out) && to.has_room_for(lack_in)
        };
        if !room {
            return Err(Error::TooManyKeys);
        }
        let full =
            |found: &Option<Bucket>| found.as_ref().is_some_and(|b| !b.has_room(&self.store));
        if full(&found_out) || full(&found_in) {
            return Err(Error::BucketFull);
        }
        self.labels.use_label(&mut self.store, label);
        self.insert((from, found_out), out, target, value)?;
        if loop_edge {
            let to = self.record(target).ok_or(Error::Corrupt)?;
            let found = to.find(&self.store, into);
            self.insert((to, found), into, source, value)
        } else {
            self.insert((to, found_in), into, source, value)
        }
    }

    /// Inserts one half: `other` into the bucket of `key` at `record`, `found` there or made.
    fn insert(
        &mut self,
        (record, found): (Record, Option<Bucket>),
        key: Key,
        other: NodeId,
        value: &[u8],
    ) -> Result<(), Error> {
        let mut bucket = match found {
            Some(bucket) => bucket,
            None => record
                .make(&mut self.store, &self.labels, key)
                .ok_or(Error::Corrupt)?,
        };
        bucket.insert(&mut self.store, &mut self.scratch, other.index(), value);
        Ok(())
    }

    /// Removes one edge from `source` to `target`, returning whether there was one.
    pub fn remove_edge(&mut self, source: NodeId, label: Label, target: NodeId) -> bool {
        let width = self.labels.width(label);
        let Some(mut out) = self.bucket(source, Key::new(label, Direction::Out)) else {
            return false;
        };
        let Some(spot) = out.find(&self.store, target.index(), Want::Target) else {
            return false;
        };
        let mut room = [0; 16];
        let value = room.get_mut(..width.len()).unwrap_or_default();
        out.read(&self.store, spot, value);
        out.remove(&mut self.store, &mut self.scratch, spot, width);
        if let Some(mut into) = self.bucket(target, Key::new(label, Direction::In))
            && let Some(spot) = into.find(&self.store, source.index(), Want::Edge(value))
        {
            into.remove(&mut self.store, &mut self.scratch, spot, width);
        }
        true
    }

    /// Whether there is an edge from `source` to `target`.
    #[must_use]
    pub fn contains_edge(&self, source: NodeId, label: Label, target: NodeId) -> bool {
        self.smaller_side(source, label, target)
            .is_some_and(|(bucket, other)| bucket.contains(&self.store, other.index()))
    }

    /// How many edges of `label` `node` has in `direction`.
    #[must_use]
    pub fn degree(&self, node: NodeId, label: Label, direction: Direction) -> u32 {
        self.bucket(node, Key::new(label, direction))
            .map_or(0, |b| b.count())
    }

    /// Reads the value of an edge from `source` to `target` into `out`, returning whether there
    /// is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as `label` declares.
    pub fn edge_value(
        &self,
        source: NodeId,
        label: Label,
        target: NodeId,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        if out.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        let Some((bucket, other)) = self.smaller_side(source, label, target) else {
            return Ok(false);
        };
        Ok(bucket.value(&self.store, other.index(), out))
    }

    /// Sets the value of an edge from `source` to `target`, at both ends, returning whether there
    /// is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label` declares.
    pub fn set_edge_value(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &[u8],
    ) -> Result<bool, Error> {
        if value.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        let Some(mut out) = self.bucket(source, Key::new(label, Direction::Out)) else {
            return Ok(false);
        };
        let Some(spot) = out.find(&self.store, target.index(), Want::Target) else {
            return Ok(false);
        };
        let mut room = [0; 16];
        let was = room.get_mut(..value.len()).unwrap_or_default();
        out.read(&self.store, spot, was);
        out.set(&mut self.store, spot, value);
        if let Some(mut into) = self.bucket(target, Key::new(label, Direction::In))
            && let Some(spot) = into.find(&self.store, source.index(), Want::Edge(was))
        {
            into.set(&mut self.store, spot, value);
        }
        Ok(true)
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction`, in
    /// storage order: ascending, except within large buckets, where recent edges follow.
    pub fn visit(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        mut f: impl FnMut(NodeId),
    ) {
        self.read(node, Key::new(label, direction), |bucket, store, buffer| {
            bucket.visit(store, buffer, |t| f(NodeId::new(t)));
        });
    }

    /// The nodes at the other end of `node`'s edges of `label` in `direction`, in storage order,
    /// into `out` (cleared first).
    pub fn neighbors(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        self.collect(node, Key::new(label, direction), Visit::Stored, out);
    }

    /// The nodes at the other end of `node`'s edges of `label` in `direction`, ascending, into
    /// `out` (cleared first).
    pub fn sorted_neighbors(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        self.collect(node, Key::new(label, direction), Visit::Sorted, out);
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction` and
    /// the edge's value, in storage order.
    pub fn visit_values(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        mut f: impl FnMut(NodeId, &[u8]),
    ) {
        let width = self.labels.width(label).len();
        self.read(node, Key::new(label, direction), |bucket, store, buffer| {
            bucket.visit_values(store, buffer, width, |t, v| f(NodeId::new(t), v));
        });
    }

    fn collect(&self, node: NodeId, key: Key, order: Visit, out: &mut Vec<NodeId>) {
        out.clear();
        self.read(node, key, |bucket, store, buffer| {
            bucket.neighbors(store, buffer, order, out);
        });
    }

    /// Runs `f` on the bucket of `key` at `node`, if there is one, with the read buffer.
    fn read(&self, node: NodeId, key: Key, f: impl FnOnce(&Bucket, &Store<M>, &mut Vec<u8>)) {
        if let Some(bucket) = self.bucket(node, key) {
            let mut buffer = self.buffer.0.take();
            f(&bucket, &self.store, &mut buffer);
            self.buffer.0.set(buffer);
        }
    }

    /// `node`'s record, if it is a node.
    fn record(&self, node: NodeId) -> Option<Record> {
        Record::read(&self.store, node.index())
    }

    /// The bucket of `key` at `node`, if there is one.
    /// The cheaper end to search for an edge from `source` to `target`, with the node to look
    /// for there; `None` when either end lacks a bucket of `label`.
    fn smaller_side(
        &self,
        source: NodeId,
        label: Label,
        target: NodeId,
    ) -> Option<(Bucket, NodeId)> {
        let out = self.bucket(source, Key::new(label, Direction::Out))?;
        if out.count() <= SMALL_SIDE {
            return Some((out, target));
        }
        let into = self.bucket(target, Key::new(label, Direction::In))?;
        Some(if out.count() <= into.count() {
            (out, target)
        } else {
            (into, source)
        })
    }

    fn bucket(&self, node: NodeId, key: Key) -> Option<Bucket> {
        self.record(node)?.find(&self.store, key)
    }
}

#[cfg(verus_keep_ghost)]
mod model;
#[cfg(test)]
mod tests;
