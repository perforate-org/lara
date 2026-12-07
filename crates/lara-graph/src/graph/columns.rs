//! Node columns: a fixed-width value per node, for the nodes given one (see `node::columns`).

use crate::error::Error;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{Column, NodeId, Width};
use crate::node::columns::Within;
use crate::node::layout::Layout;
use crate::outcome::Progress;
use core::num::NonZeroU32;
use core::ops::{Bound, ControlFlow};

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Declares `column`, whose values are `width` bytes. Constant time: no node has a value
    /// until one is written. Declaring the same width again changes nothing.
    ///
    /// Values up to eight bytes are stored as their difference from the smallest of their block
    /// of 512 node ids, read as big-endian unsigned integers: give numbers in an order-preserving
    /// big-endian encoding and a block of close values takes a byte or two each.
    ///
    /// # Errors
    ///
    /// [`Error::ColumnWidthConflict`] if `column` already has another width,
    /// [`Error::OutOfMemory`]. On error nothing changes.
    pub fn declare_column(&mut self, column: Column, width: Width) -> Result<(), Error> {
        let before = self.columns.root();
        let mut lists = self.edges.lists_mut();
        self.columns.declare(&mut lists, column, width)?;
        drop(lists);
        self.publish_columns(before);
        Ok(())
    }

    /// `column`'s width, if it is declared.
    #[must_use]
    pub fn column_width(&self, column: Column) -> Option<Width> {
        self.columns.width(column)
    }

    /// One bounded step of dropping `column`: releases up to `budget` blocks of 512 node ids'
    /// values, and once none is left the column itself, returning [`Progress::Done`]. Until then
    /// the column keeps the values not yet released. Never allocates.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`].
    pub fn drop_column(&mut self, column: Column, budget: NonZeroU32) -> Result<Progress, Error> {
        let before = self.columns.root();
        let mut lists = self.edges.lists_mut();
        let progress = self.columns.drop_step(&mut lists, column, budget)?;
        drop(lists);
        self.publish_columns(before);
        Ok(progress)
    }

    /// Fills `out` with `v`'s value in `column`; whether it has one. A node keeps its values
    /// through deletion until they are cleared.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::Proxy`], [`Error::UndeclaredColumn`], or
    /// [`Error::WrongColumnValueLength`] when `out` is not the column's width. On error `out` is
    /// unchanged.
    pub fn node_value(&self, v: NodeId, column: Column, out: &mut [u8]) -> Result<bool, Error> {
        self.check_local(v)?;
        self.columns.check(column, out)?;
        self.columns
            .read(&self.edges.store().pages(), (column, v), out)
    }

    /// Gives `v` the value `value` in `column`. A value is written in place when its block
    /// stores it as it stands, else the block of 512 ids it is in is stored anew (at most a page
    /// for values up to eight bytes).
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::Proxy`], [`Error::UndeclaredColumn`],
    /// [`Error::WrongColumnValueLength`], [`Error::OutOfMemory`]. On error nothing changes.
    pub fn set_node_value(&mut self, v: NodeId, column: Column, value: &[u8]) -> Result<(), Error> {
        self.check_local(v)?;
        self.columns.check(column, value)?;
        let before = self.columns.root();
        let mut lists = self.edges.lists_mut();
        self.columns.set(&mut lists, (column, v), value)?;
        drop(lists);
        self.publish_columns(before);
        Ok(())
    }

    /// Gives each of `nodes` (in any order; repeats count once) the value `value` in `column`, storing each
    /// block of 512 ids once: a default for the nodes of a label, say.
    ///
    /// # Errors
    ///
    /// As [`Self::set_node_value`], for the first node that fails a check. On error nothing
    /// changes.
    pub fn fill_node_values(
        &mut self,
        column: Column,
        nodes: &[NodeId],
        value: &[u8],
    ) -> Result<(), Error> {
        self.columns.check(column, value)?;
        for &v in nodes {
            self.check_local(v)?;
        }
        let mut sorted = nodes.to_vec();
        sorted.sort_unstable_by_key(|v| v.index());
        sorted.dedup();
        let before = self.columns.root();
        let mut lists = self.edges.lists_mut();
        self.columns.fill(&mut lists, column, (&sorted, value))?;
        drop(lists);
        self.publish_columns(before);
        Ok(())
    }

    /// Clears `v`'s value in `column`; whether it had one.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::Proxy`], [`Error::UndeclaredColumn`],
    /// [`Error::OutOfMemory`] (clearing a value inside a block stores the block anew). On error
    /// nothing changes.
    pub fn clear_node_value(&mut self, v: NodeId, column: Column) -> Result<bool, Error> {
        self.check_local(v)?;
        let before = self.columns.root();
        let mut lists = self.edges.lists_mut();
        let cleared = self.columns.clear(&mut lists, (column, v))?;
        drop(lists);
        self.publish_columns(before);
        Ok(cleared)
    }

    /// Calls `f` with each node that has a value in `column`, and the value, in ascending id
    /// order, starting after `after` (from the first node for `None`), until it breaks; returns
    /// the break value. Reads a block of 512 ids' values at a time.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`].
    pub fn visit_node_values<B>(
        &self,
        column: Column,
        after: Option<NodeId>,
        mut f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let from = after.map_or(0, |v| v.index().saturating_add(1));
        self.columns.visit(
            &self.edges.store().pages(),
            (column, from, self.nodes.count()),
            &Within::ALL,
            &mut f,
        )
    }

    /// As [`Self::visit_node_values`], for the values in `range` only, compared as big-endian
    /// unsigned integers (byte by byte for values wider than eight bytes). For values up to eight
    /// bytes, a block of 512 ids whose smallest and largest value leave it out of `range` is not
    /// read.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`], or [`Error::WrongColumnValueLength`] when a bound is not the
    /// column's width.
    pub fn visit_node_values_in<B>(
        &self,
        column: Column,
        after: Option<NodeId>,
        range: (Bound<&[u8]>, Bound<&[u8]>),
        mut f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let width = self
            .columns
            .width(column)
            .ok_or(Error::UndeclaredColumn(column))?;
        for bound in [range.0, range.1] {
            if let Bound::Included(bytes) | Bound::Excluded(bytes) = bound {
                self.columns.check(column, bytes)?;
            }
        }
        let from = after.map_or(0, |v| v.index().saturating_add(1));
        self.columns.visit(
            &self.edges.store().pages(),
            (column, from, self.nodes.count()),
            &Within::new(width, range),
            &mut f,
        )
    }

    /// Records the column directory's root in the node labels header, when it moved from
    /// `before`.
    fn publish_columns(&self, before: crate::bucket::values::Plane) {
        let root = self.columns.root();
        if root != before {
            self.labels.set_columns_root(root);
        }
    }

    /// Checks that `v` is a local node.
    pub(super) fn check_local(&self, v: NodeId) -> Result<(), Error> {
        if v.is_proxy() {
            return Err(Error::Proxy(v));
        }
        if self.nodes.contains(v) {
            Ok(())
        } else {
            Err(Error::UnknownNode(v))
        }
    }
}
