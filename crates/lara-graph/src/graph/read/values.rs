//! Reading edge values: one edge's, chosen positions', and scans of a bucket's values alone or
//! with its edges.

use crate::bucket::slots::{self};
use crate::bucket::store::visit_joined;
use crate::bucket::{LabelBucketKey, Migration};
use crate::error::Error;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{Adjacency, EdgeLabel, EdgeRef, Neighbor, NodeId, Position};
use crate::id::{ValueVersion, Width};
use crate::input::Order;
use crate::node::layout::Layout;
use alloc::vec::Vec;
use core::ops::ControlFlow;

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// The width of `label`'s values, if it has been declared.
    #[must_use]
    pub fn width(&self, label: EdgeLabel) -> Option<Width> {
        self.widths.get(label)
    }

    /// The version of `label`'s current value layout ([`Self::change_width`]), if it has a width.
    #[must_use]
    pub fn value_version(&self, label: EdgeLabel) -> Option<ValueVersion> {
        self.widths.schema(label).map(|s| s.version)
    }

    /// The version the values of `v`'s `adjacency` bucket are in, and so how to decode
    /// what reads return from it: an older one until [`Self::migrate_values`] has rewritten them,
    /// the label's current one for a bucket that holds none yet. `None` for a label without a
    /// width or a node without the bucket.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`].
    pub fn bucket_value_version(
        &self,
        v: NodeId,
        adjacency: Adjacency,
    ) -> Result<Option<ValueVersion>, Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        let Some(schema) = self.widths.schema(label) else {
            self.check(v)?;
            return Ok(None);
        };
        let bucket = self.read_label_bucket(v, LabelBucketKey { label, direction })?;
        Ok(bucket.map(|b| {
            b.cells()
                .map_or(schema.version, |c| c.version_given(schema.version))
        }))
    }

    /// Whether [`Self::migrate_values`] has work in `v`'s `adjacency` bucket: it holds
    /// values in an older version, or a migration is under way.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`].
    pub fn needs_migration(&self, v: NodeId, adjacency: Adjacency) -> Result<bool, Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        let Some(schema) = self.widths.schema(label) else {
            self.check(v)?;
            return Ok(false);
        };
        let bucket = self.read_label_bucket(v, LabelBucketKey { label, direction })?;
        Ok(bucket
            .and_then(|b| b.cells())
            .is_some_and(|c| !c.is_current(schema.version) || c.migration == Migration::UnderWay))
    }

    /// Replaces `out` with the value of the live edge `half` belongs to, as `half`'s bucket holds
    /// it (empty for a label without a width); whether `half` is live. `out` is left empty when it
    /// is not.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`].
    pub fn edge_value(&self, half: EdgeRef, out: &mut Vec<u8>) -> Result<bool, Error> {
        out.clear();
        let Some(bucket) = self.read_label_bucket(half.node(), LabelBucketKey::of(half))? else {
            return Ok(false);
        };
        let edges = self.bucket_view();
        if slots::get(&bucket.slots, half.position(), &edges.pages()).is_none() {
            return Ok(false);
        }
        edges.read_value(&bucket, self.widths.get(half.label()), half.position(), out);
        Ok(true)
    }

    /// Replaces `out` with the values at `positions` of `v`'s `adjacency` bucket, one width each,
    /// in the order given: zeros for a hole, a position past the end or no write yet.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`].
    pub fn values_at(
        &self,
        v: NodeId,
        adjacency: Adjacency,
        positions: &[Position],
        out: &mut Vec<u8>,
    ) -> Result<(), Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        let width = self.widths.get(label).map_or(0, |w| usize::from(w.get()));
        let found = self.find_label_bucket(v, LabelBucketKey { label, direction })?;
        out.clear();
        match &found {
            Some(found) => {
                self.bucket_view().read_values(
                    &found.bucket,
                    self.widths.get(label),
                    positions,
                    out,
                );
            }
            None => out.resize(positions.len() * width, 0),
        }
        Ok(())
    }

    /// Calls `f` with the value of every position of `v`'s `adjacency` bucket in `order`,
    /// until it breaks: the first phase of a values-first traversal. Reads the value plane only,
    /// skipping pages the slot index marks all dead; other removed positions come with their last
    /// value, so the second phase ([`Self::neighbors_at`]) drops them.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`].
    pub fn visit_values<B>(
        &self,
        v: NodeId,
        adjacency: Adjacency,
        order: Order,
        mut f: impl FnMut(Position, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        let Some(bucket) = self.read_label_bucket(v, LabelBucketKey { label, direction })? else {
            return Ok(None);
        };
        Ok(self
            .bucket_view()
            .visit_values_in(&bucket, || self.widths.get(label), order, &mut f))
    }

    /// Calls `f` with each live edge of `v`'s `adjacency` bucket and its value, in
    /// `order`, until it breaks.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`].
    pub fn visit_neighbors_with_values<B>(
        &self,
        v: NodeId,
        adjacency: Adjacency,
        order: Order,
        mut f: impl FnMut(Neighbor, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        let Some(bucket) = self.read_label_bucket(v, LabelBucketKey { label, direction })? else {
            return Ok(None);
        };
        let width = self.widths.get(label);
        Ok(visit_joined(
            &self.bucket_view().pages(),
            &bucket,
            width,
            order,
            &mut f,
        ))
    }
}
