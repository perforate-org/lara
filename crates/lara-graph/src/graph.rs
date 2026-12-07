//! The graph: label buckets of edge halves per node and direction, over four memories.
//!
//! The nodes memory is laid out in `node::store`, the node labels memory in `node::labels`.

use crate::bucket::LabelBucketKey;
use crate::error::Error;
use crate::id::{NodeId, NodeState};
use crate::node::columns::Columns;
use crate::node::label_bucket_list::{Change, LabelBucketList, Probe};
use crate::node::labels::LabelStore;
use crate::node::layout::{Inline, Layout};
use crate::node::record::{self, RECORD_BYTES, Record};
use crate::node::store::{NodeStore, RecordLines};
use crate::store::corrupt::corrupt;
use crate::store::page_store::PageStore;

/// The layout version of every memory's header.
const VERSION: u8 = 1;

/// A multigraph with dense node ids and labeled edges, directed or undirected.
///
/// Every edge is stored at both ends (see [`EdgeRef`](crate::id::EdgeRef)), so traversal runs either way. Each
/// `(node, label, direction)` has a bucket addressed by [`Position`](crate::id::Position). Positions are stable:
/// removing an edge leaves a hole that a later insert may fill, and only [`Graph::compact`] moves
/// edges.
///
/// The two halves of an edge are matched by rank: the k-th live entry to `v` in `u`'s out
/// bucket pairs with the k-th live entry to `u` in `v`'s in bucket (undirected alike). Inserts
/// and compaction keep entries to one node in insertion order, so the ranks stay aligned
/// without links between the halves.
///
/// Reading one bucket costs a node read, a label bucket list read and one data read (a few more
/// past 1024 edges). An insert or removal copies at most one run of under 1024 edges or one page of
/// index.
///
/// `S` is the memories' type: one [`Memory`](crate::Memory) type for all four, or a
/// [`Memories`] naming one per role. `L` is how its node records hold label buckets:
/// [`Inline`] (the default) or [`Compact`](crate::Compact), fixed when the graph is formatted.
///
/// A read that gives a list fills a `Vec` the caller passes last, `out`, so that a traversal
/// reuses one buffer: it replaces what `out` held, and on error leaves it as it was. A read that
/// stops early takes a callback (`visit_*`) and returns its break value.
///
/// # The everyday operations
///
/// - Opening: [`Graph::init`], or [`Graph::format`] and [`Graph::load`] apart.
/// - Nodes: [`Graph::add_node`], [`Graph::add_nodes`], [`Graph::node_state`],
///   [`Graph::begin_delete`] then [`Graph::delete_step`].
/// - Node labels: [`Graph::add_node_label`], [`Graph::remove_node_label`],
///   [`Graph::set_node_labels`], [`Graph::node_labels`], [`Graph::has_node_label`],
///   [`Graph::visit_nodes_with_label`].
/// - Edges: [`Graph::add_edge`], [`Graph::add_edges`], [`Graph::remove_edge`],
///   [`Graph::remove_edges_between`], [`Graph::set_edge_value`], [`Graph::edge_value`].
/// - Traversal: [`Graph::neighbors`], [`Graph::visit_neighbors`],
///   [`Graph::visit_neighbors_with_values`], [`Graph::visit_all_neighbors`], [`Graph::degree`],
///   [`Graph::contains_edge`], [`Graph::visit_edges_between`], and [`Graph::read_batch`] for many
///   nodes at once.
/// - Node columns: [`Graph::declare_column`], [`Graph::set_node_value`],
///   [`Graph::fill_node_values`], [`Graph::clear_node_value`], [`Graph::node_value`],
///   [`Graph::visit_node_values`], [`Graph::drop_column`].
/// - Shared neighbours: [`Graph::sorted_neighbors`], [`Graph::common_neighbors`],
///   [`Graph::neighbor_set`] with [`Graph::common_with`].
///
/// # Positions, maintenance and value layouts
///
/// For callers that keep positions or spread work out themselves: [`Edge::placement`](crate::Edge::placement),
/// [`Graph::bulk_load`], [`Graph::visit_window`], [`Graph::nth_position`],
/// [`Graph::neighbors_at`], [`Graph::values_at`], [`Graph::visit_values`], [`Graph::counterpart`],
/// [`Graph::holes`], [`Graph::compact`], [`Graph::deleting_set`] with [`Graph::sweep`], and the
/// value width's evolution: [`Graph::declare_width`], [`Graph::change_width`],
/// [`Graph::migrate_values`], [`Graph::needs_migration`].
pub struct Graph<S: GraphMemories, L: Layout = Inline> {
    nodes: NodeStore<S::Nodes, S::Proxies, L>,
    labels: LabelStore<S::NodeLabels>,
    /// The page store: label buckets, the label bucket lists beside them, node label data and
    /// node columns.
    pages: PageStore<S::Pages>,
    /// Mirrors the label width table, which the label bucket lists' pages hold.
    widths: Widths,
    /// Mirrors the node column directory, which the page store holds.
    columns: Columns,
}

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// A graph over formatted memories, with its header mirrors loaded.
    fn assemble(
        nodes: NodeStore<S::Nodes, S::Proxies, L>,
        labels: LabelStore<S::NodeLabels>,
        pages: PageStore<S::Pages>,
    ) -> Self {
        let widths = Widths::load(nodes.widths_root(), &pages);
        let columns = Columns::load(labels.columns_root(), &pages.pages());
        Self {
            nodes,
            labels,
            pages,
            widths,
            columns,
        }
    }

    /// The bucket store as reads see it.
    fn bucket_view(&self) -> BucketView<'_, S::Pages> {
        BucketView::new(&self.pages)
    }

    fn check(&self, v: NodeId) -> Result<(), Error> {
        if self.nodes.contains(v) {
            Ok(())
        } else {
            Err(Error::UnknownNode(v))
        }
    }

    /// Inlined, as [`Self::state`] is: a node state read cost 7 % more as a call, and since
    /// records have a layout, left to the compiler it became a call and a compact graph's
    /// one-hop reads cost about 15 % more instructions.
    #[expect(clippy::inline_always, reason = "measured: see the doc")]
    #[inline(always)]
    fn record(&self, v: NodeId) -> Result<Record<L>, Error> {
        self.check(v)?;
        Ok(Record::decode(self.nodes.record_bytes(v)))
    }

    /// `v`'s state alone, without decoding its record's list.
    #[inline]
    fn state(&self, v: NodeId) -> Result<NodeState, Error> {
        self.check(v)?;
        Ok(record::state_of(self.nodes.record_bytes(v)))
    }

    /// A known node's record, undecoded: a whole record or the state alone decodes from it.
    fn record_bytes(&self, v: NodeId) -> [u8; RECORD_BYTES] {
        self.nodes.record_bytes(v)
    }

    /// Hints that `v`'s record will be read soon: a batch's first stage.
    fn prefetch_record(&self, v: NodeId) {
        self.nodes.prefetch_record(v);
    }

    /// [`Self::record_bytes`] through a batch's line of records.
    #[expect(clippy::inline_always, reason = "see RecordLines::bytes_of")]
    #[inline(always)]
    fn line_record_bytes(&self, lines: &mut RecordLines, v: NodeId) -> [u8; RECORD_BYTES] {
        lines.bytes_of(&self.nodes, v)
    }

    /// `v`'s label bucket list. Always inlined: every bucket lookup starts here, and as a call it
    /// cost a node's degree about 50 instructions (`degree_1024`).
    #[expect(clippy::inline_always, reason = "measured: see the doc")]
    #[inline(always)]
    fn label_bucket_list(&self, v: NodeId) -> Result<Option<LabelBucketList<L>>, Error> {
        self.check(v)?;
        Ok(record::list_of(self.record_bytes(v)))
    }

    /// Rewrites an existing node's record. Cannot fail.
    fn write_record(&self, v: NodeId, record: Record<L>) {
        self.nodes.write(v, record);
    }

    /// Publishes `v`'s new label bucket list in `record`, the record `v` has, after a bucket of
    /// `added` joined it, or none did.
    fn set_label_bucket_list(
        &self,
        v: NodeId,
        record: Record<L>,
        (list, change): (Option<LabelBucketList<L>>, Change),
    ) {
        self.write_record(v, record.with_list(list, change));
    }

    /// Where a lookup of `key` in `v`'s label bucket list reads: nowhere when its record's filter
    /// rules the key out.
    fn label_bucket_list_for(
        &self,
        v: NodeId,
        key: LabelBucketKey,
    ) -> Result<Option<Probe<L>>, Error> {
        self.check(v)?;
        Ok(record::probe_of(self.record_bytes(v), key))
    }
}

mod columns;
mod frozen;
mod lifecycle;
mod locate;
mod memories;
mod node_labels;
mod read;
mod write;

pub use frozen::FrozenGraph;
pub use memories::{GraphMemories, Memories, MemoriesOf, MemoryRole};
pub use read::{NeighborSet, ReadBatch};
pub use write::DeletingSet;

#[cfg(test)]
use crate::bucket::pages_per_half;
use crate::bucket::store::BucketView;
use crate::edge::Widths;

#[cfg(test)]
mod tests;
