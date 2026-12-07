//! Batched reads of a node column: each block's cell and bitmap read once for the batch.

use super::ReadBatch;
use crate::error::Error;
use crate::graph::GraphMemories;
use crate::id::{Column, NodeId};
use crate::node::layout::Layout;
use core::ops::ControlFlow;

impl<S: GraphMemories, L: Layout> ReadBatch<'_, S, L> {
    /// Calls `f` with `(node, value)` for each node that has a value in `column`, in `nodes`
    /// order, until `f` breaks: [`Graph::node_value`] over many nodes. The read keeps the cells
    /// and bitmaps of the blocks of 512 ids it read lately, so that nodes of one block, in any
    /// order, read only their values; once it read a fifth of a block's values, it decodes the
    /// rest at once. All nodes are checked before the first callback.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] or [`Error::Proxy`] for any node, [`Error::UndeclaredColumn`].
    ///
    /// [`Graph::node_value`]: crate::Graph::node_value
    pub fn node_values_each<B>(
        &mut self,
        column: Column,
        nodes: &[NodeId],
        mut f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        let graph = self.graph;
        for &v in nodes {
            graph.check_local(v)?;
        }
        graph
            .columns
            .read_each(&graph.edges.store().pages(), (column, nodes), &mut f)
    }
}
