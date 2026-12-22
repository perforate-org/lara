//! How much more a node takes for certain, for a caller that promises an edge before it adds it.

use super::EdgeLabel;
use crate::bucket::Bucket;
use crate::edge::{Direction, Key, NodeId};
use crate::graph::Graph;
use crate::record::Record;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// How many edges of `label` in `direction` `node` takes more for certain: whatever their
    /// other ends, and whatever edges are removed in between, none of so many fails with
    /// [`Error::BucketFull`](crate::Error::BucketFull) at `node`. It may take many more than
    /// that. None when there is no such node, or it is deleted or being deleted.
    ///
    /// An edge can fail for other reasons still: its node has no room for another label
    /// ([`Self::label_room`]), or the memory cannot grow.
    ///
    /// ```
    /// use lara_graph::{Direction, EdgeLabel, Graph};
    ///
    /// let follows: EdgeLabel = EdgeLabel::new(0);
    /// let mut graph = Graph::new();
    /// let node = graph.add_node()?;
    /// assert!(graph.edge_room(node, follows, Direction::Incoming) > 10_000);
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
    ))]
    #[must_use]
    pub fn edge_room<V>(&self, node: NodeId, label: EdgeLabel<V>, direction: Direction) -> u32 {
        let Some(record) = self.live_record(node) else {
            return 0;
        };
        let key = Key::new(label.label(), direction);
        match self.find_key(&record, key) {
            Some(bucket) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost n = node.number() as int;
                    record.lemma_node(&self.store);
                    self.lemma_bucket_of(n, key);
                    let ghost width = crate::graph::width_at(&self.labels, self.heads@, n, crate::graph::key_at(self.heads@, n, key));
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(width));
                bucket.spare(&self.store)
            }
            None => Bucket::spare_new(),
        }
    }

    /// How many labels and directions more `node` takes edges of for certain, beyond those it
    /// has: whatever they are, and whatever edges are removed in between, an edge of none of so
    /// many fails with [`Error::TooManyKeys`](crate::Error::TooManyKeys) at `node`. It may take
    /// many more than that. None when there is no such node, or it is deleted or being deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
    ))]
    #[must_use]
    pub fn label_room(&self, node: NodeId) -> u32 {
        match self.live_record(node) {
            Some(record) => u32::from(record.spare_keys()),
            None => 0,
        }
    }

    /// `node`'s record, when it is live.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Some(record) ==> record.read_from(&self.store) && record.node_of() == node.number(),
    ))]
    fn live_record(&self, node: NodeId) -> Option<Record> {
        match Record::read(&self.store, node.id()) {
            Some(record) if record.mark() == 0 => Some(record),
            _ => None,
        }
    }
}
