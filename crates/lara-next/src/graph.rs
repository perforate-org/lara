//! The graph: for now, nodes only.

use crate::error::{Error, OpenError};
use crate::store::Store;
use lara_graph::Memory;

/// A node of a [`Graph`]: ids count up from 0 in the order nodes are added.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(u32);

impl NodeId {
    /// The id's number.
    #[must_use]
    pub const fn index(self) -> u32 {
        self.0
    }
}

/// A labeled multigraph in one memory.
pub struct Graph<M: Memory> {
    store: Store<M>,
}

impl<M: Memory> Graph<M> {
    /// An empty graph in `memory`, which is formatted: whatever it held is lost.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] when an empty memory cannot grow to its first page.
    pub fn new(memory: M) -> Result<Self, Error> {
        Store::format(memory).map(|store| Self { store })
    }

    /// Reopens the graph `memory` holds.
    ///
    /// # Errors
    ///
    /// [`OpenError`] when the memory does not hold a graph.
    pub fn open(memory: M) -> Result<Self, OpenError> {
        Store::open(memory).map(|store| Self { store })
    }

    /// The memory, for a graph that is done with it.
    pub fn into_memory(self) -> M {
        self.store.into_memory()
    }

    /// How many nodes the graph holds.
    #[must_use]
    pub const fn node_count(&self) -> u64 {
        self.store.node_count()
    }

    /// Adds a node with no edges.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] when the memory cannot grow, [`Error::NodeIdsExhausted`] when
    /// every id is taken.
    pub fn add_node(&mut self) -> Result<NodeId, Error> {
        let id = self.store.add_node()?;
        u32::try_from(id)
            .map(NodeId)
            .map_err(|_| Error::NodeIdsExhausted)
    }
}
