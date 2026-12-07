//! A graph frozen, to be read from several threads at once.

use crate::graph::{Graph, GraphMemories, Memories, MemoriesOf};
use crate::node::layout::{Inline, Layout};
use crate::store::corrupt::corrupt;
use crate::store::memory::{FrozenMemory, VecMemory};
use core::ops::Deref;

/// A graph frozen for reading from several threads at once: every read of [`Graph`] (it derefs to
/// one), and no write. It is `Send` and `Sync`, and a clone shares its bytes, so threads can each
/// hold one or borrow one. Reads lend the bytes in place with no lock, so each thread reads as
/// fast as one alone.
///
/// [`FrozenGraph::copy_of`] copies a graph's bytes, leaving the graph to be written meanwhile;
/// [`FrozenGraph::from`] freezes a heap graph without a copy. [`FrozenGraph::thaw`] gives a graph
/// to write again.
pub struct FrozenGraph<L: Layout = Inline> {
    graph: Graph<FrozenMemory, L>,
    /// The graph's memories, sharing its bytes: what a clone opens.
    memories: MemoriesOf<FrozenMemory>,
}

impl<L: Layout> FrozenGraph<L> {
    /// A frozen copy of `graph`, for reading from several threads at once while `graph` goes on
    /// being written. Copies every byte, as fast as memory copies.
    #[must_use]
    pub fn copy_of<S: GraphMemories>(graph: &Graph<S, L>) -> Self {
        Self::open(graph.freeze_memories())
    }

    /// The graph `memories` hold, which a graph's memories were frozen from.
    fn open(memories: MemoriesOf<FrozenMemory>) -> Self {
        let graph = Graph::try_load(share(&memories))
            .unwrap_or_else(|_| corrupt("a frozen graph's memories"));
        Self { graph, memories }
    }

    /// A graph to write again, in the heap: its bytes taken without a copy when no clone of this
    /// frozen graph shares them.
    #[must_use]
    pub fn thaw(self) -> Graph<VecMemory, L> {
        drop(self.graph);
        let Memories {
            nodes,
            pages,
            node_labels,
            proxies,
        } = self.memories;
        let memories = Memories {
            nodes: nodes.thaw(),
            pages: pages.thaw(),
            node_labels: node_labels.thaw(),
            proxies: proxies.map(FrozenMemory::thaw),
        };
        Graph::try_load(memories).unwrap_or_else(|_| corrupt("a thawed graph's memories"))
    }
}

/// Freezes a heap graph without a copy, when no clone of its memories shares them.
impl<L: Layout> From<Graph<VecMemory, L>> for FrozenGraph<L> {
    fn from(graph: Graph<VecMemory, L>) -> Self {
        let Memories {
            nodes,
            pages,
            node_labels,
            proxies,
        } = graph.into_memories();
        Self::open(Memories {
            nodes: FrozenMemory::of(nodes),
            pages: FrozenMemory::of(pages),
            node_labels: FrozenMemory::of(node_labels),
            proxies: proxies.map(FrozenMemory::of),
        })
    }
}

/// Shares the bytes: copies nothing.
impl<L: Layout> Clone for FrozenGraph<L> {
    fn clone(&self) -> Self {
        Self::open(share(&self.memories))
    }
}

impl<L: Layout> Deref for FrozenGraph<L> {
    type Target = Graph<FrozenMemory, L>;

    fn deref(&self) -> &Self::Target {
        &self.graph
    }
}

/// Memories sharing the bytes of `memories`.
fn share(memories: &MemoriesOf<FrozenMemory>) -> MemoriesOf<FrozenMemory> {
    Memories {
        nodes: memories.nodes.clone(),
        pages: memories.pages.clone(),
        node_labels: memories.node_labels.clone(),
        proxies: memories.proxies.clone(),
    }
}

/// A frozen graph can be shared between threads.
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<FrozenGraph>();
};
