//! A node's edges of a label with their values, decoded as they are read.

use super::{Value, decoded};
use crate::bucket::read::lend::edges;
use crate::edge::NodeId;
use crate::store::memory::Memory;
use core::fmt;
use core::iter::FusedIterator;
use core::marker::PhantomData;

/// The nodes at the other end of a node's edges of a label in a direction, each with its edge's
/// value, in storage order ([`Graph::iter_edges`](crate::Graph::iter_edges)): what
/// [`Graph::edges_directed`](crate::Graph::edges_directed) gives, handed out as it is read.
/// Nothing is gathered first, and the bytes a memory lends ([`Memory::slice`]) are read where
/// they lie.
#[cfg_attr(verus_keep_ghost, verifier::external)]
pub struct Edges<'g, M: Memory, V> {
    raw: edges::Edges<'g, M>,
    value: PhantomData<fn() -> V>,
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl<'g, M: Memory, V> Edges<'g, M, V> {
    /// Decodes what `raw` reads.
    pub(crate) const fn new(raw: edges::Edges<'g, M>) -> Self {
        Self {
            raw,
            value: PhantomData,
        }
    }
}

impl<M: Memory, V> fmt::Debug for Edges<'_, M, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Edges").finish_non_exhaustive()
    }
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl<M: Memory, V: Value> Iterator for Edges<'_, M, V> {
    type Item = (NodeId, V);

    #[inline]
    fn next(&mut self) -> Option<(NodeId, V)> {
        // Bound: fuel: each turn takes an edge from `raw`, which ends.
        loop {
            let (target, value) = self.raw.next_edge()?;
            if let Some(value) = decoded(self.raw.value(value)) {
                return Some((NodeId::new(target), value));
            }
        }
    }

    #[inline]
    fn fold<B, F>(self, init: B, mut f: F) -> B
    where
        F: FnMut(B, (NodeId, V)) -> B,
    {
        self.raw
            .fold_edges(init, |acc, target, value| match decoded(value) {
                Some(value) => f(acc, (NodeId::new(target), value)),
                None => acc,
            })
    }
}

impl<M: Memory, V: Value> FusedIterator for Edges<'_, M, V> {}
