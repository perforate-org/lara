//! A node's edges of a label within a range of nodes, read a batch at a time from either end.

use super::{Value, decoded};
use crate::edge::{NodeId, Order};
use alloc::collections::VecDeque;
use core::iter::FusedIterator;
use core::ops::ControlFlow;

/// How many edges the first read from either end takes, at least: enough for the last few,
/// few enough that taking them costs little more than finding where they start.
const FIRST: usize = 16;

/// How many edges a read from either end takes at most, but for the edges to the last node it
/// came to: each read takes twice as many as the one before, up to this.
const MOST: usize = 1024;

/// Hands each edge to a node from the first to the last of a span, in an order, and its value,
/// to the closure it is given until that breaks: a read of one node's edges of a label and
/// direction.
pub(crate) trait Read:
    FnMut(Order, (NodeId, NodeId), &mut dyn FnMut(NodeId, &[u8]) -> ControlFlow<()>) -> Option<()>
{
}

impl<R> Read for R where
    R: FnMut(
        Order,
        (NodeId, NodeId),
        &mut dyn FnMut(NodeId, &[u8]) -> ControlFlow<()>,
    ) -> Option<()>
{
}

/// The nodes within a range at the other end of a node's edges of a label in a direction, each
/// with its edge's value, in ascending order of node, or in descending order from the back
/// ([`Graph::edges_in_range`](crate::Graph::edges_in_range)). Each end reads the edges a
/// batch at a time as they are asked for, so the first few from either end cost little however
/// many edges the range holds, and the two ends never hand out the same edge.
#[cfg_attr(verus_keep_ghost, verifier::external)]
pub(crate) struct InRange<R, V> {
    /// Reads the node's edges.
    read: R,
    /// The first and last nodes neither end has read yet; none once nothing is left to read.
    unread: Option<(NodeId, NodeId)>,
    /// Edges read from the low end and not yet handed out, in ascending order.
    low: VecDeque<(NodeId, V)>,
    /// Edges read from the high end and not yet handed out, in descending order.
    high: VecDeque<(NodeId, V)>,
    /// How many edges the next read from the low end, and from the high end, takes at least.
    batch: (usize, usize),
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl<R: Read, V: Value> InRange<R, V> {
    /// Hands out what `read` reads of the nodes from `unread.0` to `unread.1`, or nothing.
    pub(crate) const fn new(read: R, unread: Option<(NodeId, NodeId)>) -> Self {
        Self {
            read,
            unread,
            low: VecDeque::new(),
            high: VecDeque::new(),
            batch: (FIRST, FIRST),
        }
    }

    /// The next edge from the low end or the high end, as `order` says: one read from that end
    /// already, else read from it, else, once nothing is left to read, the far end's nearest.
    fn take(&mut self, order: Order) -> Option<(NodeId, V)> {
        // Bound: fuel: each read leaves fewer nodes unread, or none.
        loop {
            let (near, far) = match order {
                Order::Ascending => (&mut self.low, &mut self.high),
                Order::Descending => (&mut self.high, &mut self.low),
            };
            if let Some(edge) = near.pop_front() {
                return Some(edge);
            }
            if self.unread.is_none() {
                return far.pop_back();
            }
            self.read(order);
        }
    }

    /// Reads the next batch of edges from the low end or the high end, as `order` says: the
    /// batch's count, then the rest of the edges to the last node it came to, so that what is
    /// left unread starts or ends at a node.
    fn read(&mut self, order: Order) {
        let Some((first, last)) = self.unread else {
            return;
        };
        let (queue, batch) = match order {
            Order::Ascending => (&mut self.low, &mut self.batch.0),
            Order::Descending => (&mut self.high, &mut self.batch.1),
        };
        let want = *batch;
        *batch = want.saturating_mul(2).min(MOST);
        let mut taken = 0_usize;
        let mut at = None;
        let mut take = |other: NodeId, bytes: &[u8]| {
            if taken >= want && at != Some(other) {
                return ControlFlow::Break(());
            }
            taken += 1;
            at = Some(other);
            if let Some(value) = decoded(bytes) {
                queue.push_back((other, value));
            }
            ControlFlow::Continue(())
        };
        let stopped = (self.read)(order, (first, last), &mut take);
        self.unread = match (stopped, at) {
            (Some(()), Some(end)) => match order {
                Order::Ascending => end
                    .id()
                    .checked_add(1)
                    .map(NodeId::new)
                    .filter(|next| next.id() <= last.id())
                    .map(|next| (next, last)),
                Order::Descending => end
                    .id()
                    .checked_sub(1)
                    .map(NodeId::new)
                    .filter(|next| first.id() <= next.id())
                    .map(|next| (first, next)),
            },
            (None, _) | (_, None) => None,
        };
    }
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl<R: Read, V: Value> Iterator for InRange<R, V> {
    type Item = (NodeId, V);

    fn next(&mut self) -> Option<(NodeId, V)> {
        self.take(Order::Ascending)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let held = self.low.len() + self.high.len();
        (held, self.unread.is_none().then_some(held))
    }
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl<R: Read, V: Value> DoubleEndedIterator for InRange<R, V> {
    fn next_back(&mut self) -> Option<(NodeId, V)> {
        self.take(Order::Descending)
    }
}

impl<R: Read, V: Value> FusedIterator for InRange<R, V> {}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;
    use core::cell::Cell;

    /// One edge, valued by its node, to each node from 0 to `count - 1`, read as `Graph` reads
    /// them; `reads` counts the reads.
    fn edges(count: u32, reads: &Cell<usize>) -> impl Read + '_ {
        move |order: Order,
              (first, last): (NodeId, NodeId),
              take: &mut dyn FnMut(NodeId, &[u8]) -> ControlFlow<()>| {
            reads.set(reads.get() + 1);
            let span = first.id()..=last.id().min(count.saturating_sub(1));
            let mut hand = |n: u32| take(NodeId::new(n), &n.to_bytes());
            let _ = match order {
                Order::Ascending => span.into_iter().try_for_each(&mut hand),
                Order::Descending => span.rev().try_for_each(&mut hand),
            };
            Some(())
        }
    }

    fn in_range(count: u32, last: u32, reads: &Cell<usize>) -> InRange<impl Read + '_, u32> {
        InRange::new(
            edges(count, reads),
            Some((NodeId::new(0), NodeId::new(last))),
        )
    }

    /// Each read from an end takes twice as many edges as the one before: a hundred edges take
    /// three reads, of 16, 32 and the rest.
    #[test]
    fn reads_grow_by_batches() {
        let reads = Cell::new(0);
        let all: Vec<u32> = in_range(100, 99, &reads).map(|(n, _)| n.id()).collect();
        assert_eq!(all, (0..100).collect::<Vec<_>>());
        assert_eq!(reads.get(), 3);
        let reads = Cell::new(0);
        let all: Vec<u32> = in_range(100, 99, &reads).rev().map(|(_, v)| v).collect();
        assert_eq!(all, (0..100).rev().collect::<Vec<_>>());
        assert_eq!(reads.get(), 3);
    }

    /// The hint counts the edges read and not yet handed out, from both ends, and is exact once
    /// nothing is left to read.
    #[test]
    fn hints_count_what_is_held() {
        let reads = Cell::new(0);
        let none = InRange::<_, u32>::new(edges(0, &reads), None);
        assert_eq!(none.size_hint(), (0, Some(0)));
        let mut wide = in_range(100, 99, &reads);
        assert_eq!(wide.size_hint(), (0, None));
        assert_eq!(wide.next(), Some((NodeId::new(0), 0)));
        assert_eq!(wide.next_back(), Some((NodeId::new(99), 99)));
        assert_eq!(wide.size_hint(), (30, None));
        let mut narrow = in_range(20, 19, &reads);
        assert_eq!(narrow.next(), Some((NodeId::new(0), 0)));
        assert_eq!(narrow.next_back(), Some((NodeId::new(19), 19)));
        assert_eq!(narrow.size_hint(), (18, Some(18)));
        assert_eq!(narrow.by_ref().count(), 18);
        assert_eq!(narrow.size_hint(), (0, Some(0)));
    }
}
