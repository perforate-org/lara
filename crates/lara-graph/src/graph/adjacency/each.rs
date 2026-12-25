//! Reading the neighbours of many nodes at once, a stage at a time: every node's record is
//! hinted, then every node's bucket is looked up and its edges hinted, after the bucket's head
//! where that lies in a list outside the record, then every node's edges are read, so that the
//! memory waits of a stage's nodes overlap instead of following one another.

use super::Look;
#[cfg(verus_keep_ghost)]
use super::*;
use crate::edge::{Direction, Key, Label, NodeId};
use crate::graph::Graph;
use crate::neighbors::Neighbors;
use crate::record::{Need, Record};
use crate::store::memory::{Memory, Prefetch};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Nodes a read of many takes a stage at a time: enough for their memory waits to overlap, few
/// enough for what the first stage hinted to stay in the cache until the last reads it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const STAGE: usize = 16;

/// Bytes of a cache line, or fewer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const LINE: u64 = 64;

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// The nodes at the other end of the edges of `label` in `direction` of each of `nodes`, in
    /// storage order, node after node.
    pub open spec fn adjacent_each(&self, nodes: Seq<NodeId>, label: Label, direction: Direction) -> Seq<u32>
        decreases nodes.len(),
    {
        if nodes.len() == 0 {
            Seq::empty()
        } else {
            self.adjacent_each(nodes.drop_last(), label, direction) + targets(self.adjacent(nodes.last(), label, direction))
        }
    }

    /// The nodes of the first `i + 1` read add those of node `i` to those of the first `i`.
    proof fn lemma_each_step(&self, nodes: Seq<NodeId>, label: Label, direction: Direction, i: int)
        requires
            0 <= i < nodes.len(),
        ensures
            self.adjacent_each(nodes.take(i + 1), label, direction)
                == self.adjacent_each(nodes.take(i), label, direction) + targets(self.adjacent(nodes[i], label, direction)),
    {
        assert(nodes.take(i + 1).drop_last() =~= nodes.take(i));
        assert(nodes.take(i + 1).last() == nodes[i]);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// [`Self::neighbors_into`] for each of `nodes`, into one list: `out` gets the neighbours of
    /// each node after those of the one before, and `ends` the length of `out` after each node,
    /// so that node `i`'s are `out[ends[i - 1]..ends[i]]` (from 0 for the first). Both are cleared
    /// first.
    ///
    /// On a memory that prefetches ([`Memory::prefetch`]), the nodes are read a few at a time,
    /// each step hinting the next one's reads: their memory waits overlap, where a loop of
    /// [`Self::neighbors_into`] waits on each in turn. Nodes with many edges gain nothing: their
    /// reads are long enough to hide the wait, and the one list grows with all of them, so a
    /// caller reading hubs is better served by [`Self::neighbors_into`] or by short slices of
    /// `nodes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            final(out)@ == self.adjacent_each(nodes@, label, direction),
            final(ends)@.len() == nodes@.len(),
            forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] final(ends)@[i]
                == self.adjacent_each(nodes@.take(i + 1), label, direction).len(),
    ))]
    pub(crate) fn neighbors_each(
        &self,
        nodes: &[NodeId],
        label: Label,
        direction: Direction,
        out: &mut Neighbors,
        ends: &mut Vec<usize>,
    ) {
        out.clear();
        ends.clear();
        if matches!(self.store.prefetch(0), Prefetch::Hinted) {
            self.each_staged(nodes, (label, direction), out, ends);
            return;
        }
        let key = Key::new(label, direction);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(nodes@.take(0) =~= Seq::<NodeId>::empty());
            assert(out@ =~= Seq::<u32>::empty());
        }
        let mut i = 0;
        // Bound: slice: the nodes asked about.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            i <= nodes@.len(),
            key == Key::of(label, direction),
            out@ == self.adjacent_each(nodes@.take(i as int), label, direction),
            ends@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] ends@[j]
                == self.adjacent_each(nodes@.take(j + 1), label, direction).len(),
        ensures
            i == nodes@.len(),
        decreases nodes@.len() - i,
        ))]
        while i < nodes.len() {
            let Some(&node) = nodes.get(i) else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_each_step(nodes@, label, direction, i as int);
            }
            let look = self.look(node, key, Need::Targets);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(label), Ghost(direction));
            self.append_looked(look, out);
            ends.push(out.len());
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(nodes@.take(nodes@.len() as int) =~= nodes@);
        }
    }

    /// [`Self::neighbors_each`] on a memory that prefetches, into empty lists: a stage of the
    /// nodes at a time.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
            old(out)@.len() == 0,
            old(ends)@.len() == 0,
        ensures
            final(out)@ == self.adjacent_each(nodes@, relation.0, relation.1),
            final(ends)@.len() == nodes@.len(),
            forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] final(ends)@[i]
                == self.adjacent_each(nodes@.take(i + 1), relation.0, relation.1).len(),
    ))]
    fn each_staged(
        &self,
        nodes: &[NodeId],
        relation: (Label, Direction),
        out: &mut Neighbors,
        ends: &mut Vec<usize>,
    ) {
        let (label, direction) = relation;
        let key = Key::new(label, direction);
        let mut looks = [Look::Found(None); STAGE];
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(nodes@.take(0) =~= Seq::<NodeId>::empty());
            assert(out@ =~= Seq::<u32>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            i <= nodes@.len(),
            key == Key::of(label, direction),
            out@ == self.adjacent_each(nodes@.take(i as int), label, direction),
            ends@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] ends@[j]
                == self.adjacent_each(nodes@.take(j + 1), label, direction).len(),
        decreases nodes@.len() - i,
        ))]
        while i < nodes.len() {
            let end = if nodes.len() - i > STAGE {
                i + STAGE
            } else {
                nodes.len()
            };
            self.look_stage(nodes, (i, end), key, &mut looks);
            let mut k = 0;
            // Bound: slice: a stage of the nodes asked about.
            #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.inv(),
                i <= end <= nodes@.len(),
                end - i <= STAGE,
                k <= end - i,
                key == Key::of(label, direction),
                forall|m: int| 0 <= m < end - i ==> self.looked(#[trigger] nodes@[i + m], key, looks@[m]),
                out@ == self.adjacent_each(nodes@.take(i + k), label, direction),
                ends@.len() == i + k,
                forall|m: int| 0 <= m < i + k ==> #[trigger] ends@[m]
                    == self.adjacent_each(nodes@.take(m + 1), label, direction).len(),
            ensures
                k == end - i,
                out@ == self.adjacent_each(nodes@.take(end as int), label, direction),
                ends@.len() == end,
                forall|m: int| 0 <= m < end ==> #[trigger] ends@[m]
                    == self.adjacent_each(nodes@.take(m + 1), label, direction).len(),
            decreases end - i - k,
            ))]
            while k < end - i {
                let Some(&look) = looks.get(k) else {
                    break;
                };
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost node = nodes@[i + k];
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(self.looked(nodes@[i + k], key, looks@[k as int]));
                    self.lemma_each_step(nodes@, label, direction, (i + k) as int);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(label), Ghost(direction));
                self.append_looked(look, out);
                ends.push(out.len());
                k += 1;
            }
            i = end;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(nodes@.take(nodes@.len() as int) =~= nodes@);
        }
    }

    /// Looks up the buckets of `key` of `nodes` from `range.0` up to `range.1` into `looks`, after
    /// hinting their records, and hints the edges of each as it is found. A node whose record
    /// names a list that may hold the bucket's head has that hinted instead, and is looked up
    /// after the others.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
            range.0 <= range.1 <= nodes@.len(),
            range.1 - range.0 <= STAGE,
        ensures
            forall|k: int| 0 <= k < range.1 - range.0
                ==> self.looked(#[trigger] nodes@[range.0 + k], key, final(looks)@[k]),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn look_stage(
        &self,
        nodes: &[NodeId],
        range: (usize, usize),
        key: Key,
        looks: &mut [Look; STAGE],
    ) {
        let (i, end) = range;
        self.hint_records(nodes, range);
        let mut later = [false; STAGE];
        let mut j = i;
        // Bound: slice: a stage of the nodes asked about.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            i <= j <= end <= nodes@.len(),
            end - i <= STAGE,
            forall|k: int| 0 <= k < j - i ==> later@[k] || self.looked(#[trigger] nodes@[i + k], key, looks@[k]),
        ensures
            forall|k: int| 0 <= k < end - i ==> later@[k] || self.looked(#[trigger] nodes@[i + k], key, looks@[k]),
        decreases end - j,
        ))]
        while j < end {
            let Some(&node) = nodes.get(j) else {
                break;
            };
            if let Some(look) = self.look_or_hint(node, key) {
                self.hint_look(look);
                looks[j - i] = look;
            } else {
                later[j - i] = true;
            }
            j += 1;
        }
        let mut j = i;
        // Bound: slice: a stage of the nodes asked about.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            i <= j <= end <= nodes@.len(),
            end - i <= STAGE,
            forall|k: int| 0 <= k < end - i ==> later@[k] || self.looked(#[trigger] nodes@[i + k], key, looks@[k]),
            forall|k: int| 0 <= k < j - i ==> self.looked(#[trigger] nodes@[i + k], key, looks@[k]),
        ensures
            forall|k: int| 0 <= k < end - i ==> self.looked(#[trigger] nodes@[i + k], key, looks@[k]),
        decreases end - j,
        ))]
        while j < end {
            let Some(&node) = nodes.get(j) else {
                break;
            };
            if later[j - i] {
                let look = self.look(node, key, Need::Targets);
                self.hint_look(look);
                looks[j - i] = look;
            }
            j += 1;
        }
    }

    /// [`Self::look`] of `node`'s targets of `key`, unless its record names a list that may hold
    /// the head: then that is hinted, and there is no look yet.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Some(look) ==> self.looked(node, key, look),
    ))]
    fn look_or_hint(&self, node: NodeId, key: Key) -> Option<Look> {
        let Some(record) = Record::read(&self.store, node.id()) else {
            return Some(self.look(node, key, Need::Targets));
        };
        if let Some((from, to)) = record.sought(key) {
            self.hint_bytes(from, to);
            None
        } else {
            Some(self.look(node, key, Need::Targets))
        }
    }

    /// Hints the records of `nodes` from `range.0` up to `range.1`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
    ))]
    fn hint_records(&self, nodes: &[NodeId], range: (usize, usize)) {
        let (mut j, end) = range;
        // Bound: slice: a stage of the nodes asked about.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
        decreases end - j,
        ))]
        while j < end {
            if let Some(&node) = nodes.get(j) {
                let id = u64::from(node.id());
                if id < self.store.node_count() {
                    let _hint = self.store.prefetch(self.store.record_at(id));
                }
            }
            j += 1;
        }
    }

    /// Hints the cache lines of the bytes from `from` up to `to`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
    ))]
    fn hint_bytes(&self, from: u64, to: u64) {
        let mut at = from;
        // Bound: constant: the bytes of a lookup or of a few edges, a few lines.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
        decreases to - at,
        ))]
        while at < to {
            let _hint = self.store.prefetch(at);
            // The last line too, where the bytes start within one.
            at = if to - at > LINE {
                at + LINE
            } else if to - at > 1 {
                to - 1
            } else {
                to
            };
        }
    }

    /// Hints where the edges a look found lie outside their head.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
    ))]
    fn hint_look(&self, look: Look) {
        let at = match look {
            Look::Found(Some(bucket)) => bucket.edges_at(),
            Look::Array((at, _), _) => Some(at),
            Look::Found(None) | Look::Inline(..) => None,
        };
        if let Some(at) = at {
            // A line's worth of edges, which lie in two lines unless they start one.
            self.hint_bytes(at, at.saturating_add(LINE));
        }
    }
}
