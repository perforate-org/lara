//! The nodes that have a label, as the postings list them.

use super::super::Graph;
#[cfg(verus_keep_ghost)]
use super::super::model::indexed::{has_label, with_label};
#[cfg(verus_keep_ghost)]
use super::super::model::node_labels;
use crate::bucket::read::BUFFER;
use crate::edge::NodeId;
use crate::node::label::NodeLabel;
use crate::node::postings::Among;
#[cfg(verus_keep_ghost)]
use crate::node::postings::visited;
use crate::store::memory::Memory;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// Whether node `n` has label `l`.
    pub closed spec fn carries(&self, n: int, l: u16) -> bool {
        node_labels(&self.store, self.spills@, n).contains(l)
    }

    /// How many nodes have label `l`.
    pub closed spec fn label_count(&self, l: u16) -> nat {
        with_label(self.nodes(), has_label(&self.store, self.spills@), l as int).len()
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Calls `f` with each node that has `label`, in ascending id order, starting after `after`
    /// (from the first node for `None`), until it breaks; returns the break value. A node keeps
    /// its labels while it is being deleted and loses them once deleted. The proofs note each
    /// node in `log`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
        requires
            self.inv(),
            old(log)@.len() == 0,
            forall|t: NodeId| call_requires(f, (t,)),
        ensures
            visited(final(log)@, |n: int| n < self.nodes() && self.carries(n, label.number()),
                match after { Some(v) => v.number() + 1, None => 0 }, self.nodes() as int, r is Some),
    ))]
    pub(crate) fn visit_nodes_with_label<B>(
        &self,
        label: NodeLabel,
        after: Option<NodeId>,
        mut f: impl FnMut(NodeId) -> ControlFlow<B>,
    ) -> Option<B> {
        let upto = self.node_count_inner();
        let from = match after {
            Some(v) => u64::from(v.id()) + 1,
            None => 0,
        };
        if from >= upto {
            return None;
        }
        let among = Among {
            label: label.id(),
            from,
            upto,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.store.lemma_most_nodes();
        }
        let mut buffer = self.buffer.take();
        if buffer.len() != BUFFER {
            buffer.resize(BUFFER, 0);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(log));
        let r = self
            .postings
            .visit(&self.store, &among, buffer.as_mut_slice(), &mut f);
        self.buffer.put(buffer);
        #[cfg(verus_keep_ghost)]
        proof! {
            let l = label.number();
            let a = |n: int| self.postings.has(l as int, n);
            let b = |n: int| n < self.nodes() && self.carries(n, l);
            assert forall|n: int| from <= n < upto implies #[trigger] a(n) == b(n) by {
                assert(self.postings.has(l as int, n) == (n < self.nodes() && has_label(&self.store, self.spills@)(n, l as int)));
            }
            lemma_visited_agree(log@, a, b, from as int, upto as int, r is Some);
        }
        r
    }

    /// How many nodes have `label`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r as nat == self.label_count(label.number()),
    ))]
    #[must_use]
    pub fn node_label_count(&self, label: NodeLabel) -> u32 {
        self.postings.count(&self.store, label.id())
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// What is visited of a stretch is visited of it under marks that agree there.
pub(super) proof fn lemma_visited_agree(s: Seq<u32>, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool, lo: int, hi: int, broke: bool)
    requires
        visited(s, a, lo, hi, broke),
        forall|n: int| lo <= n < hi ==> #[trigger] a(n) == b(n),
    ensures
        visited(s, b, lo, hi, broke),
{
    assert forall|i: int| 0 <= i < s.len() implies lo <= #[trigger] s[i] < hi && b(s[i] as int) by {
        assert(a(s[i] as int));
    }
    assert forall|n: int| lo <= n < hi && #[trigger] b(n) && (!broke || n <= s.last()) implies s.contains(n as u32) by {
        assert(a(n));
    }
}

} // verus!
