//! A node's packed list of two heads laid in its record once both fit there, so that one read
//! finds either bucket.

use crate::bucket::Bucket;
#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::edge::Direction;
#[cfg(verus_keep_ghost)]
use crate::edge::Key;
use crate::edge::NodeId;
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::model::relisted::lemma_relisted;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{places, relisted, room_of};
#[cfg(verus_keep_ghost)]
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// [`Self::put_half`] from its parts, proved apart from where they are, where the solver
    /// may not put them together.
    pub(in crate::graph) proof fn lemma_put_half(g: &Self, before: &Self, n: int, key: Key, e: (u32, Seq<u8>))
        requires
            g.spills == before.spills,
            g.postings == before.postings,
            g.columns == before.columns,
            sound(&g.store, &g.labels, g.heads@),
            g.scratch.ready(),
            g.labels == before.labels,
            g.store.id() == before.store.id(),
            labeled(&g.labels, g.heads@),
            g.store.nodes() == before.store.nodes(),
            forall|i: int| #[trigger] g.store.spec_record_at(i) == before.store.spec_record_at(i),
            forall|m: int| 0 <= m < before.heads@.len() && m != n
                ==> #[trigger] places(&g.store, m) == places(&before.store, m)
                    && g.store.record_bytes(m) == before.store.record_bytes(m),
            stays(&g.store, &before.store, g.heads@, before.heads@, n, key),
            half(&g.store, &g.labels, g.heads@, key.direction_of())
                == half(&before.store, &before.labels, before.heads@, key.direction_of()).insert(edge_of(n, key, e)),
            rest_kept(&g.store, &before.store, &g.labels, g.heads@, before.heads@, key.direction_of()),
            marks_kept(&g.store, &before.store),
        ensures
            g.put_half(before, n, key, e),
    {
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Lays node `node`'s packed list of two heads in its record when both fit compact slots, the
    /// graph as it was: one read then finds either bucket. It looks only when `bucket`, in the
    /// list, just moved its edges out of its head (`edges_were` none, now some). The graph stays
    /// `before` with `e` put in the node's bucket of `key`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(key): Ghost<Key>, Ghost(before): Ghost<Self>, Ghost(e): Ghost<(u32, Seq<u8>)>
        requires
            old(self).put_half(&before, node.number() as int, key, e),
        ensures
            final(self).put_half(&before, node.number() as int, key, e),
            final(self).tally == old(self).tally,
            final(self).store.spare() >= old(self).store.spare(),
            room_of(final(self).store.record_bytes(node.number() as int)) == room_of(old(self).store.record_bytes(node.number() as int)),
            final(self).heads@[node.number() as int].len() == old(self).heads@[node.number() as int].len(),
    ))]
    pub(in crate::graph) fn pair_heads(
        &mut self,
        node: NodeId,
        bucket: &Bucket,
        edges_were: Option<u64>,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = node.number() as int;
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost sb = before.store;
            let ghost hb = before.heads@;
        }
        if edges_were.is_some() || bucket.edges_at().is_none() || bucket.place_of_packed().is_none()
        {
            return;
        }
        let Some(record) = Record::read(&self.store, node.id()) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            record.lemma_node(&s0);
            assert(node_ok(&s0, &self.labels, h0, n));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h0[n]));
        let paired = record.pair_list(&mut self.store, &self.labels);
        if paired {
            #[cfg(verus_keep_ghost)]
            proof! {
                let later = choose|l: Seq<Head>| #[trigger] relisted(&self.store, &s0, &self.labels, n, h0[n], l);
                lemma_relisted(&self.store, &s0, &self.labels, h0, n, later, key);
                self.heads@ = h0.update(n, later);
                lemma_put_then_kept((&sb, &s0, &self.store), (hb, h0, self.heads@), &self.labels, n, key);
                Self::lemma_put_half(self, &before, n, key, e);
            }
        }
    }
}
