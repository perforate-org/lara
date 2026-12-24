//! A node's record written once where its first edge comes: the bucket is made with the edge in
//! its head, rather than written empty and then again with the edge.

#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
use crate::bucket::Slot;
#[cfg(verus_keep_ghost)]
use crate::edge::Direction;
use crate::edge::{Key, NodeId};
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{made_as, room_of};
use crate::store::ids::Ids;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Inserts one half of an edge where the node, `at.0`, whose record is `at.1`, has no bucket
    /// and one of `key` holds it in its head: the record is written with the bucket and `other` in
    /// it. Returns whether it did.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            old(self).label_used(key.label_of()),
            at.1.read_from(&old(self).store),
            at.1.node_of() == at.0.number(),
            !has_key(old(self).heads@, at.1.node_of(), key),
            value@.len() == old(self).labels.width_of(key.label_of()).size(),
        ensures
            !r ==> *final(self) == *old(self),
            r ==> final(self).put_half(old(self), at.1.node_of(), key, (other.number(), value@)),
            final(self).tally == old(self).tally,
            final(self).store.spare() + 3 >= old(self).store.spare(),
            room_of(final(self).store.record_bytes(at.1.node_of())) + 1
                >= room_of(old(self).store.record_bytes(at.1.node_of())),
    ))]
    #[inline]
    pub(in crate::graph) fn start_half(
        &mut self,
        at: &(NodeId, Record),
        key: Key,
        other: NodeId,
        value: &[u8],
    ) -> bool {
        if Ids::holding(other.id()).len() + value.len() > Slot::Full.data() {
            return false;
        }
        let Some(mut bucket) = at.1.bare(key) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = at.1.node_of();
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost width = self.labels.width_of(key.label_of());
            let ghost e = (other.number(), value@);
            at.1.lemma_node(&s0);
            assert(node_ok(&s0, &self.labels, h0, n));
            self.labels.lemma_narrow(key.label_of());
            bucket.head_of().lemma_blank(Slot::Full, width);
            bucket.head_of().lemma_blank_takes(width, (1, Ids::holding_spec(other.number())), 23);
            assert(bucket.edges_of(width) =~= Seq::<(u32, Seq<u8>)>::empty());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width), Ghost(0));
        bucket.add_inline(other.id(), value);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            let es = bucket.edges_of(width);
            assert(es.to_multiset().count(e) > 0);
            assert(es.to_multiset().len() == 1);
            lemma_one_edge(n, key, es, e);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h0[n]));
        at.1.start_with(&mut self.store, &self.labels, &bucket);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            let put = choose|put: (Seq<Head>, int)| #[trigger] made_as(&self.store, &s0, &self.labels, n, h0[n], bucket, put);
            lemma_made(&self.store, &s0, &self.labels, h0, n, bucket, put);
            self.heads@ = h0.update(n, put.0);
            assert(half(&self.store, &self.labels, self.heads@, key.direction_of())
                =~= half(&s0, &self.labels, h0, key.direction_of()).insert(edge_of(n, key, e)));
            assert forall|o: Direction| o != key.direction_of()
                implies #[trigger] half(&self.store, &self.labels, self.heads@, o) == half(&s0, &self.labels, h0, o) by {
                assert(half(&self.store, &self.labels, self.heads@, o)
                    =~= half(&s0, &self.labels, h0, o).add(Multiset::empty()));
                assert(half(&s0, &self.labels, h0, o).add(Multiset::empty()) =~= half(&s0, &self.labels, h0, o));
            }
            Self::lemma_put_half(self, old(self), n, key, e);
        }
        true
    }
}
