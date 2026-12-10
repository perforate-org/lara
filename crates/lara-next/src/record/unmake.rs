//! Unmaking a bucket: the head of an emptied bucket leaves the record, which shrinks to the
//! shape that holds the heads left.

use super::make::put_head;
use super::{EMPTY, ONE, RECORD, Record, TWO, extent};
#[cfg(verus_keep_ghost)]
use super::{
    NODE_RECORD, contents, entry_ok, fresh_list, in_list, kept_apart, lemma_rank_unique,
    lemma_tidy, list_ok, ordered, places, rank_of, ranks_named, shape_of, tidy, width_for,
};
use crate::bucket::{Head, Slot};
use crate::edge::Key;
use crate::labels::Labels;
use crate::store::Store;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Node `node`'s heads, now `later`, hold what `heads` held but for head `p`'s.
pub(crate) open spec fn unmade_as<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, at: (int, Seq<Head>)) -> bool {
    &&& 0 <= at.0 < heads.len()
    &&& at.1.len() + 1 == heads.len()
    &&& tidy(after, labels, node, at.1)
    &&& contents(after, labels, node, at.1) == contents(before, labels, node, heads).remove(at.0)
}

/// The store `after` node `node`, with `heads`, dropped its head `p`: only the node's record and
/// list changed, and its heads hold what they held but for head `p`'s.
pub(crate) open spec fn unmade<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, p: int) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.spare() >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.owned(), after.record_bytes(node), before.owned(), before.record_bytes(node))
    &&& exists|later: Seq<Head>| #[trigger] unmade_as(after, before, labels, node, heads, (p, later))
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Drops the head of `key`, head `p` of the node's `heads`, when the record holds the node's
    /// heads itself, and returns whether it did: one head leaves the record empty, and of two the
    /// other moves to the full slot.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(p): Ghost<int>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            0 <= p < heads.len(),
            heads[p].spec_key() == key,
        ensures
            r ==> unmade(final(store), old(store), labels, self.node_of(), heads, p),
            !r ==> *final(store) == *old(store),
    ))]
    pub(crate) fn unmake<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        key: Key,
    ) -> bool {
        match self.shape() {
            ONE => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.empty(store, labels);
                true
            }
            TWO => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_found(store, labels, heads, 0, 1, Slot::Compact);
                    self.lemma_found(store, labels, heads, 1, 12, Slot::Compact);
                }
                let Some(a) = self.any_head(store, Slot::Compact, 1) else {
                    return false;
                };
                let Some(b) = self.any_head(store, Slot::Compact, 12) else {
                    return false;
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_rank_unique(heads[0].spec_key(), key);
                }
                let keep = if extent::rank(a.key()) == extent::rank(key) {
                    b
                } else {
                    a
                };
                let width = labels.width(keep.key().label());
                #[cfg(verus_keep_ghost)]
                proof! {
                    keep.head_of().lemma_widens(width);
                }
                let moved = keep.moved_to(Slot::Full, width);
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads), Ghost(p));
                self.single(store, labels, moved);
                true
            }
            _ => false,
        }
    }

    /// Empties the record of its one head.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == ONE,
        ensures
            unmade(final(store), old(store), labels, self.node_of(), heads, 0),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn empty<M: Memory>(&self, store: &mut Store<M>, labels: &Labels) {
        let mut bytes = [0; RECORD];
        bytes[0] = EMPTY;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = before.record_bytes(node);
            let after = store.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(shape_of(after) == EMPTY) by {
                assert(after[0] == bytes@[0]);
                assert(EMPTY & 3 == EMPTY) by (bit_vector);
            }
            assert(shape_of(rb) == ONE) by {
                assert(rb[0] == self.bytes@[0]);
            }
            let later = Seq::<Head>::empty();
            assert(places(store, node) =~= Seq::<crate::bucket::Place>::empty());
            assert(heads.len() == 1);
            assert(tidy(store, labels, node, later));
            assert(contents(store, labels, node, later) =~= contents(&before, labels, node, heads).remove(0));
            assert(kept_apart(store.owned(), before.owned(), rb));
            assert(unmade_as(store, &before, labels, node, heads, (0, later)));
        }
    }

    /// Writes the record with `moved`, the head of two that stays, in the full slot.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>, Ghost(p): Ghost<int>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == TWO,
            0 <= p < 2,
            moved.spec_key() == heads[1 - p].spec_key(),
            moved.fits(Slot::Full),
            moved.laid(Slot::Full, width_for(labels, moved)),
            moved.held(Slot::Full, width_for(labels, moved))
                == heads[1 - p].held(places(old(store), self.node_of())[1 - p].slot_of(), width_for(labels, heads[1 - p])),
        ensures
            unmade(final(store), old(store), labels, self.node_of(), heads, p),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn single<M: Memory>(&self, store: &mut Store<M>, labels: &Labels, moved: Head) {
        let mut bytes = [0; RECORD];
        bytes[0] = ONE;
        put_head(&mut bytes, 1, Slot::Full, &moved);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            assert(bytes@[0] == ONE);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = before.record_bytes(node);
            let after = store.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after.subrange(1, 24) =~= bytes@.subrange(1, 24));
            assert(shape_of(after) == ONE) by {
                assert(after[0] == bytes@[0]);
                assert(ONE & 3 == ONE) by (bit_vector);
            }
            assert(shape_of(rb) == TWO) by {
                assert(rb[0] == self.bytes@[0]);
            }
            let later = seq![moved];
            assert(heads.len() == 2);
            assert(entry_ok(store, labels, node, later, 0));
            lemma_tidy(store, labels, node, later);
            let cb = contents(&before, labels, node, heads);
            assert(contents(store, labels, node, later) =~= cb.remove(p));
            assert(kept_apart(store.owned(), before.owned(), rb));
            assert(unmade_as(store, &before, labels, node, heads, (p, later)));
        }
    }
}
