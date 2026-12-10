//! Unmaking a bucket whose head is in the node's tree.

#[cfg(verus_keep_ghost)]
use super::super::{
    LIST, base_of, fresh_list, in_list, is_tree, kept_apart, leaves_of, lemma_ranked, list_ok,
    shape_of, tidy, total_of,
};
use super::super::{Record, extent, tree};
#[cfg(verus_keep_ghost)]
use super::{unmade, unmade_as};
#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
use crate::edge::Key;
use crate::labels::Labels;
use crate::store::Store;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Drops the head of `key`, head `p` of the node's `heads`, from the node's tree, when its leaf
    /// holds another, and returns whether it did.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(p): Ghost<int>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            is_tree(self.bytes@),
            0 <= p < heads.len(),
            heads[p].spec_key() == key,
        ensures
            r ==> unmade(final(store), old(store), labels, self.node_of(), heads, p),
            !r ==> *final(store) == *old(store),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    pub(super) fn untree<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        key: Key,
    ) -> bool {
        let dir = self.dir();
        let leaves = self.leaves();
        let total = self.total();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost node = self.node@;
            let ghost rb = s0.record_bytes(node);
            self.lemma_read(store);
            lemma_ranked(store, labels, node, heads);
            assert(list_ok(store, rb));
            tree::lemma_holds_of(store, node, heads);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads), Ghost(p));
        let taken = tree::take::take(store, dir, leaves, extent::rank(key));
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            self.lemma_read_kept(store, &s0);
        }
        let mut shrunk = Record {
            at: self.at,
            bytes: self.bytes,
            #[cfg(verus_keep_ghost)]
            node: self.node,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(shrunk.read_from(store));
        }
        shrunk.save_tree(store, total - 1, dir, leaves);
        #[cfg(verus_keep_ghost)]
        proof! {
            let later = heads.remove(p);
            let after = store.record_bytes(node);
            tree::lemma_holds_same(store, &s1, dir as int, leaves as int, later);
            tree::lemma_tree_unmade(&s0, store, labels, node, heads, p);
            assert(kept_apart(store.owned(), s0.owned(), rb));
            assert(fresh_list(store.owned(), after, s0.owned(), rb)) by {
                assert forall|a: int| #[trigger] in_list(store.owned(), after, a)
                    implies in_list(s0.owned(), rb, a) || !s0.owned().contains_key(a as nat) by {
                    assert(tree::in_tree(s1.owned(), dir as int, leaves as int, a));
                }
            }
            assert(unmade_as(store, &s0, labels, node, heads, (p, later)));
        }
        true
    }
}
