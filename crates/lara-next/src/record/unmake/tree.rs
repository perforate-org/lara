//! Unmaking a bucket whose head is in the node's tree.

#[cfg(verus_keep_ghost)]
use super::super::{
    LIST, NODE_RECORD, RECORD, STRIDE, base_of, contents, dir_of, entry_at, entry_ok, fresh_list,
    in_list, is_tree, kept_apart, leaves_of, lemma_kept, lemma_ranked, lemma_tidy, len_of, list_ok,
    places, shape_of, tidy, total_of,
};
use super::super::{MOST, Record, extent, tree};
#[cfg(verus_keep_ghost)]
use super::{unmade, unmade_as};
#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::bucket::{FULL, Place};
use crate::edge::Key;
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, range};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// A node whose tree of one leaf became a list of that leaf's page, its directory's page gone,
/// is tidy with the same heads, holding the same, in bytes its tree had.
proof fn lemma_folded<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>)
    requires
        tidy(before, labels, node, heads),
        is_tree(before.record_bytes(node)),
        leaves_of(before.record_bytes(node)) == 1,
        after.nodes() == before.nodes(),
        after.spec_record_at(node) == before.spec_record_at(node),
        after.record_bytes(node).len() == NODE_RECORD,
        shape_of(after.record_bytes(node)) == LIST,
        after.record_bytes(node)[2] == SLAB_CLASSES,
        len_of(after.record_bytes(node)) == heads.len(),
        base_of(after.record_bytes(node)) == tree::leaf_base(dir_of(before.owned(), before.record_bytes(node)), 0),
        after.owned() == before.owned().remove_keys(range(base_of(before.record_bytes(node)) as nat, PAGE as nat)),
    ensures
        !is_tree(after.record_bytes(node)),
        tidy(after, labels, node, heads),
        contents(after, labels, node, heads) == contents(before, labels, node, heads),
        forall|a: int| #[trigger] in_list(after.owned(), after.record_bytes(node), a)
            ==> in_list(before.owned(), before.record_bytes(node), a)
            && !(base_of(before.record_bytes(node)) <= a < base_of(before.record_bytes(node)) + PAGE),
{
    let rb = before.record_bytes(node);
    let ra = after.record_bytes(node);
    let dir = base_of(rb);
    let d = dir_of(before.owned(), rb);
    let base = tree::leaf_base(d, 0);
    assert(list_ok(before, rb));
    assert(1 <= tree::leaf_count(d, 0) <= MOST);
    tree::lemma_leaf_base(d, 0);
    tree::lemma_pages_apart(base, dir);
    tree::lemma_start(d, 1, 1);
    assert(tree::start(d, 1) == tree::leaf_count(d, 0)) by {
        assert(tree::start(d, 0) == 0);
    }
    assert(places(before, node) =~= places(after, node)) by {
        assert(tree::tree_places(d, 1) =~= tree::tree_places(d, 0) + tree::leaf_places(d, 0));
        assert(tree::tree_places(d, 0) =~= Seq::<Place>::empty());
    }
    assert forall|a: nat| base <= a < base + PAGE implies #[trigger] after.owned().dom().contains(a)
        && after.owned()[a] == before.owned()[a] by {
        assert(crate::store::owned(before.owned(), base, PAGE as int));
        assert(before.owned().dom().contains(a));
        assert(!range(dir as nat, PAGE as nat).contains(a));
    }
    assert(STRIDE * heads.len() <= PAGE) by (nonlinear_arith)
        requires heads.len() <= MOST, MOST == 170, STRIDE == 24, PAGE == 4096;
    assert(list_ok(after, ra));
    assert forall|i: int| 0 <= i < heads.len() implies #[trigger] entry_ok(after, labels, node, heads, i) by {
        assert(entry_ok(before, labels, node, heads, i));
        assert(places(after, node)[i] == entry_at(base, i));
        assert(STRIDE * i + FULL <= PAGE) by (nonlinear_arith)
            requires 0 <= i < heads.len(), heads.len() <= MOST, MOST == 170, STRIDE == 24, FULL == 23, PAGE == 4096;
        lemma_kept(after.owned(), before.owned(), (base + STRIDE * i) as nat, FULL as nat);
    }
    lemma_tidy(after, labels, node, heads);
    assert(contents(after, labels, node, heads) =~= contents(before, labels, node, heads));
    assert forall|a: int| #[trigger] in_list(after.owned(), ra, a)
        implies in_list(before.owned(), rb, a) && !(dir <= a < dir + PAGE) by {
        assert(tree::in_leaves(d, 1, a));
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Drops the head of `key`, head `p` of the node's `heads`, from the node's tree, unless it is
    /// the tree's only one, and returns whether it did.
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
        let Some(left) = tree::take::take(store, dir, leaves, extent::rank(key)) else {
            return false;
        };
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
        shrunk.save_tree(store, total - 1, dir, left);
        #[cfg(verus_keep_ghost)]
        proof! {
            let later = heads.remove(p);
            let after = store.record_bytes(node);
            tree::lemma_holds_same(store, &s1, dir as int, left as int, later);
            tree::lemma_tree_unmade(&s0, store, labels, node, heads, p);
            assert(kept_apart(store.owned(), s0.owned(), rb));
            assert(fresh_list(store.owned(), after, s0.owned(), rb)) by {
                assert forall|a: int| #[trigger] in_list(store.owned(), after, a)
                    implies in_list(s0.owned(), rb, a) || !s0.owned().contains_key(a as nat) by {
                    assert(tree::in_tree(s1.owned(), dir as int, left as int, a));
                }
            }
            assert(unmade_as(store, &s0, labels, node, heads, (p, later)));
        }
        if left == 1 && total - 1 <= u32::from(MOST / 2) {
            #[cfg(verus_keep_ghost)]
            proof! {
                shrunk.lemma_read(store);
                assert(tree::dir_ok(store, dir as int, 1));
            }
            let base = tree::first_leaf(store, dir);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s2 = *store;
                let ghost later = heads.remove(p);
                assert(shrunk.node_of() == node);
                assert(is_tree(shrunk.bytes@) && leaves_of(shrunk.bytes@) == 1);
                assert(base_of(shrunk.bytes@) == dir);
                assert(tidy(store, labels, node, later));
                assert(total - 1 == later.len());
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(later));
            shrunk.fold(store, labels, (total - 1, base));
            #[cfg(verus_keep_ghost)]
            proof! {
                let rb2 = s2.record_bytes(node);
                assert(kept_apart(store.owned(), s0.owned(), rb)) by {
                    assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !in_list(s0.owned(), rb, a as int)
                        implies store.owned().contains_key(a) && store.owned()[a] == s0.owned()[a] by {
                        assert(s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a]);
                        assert(!(dir <= a < dir + PAGE));
                        assert(!range(dir as nat, PAGE as nat).contains(a));
                    }
                }
                assert(fresh_list(store.owned(), store.record_bytes(node), s0.owned(), rb)) by {
                    assert forall|a: int| #[trigger] in_list(store.owned(), store.record_bytes(node), a)
                        implies in_list(s0.owned(), rb, a) || !s0.owned().contains_key(a as nat) by {
                        assert(in_list(s2.owned(), rb2, a));
                    }
                }
                assert(unmade_as(store, &s0, labels, node, heads, (p, later)));
            }
        }
        true
    }

    /// Makes the record of a node whose tree has one leaf of `n.0` heads, at `n.1`, name it as a
    /// list, and gives the tree's directory back.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            is_tree(self.bytes@),
            leaves_of(self.bytes@) == 1,
            n.0 as int == heads.len(),
            n.1 as int == tree::leaf_base(dir_of(old(store).owned(), self.bytes@), 0),
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).nodes() == old(store).nodes(),
            final(store).spare() >= old(store).spare(),
            forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
            forall|i: int| 0 <= i < old(store).nodes() && i != self.node_of()
                ==> #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
            final(store).record_bytes(self.node_of()).subrange(RECORD as int, NODE_RECORD as int)
                == old(store).record_bytes(self.node_of()).subrange(RECORD as int, NODE_RECORD as int),
            final(store).owned() == old(store).owned().remove_keys(range(base_of(self.bytes@) as nat, PAGE as nat)),
            tidy(final(store), labels, self.node_of(), heads),
            contents(final(store), labels, self.node_of(), heads) == contents(old(store), labels, self.node_of(), heads),
            forall|a: int| #[trigger] in_list(final(store).owned(), final(store).record_bytes(self.node_of()), a)
                ==> in_list(old(store).owned(), old(store).record_bytes(self.node_of()), a),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a leaf holds no more than MOST heads"
    )]
    fn fold<M: Memory>(&self, store: &mut Store<M>, labels: &Labels, n: (u32, u64)) {
        let dir = self.dir();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            let ghost rb = before.record_bytes(node);
            self.lemma_read(store);
            assert(list_ok(store, rb));
            let ghost d = dir_of(store.owned(), rb);
            tree::lemma_start(d, 1, 1);
            assert(tree::start(d, 0) == 0);
            assert(tree::leaf_count(d, 0) <= MOST);
        }
        let bytes = extent::list_front(n.0 as u8, Class::page().index(), n.1);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost written = *store;
        }
        store.give(Class::page(), dir);
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = store.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after[0] == bytes@[0] && after[1] == bytes@[1] && after[2] == bytes@[2]);
            assert(shape_of(after) == LIST) by {
                assert(LIST & 3 == LIST) by (bit_vector);
            }
            assert(window(after, 8, 8) =~= window(bytes@, 8, 8));
            lemma_folded(store, &before, labels, node, heads);
        }
    }
}
