//! Unmaking a bucket whose head is in the node's tree.

#[cfg(verus_keep_ghost)]
use super::super::tree::dir_bytes;
use super::super::{MOST, Record, STRIDE, extent, packed, tree};
#[cfg(verus_keep_ghost)]
use super::super::{
    NODE_RECORD, RECORD, base_of, contents, dir_of, entry_ok, fresh_list, in_list, is_tree,
    kept_apart, leaves_of, lemma_ranked, list_ok, rank_of, tidy, width_for,
};
#[cfg(verus_keep_ghost)]
use super::{unmade, unmade_as};
use crate::bucket::{FULL, Head, Slot};
use crate::edge::Key;
use crate::labels::Labels;
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, range, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// `laying` holds `laid`, the tree's `heads` each laid out anew for the list, holding what it held.
pub(super) open spec fn laid_from(laying: packed::Laying<{ packed::MOST_BYTES }>, labels: &Labels, heads: Seq<Head>, laid: Seq<Head>) -> bool {
    &&& laying.laid(laid)
    &&& laying.count_of() == heads.len()
    &&& laid.len() == heads.len()
    &&& forall|j: int| 0 <= j < heads.len() ==> {
        let slot = Slot::Fit(laying.size_of_head(j));
        &&& #[trigger] laid[j].spec_key() == heads[j].spec_key()
        &&& laid[j].laid(slot, width_for(labels, laid[j]))
        &&& laid[j].held(slot, width_for(labels, laid[j])) == heads[j].held(Slot::Full, width_for(labels, heads[j]))
    }
}

broadcast use crate::bucket::lemma_fitted;

/// The store `after` holds node `node`'s heads, `heads` in `before`, as `later`: tidy, holding
/// what they held.
pub(super) open spec fn folded<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, later: Seq<Head>) -> bool {
    &&& later.len() == heads.len()
    &&& tidy(after, labels, node, later)
    &&& contents(after, labels, node, later) == contents(before, labels, node, heads)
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
        if left == 1 && 1 < total && total - 1 <= u32::from(MOST / 2) && store.has_spare() {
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
            proof_decl! {
                let ghost folds = choose|f: Seq<Head>| #[trigger] folded(store, &s2, labels, node, later, f);
            }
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
                        assert(!s2.owned().contains_key(a as nat));
                        if s0.owned().contains_key(a as nat) && !in_list(s0.owned(), rb, a) {
                            assert(s2.owned().contains_key(a as nat));
                        }
                    }
                }
                assert(unmade_as(store, &s0, labels, node, heads, (p, folds)));
            }
        }
        true
    }

    /// Makes the record of a node whose tree has one leaf of `n.0` heads, at `n.1`, name them as a
    /// packed list, and gives the tree's pages back.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            old(self).read_from(old(store)),
            tidy(old(store), labels, old(self).node_of(), heads),
            is_tree(old(self).bytes@),
            leaves_of(old(self).bytes@) == 1,
            1 <= heads.len() <= MOST,
            n.0 as int == heads.len(),
            n.1 as int == tree::leaf_base(dir_of(old(store).owned(), old(self).bytes@), 0),
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).nodes() == old(store).nodes(),
            final(store).spare() + 1 >= old(store).spare(),
            forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
            forall|i: int| 0 <= i < old(store).nodes() && i != old(self).node_of()
                ==> #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
            final(store).record_bytes(old(self).node_of()).subrange(RECORD as int, NODE_RECORD as int)
                == old(store).record_bytes(old(self).node_of()).subrange(RECORD as int, NODE_RECORD as int),
            forall|a: nat| #[trigger] old(store).owned().contains_key(a)
                && !in_list(old(store).owned(), old(store).record_bytes(old(self).node_of()), a as int)
                ==> final(store).owned().contains_key(a) && final(store).owned()[a] == old(store).owned()[a],
            forall|a: int| #[trigger] in_list(final(store).owned(), final(store).record_bytes(old(self).node_of()), a)
                ==> !old(store).owned().contains_key(a as nat),
            exists|later: Seq<Head>| #[trigger] folded(final(store), old(store), labels, old(self).node_of(), heads, later),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(200))]
    fn fold<M: Memory>(&mut self, store: &mut Store<M>, labels: &Labels, n: (u32, u64)) {
        let dir = self.dir();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost node = self.node@;
            let ghost rb = s0.record_bytes(node);
            self.lemma_read(store);
            assert(list_ok(store, rb));
            let ghost d = dir_of(store.owned(), rb);
            tree::lemma_start(d, 1, 1);
            assert(tree::start(d, 0) == 0);
            lemma_ranked(store, labels, node, heads);
            tree::lemma_holds_of(store, node, heads);
            tree::lemma_leaf_base(d, 0);
            tree::lemma_pages_apart(n.1 as int, dir as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(heads), Ghost(dir as int));
        let laid_out = lay_leaf(store, labels, n);
        let Some(laying) = laid_out else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost laid = choose|laid: Seq<Head>| #[trigger] laid_from(laying, labels, heads, laid);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(laid));
        let Some(list) = laying.finish(store) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            assert(s0.owns(dir as int, PAGE as int));
            assert(crate::store::owned(s0.owned(), n.1 as int, PAGE as int));
            assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s1.owned().dom().contains(a) by {
                assert(s0.owned().dom().contains(a));
            }
            assert forall|a: nat| n.1 <= a < n.1 + PAGE implies #[trigger] s1.owned().dom().contains(a) by {
                assert(s0.owned().dom().contains(a));
            }
            assert(s1.owns(dir as int, PAGE as int));
            assert(s1.owns(n.1 as int, PAGE as int));
        }
        store.give(Class::page(), dir);
        store.give(Class::page(), n.1);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s2 = *store;
            let ghost (base, len) = (list.base as int, size_of(list.class.id()));
            assert forall|a: nat| list.base <= a < list.base + size_of(list.class.id())
                implies #[trigger] store.owned().contains_key(a) && store.owned()[a] == s1.owned()[a] by {
                assert(s1.owned().dom().contains(a));
                assert(!s0.owned().contains_key(a));
                assert(!range(dir as nat, PAGE as nat).contains(a));
                assert(!range(n.1 as nat, PAGE as nat).contains(a));
            }
            list.lemma_owned_same(store, &s1, laid);
            self.lemma_read_kept(store, &s0);
        }
        self.name_list(store, list);
        #[cfg(verus_keep_ghost)]
        proof! {
            list.lemma_owned_same(store, &s2, laid);
            assert forall|j: int| 0 <= j < laid.len()
                implies #[trigger] laid[j].laid(Slot::Fit(list.ext(store)[j]), width_for(labels, laid[j])) by {}
            self.lemma_named_fresh(store, labels, list, laid);
            let ca = contents(store, labels, node, laid);
            let cb = contents(&s0, labels, node, heads);
            assert(ca =~= cb) by {
                assert forall|j: int| 0 <= j < laid.len() implies #[trigger] ca[j] == cb[j] by {
                    crate::record::lemma_listed_slot(&s0, labels, node, heads, j);
                }
            }
            assert(folded(store, &s0, labels, node, heads, laid));
            assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !in_list(s0.owned(), rb, a as int)
                implies store.owned().contains_key(a) && store.owned()[a] == s0.owned()[a] by {
                assert(!tree::in_tree(s0.owned(), dir as int, 1, a as int));
                assert(!(n.1 <= a < n.1 + PAGE));
                assert(s1.owned().contains_key(a));
                assert(!range(dir as nat, PAGE as nat).contains(a));
                assert(!range(n.1 as nat, PAGE as nat).contains(a));
            }
            assert forall|a: int| #[trigger] in_list(store.owned(), store.record_bytes(node), a)
                implies !s0.owned().contains_key(a as nat) by {
                self.lemma_read(store);
                assert(in_list(store.owned(), self.bytes@, a));
                assert(list.base <= a < list.base + size_of(list.class.id()));
            }
        }
    }
}

/// The `leaf.0` heads of a tree's only leaf, at `leaf.1`, laid out one by one, rising by key, as a
/// packed list's.
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(heads): Ghost<Seq<Head>>, Ghost(dir): Ghost<int>
    requires
        store.wf(),
        tree::holds(store, dir, 1, heads),
        tidy(store, labels, node, heads),
        is_tree(store.record_bytes(node)),
        1 <= heads.len() <= MOST,
        leaf.0 as int == heads.len(),
        leaf.1 as int == tree::leaf_base(dir_bytes(store.owned(), dir), 0),
    ensures
        r is Some,
        r matches Some(laying) ==> exists|laid: Seq<Head>| #[trigger] laid_from(laying, labels, heads, laid),
))]
#[expect(
    clippy::as_conversions,
    reason = "a leaf holds no more than MOST heads, each an entry of its page"
)]
fn lay_leaf<M: Memory>(
    store: &Store<M>,
    labels: &Labels,
    leaf: (u32, u64),
) -> Option<packed::Laying<{ packed::MOST_BYTES }>> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost rb = store.record_bytes(node);
        let ghost mut laid: Seq<Head> = Seq::empty();
        lemma_ranked(store, labels, node, heads);
    }
    let n = leaf;
    let count = n.0 as usize;
    let mut laying = packed::Laying::<{ packed::MOST_BYTES }>::new(count);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            rb == store.record_bytes(node),
            tree::holds(store, dir as int, 1, heads),
            tidy(store, labels, node, heads),
            is_tree(rb),
            count as int == heads.len(),
            n.1 as int == tree::leaf_base(dir_bytes(store.owned(), dir as int), 0),
            laying.laid(laid),
            laying.count_of() == count,
            laid.len() == i,
            i <= count,
            forall|j: int| 0 <= j < i ==> {
                let slot = Slot::Fit(laying.size_of_head(j));
                &&& #[trigger] laid[j].spec_key() == heads[j].spec_key()
                &&& laid[j].laid(slot, width_for(labels, laid[j]))
                &&& laid[j].held(slot, width_for(labels, laid[j])) == heads[j].held(Slot::Full, width_for(labels, heads[j]))
            },
        decreases count - i,
    ))]
    // Bound: constant: a leaf holds at most a byte's count of heads.
    while i < count {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost kj = tree::lemma_holds_at(store, dir as int, 1, heads, i as int);
            assert(kj.0 == 0 && kj.1 == i);
            assert(entry_ok(store, labels, node, heads, i as int));
            crate::record::lemma_listed_slot(store, labels, node, heads, i as int);
        }
        let mut bytes = [0; FULL];
        store.read(n.1 + (STRIDE * i as u64), &mut bytes);
        let Some(head) = Head::decode(Slot::Full, &bytes) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(heads[i as int].fits(Slot::Full) && heads[i as int].written(Slot::Full, bytes@));
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            Head::lemma_unique(head, heads[i as int], Slot::Full, bytes@);
            if i > 0 {
                assert(rank_of(heads[i - 1].spec_key()) < rank_of(heads[i as int].spec_key()));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(laid));
        let _put = laying.put_full(labels, &head)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            laid = laid.push(_put);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(exists|l: Seq<Head>| #[trigger] laid_from(laying, labels, heads, l)) by {
            assert(laid_from(laying, labels, heads, laid));
        }
    }
    let laid_out = Some(laying);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(laid_out matches Some(l) && l == laying);
    }
    laid_out
}
