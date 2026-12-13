//! Unmaking a bucket: the head of an emptied bucket leaves the record, which shrinks to the
//! shape that holds the heads left.

mod tree;

use super::make::put_head;
use super::tree::TREE;
use super::{EMPTY, LIST, ONE, RECORD, Record, TWO, extent};
#[cfg(verus_keep_ghost)]
use super::{
    NODE_RECORD, bytes_at, contents, entry_ok, fresh_list, held, in_list, is_packed, is_tree,
    kept_apart, lemma_front_bytes, lemma_rank_unique, lemma_ranked, lemma_tidy, list_base, list_ok,
    ordered, places, rank_of, shape_of, tidy, width_for,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::FULL;
#[cfg(verus_keep_ghost)]
use crate::bucket::{Bucket, Place, lemma_least_small};
use crate::bucket::{Head, Slot};
use crate::edge::Key;
use crate::labels::Labels;
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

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
    &&& after.spare() + 1 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.owned(), after.record_bytes(node), before.owned(), before.record_bytes(node))
    &&& exists|later: Seq<Head>| #[trigger] unmade_as(after, before, labels, node, heads, (p, later))
}

/// A bucket held at a tidy node's place `i` is head `i`'s.
pub(crate) proof fn lemma_held_head<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int, b: Bucket)
    requires
        tidy(store, labels, node, heads),
        0 <= i < heads.len(),
        b.place_of() == places(store, node)[i],
        held(store, node, b),
    ensures
        b.head_of() == heads[i],
{
    assert(entry_ok(store, labels, node, heads, i));
    let place = places(store, node)[i];
    let bytes = bytes_at(store, node, place);
    match place {
        Place::Record { from, slot, .. } => {
            assert(bytes == store.record_bytes(node).subrange(from as int, from + slot.size()));
        },
        Place::Listed { at } => {
            assert(bytes == bytes_of(store.owned(), at as nat, FULL as nat));
        },
        Place::Packed { at, size, .. } => {
            assert(bytes == bytes_of(store.owned(), at as nat, size as nat));
        },
    }
    Head::lemma_unique(b.head_of(), heads[i], place.slot_of(), bytes);
}

/// A node whose record no longer names a list, once the list's extent went back to the store,
/// still dropped its head `at.0`, its heads `at.1`.
pub(crate) proof fn lemma_unlisted<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, at: (int, Seq<Head>))
    requires
        unmade(mid, before, labels, node, heads, at.0),
        unmade_as(mid, before, labels, node, heads, at),
        0 <= node < before.nodes(),
        shape_of(mid.record_bytes(node)) != LIST,
        shape_of(before.record_bytes(node)) == LIST,
        !is_tree(before.record_bytes(node)),
        after.wf(),
        after.id() == mid.id(),
        after.spare() >= mid.spare(),
        after.owned() == mid.owned().remove_keys(crate::store::range(list_base(before.record_bytes(node)) as nat, size_of(before.record_bytes(node)[2] as int))),
        after.nodes() == mid.nodes(),
        forall|i: int| #[trigger] after.spec_record_at(i) == mid.spec_record_at(i),
        forall|i: int| #[trigger] after.record_bytes(i) == mid.record_bytes(i),
    ensures
        unmade(after, before, labels, node, heads, at.0),
{
    let later = at.1;
    let rb = before.record_bytes(node);
    assert(places(after, node) == places(mid, node));
    assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(after, labels, node, later, i) by {
        assert(entry_ok(mid, labels, node, later, i));
    }
    lemma_tidy(after, labels, node, later);
    assert(contents(after, labels, node, later) =~= contents(mid, labels, node, later));
    assert(unmade_as(after, before, labels, node, heads, at));
    assert(kept_apart(after.owned(), before.owned(), rb)) by {
        assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(before.owned(), rb, a as int)
            implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
            assert(!crate::store::range(list_base(rb) as nat, size_of(rb[2] as int)).contains(a));
        }
    }
    assert(fresh_list(after.owned(), after.record_bytes(node), before.owned(), rb));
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
                proof! {
                    self.lemma_found(store, labels, heads, 0, 1, Slot::Full);
                }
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
                let (Some(a), Some(b)) = (
                    self.any_head(store, Slot::Compact, 1),
                    self.any_head(store, Slot::Compact, 12),
                ) else {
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
            LIST => {
                let (len, class, _) = self.list();
                if class == TREE {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(heads), Ghost(p));
                    self.untree(store, labels, key)
                } else if let Some(list) = self.packed() {
                    match len {
                        0 | 1 => false,
                        2 => {
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                self.lemma_read(store);
                                self.lemma_heads(store, labels, heads);
                                lemma_ranked(store, labels, self.node@, heads);
                                self.lemma_packed(store, heads, list);
                            }
                            #[cfg(verus_keep_ghost)]
                            proof_with!(Ghost(heads), Ghost(p));
                            self.unlist_packed(store, labels, list, key)
                        }
                        _ => {
                            let mut record = Record {
                                at: self.at,
                                bytes: self.bytes,
                                #[cfg(verus_keep_ghost)]
                                node: self.node,
                            };
                            #[cfg(verus_keep_ghost)]
                            proof_with!(Ghost(heads), Ghost(p), Ghost(*labels));
                            record.packed_drop(store, list, key)
                        }
                    }
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    /// Moves the head left of the node's packed list of two, but for the one of `key`, into the
    /// record, and gives the list's extent back.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(p): Ghost<int>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            is_packed(self.bytes@),
            list.named(self.bytes@),
            heads.len() == 2,
            0 <= p < 2,
            heads[p].spec_key() == key,
        ensures
            r ==> unmade(final(store), old(store), labels, self.node_of(), heads, p),
            !r ==> *final(store) == *old(store),
    ))]
    fn unlist_packed<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        list: super::packed::List,
        key: Key,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost node = self.node@;
            let ghost rb = s0.record_bytes(node);
            let ghost ps = places(store, node);
            self.lemma_read(store);
            self.lemma_heads(store, labels, heads);
            lemma_ranked(store, labels, node, heads);
            self.lemma_packed(store, heads, list);
            assert(list_ok(store, rb));
            assert(self.bytes@.len() >= RECORD);
            Self::lemma_named_wf(store, list, self.bytes@);
            Bucket::lemma_of(ps[0], heads[0]);
            Bucket::lemma_of(ps[1], heads[1]);
            assert(held(store, node, Bucket::of(ps[0], heads[0])));
            assert(held(store, node, Bucket::of(ps[1], heads[1])));
            assert(ordered(heads));
            assert(rank_of(heads[0].spec_key()) < rank_of(heads[1].spec_key()));
        }
        let Some(first) = self.packed_nth(store, list, 0) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_held_head(store, labels, node, heads, 0, first);
            lemma_rank_unique(heads[0].spec_key(), key);
        }
        let keep = if extent::rank(first.key()) == extent::rank(key) {
            let Some(second) = self.packed_nth(store, list, 1) else {
                return false;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_held_head(store, labels, node, heads, 1, second);
                assert(p == 0);
            }
            second
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(p == 1);
            }
            first
        };
        let width = labels.width(keep.key().label());
        #[cfg(verus_keep_ghost)]
        proof! {
            let q = 1 - p;
            assert(keep.head_of() == heads[q]);
            assert(entry_ok(store, labels, node, heads, q));
            keep.head_of().lemma_widens_from(keep.place_of().slot_of(), width);
            lemma_least_small(keep.head_of());
        }
        let moved = keep.moved_to(Slot::Full, width);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads), Ghost(p));
        self.single(store, labels, moved);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            let ghost later = choose|l: Seq<Head>| #[trigger] unmade_as(&s1, &s0, labels, node, heads, (p, l));
            assert(list.right(&s0));
            assert(s1.owns(list.base as int, size_of(list.class.id()) as int));
        }
        store.give(list.class, list.base);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_front_bytes(self.bytes@);
            assert(self.bytes@[2] == rb[2]);
            assert(list.class.id() == self.bytes@[2] as int);
            assert(list.base as int == list_base(rb));
            lemma_unlisted(store, &s1, &s0, labels, node, heads, (p, later));
        }
        true
    }

    /// Empties the record of its one head.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            heads.len() == 1,
        ensures
            unmade(final(store), old(store), labels, self.node_of(), heads, 0),
            final(store).owned() == old(store).owned(),
            shape_of(final(store).record_bytes(self.node_of())) != LIST,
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
            let later = Seq::<Head>::empty();
            assert(places(store, node) =~= Seq::<Place>::empty());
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
            heads.len() == 2,
            0 <= p < 2,
            moved.spec_key() == heads[1 - p].spec_key(),
            moved.fits(Slot::Full),
            moved.laid(Slot::Full, width_for(labels, moved)),
            moved.held(Slot::Full, width_for(labels, moved))
                == heads[1 - p].held(places(old(store), self.node_of())[1 - p].slot_of(), width_for(labels, heads[1 - p])),
        ensures
            unmade(final(store), old(store), labels, self.node_of(), heads, p),
            final(store).owned() == old(store).owned(),
            shape_of(final(store).record_bytes(self.node_of())) != LIST,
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
            let later = seq![moved];
            assert(entry_ok(store, labels, node, later, 0));
            lemma_tidy(store, labels, node, later);
            let cb = contents(&before, labels, node, heads);
            assert(contents(store, labels, node, later) =~= cb.remove(p));
            assert(kept_apart(store.owned(), before.owned(), rb));
            assert(unmade_as(store, &before, labels, node, heads, (p, later)));
        }
    }
}
