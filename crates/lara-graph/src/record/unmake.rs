//! Unmaking a bucket: the head of an emptied bucket leaves the record, which shrinks to the
//! shape that holds the heads left.

mod tree;

use super::make::put_head;
use super::tree::TREE;
#[cfg(verus_keep_ghost)]
use super::tree::{lemma_start, lemma_tree_at};
use super::{EMPTY, LIST, ONE, RECORD, Record, TWO, extent};
#[cfg(verus_keep_ghost)]
use super::{
    NODE_RECORD, bytes_at, contents, dir_of, entry_ok, fresh_list, held, in_list, is_packed,
    is_tree, kept_apart, leaves_of, lemma_front_bytes, lemma_rank_unique, lemma_ranked, lemma_tidy,
    list_base, list_ok, ordered, places, rank_of, relisted, room_of, shape_of, tidy, width_for,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::FULL;
#[cfg(verus_keep_ghost)]
use crate::bucket::{Bucket, Place, lemma_least_small};
use crate::bucket::{Head, Scratch, Slot};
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
pub(crate) open spec fn unmade_as<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, at: (int, Seq<Head>)) -> bool {
    &&& 0 <= at.0 < heads.len()
    &&& at.1.len() + 1 == heads.len()
    &&& tidy(after, labels, node, at.1)
    &&& contents(after, labels, node, at.1) == contents(before, labels, node, heads).remove(at.0)
}

/// The store `after` node `node`, with `heads`, dropped its head `p`: only the node's record and
/// list changed, and its heads hold what they held but for head `p`'s.
pub(crate) open spec fn unmade<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, p: int) -> bool {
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

/// The store `after` node `node` dropped the head `p` of `key`, a bucket's that held no edges
/// ([`unmade`]).
pub(crate) open spec fn dropped<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, p: int, key: Key) -> bool {
    &&& 0 <= p < heads.len()
    &&& heads[p].spec_key() == key
    &&& heads[p].count_spec() == 0
    &&& unmade(after, before, labels, node, heads, p)
}

/// The store `after` node `node` gave its list up for an empty record: only the node's record and
/// list changed.
pub(crate) open spec fn wiped<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.owned(), after.record_bytes(node), before.owned(), before.record_bytes(node))
    &&& tidy(after, labels, node, Seq::<Head>::empty())
}

/// A bucket held at a tidy node's place `i` is head `i`'s.
pub(crate) proof fn lemma_held_head<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int, b: Bucket)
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
pub(crate) proof fn lemma_unlisted<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, at: (int, Seq<Head>))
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

/// A node whose packed list of two went into its record as two compact heads, `later`, once
/// the list's extent went back to the store, laid its list anew.
pub(crate) proof fn lemma_paired<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, later: Seq<Head>)
    requires
        before.wf(),
        mid.wf(),
        tidy(before, labels, node, heads),
        tidy(mid, labels, node, later),
        later.len() == heads.len(),
        contents(mid, labels, node, later) == contents(before, labels, node, heads),
        mid.id() == before.id(),
        mid.nodes() == before.nodes(),
        mid.spare() >= before.spare(),
        mid.owned() == before.owned(),
        forall|i: int| #[trigger] mid.spec_record_at(i) == before.spec_record_at(i),
        forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] mid.record_bytes(i) == before.record_bytes(i),
        mid.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
            == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int),
        shape_of(mid.record_bytes(node)) == TWO,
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
        relisted(after, before, labels, node, heads, later),
{
    let rb = before.record_bytes(node);
    assert(places(after, node) == places(mid, node));
    assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(after, labels, node, later, i) by {
        assert(entry_ok(mid, labels, node, later, i));
    }
    lemma_tidy(after, labels, node, later);
    assert(contents(after, labels, node, later) =~= contents(mid, labels, node, later));
    assert(kept_apart(after.owned(), before.owned(), rb)) by {
        assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(before.owned(), rb, a as int)
            implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
            assert(!crate::store::range(list_base(rb) as nat, size_of(rb[2] as int)).contains(a));
        }
    }
    assert(fresh_list(after.owned(), after.record_bytes(node), before.owned(), rb));
    assert(room_of(after.record_bytes(node)) == room_of(rb));
}

/// A node whose head `p` has a full slot in its record has no other.
pub(crate) proof fn lemma_sole<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, p: int, at: u64)
    requires
        tidy(store, labels, node, heads),
        0 <= p < heads.len(),
        places(store, node)[p] == (Place::Record { from: 1, slot: Slot::Full, at }),
        0 <= node < store.nodes(),
        store.wf(),
    ensures
        heads.len() == 1,
        store.record_bytes(node).len() == NODE_RECORD,
        p == 0,
        at == store.spec_record_at(node),
{
    let bytes = store.record_bytes(node);
    if is_tree(bytes) {
        let d = dir_of(store.owned(), bytes);
        lemma_start(d, 0, leaves_of(bytes));
        let kj = lemma_tree_at(d, leaves_of(bytes), p);
    }
    store.lemma_record_len(node);
}

} // verus!

/// Empties the record at `at`, node `node`'s, of its one head, whatever that holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        0 <= node < old(store).nodes(),
        node <= u32::MAX,
        at == old(store).spec_record_at(node),
        old(store).record_bytes(node).len() == NODE_RECORD,
        tidy(old(store), labels, node, heads),
        heads.len() == 1,
    ensures
        unmade(final(store), old(store), labels, node, heads, 0),
        final(store).owned() == old(store).owned(),
        shape_of(final(store).record_bytes(node)) != LIST,
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the labels are for the proofs")
)]
pub(crate) fn clear<M: Memory>(store: &mut Store<M>, labels: &Labels, at: u64) {
    let mut bytes = [0; RECORD];
    bytes[0] = EMPTY;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node as u64));
    store.write_record(at, 0, &bytes);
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Empties the record of the packed list it names, whatever its heads hold, gives the list's
    /// extent back, and returns whether it did: not when it names none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
        ensures
            r ==> wiped(final(store), old(store), labels, self.node_of()),
            !r ==> *final(store) == *old(store),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    #[inline]
    pub(crate) fn wipe<M: Memory>(&self, store: &mut Store<M>, labels: &Labels) -> bool {
        if self.shape() != LIST {
            return false;
        }
        let Some(list) = self.packed() else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost node = self.node@;
            let ghost rb = s0.record_bytes(node);
            self.lemma_read(store);
            self.lemma_heads(store, labels, heads);
            lemma_ranked(store, labels, node, heads);
            self.lemma_packed(store, heads, list);
            assert(list_ok(store, rb));
            lemma_front_bytes(self.bytes@);
            assert(self.bytes@[2] == rb[2]);
            assert(list.base as int == list_base(rb));
        }
        let mut bytes = [0; RECORD];
        bytes[0] = EMPTY;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost after = store.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(shape_of(after) == EMPTY) by {
                assert(after[0] == bytes@[0]);
                assert(EMPTY & 3 == EMPTY) by (bit_vector);
            }
            assert(store.owns(list.base as int, size_of(list.class.id()) as int));
        }
        store.give(list.class, list.base);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(places(store, node) =~= Seq::<Place>::empty());
            assert(kept_apart(store.owned(), s0.owned(), rb)) by {
                assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !in_list(s0.owned(), rb, a as int)
                    implies store.owned().contains_key(a) && store.owned()[a] == s0.owned()[a] by {
                    assert(!crate::store::range(list_base(rb) as nat, size_of(rb[2] as int)).contains(a));
                }
            }
        }
        true
    }

    /// Drops the head of `key` if the node has one and it is a bucket's that holds no edges, and
    /// returns whether it did.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            old(scratch).ready(),
        ensures
            final(scratch).ready(),
            r ==> exists|p: int| #[trigger] dropped(final(store), old(store), labels, self.node_of(), heads, p, key),
            !r ==> *final(store) == *old(store),
    ))]
    pub(crate) fn drop_bare<M: Memory>(
        mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        labels: &Labels,
        key: Key,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
            self.lemma_heads(store, labels, heads);
            lemma_ranked(store, labels, self.node@, heads);
        }
        if self.shape() == LIST {
            let (len, class, _) = self.list();
            if class != TREE && len > 2 {
                let Some(list) = self.packed() else {
                    return false;
                };
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads), Ghost(*labels));
                let done = self.packed_drop(store, scratch, list, key);
                return done;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let found = self.find(store, key);
        let Some(bucket) = found else {
            return false;
        };
        if !bucket.is_bare() {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost node = self.node_of();
            let ghost p = choose|i: int| 0 <= i < heads.len() && places(store, node)[i] == bucket.place_of() && heads[i] == bucket.head_of();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads), Ghost(p));
        let done = self.unmake(store, labels, key);
        #[cfg(verus_keep_ghost)]
        proof! {
            if done {
                assert(dropped(store, &s0, labels, node, heads, p, key));
            }
        }
        done
    }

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
    fn unmake<M: Memory>(&self, store: &mut Store<M>, labels: &Labels, key: Key) -> bool {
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
                } else {
                    match self.packed() {
                        Some(list) if len == 2 => {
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
                        _ => false,
                    }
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

    /// Lays the node's packed list of two heads, if both fit compact slots, as two heads in the
    /// record, and gives the list's extent back: one read then finds either. A list of two is
    /// left when a head that did not fit a compact slot when the second came, an inline one,
    /// later moved its edges out.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
        ensures
            r ==> exists|later: Seq<Head>| #[trigger] relisted(final(store), old(store), labels, self.node_of(), heads, later),
            r ==> final(store).spare() >= old(store).spare(),
            !r ==> *final(store) == *old(store),
    ))]
    pub(crate) fn pair_list<M: Memory>(&self, store: &mut Store<M>, labels: &Labels) -> bool {
        let (len, class, _) = self.list();
        if self.shape() != LIST || len != 2 || class == TREE {
            return false;
        }
        let Some(list) = self.packed() else {
            return false;
        };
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
            assert(heads.len() == 2);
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
        let Some(second) = self.packed_nth(store, list, 1) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_held_head(store, labels, node, heads, 0, first);
            lemma_held_head(store, labels, node, heads, 1, second);
            assert(entry_ok(store, labels, node, heads, 0));
            assert(entry_ok(store, labels, node, heads, 1));
        }
        let (wa, wb) = (
            labels.width(first.key().label()),
            labels.width(second.key().label()),
        );
        if !first.compacts(wa) || !second.compacts(wb) {
            return false;
        }
        let a = first.moved_to(Slot::Compact, wa);
        let b = second.moved_to(Slot::Compact, wb);
        let mut bytes = [0; RECORD];
        bytes[0] = TWO;
        put_head(&mut bytes, 1, Slot::Compact, &a);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost laid = bytes@;
        }
        put_head(&mut bytes, 12, Slot::Compact, &b);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            let ghost later = seq![a, b];
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = s1.record_bytes(node);
            assert(bytes@.subrange(1, 12) =~= laid.subrange(1, 12));
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after.subrange(1, 12) =~= bytes@.subrange(1, 12));
            assert(after.subrange(12, 23) =~= bytes@.subrange(12, 23));
            assert(shape_of(after) == TWO) by {
                assert(after[0] == bytes@[0]);
                assert(TWO & 3 == TWO) by (bit_vector);
            }
            assert(places(&s1, node) == seq![self.place_spec(1, Slot::Compact), self.place_spec(12, Slot::Compact)]);
            assert(later[0] == a && later[1] == b);
            assert(entry_ok(&s1, labels, node, later, 0));
            assert(entry_ok(&s1, labels, node, later, 1));
            assert(ordered(later)) by {
                assert(rank_of(later[0].spec_key()) < rank_of(later[1].spec_key()));
            }
            lemma_tidy(&s1, labels, node, later);
            assert(contents(&s1, labels, node, later) =~= contents(&s0, labels, node, heads));
            assert(s1.owns(list.base as int, size_of(list.class.id()) as int));
        }
        store.give(list.class, list.base);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_front_bytes(self.bytes@);
            assert(self.bytes@[2] == rb[2]);
            assert(list.class.id() == self.bytes@[2] as int);
            assert(list.base as int == list_base(rb));
            lemma_paired(store, &s1, &s0, labels, node, heads, later);
        }
        true
    }

    /// Empties the record of its one head ([`clear`]).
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
    fn empty<M: Memory>(&self, store: &mut Store<M>, labels: &Labels) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.node@), Ghost(heads));
        clear(store, labels, self.at);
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
