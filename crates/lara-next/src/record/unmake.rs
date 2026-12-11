//! Unmaking a bucket: the head of an emptied bucket leaves the record, which shrinks to the
//! shape that holds the heads left.

mod lessen;
mod tree;

use super::make::put_head;
use super::tree::TREE;
use super::{EMPTY, LIST, ONE, RECORD, Record, STRIDE, TWO, extent};
#[cfg(verus_keep_ghost)]
use super::{
    MOST, NODE_RECORD, base_of, bytes_at, contents, entry_at, entry_ok, fresh_list, in_list,
    is_tree, kept_apart, lemma_entries_moved, lemma_kept, lemma_rank_unique, lemma_ranked,
    lemma_tidy, len_of, list_ok, ordered, places, rank_of, ranks_named, shape_of, tidy, width_for,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::FULL;
use crate::bucket::{Head, Slot};
use crate::edge::Key;
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, size_of};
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
    &&& after.spare() + 1 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.owned(), after.record_bytes(node), before.owned(), before.record_bytes(node))
    &&& exists|later: Seq<Head>| #[trigger] unmade_as(after, before, labels, node, heads, (p, later))
}

/// A node's list with entry `p` closed over by those after it, as `after` holds it, names the
/// node's `heads` but for head `p`, holding what they held.
pub(crate) proof fn lemma_removed<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, p: int)
    requires
        tidy(before, labels, node, heads),
        shape_of(before.record_bytes(node)) == LIST,
        !is_tree(before.record_bytes(node)),
        0 <= p < heads.len(),
        after.nodes() == before.nodes(),
        after.spec_record_at(node) == before.spec_record_at(node),
        after.record_bytes(node).len() == NODE_RECORD,
        shape_of(after.record_bytes(node)) == LIST,
        !is_tree(after.record_bytes(node)),
        len_of(after.record_bytes(node)) == heads.len() - 1,
        after.record_bytes(node)[2] == before.record_bytes(node)[2],
        base_of(after.record_bytes(node)) == base_of(before.record_bytes(node)),
        after.owned().dom() == before.owned().dom(),
        forall|i: int| 0 <= i < p ==> bytes_at(before, node, places(before, node)[i])
            == #[trigger] bytes_of(after.owned(), (base_of(before.record_bytes(node)) + STRIDE * i) as nat, FULL as nat),
        forall|i: int| p <= i < heads.len() - 1 ==> bytes_at(before, node, places(before, node)[i + 1])
            == #[trigger] bytes_of(after.owned(), (base_of(before.record_bytes(node)) + STRIDE * i) as nat, FULL as nat),
    ensures
        tidy(after, labels, node, heads.remove(p)),
        contents(after, labels, node, heads.remove(p)) == contents(before, labels, node, heads).remove(p),
{
    let later = heads.remove(p);
    let rb = before.record_bytes(node);
    let base = base_of(rb);
    assert(list_ok(after, after.record_bytes(node))) by {
        assert(list_ok(before, rb));
        assert(heads.len() == places(before, node).len());
        assert forall|a: int| base <= a < base + size_of(rb[2] as int) implies #[trigger] after.owned().dom().contains(a as nat) by {
            assert(before.owned().dom().contains(a as nat));
        }
    }
    assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(after, labels, node, later, i) by {
        assert(places(after, node)[i] == entry_at(base, i));
        assert(bytes_at(after, node, places(after, node)[i]) == bytes_of(after.owned(), (base + STRIDE * i) as nat, FULL as nat));
        if i < p {
            assert(places(before, node)[i] == entry_at(base, i));
            assert(entry_ok(before, labels, node, heads, i));
            assert(later[i] == heads[i]);
        } else {
            assert(places(before, node)[i + 1] == entry_at(base, i + 1));
            assert(entry_ok(before, labels, node, heads, i + 1));
            assert(later[i] == heads[i + 1]);
        }
    }
    assert(ordered(later)) by {
        assert forall|i: int, j: int| 0 <= i < j < later.len()
            implies #[trigger] rank_of(later[i].spec_key()) < #[trigger] rank_of(later[j].spec_key()) by {
            let (a, b) = (if i < p { i } else { i + 1 }, if j < p { j } else { j + 1 });
            assert(rank_of(heads[a].spec_key()) < rank_of(heads[b].spec_key()));
        }
    }
    lemma_tidy(after, labels, node, later);
    let cb = contents(before, labels, node, heads);
    assert(contents(after, labels, node, later) =~= cb.remove(p)) by {
        assert forall|i: int| 0 <= i < later.len() implies #[trigger] contents(after, labels, node, later)[i] == cb.remove(p)[i] by {
            if i < p {
                assert(places(before, node)[i] == entry_at(base, i));
            } else {
                assert(places(before, node)[i + 1] == entry_at(base, i + 1));
            }
        }
    }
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
        after.owned() == mid.owned().remove_keys(crate::store::range(base_of(before.record_bytes(node)) as nat, size_of(before.record_bytes(node)[2] as int))),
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
            assert(!crate::store::range(base_of(rb) as nat, size_of(rb[2] as int)).contains(a));
        }
    }
    assert(fresh_list(after.owned(), after.record_bytes(node), before.owned(), rb));
}

/// A node that dropped head `at.0` (`before` to `mid`), its list then moved whole (`mid` to
/// `after`), dropped it.
proof fn lemma_unmade_then<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, at: (int, Seq<Head>))
    requires
        unmade(mid, before, labels, node, heads, at.0),
        unmade_as(mid, before, labels, node, heads, at),
        mid.spare() >= before.spare(),
        mid.owned().dom() == before.owned().dom(),
        0 <= node < before.nodes(),
        shape_of(before.record_bytes(node)) == LIST,
        !is_tree(before.record_bytes(node)),
        shape_of(mid.record_bytes(node)) == LIST,
        !is_tree(mid.record_bytes(node)),
        base_of(mid.record_bytes(node)) == base_of(before.record_bytes(node)),
        mid.record_bytes(node)[2] == before.record_bytes(node)[2],
        after.wf(),
        after.id() == mid.id(),
        after.nodes() == mid.nodes(),
        after.spare() + 1 >= mid.spare(),
        forall|i: int| #[trigger] after.spec_record_at(i) == mid.spec_record_at(i),
        forall|i: int| 0 <= i < mid.nodes() && i != node ==> #[trigger] after.record_bytes(i) == mid.record_bytes(i),
        after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
            == mid.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int),
        tidy(after, labels, node, at.1),
        contents(after, labels, node, at.1) == contents(mid, labels, node, at.1),
        kept_apart(after.owned(), mid.owned(), mid.record_bytes(node)),
        fresh_list(after.owned(), after.record_bytes(node), mid.owned(), mid.record_bytes(node)),
    ensures
        unmade(after, before, labels, node, heads, at.0),
{
    let rb = before.record_bytes(node);
    let r1 = mid.record_bytes(node);
    let r2 = after.record_bytes(node);
    assert(kept_apart(after.owned(), before.owned(), rb)) by {
        assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(before.owned(), rb, a as int)
            implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
            assert(mid.owned().contains_key(a) && mid.owned()[a] == before.owned()[a]);
            assert(!in_list(mid.owned(), r1, a as int));
        }
    }
    assert(fresh_list(after.owned(), r2, before.owned(), rb)) by {
        assert forall|a: int| #[trigger] in_list(after.owned(), r2, a)
            implies in_list(before.owned(), rb, a) || !before.owned().contains_key(a as nat) by {
            if in_list(mid.owned(), r1, a) {
                assert(in_list(before.owned(), rb, a));
            }
        }
    }
    assert(unmade_as(after, before, labels, node, heads, at));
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
            LIST => {
                let (len, class, base) = self.list();
                if class == TREE {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_read(store);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(heads), Ghost(p));
                    let untreed = self.untree(store, labels, key);
                    return untreed;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_heads(store, labels, heads);
                    lemma_ranked(store, labels, self.node@, heads);
                    self.lemma_entries(store, heads);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                let p_at = extent::seek(store, base, len, extent::rank(key));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(rank_of(heads[p].spec_key()) == rank_of(key));
                    if (p_at as int) < p {
                        assert(rank_of(heads[p_at as int].spec_key()) < rank_of(heads[p].spec_key()));
                    }
                    assert(p_at as int == p);
                    assert(STRIDE * p_at <= STRIDE * len) by (nonlinear_arith)
                        requires p_at <= len;
                }
                if len > 2 {
                    let at = base + u64::from(p_at) * STRIDE;
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(heads), Ghost(p));
                    self.close_list(store, labels, (len, class, base), (at, len - 1 - p_at));
                    return true;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads), Ghost(p));
                self.unlist(store, labels, (len, class, base), p_at)
            }
            _ => false,
        }
    }

    /// Moves the head left of the node's list of `list.0` heads, of class `list.1` at `list.2`,
    /// but for head `p`, into the record, and gives the list's extent back.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(p): Ghost<int>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == LIST,
            !is_tree(self.bytes@),
            list.0 as int == len_of(self.bytes@),
            list.1 == self.bytes@[2],
            list.2 as int == base_of(self.bytes@),
            heads.len() <= 2,
            p == gone as int,
            0 <= p < heads.len(),
            self.lists_owned(old(store)),
            heads.len() == len_of(self.bytes@),
            forall|i: int| 0 <= i < heads.len()
                ==> #[trigger] places(old(store), self.node_of())[i] == entry_at(base_of(self.bytes@), i),
        ensures
            r ==> unmade(final(store), old(store), labels, self.node_of(), heads, p),
            !r ==> *final(store) == *old(store),
    ))]
    fn unlist<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        list: (u8, u8, u64),
        gone: u8,
    ) -> bool {
        let Some(extent) = Class::of(list.1) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            let ghost rb = before.record_bytes(node);
            assert(window(self.bytes@, 8, 8) =~= window(rb, 8, 8));
            assert(rb[0] == self.bytes@[0] && rb[2] == self.bytes@[2]);
            assert(base_of(rb) == list.2 && shape_of(rb) == LIST && !is_tree(rb));
            assert(list_ok(store, rb));
        }
        if list.0 == 2 {
            let Some(keep) = self.nth(store, u32::from(1 - gone)) else {
                return false;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let q = 1 - p;
                self.lemma_heads(store, labels, heads);
                assert(self.names(store, keep.place_of()));
                assert(entry_ok(store, labels, node, heads, q));
            }
            let width = labels.width(keep.key().label());
            let moved = keep.moved_to(Slot::Full, width);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads), Ghost(p));
            self.single(store, labels, moved);
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            self.empty(store, labels);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
            let ghost later = choose|later: Seq<Head>| #[trigger] unmade_as(&mid, &before, labels, node, heads, (p, later));
        }
        store.give(extent, list.2);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_unlisted(store, &mid, &before, labels, node, heads, (p, later));
        }
        true
    }

    /// Closes the gap of head `p` at `gap.0` in the node's list of `list.0` heads, of class
    /// `list.1` at `list.2`, moving the `gap.1` heads after it one entry back.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>, Ghost(p): Ghost<int>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == LIST,
            !is_tree(self.bytes@),
            list.0 as int == len_of(self.bytes@),
            list.1 == self.bytes@[2],
            list.2 as int == base_of(self.bytes@),
            0 <= p < heads.len(),
            heads.len() > 2,
            gap.0 == list.2 + STRIDE * p,
            gap.1 == heads.len() - 1 - p,
        ensures
            unmade(final(store), old(store), labels, self.node_of(), heads, p),
    ))]
    fn close_list<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        list: (u8, u8, u64),
        gap: (u64, u8),
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            let ghost rb = before.record_bytes(node);
            let ghost base = list.2 as int;
            let ghost n = heads.len() as int;
            assert(window(self.bytes@, 8, 8) =~= window(rb, 8, 8));
            assert(rb[0] == self.bytes@[0] && rb[2] == self.bytes@[2]);
            assert(base_of(rb) == base && shape_of(rb) == LIST && !is_tree(rb));
            lemma_ranked(store, labels, node, heads);
            self.lemma_heads(store, labels, heads);
            self.lemma_entries(store, heads);
            assert(list_ok(store, rb));
            assert(STRIDE * gap.1 + STRIDE + STRIDE * p == STRIDE * n) by (nonlinear_arith)
                requires gap.1 == n - 1 - p;
            assert forall|a: int| gap.0 <= a < gap.0 + STRIDE * gap.1 + STRIDE implies #[trigger] store.owned().dom().contains(a as nat) by {
                assert(STRIDE * n <= size_of(rb[2] as int));
            }
        }
        extent::close(store, gap.0, gap.1);
        let mut bytes = self.bytes;
        extent::count_out(&mut bytes, list.0 - 1 - gap.1, list.0 - 1);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost closed = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = store.record_bytes(node);
            assert(after.subrange(0, 25) =~= bytes@);
            assert(after[0] == rb[0] && after[2] == rb[2] && after[1] == list.0 - 1);
            assert(window(after, 8, 8) =~= window(rb, 8, 8));
            assert(shape_of(after) == LIST);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int)) by {
                assert forall|k: int| RECORD <= k < NODE_RECORD implies after[k] == rb[k] by {
                    if k < 25 {
                        assert(bytes@[k] == self.bytes@[k]);
                    }
                }
            }
            lemma_entries_moved(store.owned(), before.owned(), gap.0 as int, gap.0 + STRIDE, gap.1 as int);
            assert forall|i: int| 0 <= i < p implies bytes_at(&before, node, places(&before, node)[i])
                == #[trigger] bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
                assert(places(&before, node)[i] == entry_at(base, i));
                assert(STRIDE * i + STRIDE <= STRIDE * p) by (nonlinear_arith)
                    requires i < p;
                assert(before.owned().contains_key((base + STRIDE * i) as nat));
                lemma_kept(store.owned(), before.owned(), (base + STRIDE * i) as nat, FULL as nat);
            }
            assert forall|i: int| p <= i < n - 1 implies bytes_at(&before, node, places(&before, node)[i + 1])
                == #[trigger] bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
                assert(places(&before, node)[i + 1] == entry_at(base, i + 1));
                assert(gap.0 + STRIDE * (i - p) == base + STRIDE * i) by (nonlinear_arith)
                    requires gap.0 == base + STRIDE * p;
                assert(gap.0 + STRIDE + STRIDE * (i - p) == base + STRIDE * (i + 1)) by (nonlinear_arith)
                    requires gap.0 == base + STRIDE * p;
            }
            lemma_removed(store, &before, labels, node, heads, p);
            assert(kept_apart(store.owned(), before.owned(), rb)) by {
                assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(before.owned(), rb, a as int)
                    implies store.owned().contains_key(a) && store.owned()[a] == before.owned()[a] by {
                    assert(STRIDE * n <= size_of(rb[2] as int));
                    assert(gap.0 + STRIDE * gap.1 <= base + STRIDE * n);
                    assert(!(gap.0 <= a < gap.0 + STRIDE * gap.1));
                    assert(closed.owned()[a] == before.owned()[a]);
                    assert(closed.owned().dom().contains(a));
                }
            }
            assert(fresh_list(store.owned(), after, before.owned(), rb));
            assert(unmade_as(store, &before, labels, node, heads, (p, heads.remove(p))));
        }
        let closed = Record {
            at: self.at,
            bytes,
            #[cfg(verus_keep_ghost)]
            node: self.node,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            let ghost later = heads.remove(p);
            let ghost r1 = s1.record_bytes(node);
            assert(closed.read_from(store));
            assert(closed.bytes@[2] == r1[2] && closed.bytes@[1] == r1[1]);
            assert(window(closed.bytes@, 8, 8) =~= window(r1, 8, 8));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(later));
        closed.lessen(store, labels, (list.0 - 1, list.1, list.2));
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_unmade_then(store, &s1, &before, labels, node, heads, (p, later));
        }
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
            assert(places(store, node) =~= Seq::<crate::bucket::Place>::empty());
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
