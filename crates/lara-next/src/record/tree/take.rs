//! Taking a head out of a tree: out of its leaf when the leaf holds more, closing the gap.

use super::super::extent::{self, close, rank_at};
#[cfg(verus_keep_ghost)]
use super::taken::{lemma_take_in, taken_at};
use super::{Entry, Tree, leaf, put_leaf};
#[cfg(verus_keep_ghost)]
use super::{
    dir_bytes, grew_tree, holds, is_entry, leaf_base, leaf_count, leaf_heads, leaf_rank, leaf_word,
    lemma_dir_kept, lemma_grew_in_place, lemma_in_page, lemma_leaf_base, lemma_ordered_leaf,
    lemma_page_number, lemma_pages_apart, lemma_start, lemma_where, start,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::{FULL, Head, Slot};
use crate::record::STRIDE;
#[cfg(verus_keep_ghost)]
use crate::record::{MOST, entries, lemma_entries_moved, lemma_rank_at, rank_of};
use crate::store::Store;
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, bytes_of};
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Takes the head whose key ranks `rank` out of the tree at `dir` of `leaves` leaves, when its
/// leaf holds another; leaves the tree as it was, and says so, when the leaf holds it alone.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(p): Ghost<int>
    requires
        old(store).wf(),
        holds(old(store), dir as int, leaves as int, heads),
        0 <= p < heads.len(),
        rank_of(heads[p].spec_key()) == rank,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        final(store).owned().dom() == old(store).owned().dom(),
        grew_tree(final(store), old(store), dir as int, leaves as int, leaves as int),
        r ==> holds(final(store), dir as int, leaves as int, heads.remove(p)),
        !r ==> *final(store) == *old(store),
))]
pub(in crate::record) fn take<M: Memory>(
    store: &mut Store<M>,
    dir: u64,
    leaves: u16,
    rank: u32,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let k = super::leaf_for(store, dir, leaves, rank);
    let found = leaf(store, dir, k);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost d = dir_bytes(store.owned(), dir as int);
        let ghost f = start(d, k as int);
        let ghost hs = leaf_heads(d, heads, k as int);
        lemma_where(store, dir as int, leaves as int, heads, k as int, rank as int);
        lemma_start(d, k as int, leaves as int);
        lemma_leaf_base(d, k as int);
        assert(entries(store, leaf_base(d, k as int), hs));
        lemma_ordered_leaf(heads, f, found.count as int);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(hs));
    let i = extent::seek(store, found.base, found.count, rank);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(f <= p < f + found.count) by {
            if p < f {
                assert(rank_of(heads[p].spec_key()) < rank);
            } else if p >= f + found.count {
                assert(rank_of(heads[p].spec_key()) > rank);
            }
        }
        assert(heads[p] == hs[p - f]);
        if (i as int) < p - f {
            assert(rank_of(hs[i as int].spec_key()) >= rank);
            assert(rank_of(hs[i as int].spec_key()) < rank_of(hs[p - f].spec_key()));
        }
        if (i as int) > p - f {
            assert(rank_of(hs[p - f].spec_key()) < rank);
        }
        assert(p == f + i);
    }
    if found.count < 2 {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    take_in(store, Tree { dir, leaves }, Entry { k, leaf: found }, i);
    true
}

/// Takes head `i` out of leaf `at` of `tree`, which holds another, closing its gap.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        holds(old(store), tree.dir as int, tree.leaves as int, heads),
        at.k < tree.leaves,
        is_entry(at.leaf, dir_bytes(old(store).owned(), tree.dir as int), at.k as int),
        2 <= at.leaf.count,
        i < at.leaf.count,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        final(store).owned().dom() == old(store).owned().dom(),
        grew_tree(final(store), old(store), tree.dir as int, tree.leaves as int, tree.leaves as int),
        holds(final(store), tree.dir as int, tree.leaves as int,
            heads.remove(start(dir_bytes(old(store).owned(), tree.dir as int), at.k as int) + i)),
))]
fn take_in<M: Memory>(store: &mut Store<M>, tree: Tree, at: Entry, i: u8) {
    let dir = tree.dir;
    let k = at.k;
    let leaf = at.leaf;
    let after = leaf.count - 1 - i;
    let gap = leaf.base + u64::from(i) * STRIDE;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost leaves = tree.leaves;
        let ghost s0 = *store;
        let ghost d0 = dir_bytes(s0.owned(), dir as int);
        let ghost f = start(d0, k as int);
        lemma_leaf_base(d0, k as int);
        lemma_start(d0, k as int, leaves as int);
        lemma_start(d0, k as int + 1, leaves as int);
        lemma_in_page(MOST as int);
        assert(leaf.count <= MOST);
        assert(STRIDE * after + STRIDE + STRIDE * i == STRIDE * leaf.count) by (nonlinear_arith)
            requires after == leaf.count - 1 - i;
        lemma_in_page(leaf.count as int);
        assert forall|a: nat| leaf.base <= a < leaf.base + PAGE implies #[trigger] s0.owned().dom().contains(a) by {}
    }
    close(store, gap, after);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
        lemma_pages_apart(leaf.base as int, dir as int);
        lemma_dir_kept(s1.owned(), s0.owned(), dir as int);
        lemma_entries_moved(s1.owned(), s0.owned(), gap as int, gap + STRIDE, after as int);
        assert(taken_at(s1.owned(), s0.owned(), leaf.base as int, leaf.count as int, i as int)) by {
            assert forall|j: int| 0 <= j < i implies #[trigger] bytes_of(s1.owned(), (leaf.base + STRIDE * j) as nat, FULL as nat)
                == bytes_of(s0.owned(), (leaf.base + STRIDE * j) as nat, FULL as nat) by {
                assert(STRIDE * j + STRIDE <= STRIDE * i) by (nonlinear_arith)
                    requires j < i;
                crate::record::lemma_kept(s1.owned(), s0.owned(), (leaf.base + STRIDE * j) as nat, FULL as nat);
            }
            assert forall|j: int| i <= j < leaf.count - 1 implies #[trigger] bytes_of(s1.owned(), (leaf.base + STRIDE * j) as nat, FULL as nat)
                == bytes_of(s0.owned(), (leaf.base + STRIDE * (j + 1)) as nat, FULL as nat) by {
                assert(gap + STRIDE * (j - i) == leaf.base + STRIDE * j) by (nonlinear_arith)
                    requires gap == leaf.base + STRIDE * i;
                assert(gap + STRIDE + STRIDE * (j - i) == leaf.base + STRIDE * (j + 1)) by (nonlinear_arith)
                    requires gap == leaf.base + STRIDE * i;
            }
        }
    }
    let mut shrunk = leaf;
    shrunk.count -= 1;
    if i == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let hs = leaf_heads(d0, heads, k as int);
            assert(entries(&s0, leaf.base as int, hs));
            assert(hs[1] == heads[f + 1]);
            assert(bytes_of(s1.owned(), (leaf.base + STRIDE * 0) as nat, FULL as nat)
                == bytes_of(s0.owned(), (leaf.base + STRIDE * (0 + 1)) as nat, FULL as nat));
            assert(hs[1].fits(Slot::Full));
            assert(hs[1].written(Slot::Full, bytes_of(s0.owned(), (leaf.base + STRIDE * 1) as nat, FULL as nat)));
            lemma_rank_at(heads[f + 1], s1.owned(), leaf.base as nat);
            assert forall|a: nat| leaf.base <= a < leaf.base + 3 implies #[trigger] s1.owned().dom().contains(a) by {}
        }
        shrunk.rank = rank_at(store, leaf.base);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_page_number(leaf.base as int);
        assert(shrunk.rank < 0x100_0000) by {
            if i != 0 {
                let w = leaf_word(d0, k as int);
                assert(w & 0xFF_FFFF < 0x100_0000) by (bit_vector);
            } else {
                assert(rank_of(heads[f + 1].spec_key()) < 0x100_0000);
            }
        }
    }
    put_leaf(store, dir, k, shrunk);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: nat| s1.owned().contains_key(a) && !(dir <= a < dir + PAGE)
            implies #[trigger] store.owned()[a] == s1.owned()[a] by {}
        lemma_take_in(&s0, &s1, store, (dir as int, leaves as int, k as int), heads, i as int);
        lemma_grew_in_place(store, &s0, (dir as int, leaves as int, k as int));
    }
}
