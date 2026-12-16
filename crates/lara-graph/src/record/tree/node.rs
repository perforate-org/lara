//! What a node's record that names a tree says of its heads: where they are, that the tree holds
//! them, and that the node is tidy once one more is put in.

use super::grow::lemma_in_page;
use super::model::{
    dir_bytes, holds, in_leaves, in_tree, leaf_base, leaf_count, leaf_heads, lemma_holds_at,
    lemma_leaf_base, lemma_pages_apart, lemma_start, lemma_tree_at, lemma_tree_entry, start,
    tree_places,
};
use crate::bucket::{FULL, Head, Held, Place, Slot, in_place};
use crate::labels::Labels;
use crate::record::{
    LIST, MOST, STRIDE, base_of, blank, bytes_at, contents, dir_of, entries, entry_at, entry_ok,
    in_list, is_tree, leaves_of, lemma_split, list_ok, moves, ordered, places, rank_of, ranked,
    ranks_named, shape_of, splits, tidy, total_of, width_for,
};
use crate::store::NODE_RECORD;
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of};
use vstd::prelude::*;

verus! {

broadcast use crate::bucket::lemma_fitted;

/// The tree a node's record names holds the node's heads, written at its places in rising order.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_holds_of<M: Memory>(store: &Store<M>, node: int, heads: Seq<Head>)
    requires
        ranked(store, node, heads),
        is_tree(store.record_bytes(node)),
        list_ok(store, store.record_bytes(node)),
    ensures
        holds(store, base_of(store.record_bytes(node)), leaves_of(store.record_bytes(node)), heads),
{
    let rb = store.record_bytes(node);
    let dir = base_of(rb);
    let n = leaves_of(rb);
    let d = dir_bytes(store.owned(), dir);
    lemma_start(d, 0, n);
    assert forall|k: int| 0 <= k < n implies #[trigger] entries(store, leaf_base(d, k), leaf_heads(d, heads, k)) by {
        let hs = leaf_heads(d, heads, k);
        lemma_leaf_base(d, k);
        lemma_start(d, k, n);
        lemma_start(d, k + 1, n);
        assert(leaf_count(d, k) <= MOST);
        lemma_in_page(leaf_count(d, k));
        assert(hs.len() == leaf_count(d, k));
        assert(leaf_base(d, k) + STRIDE * hs.len() <= u64::MAX);
        assert forall|j: int| 0 <= j < hs.len() implies {
            &&& store.owns(leaf_base(d, k) + STRIDE * j, FULL as int)
            &&& #[trigger] hs[j].fits(Slot::Full)
            &&& hs[j].written(Slot::Full, bytes_of(store.owned(), (leaf_base(d, k) + STRIDE * j) as nat, FULL as nat))
        } by {
            lemma_in_page(j);
            lemma_tree_entry(d, n, k, j);
            let g = start(d, k) + j;
            assert(hs[j] == heads[g]);
            assert(places(store, node) == tree_places(d, n));
            assert(places(store, node)[g] == entry_at(leaf_base(d, k), j));
            assert(0 <= g < heads.len());
            assert(heads[g].fits(places(store, node)[g].slot_of()));
            assert(places(store, node)[g].slot_of() == Slot::Full);
            assert(heads[g].fits(Slot::Full));
            assert(heads[g].written(Slot::Full, bytes_at(store, node, places(store, node)[g])));
            assert forall|a: nat| leaf_base(d, k) + STRIDE * j <= a < leaf_base(d, k) + STRIDE * j + FULL
                implies #[trigger] store.owned().dom().contains(a) by {}
        }
        assert(entries(store, leaf_base(d, k), hs));
    }
}

/// Where a node's tree's head `i` is: an entry of one of its leaves, of bytes the graph owns,
/// apart from any other head's.
pub(crate) proof fn lemma_tree_place<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int)
    requires
        tidy(store, labels, node, heads),
        is_tree(store.record_bytes(node)),
        0 <= i < heads.len(),
    ensures
        places(store, node)[i] is Listed,
        forall|x: int| #[trigger] in_place(places(store, node)[i], x)
            ==> in_list(store.owned(), store.record_bytes(node), x) && store.owned().contains_key(x as nat),
        forall|j: int, x: int| 0 <= j < heads.len() && j != i
            ==> !(in_place(places(store, node)[i], x) && #[trigger] in_place(places(store, node)[j], x)),
        forall|x: int| #[trigger] in_place(places(store, node)[i], x)
            ==> !(base_of(store.record_bytes(node)) <= x < base_of(store.record_bytes(node)) + PAGE),
{
    let rb = store.record_bytes(node);
    let dir = base_of(rb);
    let n = leaves_of(rb);
    let d = dir_bytes(store.owned(), dir);
    crate::record::lemma_ranked(store, labels, node, heads);
    lemma_holds_of(store, node, heads);
    let ki = lemma_holds_at(store, dir, n, heads, i);
    assert forall|x: int| #[trigger] in_place(places(store, node)[i], x)
        implies in_list(store.owned(), rb, x) && store.owned().contains_key(x as nat) by {
        assert(in_leaves(d, n, x));
        assert(store.owned().dom().contains(x as nat));
    }
    assert forall|x: int| #[trigger] in_place(places(store, node)[i], x) implies !(dir <= x < dir + PAGE) by {
        lemma_leaf_base(d, ki.0);
        lemma_in_page(ki.1);
        assert(leaf_count(d, ki.0) >= 1);
        lemma_pages_apart(leaf_base(d, ki.0), dir);
    }
    assert forall|j: int, x: int| 0 <= j < heads.len() && j != i
        implies !(in_place(places(store, node)[i], x) && #[trigger] in_place(places(store, node)[j], x)) by {
        let kj = lemma_holds_at(store, dir, n, heads, j);
        if ki.0 == kj.0 {
            assert(ki.1 != kj.1);
            assert(STRIDE * ki.1 + STRIDE <= STRIDE * kj.1 || STRIDE * kj.1 + STRIDE <= STRIDE * ki.1) by (nonlinear_arith)
                requires 0 <= ki.1, 0 <= kj.1, ki.1 != kj.1;
        } else {
            lemma_leaf_base(d, ki.0);
            lemma_leaf_base(d, kj.0);
            lemma_pages_apart(leaf_base(d, ki.0), leaf_base(d, kj.0));
        }
    }
}

/// A node whose record now names a tree holding its heads, moved to full slots as `full`, with an
/// empty one put at `p` among them is tidy, and holds what it held, and the new one's nothing.
pub(crate) proof fn lemma_tree_made<M: Memory>(before: &Store<M>, after: &Store<M>, labels: &Labels, node: int, heads: (Seq<Head>, Seq<Head>), fresh: Head, p: int)
    requires
        tidy(before, labels, node, heads.0),
        moves(before, labels, node, heads.0, heads.1, Slot::Full),
        blank(fresh),
        splits(heads.1, fresh.spec_key(), p),
        0 <= node < after.nodes(),
        after.record_bytes(node).len() == NODE_RECORD,
        after.spec_record_at(node) == before.spec_record_at(node),
        is_tree(after.record_bytes(node)),
        holds(after, base_of(after.record_bytes(node)), leaves_of(after.record_bytes(node)), heads.1.insert(p, fresh)),
        total_of(after.record_bytes(node)) == heads.0.len() + 1,
    ensures
        tidy(after, labels, node, heads.1.insert(p, fresh)),
        contents(after, labels, node, heads.1.insert(p, fresh))
            == contents(before, labels, node, heads.0).insert(p, Held::empty(fresh.spec_key())),
{
    let (was, full) = heads;
    let later = full.insert(p, fresh);
    let rb = after.record_bytes(node);
    let dir = base_of(rb);
    let n = leaves_of(rb);
    let d = dir_bytes(after.owned(), dir);
    let w = width_for(labels, fresh);
    fresh.lemma_blank(Slot::Full, w);
    assert(ordered(full)) by {
        assert forall|i: int, j: int| 0 <= i < j < full.len()
            implies #[trigger] rank_of(full[i].spec_key()) < #[trigger] rank_of(full[j].spec_key()) by {
            assert(full[i].spec_key() == was[i].spec_key() && full[j].spec_key() == was[j].spec_key());
            assert(rank_of(was[i].spec_key()) < rank_of(was[j].spec_key()));
        }
    }
    lemma_split(full, fresh, p);
    lemma_start(d, 0, n);
    assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(after, labels, node, later, i) by {
        let kj = lemma_holds_at(after, dir, n, later, i);
        if i != p {
            let o = if i < p { i } else { i - 1 };
            assert(later[i] == full[o]);
            assert(full[o].spec_key() == was[o].spec_key());
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < later.len()
        implies #[trigger] later[i].spec_key() != #[trigger] later[j].spec_key() by {
        assert(rank_of(later[i].spec_key()) < rank_of(later[j].spec_key()));
    }
    crate::record::lemma_tidy(after, labels, node, later);
    let cb = contents(before, labels, node, was);
    assert(contents(after, labels, node, later) =~= cb.insert(p, Held::empty(fresh.spec_key()))) by {
        cb.insert_ensures(p, Held::empty(fresh.spec_key()));
        assert forall|i: int| 0 <= i < later.len()
            implies #[trigger] contents(after, labels, node, later)[i] == cb.insert(p, Held::empty(fresh.spec_key()))[i] by {
            let kj = lemma_holds_at(after, dir, n, later, i);
            if i != p {
                let o = if i < p { i } else { i - 1 };
                assert(later[i] == full[o]);
                assert(full[o].spec_key() == was[o].spec_key());
                if i > p {
                    assert(cb.insert(p, Held::empty(fresh.spec_key()))[i] == cb[i - 1]);
                }
            }
        }
    }
}

/// The heads of a node whose record names a tree are in full slots already.
pub(crate) proof fn lemma_moves_self<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>)
    requires
        tidy(store, labels, node, heads),
        is_tree(store.record_bytes(node)),
    ensures
        moves(store, labels, node, heads, heads, Slot::Full),
{
    assert forall|i: int| 0 <= i < heads.len() implies #[trigger] heads[i].spec_key() == heads[i].spec_key()
        && heads[i].fits(Slot::Full) && heads[i].laid(Slot::Full, width_for(labels, heads[i]))
        && heads[i].held(Slot::Full, width_for(labels, heads[i])) == heads[i].held(places(store, node)[i].slot_of(), width_for(labels, heads[i])) by {
        assert(entry_ok(store, labels, node, heads, i));
        crate::record::lemma_listed_slot(store, labels, node, heads, i);
    }
}

/// A node whose record now names a tree holding its heads but for head `p` is tidy, and holds
/// what it held but for head `p`'s.
pub(crate) proof fn lemma_tree_unmade<M: Memory>(before: &Store<M>, after: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, p: int)
    requires
        tidy(before, labels, node, heads),
        is_tree(before.record_bytes(node)),
        0 <= p < heads.len(),
        0 <= node < after.nodes(),
        after.record_bytes(node).len() == NODE_RECORD,
        after.spec_record_at(node) == before.spec_record_at(node),
        is_tree(after.record_bytes(node)),
        holds(after, base_of(after.record_bytes(node)), leaves_of(after.record_bytes(node)), heads.remove(p)),
        total_of(after.record_bytes(node)) == heads.len() - 1,
    ensures
        tidy(after, labels, node, heads.remove(p)),
        contents(after, labels, node, heads.remove(p)) == contents(before, labels, node, heads).remove(p),
{
    let later = heads.remove(p);
    let rb = after.record_bytes(node);
    let dir = base_of(rb);
    let n = leaves_of(rb);
    let d = dir_bytes(after.owned(), dir);
    lemma_start(d, 0, n);
    assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(after, labels, node, later, i) by {
        let kj = lemma_holds_at(after, dir, n, later, i);
        let o = if i < p { i } else { i + 1 };
        assert(later[i] == heads[o]);
        assert(entry_ok(before, labels, node, heads, o));
        crate::record::lemma_listed_slot(before, labels, node, heads, o);
    }
    assert forall|i: int, j: int| 0 <= i < j < later.len()
        implies #[trigger] later[i].spec_key() != #[trigger] later[j].spec_key() by {
        assert(rank_of(later[i].spec_key()) < rank_of(later[j].spec_key()));
    }
    crate::record::lemma_tidy(after, labels, node, later);
    let was = contents(before, labels, node, heads);
    assert(contents(after, labels, node, later) =~= was.remove(p)) by {
        assert forall|i: int| 0 <= i < later.len()
            implies #[trigger] contents(after, labels, node, later)[i] == was.remove(p)[i] by {
            let kj = lemma_holds_at(after, dir, n, later, i);
            let o = if i < p { i } else { i + 1 };
            crate::record::lemma_listed_slot(before, labels, node, heads, o);
            assert(was.remove(p)[i] == was[o]);
        }
    }
}

} // verus!
