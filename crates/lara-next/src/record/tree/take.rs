//! Taking a head out of a tree: out of its leaf when the leaf holds more, closing the gap.

use super::super::extent::{close, rank_at};
#[cfg(verus_keep_ghost)]
use super::merged::{lemma_merged, merged_dir};
#[cfg(verus_keep_ghost)]
use super::taken::{lemma_drop_leaf, lemma_shrank_trans, lemma_take_in, shrank_tree, taken_at};
use super::{ENTRY, Entry, Leaf, Tree, leaf, put_leaf};
#[cfg(verus_keep_ghost)]
use super::{
    LEAVES, dir_bytes, holds, in_leaves, in_tree, is_entry, leaf_base, leaf_count, leaf_heads,
    leaf_rank, leaf_word, lemma_dir_kept, lemma_grew_in_place, lemma_in_page, lemma_leaf_base,
    lemma_page_number, lemma_pages_apart, lemma_start, same_leaf, start, wrote_within,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::{FULL, Head, Slot};
use crate::record::{MOST, STRIDE};
#[cfg(verus_keep_ghost)]
use crate::record::{entries, lemma_entries_moved, lemma_rank_at, rank_of};
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, bytes_of, lemma_inside};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Takes the head whose key ranks `rank` out of the tree at `dir` of `leaves` leaves, and returns
/// how many leaves the tree has now: one fewer when the head's leaf held it alone. Leaves the tree
/// as it was when the head is its only one.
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
        final(store).spare() >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        r matches Some(n) ==> {
            &&& n == leaves || n + 1 == leaves
            &&& holds(final(store), dir as int, n as int, heads.remove(p))
            &&& shrank_tree(final(store), old(store), dir as int, leaves as int, n as int)
        },
        r is None ==> *final(store) == *old(store),
))]
pub(in crate::record) fn take<M: Memory>(
    store: &mut Store<M>,
    dir: u64,
    leaves: u16,
    rank: u32,
) -> Option<u16> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let (at, i) = super::locate(store, dir, leaves, rank);
    let found = at.leaf;
    #[cfg(verus_keep_ghost)]
    proof! {
        let f = start(dir_bytes(store.owned(), dir as int), at.k as int);
        lemma_start(dir_bytes(store.owned(), dir as int), at.k as int, leaves as int);
        assert(crate::record::ordered(heads));
        if f + i < p < f + found.count {
            assert(rank_of(heads[f + i].spec_key()) < rank_of(heads[p].spec_key()));
        }
        assert(p == f + i);
    }
    let tree = Tree { dir, leaves };
    if found.count >= 2 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        take_in(store, tree, at, i);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads.remove(p)));
        let n = pair_up(store, tree, at.k);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_shrank_trans(store, &s1, old(store), dir as int, (leaves as int, leaves as int, n as int));
        }
        return Some(n);
    }
    if leaves < 2 {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    drop_leaf(store, tree, at);
    Some(leaves - 1)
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
        shrank_tree(final(store), old(store), tree.dir as int, tree.leaves as int, tree.leaves as int),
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
        assert forall|a: int| #[trigger] in_tree(store.owned(), dir as int, leaves as int, a)
            implies in_tree(s0.owned(), dir as int, leaves as int, a) by {
            if !(dir <= a < dir + PAGE) {
                assert(in_leaves(dir_bytes(store.owned(), dir as int), leaves as int, a));
            }
        }
    }
}

/// Drops leaf `at` of `tree`, which holds one head: closes its directory entry over and gives its
/// page back.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        holds(old(store), tree.dir as int, tree.leaves as int, heads),
        2 <= tree.leaves,
        at.k < tree.leaves,
        is_entry(at.leaf, dir_bytes(old(store).owned(), tree.dir as int), at.k as int),
        at.leaf.count == 1,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        shrank_tree(final(store), old(store), tree.dir as int, tree.leaves as int, tree.leaves - 1),
        holds(final(store), tree.dir as int, tree.leaves - 1,
            heads.remove(start(dir_bytes(old(store).owned(), tree.dir as int), at.k as int))),
))]
fn drop_leaf<M: Memory>(store: &mut Store<M>, tree: Tree, at: Entry) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost d0 = dir_bytes(s0.owned(), tree.dir as int);
        lemma_leaf_base(d0, at.k as int);
        assert(1 <= leaf_count(d0, at.k as int));
    }
    close_entry(store, tree.dir, tree.leaves, at.k);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
        lemma_pages_apart(at.leaf.base as int, tree.dir as int);
        assert forall|a: nat| at.leaf.base <= a < at.leaf.base + PAGE implies #[trigger] s1.owned().dom().contains(a)
            && s1.owned()[a] == s0.owned()[a] by {
            assert(s0.owned().dom().contains(a));
        }
    }
    store.give(Class::page(), at.leaf.base);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_drop_leaf(&s0, &s1, store, (tree.dir as int, tree.leaves as int, at.k as int), heads);
    }
}

/// Moves the directory's entries after `at`, to `leaves`, one entry back, over it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(dir as int, PAGE as int),
        at < leaves <= LEAVES,
    ensures
        wrote_within(final(store), old(store), dir as int, dir + PAGE),
        forall|m: int| 0 <= m < at
            ==> #[trigger] same_leaf(dir_bytes(final(store).owned(), dir as int), m, dir_bytes(old(store).owned(), dir as int), m),
        forall|m: int| at <= m < leaves - 1
            ==> #[trigger] same_leaf(dir_bytes(final(store).owned(), dir as int), m, dir_bytes(old(store).owned(), dir as int), m + 1),
))]
fn close_entry<M: Memory>(store: &mut Store<M>, dir: u64, leaves: u16, at: u16) {
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(dir as int, PAGE as int);
    }
    let mut bytes = [0; 4096];
    let Some(moved) = bytes.get_mut(..usize::from(leaves - 1 - at) * 8) else {
        return;
    };
    let to = dir + u64::from(at) * ENTRY;
    store.read(to + ENTRY, moved);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
        let ghost d0 = dir_bytes(before, dir as int);
    }
    store.write(to, moved);
    #[cfg(verus_keep_ghost)]
    proof! {
        let d1 = dir_bytes(store.owned(), dir as int);
        assert forall|m: int| 0 <= m < at implies #[trigger] same_leaf(d1, m, d0, m) by {
            assert(window(d1, 8 * m, 4) =~= window(d0, 8 * m, 4));
            assert(window(d1, 8 * m + 4, 4) =~= window(d0, 8 * m + 4, 4));
        }
        assert forall|m: int| at <= m < leaves - 1 implies #[trigger] same_leaf(d1, m, d0, m + 1) by {
            assert(window(d1, 8 * m, 4) =~= window(d0, 8 * (m + 1), 4));
            assert(window(d1, 8 * m + 4, 4) =~= window(d0, 8 * (m + 1) + 4, 4));
        }
    }
}

/// Merges leaf `k` of `tree`, once it holds a quarter of a leaf or less, with the next leaf or
/// else the one before, when the two fit in half a leaf; returns how many leaves the tree has
/// then.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        holds(old(store), tree.dir as int, tree.leaves as int, heads),
        k < tree.leaves,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        r == tree.leaves || r + 1 == tree.leaves,
        holds(final(store), tree.dir as int, r as int, heads),
        shrank_tree(final(store), old(store), tree.dir as int, tree.leaves as int, r as int),
))]
fn pair_up<M: Memory>(store: &mut Store<M>, tree: Tree, k: u16) -> u16 {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let paired = partner(store, tree, k);
    let Some((left, right)) = paired else {
        return tree.leaves;
    };
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let merged = merge(store, tree, left, right);
    if merged { tree.leaves - 1 } else { tree.leaves }
}

/// The two neighbouring leaves of `tree` to merge for leaf `k`, if any: `k` and the next one or
/// else the one before and `k`, once `k` holds a quarter of a leaf or less and the two fit in
/// half a leaf.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        holds(store, tree.dir as int, tree.leaves as int, heads),
        k < tree.leaves,
    ensures
        r matches Some((left, right)) ==> left.k + 1 < tree.leaves
            && is_entry(left.leaf, dir_bytes(store.owned(), tree.dir as int), left.k as int)
            && is_entry(right, dir_bytes(store.owned(), tree.dir as int), left.k + 1)
            && left.leaf.count + right.count <= MOST,
))]
fn partner<M: Memory>(store: &Store<M>, tree: Tree, k: u16) -> Option<(Entry, Leaf)> {
    let (dir, leaves) = (tree.dir, tree.leaves);
    let here = leaf(store, dir, k);
    if leaves < 2 || here.count > MOST / 4 {
        return None;
    }
    let half = u16::from(MOST / 2);
    if k + 1 < leaves {
        let right = leaf(store, dir, k + 1);
        if u16::from(here.count) + u16::from(right.count) <= half {
            return Some((Entry { k, leaf: here }, right));
        }
    }
    if k == 0 {
        return None;
    }
    let left = leaf(store, dir, k - 1);
    if u16::from(left.count) + u16::from(here.count) <= half {
        Some((
            Entry {
                k: k - 1,
                leaf: left,
            },
            here,
        ))
    } else {
        None
    }
}

/// Copies the heads of leaf `right`, the one after `left` in `tree`, onto the end of `left`, and
/// drops `right`; returns whether it did.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        holds(old(store), tree.dir as int, tree.leaves as int, heads),
        left.k + 1 < tree.leaves,
        is_entry(left.leaf, dir_bytes(old(store).owned(), tree.dir as int), left.k as int),
        is_entry(right, dir_bytes(old(store).owned(), tree.dir as int), left.k + 1),
        left.leaf.count + right.count <= MOST,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        r ==> holds(final(store), tree.dir as int, tree.leaves - 1, heads)
            && shrank_tree(final(store), old(store), tree.dir as int, tree.leaves as int, tree.leaves - 1),
        !r ==> *final(store) == *old(store),
))]
fn merge<M: Memory>(store: &mut Store<M>, tree: Tree, left: Entry, right: Leaf) -> bool {
    let (dir, leaves, k) = (tree.dir, tree.leaves, left.k);
    let mut bytes = [0; 4096];
    let Some(used) = bytes.get_mut(..usize::from(right.count) * 24) else {
        return false;
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost d0 = dir_bytes(s0.owned(), dir as int);
        let ghost (cl, cr) = (left.leaf.count as int, right.count as int);
        lemma_leaf_base(d0, k as int);
        lemma_leaf_base(d0, k + 1);
        lemma_in_page(MOST as int);
        lemma_in_page(cl + cr);
        assert(1 <= cl && 1 <= cr);
        assert(crate::store::owned(s0.owned(), right.base as int, PAGE as int));
        assert(crate::store::owned(s0.owned(), left.leaf.base as int, PAGE as int));
        assert(right.base != left.leaf.base);
        lemma_pages_apart(right.base as int, left.leaf.base as int);
        lemma_pages_apart(left.leaf.base as int, dir as int);
        assert(STRIDE * cl + STRIDE * cr == STRIDE * (cl + cr)) by (nonlinear_arith);
        assert forall|a: nat| right.base <= a < right.base + PAGE implies #[trigger] s0.owned().dom().contains(a) by {}
        assert forall|a: nat| left.leaf.base <= a < left.leaf.base + PAGE implies #[trigger] s0.owned().dom().contains(a) by {}
    }
    store.read(right.base, used);
    let to = left.leaf.base + u64::from(left.leaf.count) * STRIDE;
    store.write(to, used);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
        let ghost n = STRIDE * cr;
        lemma_inside(s0.owned(), to as int, used@, 0, n);
        assert(used@.subrange(0, n) =~= used@);
        lemma_entries_moved(s1.owned(), s0.owned(), to as int, right.base as int, cr);
        assert forall|j: int| 0 <= j < cr implies #[trigger] bytes_of(s1.owned(), (left.leaf.base + STRIDE * (cl + j)) as nat, FULL as nat)
            == bytes_of(s0.owned(), (right.base + STRIDE * j) as nat, FULL as nat) by {
            assert(left.leaf.base + STRIDE * (cl + j) == to + STRIDE * j) by (nonlinear_arith)
                requires to == left.leaf.base + STRIDE * cl;
        }
        assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a] by {
            assert(crate::store::owned(s0.owned(), dir as int, PAGE as int));
            assert(s0.owned().dom().contains(a));
        }
        lemma_dir_kept(s1.owned(), s0.owned(), dir as int);
        lemma_page_number(left.leaf.base as int);
        let ghost w = leaf_word(d0, k as int);
        assert(w & 0xFF_FFFF < 0x100_0000) by (bit_vector);
    }
    put_leaf(
        store,
        dir,
        k,
        Leaf {
            rank: left.leaf.rank,
            count: left.leaf.count + right.count,
            base: left.leaf.base,
        },
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s2 = *store;
        let ghost d2 = dir_bytes(s2.owned(), dir as int);
    }
    close_entry(store, dir, leaves, k + 1);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s3 = *store;
        let ghost d3 = dir_bytes(s3.owned(), dir as int);
        assert(merged_dir(d3, d0, k as int, leaves as int, (cl, cr))) by {
            assert forall|m: int| 0 <= m < k implies #[trigger] same_leaf(d3, m, d0, m) by {
                assert(same_leaf(d3, m, d2, m));
                assert(same_leaf(d2, m, d0, m));
            }
            assert(same_leaf(d3, k as int, d2, k as int));
            assert forall|m: int| k < m < leaves - 1 implies #[trigger] same_leaf(d3, m, d0, m + 1) by {
                assert(same_leaf(d3, m, d2, m + 1));
                assert(same_leaf(d2, m + 1, d0, m + 1));
            }
        }
        assert forall|a: nat| s1.owned().contains_key(a) && !(dir <= a < dir + PAGE) implies #[trigger] s3.owned()[a] == s1.owned()[a] by {}
    }
    store.give(Class::page(), right.base);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_merged(&s0, &s1, &s3, store, (dir as int, leaves as int, k as int), heads);
    }
    true
}
