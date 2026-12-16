//! Why a tree still holds its heads after one more is put in a leaf, after a full leaf is split
//! in two, and after a leaf of one head is added.

use super::LEAVES;
use super::model::{
    dir_bytes, dir_ok, grew_tree, holds, in_leaves, in_tree, leaf_base, leaf_count, leaf_heads,
    leaf_rank, leaves_ok, lemma_entries_kept, lemma_leaf_base, lemma_pages_apart, lemma_start,
    lemma_start_plus, lemma_start_same, lemma_start_shifted, lemma_tree_entry, same_leaf, start,
    tree_places,
};
use crate::bucket::{FULL, Head, Place, Slot};
use crate::record::{
    MOST, STRIDE, entries, entry_at, lemma_kept, lemma_split, ordered, rank_of, splits,
};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of, owned};
use vstd::prelude::*;

verus! {

broadcast use crate::bucket::lemma_fitted;

/// The `len` entries of the list at `base`, in `after`, are those of `before` with `fresh` put at
/// entry `p`, and the bytes past the list as they were.
pub(crate) open spec fn put_at(after: Map<nat, u8>, before: Map<nat, u8>, base: int, len: int, p: int, fresh: Head) -> bool {
    &&& forall|i: int| 0 <= i < p ==> #[trigger] bytes_of(after, (base + STRIDE * i) as nat, FULL as nat)
        == bytes_of(before, (base + STRIDE * i) as nat, FULL as nat)
    &&& forall|i: int| p < i <= len ==> #[trigger] bytes_of(after, (base + STRIDE * i) as nat, FULL as nat)
        == bytes_of(before, (base + STRIDE * (i - 1)) as nat, FULL as nat)
    &&& fresh.written(Slot::Full, bytes_of(after, (base + STRIDE * p) as nat, FULL as nat))
    &&& forall|a: nat| before.contains_key(a) && !(base <= a < base + STRIDE * len + STRIDE)
        ==> #[trigger] after[a] == before[a]
}

/// A leaf's entries lie in its page.
pub(crate) proof fn lemma_in_page(c: int)
    requires
        0 <= c <= MOST,
    ensures
        STRIDE * c <= 4080,
        c < MOST ==> STRIDE * c + FULL <= PAGE,
{
    assert(STRIDE * c <= 4080) by (nonlinear_arith)
        requires 0 <= c <= 170;
    if c < MOST {
        assert(STRIDE * c <= 4056) by (nonlinear_arith)
            requires 0 <= c <= 169;
    }
}

/// Heads written from `base` on, within bounds, are entries there.
pub(super) proof fn lemma_entries_of<M: Memory>(store: &Store<M>, base: int, heads: Seq<Head>)
    requires
        base + STRIDE * heads.len() <= u64::MAX,
        forall|j: int| 0 <= j < heads.len() ==> {
            &&& store.owns(base + STRIDE * j, FULL as int)
            &&& #[trigger] heads[j].fits(Slot::Full)
            &&& heads[j].written(Slot::Full, bytes_of(store.owned(), (base + STRIDE * j) as nat, FULL as nat))
        },
    ensures
        entries(store, base, heads),
{
    assert forall|j: int| 0 <= j < heads.len() implies #[trigger] store.owns(base + STRIDE * j, FULL as int) by {
        assert(heads[j].fits(Slot::Full));
    }
}

/// Bytes of a page that is not `dir`'s, nor `base`'s, are not in either.
pub(super) proof fn lemma_other_page(m: int, base: int, dir: int)
    requires
        0 <= m,
        0 <= base,
        0 <= dir,
        m % PAGE as int == 0,
        base % PAGE as int == 0,
        dir % PAGE as int == 0,
        m != base,
        m != dir,
    ensures
        m + PAGE <= base || base + PAGE <= m,
        m + PAGE <= dir || dir + PAGE <= m,
{
    lemma_pages_apart(m, base);
    lemma_pages_apart(m, dir);
}

/// Leaf `m`'s heads, among `heads` with `fresh` put at `p`, are `shift` on from where they were:
/// none when the leaf ends by `p`, one when it starts from `p` on.
proof fn lemma_leaf_moved(d: Seq<u8>, heads: Seq<Head>, fresh: Head, p: int, m: int, shift: int)
    requires
        0 <= p <= heads.len(),
        0 <= start(d, m),
        start(d, m) + leaf_count(d, m) <= heads.len(),
        shift == 0 ==> start(d, m) + leaf_count(d, m) <= p,
        shift == 1 ==> p <= start(d, m),
        shift == 0 || shift == 1,
    ensures
        heads.insert(p, fresh).subrange(start(d, m) + shift, start(d, m) + shift + leaf_count(d, m))
            =~= leaf_heads(d, heads, m),
        leaf_count(d, m) > 0 ==> heads.insert(p, fresh)[start(d, m) + shift] == heads[start(d, m)],
{
    heads.insert_ensures(p, fresh);
    let later = heads.insert(p, fresh);
    let s = start(d, m);
    assert forall|x: int| 0 <= x < leaf_count(d, m)
        implies #[trigger] later.subrange(s + shift, s + shift + leaf_count(d, m))[x] == leaf_heads(d, heads, m)[x] by {
        if shift == 1 {
            assert(later[(s + x) + 1] == heads[s + x]);
        } else {
            assert(later[s + x] == heads[s + x]);
        }
    }
    if leaf_count(d, m) > 0 {
        if shift == 1 {
            assert(later[s + 1] == heads[s]);
        }
    }
}

/// Leaf `m` of a tree, apart from a leaf `k` and the directory that changed, holds the heads it
/// held, wherever they are among `later`.
pub(super) proof fn lemma_leaf_kept<M: Memory>(after: &Store<M>, before: &Store<M>, t: (int, int), heads: Seq<Head>, m: int, j: int, later: Seq<Head>, shift: int)
    requires
        holds(before, t.0, t.1, heads),
        0 <= m < t.1,
        0 <= j,
        leaf_base(dir_bytes(before.owned(), t.0), m) != leaf_base(dir_bytes(before.owned(), t.0), j) || m == j,
        forall|a: nat| leaf_base(dir_bytes(before.owned(), t.0), m) <= a < leaf_base(dir_bytes(before.owned(), t.0), m) + PAGE
            ==> #[trigger] after.owned().contains_key(a) && after.owned()[a] == before.owned()[a],
        later.subrange(start(dir_bytes(before.owned(), t.0), m) + shift,
            start(dir_bytes(before.owned(), t.0), m) + shift + leaf_count(dir_bytes(before.owned(), t.0), m))
            == leaf_heads(dir_bytes(before.owned(), t.0), heads, m),
    ensures
        entries(after, leaf_base(dir_bytes(before.owned(), t.0), m), leaf_heads(dir_bytes(before.owned(), t.0), heads, m)),
{
    let d = dir_bytes(before.owned(), t.0);
    let hs = leaf_heads(d, heads, m);
    assert(entries(before, leaf_base(d, m), hs));
    assert(leaf_count(d, m) <= MOST);
    lemma_start(d, m, t.1);
    lemma_start(d, m + 1, t.1);
    assert(hs.len() == leaf_count(d, m));
    lemma_in_page(leaf_count(d, m));
    lemma_entries_kept(after, before, leaf_base(d, m), hs);
}

/// After `fresh` was put at entry `i` of leaf `t.2` of the tree at `t.0` of `t.1` leaves (`s0` to
/// `s1`), and the leaf's entry counted it (`s1` to `s2`), the tree holds the heads with `fresh`
/// among them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_put_in<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, t: (int, int, int), heads: Seq<Head>, fresh: Head, i: int)
    requires
        holds(s0, t.0, t.1, heads),
        0 <= t.2 < t.1,
        leaf_count(dir_bytes(s0.owned(), t.0), t.2) < MOST,
        0 <= i <= leaf_count(dir_bytes(s0.owned(), t.0), t.2),
        splits(heads, fresh.spec_key(), start(dir_bytes(s0.owned(), t.0), t.2) + i),
        fresh.fits(Slot::Full),
        s1.owned().dom() == s0.owned().dom(),
        put_at(s1.owned(), s0.owned(), leaf_base(dir_bytes(s0.owned(), t.0), t.2),
            leaf_count(dir_bytes(s0.owned(), t.0), t.2), i, fresh),
        dir_bytes(s1.owned(), t.0) == dir_bytes(s0.owned(), t.0),
        s2.owned().dom() == s1.owned().dom(),
        forall|a: nat| s1.owned().contains_key(a) && !(t.0 <= a < t.0 + PAGE) ==> #[trigger] s2.owned()[a] == s1.owned()[a],
        leaf_count(dir_bytes(s2.owned(), t.0), t.2) == leaf_count(dir_bytes(s0.owned(), t.0), t.2) + 1,
        leaf_base(dir_bytes(s2.owned(), t.0), t.2) == leaf_base(dir_bytes(s0.owned(), t.0), t.2),
        leaf_rank(dir_bytes(s2.owned(), t.0), t.2)
            == if i == 0 { rank_of(fresh.spec_key()) } else { leaf_rank(dir_bytes(s0.owned(), t.0), t.2) },
        forall|m: int| 0 <= m < LEAVES && m != t.2
            ==> #[trigger] same_leaf(dir_bytes(s2.owned(), t.0), m, dir_bytes(s0.owned(), t.0), m),
    ensures
        holds(s2, t.0, t.1, heads.insert(start(dir_bytes(s0.owned(), t.0), t.2) + i, fresh)),
        tree_places(dir_bytes(s2.owned(), t.0), t.1)[start(dir_bytes(s0.owned(), t.0), t.2) + i]
            == entry_at(leaf_base(dir_bytes(s0.owned(), t.0), t.2), i),
        start(dir_bytes(s2.owned(), t.0), t.2) == start(dir_bytes(s0.owned(), t.0), t.2),
        forall|a: int| #[trigger] in_leaves(dir_bytes(s2.owned(), t.0), t.1, a)
            ==> in_leaves(dir_bytes(s0.owned(), t.0), t.1, a),
{
    let dir = t.0;
    let leaves = t.1;
    let k = t.2;
    let d0 = dir_bytes(s0.owned(), dir);
    let d2 = dir_bytes(s2.owned(), dir);
    let f = start(d0, k);
    let p = f + i;
    let c = leaf_count(d0, k);
    let base = leaf_base(d0, k);
    let later = heads.insert(p, fresh);
    lemma_split(heads, fresh, p);
    lemma_start(d0, k, leaves);
    lemma_start(d0, k + 1, leaves);
    lemma_leaf_base(d0, k);
    lemma_in_page(c + 1);
    assert forall|j: int| 0 <= j < k implies #[trigger] leaf_count(d2, j) == leaf_count(d0, j) by {
        assert(same_leaf(d2, j, d0, j));
    }
    lemma_start_same(d0, d2, k);
    assert forall|j: int| k + 1 <= j < leaves implies #[trigger] leaf_count(d2, j) == leaf_count(d0, j) by {
        assert(same_leaf(d2, j, d0, j));
    }
    lemma_start_plus(d0, d2, k + 1, 1, leaves);
    // The grown leaf.
    let hs = leaf_heads(d0, heads, k);
    let grown = later.subrange(f, f + c + 1);
    assert(leaf_count(d0, k) >= 1);
    assert(entries(s0, base, hs));
    assert forall|j: int| #![trigger grown[j]] 0 <= j < grown.len() implies {
        &&& s1.owns(base + STRIDE * j, FULL as int)
        &&& grown[j].fits(Slot::Full)
        &&& grown[j].written(Slot::Full, bytes_of(s1.owned(), (base + STRIDE * j) as nat, FULL as nat))
    } by {
        lemma_in_page(j);
        assert(s0.owns(base, PAGE as int));
        assert forall|a: nat| base + STRIDE * j <= a < base + STRIDE * j + FULL implies #[trigger] s1.owned().dom().contains(a) by {
            assert(s0.owned().dom().contains(a));
        }
        assert(grown[j] == later[f + j]);
        if j < i {
            assert(later[f + j] == heads[f + j]);
            assert(grown[j] == hs[j]);
            assert(hs[j].fits(Slot::Full));
            assert(bytes_of(s1.owned(), (base + STRIDE * j) as nat, FULL as nat)
                == bytes_of(s0.owned(), (base + STRIDE * j) as nat, FULL as nat));
        } else if j > i {
            assert(later[f + j] == heads[f + j - 1]);
            assert(grown[j] == hs[j - 1]);
            assert(hs[j - 1].fits(Slot::Full));
            assert(bytes_of(s1.owned(), (base + STRIDE * j) as nat, FULL as nat)
                == bytes_of(s0.owned(), (base + STRIDE * (j - 1)) as nat, FULL as nat));
        } else {
            assert(later[p] == fresh);
        }
    }
    assert(base + STRIDE * grown.len() <= u64::MAX);
    lemma_entries_of(s1, base, grown);
    assert(entries(s2, base, grown)) by {
        lemma_pages_apart(base, dir);
        assert forall|a: nat| base <= a < base + STRIDE * grown.len()
            implies #[trigger] s2.owned().contains_key(a) && s2.owned()[a] == s1.owned()[a] by {
            assert(s0.owned().dom().contains(a));
        }
        lemma_entries_kept(s2, s1, base, grown);
    }
    assert forall|m: int| 0 <= m < leaves implies #[trigger] entries(s2, leaf_base(d2, m), leaf_heads(d2, later, m)) by {
        if m == k {
            assert(leaf_heads(d2, later, m) =~= grown);
        } else {
            assert(same_leaf(d2, m, d0, m));
            lemma_leaf_base(d0, m);
            assert(leaf_count(d0, m) >= 1 && leaf_count(d0, k) >= 1);
            lemma_other_page(leaf_base(d0, m), base, dir);
            let shift = if m < k { 0 } else { 1 };
            if m < k {
                lemma_start_same(d0, d2, m);
                lemma_start(d0, m + 1, k);
            } else {
                lemma_start_plus(d0, d2, k + 1, 1, m);
                lemma_start(d0, k + 1, m);
            }
            lemma_start(d0, m, leaves);
            lemma_start(d0, m + 1, leaves);
            lemma_leaf_moved(d0, heads, fresh, p, m, shift);
            assert forall|a: nat| leaf_base(d0, m) <= a < leaf_base(d0, m) + PAGE
                implies #[trigger] s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a] by {
                assert(s0.owned().dom().contains(a));
            }
            lemma_leaf_kept(s2, s0, (dir, leaves), heads, m, k, later, shift);
            assert(leaf_heads(d2, later, m) =~= leaf_heads(d0, heads, m));
        }
    }
    assert forall|m: int| 0 <= m < leaves implies #[trigger] leaf_rank(d2, m) == rank_of(later[start(d2, m)].spec_key()) by {
        lemma_start(d0, m, leaves);
        lemma_start(d0, m + 1, leaves);
        assert(leaf_rank(d0, m) == rank_of(heads[start(d0, m)].spec_key()));
        if m < k {
            assert(same_leaf(d2, m, d0, m));
            lemma_start_same(d0, d2, m);
            lemma_start(d0, m + 1, k);
            lemma_leaf_moved(d0, heads, fresh, p, m, 0);
        } else if m > k {
            assert(same_leaf(d2, m, d0, m));
            lemma_start_plus(d0, d2, k + 1, 1, m);
            lemma_start(d0, k + 1, m);
            lemma_leaf_moved(d0, heads, fresh, p, m, 1);
        } else if i == 0 {
            assert(later[p] == fresh);
        } else {
            assert(later[f] == heads[f]);
        }
    }
    assert(leaves_ok(s2.owned(), dir, d2, leaves)) by {
        assert forall|m: int| 0 <= m < leaves implies {
            &&& 1 <= #[trigger] leaf_count(d2, m) <= MOST
            &&& leaf_base(d2, m) != dir
            &&& owned(s2.owned(), leaf_base(d2, m), PAGE as int)
        } by {
            if m != k {
                assert(same_leaf(d2, m, d0, m));
            }
        }
        assert forall|m: int, j: int| 0 <= m < j < leaves implies #[trigger] leaf_base(d2, m) != #[trigger] leaf_base(d2, j) by {
            if m != k {
                assert(same_leaf(d2, m, d0, m));
            }
            if j != k {
                assert(same_leaf(d2, j, d0, j));
            }
            assert(leaf_base(d0, m) != leaf_base(d0, j));
        }
    }
    assert(dir_ok(s2, dir, leaves));
    lemma_tree_entry(d2, leaves, k, i);
    assert forall|a: int| #[trigger] in_leaves(d2, leaves, a) implies in_leaves(d0, leaves, a) by {
        let j = choose|j: int| 0 <= j < leaves && #[trigger] leaf_base(d2, j) <= a < leaf_base(d2, j) + PAGE;
        if j != k {
            assert(same_leaf(d2, j, d0, j));
        }
        assert(leaf_base(d0, j) <= a < leaf_base(d0, j) + PAGE);
    }
}

/// The page at `page`, new to `after`, of bytes `before` did not own; `after` keeps the rest of
/// what `before` owned but for the directory at `dir`.
pub(crate) open spec fn grew_page<M: Memory>(after: &Store<M>, before: &Store<M>, dir: int, page: int) -> bool {
    &&& 0 <= page
    &&& page % PAGE as int == 0
    &&& forall|a: nat| page <= a < page + PAGE ==> !#[trigger] before.owned().contains_key(a) && after.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a)
    &&& forall|a: nat| before.owned().contains_key(a) && !(dir <= a < dir + PAGE)
        ==> #[trigger] after.owned()[a] == before.owned()[a]
}

/// The first `n` of the entries at `base` are entries there.
proof fn lemma_entries_prefix<M: Memory>(store: &Store<M>, base: int, hs: Seq<Head>, n: int)
    requires
        0 <= base,
        entries(store, base, hs),
        0 <= n <= hs.len(),
    ensures
        entries(store, base, hs.subrange(0, n)),
{
    assert(STRIDE * n <= STRIDE * hs.len()) by (nonlinear_arith)
        requires n <= hs.len();
    assert forall|j: int| #![trigger hs.subrange(0, n)[j].fits(Slot::Full)] #![trigger store.owns(base + STRIDE * j, FULL as int)]
        0 <= j < hs.subrange(0, n).len() implies {
        &&& store.owns(base + STRIDE * j, FULL as int)
        &&& hs.subrange(0, n)[j].fits(Slot::Full)
        &&& hs.subrange(0, n)[j].written(Slot::Full, bytes_of(store.owned(), (base + STRIDE * j) as nat, FULL as nat))
    } by {
        assert(hs.subrange(0, n)[j] == hs[j]);
        assert(hs[j].fits(Slot::Full));
        assert(store.owns(base + STRIDE * j, FULL as int));
        assert forall|a: nat| base + STRIDE * j <= a < base + STRIDE * j + FULL implies #[trigger] store.owned().dom().contains(a) by {}
    }
}

/// A copy to a new page that was taken, then only the directory at `dir` written, leaves the
/// copy as it was: the store grew the page `page`, holding the heads of the leaf at `base` from
/// `s` on.
pub(crate) proof fn lemma_copy_kept<M: Memory>(s0: &Store<M>, s2: &Store<M>, s5: &Store<M>, dir: int, page: int, base: int, s: int)
    requires
        1 <= s < MOST,
        0 <= page,
        page % PAGE as int == 0,
        owned(s0.owned(), dir, PAGE as int),
        forall|a: nat| page <= a < page + PAGE ==> !#[trigger] s0.owned().contains_key(a),
        forall|a: nat| page <= a < page + PAGE ==> #[trigger] s2.owned().dom().contains(a),
        forall|a: nat| #[trigger] s0.owned().contains_key(a) ==> s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a],
        forall|j: int| 0 <= j < MOST - s ==> #[trigger] bytes_of(s2.owned(), (page + STRIDE * j) as nat, FULL as nat)
            == bytes_of(s0.owned(), (base + STRIDE * (s + j)) as nat, FULL as nat),
        forall|a: nat| #[trigger] s2.owned().contains_key(a) ==> s5.owned().contains_key(a),
        forall|a: nat| s2.owned().contains_key(a) && !(dir <= a < dir + PAGE) ==> #[trigger] s5.owned()[a] == s2.owned()[a],
    ensures
        grew_page(s5, s0, dir, page),
        forall|j: int| 0 <= j < MOST - s ==> #[trigger] bytes_of(s5.owned(), (page + STRIDE * j) as nat, FULL as nat)
            == bytes_of(s0.owned(), (base + STRIDE * (s + j)) as nat, FULL as nat),
{
    assert forall|a: nat| #[trigger] s0.owned().contains_key(a) implies s5.owned().contains_key(a) by {
        assert(s2.owned().contains_key(a));
    }
    assert forall|a: nat| s0.owned().contains_key(a) && !(dir <= a < dir + PAGE)
        implies #[trigger] s5.owned()[a] == s0.owned()[a] by {
        assert(s2.owned().contains_key(a));
    }
    assert forall|a: nat| page <= a < page + PAGE
        implies !#[trigger] s0.owned().contains_key(a) && s5.owned().contains_key(a) by {
        assert(s2.owned().dom().contains(a));
    }
    assert forall|j: int| 0 <= j < MOST - s implies #[trigger] bytes_of(s5.owned(), (page + STRIDE * j) as nat, FULL as nat)
        == bytes_of(s0.owned(), (base + STRIDE * (s + j)) as nat, FULL as nat) by {
        lemma_in_page(j);
        assert(bytes_of(s2.owned(), (page + STRIDE * j) as nat, FULL as nat)
            == bytes_of(s0.owned(), (base + STRIDE * (s + j)) as nat, FULL as nat));
        assert forall|a: nat| (page + STRIDE * j) as nat <= a < (page + STRIDE * j) as nat + FULL as nat
            implies #[trigger] s2.owned().contains_key(a) && s5.owned()[a] == s2.owned()[a] by {
            assert(page <= a < page + PAGE);
            assert(s2.owned().dom().contains(a));
            assert(!s0.owned().contains_key(a));
            if dir <= a < dir + PAGE {
                assert(s0.owned().dom().contains(a));
            }
        }
        lemma_kept(s5.owned(), s2.owned(), (page + STRIDE * j) as nat, FULL as nat);
    }
}

/// A page new to the graph is none of a tree's.
proof fn lemma_new_page<M: Memory>(after: &Store<M>, before: &Store<M>, t: (int, int), heads: Seq<Head>, page: int)
    requires
        holds(before, t.0, t.1, heads),
        grew_page(after, before, t.0, page),
    ensures
        page != t.0,
        forall|m: int| 0 <= m < t.1 ==> #[trigger] leaf_base(dir_bytes(before.owned(), t.0), m) != page,
{
    let d = dir_bytes(before.owned(), t.0);
    assert(before.owned().dom().contains(t.0 as nat));
    assert(!before.owned().contains_key(page as nat));
    assert forall|m: int| 0 <= m < t.1 implies #[trigger] leaf_base(d, m) != page by {
        lemma_leaf_base(d, m);
        assert(leaf_count(d, m) >= 1);
        assert(before.owned().dom().contains(leaf_base(d, m) as nat));
    }
}

/// The leaves of a tree other than those that changed keep their heads, which stay where they
/// were, when the graph keeps their bytes: leaf `m` of `d0` as leaf `m + shift.0` of `d1`, its
/// heads `shift.1` on among `later`.
proof fn lemma_moved_leaf<M: Memory>(s1: &Store<M>, s0: &Store<M>, t: (int, int), heads: Seq<Head>, later: Seq<Head>, m: int, shift: (int, int))
    requires
        holds(s0, t.0, t.1, heads),
        0 <= m < t.1,
        0 <= m + shift.0,
        same_leaf(dir_bytes(s1.owned(), t.0), m + shift.0, dir_bytes(s0.owned(), t.0), m),
        start(dir_bytes(s1.owned(), t.0), m + shift.0) == start(dir_bytes(s0.owned(), t.0), m) + shift.1,
        forall|a: nat| #[trigger] s0.owned().contains_key(a) && !(t.0 <= a < t.0 + PAGE)
            ==> s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a],
        later.subrange(start(dir_bytes(s0.owned(), t.0), m) + shift.1,
            start(dir_bytes(s0.owned(), t.0), m) + shift.1 + leaf_count(dir_bytes(s0.owned(), t.0), m))
            =~= leaf_heads(dir_bytes(s0.owned(), t.0), heads, m),
    ensures
        entries(s1, leaf_base(dir_bytes(s1.owned(), t.0), m + shift.0), leaf_heads(dir_bytes(s1.owned(), t.0), later, m + shift.0)),
{
    let d0 = dir_bytes(s0.owned(), t.0);
    let d1 = dir_bytes(s1.owned(), t.0);
    lemma_leaf_base(d0, m);
    lemma_pages_apart(leaf_base(d0, m), t.0);
    assert forall|a: nat| leaf_base(d0, m) <= a < leaf_base(d0, m) + PAGE
        implies #[trigger] s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a] by {
        assert(s0.owned().dom().contains(a));
    }
    lemma_leaf_kept(s1, s0, t, heads, m, m, later, shift.1);
    assert(leaf_heads(d1, later, m + shift.0) =~= leaf_heads(d0, heads, m));
}

/// The last heads of a full leaf at `at.0`, from `s` on, copied to the new page `at.1`, are
/// entries there.
proof fn lemma_copied_leaf<M: Memory>(s0: &Store<M>, s1: &Store<M>, at: (int, int), hs: Seq<Head>, s: int)
    requires
        0 <= at.1,
        at.1 + PAGE <= 0x1000_0000_0000,
        entries(s0, at.0, hs),
        hs.len() == MOST,
        1 <= s < MOST,
        forall|a: nat| at.1 <= a < at.1 + PAGE ==> #[trigger] s1.owned().contains_key(a),
        forall|j: int| 0 <= j < MOST - s ==> #[trigger] bytes_of(s1.owned(), (at.1 + STRIDE * j) as nat, FULL as nat)
            == bytes_of(s0.owned(), (at.0 + STRIDE * (s + j)) as nat, FULL as nat),
    ensures
        entries(s1, at.1, hs.subrange(s, MOST as int)),
{
    let page = at.1;
    let right = hs.subrange(s, MOST as int);
    lemma_in_page(right.len() as int);
    assert forall|j: int| 0 <= j < right.len() implies {
        &&& s1.owns(page + STRIDE * j, FULL as int)
        &&& #[trigger] right[j].fits(Slot::Full)
        &&& right[j].written(Slot::Full, bytes_of(s1.owned(), (page + STRIDE * j) as nat, FULL as nat))
    } by {
        lemma_in_page(j);
        assert(right[j] == hs[s + j]);
        assert(hs[s + j].fits(Slot::Full));
        assert(bytes_of(s1.owned(), (page + STRIDE * j) as nat, FULL as nat)
            == bytes_of(s0.owned(), (at.0 + STRIDE * (s + j)) as nat, FULL as nat));
        assert forall|a: nat| page + STRIDE * j <= a < page + STRIDE * j + FULL implies #[trigger] s1.owned().dom().contains(a) by {
            assert(page <= a < page + PAGE);
            assert(s1.owned().contains_key(a));
        }
    }
}

/// After a full leaf `t.2` of the tree at `t.0` of `t.1` leaves was split at `s`, its last heads
/// copied to a page of their own, the tree holds the same heads in a leaf more.
pub(crate) proof fn lemma_split_leaf<M: Memory>(s0: &Store<M>, s1: &Store<M>, t: (int, int, int), heads: Seq<Head>, s: int, page: int)
    requires
        page + PAGE <= 0x1000_0000_0000,
        holds(s0, t.0, t.1, heads),
        0 <= t.2 < t.1 < LEAVES,
        leaf_count(dir_bytes(s0.owned(), t.0), t.2) == MOST,
        1 <= s < MOST,
        grew_page(s1, s0, t.0, page),
        forall|j: int| 0 <= j < MOST - s ==> #[trigger] bytes_of(s1.owned(), (page + STRIDE * j) as nat, FULL as nat)
            == bytes_of(s0.owned(), (leaf_base(dir_bytes(s0.owned(), t.0), t.2) + STRIDE * (s + j)) as nat, FULL as nat),
        forall|m: int| 0 <= m < t.2 ==> #[trigger] same_leaf(dir_bytes(s1.owned(), t.0), m, dir_bytes(s0.owned(), t.0), m),
        leaf_count(dir_bytes(s1.owned(), t.0), t.2) == s,
        leaf_base(dir_bytes(s1.owned(), t.0), t.2) == leaf_base(dir_bytes(s0.owned(), t.0), t.2),
        leaf_rank(dir_bytes(s1.owned(), t.0), t.2) == leaf_rank(dir_bytes(s0.owned(), t.0), t.2),
        leaf_count(dir_bytes(s1.owned(), t.0), t.2 + 1) == MOST - s,
        leaf_base(dir_bytes(s1.owned(), t.0), t.2 + 1) == page,
        leaf_rank(dir_bytes(s1.owned(), t.0), t.2 + 1)
            == rank_of(heads[start(dir_bytes(s0.owned(), t.0), t.2) + s].spec_key()),
        forall|m: int| t.2 + 1 < m <= t.1
            ==> #[trigger] same_leaf(dir_bytes(s1.owned(), t.0), m, dir_bytes(s0.owned(), t.0), m - 1),
    ensures
        holds(s1, t.0, t.1 + 1, heads),
        start(dir_bytes(s1.owned(), t.0), t.2) == start(dir_bytes(s0.owned(), t.0), t.2),
        start(dir_bytes(s1.owned(), t.0), t.2 + 1) == start(dir_bytes(s0.owned(), t.0), t.2) + s,
        forall|a: int| #[trigger] in_leaves(dir_bytes(s1.owned(), t.0), t.1 + 1, a)
            ==> in_leaves(dir_bytes(s0.owned(), t.0), t.1, a) || page <= a < page + PAGE,
{
    let dir = t.0;
    let leaves = t.1;
    let k = t.2;
    let d0 = dir_bytes(s0.owned(), dir);
    let d1 = dir_bytes(s1.owned(), dir);
    let f = start(d0, k);
    let base = leaf_base(d0, k);
    lemma_new_page(s1, s0, (dir, leaves), heads, page);
    assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !(dir <= a < dir + PAGE)
        implies s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a] by {}
    lemma_start(d0, k, leaves);
    lemma_start(d0, k + 1, leaves);
    lemma_leaf_base(d0, k);
    assert forall|j: int| 0 <= j < k implies #[trigger] leaf_count(d1, j) == leaf_count(d0, j) by {
        assert(same_leaf(d1, j, d0, j));
    }
    lemma_start_same(d0, d1, k);
    assert forall|j: int| k + 1 < j <= leaves implies #[trigger] leaf_count(d1, j) == leaf_count(d0, j - 1) by {
        assert(same_leaf(d1, j, d0, j - 1));
    }
    assert(start(d1, k + 1) == start(d1, k) + leaf_count(d1, k));
    assert(start(d1, k + 2) == start(d1, k + 1) + leaf_count(d1, k + 1));
    assert(start(d0, k + 1) == start(d0, k) + leaf_count(d0, k));
    lemma_start_shifted(d0, d1, k + 1, 0, leaves);
    let hs = leaf_heads(d0, heads, k);
    assert(entries(s0, base, hs));
    // The leaf that split keeps its first heads.
    assert(entries(s1, base, leaf_heads(d1, heads, k))) by {
        let left = leaf_heads(d1, heads, k);
        assert(left =~= hs.subrange(0, s));
        lemma_entries_prefix(s0, base, hs, s);
        lemma_pages_apart(base, dir);
        assert forall|a: nat| base <= a < base + STRIDE * left.len()
            implies #[trigger] s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a] by {
            assert(s0.owned().dom().contains(a));
        }
        lemma_entries_kept(s1, s0, base, left);
    }
    // The new leaf holds the last heads, copied.
    assert(leaf_heads(d1, heads, k + 1) =~= hs.subrange(s, MOST as int));
    assert forall|a: nat| page <= a < page + PAGE implies #[trigger] s1.owned().contains_key(a) by {
        assert(!s0.owned().contains_key(a));
    }
    lemma_copied_leaf(s0, s1, (base, page), hs, s);
    assert forall|m: int| 0 <= m < leaves + 1 implies #[trigger] entries(s1, leaf_base(d1, m), leaf_heads(d1, heads, m)) by {
        if m < k {
            lemma_start_same(d0, d1, m);
            lemma_moved_leaf(s1, s0, (dir, leaves), heads, heads, m, (0, 0));
        } else if m > k + 1 {
            lemma_start_shifted(d0, d1, k + 1, 0, m - 1);
            lemma_moved_leaf(s1, s0, (dir, leaves), heads, heads, m - 1, (1, 0));
        }
    }
    assert forall|m: int| 0 <= m < leaves + 1 implies #[trigger] leaf_rank(d1, m) == rank_of(heads[start(d1, m)].spec_key()) by {
        if m < k {
            assert(same_leaf(d1, m, d0, m));
            lemma_start_same(d0, d1, m);
            assert(leaf_rank(d0, m) == rank_of(heads[start(d0, m)].spec_key()));
        } else if m > k + 1 {
            assert(same_leaf(d1, m, d0, m - 1));
            lemma_start_shifted(d0, d1, k + 1, 0, m - 1);
            assert(leaf_rank(d0, m - 1) == rank_of(heads[start(d0, m - 1)].spec_key()));
        } else if m == k {
            assert(leaf_rank(d0, k) == rank_of(heads[start(d0, k)].spec_key()));
        }
    }
    assert(leaves_ok(s1.owned(), dir, d1, leaves + 1)) by {
        assert forall|m: int| 0 <= m < leaves + 1 implies {
            &&& 1 <= #[trigger] leaf_count(d1, m) <= MOST
            &&& leaf_base(d1, m) != dir
            &&& owned(s1.owned(), leaf_base(d1, m), PAGE as int)
        } by {
            if m < k {
                assert(same_leaf(d1, m, d0, m));
            } else if m > k + 1 {
                assert(same_leaf(d1, m, d0, m - 1));
            }
            if m != k + 1 {
                let o = if m < k + 1 { m } else { m - 1 };
                assert(leaf_base(d1, m) == leaf_base(d0, o));
                assert(leaf_count(d0, o) >= 1);
                lemma_leaf_base(d0, o);
                lemma_pages_apart(leaf_base(d0, o), dir);
                assert forall|a: nat| leaf_base(d1, m) <= a < leaf_base(d1, m) + PAGE implies #[trigger] s1.owned().dom().contains(a) by {
                    assert(s0.owned().dom().contains(a));
                    assert(s0.owned().contains_key(a));
                    assert(s1.owned().contains_key(a));
                }
            } else {
                assert forall|a: nat| page <= a < page + PAGE implies #[trigger] s1.owned().dom().contains(a) by {
                    assert(!s0.owned().contains_key(a));
                    assert(s1.owned().contains_key(a));
                }
            }
        }
        assert forall|m: int, j: int| 0 <= m < j < leaves + 1 implies #[trigger] leaf_base(d1, m) != #[trigger] leaf_base(d1, j) by {
            if m == k + 1 || j == k + 1 {
                let other = if m == k + 1 { j } else { m };
                let o = if other <= k { other } else { other - 1 };
                if other < k {
                    assert(same_leaf(d1, other, d0, other));
                } else if other > k + 1 {
                    assert(same_leaf(d1, other, d0, other - 1));
                } else {
                    assert(leaf_base(d1, k) == leaf_base(d0, k));
                }
                assert(leaf_base(d1, other) == leaf_base(d0, o));
                assert(leaf_base(d0, o) != page);
            } else {
                let om = if m <= k { m } else { m - 1 };
                let oj = if j <= k { j } else { j - 1 };
                if m < k {
                    assert(same_leaf(d1, m, d0, m));
                } else if m > k + 1 {
                    assert(same_leaf(d1, m, d0, m - 1));
                } else {
                    assert(leaf_base(d1, k) == leaf_base(d0, k));
                }
                if j < k {
                    assert(same_leaf(d1, j, d0, j));
                } else if j > k + 1 {
                    assert(same_leaf(d1, j, d0, j - 1));
                } else {
                    assert(leaf_base(d1, k) == leaf_base(d0, k));
                }
                assert(leaf_base(d0, om) != leaf_base(d0, oj));
            }
        }
    }
    assert forall|j: int| 0 <= j <= k implies #[trigger] leaf_base(d1, j) == leaf_base(d0, j) by {
        if j < k {
            assert(same_leaf(d1, j, d0, j));
        }
    }
    assert forall|j: int| k + 1 < j <= leaves implies #[trigger] leaf_base(d1, j) == leaf_base(d0, j - 1) by {
        assert(same_leaf(d1, j, d0, j - 1));
    }
    lemma_leaves_grown(s0, s1, (dir, leaves, k), page);
}

/// A tree whose leaves after `t.2` moved up one for a new leaf at `page` keeps its directory
/// page, and its leaves are those it had or the new one.
proof fn lemma_leaves_grown<M: Memory>(s0: &Store<M>, s1: &Store<M>, t: (int, int, int), page: int)
    requires
        owned(s0.owned(), t.0, PAGE as int),
        grew_page(s1, s0, t.0, page),
        0 <= t.2 < t.1,
        leaf_base(dir_bytes(s1.owned(), t.0), t.2 + 1) == page,
        forall|j: int| 0 <= j <= t.2
            ==> #[trigger] leaf_base(dir_bytes(s1.owned(), t.0), j) == leaf_base(dir_bytes(s0.owned(), t.0), j),
        forall|j: int| t.2 + 1 < j <= t.1
            ==> #[trigger] leaf_base(dir_bytes(s1.owned(), t.0), j) == leaf_base(dir_bytes(s0.owned(), t.0), j - 1),
    ensures
        s1.owns(t.0, PAGE as int),
        forall|a: int| #[trigger] in_leaves(dir_bytes(s1.owned(), t.0), t.1 + 1, a)
            ==> in_leaves(dir_bytes(s0.owned(), t.0), t.1, a) || page <= a < page + PAGE,
{
    let dir = t.0;
    let k = t.2;
    let d0 = dir_bytes(s0.owned(), dir);
    let d1 = dir_bytes(s1.owned(), dir);
    assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s1.owned().dom().contains(a) by {
        assert(s0.owned().dom().contains(a));
        if page <= a < page + PAGE {
            assert(!s0.owned().contains_key(a));
        }
    }
    assert forall|a: int| #[trigger] in_leaves(d1, t.1 + 1, a) implies in_leaves(d0, t.1, a) || page <= a < page + PAGE by {
        let j = choose|j: int| 0 <= j < t.1 + 1 && #[trigger] leaf_base(d1, j) <= a < leaf_base(d1, j) + PAGE;
        if j != k + 1 {
            let o = if j < k + 1 { j } else { j - 1 };
            assert(leaf_base(d1, j) == leaf_base(d0, o));
            assert(leaf_base(d0, o) <= a < leaf_base(d0, o) + PAGE);
        }
    }
}

/// After a leaf holding only `fresh`, at a page of its own, was named after leaf `t.2` of the
/// tree at `t.0` of `t.1` leaves, the tree holds the heads with `fresh` among them.
pub(crate) proof fn lemma_own_leaf<M: Memory>(s0: &Store<M>, s1: &Store<M>, t: (int, int, int), heads: Seq<Head>, fresh: Head, page: int)
    requires
        page + PAGE <= 0x1000_0000_0000,
        holds(s0, t.0, t.1, heads),
        0 <= t.2 < t.1 < LEAVES,
        splits(heads, fresh.spec_key(), start(dir_bytes(s0.owned(), t.0), t.2 + 1)),
        fresh.fits(Slot::Full),
        grew_page(s1, s0, t.0, page),
        fresh.written(Slot::Full, bytes_of(s1.owned(), page as nat, FULL as nat)),
        forall|m: int| 0 <= m <= t.2 ==> #[trigger] same_leaf(dir_bytes(s1.owned(), t.0), m, dir_bytes(s0.owned(), t.0), m),
        leaf_count(dir_bytes(s1.owned(), t.0), t.2 + 1) == 1,
        leaf_base(dir_bytes(s1.owned(), t.0), t.2 + 1) == page,
        leaf_rank(dir_bytes(s1.owned(), t.0), t.2 + 1) == rank_of(fresh.spec_key()),
        forall|m: int| t.2 + 1 < m <= t.1
            ==> #[trigger] same_leaf(dir_bytes(s1.owned(), t.0), m, dir_bytes(s0.owned(), t.0), m - 1),
    ensures
        holds(s1, t.0, t.1 + 1, heads.insert(start(dir_bytes(s0.owned(), t.0), t.2 + 1), fresh)),
        tree_places(dir_bytes(s1.owned(), t.0), t.1 + 1)[start(dir_bytes(s0.owned(), t.0), t.2 + 1)]
            == entry_at(page, 0),
        forall|a: int| #[trigger] in_leaves(dir_bytes(s1.owned(), t.0), t.1 + 1, a)
            ==> in_leaves(dir_bytes(s0.owned(), t.0), t.1, a) || page <= a < page + PAGE,
{
    let dir = t.0;
    let leaves = t.1;
    let k = t.2;
    let d0 = dir_bytes(s0.owned(), dir);
    let d1 = dir_bytes(s1.owned(), dir);
    let p = start(d0, k + 1);
    let later = heads.insert(p, fresh);
    lemma_split(heads, fresh, p);
    lemma_new_page(s1, s0, (dir, leaves), heads, page);
    assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !(dir <= a < dir + PAGE)
        implies s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a] by {}
    lemma_start(d0, k + 1, leaves);
    assert forall|j: int| 0 <= j < k + 1 implies #[trigger] leaf_count(d1, j) == leaf_count(d0, j) by {
        assert(same_leaf(d1, j, d0, j));
    }
    lemma_start_same(d0, d1, k + 1);
    assert forall|j: int| k + 1 < j <= leaves implies #[trigger] leaf_count(d1, j) == leaf_count(d0, j - 1) by {
        assert(same_leaf(d1, j, d0, j - 1));
    }
    assert(start(d1, k + 2) == start(d1, k + 1) + leaf_count(d1, k + 1));
    lemma_start_shifted(d0, d1, k + 1, 1, leaves);
    assert(entries(s1, page, leaf_heads(d1, later, k + 1))) by {
        assert(leaf_heads(d1, later, k + 1) =~= seq![fresh]);
        assert forall|a: nat| page <= a < page + FULL implies #[trigger] s1.owned().dom().contains(a) by {
            assert(!s0.owned().contains_key(a));
            assert(s1.owned().contains_key(a));
        }
        assert(page + STRIDE * 0 == page);
    }
    assert forall|m: int| 0 <= m < leaves + 1 implies #[trigger] entries(s1, leaf_base(d1, m), leaf_heads(d1, later, m)) by {
        if m <= k {
            lemma_start_same(d0, d1, m);
            lemma_start(d0, m + 1, k + 1);
            lemma_start(d0, m, leaves);
            lemma_leaf_moved(d0, heads, fresh, p, m, 0);
            lemma_moved_leaf(s1, s0, (dir, leaves), heads, later, m, (0, 0));
        } else if m > k + 1 {
            lemma_start_shifted(d0, d1, k + 1, 1, m - 1);
            lemma_start(d0, k + 1, m - 1);
            lemma_start(d0, m, leaves);
            lemma_leaf_moved(d0, heads, fresh, p, m - 1, 1);
            lemma_moved_leaf(s1, s0, (dir, leaves), heads, later, m - 1, (1, 1));
        }
    }
    assert forall|m: int| 0 <= m < leaves + 1 implies #[trigger] leaf_rank(d1, m) == rank_of(later[start(d1, m)].spec_key()) by {
        if m <= k {
            assert(same_leaf(d1, m, d0, m));
            lemma_start_same(d0, d1, m);
            lemma_start(d0, m + 1, k + 1);
            lemma_start(d0, m, leaves);
            lemma_leaf_moved(d0, heads, fresh, p, m, 0);
            assert(leaf_rank(d0, m) == rank_of(heads[start(d0, m)].spec_key()));
        } else if m > k + 1 {
            assert(same_leaf(d1, m, d0, m - 1));
            lemma_start_shifted(d0, d1, k + 1, 1, m - 1);
            lemma_start(d0, k + 1, m - 1);
            lemma_start(d0, m, leaves);
            lemma_leaf_moved(d0, heads, fresh, p, m - 1, 1);
            assert(leaf_rank(d0, m - 1) == rank_of(heads[start(d0, m - 1)].spec_key()));
        } else {
            assert(later[p] == fresh);
        }
    }
    assert(leaves_ok(s1.owned(), dir, d1, leaves + 1)) by {
        assert forall|m: int| 0 <= m < leaves + 1 implies {
            &&& 1 <= #[trigger] leaf_count(d1, m) <= MOST
            &&& leaf_base(d1, m) != dir
            &&& owned(s1.owned(), leaf_base(d1, m), PAGE as int)
        } by {
            if m != k + 1 {
                let o = if m < k + 1 { m } else { m - 1 };
                assert(same_leaf(d1, m, d0, o));
                assert(leaf_count(d0, o) >= 1);
                lemma_leaf_base(d0, o);
                lemma_pages_apart(leaf_base(d0, o), dir);
                assert forall|a: nat| leaf_base(d1, m) <= a < leaf_base(d1, m) + PAGE implies #[trigger] s1.owned().dom().contains(a) by {
                    assert(s0.owned().dom().contains(a));
                    assert(s0.owned().contains_key(a));
                    assert(s1.owned().contains_key(a));
                }
            } else {
                assert forall|a: nat| page <= a < page + PAGE implies #[trigger] s1.owned().dom().contains(a) by {
                    assert(!s0.owned().contains_key(a));
                    assert(s1.owned().contains_key(a));
                }
            }
        }
        assert forall|m: int, j: int| 0 <= m < j < leaves + 1 implies #[trigger] leaf_base(d1, m) != #[trigger] leaf_base(d1, j) by {
            if m == k + 1 || j == k + 1 {
                let other = if m == k + 1 { j } else { m };
                let o = if other <= k { other } else { other - 1 };
                if other < k {
                    assert(same_leaf(d1, other, d0, other));
                } else if other > k + 1 {
                    assert(same_leaf(d1, other, d0, other - 1));
                } else {
                    assert(same_leaf(d1, k, d0, k));
                }
                assert(leaf_base(d1, other) == leaf_base(d0, o));
                assert(leaf_base(d0, o) != page);
            } else {
                let om = if m <= k { m } else { m - 1 };
                let oj = if j <= k { j } else { j - 1 };
                if m < k {
                    assert(same_leaf(d1, m, d0, m));
                } else if m > k + 1 {
                    assert(same_leaf(d1, m, d0, m - 1));
                } else {
                    assert(same_leaf(d1, k, d0, k));
                }
                if j < k {
                    assert(same_leaf(d1, j, d0, j));
                } else if j > k + 1 {
                    assert(same_leaf(d1, j, d0, j - 1));
                } else {
                    assert(same_leaf(d1, k, d0, k));
                }
                assert(leaf_base(d0, om) != leaf_base(d0, oj));
            }
        }
    }
    lemma_tree_entry(d1, leaves + 1, k + 1, 0);
    assert forall|j: int| 0 <= j <= k implies #[trigger] leaf_base(d1, j) == leaf_base(d0, j) by {
        assert(same_leaf(d1, j, d0, j));
    }
    assert forall|j: int| k + 1 < j <= leaves implies #[trigger] leaf_base(d1, j) == leaf_base(d0, j - 1) by {
        assert(same_leaf(d1, j, d0, j - 1));
    }
    lemma_leaves_grown(s0, s1, (dir, leaves, k), page);
}

/// A tree grown by a page grew.
pub(crate) proof fn lemma_grew_page<M: Memory>(after: &Store<M>, before: &Store<M>, t: (int, int, int), page: int)
    requires
        grew_page(after, before, t.0, page),
        forall|a: int| #[trigger] in_leaves(dir_bytes(after.owned(), t.0), t.2, a)
            ==> in_leaves(dir_bytes(before.owned(), t.0), t.1, a) || page <= a < page + PAGE,
    ensures
        grew_tree(after, before, t.0, t.1, t.2),
{
    assert forall|a: int| #[trigger] in_tree(after.owned(), t.0, t.2, a)
        implies in_tree(before.owned(), t.0, t.1, a) || !before.owned().contains_key(a as nat) by {
        if !(t.0 <= a < t.0 + PAGE) {
            assert(in_leaves(dir_bytes(after.owned(), t.0), t.2, a));
            if page <= a < page + PAGE {
                assert(!before.owned().contains_key(a as nat));
            }
        }
    }
}

} // verus!
