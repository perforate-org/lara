//! Why a tree still holds its heads after one is taken out of a leaf that holds more.

use super::LEAVES;
use super::grow::{lemma_entries_of, lemma_in_page, lemma_leaf_kept, lemma_other_page};
use super::model::{
    dir_bytes, dir_ok, holds, in_leaves, in_tree, leaf_base, leaf_count, leaf_heads, leaf_rank,
    leaves_ok, lemma_dir_kept, lemma_leaf_base, lemma_pages_apart, lemma_start, lemma_start_plus,
    lemma_start_same, lemma_start_shifted, same_leaf, start,
};
use crate::bucket::{FULL, Head, Slot};
use crate::record::{MOST, STRIDE, entries, ordered, rank_of};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of, range};
use vstd::prelude::*;

verus! {

/// The `len` entries of the list at `base`, in `after`, are those of `before` without entry
/// `p`, and the bytes past them as they were.
pub(crate) open spec fn taken_at(after: Map<nat, u8>, before: Map<nat, u8>, base: int, len: int, p: int) -> bool {
    &&& forall|i: int| 0 <= i < p ==> #[trigger] bytes_of(after, (base + STRIDE * i) as nat, FULL as nat)
        == bytes_of(before, (base + STRIDE * i) as nat, FULL as nat)
    &&& forall|i: int| p <= i < len - 1 ==> #[trigger] bytes_of(after, (base + STRIDE * i) as nat, FULL as nat)
        == bytes_of(before, (base + STRIDE * (i + 1)) as nat, FULL as nat)
    &&& forall|a: nat| before.contains_key(a) && !(base + STRIDE * p <= a < base + STRIDE * (len - 1))
        ==> #[trigger] after[a] == before[a]
}

/// Leaf `m`, wholly before head `p` (`back` 0) or wholly after it (`back` 1), holds among the
/// heads without `p` what it held among `heads`.
proof fn lemma_leaf_back(d: Seq<u8>, heads: Seq<Head>, p: int, m: int, back: int)
    requires
        0 <= p < heads.len(),
        0 <= start(d, m),
        start(d, m) + leaf_count(d, m) <= heads.len(),
        back == 0 ==> start(d, m) + leaf_count(d, m) <= p,
        back == 1 ==> p < start(d, m),
        back == 0 || back == 1,
    ensures
        heads.remove(p).subrange(start(d, m) - back, start(d, m) - back + leaf_count(d, m))
            =~= leaf_heads(d, heads, m),
        leaf_count(d, m) > 0 ==> heads.remove(p)[start(d, m) - back] == heads[start(d, m)],
{
    let later = heads.remove(p);
    let s = start(d, m);
    assert forall|x: int| 0 <= x < leaf_count(d, m)
        implies #[trigger] later.subrange(s - back, s - back + leaf_count(d, m))[x] == leaf_heads(d, heads, m)[x] by {
        if back == 1 {
            assert(later[(s + x) - 1] == heads[s + x]);
        } else {
            assert(later[s + x] == heads[s + x]);
        }
    }
}

/// After head `i` of leaf `t.2` of the tree at `t.0` of `t.1` leaves was taken out (`s0` to
/// `s1`), and the leaf's entry counted one fewer (`s1` to `s2`), the tree holds the heads
/// without it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_take_in<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, t: (int, int, int), heads: Seq<Head>, i: int)
    requires
        holds(s0, t.0, t.1, heads),
        0 <= t.2 < t.1,
        2 <= leaf_count(dir_bytes(s0.owned(), t.0), t.2),
        0 <= i < leaf_count(dir_bytes(s0.owned(), t.0), t.2),
        s1.owned().dom() == s0.owned().dom(),
        taken_at(s1.owned(), s0.owned(), leaf_base(dir_bytes(s0.owned(), t.0), t.2),
            leaf_count(dir_bytes(s0.owned(), t.0), t.2), i),
        dir_bytes(s1.owned(), t.0) == dir_bytes(s0.owned(), t.0),
        s2.owned().dom() == s1.owned().dom(),
        forall|a: nat| s1.owned().contains_key(a) && !(t.0 <= a < t.0 + PAGE) ==> #[trigger] s2.owned()[a] == s1.owned()[a],
        leaf_count(dir_bytes(s2.owned(), t.0), t.2) == leaf_count(dir_bytes(s0.owned(), t.0), t.2) - 1,
        leaf_base(dir_bytes(s2.owned(), t.0), t.2) == leaf_base(dir_bytes(s0.owned(), t.0), t.2),
        leaf_rank(dir_bytes(s2.owned(), t.0), t.2) == if i == 0 {
            rank_of(heads[start(dir_bytes(s0.owned(), t.0), t.2) + 1].spec_key())
        } else {
            leaf_rank(dir_bytes(s0.owned(), t.0), t.2)
        },
        forall|m: int| 0 <= m < LEAVES && m != t.2
            ==> #[trigger] same_leaf(dir_bytes(s2.owned(), t.0), m, dir_bytes(s0.owned(), t.0), m),
    ensures
        holds(s2, t.0, t.1, heads.remove(start(dir_bytes(s0.owned(), t.0), t.2) + i)),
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
    let later = heads.remove(p);
    lemma_start(d0, k, leaves);
    lemma_start(d0, k + 1, leaves);
    lemma_leaf_base(d0, k);
    lemma_in_page(c);
    assert forall|j: int| 0 <= j < k implies #[trigger] leaf_count(d2, j) == leaf_count(d0, j) by {
        assert(same_leaf(d2, j, d0, j));
    }
    lemma_start_same(d0, d2, k);
    assert forall|j: int| k + 1 <= j < leaves implies #[trigger] leaf_count(d2, j) == leaf_count(d0, j) by {
        assert(same_leaf(d2, j, d0, j));
    }
    lemma_start_plus(d0, d2, k + 1, -1, leaves);
    // The shrunk leaf.
    let hs = leaf_heads(d0, heads, k);
    let shrunk = later.subrange(f, f + c - 1);
    assert(entries(s0, base, hs));
    assert forall|j: int| 0 <= j < shrunk.len() implies {
        &&& s1.owns(base + STRIDE * j, FULL as int)
        &&& #[trigger] shrunk[j].fits(Slot::Full)
        &&& shrunk[j].written(Slot::Full, bytes_of(s1.owned(), (base + STRIDE * j) as nat, FULL as nat))
    } by {
        lemma_in_page(j);
        assert(s0.owns(base, PAGE as int));
        assert forall|a: nat| base + STRIDE * j <= a < base + STRIDE * j + FULL implies #[trigger] s1.owned().dom().contains(a) by {
            assert(s0.owned().dom().contains(a));
        }
        assert(shrunk[j] == later[f + j]);
        if j < i {
            assert(later[f + j] == heads[f + j]);
            assert(shrunk[j] == hs[j]);
            assert(hs[j].fits(Slot::Full));
        } else {
            assert(later[f + j] == heads[f + j + 1]);
            assert(shrunk[j] == hs[j + 1]);
            assert(hs[j + 1].fits(Slot::Full));
        }
    }
    assert(base + STRIDE * shrunk.len() <= u64::MAX);
    lemma_entries_of(s1, base, shrunk);
    assert(entries(s2, base, shrunk)) by {
        lemma_pages_apart(base, dir);
        assert forall|a: nat| base <= a < base + STRIDE * shrunk.len()
            implies #[trigger] s2.owned().contains_key(a) && s2.owned()[a] == s1.owned()[a] by {
            assert(s0.owned().dom().contains(a));
        }
        super::model::lemma_entries_kept(s2, s1, base, shrunk);
    }
    assert forall|m: int| 0 <= m < leaves implies #[trigger] entries(s2, leaf_base(d2, m), leaf_heads(d2, later, m)) by {
        if m == k {
            assert(leaf_heads(d2, later, m) =~= shrunk);
        } else {
            assert(same_leaf(d2, m, d0, m));
            lemma_leaf_base(d0, m);
            lemma_other_page(leaf_base(d0, m), base, dir);
            let back = if m < k { 0 } else { 1 };
            if m < k {
                lemma_start_same(d0, d2, m);
                lemma_start(d0, m + 1, k);
            } else {
                lemma_start_plus(d0, d2, k + 1, -1, m);
                lemma_start(d0, k + 1, m);
            }
            lemma_start(d0, m, leaves);
            lemma_start(d0, m + 1, leaves);
            lemma_leaf_back(d0, heads, p, m, back);
            assert forall|a: nat| leaf_base(d0, m) <= a < leaf_base(d0, m) + PAGE
                implies #[trigger] s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a] by {
                assert(s0.owned().dom().contains(a));
            }
            lemma_leaf_kept(s2, s0, (dir, leaves), heads, m, k, later, -back);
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
            lemma_leaf_back(d0, heads, p, m, 0);
        } else if m > k {
            assert(same_leaf(d2, m, d0, m));
            lemma_start_plus(d0, d2, k + 1, -1, m);
            lemma_start(d0, k + 1, m);
            lemma_leaf_back(d0, heads, p, m, 1);
        } else if i == 0 {
            assert(later[f] == heads[f + 1]);
        } else {
            assert(later[f] == heads[f]);
        }
    }
    assert(leaves_ok(s2.owned(), dir, d2, leaves)) by {
        assert forall|m: int| 0 <= m < leaves implies {
            &&& 1 <= #[trigger] leaf_count(d2, m) <= MOST
            &&& leaf_base(d2, m) != dir
            &&& crate::store::owned(s2.owned(), leaf_base(d2, m), PAGE as int)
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
    assert(ordered(later)) by {
        assert forall|x: int, y: int| 0 <= x < y < later.len()
            implies #[trigger] rank_of(later[x].spec_key()) < #[trigger] rank_of(later[y].spec_key()) by {
            let (a, b) = (if x < p { x } else { x + 1 }, if y < p { y } else { y + 1 });
            assert(rank_of(heads[a].spec_key()) < rank_of(heads[b].spec_key()));
        }
    }
    assert forall|a: int| #[trigger] in_leaves(d2, leaves, a) implies in_leaves(d0, leaves, a) by {
        let j = choose|j: int| 0 <= j < leaves && #[trigger] leaf_base(d2, j) <= a < leaf_base(d2, j) + PAGE;
        if j != k {
            assert(same_leaf(d2, j, d0, j));
        }
        assert(leaf_base(d0, j) <= a < leaf_base(d0, j) + PAGE);
    }
}

/// The tree at `dir` of `leaves` leaves in `after` holds what it did in `before` of `n` leaves
/// but for bytes in it, and its bytes are some of those it had.
pub(crate) open spec fn shrank_tree<M: Memory>(after: &Store<M>, before: &Store<M>, dir: int, leaves: int, n: int) -> bool {
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_tree(before.owned(), dir, leaves, a as int)
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& forall|a: int| #[trigger] in_tree(after.owned(), dir, n, a) ==> in_tree(before.owned(), dir, leaves, a)
}

/// A tree that shrank twice shrank once.
pub(crate) proof fn lemma_shrank_trans<M: Memory>(s2: &Store<M>, s1: &Store<M>, s0: &Store<M>, dir: int, n: (int, int, int))
    requires
        shrank_tree(s1, s0, dir, n.0, n.1),
        shrank_tree(s2, s1, dir, n.1, n.2),
    ensures
        shrank_tree(s2, s0, dir, n.0, n.2),
{
    assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !in_tree(s0.owned(), dir, n.0, a as int)
        implies s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a] by {
        assert(s1.owned().contains_key(a));
        if in_tree(s1.owned(), dir, n.1, a as int) {
            assert(in_tree(s0.owned(), dir, n.0, a as int));
        }
    }
    assert forall|a: int| #[trigger] in_tree(s2.owned(), dir, n.2, a) implies in_tree(s0.owned(), dir, n.0, a) by {
        assert(in_tree(s1.owned(), dir, n.1, a));
    }
}

/// The leaf of the directory before leaf `k` went that leaf `m` is after.
pub(crate) open spec fn up(k: int, m: int) -> int {
    if m < k { m } else { m + 1 }
}

/// The frame of a dropped leaf: the directory, of leaf `t.2` closed over, is all that changed
/// (`s0` to `s1`) before the leaf's page went back (`s1` to `s2`).
pub(crate) open spec fn dropped<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, t: (int, int, int)) -> bool {
    &&& s1.owned().dom() == s0.owned().dom()
    &&& forall|a: nat| s0.owned().contains_key(a) && !(t.0 <= a < t.0 + PAGE) ==> #[trigger] s1.owned()[a] == s0.owned()[a]
    &&& s2.owned() == s1.owned().remove_keys(range(leaf_base(dir_bytes(s0.owned(), t.0), t.2) as nat, PAGE as nat))
}

/// A leaf of the tree other than leaf `t.2`, whose page alone went back, keeps its bytes.
proof fn lemma_leaf_page_kept<M: Memory>(s2: &Store<M>, s1: &Store<M>, s0: &Store<M>, t: (int, int, int), u: int)
    requires
        dir_ok(s0, t.0, t.1),
        0 <= t.2 < t.1,
        0 <= u < t.1,
        u != t.2,
        dropped(s0, s1, s2, t),
    ensures
        forall|a: nat| leaf_base(dir_bytes(s0.owned(), t.0), u) <= a < leaf_base(dir_bytes(s0.owned(), t.0), u) + PAGE
            ==> #[trigger] s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a],
{
    let d0 = dir_bytes(s0.owned(), t.0);
    let base = leaf_base(d0, t.2);
    lemma_leaf_base(d0, u);
    lemma_leaf_base(d0, t.2);
    assert(1 <= leaf_count(d0, u));
    assert(1 <= leaf_count(d0, t.2));
    if u < t.2 {
        assert(leaf_base(d0, u) != base);
    } else {
        assert(leaf_base(d0, t.2) != leaf_base(d0, u));
    }
    lemma_other_page(leaf_base(d0, u), base, t.0);
    assert forall|a: nat| leaf_base(d0, u) <= a < leaf_base(d0, u) + PAGE
        implies #[trigger] s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a] by {
        assert(crate::store::owned(s0.owned(), leaf_base(d0, u), PAGE as int));
        assert(s0.owned().dom().contains(a));
        assert(!range(base as nat, PAGE as nat).contains(a));
    }
}

/// Leaf `m` of the tree that dropped leaf `t.2`, holding head `start(d0, t.2)` alone, holds the
/// heads left that leaf `up(t.2, m)` held.
#[verifier::spinoff_prover]
proof fn lemma_dropped_leaf<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, t: (int, int, int), heads: Seq<Head>, m: int)
    requires
        holds(s0, t.0, t.1, heads),
        0 <= t.2 < t.1,
        leaf_count(dir_bytes(s0.owned(), t.0), t.2) == 1,
        dropped(s0, s1, s2, t),
        0 <= m < t.1 - 1,
        same_leaf(dir_bytes(s2.owned(), t.0), m, dir_bytes(s0.owned(), t.0), up(t.2, m)),
        start(dir_bytes(s2.owned(), t.0), m) == start(dir_bytes(s0.owned(), t.0), up(t.2, m)) - if m < t.2 { 0int } else { 1 },
    ensures
        entries(s2, leaf_base(dir_bytes(s2.owned(), t.0), m),
            leaf_heads(dir_bytes(s2.owned(), t.0), heads.remove(start(dir_bytes(s0.owned(), t.0), t.2)), m)),
        leaf_rank(dir_bytes(s2.owned(), t.0), m)
            == rank_of(heads.remove(start(dir_bytes(s0.owned(), t.0), t.2))[start(dir_bytes(s2.owned(), t.0), m)].spec_key()),
{
    let (dir, leaves, k) = t;
    let d0 = dir_bytes(s0.owned(), dir);
    let d2 = dir_bytes(s2.owned(), dir);
    let f = start(d0, k);
    let later = heads.remove(f);
    let u = up(k, m);
    let back = if m < k { 0int } else { 1 };
    lemma_start(d0, u, leaves);
    lemma_start(d0, u + 1, leaves);
    lemma_start(d0, k, leaves);
    lemma_start(d0, k + 1, leaves);
    if m < k {
        lemma_start(d0, m + 1, k);
    } else {
        lemma_start(d0, k + 1, u);
    }
    lemma_leaf_back(d0, heads, f, u, back);
    lemma_leaf_page_kept(s2, s1, s0, t, u);
    lemma_leaf_kept(s2, s0, (dir, leaves), heads, u, k, later, -back);
    assert(leaf_heads(d2, later, m) =~= leaf_heads(d0, heads, u));
    assert(leaf_rank(d0, u) == rank_of(heads[start(d0, u)].spec_key()));
}

/// After the entry of leaf `t.2`, holding head `start` alone, was closed over by those after it
/// (`s0` to `s1`), and the leaf's page went back (`s1` to `s2`), the tree of one leaf fewer holds
/// the heads without it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_drop_leaf<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, t: (int, int, int), heads: Seq<Head>)
    requires
        holds(s0, t.0, t.1, heads),
        2 <= t.1,
        0 <= t.2 < t.1,
        leaf_count(dir_bytes(s0.owned(), t.0), t.2) == 1,
        dropped(s0, s1, s2, t),
        forall|m: int| 0 <= m < t.2
            ==> #[trigger] same_leaf(dir_bytes(s1.owned(), t.0), m, dir_bytes(s0.owned(), t.0), m),
        forall|m: int| t.2 <= m < t.1 - 1
            ==> #[trigger] same_leaf(dir_bytes(s1.owned(), t.0), m, dir_bytes(s0.owned(), t.0), m + 1),
    ensures
        holds(s2, t.0, t.1 - 1, heads.remove(start(dir_bytes(s0.owned(), t.0), t.2))),
        shrank_tree(s2, s0, t.0, t.1, t.1 - 1),
{
    let (dir, leaves, k) = t;
    let d0 = dir_bytes(s0.owned(), dir);
    let base = leaf_base(d0, k);
    lemma_leaf_base(d0, k);
    assert(base != dir);
    lemma_pages_apart(base, dir);
    assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s2.owned().contains_key(a) && s2.owned()[a] == s1.owned()[a] by {
        assert(s0.owned().dom().contains(a));
        assert(!range(base as nat, PAGE as nat).contains(a));
    }
    lemma_dir_kept(s2.owned(), s1.owned(), dir);
    let d2 = dir_bytes(s2.owned(), dir);
    let f = start(d0, k);
    let later = heads.remove(f);
    let n = leaves - 1;
    lemma_start(d0, k, leaves);
    lemma_start(d0, k + 1, leaves);
    assert forall|m: int| 0 <= m < n implies #[trigger] same_leaf(d2, m, d0, up(k, m)) by {
        if m < k {
            assert(same_leaf(d2, m, d0, m));
        } else {
            assert(same_leaf(d2, m, d0, m + 1));
        }
    }
    assert forall|m: int| 0 <= m < k implies #[trigger] leaf_count(d2, m) == leaf_count(d0, m) by {
        assert(same_leaf(d2, m, d0, up(k, m)));
    }
    lemma_start_same(d0, d2, k);
    assert forall|j: int| k < j <= n implies #[trigger] leaf_count(d0, j) == leaf_count(d2, j - 1) by {
        assert(same_leaf(d2, j - 1, d0, up(k, j - 1)));
    }
    lemma_start_shifted(d2, d0, k, 1, n);
    assert forall|m: int| 0 <= m < n implies {
        &&& #[trigger] entries(s2, leaf_base(d2, m), leaf_heads(d2, later, m))
        &&& leaf_rank(d2, m) == rank_of(later[start(d2, m)].spec_key())
    } by {
        if m < k {
            lemma_start_same(d0, d2, m);
        } else {
            lemma_start_shifted(d2, d0, k, 1, m);
        }
        lemma_dropped_leaf(s0, s1, s2, t, heads, m);
    }
    assert forall|m: int| 0 <= m < n implies #[trigger] leaf_rank(d2, m) == rank_of(later[start(d2, m)].spec_key()) by {
        assert(entries(s2, leaf_base(d2, m), leaf_heads(d2, later, m)));
    }
    assert(leaves_ok(s2.owned(), dir, d2, n)) by {
        assert forall|m: int| 0 <= m < n implies {
            &&& 1 <= #[trigger] leaf_count(d2, m) <= MOST
            &&& leaf_base(d2, m) != dir
            &&& crate::store::owned(s2.owned(), leaf_base(d2, m), PAGE as int)
        } by {
            let u = up(k, m);
            assert(same_leaf(d2, m, d0, u));
            assert(1 <= leaf_count(d0, u));
            lemma_leaf_page_kept(s2, s1, s0, t, u);
            assert forall|a: nat| leaf_base(d0, u) <= a < leaf_base(d0, u) + PAGE implies #[trigger] s2.owned().dom().contains(a) by {
                assert(s2.owned().contains_key(a));
            }
        }
        assert forall|m: int, j: int| 0 <= m < j < n implies #[trigger] leaf_base(d2, m) != #[trigger] leaf_base(d2, j) by {
            assert(same_leaf(d2, m, d0, up(k, m)));
            assert(same_leaf(d2, j, d0, up(k, j)));
            assert(leaf_base(d0, up(k, m)) != leaf_base(d0, up(k, j)));
        }
    }
    assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s2.owned().dom().contains(a) by {
        assert(s2.owned().contains_key(a));
    }
    assert(dir_ok(s2, dir, n));
    assert(ordered(later)) by {
        assert forall|x: int, y: int| 0 <= x < y < later.len()
            implies #[trigger] rank_of(later[x].spec_key()) < #[trigger] rank_of(later[y].spec_key()) by {
            let (a, b) = (if x < f { x } else { x + 1 }, if y < f { y } else { y + 1 });
            assert(rank_of(heads[a].spec_key()) < rank_of(heads[b].spec_key()));
        }
    }
    assert forall|a: int| #[trigger] in_leaves(d2, n, a) implies in_leaves(d0, leaves, a) by {
        let j = choose|j: int| 0 <= j < n && #[trigger] leaf_base(d2, j) <= a < leaf_base(d2, j) + PAGE;
        assert(same_leaf(d2, j, d0, up(k, j)));
        assert(leaf_base(d0, up(k, j)) <= a < leaf_base(d0, up(k, j)) + PAGE);
    }
    assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !in_tree(s0.owned(), dir, leaves, a as int)
        implies s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a] by {
        assert(!(base <= a < base + PAGE)) by {
            if base <= a < base + PAGE {
                assert(in_leaves(d0, leaves, a as int));
            }
        }
        assert(!range(base as nat, PAGE as nat).contains(a));
    }
    assert forall|a: int| #[trigger] in_tree(s2.owned(), dir, n, a) implies in_tree(s0.owned(), dir, leaves, a) by {
        if !(dir <= a < dir + PAGE) {
            assert(in_leaves(d2, n, a));
        }
    }
}

} // verus!
