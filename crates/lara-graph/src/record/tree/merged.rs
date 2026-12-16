//! Why a tree still holds its heads after a leaf's heads moved onto the end of the leaf before
//! it, and the emptied leaf went.

use super::grow::{lemma_entries_of, lemma_in_page, lemma_leaf_kept, lemma_other_page};
use super::model::{
    dir_bytes, dir_ok, holds, in_leaves, in_tree, leaf_base, leaf_count, leaf_heads, leaf_rank,
    leaves_ok, lemma_dir_kept, lemma_leaf_base, lemma_pages_apart, lemma_start, lemma_start_same,
    lemma_start_shifted, same_leaf, start,
};
use super::taken::{shrank_tree, up};
use crate::bucket::{FULL, Head, Slot};
use crate::record::{MOST, STRIDE, entries};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of, range};
use vstd::prelude::*;

verus! {

/// The directory `d1` is `d0` with leaf `k + 1`, of `n.1` heads, put onto the end of leaf `k`, of
/// `n.0`, among `leaves` leaves.
pub(crate) open spec fn merged_dir(d1: Seq<u8>, d0: Seq<u8>, k: int, leaves: int, n: (int, int)) -> bool {
    &&& forall|m: int| 0 <= m < k ==> #[trigger] same_leaf(d1, m, d0, m)
    &&& leaf_count(d1, k) == n.0 + n.1
    &&& leaf_base(d1, k) == leaf_base(d0, k)
    &&& leaf_rank(d1, k) == leaf_rank(d0, k)
    &&& forall|m: int| k < m < leaves - 1 ==> #[trigger] same_leaf(d1, m, d0, m + 1)
}

/// The bytes of a merge: `s1` is `s0` with the `t.4` entries at `t.2` copied to after the `t.3`
/// at `t.1`; `s2` changed `s1` only in the directory at `t.0`; `s3` is `s2` without the page at
/// `t.2`.
pub(crate) open spec fn merged_bytes<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, s3: &Store<M>, t: (int, int, int, int, int)) -> bool {
    let (dir, lb, rb, cl, cr) = t;
    &&& s1.owned().dom() == s0.owned().dom()
    &&& forall|j: int| 0 <= j < cr ==> #[trigger] bytes_of(s1.owned(), (lb + STRIDE * (cl + j)) as nat, FULL as nat)
        == bytes_of(s0.owned(), (rb + STRIDE * j) as nat, FULL as nat)
    &&& forall|a: nat| s0.owned().contains_key(a) && !(lb + STRIDE * cl <= a < lb + STRIDE * (cl + cr))
        ==> #[trigger] s1.owned()[a] == s0.owned()[a]
    &&& s2.owned().dom() == s1.owned().dom()
    &&& forall|a: nat| s1.owned().contains_key(a) && !(dir <= a < dir + PAGE) ==> #[trigger] s2.owned()[a] == s1.owned()[a]
    &&& s3.owned() == s2.owned().remove_keys(range(rb as nat, PAGE as nat))
}

/// A byte of a page of the tree's but the two merged and the directory is as it was.
proof fn lemma_page_kept<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, s3: &Store<M>, t: (int, int, int, int, int), base: int)
    requires
        merged_bytes(s0, s1, s2, s3, t),
        0 <= t.0 && 0 <= t.1 && 0 <= t.2 && 0 <= base,
        t.0 % PAGE as int == 0 && t.1 % PAGE as int == 0 && t.2 % PAGE as int == 0 && base % PAGE as int == 0,
        base != t.0 && base != t.1 && base != t.2,
        0 <= t.3 && 0 <= t.4 && STRIDE * (t.3 + t.4) <= PAGE,
        forall|a: nat| base <= a < base + PAGE ==> #[trigger] s0.owned().dom().contains(a),
    ensures
        forall|a: nat| base <= a < base + PAGE ==> #[trigger] s3.owned().contains_key(a) && s3.owned()[a] == s0.owned()[a],
{
    lemma_other_page(base, t.1, t.0);
    lemma_pages_apart(base, t.2);
    assert forall|a: nat| base <= a < base + PAGE implies #[trigger] s3.owned().contains_key(a) && s3.owned()[a] == s0.owned()[a] by {
        assert(s0.owned().dom().contains(a));
        assert(!range(t.2 as nat, PAGE as nat).contains(a));
    }
}

/// The merged leaf, `t.2` of the directory at `t.0`, holds its heads and those of the leaf after
/// it, in order.
#[verifier::spinoff_prover]
proof fn lemma_merged_leaf<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, s3: &Store<M>, t: (int, int, int), heads: Seq<Head>)
    requires
        holds(s0, t.0, t.1, heads),
        0 <= t.2 && t.2 + 1 < t.1,
        leaf_count(dir_bytes(s0.owned(), t.0), t.2) + leaf_count(dir_bytes(s0.owned(), t.0), t.2 + 1) <= MOST,
        merged_bytes(s0, s1, s2, s3, (t.0, leaf_base(dir_bytes(s0.owned(), t.0), t.2), leaf_base(dir_bytes(s0.owned(), t.0), t.2 + 1),
            leaf_count(dir_bytes(s0.owned(), t.0), t.2), leaf_count(dir_bytes(s0.owned(), t.0), t.2 + 1))),
    ensures
        entries(s3, leaf_base(dir_bytes(s0.owned(), t.0), t.2), heads.subrange(start(dir_bytes(s0.owned(), t.0), t.2),
            start(dir_bytes(s0.owned(), t.0), t.2) + leaf_count(dir_bytes(s0.owned(), t.0), t.2) + leaf_count(dir_bytes(s0.owned(), t.0), t.2 + 1))),
{
    let (dir, leaves, k) = t;
    let d0 = dir_bytes(s0.owned(), dir);
    let lb = leaf_base(d0, k);
    let rb = leaf_base(d0, k + 1);
    let cl = leaf_count(d0, k);
    let cr = leaf_count(d0, k + 1);
    let f = start(d0, k);
    let hs = heads.subrange(f, f + cl + cr);
    lemma_start(d0, k, leaves);
    lemma_start(d0, k + 1, leaves);
    lemma_start(d0, k + 2, leaves);
    lemma_leaf_base(d0, k);
    lemma_leaf_base(d0, k + 1);
    assert(lb != rb);
    assert(lb != dir && rb != dir);
    lemma_pages_apart(lb, rb);
    lemma_pages_apart(lb, dir);
    lemma_in_page(cl + cr);
    let left = leaf_heads(d0, heads, k);
    let right = leaf_heads(d0, heads, k + 1);
    assert(entries(s0, lb, left));
    assert(entries(s0, rb, right));
    assert forall|a: nat| lb <= a < lb + PAGE implies #[trigger] s0.owned().dom().contains(a) by {
        assert(crate::store::owned(s0.owned(), lb, PAGE as int));
    }
    assert forall|j: int| 0 <= j < hs.len() implies {
        &&& s3.owns(lb + STRIDE * j, FULL as int)
        &&& #[trigger] hs[j].fits(Slot::Full)
        &&& hs[j].written(Slot::Full, bytes_of(s3.owned(), (lb + STRIDE * j) as nat, FULL as nat))
    } by {
        lemma_in_page(j);
        let at = lb + STRIDE * j;
        assert forall|a: nat| at <= a < at + FULL implies #[trigger] s3.owned().contains_key(a)
            && s3.owned()[a] == s1.owned()[a] by {
            assert(s0.owned().dom().contains(a));
            assert(!range(rb as nat, PAGE as nat).contains(a));
        }
        crate::record::lemma_kept(s3.owned(), s1.owned(), at as nat, FULL as nat);
        assert forall|a: nat| at <= a < at + FULL implies #[trigger] s3.owned().dom().contains(a) by {
            assert(s3.owned().contains_key(a));
        }
        if j < cl {
            assert(hs[j] == left[j]);
            assert(left[j].fits(Slot::Full));
            assert(STRIDE * j + FULL <= STRIDE * cl) by (nonlinear_arith)
                requires j < cl;
            assert forall|a: nat| at <= a < at + FULL implies #[trigger] s0.owned().contains_key(a)
                && s1.owned()[a] == s0.owned()[a] by {
                assert(s0.owned().dom().contains(a));
            }
            crate::record::lemma_kept(s1.owned(), s0.owned(), at as nat, FULL as nat);
        } else {
            let i = j - cl;
            assert(hs[j] == right[i]);
            assert(right[i].fits(Slot::Full));
            assert(bytes_of(s1.owned(), (lb + STRIDE * (cl + i)) as nat, FULL as nat)
                == bytes_of(s0.owned(), (rb + STRIDE * i) as nat, FULL as nat));
        }
    }
    lemma_entries_of(s3, lb, hs);
}

/// A leaf other than the merged one holds what it did.
#[verifier::spinoff_prover]
proof fn lemma_merged_other<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, s3: &Store<M>, t: (int, int, int), heads: Seq<Head>, u: int)
    requires
        holds(s0, t.0, t.1, heads),
        0 <= t.2 && t.2 + 1 < t.1,
        leaf_count(dir_bytes(s0.owned(), t.0), t.2) + leaf_count(dir_bytes(s0.owned(), t.0), t.2 + 1) <= MOST,
        merged_bytes(s0, s1, s2, s3, (t.0, leaf_base(dir_bytes(s0.owned(), t.0), t.2), leaf_base(dir_bytes(s0.owned(), t.0), t.2 + 1),
            leaf_count(dir_bytes(s0.owned(), t.0), t.2), leaf_count(dir_bytes(s0.owned(), t.0), t.2 + 1))),
        0 <= u < t.1,
        u != t.2 && u != t.2 + 1,
    ensures
        entries(s3, leaf_base(dir_bytes(s0.owned(), t.0), u), leaf_heads(dir_bytes(s0.owned(), t.0), heads, u)),
        forall|a: nat| leaf_base(dir_bytes(s0.owned(), t.0), u) <= a < leaf_base(dir_bytes(s0.owned(), t.0), u) + PAGE
            ==> #[trigger] s3.owned().contains_key(a) && s3.owned()[a] == s0.owned()[a],
{
    let (dir, leaves, k) = t;
    let d0 = dir_bytes(s0.owned(), dir);
    lemma_leaf_base(d0, k);
    lemma_leaf_base(d0, k + 1);
    lemma_leaf_base(d0, u);
    assert(1 <= leaf_count(d0, u) && 1 <= leaf_count(d0, k) && 1 <= leaf_count(d0, k + 1));
    assert(leaf_base(d0, u) != leaf_base(d0, k));
    assert(leaf_base(d0, u) != leaf_base(d0, k + 1));
    assert forall|a: nat| leaf_base(d0, u) <= a < leaf_base(d0, u) + PAGE implies #[trigger] s0.owned().dom().contains(a) by {
        assert(crate::store::owned(s0.owned(), leaf_base(d0, u), PAGE as int));
    }
    lemma_page_kept(s0, s1, s2, s3, (dir, leaf_base(d0, k), leaf_base(d0, k + 1), leaf_count(d0, k), leaf_count(d0, k + 1)), leaf_base(d0, u));
    lemma_start(d0, u, leaves);
    lemma_start(d0, u + 1, leaves);
    assert(heads.subrange(start(d0, u), start(d0, u) + leaf_count(d0, u)) =~= leaf_heads(d0, heads, u));
    lemma_leaf_kept(s3, s0, (dir, leaves), heads, u, u, heads, 0);
}

/// After leaf `t.2 + 1`'s heads were copied onto the end of leaf `t.2`, the directory counted them
/// there and closed the emptied leaf's entry over, and its page went back, the tree of one leaf
/// fewer holds the same heads.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_merged<M: Memory>(s0: &Store<M>, s1: &Store<M>, s2: &Store<M>, s3: &Store<M>, t: (int, int, int), heads: Seq<Head>)
    requires
        holds(s0, t.0, t.1, heads),
        0 <= t.2 && t.2 + 1 < t.1,
        leaf_count(dir_bytes(s0.owned(), t.0), t.2) + leaf_count(dir_bytes(s0.owned(), t.0), t.2 + 1) <= MOST,
        merged_bytes(s0, s1, s2, s3, (t.0, leaf_base(dir_bytes(s0.owned(), t.0), t.2), leaf_base(dir_bytes(s0.owned(), t.0), t.2 + 1),
            leaf_count(dir_bytes(s0.owned(), t.0), t.2), leaf_count(dir_bytes(s0.owned(), t.0), t.2 + 1))),
        merged_dir(dir_bytes(s2.owned(), t.0), dir_bytes(s0.owned(), t.0), t.2, t.1,
            (leaf_count(dir_bytes(s0.owned(), t.0), t.2), leaf_count(dir_bytes(s0.owned(), t.0), t.2 + 1))),
    ensures
        holds(s3, t.0, t.1 - 1, heads),
        shrank_tree(s3, s0, t.0, t.1, t.1 - 1),
{
    let (dir, leaves, k) = t;
    let d0 = dir_bytes(s0.owned(), dir);
    let lb = leaf_base(d0, k);
    let rb = leaf_base(d0, k + 1);
    let cl = leaf_count(d0, k);
    let cr = leaf_count(d0, k + 1);
    let n = leaves - 1;
    lemma_leaf_base(d0, k);
    lemma_leaf_base(d0, k + 1);
    assert(1 <= cl && 1 <= cr);
    assert(rb != dir && lb != rb);
    lemma_pages_apart(rb, dir);
    assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s3.owned().contains_key(a) && s3.owned()[a] == s2.owned()[a] by {
        assert(crate::store::owned(s0.owned(), dir, PAGE as int));
        assert(s0.owned().dom().contains(a));
        assert(!range(rb as nat, PAGE as nat).contains(a));
    }
    lemma_dir_kept(s3.owned(), s2.owned(), dir);
    let d3 = dir_bytes(s3.owned(), dir);
    lemma_start(d0, k, leaves);
    lemma_start(d0, k + 1, leaves);
    lemma_start(d0, k + 2, leaves);
    // Leaf `m` of `d3`, but `k`, is leaf `up(k + 1, m)` of `d0`.
    assert forall|m: int| 0 <= m < n && m != k implies #[trigger] same_leaf(d3, m, d0, up(k + 1, m)) by {
        if m < k {
            assert(same_leaf(d3, m, d0, m));
        } else {
            assert(same_leaf(d3, m, d0, m + 1));
        }
    }
    assert forall|m: int| 0 <= m < k implies #[trigger] leaf_count(d3, m) == leaf_count(d0, m) by {
        assert(same_leaf(d3, m, d0, up(k + 1, m)));
    }
    lemma_start_same(d0, d3, k);
    assert(start(d3, k + 1) == start(d0, k + 2));
    assert forall|j: int| k + 1 < j <= n implies #[trigger] leaf_count(d0, j) == leaf_count(d3, j - 1) by {
        assert(same_leaf(d3, j - 1, d0, up(k + 1, j - 1)));
    }
    lemma_start_shifted(d3, d0, k + 1, 0, n);
    lemma_merged_leaf(s0, s1, s2, s3, t, heads);
    assert forall|m: int| 0 <= m < n implies {
        &&& #[trigger] entries(s3, leaf_base(d3, m), leaf_heads(d3, heads, m))
        &&& leaf_rank(d3, m) == crate::record::rank_of(heads[start(d3, m)].spec_key())
    } by {
        if m == k {
            assert(leaf_heads(d3, heads, m) =~= heads.subrange(start(d0, k), start(d0, k) + cl + cr));
            assert(leaf_rank(d0, k) == crate::record::rank_of(heads[start(d0, k)].spec_key()));
        } else {
            let u = up(k + 1, m);
            assert(same_leaf(d3, m, d0, u));
            if m < k {
                lemma_start_same(d0, d3, m);
            } else {
                lemma_start_shifted(d3, d0, k + 1, 0, m);
            }
            lemma_merged_other(s0, s1, s2, s3, t, heads, u);
            assert(leaf_heads(d3, heads, m) =~= leaf_heads(d0, heads, u));
            assert(leaf_rank(d0, u) == crate::record::rank_of(heads[start(d0, u)].spec_key()));
        }
    }
    assert forall|m: int| 0 <= m < n implies #[trigger] leaf_rank(d3, m) == crate::record::rank_of(heads[start(d3, m)].spec_key()) by {
        assert(entries(s3, leaf_base(d3, m), leaf_heads(d3, heads, m)));
    }
    assert(leaves_ok(s3.owned(), dir, d3, n)) by {
        assert forall|m: int| 0 <= m < n implies {
            &&& 1 <= #[trigger] leaf_count(d3, m) <= MOST
            &&& leaf_base(d3, m) != dir
            &&& crate::store::owned(s3.owned(), leaf_base(d3, m), PAGE as int)
        } by {
            if m == k {
                assert forall|a: nat| lb <= a < lb + PAGE implies #[trigger] s3.owned().dom().contains(a) by {
                    assert(crate::store::owned(s0.owned(), lb, PAGE as int));
                    assert(s0.owned().dom().contains(a));
                    lemma_pages_apart(lb, rb);
                    assert(!range(rb as nat, PAGE as nat).contains(a));
                }
            } else {
                let u = up(k + 1, m);
                assert(same_leaf(d3, m, d0, u));
                assert(1 <= leaf_count(d0, u));
                lemma_merged_other(s0, s1, s2, s3, t, heads, u);
                assert forall|a: nat| leaf_base(d0, u) <= a < leaf_base(d0, u) + PAGE implies #[trigger] s3.owned().dom().contains(a) by {
                    assert(s3.owned().contains_key(a));
                }
            }
        }
        assert forall|m: int, j: int| 0 <= m < j < n implies #[trigger] leaf_base(d3, m) != #[trigger] leaf_base(d3, j) by {
            if m != k {
                assert(same_leaf(d3, m, d0, up(k + 1, m)));
            }
            if j != k {
                assert(same_leaf(d3, j, d0, up(k + 1, j)));
            }
            let (x, y) = (if m == k { k } else { up(k + 1, m) }, if j == k { k } else { up(k + 1, j) });
            assert(leaf_base(d0, x) != leaf_base(d0, y));
        }
    }
    assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s3.owned().dom().contains(a) by {
        assert(s3.owned().contains_key(a));
    }
    assert(dir_ok(s3, dir, n));
    assert(start(d3, n) == heads.len()) by {
        if k + 1 < n {
            lemma_start_shifted(d3, d0, k + 1, 0, n - 1);
        }
    }
    assert forall|a: int| #[trigger] in_leaves(d3, n, a) implies in_leaves(d0, leaves, a) by {
        let j = choose|j: int| 0 <= j < n && #[trigger] leaf_base(d3, j) <= a < leaf_base(d3, j) + PAGE;
        if j == k {
            assert(leaf_base(d0, k) <= a < leaf_base(d0, k) + PAGE);
        } else {
            assert(same_leaf(d3, j, d0, up(k + 1, j)));
            assert(leaf_base(d0, up(k + 1, j)) <= a < leaf_base(d0, up(k + 1, j)) + PAGE);
        }
    }
    assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !in_tree(s0.owned(), dir, leaves, a as int)
        implies s3.owned().contains_key(a) && s3.owned()[a] == s0.owned()[a] by {
        assert(!(lb <= a < lb + PAGE)) by {
            if lb <= a < lb + PAGE {
                assert(in_leaves(d0, leaves, a as int));
            }
        }
        assert(!(rb <= a < rb + PAGE)) by {
            if rb <= a < rb + PAGE {
                assert(in_leaves(d0, leaves, a as int));
            }
        }
        lemma_in_page(cl + cr);
        assert(!range(rb as nat, PAGE as nat).contains(a));
    }
    assert forall|a: int| #[trigger] in_tree(s3.owned(), dir, n, a) implies in_tree(s0.owned(), dir, leaves, a) by {
        if !(dir <= a < dir + PAGE) {
            assert(in_leaves(d3, n, a));
        }
    }
}

} // verus!
