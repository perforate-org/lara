//! What a tree of leaves holds: the directory's entries, where each leaf's heads start, and the
//! heads written in the leaves in key order.

use super::{LEAVES, TREE};
use crate::bucket::{FULL, Head, Place};
use crate::record::{MOST, STRIDE, entries, entry_at, ordered, rank_of};
use crate::store::le::{u32_of, window};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of, owned};
use vstd::prelude::*;

verus! {

/// The first word of leaf `k`'s entry in the directory `d`: the rank of its first head, and how
/// many heads it holds in the top byte.
pub(crate) open spec fn leaf_word(d: Seq<u8>, k: int) -> u32 {
    u32_of(window(d, 8 * k, 4))
}

/// The page number of leaf `k` of the directory `d`.
pub(crate) open spec fn leaf_page(d: Seq<u8>, k: int) -> u32 {
    u32_of(window(d, 8 * k + 4, 4))
}

/// The rank of the first head of leaf `k` of the directory `d`.
pub(crate) open spec fn leaf_rank(d: Seq<u8>, k: int) -> int {
    (leaf_word(d, k) & 0xFF_FFFF) as int
}

/// How many heads leaf `k` of the directory `d` holds.
pub(crate) open spec fn leaf_count(d: Seq<u8>, k: int) -> int {
    (leaf_word(d, k) >> 24u32) as int
}

/// Where leaf `k` of the directory `d` is.
pub(crate) open spec fn leaf_base(d: Seq<u8>, k: int) -> int {
    leaf_page(d, k) * PAGE
}

/// Leaf `k` of `d1` is leaf `j` of `d2`.
pub(crate) open spec fn same_leaf(d1: Seq<u8>, k: int, d2: Seq<u8>, j: int) -> bool {
    leaf_word(d1, k) == leaf_word(d2, j) && leaf_page(d1, k) == leaf_page(d2, j)
}

/// How many heads the first `k` leaves of the directory `d` hold: where leaf `k`'s start.
pub(crate) open spec fn start(d: Seq<u8>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        start(d, k - 1) + leaf_count(d, k - 1)
    }
}

/// The heads of `heads` that leaf `k` of the directory `d` holds.
pub(crate) open spec fn leaf_heads(d: Seq<u8>, heads: Seq<Head>, k: int) -> Seq<Head> {
    heads.subrange(start(d, k), start(d, k) + leaf_count(d, k))
}

/// The places of leaf `k`'s heads.
pub(crate) open spec fn leaf_places(d: Seq<u8>, k: int) -> Seq<Place> {
    Seq::new(leaf_count(d, k) as nat, |j: int| entry_at(leaf_base(d, k), j))
}

/// The places of the heads of the first `k` leaves of the directory `d`, in order.
pub(crate) open spec fn tree_places(d: Seq<u8>, k: int) -> Seq<Place>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        tree_places(d, k - 1) + leaf_places(d, k - 1)
    }
}

/// Whether `a` is in one of the first `k` leaves of the directory `d`.
pub(crate) open spec fn in_leaves(d: Seq<u8>, k: int, a: int) -> bool {
    exists|j: int| 0 <= j < k && #[trigger] leaf_base(d, j) <= a < leaf_base(d, j) + PAGE
}

/// The directory at `dir`, as `map` holds it.
pub(crate) open spec fn dir_bytes(map: Map<nat, u8>, dir: int) -> Seq<u8> {
    bytes_of(map, dir as nat, PAGE as nat)
}

/// The `leaves` leaves of the directory `d` hold from one to [`MOST`] heads each, on pages of
/// their own besides `dir`, which `map` has.
pub(crate) open spec fn leaves_ok(map: Map<nat, u8>, dir: int, d: Seq<u8>, leaves: int) -> bool {
    &&& d.len() == PAGE
    &&& 1 <= leaves <= LEAVES
    &&& forall|k: int| 0 <= k < leaves ==> {
        &&& 1 <= #[trigger] leaf_count(d, k) <= MOST
        &&& leaf_base(d, k) != dir
        &&& owned(map, leaf_base(d, k), PAGE as int)
    }
    &&& forall|k: int, j: int| 0 <= k < j < leaves ==> #[trigger] leaf_base(d, k) != #[trigger] leaf_base(d, j)
}

/// The directory at `dir`, a page the graph owns, names `leaves` leaves.
pub(crate) open spec fn dir_ok<M: Memory>(store: &Store<M>, dir: int, leaves: int) -> bool {
    &&& 0 <= dir
    &&& dir % PAGE as int == 0
    &&& store.owns(dir, PAGE as int)
    &&& leaves_ok(store.owned(), dir, dir_bytes(store.owned(), dir), leaves)
}

/// The tree whose directory is at `dir`, of `leaves` leaves, holds `heads`: each leaf the next of
/// them, in rising order, and the directory names the rank of each leaf's first.
pub(crate) open spec fn holds<M: Memory>(store: &Store<M>, dir: int, leaves: int, heads: Seq<Head>) -> bool {
    let d = dir_bytes(store.owned(), dir);
    &&& dir_ok(store, dir, leaves)
    &&& start(d, leaves) == heads.len()
    &&& forall|k: int| 0 <= k < leaves ==> #[trigger] entries(store, leaf_base(d, k), leaf_heads(d, heads, k))
    &&& ordered(heads)
    &&& forall|k: int| 0 <= k < leaves ==> #[trigger] leaf_rank(d, k) == rank_of(heads[start(d, k)].spec_key())
}

/// Leaves start after those before them, and the places of the first `k` are as many as they
/// hold.
pub(crate) proof fn lemma_start(d: Seq<u8>, j: int, k: int)
    requires
        0 <= j <= k,
    ensures
        0 <= start(d, j) <= start(d, k),
        tree_places(d, k).len() == start(d, k),
    decreases k,
{
    if k > 0 {
        if j < k {
            lemma_start(d, j, k - 1);
        } else {
            lemma_start(d, 0, k - 1);
        }
        assert(leaf_count(d, k - 1) >= 0);
    }
}

/// Leaves of at most [`MOST`] heads each hold at most [`MOST`] times as many.
pub(crate) proof fn lemma_start_most(d: Seq<u8>, k: int)
    requires
        0 <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] leaf_count(d, j) <= MOST,
    ensures
        start(d, k) <= MOST * k,
    decreases k,
{
    if k > 0 {
        lemma_start_most(d, k - 1);
    }
}

/// Leaves of one head at least start later than those before them.
pub(crate) proof fn lemma_start_rises(d: Seq<u8>, j: int, k: int)
    requires
        0 <= j < k,
        leaf_count(d, j) >= 1,
    ensures
        start(d, j) < start(d, j + 1) <= start(d, k),
{
    lemma_start(d, j + 1, k);
}

/// Leaves of `d2` from `b` on, holding as many as those of `d1`, start `c` later when leaf `b`
/// does.
pub(crate) proof fn lemma_start_plus(d1: Seq<u8>, d2: Seq<u8>, b: int, c: int, m: int)
    requires
        0 <= b <= m,
        start(d2, b) == start(d1, b) + c,
        forall|j: int| b <= j < m ==> #[trigger] leaf_count(d2, j) == leaf_count(d1, j),
    ensures
        start(d2, m) == start(d1, m) + c,
    decreases m - b,
{
    if m > b {
        lemma_start_plus(d1, d2, b, c, m - 1);
        assert(leaf_count(d2, m - 1) == leaf_count(d1, m - 1));
    }
}

/// Directories whose first `k` leaves hold as many heads start them alike.
pub(crate) proof fn lemma_start_same(d1: Seq<u8>, d2: Seq<u8>, k: int)
    requires
        0 <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] leaf_count(d2, j) == leaf_count(d1, j),
    ensures
        start(d1, k) == start(d2, k),
{
    lemma_start_plus(d1, d2, 0, 0, k);
}

/// Leaves of `d2` from `b + 1` on, holding as many as those of `d1` from `b` on, start `c` later
/// when leaf `b + 1` does.
pub(crate) proof fn lemma_start_shifted(d1: Seq<u8>, d2: Seq<u8>, b: int, c: int, m: int)
    requires
        0 <= b <= m,
        start(d2, b + 1) == start(d1, b) + c,
        forall|j: int| b < j <= m ==> #[trigger] leaf_count(d2, j) == leaf_count(d1, j - 1),
    ensures
        start(d2, m + 1) == start(d1, m) + c,
    decreases m - b,
{
    if m > b {
        lemma_start_shifted(d1, d2, b, c, m - 1);
        assert(leaf_count(d2, m) == leaf_count(d1, m - 1));
    }
}

/// Head `j` of leaf `k` is at place `start(d, k) + j` of the tree.
pub(crate) proof fn lemma_tree_entry(d: Seq<u8>, n: int, k: int, j: int)
    requires
        0 <= k < n,
        0 <= j < leaf_count(d, k),
    ensures
        start(d, k) + j < start(d, n),
        tree_places(d, n)[start(d, k) + j] == entry_at(leaf_base(d, k), j),
    decreases n,
{
    lemma_start(d, 0, n - 1);
    lemma_start(d, k, n - 1);
    if k == n - 1 {
        assert(tree_places(d, n)[start(d, k) + j] == leaf_places(d, k)[j]);
    } else {
        lemma_tree_entry(d, n - 1, k, j);
        lemma_start(d, k + 1, n - 1);
    }
}

/// Place `g` of a tree is head `j` of its leaf `k`.
pub(crate) proof fn lemma_tree_at(d: Seq<u8>, n: int, g: int) -> (kj: (int, int))
    requires
        0 <= n,
        0 <= g < start(d, n),
    ensures
        0 <= kj.0 < n,
        0 <= kj.1 < leaf_count(d, kj.0),
        g == start(d, kj.0) + kj.1,
        tree_places(d, n)[g] == entry_at(leaf_base(d, kj.0), kj.1),
    decreases n,
{
    lemma_start(d, 0, n - 1);
    if g < start(d, n - 1) {
        let kj = lemma_tree_at(d, n - 1, g);
        lemma_tree_entry(d, n, kj.0, kj.1);
        kj
    } else {
        let kj = (n - 1, g - start(d, n - 1));
        lemma_tree_entry(d, n, kj.0, kj.1);
        kj
    }
}

/// Distinct pages share no byte.
pub(crate) proof fn lemma_pages_apart(a: int, b: int)
    requires
        0 <= a,
        0 <= b,
        a % PAGE as int == 0,
        b % PAGE as int == 0,
        a != b,
    ensures
        a + PAGE <= b || b + PAGE <= a,
{
    assert(a + PAGE <= b || b + PAGE <= a) by (nonlinear_arith)
        requires a % 4096 == 0, b % 4096 == 0, a != b, 0 <= a, 0 <= b;
}

/// A leaf's page lies on a page boundary.
pub(crate) proof fn lemma_leaf_base(d: Seq<u8>, k: int)
    ensures
        leaf_base(d, k) % PAGE as int == 0,
        0 <= leaf_base(d, k),
        leaf_base(d, k) + PAGE <= 0x1000_0000_0000,
{
    let p = leaf_page(d, k) as int;
    assert(0 <= p <= u32::MAX);
    assert((p * 4096) % 4096 == 0) by (nonlinear_arith);
    assert(0 <= p * 4096 && p * 4096 + 4096 <= 0x1000_0000_0000) by (nonlinear_arith)
        requires 0 <= p <= 0xFFFF_FFFF;
}

/// The first heads of the leaves of a tree rise with the leaves.
pub(crate) proof fn lemma_leaf_rises<M: Memory>(store: &Store<M>, dir: int, leaves: int, heads: Seq<Head>, j: int, k: int)
    requires
        holds(store, dir, leaves, heads),
        0 <= j < k < leaves,
    ensures
        start(dir_bytes(store.owned(), dir), j) < start(dir_bytes(store.owned(), dir), k),
        leaf_rank(dir_bytes(store.owned(), dir), j) < leaf_rank(dir_bytes(store.owned(), dir), k),
{
    let d = dir_bytes(store.owned(), dir);
    assert(leaf_count(d, j) >= 1);
    assert(leaf_count(d, k) >= 1);
    lemma_start_rises(d, j, k);
    lemma_start_rises(d, k, leaves);
    assert(leaf_rank(d, j) == rank_of(heads[start(d, j)].spec_key()));
    assert(leaf_rank(d, k) == rank_of(heads[start(d, k)].spec_key()));
    lemma_start(d, j, k);
    let (a, b) = (start(d, j), start(d, k));
    assert(0 <= a < b < heads.len());
    assert(rank_of(heads[a].spec_key()) < rank_of(heads[b].spec_key()));
}

/// Where a tree's head `g` is: an entry of its leaf, which the graph owns, holding the head.
pub(crate) proof fn lemma_holds_at<M: Memory>(store: &Store<M>, dir: int, leaves: int, heads: Seq<Head>, g: int) -> (kj: (int, int))
    requires
        holds(store, dir, leaves, heads),
        0 <= g < heads.len(),
    ensures
        0 <= kj.0 < leaves,
        0 <= kj.1 < leaf_count(dir_bytes(store.owned(), dir), kj.0),
        g == start(dir_bytes(store.owned(), dir), kj.0) + kj.1,
        tree_places(dir_bytes(store.owned(), dir), leaves)[g]
            == entry_at(leaf_base(dir_bytes(store.owned(), dir), kj.0), kj.1),
        store.owns(leaf_base(dir_bytes(store.owned(), dir), kj.0) + STRIDE * kj.1, FULL as int),
        heads[g].fits(crate::bucket::Slot::Full),
        heads[g].written(crate::bucket::Slot::Full,
            bytes_of(store.owned(), (leaf_base(dir_bytes(store.owned(), dir), kj.0) + STRIDE * kj.1) as nat, FULL as nat)),
        leaf_base(dir_bytes(store.owned(), dir), kj.0) + STRIDE * kj.1 + FULL
            <= leaf_base(dir_bytes(store.owned(), dir), kj.0) + PAGE,
{
    let d = dir_bytes(store.owned(), dir);
    let kj = lemma_tree_at(d, leaves, g);
    let k = kj.0;
    let j = kj.1;
    assert(entries(store, leaf_base(d, k), leaf_heads(d, heads, k)));
    lemma_start(d, k, leaves);
    lemma_start(d, k + 1, leaves);
    assert(leaf_heads(d, heads, k)[j] == heads[g]);
    assert(STRIDE * j + FULL <= PAGE) by (nonlinear_arith)
        requires 0 <= j < 170;
    kj
}

/// A store changed only at the bytes from `lo` to `hi`, which owns what it did.
pub(crate) open spec fn wrote_within<M: Memory>(after: &Store<M>, before: &Store<M>, lo: int, hi: int) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.spare() == before.spare()
    &&& after.nodes() == before.nodes()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& after.owned().dom() == before.owned().dom()
    &&& forall|a: nat| before.owned().contains_key(a) && !(lo <= a < hi) ==> #[trigger] after.owned()[a] == before.owned()[a]
}

/// A tree holds what it held in a store of the same bytes.
pub(crate) proof fn lemma_holds_same<M: Memory>(after: &Store<M>, before: &Store<M>, dir: int, leaves: int, heads: Seq<Head>)
    requires
        holds(before, dir, leaves, heads),
        after.owned() == before.owned(),
    ensures
        holds(after, dir, leaves, heads),
{
    let d = dir_bytes(before.owned(), dir);
    assert forall|k: int| 0 <= k < leaves implies #[trigger] entries(after, leaf_base(d, k), leaf_heads(d, heads, k)) by {
        assert(entries(before, leaf_base(d, k), leaf_heads(d, heads, k)));
    }
}

/// A map holding another holds each of its keys, as it does.
pub(crate) proof fn lemma_submap(after: Map<nat, u8>, before: Map<nat, u8>)
    requires
        before <= after,
    ensures
        forall|a: nat| #[trigger] before.contains_key(a) ==> after.contains_key(a) && after[a] == before[a],
{
    assert forall|a: nat| #[trigger] before.contains_key(a) implies after.contains_key(a) && after[a] == before[a] by {
        assert(before.dom().contains(a) && (after.dom().contains(a) || !after.dom().contains(a)));
    }
}

/// Heads written at a list's entries are there still when its bytes are.
pub(crate) proof fn lemma_entries_kept<M: Memory>(after: &Store<M>, before: &Store<M>, base: int, hs: Seq<Head>)
    requires
        0 <= base,
        entries(before, base, hs),
        forall|a: nat| base <= a < base + STRIDE * hs.len()
            ==> #[trigger] after.owned().contains_key(a) && after.owned()[a] == before.owned()[a],
    ensures
        entries(after, base, hs),
{
    assert forall|j: int| 0 <= j < hs.len() implies {
        &&& after.owns(base + STRIDE * j, FULL as int)
        &&& #[trigger] hs[j].fits(crate::bucket::Slot::Full)
        &&& hs[j].written(crate::bucket::Slot::Full, bytes_of(after.owned(), (base + STRIDE * j) as nat, FULL as nat))
    } by {
        assert(STRIDE * j + FULL <= STRIDE * hs.len()) by (nonlinear_arith)
            requires 0 <= j < hs.len();
        assert(hs[j].fits(crate::bucket::Slot::Full));
        assert(before.owns(base + STRIDE * j, FULL as int));
        assert forall|a: nat| base + STRIDE * j <= a < base + STRIDE * j + FULL implies #[trigger] after.owned().dom().contains(a) by {
            assert(after.owned().contains_key(a));
        }
        assert forall|a: nat| (base + STRIDE * j) as nat <= a < (base + STRIDE * j) as nat + FULL as nat
            implies #[trigger] before.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            assert(after.owned().contains_key(a));
        }
        crate::record::lemma_kept(after.owned(), before.owned(), (base + STRIDE * j) as nat, FULL as nat);
    }
}

/// The heads of a tree's leaves before `k` rank below a key ranking `r`, and those after it above,
/// when `k` is the leaf for such a key.
pub(crate) proof fn lemma_where<M: Memory>(store: &Store<M>, dir: int, leaves: int, heads: Seq<Head>, k: int, r: int)
    requires
        holds(store, dir, leaves, heads),
        0 <= k < leaves,
        k == 0 || leaf_rank(dir_bytes(store.owned(), dir), k) <= r,
        k + 1 == leaves || leaf_rank(dir_bytes(store.owned(), dir), k + 1) > r,
    ensures
        forall|g: int| 0 <= g < start(dir_bytes(store.owned(), dir), k) ==> #[trigger] rank_of(heads[g].spec_key()) < r,
        forall|g: int| start(dir_bytes(store.owned(), dir), k + 1) <= g < heads.len() ==> #[trigger] rank_of(heads[g].spec_key()) > r,
        start(dir_bytes(store.owned(), dir), k + 1) == start(dir_bytes(store.owned(), dir), k) + leaf_count(dir_bytes(store.owned(), dir), k),
        start(dir_bytes(store.owned(), dir), k + 1) <= heads.len(),
{
    let d = dir_bytes(store.owned(), dir);
    lemma_start(d, k, leaves);
    lemma_start(d, k + 1, leaves);
    assert(leaf_count(d, k) >= 1);
    if k > 0 {
        let f = start(d, k);
        assert(leaf_rank(d, k) == rank_of(heads[f].spec_key()));
        assert forall|g: int| 0 <= g < f implies #[trigger] rank_of(heads[g].spec_key()) < r by {
            assert(rank_of(heads[g].spec_key()) < rank_of(heads[f].spec_key()));
        }
    }
    if k + 1 < leaves {
        let f = start(d, k + 1);
        assert(leaf_count(d, k + 1) >= 1);
        lemma_start_rises(d, k + 1, leaves);
        assert(leaf_rank(d, k + 1) == rank_of(heads[f].spec_key()));
        assert forall|g: int| f <= g < heads.len() implies #[trigger] rank_of(heads[g].spec_key()) > r by {
            if g > f {
                assert(rank_of(heads[f].spec_key()) < rank_of(heads[g].spec_key()));
            }
        }
    }
}

/// The directory at `dir` is as it was when its page is.
pub(crate) proof fn lemma_dir_kept(after: Map<nat, u8>, before: Map<nat, u8>, dir: int)
    requires
        0 <= dir,
        forall|a: nat| dir <= a < dir + PAGE ==> #[trigger] after.contains_key(a) && after[a] == before[a],
    ensures
        dir_bytes(after, dir) == dir_bytes(before, dir),
{
    assert(dir_bytes(after, dir) =~= dir_bytes(before, dir)) by {
        assert forall|i: int| 0 <= i < PAGE implies #[trigger] dir_bytes(after, dir)[i] == dir_bytes(before, dir)[i] by {
            assert(after.contains_key((dir + i) as nat));
        }
    }
}

/// Whether `a` is in the tree at `dir` of `leaves` leaves, as `map` holds its directory.
pub(crate) open spec fn in_tree(map: Map<nat, u8>, dir: int, leaves: int, a: int) -> bool {
    ||| dir <= a < dir + PAGE
    ||| in_leaves(dir_bytes(map, dir), leaves, a)
}

/// The graph's bytes in `after` are those of `before`, and more, as they were but in the tree at
/// `dir` of `leaves` leaves, which has `n` now, and every byte in it is one that was or a new one.
pub(crate) open spec fn grew_tree<M: Memory>(after: &Store<M>, before: &Store<M>, dir: int, leaves: int, n: int) -> bool {
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a)
    &&& forall|a: nat| before.owned().contains_key(a) && !in_tree(before.owned(), dir, leaves, a as int)
        ==> #[trigger] after.owned()[a] == before.owned()[a]
    &&& forall|a: int| #[trigger] in_tree(after.owned(), dir, n, a)
        ==> in_tree(before.owned(), dir, leaves, a) || !before.owned().contains_key(a as nat)
}

/// A tree grown twice grew once.
pub(crate) proof fn lemma_grew_trans<M: Memory>(s2: &Store<M>, s1: &Store<M>, s0: &Store<M>, dir: int, n: (int, int, int))
    requires
        grew_tree(s1, s0, dir, n.0, n.1),
        grew_tree(s2, s1, dir, n.1, n.2),
    ensures
        grew_tree(s2, s0, dir, n.0, n.2),
{
    assert forall|a: nat| s0.owned().contains_key(a) && !in_tree(s0.owned(), dir, n.0, a as int)
        implies #[trigger] s2.owned()[a] == s0.owned()[a] by {
        assert(s1.owned().contains_key(a));
        if in_tree(s1.owned(), dir, n.1, a as int) {
            assert(in_tree(s0.owned(), dir, n.0, a as int) || !s0.owned().contains_key(a));
        }
    }
    assert forall|a: int| #[trigger] in_tree(s2.owned(), dir, n.2, a)
        implies in_tree(s0.owned(), dir, n.0, a) || !s0.owned().contains_key(a as nat) by {
        if in_tree(s1.owned(), dir, n.1, a) {
        } else {
            assert(!s1.owned().contains_key(a as nat));
        }
    }
}

/// A tree changed only in leaf `t.2` and its directory, naming the same leaves, grew.
pub(crate) proof fn lemma_grew_in_place<M: Memory>(after: &Store<M>, before: &Store<M>, t: (int, int, int))
    requires
        0 <= t.2 < t.1,
        after.owned().dom() == before.owned().dom(),
        forall|a: nat| before.owned().contains_key(a)
            && !(leaf_base(dir_bytes(before.owned(), t.0), t.2) <= a < leaf_base(dir_bytes(before.owned(), t.0), t.2) + PAGE)
            && !(t.0 <= a < t.0 + PAGE) ==> #[trigger] after.owned()[a] == before.owned()[a],
        forall|a: int| #[trigger] in_leaves(dir_bytes(after.owned(), t.0), t.1, a)
            ==> in_leaves(dir_bytes(before.owned(), t.0), t.1, a),
    ensures
        grew_tree(after, before, t.0, t.1, t.1),
{
    let d = dir_bytes(before.owned(), t.0);
    assert forall|a: nat| before.owned().contains_key(a) && !in_tree(before.owned(), t.0, t.1, a as int)
        implies #[trigger] after.owned()[a] == before.owned()[a] by {
        if leaf_base(d, t.2) <= a < leaf_base(d, t.2) + PAGE {
            assert(in_leaves(d, t.1, a as int));
        }
    }
    assert forall|a: int| #[trigger] in_tree(after.owned(), t.0, t.1, a) implies in_tree(before.owned(), t.0, t.1, a) by {
        if !(t.0 <= a < t.0 + PAGE) {
            assert(in_leaves(dir_bytes(after.owned(), t.0), t.1, a));
        }
    }
}

/// The heads from `f`, `c` of them, of heads in rising order rise too.
pub(crate) proof fn lemma_ordered_leaf(heads: Seq<Head>, f: int, c: int)
    requires
        ordered(heads),
        0 <= f,
        0 <= c,
        f + c <= heads.len(),
    ensures
        ordered(heads.subrange(f, f + c)),
{
    let hs = heads.subrange(f, f + c);
    assert forall|i: int, j: int| 0 <= i < j < hs.len()
        implies #[trigger] rank_of(hs[i].spec_key()) < #[trigger] rank_of(hs[j].spec_key()) by {
        assert(rank_of(heads[f + i].spec_key()) < rank_of(heads[f + j].spec_key()));
    }
}

/// A page below the store's bound has a page number.
pub(crate) proof fn lemma_page_number(base: int)
    requires
        0 <= base,
        base + PAGE <= 0x1000_0000_0000,
    ensures
        base / PAGE as int <= u32::MAX,
{
    assert(base / 4096 <= 0xFFFF_FFFF) by (nonlinear_arith)
        requires 0 <= base, base + 4096 <= 0x1000_0000_0000;
}

} // verus!
