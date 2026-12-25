//! Lemmas for evening out two neighbouring leaves of a directory: edges cross the fence between
//! them, which moves to the first edge of the right one. The hub keeps its edges and every fence
//! but that one.

use crate::bucket::hub::fence::{fenced, leaf_for, lemma_fewer_keeps};
use crate::bucket::hub::joined::lemma_run_split;
use crate::bucket::hub::model::*;
use crate::bucket::hub::shape::lemma_moved_bytes;
use crate::bucket::hub::{Entry, Path};
use crate::bucket::run::{lemma_same_edges, run_edges};
use crate::bucket::search::nth_of;
use crate::bucket::{BODY, ENTRY};
use crate::store::ids::Ids;
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of, lemma_inside, lemma_outside, owned, placed_map};
use vstd::prelude::*;

verus! {

/// A sequence of targets ascends.
pub(in crate::bucket) open spec fn ascends(s: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < s.len() ==> #[trigger] s[a] <= #[trigger] s[b]
}

/// Two neighbouring leaves `q` and `q + 1` whose targets ascend hold together an ascending run;
/// cutting it anywhere into two leaves, with the fence between them at the right one's first
/// target, keeps the fences right.
pub(in crate::bucket) proof fn lemma_fence_even(fences: Seq<u32>, leaves: Seq<Seq<u32>>, q: int, c: int)
    requires
        fenced(fences, leaves),
        0 <= q,
        q + 1 < leaves.len(),
        ascends(leaves[q]),
        ascends(leaves[q + 1]),
        0 <= c < leaves[q].len() + leaves[q + 1].len(),
    ensures
        ascends(leaves[q] + leaves[q + 1]),
        fenced(
            fences.update(q + 1, (leaves[q] + leaves[q + 1])[c]),
            leaves.update(q, (leaves[q] + leaves[q + 1]).take(c)).update(q + 1, (leaves[q] + leaves[q + 1]).skip(c)),
        ),
{
    let (left, right) = (leaves[q], leaves[q + 1]);
    let u = left + right;
    let n = left.len() as int;
    // Every target of the pair is at least fence `q`, and at most fence `q + 2` if there is one.
    assert forall|i: int| 0 <= i < u.len() implies fences[q] <= #[trigger] u[i]
        && (q + 2 < fences.len() ==> u[i] <= fences[q + 2]) by {
        if i < n {
            assert(left.contains(u[i]) && u[i] == left[i]);
            assert(fences[q + 1] <= fences[q + 2] || q + 2 >= fences.len());
        } else {
            assert(right[i - n] == u[i]);
            assert(right.contains(u[i]));
            assert(fences[q] <= fences[q + 1]);
        }
    }
    // The pair ascends: the left's targets are at most fence `q + 1`, the right's at least.
    assert forall|a: int, b: int| 0 <= a <= b < u.len() implies #[trigger] u[a] <= #[trigger] u[b] by {
        if b < n {
            assert(u[a] == left[a] && u[b] == left[b]);
        } else if a >= n {
            assert(u[a] == right[a - n] && u[b] == right[b - n]);
        } else {
            assert(u[a] == left[a] && left.contains(u[a]));
            assert(u[b] == right[b - n] && right.contains(u[b]));
        }
    }
    let f = u[c];
    let fs = fences.update(q + 1, f);
    let ls = leaves.update(q, u.take(c)).update(q + 1, u.skip(c));
    // The new fence lies between its neighbours.
    if c < n {
        assert(left.contains(f) && f == left[c]);
    } else {
        assert(right.contains(f) && f == right[c - n]);
    }
    assert(fences[q] <= f);
    assert(q + 2 < fences.len() ==> f <= fences[q + 2]);
    assert forall|a: int, b: int| 0 <= a <= b < fs.len() implies #[trigger] fs[a] <= #[trigger] fs[b] by {
        assert(fences[a] <= fences[b]);
        if a == q + 1 && b > q + 1 {
            assert(fences[q + 2] <= fences[b]);
        }
        if b == q + 1 && a < q + 1 {
            assert(fences[a] <= fences[q]);
        }
    }
    assert forall|k: int, x: u32| 0 <= k < ls.len() && #[trigger] ls[k].contains(x) implies {
        &&& fs[k] <= x
        &&& (k + 1 < fs.len() ==> x <= fs[k + 1])
    } by {
        if k == q {
            let i = choose|i: int| 0 <= i < u.take(c).len() && u.take(c)[i] == x;
            assert(u[i] == x && u[i] <= u[c]);
        } else if k == q + 1 {
            let i = choose|i: int| 0 <= i < u.skip(c).len() && u.skip(c)[i] == x;
            assert(u[c + i] == x && u[c] <= u[c + i]);
        } else {
            assert(ls[k] == leaves[k]);
            if k == q - 1 {
                assert(fs[k + 1] == fences[q]);
            }
        }
    }
}


/// The targets of a run of edges.
pub(in crate::bucket) open spec fn targets_of(s: Seq<(u32, Seq<u8>)>) -> Seq<u32> {
    s.map_values(|x: (u32, Seq<u8>)| x.0)
}

/// A right leaf with no tail holds ascending targets.
pub(in crate::bucket) proof fn lemma_leaf_ascends<M: Memory>(store: &Store<M>, e: Entry, w: int)
    requires
        leaf_ok(store, e, w),
        e.tail == 0,
    ensures
        ascends(targets_of(leaf_edges(store, e, w))),
{
    lemma_leaf_word(store, e, w);
    let t = targets_of(leaf_edges(store, e, w));
    assert forall|a: int, b: int| 0 <= a <= b < t.len() implies #[trigger] t[a] <= #[trigger] t[b] by {
        assert(t[a] == nth_of(store, e.leaf as int, a, e.ids) && t[b] == nth_of(store, e.leaf as int, b, e.ids));
    }
}

/// What [`lemma_rewritten`] asks: the body of the page of the leaf of `path` written (`mid`) to
/// hold the edges `s` first, then its entry written as `e` (`after`), listing them with tail 0;
/// their targets ascend, and the fences, with the leaf's set to `e`'s, are right for them. A
/// directory's first leaf keeps its fence.
pub(in crate::bucket::hub) open spec fn rewritten<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry, s: Seq<(u32, Seq<u8>)>) -> bool {
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let pos = path_pos(before, top, path);
    &&& hub_ok(before, top, count, w)
    &&& path_ok(before, top, path)
    &&& e.leaf == e0.leaf
    &&& e.tail == 0
    &&& e.sorted == s.len()
    &&& s.len() <= leaf_cap_of(w, e.ids)
    &&& mid.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(e0.leaf <= a < e0.leaf + BODY)
        ==> mid.owned()[a] == before.owned()[a]
    &&& run_edges(mid, leaf_arrays(e0.leaf, w, e.ids), s.len() as int, w, e.ids) == s
    &&& after.owned() == placed_map(mid.owned(), entry_spec(d, l), entry_bytes(e))
    &&& ascends(targets_of(s))
    &&& fenced(hub_fences(before, top).update(pos, e.fence), hub_targets(before, top, w).update(pos, targets_of(s)))
    &&& path.leaf == 0 ==> e.fence == e0.fence
}

/// A leaf rewritten as in [`rewritten`] leaves the hub right, holding the same edges but the
/// leaf's old ones and with its new ones, and every page but the leaf's and its directory's as
/// it was.
#[verifier::rlimit(40)]
pub(in crate::bucket::hub) proof fn lemma_rewritten<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry, s: Seq<(u32, Seq<u8>)>)
    requires
        rewritten(after, mid, before, hub, path, e, s),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            let pos = path_pos(before, top, path);
            &&& hub_ok(after, top, count - leaf_edges(before, e0, w).len() + s.len(), w)
            &&& hub_leaves(after, top) == hub_leaves(before, top).update(pos, e)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& hub_fences(after, top) == hub_fences(before, top).update(pos, e.fence)
            &&& path_ok(after, top, path)
            &&& path_pos(after, top, path) == pos
            &&& hub_frame(after, before, top)
            &&& leaf_edges(after, e, w) == s
            &&& entry_in(after, d, l) == e
            &&& hub_edges(after, top, w).to_multiset().add(leaf_edges(before, e0, w).to_multiset())
                == hub_edges(before, top, w).to_multiset().add(s.to_multiset())
            &&& hub_targets(after, top, w) == hub_targets(before, top, w).update(pos, targets_of(s))
            &&& forall|i: int| 0 <= i < hub_leaves(before, top).len() && i != pos
                ==> #[trigger] leaf_edges(after, hub_leaves(before, top)[i], w) == leaf_edges(before, hub_leaves(before, top)[i], w)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let n = s.len() as int;
    let arrays = leaf_arrays(e0.leaf, w, e.ids);
    let pos = path_pos(before, top, path);
    let r = path_r(before, top, path);
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    lemma_leaf(w, n, e.ids);
    lemma_entry(e);
    assert(leaf_ok(before, e0, w));
    lemma_pages(before, top, count, w);
    let di = dir_at(before, top, r);
    lemma_directory(before, top, count, w, r);
    lemma_tables(before, top, count, w);
    assert(hub_pages(before, top)[di] == d && hub_pages(before, top)[leaf_at(before, top, pos)] == e0.leaf);
    assert(d != e0.leaf);
    lemma_page_ok(before, top, count, w, di);
    lemma_hub_page_owns(before, d);
    lemma_entry_in_body(d, l);
    assert forall|a: nat| e0.leaf <= a < e0.leaf + BODY implies !entry_set(d, l).contains(a) by {
        if entry_set(d, l).contains(a) {
            lemma_body_apart(d, e0.leaf as int, a as int);
        }
    }
    assert forall|x: nat| arrays.0 <= x < arrays.0 + e.ids.off(n) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + BODY);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    assert forall|x: nat| arrays.1 <= x < arrays.1 + w * n implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + BODY);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    lemma_same_edges(after, mid, arrays, n, w, e.ids);
    assert(leaf_edges(after, e, w) == s);
    lemma_leaf_word(after, e, w);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] nth_of(after, e.leaf as int, a, e.ids) <= #[trigger] nth_of(after, e.leaf as int, b, e.ids) by {
        assert(targets_of(s)[a] == s[a].0 && targets_of(s)[b] == s[b].0);
    }
    assert(leaf_ok(after, e, w));
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(mid.owned(), entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
    assert(touched_leaf(after, before, (e.leaf as int, d, l), e));
    lemma_touched_leaf(after, before, hub, path, e);
    assert(targets_of(leaf_edges(after, e, w)) =~= leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0));
    if r > 0 && path.leaf == 0 {
        assert(e.fence == e0.fence);
    }
    lemma_leaf_rewrite(after, before, hub, path, e);
    lemma_rewrite_shape(after, before, hub, path, e);
    lemma_rewrite_edges(after, before, top, w, pos, e);
    assert(leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0) == targets_of(s));
    lemma_path(after, top, count - leaf_edges(before, e0, w).len() + n, w, path);
}


/// A run whose first `k` edges' bytes are those of the run at `srcs.0` and whose next `m`
/// edges' bytes are those of the run at `srcs.1` holds those runs one after the other.
pub(in crate::bucket) proof fn lemma_joined_runs<M: Memory>(after: &Store<M>, before: &Store<M>, to: (u64, u64), srcs: ((u64, u64), (u64, u64)), km: (int, int), w: int, ids: Ids)
    requires
        0 <= km.0,
        0 <= km.1,
        0 <= w,
        to.0 + ids.off(km.0 + km.1) <= u64::MAX,
        to.1 + w * (km.0 + km.1) <= u64::MAX,
        bytes_of(after.owned(), to.0 as nat, ids.off(km.0) as nat) == bytes_of(before.owned(), srcs.0.0 as nat, ids.off(km.0) as nat),
        bytes_of(after.owned(), to.1 as nat, (w * km.0) as nat) == bytes_of(before.owned(), srcs.0.1 as nat, (w * km.0) as nat),
        bytes_of(after.owned(), (to.0 + ids.off(km.0)) as nat, ids.off(km.1) as nat) == bytes_of(before.owned(), srcs.1.0 as nat, ids.off(km.1) as nat),
        bytes_of(after.owned(), (to.1 + w * km.0) as nat, (w * km.1) as nat) == bytes_of(before.owned(), srcs.1.1 as nat, (w * km.1) as nat),
    ensures
        run_edges(after, to, km.0 + km.1, w, ids) == run_edges(before, srcs.0, km.0, w, ids) + run_edges(before, srcs.1, km.1, w, ids),
{
    let (k, m) = km;
    assert(0 <= w * k && w * k <= w * (k + m)) by (nonlinear_arith) requires 0 <= k, 0 <= m, 0 <= w;
    let second = ((to.0 + ids.off(k)) as u64, (to.1 + w * k) as u64);
    lemma_run_split(after, to, k, m, w, ids);
    lemma_moved_bytes(after, before, (srcs.0, to), (0, k), w, ids);
    lemma_moved_bytes(after, before, (srcs.1, second), (0, m), w, ids);
    assert(run_edges(before, srcs.0, k, w, ids).skip(0) =~= run_edges(before, srcs.0, k, w, ids));
    assert(run_edges(before, srcs.1, m, w, ids).skip(0) =~= run_edges(before, srcs.1, m, w, ids));
}

/// The bytes after [`even_right`](super::even) moved edges (`after`, from `before`): the right
/// leaf, at `leaves.1`, holds the last `k` of the `n` edges of the left one and then its own `m`,
/// and nothing outside its page's body changed.
pub(in crate::bucket) open spec fn moved_right(after: Map<nat, u8>, before: Map<nat, u8>, leaves: (u64, u64), nmk: (int, int, int), w: int, ids: Ids) -> bool {
    let (n, m, k) = nmk;
    let (from, to) = (leaf_arrays(leaves.0, w, ids), leaf_arrays(leaves.1, w, ids));
    &&& after.dom() == before.dom()
    &&& forall|x: nat| #[trigger] before.contains_key(x) && !(leaves.1 <= x < leaves.1 + BODY) ==> after[x] == before[x]
    &&& bytes_of(after, to.0 as nat, ids.off(k) as nat) == bytes_of(before, (from.0 + ids.off(n - k)) as nat, ids.off(k) as nat)
    &&& bytes_of(after, to.1 as nat, (w * k) as nat) == bytes_of(before, (from.1 + w * (n - k)) as nat, (w * k) as nat)
    &&& bytes_of(after, (to.0 + ids.off(k)) as nat, ids.off(m) as nat) == bytes_of(before, to.0 as nat, ids.off(m) as nat)
    &&& bytes_of(after, (to.1 + w * k) as nat, (w * m) as nat) == bytes_of(before, to.1 as nat, (w * m) as nat)
}

/// The bytes of [`even_right`](super::even): the right leaf's `m` edges moved up by `k`, then the
/// left leaf's last `k` of `n` copied in front of them, targets (`a`, `b`) then values (`c`,
/// `d`). The right leaf then holds the left's last `k` and its own `m`, and nothing outside its
/// page's body changed.
pub(in crate::bucket) proof fn lemma_right_bytes(maps: (Map<nat, u8>, Map<nat, u8>, Map<nat, u8>, Map<nat, u8>, Map<nat, u8>), leaves: (u64, u64), nmk: (int, int, int), w: int, ids: Ids)
    requires
        ({
            let (s, a, b, c, d) = maps;
            let (n, m, k) = nmk;
            let (from, to) = (leaf_arrays(leaves.0, w, ids), leaf_arrays(leaves.1, w, ids));
            &&& 0 <= w <= crate::edge::MAX_WIDTH
            &&& 0 <= k <= n <= leaf_cap_of(w, ids)
            &&& 0 <= m
            &&& m + k <= leaf_cap_of(w, ids)
            &&& leaves.0 % PAGE == 0
            &&& leaves.1 % PAGE == 0
            &&& leaves.0 != leaves.1
            &&& leaves.0 + PAGE <= u64::MAX
            &&& leaves.1 + PAGE <= u64::MAX
            &&& owned(s, leaves.0 as int, PAGE as int)
            &&& owned(s, leaves.1 as int, PAGE as int)
            &&& a == placed_map(s, to.0 + ids.off(k), bytes_of(s, to.0 as nat, ids.off(m) as nat))
            &&& b == placed_map(a, to.0 as int, bytes_of(a, (from.0 + ids.off(n - k)) as nat, ids.off(k) as nat))
            &&& c == placed_map(b, to.1 + w * k, bytes_of(b, to.1 as nat, (w * m) as nat))
            &&& d == placed_map(c, to.1 as int, bytes_of(c, (from.1 + w * (n - k)) as nat, (w * k) as nat))
        }),
    ensures
        moved_right(maps.4, maps.0, leaves, nmk, w, ids),
{
    let (s, a, b, c, d) = maps;
    let (n, m, k) = nmk;
    let (from, to) = (leaf_arrays(leaves.0, w, ids), leaf_arrays(leaves.1, w, ids));
    let cap = leaf_cap_of(w, ids);
    lemma_leaf(w, n, ids);
    lemma_leaf(w, m + k, ids);
    lemma_leaf(w, k, ids);
    lemma_leaf(w, n - k, ids);
    assert(0 <= w * k && 0 <= w * m && w * k + w * m == w * (m + k) && w * (n - k) + w * k == w * n && 0 <= w * (n - k)) by (nonlinear_arith)
        requires 0 <= w, 0 <= k <= n, 0 <= m;
    // The two pages are apart.
    assert(leaves.0 + PAGE <= leaves.1 || leaves.1 + PAGE <= leaves.0) by (nonlinear_arith)
        requires leaves.0 % 4096 == 0, leaves.1 % 4096 == 0, leaves.0 != leaves.1, PAGE == 4096;
    // Every range written or read lies in its page.
    assert(to.1 == leaves.1 + ids.off(cap) && from.1 == leaves.0 + ids.off(cap));
    assert(owned(s, to.0 as int, ids.off(m + k)) && owned(s, to.1 as int, w * (m + k)));
    assert(owned(s, from.0 + ids.off(n - k), ids.off(k)) && owned(s, from.1 + w * (n - k), w * k));
    assert(a.dom() == s.dom() && b.dom() == s.dom() && c.dom() == s.dom() && d.dom() == s.dom());
    // Targets: the right's moved up, then the left's last in front.
    lemma_outside(s, to.0 + ids.off(k), bytes_of(s, to.0 as nat, ids.off(m) as nat), from.0 + ids.off(n - k), ids.off(k));
    lemma_inside(s, to.0 + ids.off(k), bytes_of(s, to.0 as nat, ids.off(m) as nat), 0, ids.off(m));
    lemma_outside(a, to.0 as int, bytes_of(a, (from.0 + ids.off(n - k)) as nat, ids.off(k) as nat), to.0 + ids.off(k), ids.off(m));
    lemma_inside(a, to.0 as int, bytes_of(a, (from.0 + ids.off(n - k)) as nat, ids.off(k) as nat), 0, ids.off(k));
    // Values: the same, above the targets.
    lemma_outside(b, to.1 + w * k, bytes_of(b, to.1 as nat, (w * m) as nat), to.0 as int, ids.off(m + k));
    lemma_outside(c, to.1 as int, bytes_of(c, (from.1 + w * (n - k)) as nat, (w * k) as nat), to.0 as int, ids.off(m + k));
    lemma_outside(s, to.0 + ids.off(k), bytes_of(s, to.0 as nat, ids.off(m) as nat), to.1 as int, w * m);
    lemma_outside(a, to.0 as int, bytes_of(a, (from.0 + ids.off(n - k)) as nat, ids.off(k) as nat), to.1 as int, w * m);
    lemma_outside(s, to.0 + ids.off(k), bytes_of(s, to.0 as nat, ids.off(m) as nat), from.1 + w * (n - k), w * k);
    lemma_outside(a, to.0 as int, bytes_of(a, (from.0 + ids.off(n - k)) as nat, ids.off(k) as nat), from.1 + w * (n - k), w * k);
    lemma_outside(b, to.1 + w * k, bytes_of(b, to.1 as nat, (w * m) as nat), from.1 + w * (n - k), w * k);
    lemma_inside(b, to.1 + w * k, bytes_of(b, to.1 as nat, (w * m) as nat), 0, w * m);
    lemma_outside(c, to.1 as int, bytes_of(c, (from.1 + w * (n - k)) as nat, (w * k) as nat), to.1 + w * k, w * m);
    lemma_inside(c, to.1 as int, bytes_of(c, (from.1 + w * (n - k)) as nat, (w * k) as nat), 0, w * k);
    // Nothing outside the right page's body changed.
    assert forall|x: nat| #[trigger] s.contains_key(x) && !(leaves.1 <= x < leaves.1 + BODY) implies d[x] == s[x] by {
        assert(!(to.0 <= x < to.0 + ids.off(m + k)));
        assert(!(to.1 <= x < to.1 + w * (m + k)));
    }
    assert(d.dom() == s.dom());
    assert(bytes_of(d, to.0 as nat, ids.off(k) as nat) == bytes_of(s, (from.0 + ids.off(n - k)) as nat, ids.off(k) as nat));
    assert(bytes_of(d, to.1 as nat, (w * k) as nat) == bytes_of(s, (from.1 + w * (n - k)) as nat, (w * k) as nat));
    assert(bytes_of(d, (to.0 + ids.off(k)) as nat, ids.off(m) as nat) == bytes_of(s, to.0 as nat, ids.off(m) as nat));
    assert(bytes_of(d, (to.1 + w * k) as nat, (w * m) as nat) == bytes_of(s, to.1 as nat, (w * m) as nat));
}

/// The ranges [`move_right`](super::even) moves lie in the two leaves' pages, and its offsets
/// do not overflow.
pub(in crate::bucket) proof fn lemma_right_owns<M: Memory>(store: &Store<M>, leaves: (u64, u64), nmk: (int, int, int), w: int, ids: Ids)
    requires
        0 <= w <= crate::edge::MAX_WIDTH,
        0 <= nmk.2 <= nmk.0 <= leaf_cap_of(w, ids),
        0 <= nmk.1,
        nmk.1 + nmk.2 <= leaf_cap_of(w, ids),
        leaves.0 + PAGE <= u64::MAX,
        leaves.1 + PAGE <= u64::MAX,
        store.owns(leaves.0 as int, PAGE as int),
        store.owns(leaves.1 as int, PAGE as int),
    ensures
        ({
            let (n, m, k) = nmk;
            let (from, to) = (leaf_arrays(leaves.0, w, ids), leaf_arrays(leaves.1, w, ids));
            &&& 0 <= w * k && 0 <= w * m && 0 <= w * (n - k)
            &&& w * k <= PAGE && w * m <= PAGE && ids.off(k) <= PAGE && ids.off(m) <= PAGE
            &&& k * w == w * k && m * w == w * m && (n - k) * w == w * (n - k)
            &&& to.0 + ids.off(m + k) <= leaves.1 + PAGE
            &&& to.1 + w * (m + k) <= leaves.1 + PAGE
            &&& from.0 + ids.off(n) <= leaves.0 + PAGE
            &&& from.1 + w * n <= leaves.0 + PAGE
            &&& store.owns(to.0 as int, ids.off(m + k))
            &&& store.owns(to.1 as int, w * (m + k))
            &&& store.owns(to.0 + ids.off(k), ids.off(m))
            &&& store.owns(to.1 + w * k, w * m)
            &&& store.owns(to.0 as int, ids.off(k))
            &&& store.owns(to.1 as int, w * k)
            &&& store.owns(to.0 as int, ids.off(m))
            &&& store.owns(to.1 as int, w * m)
            &&& store.owns(from.0 + ids.off(n - k), ids.off(k))
            &&& store.owns(from.1 + w * (n - k), w * k)
        }),
{
    let (n, m, k) = nmk;
    lemma_leaf(w, n, ids);
    lemma_leaf(w, m + k, ids);
    lemma_leaf(w, k, ids);
    lemma_leaf(w, m, ids);
    lemma_leaf(w, n - k, ids);
    assert(0 <= w * k && 0 <= w * m && w * k + w * m == w * (m + k) && w * (n - k) + w * k == w * n && 0 <= w * (n - k)
        && k * w == w * k && m * w == w * m && (n - k) * w == w * (n - k) && w * m <= w * (m + k)) by (nonlinear_arith)
        requires 0 <= w, 0 <= k <= n, 0 <= m;
}

/// What [`even_right`](super::even) needs of the leaf of `path` and the next one.
pub(in crate::bucket::hub) proof fn lemma_pair_ready<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
        path.leaf + 1 < path.leaves,
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            let (e0, e1) = (entry_in(store, d, l), entry_in(store, d, l + 1));
            &&& leaf_ok(store, e0, w)
            &&& leaf_ok(store, e1, w)
            &&& e0.leaf != e1.leaf
            &&& store.owns(entry_spec(d, l), ENTRY as int)
            &&& entry_spec(d, l) + ENTRY <= u64::MAX
            &&& store.owns(entry_spec(d, l + 1), ENTRY as int)
            &&& entry_spec(d, l + 1) + ENTRY <= u64::MAX
            &&& entry_fits(e0)
            &&& entry_fits(e1)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let next = Path { leaf: (path.leaf + 1) as u32, ..path };
    let pos = path_pos(store, top, path);
    lemma_path(store, top, count, w, path);
    lemma_path(store, top, count, w, next);
    assert(path_pos(store, top, next) == pos + 1);
    lemma_entry_in_fits(store, d, l);
    lemma_entry_in_fits(store, d, l + 1);
    lemma_pages(store, top, count, w);
    lemma_tables(store, top, count, w);
    let leaves = hub_leaves(store, top);
    assert(leaf_ok(store, leaves[pos], w) && leaf_ok(store, leaves[pos + 1], w));
    assert(hub_pages(store, top)[leaf_at(store, top, pos)] == leaves[pos].leaf);
    assert(hub_pages(store, top)[leaf_at(store, top, pos + 1)] == leaves[pos + 1].leaf);
}

/// The last `k` edges of the leaf of `path` stay in place when only its entry is written.
proof fn lemma_cut_kept<M: Memory>(s1: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, cut: Entry, k: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        path_ok(before, hub.0, path),
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            let ids = e0.ids;
            &&& e0.tail == 0
            &&& 0 < k < e0.sorted
            &&& entry_fits(cut)
            &&& s1.owned() == placed_map(before.owned(), entry_spec(d, l), entry_bytes(cut))
        }),
    ensures
        ({
            let w = hub.2;
            let e0 = entry_in(before, path.directory as int, path.leaf as int);
            let ids = e0.ids;
            let c = e0.sorted - k;
            let from = leaf_arrays(e0.leaf, w, ids);
            run_edges(s1, ((from.0 + ids.off(c)) as u64, (from.1 + w * c) as u64), k, w, ids)
                == run_edges(before, ((from.0 + ids.off(c)) as u64, (from.1 + w * c) as u64), k, w, ids)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let pos = path_pos(before, top, path);
    let e0 = entry_in(before, d, l);
    let ids = e0.ids;
    let n = e0.sorted as int;
    let c = n - k;
    let from = leaf_arrays(e0.leaf, w, ids);
    let src = ((from.0 + ids.off(c)) as u64, (from.1 + w * c) as u64);
    lemma_path(before, top, count, w, path);
    assert(leaf_ok(before, hub_leaves(before, top)[pos], w));
    lemma_leaf(w, n, ids);
    lemma_entry(cut);
    // The leaf's last edges stay in place: only its entry was written.
    lemma_leaf_apart(before, hub, path);
    assert(w * c + w * k == w * n && 0 <= w * c) by (nonlinear_arith) requires c + k == n, 0 <= c, 0 <= w;
    assert(src.0 == from.0 + ids.off(c) && src.1 == from.1 + w * c);
    assert forall|x: nat| src.0 <= x < src.0 + ids.off(k) implies #[trigger] s1.owned()[x] == before.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + BODY);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    assert forall|x: nat| src.1 <= x < src.1 + w * k implies #[trigger] s1.owned()[x] == before.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + BODY);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    lemma_same_edges(s1, before, src, k, w, ids);
}

/// The first step of [`even_right`](super::even): the entry of the leaf of `path` cut to its
/// first `n - k` edges (`s1`) leaves the hub right without its last `k`, which stay in place.
#[verifier::rlimit(100)]
#[verifier::spinoff_prover]
pub(in crate::bucket::hub) proof fn lemma_right_cut<M: Memory>(s1: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, cut: Entry, k: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        path_ok(before, hub.0, path),
        path.leaf + 1 < path.leaves,
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            let ids = e0.ids;
            &&& e0.tail == 0
            &&& 0 < k < e0.sorted
            &&& cut.leaf == e0.leaf
            &&& cut.fence == e0.fence
            &&& cut.tail == 0
            &&& cut.ids == ids
            &&& cut.sorted == e0.sorted - k
            &&& s1.owned() == placed_map(before.owned(), entry_spec(d, l), entry_bytes(cut))
        }),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            let next = Path { leaf: (path.leaf + 1) as u32, ..path };
            let pos = path_pos(before, top, path);
            let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
            let ids = e0.ids;
            let c = e0.sorted - k;
            let from = leaf_arrays(e0.leaf, w, ids);
            let src = ((from.0 + ids.off(c)) as u64, (from.1 + w * c) as u64);
            let lo = leaf_edges(before, e0, w);
            &&& hub_ok(s1, top, count - k, w)
            &&& hub_leaves(s1, top) == hub_leaves(before, top).update(pos, cut)
            &&& hub_pages(s1, top) == hub_pages(before, top)
            &&& hub_fences(s1, top) == hub_fences(before, top)
            &&& hub_frame(s1, before, top)
            &&& path_ok(s1, top, next)
            &&& path_pos(s1, top, next) == pos + 1
            &&& path_pos(before, top, next) == pos + 1
            &&& entry_in(s1, d, l + 1) == e1
            &&& leaf_edges(s1, e1, w) == leaf_edges(before, e1, w)
            &&& run_edges(s1, src, k, w, ids) == lo.skip(c)
            &&& lo == lo.take(c) + lo.skip(c)
            &&& hub_edges(s1, top, w).to_multiset().add(lo.to_multiset())
                == hub_edges(before, top, w).to_multiset().add(lo.take(c).to_multiset())
            &&& hub_targets(s1, top, w) == hub_targets(before, top, w).update(pos, targets_of(lo.take(c)))
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let next = Path { leaf: (path.leaf + 1) as u32, ..path };
    let pos = path_pos(before, top, path);
    let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
    let ids = e0.ids;
    let n = e0.sorted as int;
    let c = n - k;
    let from = leaf_arrays(e0.leaf, w, ids);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    let lo = leaf_edges(before, e0, w);
    lemma_pair_ready(before, hub, path);
    lemma_path(before, top, count, w, path);
    lemma_path(before, top, count, w, next);
    assert(path_pos(before, top, next) == pos + 1);
    let leaves = hub_leaves(before, top);
    assert(leaves[pos] == e0 && leaves[pos + 1] == e1);
    lemma_leaf_ascends(before, e0, w);
    assert(targets[pos] =~= targets_of(lo));
    lemma_leaf(w, n, ids);
    lemma_leaf(w, k, ids);
    lemma_leaf(w, c, ids);
    lemma_run_split(before, from, c, k, w, ids);
    let src = ((from.0 + ids.off(c)) as u64, (from.1 + w * c) as u64);
    assert(lo =~= lo.take(c) + lo.skip(c));
    assert(lo.take(c) == run_edges(before, from, c, w, ids) && lo.skip(c) == run_edges(before, src, k, w, ids));
    // The leaf keeps its first `c` edges.
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert forall|t: u32| #[trigger] targets_of(lo.take(c)).to_multiset().count(t) <= targets[pos].to_multiset().count(t) by {
        assert(targets[pos] =~= targets_of(lo.take(c)) + targets_of(lo.skip(c)));
        vstd::seq_lib::lemma_multiset_commutative(targets_of(lo.take(c)), targets_of(lo.skip(c)));
    }
    lemma_fewer_keeps(fences, targets, pos, targets_of(lo.take(c)));
    assert(fences.update(pos, e0.fence) =~= fences);
    assert forall|a: int, b: int| 0 <= a <= b < c implies #[trigger] targets_of(lo.take(c))[a] <= #[trigger] targets_of(lo.take(c))[b] by {
        assert(targets_of(lo.take(c))[a] == targets_of(lo)[a] && targets_of(lo.take(c))[b] == targets_of(lo)[b]);
    }
    lemma_entry_in_fits(before, d, l);
    lemma_rewritten(s1, before, before, (top, count, w), path, cut, lo.take(c));
    assert(hub_leaves(s1, top)[pos + 1] == e1);
    lemma_path(s1, top, count - k, w, next);
    lemma_cut_kept(s1, before, hub, path, cut, k);
}

/// [`even_right`](super::even) leaves the hub right with the same edges: the entry of the leaf
/// of `path` cut to `n - k` edges (`s1`), the last `k` moved in front of the next leaf's `m`
/// (`sd`), and its entry written with them and its fence at the first (`after`).
#[verifier::rlimit(100)]
#[verifier::spinoff_prover]
pub(in crate::bucket::hub) proof fn lemma_right_done<M: Memory>(after: &Store<M>, sd: &Store<M>, s1: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, entries: (Entry, Entry), k: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        path_ok(before, hub.0, path),
        path.leaf + 1 < path.leaves,
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
            let ids = e0.ids;
            let (n, m) = (e0.sorted as int, e1.sorted as int);
            &&& e0.tail == 0
            &&& e1.ids == ids
            &&& e1.tail == 0
            &&& m + 2 <= n
            &&& k == (n - m) / 2
            &&& entries.0.leaf == e0.leaf
            &&& entries.0.fence == e0.fence
            &&& entries.0.tail == 0
            &&& entries.0.ids == ids
            &&& entries.0.sorted == n - k
            &&& s1.owned() == placed_map(before.owned(), entry_spec(d, l), entry_bytes(entries.0))
            &&& moved_right(sd.owned(), s1.owned(), (e0.leaf, e1.leaf), (n, m, k), hub.2, ids)
            &&& entries.1.leaf == e1.leaf
            &&& entries.1.fence == nth_of(sd, e1.leaf as int, 0, ids)
            &&& entries.1.tail == 0
            &&& entries.1.ids == ids
            &&& entries.1.sorted == m + k
            &&& after.owned() == placed_map(sd.owned(), entry_spec(d, l + 1), entry_bytes(entries.1))
        }),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            let pos = path_pos(before, top, path);
            &&& hub_ok(after, top, count, w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset()
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& hub_fences(after, top) == hub_fences(before, top).update(pos + 1, entries.1.fence)
            &&& path_ok(after, top, path)
            &&& path_pos(after, top, path) == pos
            &&& entries.0 == entry_in(after, d, l)
            &&& entries.1 == entry_in(after, d, l + 1)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let next = Path { leaf: (path.leaf + 1) as u32, ..path };
    let pos = path_pos(before, top, path);
    let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
    let ids = e0.ids;
    let (n, m) = (e0.sorted as int, e1.sorted as int);
    let c = n - k;
    let (from, to) = (leaf_arrays(e0.leaf, w, ids), leaf_arrays(e1.leaf, w, ids));
    let src = ((from.0 + ids.off(c)) as u64, (from.1 + w * c) as u64);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    let (lo, ro) = (leaf_edges(before, e0, w), leaf_edges(before, e1, w));
    lemma_right_cut(s1, before, hub, path, entries.0, k);
    lemma_pair_ready(before, hub, path);
    lemma_path(before, top, count, w, path);
    lemma_path(before, top, count, w, next);
    lemma_leaf(w, n, ids);
    lemma_leaf(w, c, ids);
    assert(0 <= w * c) by (nonlinear_arith) requires 0 <= c, 0 <= w;
    assert(src.0 == from.0 + ids.off(c) && src.1 == from.1 + w * c);
    let leaves = hub_leaves(before, top);
    assert(leaves[pos] == e0 && leaves[pos + 1] == e1);
    lemma_leaf_ascends(before, e0, w);
    lemma_leaf_ascends(before, e1, w);
    assert(targets[pos] =~= targets_of(lo) && targets[pos + 1] =~= targets_of(ro));
    let u = targets[pos] + targets[pos + 1];
    lemma_fence_even(fences, targets, pos, c);
    lemma_leaf(w, m + k, ids);
    assert(targets_of(lo.take(c)) =~= u.take(c));
    // The next leaf then holds the leaf's last `k` edges and its own.
    let moved = lo.skip(c) + ro;
    lemma_joined_runs(sd, s1, to, (src, to), (k, m), w, ids);
    assert(run_edges(sd, to, m + k, w, ids) == moved);
    assert(targets_of(moved) =~= u.skip(c));
    lemma_leaf_word(sd, entries.1, w);
    assert(entries.1.fence == moved[0].0);
    assert forall|a: int, b: int| 0 <= a <= b < moved.len() implies #[trigger] targets_of(moved)[a] <= #[trigger] targets_of(moved)[b] by {
        assert(targets_of(moved)[a] == u[c + a] && targets_of(moved)[b] == u[c + b]);
    }
    assert(targets.update(pos, u.take(c)).update(pos + 1, u.skip(c)) =~= hub_targets(s1, top, w).update(pos + 1, targets_of(moved)));
    lemma_rewritten(after, sd, s1, (top, count - k, w), next, entries.1, moved);
    lemma_path(after, top, count, w, path);
    // The hub keeps its edges: the leaf lost its last ones, which the next one gained.
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (h0, h1, h2) = (
        hub_edges(before, top, w).to_multiset(),
        hub_edges(s1, top, w).to_multiset(),
        hub_edges(after, top, w).to_multiset(),
    );
    let (mt, ms, mr) = (lo.take(c).to_multiset(), lo.skip(c).to_multiset(), ro.to_multiset());
    vstd::seq_lib::lemma_multiset_commutative(lo.take(c), lo.skip(c));
    vstd::seq_lib::lemma_multiset_commutative(lo.skip(c), ro);
    assert(h2 =~= h0) by {
        assert forall|x: (u32, Seq<u8>)| #[trigger] h2.count(x) == h0.count(x) by {
            assert(h1.add(mt.add(ms)).count(x) == h0.add(mt).count(x));
            assert(h2.add(mr).count(x) == h1.add(ms.add(mr)).count(x));
        }
    }
}

/// The bytes after [`move_down`](super::even) (`after`, from `before`): the leaf at `leaf`
/// holds its edges from the `k`-th of `n` at its front, and nothing outside its page's body
/// changed.
pub(in crate::bucket) open spec fn moved_down(after: Map<nat, u8>, before: Map<nat, u8>, leaf: u64, nk: (int, int), w: int, ids: Ids) -> bool {
    let (n, k) = nk;
    let a = leaf_arrays(leaf, w, ids);
    &&& after.dom() == before.dom()
    &&& forall|x: nat| #[trigger] before.contains_key(x) && !(leaf <= x < leaf + BODY) ==> after[x] == before[x]
    &&& bytes_of(after, a.0 as nat, ids.off(n - k) as nat) == bytes_of(before, (a.0 + ids.off(k)) as nat, ids.off(n - k) as nat)
    &&& bytes_of(after, a.1 as nat, (w * (n - k)) as nat) == bytes_of(before, (a.1 + w * k) as nat, (w * (n - k)) as nat)
}

/// The bytes [`copy_after`](super::copy_after) leaves: the `m` edges of the leaf at `leaves.1`
/// copied after the `n` of the leaf at `leaves.0`, nothing outside its page's body changed.
pub(in crate::bucket) open spec fn copied_after(after: Map<nat, u8>, before: Map<nat, u8>, leaves: (u64, u64), nm: (int, int), w: int, ids: Ids) -> bool {
    let (n, m) = nm;
    let (a0, a1) = (leaf_arrays(leaves.0, w, ids), leaf_arrays(leaves.1, w, ids));
    &&& after.dom() == before.dom()
    &&& forall|a: nat| #[trigger] before.contains_key(a) && !(leaves.0 <= a < leaves.0 + BODY) ==> after[a] == before[a]
    &&& bytes_of(after, a0.0 as nat, ids.off(n) as nat) == bytes_of(before, a0.0 as nat, ids.off(n) as nat)
    &&& bytes_of(after, a0.1 as nat, (w * n) as nat) == bytes_of(before, a0.1 as nat, (w * n) as nat)
    &&& bytes_of(after, (a0.0 + ids.off(n)) as nat, ids.off(m) as nat) == bytes_of(before, a1.0 as nat, ids.off(m) as nat)
    &&& bytes_of(after, (a0.1 + w * n) as nat, (w * m) as nat) == bytes_of(before, a1.1 as nat, (w * m) as nat)
}

/// The ranges [`move_down`](super::even) moves lie in the leaf's page, and its offsets do not
/// overflow.
pub(in crate::bucket) proof fn lemma_down_owns<M: Memory>(store: &Store<M>, leaf: u64, nk: (int, int), w: int, ids: Ids)
    requires
        0 <= w <= crate::edge::MAX_WIDTH,
        0 <= nk.1 <= nk.0 <= leaf_cap_of(w, ids),
        leaf + PAGE <= u64::MAX,
        store.owns(leaf as int, PAGE as int),
    ensures
        ({
            let (n, k) = nk;
            let a = leaf_arrays(leaf, w, ids);
            &&& 0 <= w * k && 0 <= w * (n - k) && w * k + w * (n - k) == w * n
            &&& (n - k) * w == w * (n - k)
            &&& w * (n - k) <= PAGE && ids.off(n - k) <= PAGE
            &&& a.0 + ids.off(n) <= leaf + PAGE
            &&& a.1 + w * n <= leaf + PAGE
            &&& store.owns(a.0 as int, ids.off(n))
            &&& store.owns(a.1 as int, w * n)
            &&& store.owns(a.0 + ids.off(k), ids.off(n - k))
            &&& store.owns(a.1 + w * k, w * (n - k))
            &&& store.owns(a.0 as int, ids.off(n - k))
            &&& store.owns(a.1 as int, w * (n - k))
        }),
{
    let (n, k) = nk;
    lemma_leaf(w, n, ids);
    lemma_leaf(w, n - k, ids);
    assert(0 <= w * k && 0 <= w * (n - k) && w * k + w * (n - k) == w * n && (n - k) * w == w * (n - k) && w * (n - k) <= w * n)
        by (nonlinear_arith) requires 0 <= w, 0 <= k <= n;
}

/// The bytes of [`move_down`](super::even): the targets (`a`), then the values, moved down by
/// `k` edges.
pub(in crate::bucket) proof fn lemma_down_bytes(maps: (Map<nat, u8>, Map<nat, u8>, Map<nat, u8>), leaf: u64, nk: (int, int), w: int, ids: Ids)
    requires
        ({
            let (s, a, b) = maps;
            let (n, k) = nk;
            let x = leaf_arrays(leaf, w, ids);
            &&& 0 <= w <= crate::edge::MAX_WIDTH
            &&& 0 <= k <= n <= leaf_cap_of(w, ids)
            &&& leaf + PAGE <= u64::MAX
            &&& owned(s, leaf as int, PAGE as int)
            &&& a == placed_map(s, x.0 as int, bytes_of(s, (x.0 + ids.off(k)) as nat, ids.off(n - k) as nat))
            &&& b == placed_map(a, x.1 as int, bytes_of(a, (x.1 + w * k) as nat, (w * (n - k)) as nat))
        }),
    ensures
        moved_down(maps.2, maps.0, leaf, nk, w, ids),
{
    let (s, a, b) = maps;
    let (n, k) = nk;
    let x = leaf_arrays(leaf, w, ids);
    lemma_leaf(w, n, ids);
    lemma_leaf(w, n - k, ids);
    assert(0 <= w * k && 0 <= w * (n - k) && w * k + w * (n - k) == w * n && w * (n - k) <= w * n)
        by (nonlinear_arith) requires 0 <= w, 0 <= k <= n;
    assert(x.1 == leaf + ids.off(leaf_cap_of(w, ids)));
    assert(owned(s, x.0 as int, ids.off(n)) && owned(s, x.1 as int, w * n));
    assert(a.dom() == s.dom() && b.dom() == s.dom());
    let (ts, vs) = (bytes_of(s, (x.0 + ids.off(k)) as nat, ids.off(n - k) as nat), bytes_of(a, (x.1 + w * k) as nat, (w * (n - k)) as nat));
    lemma_inside(s, x.0 as int, ts, 0, ids.off(n - k));
    assert(ts.subrange(0, ids.off(n - k)) =~= ts);
    lemma_outside(a, x.1 as int, vs, x.0 as int, ids.off(n - k));
    lemma_outside(s, x.0 as int, ts, x.1 + w * k, w * (n - k));
    lemma_inside(a, x.1 as int, vs, 0, w * (n - k));
    assert(vs.subrange(0, w * (n - k)) =~= vs);
    assert forall|y: nat| #[trigger] s.contains_key(y) && !(leaf <= y < leaf + BODY) implies b[y] == s[y] by {
        assert(!(x.0 <= y < x.0 + ids.off(n - k)));
        assert(!(x.1 <= y < x.1 + w * (n - k)));
    }
}

/// The leaf page of `path` holds none of the bytes of entry `j` of its directory.
proof fn lemma_entry_apart<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path, j: int)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
        0 <= j < path.leaves,
    ensures
        forall|a: nat| entry_in(store, path.directory as int, path.leaf as int).leaf <= a
            < entry_in(store, path.directory as int, path.leaf as int).leaf + BODY
            ==> !#[trigger] entry_set(path.directory as int, j).contains(a),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let leaf = entry_in(store, d, l).leaf;
    let r = path_r(store, hub.0, path);
    let pos = path_pos(store, top, path);
    lemma_path(store, top, count, w, path);
    lemma_pages(store, top, count, w);
    let di = dir_at(store, top, r);
    lemma_directory(store, top, count, w, r);
    lemma_tables(store, top, count, w);
    assert(hub_pages(store, top)[di] == d && hub_pages(store, top)[leaf_at(store, top, pos)] == leaf);
    assert(d != leaf);
    lemma_page_ok(store, top, count, w, di);
    assert(leaf_ok(store, entry_in(store, d, l), w));
    lemma_hub_page_owns(store, d);
    lemma_entry_in_body(d, l);
    lemma_entry_in_body(d, j);
    assert forall|a: nat| leaf <= a < leaf + BODY implies !#[trigger] entry_set(d, j).contains(a) by {
        if entry_set(d, j).contains(a) {
            lemma_body_apart(d, leaf as int, a as int);
        }
    }
}

/// The first step of [`even_left`](super::even): the first `k` edges of the leaf after that of
/// `path` copied after its own (`ma`), and its entry written as it was (`sa`), leave the hub as
/// it was.
#[verifier::rlimit(100)]
#[verifier::spinoff_prover]
proof fn lemma_left_copied<M: Memory>(sa: &Store<M>, ma: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, k: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        path_ok(before, hub.0, path),
        path.leaf + 1 < path.leaves,
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
            let ids = e0.ids;
            &&& e0.tail == 0
            &&& e1.ids == ids
            &&& e1.tail == 0
            &&& 0 < k
            &&& e0.sorted + k <= e1.sorted
            &&& copied_after(ma.owned(), before.owned(), (e0.leaf, e1.leaf), (e0.sorted as int, k), hub.2, ids)
            &&& sa.owned() == placed_map(ma.owned(), entry_spec(d, l), entry_bytes(e0))
        }),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            let next = Path { leaf: (path.leaf + 1) as u32, ..path };
            let pos = path_pos(before, top, path);
            let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
            let ids = e0.ids;
            let from = leaf_arrays(e0.leaf, w, ids);
            let cp = ((from.0 + ids.off(e0.sorted as int)) as u64, (from.1 + w * e0.sorted) as u64);
            &&& hub_ok(sa, top, count, w)
            &&& hub_leaves(sa, top) == hub_leaves(before, top)
            &&& hub_pages(sa, top) == hub_pages(before, top)
            &&& hub_fences(sa, top) == hub_fences(before, top)
            &&& hub_targets(sa, top, w) == hub_targets(before, top, w)
            &&& hub_frame(sa, before, top)
            &&& hub_edges(sa, top, w).to_multiset() == hub_edges(before, top, w).to_multiset()
            &&& path_ok(sa, top, path)
            &&& path_pos(sa, top, path) == pos
            &&& path_pos(before, top, next) == pos + 1
            &&& entry_in(sa, d, l) == e0
            &&& entry_in(sa, d, l + 1) == e1
            &&& leaf_edges(sa, e0, w) == leaf_edges(before, e0, w)
            &&& leaf_edges(sa, e1, w) == leaf_edges(before, e1, w)
            &&& run_edges(sa, cp, k, w, ids) == leaf_edges(before, e1, w).take(k)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let next = Path { leaf: (path.leaf + 1) as u32, ..path };
    let pos = path_pos(before, top, path);
    let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
    let ids = e0.ids;
    let (m, n) = (e0.sorted as int, e1.sorted as int);
    let (from, to) = (leaf_arrays(e0.leaf, w, ids), leaf_arrays(e1.leaf, w, ids));
    let cp = ((from.0 + ids.off(m)) as u64, (from.1 + w * m) as u64);
    let (lo, ro) = (leaf_edges(before, e0, w), leaf_edges(before, e1, w));
    lemma_pair_ready(before, hub, path);
    lemma_path(before, top, count, w, path);
    lemma_path(before, top, count, w, next);
    assert(path_pos(before, top, next) == pos + 1);
    let leaves = hub_leaves(before, top);
    assert(leaves[pos] == e0 && leaves[pos + 1] == e1);
    lemma_leaf_ascends(before, e0, w);
    lemma_leaf(w, m + k, ids);
    lemma_leaf(w, n, ids);
    lemma_leaf(w, k, ids);
    assert(0 <= w * m && 0 <= w * k && w * m + w * k == w * (m + k)) by (nonlinear_arith) requires 0 <= m, 0 <= k, 0 <= w;
    assert(cp.0 == from.0 + ids.off(m) && cp.1 == from.1 + w * m);
    // The leaf keeps its edges.
    lemma_moved_bytes(ma, before, (from, from), (0, m), w, ids);
    assert(run_edges(before, from, m, w, ids).skip(0) =~= lo);
    assert(hub_fences(before, top).update(pos, e0.fence) =~= hub_fences(before, top)) by {
        lemma_directory(before, top, count, w, path_r(before, top, path));
        lemma_fence(before, d, l);
    }
    assert(hub_targets(before, top, w)[pos] =~= targets_of(lo));
    assert(hub_targets(before, top, w).update(pos, targets_of(lo)) =~= hub_targets(before, top, w));
    lemma_entry_in_fits(before, d, l);
    lemma_rewritten(sa, ma, before, hub, path, e0, lo);
    assert(hub_leaves(sa, top) =~= hub_leaves(before, top));
    lemma_path(sa, top, count, w, next);
    // The copied edges are the next leaf's first.
    lemma_moved_bytes(ma, before, (to, cp), (0, k), w, ids);
    lemma_run_split(before, to, k, n - k, w, ids);
    assert(run_edges(before, to, k, w, ids).skip(0) =~= ro.take(k));
    lemma_entry(e0);
    lemma_leaf_apart(before, hub, path);
    assert forall|x: nat| cp.0 <= x < cp.0 + ids.off(k) implies #[trigger] sa.owned()[x] == ma.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + BODY);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    assert forall|x: nat| cp.1 <= x < cp.1 + w * k implies #[trigger] sa.owned()[x] == ma.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + BODY);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    lemma_same_edges(sa, ma, cp, k, w, ids);
    // The hub's edges are the same.
    broadcast use vstd::multiset::group_multiset_axioms;
    let (h0, h1) = (hub_edges(before, top, w).to_multiset(), hub_edges(sa, top, w).to_multiset());
    assert(h1 =~= h0) by {
        assert forall|x: (u32, Seq<u8>)| #[trigger] h1.count(x) == h0.count(x) by {
            assert(h1.add(lo.to_multiset()).count(x) == h0.add(lo.to_multiset()).count(x));
        }
    }
}

/// The second step of [`even_left`](super::even): the leaf after that of `path` (`e1`) dropping
/// its first `k` edges (`mb`), and its entry written with its fence at the new first (`sb`),
/// leaves the hub right without them, and the leaf of `path`'s page as it was.
#[verifier::rlimit(100)]
#[verifier::spinoff_prover]
proof fn lemma_left_dropped<M: Memory>(sb: &Store<M>, mb: &Store<M>, sa: &Store<M>, hub: (int, int, int), path: Path, e: Entry, k: int)
    requires
        hub_ok(sa, hub.0, hub.1, hub.2),
        path_ok(sa, hub.0, path),
        path.leaf + 1 < path.leaves,
        ({
            let (top, w) = (hub.0, hub.2);
            let (d, l) = (path.directory as int, path.leaf as int);
            let pos = path_pos(sa, top, path);
            let e1 = entry_in(sa, d, l + 1);
            let ids = e1.ids;
            let t = targets_of(leaf_edges(sa, e1, w));
            &&& e1.tail == 0
            &&& 0 < k < e1.sorted
            &&& moved_down(mb.owned(), sa.owned(), e1.leaf, (e1.sorted as int, k), w, ids)
            &&& e.leaf == e1.leaf
            &&& e.fence == nth_of(mb, e1.leaf as int, 0, ids)
            &&& e.tail == 0
            &&& e.ids == ids
            &&& e.sorted == e1.sorted - k
            &&& sb.owned() == placed_map(mb.owned(), entry_spec(d, l + 1), entry_bytes(e))
            &&& fenced(hub_fences(sa, top).update(pos + 1, t[k]), hub_targets(sa, top, w).update(pos + 1, t.skip(k)))
        }),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            let pos = path_pos(sa, top, path);
            let (e0, e1) = (entry_in(sa, d, l), entry_in(sa, d, l + 1));
            let ids = e1.ids;
            let ro = leaf_edges(sa, e1, w);
            &&& hub_ok(sb, top, count - k, w)
            &&& hub_leaves(sb, top) == hub_leaves(sa, top).update(pos + 1, e)
            &&& hub_pages(sb, top) == hub_pages(sa, top)
            &&& hub_fences(sb, top) == hub_fences(sa, top).update(pos + 1, e.fence)
            &&& hub_targets(sb, top, w) == hub_targets(sa, top, w).update(pos + 1, targets_of(ro.skip(k)))
            &&& hub_frame(sb, sa, top)
            &&& hub_edges(sb, top, w).to_multiset().add(ro.to_multiset()) == hub_edges(sa, top, w).to_multiset().add(ro.skip(k).to_multiset())
            &&& e.fence == targets_of(ro)[k]
            &&& path_ok(sb, top, path)
            &&& path_pos(sb, top, path) == pos
            &&& entry_in(sb, d, l) == e0
            &&& entry_in(sb, d, l + 1) == e
            &&& leaf_edges(sb, e0, w) == leaf_edges(sa, e0, w)
            &&& forall|x: nat| e0.leaf <= x < e0.leaf + BODY ==> #[trigger] sb.owned()[x] == sa.owned()[x]
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let next = Path { leaf: (path.leaf + 1) as u32, ..path };
    let pos = path_pos(sa, top, path);
    let (e0, e1) = (entry_in(sa, d, l), entry_in(sa, d, l + 1));
    let ids = e1.ids;
    let n = e1.sorted as int;
    let to = leaf_arrays(e1.leaf, w, ids);
    let ro = leaf_edges(sa, e1, w);
    lemma_pair_ready(sa, hub, path);
    lemma_path(sa, top, count, w, path);
    lemma_path(sa, top, count, w, next);
    assert(path_pos(sa, top, next) == pos + 1);
    let leaves = hub_leaves(sa, top);
    assert(leaves[pos] == e0 && leaves[pos + 1] == e1);
    lemma_leaf(w, n, ids);
    lemma_leaf(w, k, ids);
    assert(0 <= w * k) by (nonlinear_arith) requires 0 <= k, 0 <= w;
    let src = ((to.0 + ids.off(k)) as u64, (to.1 + w * k) as u64);
    lemma_run_split(sa, to, k, n - k, w, ids);
    assert(ro.skip(k) =~= run_edges(sa, src, n - k, w, ids));
    lemma_moved_bytes(mb, sa, (to, to), (k, n - k), w, ids);
    assert(run_edges(mb, to, n - k, w, ids) == ro.skip(k));
    lemma_leaf_word(mb, e, w);
    assert(e.fence == ro.skip(k)[0].0);
    lemma_leaf_ascends(sa, e1, w);
    assert(targets_of(ro.skip(k)) =~= targets_of(ro).skip(k));
    assert forall|a: int, b: int| 0 <= a <= b < n - k implies #[trigger] targets_of(ro.skip(k))[a] <= #[trigger] targets_of(ro.skip(k))[b] by {
        assert(targets_of(ro.skip(k))[a] == targets_of(ro)[k + a] && targets_of(ro.skip(k))[b] == targets_of(ro)[k + b]);
    }
    lemma_rewritten(sb, mb, sa, hub, next, e, ro.skip(k));
    lemma_path(sb, top, count - k, w, path);
    assert(hub_leaves(sb, top)[pos] == e0);
    // The leaf of `path` is on another page than the next one, and holds no entry.
    lemma_pages(sa, top, count, w);
    assert(e0.leaf != e1.leaf) by {
        lemma_tables(sa, top, count, w);
        assert(hub_pages(sa, top)[leaf_at(sa, top, pos)] == e0.leaf);
        assert(hub_pages(sa, top)[leaf_at(sa, top, pos + 1)] == e1.leaf);
    }
    lemma_entry_apart(sa, hub, path, l + 1);
    lemma_entry(e);
    assert forall|x: nat| e0.leaf <= x < e0.leaf + BODY implies #[trigger] sb.owned()[x] == sa.owned()[x] by {
        assert(sa.owned().dom().contains(x));
        assert(!entry_set(d, l + 1).contains(x));
        if e1.leaf <= x < e1.leaf + BODY {
            lemma_page_apart(e0.leaf as int, e1.leaf as int, x as int);
        }
    }
}

/// [`even_left`](super::even) leaves the hub right with the same edges: the first `k` edges of
/// the leaf after that of `path` copied after its own (`ma`, its entry rewritten as it was in
/// `sa`), dropped from the next leaf (`mb`, its entry written in `sb`), and taken in by the
/// leaf's entry (`after`).
#[verifier::rlimit(100)]
#[verifier::spinoff_prover]
pub(in crate::bucket::hub) proof fn lemma_left_done<M: Memory>(stores: (&Store<M>, &Store<M>, &Store<M>, &Store<M>, &Store<M>, &Store<M>), hub: (int, int, int), path: Path, entries: (Entry, Entry), k: int)
    requires
        hub_ok(stores.5, hub.0, hub.1, hub.2),
        path_ok(stores.5, hub.0, path),
        path.leaf + 1 < path.leaves,
        ({
            let (after, sb, mb, sa, ma, before) = stores;
            let (d, l) = (path.directory as int, path.leaf as int);
            let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
            let ids = e0.ids;
            let (m, n) = (e0.sorted as int, e1.sorted as int);
            &&& e0.tail == 0
            &&& e1.ids == ids
            &&& e1.tail == 0
            &&& m + 2 <= n
            &&& k == (n - m) / 2
            &&& copied_after(ma.owned(), before.owned(), (e0.leaf, e1.leaf), (m, k), hub.2, ids)
            &&& sa.owned() == placed_map(ma.owned(), entry_spec(d, l), entry_bytes(e0))
            &&& moved_down(mb.owned(), sa.owned(), e1.leaf, (n, k), hub.2, ids)
            &&& entries.1.leaf == e1.leaf
            &&& entries.1.fence == nth_of(mb, e1.leaf as int, 0, ids)
            &&& entries.1.tail == 0
            &&& entries.1.ids == ids
            &&& entries.1.sorted == n - k
            &&& sb.owned() == placed_map(mb.owned(), entry_spec(d, l + 1), entry_bytes(entries.1))
            &&& entries.0.leaf == e0.leaf
            &&& entries.0.fence == e0.fence
            &&& entries.0.tail == 0
            &&& entries.0.ids == ids
            &&& entries.0.sorted == m + k
            &&& after.owned() == placed_map(sb.owned(), entry_spec(d, l), entry_bytes(entries.0))
        }),
    ensures
        ({
            let (after, before) = (stores.0, stores.5);
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            let pos = path_pos(before, top, path);
            &&& hub_ok(after, top, count, w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset()
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& hub_fences(after, top) == hub_fences(before, top).update(pos + 1, entries.1.fence)
            &&& path_ok(after, top, path)
            &&& path_pos(after, top, path) == pos
            &&& entries.0 == entry_in(after, d, l)
            &&& entries.1 == entry_in(after, d, l + 1)
        }),
{
    let (after, sb, mb, sa, ma, before) = stores;
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let next = Path { leaf: (path.leaf + 1) as u32, ..path };
    let pos = path_pos(before, top, path);
    let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
    let ids = e0.ids;
    let (m, n) = (e0.sorted as int, e1.sorted as int);
    let c = m + k;
    let from = leaf_arrays(e0.leaf, w, ids);
    let cp = ((from.0 + ids.off(m)) as u64, (from.1 + w * m) as u64);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    let (lo, ro) = (leaf_edges(before, e0, w), leaf_edges(before, e1, w));
    lemma_pair_ready(before, hub, path);
    lemma_path(before, top, count, w, path);
    lemma_path(before, top, count, w, next);
    let leaves = hub_leaves(before, top);
    assert(leaves[pos] == e0 && leaves[pos + 1] == e1);
    lemma_leaf_ascends(before, e0, w);
    lemma_leaf_ascends(before, e1, w);
    assert(targets[pos] =~= targets_of(lo) && targets[pos + 1] =~= targets_of(ro));
    let u = targets[pos] + targets[pos + 1];
    lemma_fence_even(fences, targets, pos, c);
    // The fences are right with the leaf of `path` as it was and the next one cut.
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let after_two = targets.update(pos, u.take(c)).update(pos + 1, u.skip(c));
    assert forall|t: u32| #[trigger] targets[pos].to_multiset().count(t) <= after_two[pos].to_multiset().count(t) by {
        assert(u.take(c) =~= targets[pos] + targets_of(ro.take(k)));
        vstd::seq_lib::lemma_multiset_commutative(targets[pos], targets_of(ro.take(k)));
    }
    lemma_fewer_keeps(fences.update(pos + 1, u[c]), after_two, pos, targets[pos]);
    assert(after_two.update(pos, targets[pos]) =~= targets.update(pos + 1, u.skip(c)));
    assert(u.skip(c) =~= targets_of(ro).skip(k));
    assert(u[c] == targets_of(ro)[k]);
    // The first step copies, the second drops.
    lemma_left_copied(sa, ma, before, hub, path, k);
    lemma_left_dropped(sb, mb, sa, hub, path, entries.1, k);
    // The third takes the copied edges in.
    lemma_leaf(w, c, ids);
    assert(0 <= w * m && 0 <= w * k && w * m + w * k == w * c) by (nonlinear_arith) requires 0 <= m, 0 <= k, 0 <= w, c == m + k;
    lemma_run_split(sb, from, m, k, w, ids);
    assert(cp.0 == from.0 + ids.off(m) && cp.1 == from.1 + w * m);
    lemma_same_edges(sb, sa, cp, k, w, ids);
    let s = lo + ro.take(k);
    assert(run_edges(sb, from, c, w, ids) == s);
    assert(targets_of(s) =~= u.take(c));
    assert forall|a: int, b: int| 0 <= a <= b < c implies #[trigger] targets_of(s)[a] <= #[trigger] targets_of(s)[b] by {
        assert(targets_of(s)[a] == u[a] && targets_of(s)[b] == u[b]);
    }
    assert(hub_fences(sb, top).update(pos, e0.fence) =~= fences.update(pos + 1, u[c])) by {
        lemma_directory(before, top, count, w, path_r(before, top, path));
        lemma_fence(before, d, l);
    }
    assert(targets_of(ro.skip(k)) =~= u.skip(c));
    assert(hub_targets(sb, top, w) == targets.update(pos + 1, targets_of(ro.skip(k))));
    assert(hub_targets(sb, top, w).update(pos, targets_of(s)) =~= after_two);
    lemma_rewritten(after, sb, sb, (top, count - k, w), path, entries.0, s);
    lemma_path(after, top, count, w, next);
    // The hub keeps its edges: the next leaf lost its first ones, which the leaf gained.
    broadcast use vstd::multiset::group_multiset_axioms;
    let (h0, hb, h2) = (
        hub_edges(before, top, w).to_multiset(),
        hub_edges(sb, top, w).to_multiset(),
        hub_edges(after, top, w).to_multiset(),
    );
    let (ml, mt, ms) = (lo.to_multiset(), ro.take(k).to_multiset(), ro.skip(k).to_multiset());
    assert(ro =~= ro.take(k) + ro.skip(k));
    vstd::seq_lib::lemma_multiset_commutative(ro.take(k), ro.skip(k));
    vstd::seq_lib::lemma_multiset_commutative(lo, ro.take(k));
    assert(h2 =~= h0) by {
        assert forall|x: (u32, Seq<u8>)| #[trigger] h2.count(x) == h0.count(x) by {
            assert(hb.add(mt.add(ms)).count(x) == h0.add(ms).count(x));
            assert(h2.add(ml).count(x) == hb.add(ml.add(mt)).count(x));
        }
    }
}

/// After evening out leaves `q` and `q + 1`, with the fence between them now `f`, a target that
/// went to one of them (leaf `k.1`) goes to leaf `q + 1` if it is at least `f`, or else to `q`.
pub(in crate::bucket::hub) proof fn lemma_even_for(fences: Seq<u32>, t: u32, k: (int, int), f: u32)
    requires
        leaf_for(fences, t, k.1),
        k.1 == k.0 || k.1 == k.0 + 1,
        0 <= k.0,
        k.0 + 1 < fences.len(),
        forall|a: int, b: int| 0 <= a <= b < fences.len() ==> #[trigger] fences[a] <= #[trigger] fences[b],
    ensures
        t >= f ==> leaf_for(fences.update(k.0 + 1, f), t, k.0 + 1),
        t < f ==> leaf_for(fences.update(k.0 + 1, f), t, k.0),
{
    let q = k.0;
    assert(fences[q] <= fences[q + 1]);
}

/// Two steps that each kept the hub's pages and every byte outside them keep both.
pub(in crate::bucket::hub) proof fn lemma_frame_twice<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, top: int)
    requires
        hub_frame(mid, before, top),
        hub_pages(mid, top) == hub_pages(before, top),
        hub_frame(after, mid, top),
        hub_pages(after, top) == hub_pages(mid, top),
    ensures
        hub_frame(after, before, top),
        hub_pages(after, top) == hub_pages(before, top),
{
}

/// `entries` are those of the leaf of `path` and the next one in the right hub `hub`, their
/// targets as wide as each other's.
pub(in crate::bucket::hub) open spec fn pair_at<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path, entries: (Entry, Entry)) -> bool {
    &&& hub_ok(store, hub.0, hub.1, hub.2)
    &&& path_ok(store, hub.0, path)
    &&& path.leaf + 1 < path.leaves
    &&& entries.0 == entry_in(store, path.directory as int, path.leaf as int)
    &&& entries.1 == entry_in(store, path.directory as int, path.leaf + 1)
    &&& entries.0.ids == entries.1.ids
}

/// The pair of leaves at `path`, evened out from `before` with entries `entries` now, each with
/// room and targets `ids` wide, leaves the hub right with the same edges and pages, and every fence
/// but the one between them as it was.
pub(in crate::bucket::hub) open spec fn pair_evened<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, entries: (Entry, Entry), ids: Ids) -> bool {
    let (top, count, w) = hub;
    &&& hub_ok(after, top, count, w)
    &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset()
    &&& hub_frame(after, before, top)
    &&& hub_pages(after, top) == hub_pages(before, top)
    &&& hub_fences(after, top) == hub_fences(before, top).update(path_pos(before, top, path) + 1, entries.1.fence)
    &&& path_ok(after, top, path)
    &&& path_pos(after, top, path) == path_pos(before, top, path)
    &&& entries.0 == entry_in(after, path.directory as int, path.leaf as int)
    &&& entries.1 == entry_in(after, path.directory as int, path.leaf + 1)
    &&& entries.0.ids == ids
    &&& entries.1.ids == ids
    &&& entries.0.sorted + entries.0.tail < leaf_cap_of(w, ids)
    &&& entries.1.sorted + entries.1.tail < leaf_cap_of(w, ids)
}

} // verus!
