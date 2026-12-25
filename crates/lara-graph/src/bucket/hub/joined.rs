//! Lemmas for joining two leaves of a directory: the second's edges copied after the first's,
//! whose tail was merged, and the second's entry removed. The hub keeps its edges, in order, and
//! its fences but the second leaf's, and lists every page it did but the second leaf's.

use super::held::{lemma_hub_given, lemma_pages_placed, pages_set};
use super::model::*;
use super::shape::*;
use super::spine::{lemma_kept_but, lemma_spine};
use super::{Entry, Path};
use crate::bucket::hub::fence::fenced;
use crate::bucket::run::{run_edges, run_of};
use crate::bucket::search::{nth_of, run_ascending, word_of};
use crate::bucket::{BODY, DIRECTORY_MAX, ENTRY, MAX_TAIL};
use crate::edge::MAX_WIDTH;
use crate::store::ids::Ids;
use crate::store::le::u32_bytes;
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of, lemma_inside, lemma_outside, placed_map};
use vstd::prelude::*;

verus! {

broadcast use lemma_aligned_end;

/// Removing entry `l` of sequence `r` removes it from the flattening at `r`'s start plus `l`.
pub(in crate::bucket) proof fn lemma_flat_remove<A>(ts: Seq<Seq<A>>, r: int, l: int)
    requires
        0 <= r < ts.len(),
        0 <= l < ts[r].len(),
    ensures
        ts.update(r, ts[r].remove(l)).flatten() == ts.flatten().remove(ts.take(r).flatten().len() + l),
        ts.update(r, ts[r].remove(l)).take(r) == ts.take(r),
{
    let after = ts.update(r, ts[r].remove(l));
    assert(ts =~= ts.take(r) + seq![ts[r]] + ts.skip(r + 1));
    assert(after =~= ts.take(r) + seq![ts[r].remove(l)] + ts.skip(r + 1));
    lemma_flat_concat(ts.take(r) + seq![ts[r]], ts.skip(r + 1));
    lemma_flat_concat(ts.take(r), seq![ts[r]]);
    lemma_flat_concat(ts.take(r) + seq![ts[r].remove(l)], ts.skip(r + 1));
    lemma_flat_concat(ts.take(r), seq![ts[r].remove(l)]);
    lemma_flat_one(ts[r]);
    lemma_flat_one(ts[r].remove(l));
    assert(after.take(r) =~= ts.take(r));
    assert(after.flatten() =~= ts.flatten().remove(ts.take(r).flatten().len() + l));
}

/// Joining sequence `p + 1` onto sequence `p` keeps the flattening.
pub(in crate::bucket) proof fn lemma_flat_join<A>(m: Seq<Seq<A>>, p: int)
    requires
        0 <= p,
        p + 1 < m.len(),
    ensures
        m.update(p, m[p] + m[p + 1]).remove(p + 1).flatten() == m.flatten(),
{
    let after = m.update(p, m[p] + m[p + 1]).remove(p + 1);
    assert(m =~= m.take(p) + seq![m[p], m[p + 1]] + m.skip(p + 2));
    assert(after =~= m.take(p) + seq![m[p] + m[p + 1]] + m.skip(p + 2));
    lemma_flat_concat(m.take(p) + seq![m[p], m[p + 1]], m.skip(p + 2));
    lemma_flat_concat(m.take(p), seq![m[p], m[p + 1]]);
    lemma_flat_concat(m.take(p) + seq![m[p] + m[p + 1]], m.skip(p + 2));
    lemma_flat_concat(m.take(p), seq![m[p] + m[p + 1]]);
    lemma_flat_two(m[p], m[p + 1]);
    lemma_flat_one(m[p] + m[p + 1]);
}

/// Fences right for leaves stay right with leaf `p + 1` joined onto leaf `p` and its fence
/// dropped.
pub(in crate::bucket) proof fn lemma_fenced_join(fences: Seq<u32>, leaves: Seq<Seq<u32>>, p: int)
    requires
        fenced(fences, leaves),
        0 <= p,
        p + 1 < leaves.len(),
    ensures
        fenced(fences.remove(p + 1), leaves.update(p, leaves[p] + leaves[p + 1]).remove(p + 1)),
{
    let (f2, l2) = (fences.remove(p + 1), leaves.update(p, leaves[p] + leaves[p + 1]).remove(p + 1));
    assert forall|a: int, b: int| 0 <= a <= b < f2.len() implies #[trigger] f2[a] <= #[trigger] f2[b] by {
        let (u, v) = (if a <= p { a } else { a + 1 }, if b <= p { b } else { b + 1 });
        assert(f2[a] == fences[u] && f2[b] == fences[v]);
    }
    assert forall|k: int, x: u32| 0 <= k < l2.len() && #[trigger] l2[k].contains(x) implies {
        &&& f2[k] <= x
        &&& (k + 1 < f2.len() ==> x <= f2[k + 1])
    } by {
        if k < p {
            assert(l2[k] == leaves[k]);
            assert(f2[k] == fences[k] && f2[k + 1] == fences[k + 1]);
        } else if k == p {
            let i = choose|i: int| 0 <= i < l2[k].len() && l2[k][i] == x;
            assert(f2[k] == fences[p]);
            if k + 1 < f2.len() {
                assert(f2[k + 1] == fences[p + 2]);
            }
            if i < leaves[p].len() {
                assert(leaves[p][i] == x);
                assert(leaves[p].contains(x));
                assert(x <= fences[p + 1]);
                if p + 2 < fences.len() {
                    assert(fences[p + 1] <= fences[p + 2]);
                }
            } else {
                assert(leaves[p + 1][i - leaves[p].len()] == x);
                assert(leaves[p + 1].contains(x));
                assert(fences[p] <= fences[p + 1]);
            }
        } else {
            assert(l2[k] == leaves[k + 1]);
            assert(leaves[k + 1].contains(x));
            assert(f2[k] == fences[k + 1]);
            if k + 1 < f2.len() {
                assert(f2[k + 1] == fences[k + 2]);
            }
        }
    }
}

/// Removing a value from distinct values keeps them distinct.
pub(in crate::bucket) proof fn lemma_remove_distinct(s: Seq<int>, j: int)
    requires
        0 <= j < s.len(),
        forall|a: int, b: int| 0 <= a < b < s.len() ==> #[trigger] s[a] != #[trigger] s[b],
    ensures
        forall|a: int, b: int| 0 <= a < b < s.remove(j).len() ==> #[trigger] s.remove(j)[a] != #[trigger] s.remove(j)[b],
        forall|a: int| 0 <= a < s.remove(j).len() ==> #[trigger] s.remove(j)[a] != s[j],
{
    let t = s.remove(j);
    assert forall|a: int, b: int| 0 <= a < b < t.len() implies #[trigger] t[a] != #[trigger] t[b] by {
        let (u, v) = (if a < j { a } else { a + 1 }, if b < j { b } else { b + 1 });
        assert(t[a] == s[u] && t[b] == s[v]);
    }
    assert forall|a: int| 0 <= a < t.len() implies #[trigger] t[a] != s[j] by {
        let u = if a < j { a } else { a + 1 };
        assert(t[a] == s[u]);
    }
}

/// The entry of leaf `es.0` with leaf `es.1`'s edges after its own.
pub(super) open spec fn joined_entry(es: (Entry, Entry)) -> Entry {
    Entry { sorted: (es.0.sorted + es.1.sorted) as u32, tail: es.1.tail, ..es.0 }
}

/// What [`lemma_leaves_joined`] asks: the leaf of `path`, whose tail is merged, and the next
/// one hold a leaf of edges at most, their targets as wide as each other's; the next one's edges copied after the leaf's (`copied`),
/// and the directory rewritten to list the joined leaf in place of the two (`after`).
pub(super) open spec fn leaves_joined<M: Memory>(after: &Store<M>, copied: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path) -> bool {
    let top = hub.0;
    let w = hub.2;
    let d = path.directory as int;
    let l = path.leaf as int;
    let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
    let ids = e0.ids;
    let (n, m) = (e0.sorted as int, (e1.sorted + e1.tail) as int);
    let (a0, a1) = (leaf_arrays(e0.leaf, w, ids), leaf_arrays(e1.leaf, w, ids));
    &&& hub_ok(before, top, hub.1, w)
    &&& path_ok(before, top, path)
    &&& path.leaf + 1 < path.leaves
    &&& e0.tail == 0
    &&& e1.ids == e0.ids
    &&& n + m <= leaf_cap_of(w, ids)
    &&& copied.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(e0.leaf <= a < e0.leaf + BODY)
        ==> copied.owned()[a] == before.owned()[a]
    &&& bytes_of(copied.owned(), a0.0 as nat, ids.off(n) as nat) == bytes_of(before.owned(), a0.0 as nat, ids.off(n) as nat)
    &&& bytes_of(copied.owned(), a0.1 as nat, (w * n) as nat) == bytes_of(before.owned(), a0.1 as nat, (w * n) as nat)
    &&& bytes_of(copied.owned(), (a0.0 + ids.off(n)) as nat, ids.off(m) as nat) == bytes_of(before.owned(), a1.0 as nat, ids.off(m) as nat)
    &&& bytes_of(copied.owned(), (a0.1 + w * n) as nat, (w * m) as nat) == bytes_of(before.owned(), a1.1 as nat, (w * m) as nat)
    &&& only_page(after, copied, d)
    &&& table(after, d) == table(before, d).update(l, joined_entry((e0, e1))).remove(l + 1)
    &&& level_of(word_of(after, d)) == 0
}

/// A run of `n + m` edges is its first `n`, then the `m` after them.
pub(in crate::bucket) proof fn lemma_run_split<M: Memory>(store: &Store<M>, arrays: (u64, u64), n: int, m: int, w: int, ids: Ids)
    requires
        0 <= n,
        0 <= m,
        0 <= w,
        arrays.0 + ids.off(n + m) <= u64::MAX,
        arrays.1 + w * (n + m) <= u64::MAX,
    ensures
        run_edges(store, arrays, n + m, w, ids)
            == run_edges(store, arrays, n, w, ids) + run_edges(store, ((arrays.0 + ids.off(n)) as u64, (arrays.1 + w * n) as u64), m, w, ids),
{
    let tail = ((arrays.0 + ids.off(n)) as u64, (arrays.1 + w * n) as u64);
    assert(w * n <= w * (n + m)) by (nonlinear_arith) requires 0 <= n, 0 <= m, 0 <= w;
    assert forall|k: int| 0 <= k < n + m implies #[trigger] run_edges(store, arrays, n + m, w, ids)[k]
        == (run_edges(store, arrays, n, w, ids) + run_edges(store, tail, m, w, ids))[k] by {
        if k >= n {
            assert(w * k == w * n + w * (k - n)) by (nonlinear_arith);
            assert(arrays.0 + ids.off(k) == tail.0 + ids.off(k - n));
        }
    }
    assert(run_edges(store, arrays, n + m, w, ids) =~= run_edges(store, arrays, n, w, ids) + run_edges(store, tail, m, w, ids));
}

/// The leaf joined in [`leaves_joined`] holds the first leaf's edges, then the second's, and is
/// right.
#[verifier::rlimit(40)]
proof fn lemma_joined_leaf<M: Memory>(after: &Store<M>, copied: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path)
    requires
        leaves_joined(after, copied, before, hub, path),
    ensures
        ({
            let (d, l, w) = (path.directory as int, path.leaf as int, hub.2);
            let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
            &&& leaf_edges(after, joined_entry((e0, e1)), w) == leaf_edges(before, e0, w) + leaf_edges(before, e1, w)
            &&& leaf_ok(after, joined_entry((e0, e1)), w)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
    let e = joined_entry((e0, e1));
    let ids = e0.ids;
    let (n, m) = (e0.sorted as int, (e1.sorted + e1.tail) as int);
    let (a0, a1) = (leaf_arrays(e0.leaf, w, ids), leaf_arrays(e1.leaf, w, ids));
    let pos = path_pos(before, top, path);
    let leaves = hub_leaves(before, top);
    lemma_path(before, top, count, w, path);
    let next = Path { leaf: (path.leaf + 1) as u32, ..path };
    assert(path_pos(before, top, next) == pos + 1);
    lemma_path(before, top, count, w, next);
    assert(leaves[pos] == e0 && leaves[pos + 1] == e1);
    assert(leaf_ok(before, e0, w) && leaf_ok(before, e1, w));
    lemma_leaf(w, n + m, ids);
    lemma_leaf(w, n, ids);
    assert(0 <= w * n && w * n + w * m == w * (n + m) && w * (n + m) <= w * leaf_cap_of(w, ids)) by (nonlinear_arith)
        requires 0 <= n, 0 <= m, 0 <= w, n + m <= leaf_cap_of(w, ids);
    // The joined leaf's bytes in `after` are those in `copied`: its page is not the directory's.
    let r = path_r(before, top, path);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, r);
    lemma_pages(before, top, count, w);
    let pages = hub_pages(before, top);
    assert(pages[dir_at(before, top, r)] == d);
    assert(pages[leaf_at(before, top, pos)] == e0.leaf);
    assert(d != e0.leaf as int);
    let a2 = ((a0.0 + ids.off(n)) as u64, (a0.1 + w * n) as u64);
    assert forall|x: nat| a0.0 <= x < a0.0 + ids.off(n + m) implies #[trigger] after.owned()[x] == copied.owned()[x] by {
        assert(before.owned().dom().contains(x));
        if d <= x < body_end(d) {
            lemma_body_apart(d, e0.leaf as int, x as int);
        }
    }
    assert forall|x: nat| a0.1 <= x < a0.1 + w * (n + m) implies #[trigger] after.owned()[x] == copied.owned()[x] by {
        assert(before.owned().dom().contains(x));
        if d <= x < body_end(d) {
            lemma_body_apart(d, e0.leaf as int, x as int);
        }
    }
    crate::bucket::run::lemma_same_edges(after, copied, a0, n + m, w, ids);
    lemma_run_split(copied, a0, n, m, w, ids);
    // The first part is the first leaf's.
    assert forall|x: nat| a0.0 <= x < a0.0 + ids.off(n) implies #[trigger] copied.owned()[x] == before.owned()[x] by {
        assert(bytes_of(copied.owned(), a0.0 as nat, ids.off(n) as nat)[x - a0.0] == bytes_of(before.owned(), a0.0 as nat, ids.off(n) as nat)[x - a0.0]);
    }
    assert forall|x: nat| a0.1 <= x < a0.1 + w * n implies #[trigger] copied.owned()[x] == before.owned()[x] by {
        assert(bytes_of(copied.owned(), a0.1 as nat, (w * n) as nat)[x - a0.1] == bytes_of(before.owned(), a0.1 as nat, (w * n) as nat)[x - a0.1]);
    }
    crate::bucket::run::lemma_same_edges(copied, before, a0, n, w, ids);
    // The second part is the second leaf's.
    lemma_moved_bytes(copied, before, (a1, a2), (0, m), w, ids);
    assert(run_edges(before, a1, m, w, ids).skip(0) =~= run_edges(before, a1, m, w, ids));
    let s = leaf_edges(after, e, w);
    assert(s == leaf_edges(before, e0, w) + leaf_edges(before, e1, w));
    // The joined leaf's sorted part ascends: the first leaf's targets are at most the second's
    // fence, and the second's at least.
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    lemma_leaf_word(after, e, w);
    lemma_leaf_word(before, e0, w);
    lemma_leaf_word(before, e1, w);
    assert(fences[pos + 1] == e1.fence);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] nth_of(after, e.leaf as int, a, ids) <= #[trigger] nth_of(after, e.leaf as int, b, ids) by {
        assert(nth_of(after, e.leaf as int, a, ids) == s[a].0);
        assert(nth_of(after, e.leaf as int, b, ids) == s[b].0);
        if b < n {
            assert(s[a] == leaf_edges(before, e0, w)[a] && s[b] == leaf_edges(before, e0, w)[b]);
            assert(run_ascending(before, e0.leaf as int, n, ids));
            assert(nth_of(before, e0.leaf as int, a, ids) <= nth_of(before, e0.leaf as int, b, ids));
        } else if a >= n {
            assert(s[a] == leaf_edges(before, e1, w)[a - n] && s[b] == leaf_edges(before, e1, w)[b - n]);
            assert(run_ascending(before, e1.leaf as int, e1.sorted as int, ids));
            assert(nth_of(before, e1.leaf as int, a - n, ids) <= nth_of(before, e1.leaf as int, b - n, ids));
        } else {
            let (x, y) = (s[a].0, s[b].0);
            assert(s[a] == leaf_edges(before, e0, w)[a] && s[b] == leaf_edges(before, e1, w)[b - n]);
            assert(targets[pos] == leaf_edges(before, e0, w).map_values(|q: (u32, Seq<u8>)| q.0));
            assert(targets[pos][a] == x);
            assert(targets[pos].contains(x));
            assert(targets[pos + 1] == leaf_edges(before, e1, w).map_values(|q: (u32, Seq<u8>)| q.0));
            assert(targets[pos + 1][b - n] == y);
            assert(targets[pos + 1].contains(y));
            assert(x <= fences[pos + 1] && fences[pos + 1] <= y);
        }
    }
    assert(e.tail <= MAX_TAIL);
}

/// After [`leaves_joined`], the leaves the hub lists, its pages, and its spine.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_joined_shape<M: Memory>(after: &Store<M>, copied: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path)
    requires
        leaves_joined(after, copied, before, hub, path),
    ensures
        ({
            let top = hub.0;
            let (d, l) = (path.directory as int, path.leaf as int);
            let e = joined_entry((entry_in(before, d, l), entry_in(before, d, l + 1)));
            let pos = path_pos(before, top, path);
            &&& hub_leaves(after, top) == hub_leaves(before, top).update(pos, e).remove(pos + 1)
            &&& hub_pages(after, top) == hub_pages(before, top).remove(leaf_at(before, top, pos + 1))
            &&& root_ok(after, top)
            &&& directory_ok(after, top)
            &&& level_of(word_of(after, top)) == level_of(word_of(before, top))
            &&& forall|j: int| 0 <= j < hub_leaves(before, top).len() && j != pos
                ==> page_kept(after, before, #[trigger] hub_leaves(before, top)[j].leaf as int, Set::empty())
            &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(entry_in(before, d, l).leaf <= a < entry_in(before, d, l).leaf + BODY)
                && !(d <= a < body_end(d)) ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
            &&& after.owned().dom() == before.owned().dom()
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
    let e = joined_entry((e0, e1));
    let ts = tables(before, top);
    let r = path_r(before, top, path);
    let pos = path_pos(before, top, path);
    let pages = hub_pages(before, top);
    let leaves = hub_leaves(before, top);
    lemma_path(before, top, count, w, path);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, r);
    lemma_pages(before, top, count, w);
    assert(directory_of(before, top, r) == d);
    assert(ts[r] == table(before, d));
    assert(leaves[pos] == e0);
    assert(leaf_ok(before, leaves[pos], w));
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(e0.leaf <= a < e0.leaf + BODY) && !(d <= a < body_end(d))
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(copied.owned().contains_key(a));
    }
    assert(after.owned().dom() =~= before.owned().dom());
    assert forall|j: int| 0 <= j < pages.len() && pages[j] != d && pages[j] != e0.leaf
        implies page_kept(after, before, #[trigger] pages[j], Set::empty()) by {
        lemma_page_ok(before, top, count, w, j);
        lemma_hub_page_owns(before, pages[j]);
        assert forall|a: nat| pages[j] <= a < body_end(pages[j]) && !Set::<nat>::empty().contains(a)
            implies after.owned().contains_key(a) && #[trigger] after.owned()[a] == before.owned()[a] by {
            if d <= a < body_end(d) {
                lemma_body_apart(pages[j], d, a as int);
            }
            if e0.leaf <= a < e0.leaf + BODY {
                lemma_body_apart(pages[j], e0.leaf as int, a as int);
            }
            assert(before.owned().dom().contains(a));
        }
        assert forall|a: nat| page_start(pages[j]) <= a < page_end(pages[j]) && before.owned().contains_key(a)
            implies #[trigger] after.owned().contains_key(a) by {
            assert(before.owned().dom().contains(a));
        }
    }
    lemma_kept_but(after, before, hub, r, pos);
    let t2 = ts[r].update(l, e).remove(l + 1);
    assert(table(after, d) == t2);
    assert(count_of(word_of(after, d)) == path.leaves - 1) by {
        assert(table(after, d).len() == t2.len());
    }
    assert(directory_ok(after, d)) by {
        lemma_hub_page_owns(before, d);
        assert forall|a: nat| page_start(d) <= a < page_end(d) implies #[trigger] after.owned().dom().contains(a) by {
            assert(before.owned().dom().contains(a));
        }
    }
    lemma_spine(after, before, hub, r, t2);
    assert(r > 0 ==> t2[0].fence == ts[r][0].fence);
    // The leaves.
    let p0 = ts.take(r).flatten().len() as int;
    assert(flat_at(ts, r) == p0);
    lemma_flat_update(ts, r, l, e);
    let ts1 = ts.update(r, ts[r].update(l, e));
    lemma_flat_remove(ts1, r, l + 1);
    assert(ts1.update(r, ts1[r].remove(l + 1)) =~= ts.update(r, t2));
    assert(ts1.take(r) =~= ts.take(r));
    assert(hub_leaves(after, top) =~= leaves.update(pos, e).remove(pos + 1));
    // The pages.
    let lp = |x: Entry| x.leaf as int;
    assert(leaves.update(pos, e).remove(pos + 1).map_values(lp) =~= leaves.map_values(lp).remove(pos + 1));
    assert(hub_pages(after, top) =~= pages.remove(leaf_at(before, top, pos + 1)));
}

/// Joining the leaf of `path` and the next one ([`leaves_joined`]) leaves the hub right, with
/// the same edges in the same order, and lists every page but the second leaf's.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_leaves_joined<M: Memory>(after: &Store<M>, copied: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path)
    requires
        leaves_joined(after, copied, before, hub, path),
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_edges(after, hub.0, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_pages(after, hub.0) == hub_pages(before, hub.0).remove(leaf_at(before, hub.0, path_pos(before, hub.0, path) + 1)),
        0 <= leaf_at(before, hub.0, path_pos(before, hub.0, path) + 1) < hub_pages(before, hub.0).len(),
        hub_pages(before, hub.0)[leaf_at(before, hub.0, path_pos(before, hub.0, path) + 1)]
            == entry_in(before, path.directory as int, path.leaf + 1).leaf,
        hub_frame(after, before, hub.0),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let (e0, e1) = (entry_in(before, d, l), entry_in(before, d, l + 1));
    let e = joined_entry((e0, e1));
    let pos = path_pos(before, top, path);
    let leaves = hub_leaves(before, top);
    let pages = hub_pages(before, top);
    lemma_path(before, top, count, w, path);
    let next = Path { leaf: (path.leaf + 1) as u32, ..path };
    assert(path_pos(before, top, next) == pos + 1);
    lemma_path(before, top, count, w, next);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_joined_shape(after, copied, before, hub, path);
    lemma_joined_leaf(after, copied, before, hub, path);
    let leaves2 = hub_leaves(after, top);
    let le = |x: Entry| leaf_edges(before, x, w);
    let m = leaves.map_values(le);
    let x01 = leaf_edges(before, e0, w) + leaf_edges(before, e1, w);
    let m2 = m.update(pos, x01).remove(pos + 1);
    assert(m[pos] == leaf_edges(before, e0, w) && m[pos + 1] == leaf_edges(before, e1, w));
    assert forall|i: int| 0 <= i < leaves2.len() implies {
        &&& leaf_ok(after, #[trigger] leaves2[i], w)
        &&& leaves2.map_values(|x: Entry| leaf_edges(after, x, w))[i] == m2[i]
    } by {
        if i < pos {
            assert(leaves2[i] == leaves[i]);
            lemma_leaf_kept(after, before, leaves[i], w);
        } else if i > pos {
            assert(leaves2[i] == leaves[i + 1]);
            lemma_leaf_kept(after, before, leaves[i + 1], w);
        }
    }
    assert(leaves2.map_values(|x: Entry| leaf_edges(after, x, w)) =~= m2);
    lemma_flat_join(m, pos);
    assert(hub_edges(after, top, w) == hub_edges(before, top, w));
    let tg = |x: (u32, Seq<u8>)| x.0;
    let targets = hub_targets(before, top, w);
    assert(hub_targets(after, top, w) =~= targets.update(pos, targets[pos] + targets[pos + 1]).remove(pos + 1)) by {
        assert forall|i: int| 0 <= i < leaves2.len() implies #[trigger] hub_targets(after, top, w)[i]
            == targets.update(pos, targets[pos] + targets[pos + 1]).remove(pos + 1)[i] by {
            if i == pos {
                assert(x01.map_values(tg) =~= m[pos].map_values(tg) + m[pos + 1].map_values(tg));
            }
        }
    }
    assert(hub_fences(after, top) =~= hub_fences(before, top).remove(pos + 1));
    lemma_fenced_join(hub_fences(before, top), targets, pos);
    lemma_remove_distinct(pages, leaf_at(before, top, pos + 1));
    assert forall|i: int| 0 <= i < leaves2.len() implies leaf_ok(after, #[trigger] hub_leaves(after, top)[i], w) by {}
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(pages, a as int)
        implies after.owned()[a] == before.owned()[a] by {
        assert(pages[leaf_at(before, top, pos)] == e0.leaf);
        if e0.leaf <= a < page_end(e0.leaf as int) {
            assert(in_pages(pages, a as int));
        }
        if page_start(d) <= a < page_end(d) {
            assert(pages[dir_at(before, top, path_r(before, top, path))] == d);
            assert(in_pages(pages, a as int));
        }
    }
}

/// `after` holds the graph's bytes `before` holds outside the pages of the hub under `top`, as
/// they were, and none `before` did not; the hub's pages are among those it had.
pub(in crate::bucket) open spec fn hub_shrunk<M: Memory>(after: &Store<M>, before: &Store<M>, top: int) -> bool {
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, top), a as int)
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) ==> before.owned().contains_key(a)
    &&& forall|a: int| #[trigger] in_pages(hub_pages(after, top), a) ==> in_pages(hub_pages(before, top), a)
}

/// A hub whose tail was merged (`mid`), then joined two leaves (`joined`), then gave back the
/// second's page (`after`): it is right and shrank.
pub(super) proof fn lemma_join_done<M: Memory>(after: &Store<M>, joined: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), j: int)
    requires
        hub_ok(mid, hub.0, hub.1, hub.2),
        hub_frame(mid, before, hub.0),
        hub_pages(mid, hub.0) == hub_pages(before, hub.0),
        hub_ok(joined, hub.0, hub.1, hub.2),
        hub_frame(joined, mid, hub.0),
        0 < j < hub_pages(mid, hub.0).len(),
        hub_pages(mid, hub.0)[j] % PAGE as int == 0,
        hub.0 % PAGE as int != 0 ==> hub_pages(mid, hub.0)[j] != hub.0 - BODY,
        hub_pages(joined, hub.0) == hub_pages(mid, hub.0).remove(j),
        after.owned() == joined.owned().remove_keys(Set::<nat>::range(hub_pages(mid, hub.0)[j] as nat, (hub_pages(mid, hub.0)[j] + PAGE) as nat)),
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_edges(after, hub.0, hub.2) == hub_edges(joined, hub.0, hub.2),
        hub_shrunk(after, before, hub.0),
{
    let (top, count, w) = hub;
    let pages = hub_pages(mid, top);
    let q = pages[j];
    let given = Set::<nat>::range(q as nat, (q + PAGE) as nat);
    lemma_pages_placed(joined, top);
    lemma_pages_placed(mid, top);
    lemma_page_ok(mid, top, count, w, j);
    lemma_remove_distinct(pages, j);
    assert forall|x: nat| #[trigger] given.contains(x) implies !pages_set(hub_pages(joined, top)).contains(x) by {
        if pages_set(hub_pages(joined, top)).contains(x) {
            let i = choose|i: int| 0 <= i < hub_pages(joined, top).len() && page_start(#[trigger] hub_pages(joined, top)[i]) <= x < page_end(hub_pages(joined, top)[i]);
            let p = hub_pages(joined, top)[i];
            lemma_page_ok(joined, top, count, w, i);
            lemma_hub_page_owns(joined, p);
            if in_extent(p) {
                lemma_extent_top(joined, top, count, w, i);
                lemma_extent_off(mid, top, count, w, j);
                assert(false);
            }
            lemma_page_host(p, q, x as int);
            if p % PAGE as int != 0 {
                assert(i == 0 && p == top);
                lemma_page_ok(joined, top, count, w, i);
            }
            let k = if i < j { i } else { i + 1 };
            assert(pages[k] == p);
        }
    }
    lemma_hub_given(after, joined, hub, given);
    assert forall|a: int| #[trigger] in_pages(hub_pages(after, top), a) implies in_pages(hub_pages(before, top), a) by {
        let i = choose|i: int| 0 <= i < hub_pages(after, top).len() && page_start(#[trigger] hub_pages(after, top)[i]) <= a < page_end(hub_pages(after, top)[i]);
        let k = if i < j { i } else { i + 1 };
        assert(pages[k] == hub_pages(after, top)[i]);
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, top), a as int)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(mid.owned().contains_key(a));
        if in_pages(hub_pages(joined, top), a as int) {
            let i = choose|i: int| 0 <= i < hub_pages(joined, top).len() && page_start(#[trigger] hub_pages(joined, top)[i]) <= a < page_end(hub_pages(joined, top)[i]);
            let k = if i < j { i } else { i + 1 };
            assert(pages[k] == hub_pages(joined, top)[i]);
        }
        assert(page_start(pages[j]) <= a < page_end(pages[j]) ==> in_pages(pages, a as int));
        assert(!(q <= a < q + PAGE));
        assert(!given.contains(a));
    }
}

/// The `nm.1` edges of the leaf at `leaves.1` copied after the `nm.0` of the leaf at `leaves.0`:
/// targets (`m1`), then values (`copied`). Only the first leaf's page changed, and its bytes are
/// as [`leaves_joined`] asks.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_join_copied<M: Memory>(copied: &Store<M>, m1: &Store<M>, before: &Store<M>, leaves: (u64, u64), nm: (int, int), w: int, ids: Ids)
    requires
        0 <= w <= MAX_WIDTH,
        0 <= nm.0,
        0 < nm.1,
        nm.0 + nm.1 <= leaf_cap_of(w, ids),
        leaves.0 % PAGE == 0,
        leaves.1 % PAGE == 0,
        leaves.0 != leaves.1,
        before.owns(leaves.0 as int, PAGE as int),
        before.owns(leaves.1 as int, PAGE as int),
        leaves.0 + PAGE <= u64::MAX,
        leaves.1 + PAGE <= u64::MAX,
        m1.owned() == placed_map(before.owned(), leaf_arrays(leaves.0, w, ids).0 + ids.off(nm.0),
            bytes_of(before.owned(), leaf_arrays(leaves.1, w, ids).0 as nat, ids.off(nm.1) as nat)),
        w > 0 ==> copied.owned() == placed_map(m1.owned(), leaf_arrays(leaves.0, w, ids).1 + w * nm.0,
            bytes_of(m1.owned(), leaf_arrays(leaves.1, w, ids).1 as nat, (w * nm.1) as nat)),
        w == 0 ==> copied.owned() == m1.owned(),
    ensures
        ({
            let (n, m) = nm;
            let (a0, a1) = (leaf_arrays(leaves.0, w, ids), leaf_arrays(leaves.1, w, ids));
            &&& copied.owned().dom() == before.owned().dom()
            &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(leaves.0 <= a < leaves.0 + BODY)
                ==> copied.owned()[a] == before.owned()[a]
            &&& bytes_of(copied.owned(), a0.0 as nat, ids.off(n) as nat) == bytes_of(before.owned(), a0.0 as nat, ids.off(n) as nat)
            &&& bytes_of(copied.owned(), a0.1 as nat, (w * n) as nat) == bytes_of(before.owned(), a0.1 as nat, (w * n) as nat)
            &&& bytes_of(copied.owned(), (a0.0 + ids.off(n)) as nat, ids.off(m) as nat) == bytes_of(before.owned(), a1.0 as nat, ids.off(m) as nat)
            &&& bytes_of(copied.owned(), (a0.1 + w * n) as nat, (w * m) as nat) == bytes_of(before.owned(), a1.1 as nat, (w * m) as nat)
        }),
{
    let (n, m) = nm;
    let (a0, a1) = (leaf_arrays(leaves.0, w, ids), leaf_arrays(leaves.1, w, ids));
    let (l0, l1) = (leaves.0 as int, leaves.1 as int);
    let cap = leaf_cap_of(w, ids);
    lemma_leaf(w, n + m, ids);
    lemma_leaf(w, m, ids);
    assert(0 <= w * n && 0 <= w * m && w * n + w * m == w * (n + m)) by (nonlinear_arith)
        requires 0 <= n, 0 <= m, 0 <= w;
    assert(l0 + PAGE <= l1 || l1 + PAGE <= l0) by (nonlinear_arith)
        requires l0 % 4096 == 0, l1 % 4096 == 0, l0 != l1, PAGE == 4096;
    let mb = before.owned();
    let t = bytes_of(mb, a1.0 as nat, ids.off(m) as nat);
    let tw = a0.0 + ids.off(n);
    assert(crate::store::owned(mb, l0, PAGE as int));
    assert(crate::store::owned(mb, l1, PAGE as int));
    assert(m1.owned().dom() =~= mb.dom());
    lemma_inside(mb, tw, t, 0, ids.off(m));
    assert(t.subrange(0, ids.off(m)) =~= t);
    lemma_outside(mb, tw, t, a0.0 as int, ids.off(n));
    if w > 0 {
        let v = bytes_of(m1.owned(), a1.1 as nat, (w * m) as nat);
        let vw = a0.1 + w * n;
        lemma_outside(mb, tw, t, a1.1 as int, w * m);
        lemma_outside(mb, tw, t, a0.1 as int, w * n);
        assert(copied.owned().dom() =~= mb.dom());
        lemma_inside(m1.owned(), vw, v, 0, w * m);
        assert(v.subrange(0, w * m) =~= v);
        lemma_outside(m1.owned(), vw, v, tw, ids.off(m));
        lemma_outside(m1.owned(), vw, v, a0.0 as int, ids.off(n));
        lemma_outside(m1.owned(), vw, v, a0.1 as int, w * n);
    } else {
        assert(bytes_of(copied.owned(), a0.1 as nat, 0) =~= bytes_of(mb, a0.1 as nat, 0));
        assert(bytes_of(copied.owned(), (a0.1 + w * n) as nat, 0) =~= bytes_of(mb, a1.1 as nat, 0));
    }
}

/// No bytes at one place are no bytes at another.
pub(super) proof fn lemma_no_bytes(x: Map<nat, u8>, y: Map<nat, u8>, a: nat, b: nat)
    ensures
        bytes_of(x, a, 0) == bytes_of(y, b, 0),
{
    assert(bytes_of(x, a, 0) =~= bytes_of(y, b, 0));
}

/// The leaf of `path` and the next one are right, their pages apart, and the graph's.
pub(super) proof fn lemma_join_room<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
        path.leaf + 1 < path.leaves,
    ensures
        ({
            let (d, l, w) = (path.directory as int, path.leaf as int, hub.2);
            let (e0, e1) = (entry_in(store, d, l), entry_in(store, d, l + 1));
            &&& leaf_ok(store, e0, w)
            &&& leaf_ok(store, e1, w)
            &&& e0.leaf != e1.leaf
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let pos = path_pos(store, top, path);
    let next = Path { leaf: (path.leaf + 1) as u32, ..path };
    assert(path_pos(store, top, next) == pos + 1);
    lemma_path(store, top, count, w, path);
    lemma_path(store, top, count, w, next);
    lemma_pages(store, top, count, w);
    let leaves = hub_leaves(store, top);
    assert(leaf_ok(store, leaves[pos], w) && leaf_ok(store, leaves[pos + 1], w));
    assert(hub_pages(store, top)[leaf_at(store, top, pos)] == leaves[pos].leaf);
    assert(hub_pages(store, top)[leaf_at(store, top, pos + 1)] == leaves[pos + 1].leaf);
}

/// The directory of `path`, kept through a copy into the leaf's page (`copied`), with entry
/// `l` rewritten to `e` (`written`): it lists as many entries, `e` in place of the leaf's.
pub(super) proof fn lemma_join_listing<M: Memory>(written: &Store<M>, copied: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        path_ok(before, hub.0, path),
        copied.owned().dom() == before.owned().dom(),
        forall|a: nat| #[trigger] before.owned().contains_key(a)
            && !(entry_in(before, path.directory as int, path.leaf as int).leaf <= a < entry_in(before, path.directory as int, path.leaf as int).leaf + BODY)
            ==> copied.owned()[a] == before.owned()[a],
        entry_fits(e),
        written.owned() == placed_map(copied.owned(), entry_spec(path.directory as int, path.leaf as int), entry_bytes(e)),
    ensures
        directory_ok(written, path.directory as int),
        hub_page_ok(written, path.directory as int),
        count_of(word_of(written, path.directory as int)) == path.leaves,
        path.leaves <= dir_max(path.directory as int),
        table(written, path.directory as int) == table(before, path.directory as int).update(path.leaf as int, e),
        only_page(written, copied, path.directory as int),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let r = path_r(before, top, path);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, w, path);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, r);
    lemma_pages(before, top, count, w);
    let pages = hub_pages(before, top);
    assert(pages[dir_at(before, top, r)] == d);
    assert(pages[leaf_at(before, top, pos)] == e0.leaf);
    assert(leaf_ok(before, hub_leaves(before, top)[pos], w));
    lemma_hub_page_owns(before, d);
    assert forall|a: nat| d <= a < body_end(d) && !Set::<nat>::empty().contains(a)
        implies copied.owned().contains_key(a) && #[trigger] copied.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
        if e0.leaf <= a < e0.leaf + BODY {
            lemma_body_apart(d, e0.leaf as int, a as int);
        }
    }
    assert forall|a: nat| page_start(d) <= a < page_end(d) && before.owned().contains_key(a) implies #[trigger] copied.owned().contains_key(a) by {
        assert(before.owned().dom().contains(a));
    }
    lemma_directory_kept(copied, before, d);
    lemma_entry_written(written, copied, d, l, e);
    lemma_table_kept(written, copied, d, entry_set(d, l), l);
    assert(table(written, d) =~= table(before, d).update(l, e));
}

} // verus!
