//! Lemmas for the edits of one hub leaf: an edge put in its tail, its tail merged into its sorted
//! part, an edge removed. Each ends in [`super::model`]'s rewrite of a leaf and its entry.

use super::model::*;
use super::{Entry, Path};
use crate::bucket::hub::fence::{
    fence_of, fenced, fences_ascend, leaf_for, lemma_fewer_keeps, lemma_insert_keeps,
    lemma_walk_finds,
};
use crate::bucket::merge::{
    ascending, by_target, copied, holds, in_order, indices, key_of, lemma_map_multiset, named,
};
use crate::bucket::run::{
    kept_outside, lemma_same_edges, lemma_zip, run_edges, run_of, vals_of, zip,
};
use crate::bucket::search::{lemma_run_bytes, nth_in, nth_of, run_ascending};
use crate::bucket::{BODY, DIRECTORY_HEADER, DIRECTORY_MAX, ENTRY, TAIL, page_spec};
use crate::edge::MAX_WIDTH;
use crate::store::ids::Ids;
use crate::store::le;
use crate::store::le::{lemma_u32, u16_bytes, u16_of, u32_bytes, u32_of, window};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of, lemma_inside, lemma_outside, owned, placed_map};
use vstd::prelude::*;

verus! {

/// The entry of a leaf after an edge to `t` joins its tail: one more in the tail, and the fence
/// lowered to `t` for a directory's first leaf.
pub(in crate::bucket) open spec fn tail_grown(e: Entry, t: u32, first: bool) -> Entry {
    Entry {
        tail: (e.tail + 1) as u32,
        fence: if first && t < e.fence { t } else { e.fence },
        ..e
    }
}

/// What [`lemma_tail_put`] asks: the leaf of `path` with `edge` written at index `at` of its tail
/// (from its `sorted` edges to its `n`, moving the later ones up), then its entry rewritten to
/// [`tail_grown`].
pub(super) open spec fn tail_put<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, edge: (u32, Seq<u8>), at: int) -> bool {
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let n = e0.sorted + e0.tail;
    let arrays = leaf_arrays(e0.leaf, w, e0.ids);
    &&& hub_ok(before, top, count, w)
    &&& path_ok(before, top, path)
    &&& edge.1.len() == w
    &&& n < leaf_cap_of(w, e0.ids)
    &&& e0.tail < TAIL
    &&& leaf_for(hub_fences(before, top), edge.0, path_pos(before, top, path))
    &&& e0.sorted <= at <= n
    &&& run_of(mid, arrays.0 as int, n + 1, e0.ids) == run_of(before, arrays.0 as int, n, e0.ids).insert(at, edge.0)
    &&& vals_of(mid, arrays.1 as int, n + 1, w) == vals_of(before, arrays.1 as int, n, w).insert(at, edge.1)
    &&& kept_outside(mid.owned(), before.owned(), arrays, n + 1, w, e0.ids)
    &&& after.owned() == placed_map(mid.owned(), entry_spec(d, l), entry_bytes(tail_grown(e0, edge.0, l == 0)))
}

/// The leaf of a [`tail_put`]: right, holding its edges with `edge` at `at`, and the only page
/// written but for its entry.
pub(super) proof fn lemma_tail_leaf<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, edge: (u32, Seq<u8>), at: int)
    requires
        tail_put(after, mid, before, hub, path, edge, at),
    ensures
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            let e = tail_grown(e0, edge.0, l == 0);
            &&& entry_fits(e)
            &&& leaf_ok(after, e, hub.2)
            &&& leaf_edges(after, e, hub.2) == leaf_edges(before, e0, hub.2).insert(at, edge)
            &&& touched_leaf(after, before, (e.leaf as int, d, l), e)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = tail_grown(e0, edge.0, l == 0);
    let n = e0.sorted + e0.tail;
    let arrays = leaf_arrays(e0.leaf, w, e0.ids);
    let pos = path_pos(before, top, path);
    let r = path_r(before, hub.0, path);
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    lemma_entry(e);
    lemma_leaf(w, n + 1, e0.ids);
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
    assert forall|x: nat| arrays.0 <= x < arrays.0 + e0.ids.off(n + 1) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + BODY);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    assert forall|x: nat| arrays.1 <= x < arrays.1 + w * (n + 1) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + BODY);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    lemma_same_edges(after, mid, arrays, n + 1, w, e0.ids);
    lemma_zip(run_of(before, arrays.0 as int, n, e0.ids), vals_of(before, arrays.1 as int, n, w), at, edge);
    assert(leaf_edges(after, e, w) =~= leaf_edges(before, e0, w).insert(at, edge));
    assert(run_of(after, arrays.0 as int, n + 1, e0.ids) =~= run_of(mid, arrays.0 as int, n + 1, e0.ids)) by {
        assert forall|k: int| 0 <= k < n + 1 implies #[trigger] run_of(after, arrays.0 as int, n + 1, e0.ids)[k] == run_of(mid, arrays.0 as int, n + 1, e0.ids)[k] by {
            assert(run_edges(after, arrays, n + 1, w, e0.ids)[k] == run_edges(mid, arrays, n + 1, w, e0.ids)[k]);
        }
    }
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] nth_of(after, e.leaf as int, a, e0.ids) <= #[trigger] nth_of(after, e.leaf as int, b, e0.ids) by {
        assert(run_of(after, arrays.0 as int, n + 1, e0.ids)[a] == run_of(before, arrays.0 as int, n, e0.ids)[a]);
        assert(run_of(after, arrays.0 as int, n + 1, e0.ids)[b] == run_of(before, arrays.0 as int, n, e0.ids)[b]);
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(e.leaf <= a < e.leaf + PAGE)
        && !entry_set(d, l).contains(a) implies after.owned()[a] == before.owned()[a] by {
        assert(!(arrays.0 <= a < arrays.0 + e0.ids.off(n + 1)));
        assert(!(arrays.1 <= a < arrays.1 + w * (n + 1)));
    }
    lemma_entry(e);
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(mid.owned(), entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
}

/// The fences stay right when `t` joins leaf `k` at index `i`, where it belongs, whose fence `t`
/// lowers only when `k` is a directory's first leaf, and so (when `t` is below it) the hub's
/// first.
pub(in crate::bucket) proof fn lemma_tail_fences(fences: Seq<u32>, targets: Seq<Seq<u32>>, t: u32, k: int, first: bool, i: int)
    requires
        fenced(fences, targets),
        leaf_for(fences, t, k),
        k == 0 ==> first,
        0 <= i <= targets[k].len(),
    ensures
        ({
            let f = if first && t < fences[k] { t } else { fences[k] };
            &&& fenced(fences.update(k, f), targets.update(k, targets[k].insert(i, t)))
            &&& k > 0 ==> f == fences[k]
        }),
{
    lemma_insert_keeps(fences, targets, t, k);
    if k == 0 && t < fences[0] {
        assert(fences.update(0, t) == fences.update(k, t));
    } else {
        assert(fences =~= fences.update(k, fences[k]));
    }
    let pushed = targets.update(k, targets[k].push(t));
    let put = targets.update(k, targets[k].insert(i, t));
    assert forall|j: int, x: u32| 0 <= j < put.len() && #[trigger] put[j].contains(x) implies pushed[j].contains(x) by {
        if j == k {
            let s = targets[k];
            let m = choose|m: int| 0 <= m < put[k].len() && put[k][m] == x;
            if m < i {
                assert(pushed[k][m] == x);
            } else if m == i {
                assert(pushed[k][s.len() as int] == x);
            } else {
                assert(pushed[k][m - 1] == x);
            }
        }
    }
}

/// After a [`tail_put`] the hub is right and holds one more edge, `edge`.
pub(super) proof fn lemma_tail_put<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, edge: (u32, Seq<u8>), at: int)
    requires
        tail_put(after, mid, before, hub, path, edge, at),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            &&& hub_ok(after, top, count + 1, w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset().insert(edge)
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& path_ok(after, top, path)
            &&& entry_in(after, d, l) == tail_grown(entry_in(before, d, l), edge.0, l == 0)
        }),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = tail_grown(e0, edge.0, l == 0);
    let pos = path_pos(before, top, path);
    let r = path_r(before, hub.0, path);
    lemma_tail_leaf(after, mid, before, hub, path, edge, at);
    lemma_path(before, top, count, w, path);
    lemma_directory(before, top, count, w, r);
    if r > 0 {
        lemma_directory(before, top, count, w, r - 1);
    }
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    let old_edges = leaf_edges(before, e0, w);
    assert(fences[pos] == e0.fence);
    assert(targets[pos] == old_edges.map_values(|x: (u32, Seq<u8>)| x.0));
    lemma_tail_fences(fences, targets, edge.0, pos, l == 0, at);
    assert(leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0) =~= targets[pos].insert(at, edge.0));
    lemma_touched_leaf(after, before, hub, path, e);
    lemma_leaf_rewrite(after, before, hub, path, e);
    lemma_entry(e);
    let (m2, m0, mo) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), old_edges.to_multiset());
    assert(leaf_edges(after, e, w).to_multiset() == mo.insert(edge));
    assert(m2 =~= m0.insert(edge)) by {
        assert forall|x: (u32, Seq<u8>)| #[trigger] m2.count(x) == m0.insert(edge).count(x) by {
            assert(m2.add(mo).count(x) == m0.add(mo.insert(edge)).count(x));
        }
    }
}

/// The entry of a leaf whose tail merged into its sorted part.
pub(in crate::bucket) open spec fn merged_entry(e: Entry) -> Entry {
    Entry { sorted: (e.sorted + e.tail) as u32, tail: 0, ..e }
}

/// Index `k` of a leaf whose tail merged from `start` on, in `order`: the edge it held before.
pub(in crate::bucket) open spec fn merged_index(order: Seq<usize>, start: int, k: int) -> int {
    if k < start { k } else { order[k - start] as int }
}

/// The tail of a leaf whose targets `targets` were read, its `n - s` entries from `s` on sorted:
/// each holds the target at the index it names, and they name `s..n` once each.
pub(in crate::bucket) proof fn lemma_tail_named(targets: Seq<u32>, run: (int, int), tail0: Seq<(u32, usize)>, tail: Seq<(u32, usize)>)
    requires
        0 <= run.0 <= run.1 <= usize::MAX,
        tail0 == Seq::new((run.1 - run.0) as nat, |j: int| (key_of(targets, run.0 + j), (run.0 + j) as usize)),
        tail.to_multiset() == tail0.to_multiset(),
    ensures
        tail.len() == run.1 - run.0,
        forall|k: int| 0 <= k < tail.len() ==> run.0 <= #[trigger] tail[k].1 < run.1 && tail[k].0 == key_of(targets, tail[k].1 as int),
        named(tail, run.1 - run.0).to_multiset() == indices(run.0, run.1).to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let (s, n) = run;
    assert(tail.to_multiset().len() == tail0.len());
    assert forall|k: int| 0 <= k < tail.len() implies run.0 <= #[trigger] tail[k].1 < run.1 && tail[k].0 == key_of(targets, tail[k].1 as int) by {
        assert(tail.contains(tail[k]));
        assert(tail0.to_multiset().count(tail[k]) > 0);
        assert(tail0.contains(tail[k]));
    }
    lemma_map_multiset(tail, tail0, |e: (u32, usize)| e.1);
    assert(named(tail, n - s) =~= tail.map_values(|e: (u32, usize)| e.1));
    assert(tail0.map_values(|e: (u32, usize)| e.1) =~= indices(s, n));
}

/// The indices a merge copies are the leaf's.
pub(in crate::bucket) proof fn lemma_order_below(order: Seq<usize>, run: (int, int, int), tail: Seq<(u32, usize)>)
    requires
        0 <= run.0 <= run.1 <= run.2,
        tail.len() == run.2 - run.1,
        forall|k: int| 0 <= k < tail.len() ==> #[trigger] tail[k].1 < run.2,
        order.to_multiset() == indices(run.0, run.1).to_multiset().add(named(tail, run.2 - run.1).to_multiset()),
    ensures
        forall|p: int| 0 <= p < order.len() ==> #[trigger] order[p] < run.2,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (start, s, n) = run;
    let names = named(tail, n - s);
    assert forall|p: int| 0 <= p < order.len() implies #[trigger] order[p] < n by {
        let x = order[p];
        assert(order.contains(x));
        assert(order.to_multiset().count(x) > 0);
        if indices(start, s).to_multiset().count(x) > 0 {
            assert(indices(start, s).contains(x));
            let i = choose|i: int| 0 <= i < indices(start, s).len() && #[trigger] indices(start, s)[i] == x;
        } else {
            assert(names.to_multiset().count(x) > 0);
            assert(names.contains(x));
            let j = choose|j: int| 0 <= j < names.len() && #[trigger] names[j] == x;
            assert(tail[j].1 == x);
        }
    }
}

/// What reading a leaf with a tail and sorting the tail give a merge: the tail's entries name
/// the tail's indices and targets, the targets read are the leaf's, and the values read hold
/// every edge's.
pub(in crate::bucket) proof fn lemma_tail_read<M: Memory>(before: &Store<M>, e0: Entry, w: int, read: (Seq<u32>, Seq<u8>), tails: (Seq<(u32, usize)>, Seq<(u32, usize)>))
    requires
        leaf_ok(before, e0, w),
        ({
            let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
            let (t, v) = leaf_arrays(e0.leaf, w, e0.ids);
            &&& n <= leaf_cap_of(w, e0.ids)
            &&& read.0 == e0.ids.all(bytes_of(before.owned(), t as nat, e0.ids.off(n) as nat))
            &&& read.1.len() == n * w
            &&& w > 0 ==> read.1 == bytes_of(before.owned(), v as nat, (n * w) as nat)
            &&& tails.0 == Seq::new((n - s) as nat, |j: int| (key_of(read.0, s + j), (s + j) as usize))
            &&& tails.1.to_multiset() == tails.0.to_multiset()
        }),
    ensures
        ({
            let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
            let (t, v) = leaf_arrays(e0.leaf, w, e0.ids);
            let tail = tails.1;
            &&& tail.len() == n - s
            &&& forall|k: int| 0 <= k < tail.len() ==> s <= #[trigger] tail[k].1 < n && tail[k].0 == key_of(read.0, tail[k].1 as int)
            &&& named(tail, n - s).to_multiset() == indices(s, n).to_multiset()
            &&& forall|i: int| 0 <= i < n ==> #[trigger] key_of(read.0, i) == nth_of(before, e0.leaf as int, i, e0.ids)
            &&& read.1 == bytes_of(before.owned(), v as nat, (w * n) as nat)
            &&& forall|k: int| 0 <= k < tail.len() ==> holds(read.1, w, #[trigger] tail[k].1 as int)
            &&& w * s <= w * n
            &&& ascending(read.0, 0, s)
        }),
{
    let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
    let (targets, values) = read;
    lemma_leaf(w, n, e0.ids);
    lemma_tail_named(targets, (s, n), tails.0, tails.1);
    lemma_run_bytes(before.owned(), e0.leaf as int, n, e0.ids);
    assert(w * s <= w * n) by (nonlinear_arith) requires s <= n, 0 <= w;
    assert forall|a: int, b: int| 0 <= a <= b < s implies #[trigger] key_of(targets, a) <= #[trigger] key_of(targets, b) by {
        assert(key_of(targets, a) == nth_of(before, e0.leaf as int, a, e0.ids));
        assert(key_of(targets, b) == nth_of(before, e0.leaf as int, b, e0.ids));
    }
    assert(n * w == w * n && (w == 0 ==> w * n == 0)) by (nonlinear_arith);
    assert(values =~= bytes_of(before.owned(), leaf_arrays(e0.leaf, w, e0.ids).1 as nat, (w * n) as nat));
    assert forall|k: int| 0 <= k < tails.1.len() implies holds(values, w, #[trigger] tails.1[k].1 as int) by {
        let i = tails.1[k].1 as int;
        assert(w * i + w <= w * n) by (nonlinear_arith) requires 0 <= i < n, 0 <= w;
    }
}

/// What a merge's writes are: `out`'s targets written from target `start` of the `n` at
/// `at.0`, and (for `at.2 > 0` bytes a value) its values from value `start` of those at `at.1`.
pub(in crate::bucket) open spec fn merge_wrote(after: Map<nat, u8>, before: Map<nat, u8>, at: (int, int, int), run: (int, int), out: (Seq<u8>, Seq<u8>), ids: Ids) -> bool {
    let (t, v, w) = at;
    let (start, n) = run;
    let wrote = placed_map(before, t + ids.off(start), window(out.0, 0, ids.off(n - start)));
    &&& ids.off(n - start) <= out.0.len()
    &&& w * (n - start) <= out.1.len()
    &&& after == if w > 0 { placed_map(wrote, v + w * start, window(out.1, 0, w * (n - start))) } else { wrote }
}

/// The leaf's arrays at `at` after a merge's writes in `order`: each target is the one at its
/// [`merged_index`] before, and the bytes outside the arrays are as they were.
pub(in crate::bucket) proof fn lemma_merge_targets(after: Map<nat, u8>, before: Map<nat, u8>, at: (int, int, int), run: (int, int), m: (Seq<usize>, Seq<u8>, Seq<u8>), ids: Ids)
    requires
        0 <= run.0 <= run.1,
        0 <= at.0,
        0 <= at.2,
        at.0 + ids.off(run.1) <= at.1,
        owned(before, at.0, ids.off(run.1)),
        at.2 > 0 ==> owned(before, at.1, at.2 * run.1),
        m.0.len() == run.1 - run.0,
        forall|p: int| 0 <= p < m.0.len() ==> #[trigger] m.0[p] < run.1,
        copied((ids.all(m.1), m.2), (ids.all(bytes_of(before, at.0 as nat, ids.off(run.1) as nat)), bytes_of(before, at.1 as nat, (at.2 * run.1) as nat)), at.2, m.0),
        merge_wrote(after, before, at, run, (m.1, m.2), ids),
    ensures
        forall|k: int| 0 <= k < run.1 ==> #[trigger] nth_in(after, at.0, k, ids) == nth_in(before, at.0, merged_index(m.0, run.0, k), ids),
{
    let (t, v, w) = at;
    let (start, n) = run;
    let (order, out_t, out_v) = m;
    let dt = window(out_t, 0, ids.off(n - start));
    let wrote = placed_map(before, t + ids.off(start), dt);
    let tb = ids.all(bytes_of(before, t as nat, ids.off(n) as nat));
    let z = ids.size();
    let (out, from) = ((ids.all(out_t), out_v), (ids.all(bytes_of(before, t as nat, ids.off(n) as nat)), bytes_of(before, v as nat, (w * n) as nat)));
    assert(copied(out, from, w, order));
    lemma_run_bytes(before, t, n, ids);
    assert(dt.len() == ids.off(n - start));
    assert forall|k: int| 0 <= k < n implies #[trigger] nth_in(after, t, k, ids)
        == nth_in(before, t, merged_index(order, start, k), ids) by {
        if k < start {
            lemma_outside(before, t + ids.off(start), dt, t + ids.off(k), z);
        } else {
            let p = k - start;
            let o = order[p] as int;
            lemma_inside(before, t + ids.off(start), dt, ids.off(p), z);
            assert(dt.subrange(ids.off(p), ids.off(p) + z) =~= out_t.subrange(ids.off(p), ids.off(p) + z));
            assert(key_of(out.0, p) == key_of(from.0, order[p] as int));
            assert(key_of(tb, o) == nth_in(before, t, o, ids));
            assert(t + ids.off(start) + ids.off(p) == t + ids.off(k));
        }
        if w > 0 {
            assert(owned(wrote, t + ids.off(k), z));
            lemma_outside(wrote, v + w * start, window(out_v, 0, w * (n - start)), t + ids.off(k), z);
        }
    }
}

/// The values after a merge's writes in `order`: each is the one at its [`merged_index`]
/// before; and the bytes outside the arrays are as they were.
pub(in crate::bucket) proof fn lemma_merge_values(after: Map<nat, u8>, before: Map<nat, u8>, at: (int, int, int), run: (int, int), m: (Seq<usize>, Seq<u8>, Seq<u8>), ids: Ids)
    requires
        0 <= run.0 <= run.1,
        0 <= at.0,
        0 <= at.2,
        at.0 + ids.off(run.1) <= at.1,
        owned(before, at.0, ids.off(run.1)),
        at.2 > 0 ==> owned(before, at.1, at.2 * run.1),
        m.0.len() == run.1 - run.0,
        forall|p: int| 0 <= p < m.0.len() ==> #[trigger] m.0[p] < run.1,
        copied((ids.all(m.1), m.2), (ids.all(bytes_of(before, at.0 as nat, ids.off(run.1) as nat)), bytes_of(before, at.1 as nat, (at.2 * run.1) as nat)), at.2, m.0),
        merge_wrote(after, before, at, run, (m.1, m.2), ids),
    ensures
        forall|k: int| 0 <= k < run.1 ==> #[trigger] bytes_of(after, (at.1 + at.2 * k) as nat, at.2 as nat)
            == bytes_of(before, (at.1 + at.2 * merged_index(m.0, run.0, k)) as nat, at.2 as nat),
        after.dom() == before.dom(),
        forall|a: nat| #[trigger] before.contains_key(a) && !(at.0 <= a < at.0 + ids.off(run.1)) && !(at.1 <= a < at.1 + at.2 * run.1)
            ==> after[a] == before[a],
{
    let (t, v, w) = at;
    let (start, n) = run;
    let (order, out_t, out_v) = m;
    let dt = window(out_t, 0, ids.off(n - start));
    let dv = window(out_v, 0, w * (n - start));
    let wrote = placed_map(before, t + ids.off(start), dt);
    let vb = bytes_of(before, v as nat, (w * n) as nat);
    assert(dt.len() == ids.off(n - start));
    assert(dv.len() == w * (n - start));
    let (out, from) = ((ids.all(out_t), out_v), (ids.all(bytes_of(before, t as nat, ids.off(n) as nat)), bytes_of(before, v as nat, (w * n) as nat)));
    assert(copied(out, from, w, order));
    assert forall|k: int| 0 <= k < n implies #[trigger] bytes_of(after, (v + w * k) as nat, w as nat)
        == bytes_of(before, (v + w * merged_index(order, start, k)) as nat, w as nat) by {
        if w > 0 {
            assert(w * k + w <= w * n && 0 <= w * k) by (nonlinear_arith) requires 0 <= k < n, 0 < w;
            assert(0 <= w * start && w * start + w * (n - start) == w * n) by (nonlinear_arith) requires 0 <= start <= n, 0 < w;
            assert(owned(before, v + w * k, w));
            assert(owned(wrote, v + w * start, w * (n - start)));
            lemma_outside(before, t + ids.off(start), dt, v + w * k, w);
            if k < start {
                assert(w * k + w <= w * start) by (nonlinear_arith) requires 0 <= k < start, 0 < w;
                lemma_outside(wrote, v + w * start, dv, v + w * k, w);
            } else {
                let p = k - start;
                let o = order[p] as int;
                assert(w * start + w * p == w * k && w * p + w <= w * (n - start) && 0 <= w * p
                    && w * o + w <= w * n && 0 <= w * o) by (nonlinear_arith)
                    requires p == k - start, start <= k < n, 0 <= o < n, 0 < w;
                lemma_inside(wrote, v + w * start, dv, w * p, w);
                assert(key_of(out.0, p) == key_of(from.0, order[p] as int));
                assert(dv.subrange(w * p, w * p + w) =~= window(out_v, w * p, w));
                assert(window(vb, w * o, w) =~= bytes_of(before, (v + w * o) as nat, w as nat));
            }
        } else {
            assert(bytes_of(after, (v + w * k) as nat, w as nat) =~= bytes_of(before, (v + w * merged_index(order, start, k)) as nat, w as nat));
        }
    }
    assert forall|a: nat| #[trigger] before.contains_key(a) && !(t <= a < t + ids.off(n)) && !(v <= a < v + w * n)
        implies after[a] == before[a] by {
        if w > 0 {
            assert(w * start + w * (n - start) == w * n) by (nonlinear_arith);
            assert(0 <= w * start) by (nonlinear_arith) requires 0 <= start, 0 < w;
        }
    }
}

/// A leaf whose tail merged: its targets ascend, and it holds the same edges.
pub(in crate::bucket) proof fn lemma_merged_leaf<M: Memory>(after: &Store<M>, before: &Store<M>, e0: Entry, w: int, m: (int, Seq<usize>, Seq<(u32, usize)>))
    requires
        leaf_ok(before, e0, w),
        e0.tail > 0,
        ({
            let (start, order, tail) = m;
            let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
            let (t, v) = leaf_arrays(e0.leaf, w, e0.ids);
            let tb = e0.ids.all(bytes_of(before.owned(), t as nat, e0.ids.off(n) as nat));
            &&& n <= leaf_cap_of(w, e0.ids)
            &&& tail.len() == n - s
            &&& forall|k: int| 0 <= k < tail.len() ==> s <= #[trigger] tail[k].1 < n && tail[k].0 == key_of(tb, tail[k].1 as int)
            &&& named(tail, n - s).to_multiset() == indices(s, n).to_multiset()
            &&& by_target(tail, 0, n - s)
            &&& 0 <= start <= s
            &&& forall|a: int| 0 <= a < start ==> #[trigger] key_of(tb, a) <= tail[0].0
            &&& order.len() == n - start
            &&& in_order(tb, order)
            &&& order.to_multiset() == indices(start, s).to_multiset().add(named(tail, n - s).to_multiset())
            &&& forall|k: int| 0 <= k < n ==> #[trigger] nth_in(after.owned(), t as int, k, e0.ids)
                == nth_in(before.owned(), t as int, merged_index(order, start, k), e0.ids)
            &&& forall|k: int| 0 <= k < n ==> #[trigger] bytes_of(after.owned(), (v + w * k) as nat, w as nat)
                == bytes_of(before.owned(), (v + w * merged_index(order, start, k)) as nat, w as nat)
        }),
    ensures
        ({
            let e = merged_entry(e0);
            &&& run_ascending(after, e0.leaf as int, e.sorted as int, e0.ids)
            &&& leaf_edges(after, e, w).to_multiset() == leaf_edges(before, e0, w).to_multiset()
            &&& leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0).to_multiset()
                == leaf_edges(before, e0, w).map_values(|x: (u32, Seq<u8>)| x.0).to_multiset()
        }),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    let (start, order, tail) = m;
    let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
    let (t, v) = leaf_arrays(e0.leaf, w, e0.ids);
    let arrays = leaf_arrays(e0.leaf, w, e0.ids);
    let tb = e0.ids.all(bytes_of(before.owned(), t as nat, e0.ids.off(n) as nat));
    let e = merged_entry(e0);
    lemma_leaf(w, n, e0.ids);
    lemma_run_bytes(before.owned(), t as int, n, e0.ids);
    // Every index the merge copied is the sorted part's from `start` or the tail's.
    assert forall|p: int| 0 <= p < order.len() implies {
        ||| start <= #[trigger] order[p] < s
        ||| exists|j: int| 0 <= j < tail.len() && tail[j].1 == order[p]
    } by {
        assert(order.contains(order[p]));
        let x = order[p];
        if !(start <= x < s) {
            assert(indices(start, s).to_multiset().count(x) == 0) by {
                if indices(start, s).contains(x) {
                    let i = choose|i: int| 0 <= i < indices(start, s).len() && #[trigger] indices(start, s)[i] == x;
                }
            }
            assert(order.to_multiset().count(x) > 0);
            assert(named(tail, n - s).to_multiset().count(x) > 0);
            assert(named(tail, n - s).contains(x));
            let j = choose|j: int| 0 <= j < named(tail, n - s).len() && #[trigger] named(tail, n - s)[j] == x;
            assert(tail[j].1 == x);
        }
    }
    let perm = indices(0, start) + order;
    assert forall|k: int| 0 <= k < n implies #[trigger] perm[k] == merged_index(order, start, k) && 0 <= perm[k] < n by {
        if k >= start {
            let p = k - start;
            if !(start <= order[p] < s) {
                let j = choose|j: int| 0 <= j < tail.len() && #[trigger] tail[j].1 == order[p];
            }
        }
    }
    // The words at the leaf's indices are the targets read.
    assert forall|i: int| 0 <= i < n implies #[trigger] key_of(tb, i) == nth_of(before, t as int, i, e0.ids) by {
    }
    let old_edges = leaf_edges(before, e0, w);
    let new_edges = leaf_edges(after, e, w);
    let f = |i: usize| old_edges[i as int];
    let g = |i: usize| old_edges[i as int].0;
    assert(new_edges =~= perm.map_values(f)) by {
        assert forall|k: int| 0 <= k < n implies #[trigger] new_edges[k] == perm.map_values(f)[k] by {
            let i = merged_index(order, start, k);
            assert(nth_of(after, t as int, k, e0.ids) == nth_of(before, t as int, i, e0.ids));
        }
    }
    assert(indices(0, start) + indices(start, s) + indices(s, n) =~= indices(0, n));
    assert(perm.to_multiset() =~= indices(0, n).to_multiset());
    lemma_map_multiset(perm, indices(0, n), f);
    lemma_map_multiset(perm, indices(0, n), g);
    assert(indices(0, n).map_values(f) =~= old_edges);
    assert(indices(0, n).map_values(g) =~= old_edges.map_values(|x: (u32, Seq<u8>)| x.0));
    assert(new_edges.map_values(|x: (u32, Seq<u8>)| x.0) =~= perm.map_values(g));
    // The merged targets ascend.
    assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] nth_of(after, t as int, a, e0.ids) <= #[trigger] nth_of(after, t as int, b, e0.ids) by {
        let (ia, ib) = (merged_index(order, start, a), merged_index(order, start, b));
        assert(nth_of(after, t as int, a, e0.ids) == key_of(tb, ia));
        assert(nth_of(after, t as int, b, e0.ids) == key_of(tb, ib));
        if b < start {
            assert(nth_of(before, t as int, a, e0.ids) <= nth_of(before, t as int, b, e0.ids));
        } else if a >= start {
            assert(key_of(tb, order[a - start] as int) <= key_of(tb, order[b - start] as int));
        } else if start <= ib < s {
            assert(nth_of(before, t as int, a, e0.ids) <= nth_of(before, t as int, ib, e0.ids));
        } else {
            let j = choose|j: int| 0 <= j < tail.len() && #[trigger] tail[j].1 == order[b - start];
            assert(tail[0].0 <= tail[j].0);
        }
    }
}

/// What [`lemma_merge_done`] asks: a merge of the tail of the leaf of `path` wrote `m.3`, its
/// sorted tail `m.2` and order `m.1` from `m.0` on, and the leaf's entry was then rewritten.
pub(super) open spec fn merge_done<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: (int, Seq<usize>, Seq<(u32, usize)>, Map<nat, u8>)) -> bool {
    let (top, count, w) = hub;
    let (start, order, tail, mid) = m;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
    let (t, v) = leaf_arrays(e0.leaf, w, e0.ids);
    let tb = e0.ids.all(bytes_of(before.owned(), t as nat, e0.ids.off(n) as nat));
    &&& hub_ok(before, top, count, w)
    &&& path_ok(before, top, path)
    &&& e0.tail > 0
    &&& tail.len() == n - s
    &&& forall|k: int| 0 <= k < tail.len() ==> s <= #[trigger] tail[k].1 < n && tail[k].0 == key_of(tb, tail[k].1 as int)
    &&& named(tail, n - s).to_multiset() == indices(s, n).to_multiset()
    &&& by_target(tail, 0, n - s)
    &&& 0 <= start <= s
    &&& forall|a: int| 0 <= a < start ==> #[trigger] key_of(tb, a) <= tail[0].0
    &&& order.len() == n - start
    &&& in_order(tb, order)
    &&& order.to_multiset() == indices(start, s).to_multiset().add(named(tail, n - s).to_multiset())
    &&& forall|k: int| 0 <= k < n ==> #[trigger] nth_in(mid, t as int, k, e0.ids)
                == nth_in(before.owned(), t as int, merged_index(order, start, k), e0.ids)
    &&& forall|k: int| 0 <= k < n ==> #[trigger] bytes_of(mid, (v + w * k) as nat, w as nat)
        == bytes_of(before.owned(), (v + w * merged_index(order, start, k)) as nat, w as nat)
    &&& mid.dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(t <= a < t + e0.ids.off(n)) && !(v <= a < v + w * n)
        ==> mid[a] == before.owned()[a]
    &&& after.owned() == placed_map(mid, entry_spec(d, l), entry_bytes(merged_entry(e0)))
}

/// The leaf after [`merge_done`]: right, holding the same edges, and the only page written but for
/// its entry.
proof fn lemma_merge_leaf<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: (int, Seq<usize>, Seq<(u32, usize)>, Map<nat, u8>))
    requires
        merge_done(after, before, hub, path, m),
    ensures
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            let e = merged_entry(e0);
            &&& entry_fits(e)
            &&& leaf_ok(after, e, hub.2)
            &&& touched_leaf(after, before, (e.leaf as int, d, l), e)
            &&& leaf_edges(after, e, hub.2).to_multiset() == leaf_edges(before, e0, hub.2).to_multiset()
            &&& leaf_edges(after, e, hub.2).map_values(|x: (u32, Seq<u8>)| x.0).to_multiset()
                == leaf_edges(before, e0, hub.2).map_values(|x: (u32, Seq<u8>)| x.0).to_multiset()
        }),
{
    let (top, count, w) = hub;
    let (start, order, tail, mid) = m;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = merged_entry(e0);
    let n = e0.sorted + e0.tail;
    let (t, v) = leaf_arrays(e0.leaf, w, e0.ids);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    lemma_entry(e);
    assert(leaf_ok(before, e0, w));
    lemma_leaf(w, n, e0.ids);
    lemma_leaf_apart(before, hub, path);
    assert(0 <= w * n && t + e0.ids.off(n) <= v && v + w * n <= e0.leaf + PAGE);
    // The leaf's bytes are the merge's.
    assert forall|k: int| 0 <= k < n implies #[trigger] nth_in(after.owned(), t as int, k, e0.ids)
                == nth_in(before.owned(), t as int, merged_index(order, start, k), e0.ids) by {
        let z = e0.ids.size() as nat;
        assert(nth_in(mid, t as int, k, e0.ids) == nth_in(before.owned(), t as int, merged_index(order, start, k), e0.ids));
        assert(bytes_of(after.owned(), (t + e0.ids.off(k)) as nat, z) =~= bytes_of(mid, (t + e0.ids.off(k)) as nat, z)) by {
            assert forall|i: int| 0 <= i < z implies #[trigger] bytes_of(after.owned(), (t + e0.ids.off(k)) as nat, z)[i]
                == bytes_of(mid, (t + e0.ids.off(k)) as nat, z)[i] by {
                let a = (t + e0.ids.off(k) + i) as nat;
                assert(e0.ids.off(k) + z <= e0.ids.off(n));
                assert(!entry_set(d, l).contains(a));
                assert(before.owned().dom().contains(a));
            }
        }
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] bytes_of(after.owned(), (v + w * k) as nat, w as nat)
        == bytes_of(before.owned(), (v + w * merged_index(order, start, k)) as nat, w as nat) by {
        assert(0 <= w * k && w * k + w <= w * n) by (nonlinear_arith) requires 0 <= k < n, 0 <= w;
        assert(bytes_of(after.owned(), (v + w * k) as nat, w as nat) =~= bytes_of(mid, (v + w * k) as nat, w as nat)) by {
            assert forall|i: int| 0 <= i < w implies #[trigger] bytes_of(after.owned(), (v + w * k) as nat, w as nat)[i]
                == bytes_of(mid, (v + w * k) as nat, w as nat)[i] by {
                let a = (v + w * k + i) as nat;
                assert(!entry_set(d, l).contains(a));
                assert(before.owned().dom().contains(a));
            }
        }
    }
    lemma_merged_leaf(after, before, e0, w, (start, order, tail));
    assert(leaf_ok(after, e, w));
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(mid, entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
    assert(touched_leaf(after, before, (e.leaf as int, d, l), e));
}

/// After a merge of a leaf's tail the hub is right, with the same edges and fences.
pub(super) proof fn lemma_merge_done<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: (int, Seq<usize>, Seq<(u32, usize)>, Map<nat, u8>))
    requires
        merge_done(after, before, hub, path, m),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            &&& hub_ok(after, top, count, w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset()
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& hub_fences(after, top) == hub_fences(before, top)
            &&& path_ok(after, top, path)
            &&& path_pos(after, top, path) == path_pos(before, top, path)
            &&& entry_in(after, d, l) == merged_entry(entry_in(before, d, l))
            &&& hub_leaves(after, top) == hub_leaves(before, top).update(path_pos(before, top, path), merged_entry(entry_in(before, d, l)))
        }),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = merged_entry(e0);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, w, path);
    lemma_merge_leaf(after, before, hub, path, m);
    lemma_entry(e);
    lemma_touched_leaf(after, before, hub, path, e);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    assert(fences[pos] == e0.fence);
    assert(targets[pos] == leaf_edges(before, e0, w).map_values(|x: (u32, Seq<u8>)| x.0));
    lemma_fewer_keeps(fences, targets, pos, leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0));
    assert(fences =~= fences.update(pos, e.fence));
    lemma_leaf_rewrite(after, before, hub, path, e);
    assert(hub_fences(after, top) =~= fences);
    let (m2, m0, mo) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), leaf_edges(before, e0, w).to_multiset());
    assert(m2 =~= m0) by {
        assert forall|x: (u32, Seq<u8>)| #[trigger] m2.count(x) == m0.count(x) by {
            assert(m2.add(mo).count(x) == m0.add(mo).count(x));
        }
    }
}

/// The entry of a leaf whose targets are spelled `ids` wide.
pub(in crate::bucket) open spec fn wide_entry(e: Entry, ids: Ids) -> Entry {
    Entry { ids, ..e }
}

/// What writing the `n` targets of the leaf at `leaf` anew, `ids` wide, and moving its values of
/// `w` bytes from `v` to where that leaves them does: its edges read as they did, and only its body
/// changed.
pub(super) proof fn lemma_spelled_anew(after: Map<nat, u8>, before: Map<nat, u8>, leaf: u64, nw: (int, int), v: int, ids: Ids, data: (Seq<u8>, Seq<u8>))
    requires
        0 <= nw.0 <= leaf_cap_of(nw.1, ids),
        0 <= nw.1 <= MAX_WIDTH,
        leaf + PAGE <= u64::MAX,
        owned(before, leaf as int, PAGE as int),
        0 <= v,
        data.0.len() == ids.off(nw.0),
        nw.1 > 0 ==> data.1 == bytes_of(before, v as nat, (nw.1 * nw.0) as nat),
        ({
            let wrote = placed_map(before, leaf as int, data.0);
            after == if nw.1 > 0 { placed_map(wrote, leaf_arrays(leaf, nw.1, ids).1 as int, data.1) } else { wrote }
        }),
    ensures
        after.dom() == before.dom(),
        forall|a: nat| #[trigger] before.contains_key(a) && !(leaf <= a < leaf + BODY) ==> after[a] == before[a],
        forall|k: int| 0 <= k < nw.0 ==> #[trigger] nth_in(after, leaf as int, k, ids) == ids.all(data.0)[k],
        forall|k: int| 0 <= k < nw.0 ==> #[trigger] bytes_of(after, (leaf_arrays(leaf, nw.1, ids).1 + nw.1 * k) as nat, nw.1 as nat)
            == bytes_of(before, (v + nw.1 * k) as nat, nw.1 as nat),
{
    let (n, w) = nw;
    let (words, values) = data;
    let v2 = leaf_arrays(leaf, w, ids).1 as int;
    let wrote = placed_map(before, leaf as int, words);
    let z = ids.off(n);
    lemma_leaf(w, n, ids);
    assert(after.dom() =~= before.dom());
    lemma_inside(before, leaf as int, words, 0, z);
    assert(words.subrange(0, z) =~= words);
    if w > 0 {
        lemma_outside(wrote, v2, values, leaf as int, z);
    }
    assert(bytes_of(after, leaf as nat, z as nat) == words);
    lemma_run_bytes(after, leaf as int, n, ids);
    assert forall|k: int| 0 <= k < n implies #[trigger] bytes_of(after, (v2 + w * k) as nat, w as nat)
        == bytes_of(before, (v + w * k) as nat, w as nat) by {
        assert(0 <= w * k && w * k + w <= w * n) by (nonlinear_arith) requires 0 <= k < n, 0 <= w;
        if w > 0 {
            lemma_inside(wrote, v2, values, w * k, w);
            assert(values.subrange(w * k, w * k + w) =~= bytes_of(before, (v + w * k) as nat, w as nat));
        } else {
            assert(bytes_of(after, (v2 + w * k) as nat, w as nat) =~= bytes_of(before, (v + w * k) as nat, w as nat));
        }
    }
}

/// What [`lemma_respelled`] asks: the leaf of `path` holds the edges it did in `mid`, its targets
/// `ids` wide, and its entry was then rewritten to say so.
pub(super) open spec fn respelled<M: Memory>(after: &Store<M>, mid: Map<nat, u8>, before: &Store<M>, hub: (int, int, int), path: Path, ids: Ids) -> bool {
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let n = e0.sorted + e0.tail;
    &&& hub_ok(before, top, count, w)
    &&& path_ok(before, top, path)
    &&& n <= leaf_cap_of(w, ids)
    &&& mid.dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(e0.leaf <= a < e0.leaf + BODY) ==> mid[a] == before.owned()[a]
    &&& forall|k: int| 0 <= k < n ==> #[trigger] nth_in(mid, e0.leaf as int, k, ids) == nth_of(before, e0.leaf as int, k, e0.ids)
    &&& forall|k: int| 0 <= k < n ==> #[trigger] bytes_of(mid, (leaf_arrays(e0.leaf, w, ids).1 + w * k) as nat, w as nat)
        == bytes_of(before.owned(), (leaf_arrays(e0.leaf, w, e0.ids).1 + w * k) as nat, w as nat)
    &&& after.owned() == placed_map(mid, entry_spec(d, l), entry_bytes(wide_entry(e0, ids)))
}

/// The leaf after [`respelled`]: right, holding the same edges, and the only page written but for
/// its entry.
proof fn lemma_respelled_leaf<M: Memory>(after: &Store<M>, mid: Map<nat, u8>, before: &Store<M>, hub: (int, int, int), path: Path, ids: Ids)
    requires
        respelled(after, mid, before, hub, path, ids),
    ensures
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            let e = wide_entry(e0, ids);
            &&& entry_fits(e)
            &&& leaf_ok(after, e, hub.2)
            &&& touched_leaf(after, before, (e.leaf as int, d, l), e)
            &&& leaf_edges(after, e, hub.2) == leaf_edges(before, e0, hub.2)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = wide_entry(e0, ids);
    let n = e0.sorted + e0.tail;
    let (t, v) = leaf_arrays(e0.leaf, w, ids);
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    lemma_entry(e);
    assert(leaf_ok(before, e0, w));
    lemma_leaf(w, n, ids);
    lemma_leaf_apart(before, hub, path);
    assert forall|k: int| 0 <= k < n implies #[trigger] nth_of(after, t as int, k, ids) == nth_of(before, t as int, k, e0.ids) by {
        let z = ids.size() as nat;
        let at = (t + ids.off(k)) as nat;
        assert(nth_in(mid, t as int, k, ids) == nth_of(before, t as int, k, e0.ids));
        assert(bytes_of(after.owned(), at, z) =~= bytes_of(mid, at, z)) by {
            assert forall|i: int| 0 <= i < z implies #[trigger] bytes_of(after.owned(), at, z)[i] == bytes_of(mid, at, z)[i] by {
                let a = (at + i) as nat;
                assert(ids.off(k) + z <= ids.off(n));
                assert(!entry_set(d, l).contains(a));
                assert(before.owned().dom().contains(a));
            }
        }
    }
    let (new, old) = (leaf_edges(after, e, w), leaf_edges(before, e0, w));
    assert forall|k: int| 0 <= k < n implies #[trigger] new[k] == old[k] by {
        assert(0 <= w * k && w * k + w <= w * n) by (nonlinear_arith) requires 0 <= k < n, 0 <= w;
        let at = (v + w * k) as nat;
        assert(nth_of(after, t as int, k, ids) == nth_of(before, t as int, k, e0.ids));
        assert(bytes_of(after.owned(), at, w as nat) =~= bytes_of(mid, at, w as nat)) by {
            assert forall|i: int| 0 <= i < w implies #[trigger] bytes_of(after.owned(), at, w as nat)[i] == bytes_of(mid, at, w as nat)[i] by {
                let a = (at + i) as nat;
                assert(!entry_set(d, l).contains(a));
                assert(before.owned().dom().contains(a));
            }
        }
    }
    assert(new =~= old);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] nth_of(after, e.leaf as int, a, ids) <= #[trigger] nth_of(after, e.leaf as int, b, ids) by {
        assert(nth_of(before, t as int, a, e0.ids) <= nth_of(before, t as int, b, e0.ids));
    }
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(mid, entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
}

/// After the targets of a leaf are [`respelled`] the hub is right, with the same edges, fences and
/// pages.
pub(super) proof fn lemma_respelled<M: Memory>(after: &Store<M>, mid: Map<nat, u8>, before: &Store<M>, hub: (int, int, int), path: Path, ids: Ids)
    requires
        respelled(after, mid, before, hub, path, ids),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            &&& hub_ok(after, top, count, w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset()
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& hub_fences(after, top) == hub_fences(before, top)
            &&& path_ok(after, top, path)
            &&& path_pos(after, top, path) == path_pos(before, top, path)
            &&& entry_in(after, d, l) == wide_entry(entry_in(before, d, l), ids)
            &&& hub_leaves(after, top) == hub_leaves(before, top).update(path_pos(before, top, path), wide_entry(entry_in(before, d, l), ids))
        }),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = wide_entry(e0, ids);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, w, path);
    lemma_respelled_leaf(after, mid, before, hub, path, ids);
    lemma_entry(e);
    lemma_touched_leaf(after, before, hub, path, e);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    let words = leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0);
    assert(targets[pos] == words);
    assert(targets.update(pos, words) =~= targets);
    assert(fences =~= fences.update(pos, e.fence));
    lemma_leaf_rewrite(after, before, hub, path, e);
    assert(hub_fences(after, top) =~= fences);
    let (m2, m0, mo) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), leaf_edges(before, e0, w).to_multiset());
    assert(m2 =~= m0) by {
        assert forall|x: (u32, Seq<u8>)| #[trigger] m2.count(x) == m0.count(x) by {
            assert(m2.add(mo).count(x) == m0.add(mo).count(x));
        }
    }
}

/// Whether removing item `i` of `s`, whose first `sorted` are sorted, closes the gap: for a sorted
/// one, but the last sorted one before a tail, or for the last. Any other takes the last's place.
pub(in crate::bucket) open spec fn closes(len: int, i: int, sorted: int) -> bool {
    (i < sorted && !(i == sorted - 1 && sorted < len)) || i == len - 1
}

/// `s` without item `i`, as [`closes`] says.
pub(in crate::bucket) open spec fn removed<A>(s: Seq<A>, i: int, sorted: int) -> Seq<A> {
    if closes(s.len() as int, i, sorted) { s.remove(i) } else { s.update(i, s.last()).drop_last() }
}

/// [`removed`] takes item `i` out of the multiset.
pub(in crate::bucket) proof fn lemma_removed<A>(s: Seq<A>, i: int, sorted: int)
    requires
        0 <= i < s.len(),
    ensures
        removed(s, i, sorted).to_multiset() == s.to_multiset().remove(s[i]),
        removed(s, i, sorted).len() == s.len() - 1,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    if !closes(s.len() as int, i, sorted) {
        let u = s.update(i, s.last());
        assert(u.drop_last() =~= u.remove(u.len() - 1));
        assert(u.to_multiset() == s.to_multiset().insert(s.last()).remove(s[i]));
        assert(u.drop_last().to_multiset() == u.to_multiset().remove(s.last()));
        assert(s.to_multiset().count(s[i]) > 0) by {
            assert(s.contains(s[i]));
        }
        assert(u.drop_last().to_multiset() =~= s.to_multiset().remove(s[i]));
    }
}

/// The entry of a leaf without edge `i`.
pub(in crate::bucket) open spec fn removed_entry(e: Entry, i: int) -> Entry {
    if i < e.sorted { Entry { sorted: (e.sorted - 1) as u32, ..e } } else { Entry { tail: (e.tail - 1) as u32, ..e } }
}

/// The leaf's arrays after its last edge took the place of edge `run.1` of its `run.0`.
pub(in crate::bucket) proof fn lemma_swap_last<M: Memory>(after: &Store<M>, before: &Store<M>, arrays: (u64, u64), run: (int, int), w: int, ids: Ids)
    requires
        0 <= run.1 < run.0 - 1,
        0 <= w,
        arrays.0 + ids.off(run.0) <= arrays.1,
        owned(before.owned(), arrays.0 as int, ids.off(run.0)),
        w > 0 ==> owned(before.owned(), arrays.1 as int, w * run.0),
        ({
            let (t, v) = (arrays.0 as int, arrays.1 as int);
            let (n, i) = run;
            let o1 = placed_map(before.owned(), t + ids.off(i), bytes_of(before.owned(), (t + ids.off(n - 1)) as nat, ids.size() as nat));
            after.owned() == placed_map(o1, v + w * i, bytes_of(o1, (v + w * (n - 1)) as nat, w as nat))
        }),
    ensures
        run_of(after, arrays.0 as int, run.0 - 1, ids)
            == run_of(before, arrays.0 as int, run.0, ids).update(run.1, run_of(before, arrays.0 as int, run.0, ids).last()).drop_last(),
        vals_of(after, arrays.1 as int, run.0 - 1, w)
            == vals_of(before, arrays.1 as int, run.0, w).update(run.1, vals_of(before, arrays.1 as int, run.0, w).last()).drop_last(),
        kept_outside(after.owned(), before.owned(), arrays, run.0, w, ids),
{
    let (t, v) = (arrays.0 as int, arrays.1 as int);
    let (n, i) = run;
    let o0 = before.owned();
    let moved = bytes_of(o0, (t + ids.off(n - 1)) as nat, ids.size() as nat);
    let o1 = placed_map(o0, t + ids.off(i), moved);
    let mv = bytes_of(o1, (v + w * (n - 1)) as nat, w as nat);
    assert(0 <= w * i && w * i + w <= w * (n - 1) && w * (n - 1) + w == w * n) by (nonlinear_arith)
        requires 0 <= i < n - 1, 0 <= w;
    assert forall|k: int| 0 <= k < n - 1 implies #[trigger] bytes_of(after.owned(), (t + ids.off(k)) as nat, ids.size() as nat)
        == bytes_of(o0, (t + ids.off(if k == i { n - 1 } else { k })) as nat, ids.size() as nat) by {
        if w > 0 {
            lemma_outside(o1, v + w * i, mv, t + ids.off(k), ids.size());
        } else {
            assert(mv.len() == 0);
            assert(after.owned() =~= o1);
        }
        if k == i {
            lemma_inside(o0, t + ids.off(i), moved, 0, ids.size());
            assert(moved.subrange(0, ids.size()) =~= moved);
        } else {
            lemma_outside(o0, t + ids.off(i), moved, t + ids.off(k), ids.size());
        }
    }
    let (ra, rb) = (run_of(after, t, n - 1, ids), run_of(before, t, n, ids));
    assert(ra =~= rb.update(i, rb.last()).drop_last()) by {
        assert forall|k: int| 0 <= k < n - 1 implies #[trigger] ra[k] == rb.update(i, rb.last()).drop_last()[k] by {
            assert(bytes_of(after.owned(), (t + ids.off(k)) as nat, ids.size() as nat) == bytes_of(o0, (t + ids.off(if k == i { n - 1 } else { k })) as nat, ids.size() as nat));
        }
    }
    let (va, vb) = (vals_of(after, v, n - 1, w), vals_of(before, v, n, w));
    assert(va =~= vb.update(i, vb.last()).drop_last()) by {
        assert forall|k: int| 0 <= k < n - 1 implies #[trigger] va[k] == vb.update(i, vb.last()).drop_last()[k] by {
            assert(0 <= w * k && w * k + w <= w * (n - 1)) by (nonlinear_arith) requires 0 <= k < n - 1, 0 <= w;
            if w > 0 {
                lemma_outside(o0, t + ids.off(i), moved, v + w * k, w);
                if k == i {
                    lemma_outside(o0, t + ids.off(i), moved, v + w * (n - 1), w);
                    lemma_inside(o1, v + w * i, mv, 0, w);
                    assert(mv.subrange(0, w) =~= mv);
                } else {
                    assert(w * k + w <= w * i || w * i + w <= w * k) by (nonlinear_arith) requires k != i, 0 <= k, 0 <= i, 0 < w;
                    lemma_outside(o1, v + w * i, mv, v + w * k, w);
                }
            } else {
                assert(va[k] =~= vb.update(i, vb.last()).drop_last()[k]);
            }
        }
    }
    assert forall|a: nat| #[trigger] o0.contains_key(a) && !(t <= a < t + ids.off(n)) && !(v <= a < v + w * n)
        implies after.owned()[a] == o0[a] by {
        if w == 0 {
            assert(after.owned() =~= o1);
        }
    }
}

/// A leaf's first `n` edges, whose first `sorted` ascend, without edge `i`, as [`removed`] leaves
/// them: the edges but that one, those the entry then counts as sorted still ascending.
pub(in crate::bucket) proof fn lemma_closed<M: Memory>(after: &Store<M>, before: &Store<M>, e0: Entry, i: int, w: int)
    requires
        0 <= i < e0.sorted + e0.tail,
        run_ascending(before, e0.leaf as int, e0.sorted as int, e0.ids),
        run_of(after, e0.leaf as int, e0.sorted + e0.tail - 1, e0.ids)
            == removed(run_of(before, e0.leaf as int, e0.sorted + e0.tail as int, e0.ids), i, e0.sorted as int),
        vals_of(after, leaf_arrays(e0.leaf, w, e0.ids).1 as int, e0.sorted + e0.tail - 1, w)
            == removed(vals_of(before, leaf_arrays(e0.leaf, w, e0.ids).1 as int, e0.sorted + e0.tail as int, w), i, e0.sorted as int),
    ensures
        run_ascending(after, e0.leaf as int, removed_entry(e0, i).sorted as int, e0.ids),
        run_edges(after, leaf_arrays(e0.leaf, w, e0.ids), e0.sorted + e0.tail - 1, w, e0.ids).to_multiset()
            == leaf_edges(before, e0, w).to_multiset().remove(leaf_edges(before, e0, w)[i]),
{
    let e = removed_entry(e0, i);
    let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
    let arrays = leaf_arrays(e0.leaf, w, e0.ids);
    let (t, v) = arrays;
    let (ro, vo) = (run_of(before, t as int, n, e0.ids), vals_of(before, v as int, n, w));
    let old_edges = leaf_edges(before, e0, w);
    assert(run_edges(after, arrays, n - 1, w, e0.ids) =~= removed(old_edges, i, s)) by {
        assert(zip(ro, vo) == old_edges);
        assert(run_edges(after, arrays, n - 1, w, e0.ids) == zip(removed(ro, i, s), removed(vo, i, s)));
    }
    lemma_removed(old_edges, i, s);
    let ra = run_of(after, t as int, n - 1, e0.ids);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] nth_of(after, e0.leaf as int, a, e0.ids) <= #[trigger] nth_of(after, e0.leaf as int, b, e0.ids) by {
        assert(nth_of(after, t as int, a, e0.ids) == ra[a] && nth_of(after, t as int, b, e0.ids) == ra[b]);
        if i < s && closes(n as int, i, s) {
            let (a2, b2) = (if a < i { a } else { a + 1 }, if b < i { b } else { b + 1 });
            assert(ra[a] == ro[a2] && ra[b] == ro[b2]);
            assert(nth_of(before, t as int, a2, e0.ids) <= nth_of(before, t as int, b2, e0.ids));
        } else {
            assert(ra[a] == ro[a] && ra[b] == ro[b]);
            assert(nth_of(before, t as int, a, e0.ids) <= nth_of(before, t as int, b, e0.ids));
        }
    }
}

/// What [`lemma_leaf_removed`] asks: the arrays of the leaf of `at.0` hold its edges but edge
/// `at.1`, then its entry is rewritten as `e`, which counts them.
pub(super) open spec fn leaf_removed<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int), e: Entry) -> bool {
    let (top, count, w) = hub;
    let (path, i) = at;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let n = e0.sorted + e0.tail;
    &&& hub_ok(before, top, count, w)
    &&& path_ok(before, top, path)
    &&& 0 <= i < n
    &&& e.leaf == e0.leaf
    &&& e.ids == e0.ids
    &&& e.fence == e0.fence
    &&& e.sorted + e.tail == n - 1
    &&& e.sorted <= e0.sorted
    &&& e.tail <= e0.tail
    &&& run_ascending(mid, e0.leaf as int, e.sorted as int, e0.ids)
    &&& run_edges(mid, leaf_arrays(e0.leaf, w, e0.ids), n - 1, w, e0.ids).to_multiset()
        == leaf_edges(before, e0, w).to_multiset().remove(leaf_edges(before, e0, w)[i])
    &&& kept_outside(mid.owned(), before.owned(), leaf_arrays(e0.leaf, w, e0.ids), n, w, e0.ids)
    &&& after.owned() == placed_map(mid.owned(), entry_spec(d, l), entry_bytes(e))
}

/// The leaf after [`leaf_removed`]: right, holding its edges but the one removed, and the only
/// page written but for its entry.
pub(super) proof fn lemma_removed_leaf<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int), e: Entry)
    requires
        leaf_removed(after, mid, before, hub, at, e),
    ensures
        ({
            let (path, i) = at;
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            &&& entry_fits(e)
            &&& leaf_ok(after, e, hub.2)
            &&& leaf_edges(after, e, hub.2).to_multiset() == leaf_edges(before, e0, hub.2).to_multiset().remove(leaf_edges(before, e0, hub.2)[i])
            &&& touched_leaf(after, before, (e.leaf as int, d, l), e)
        }),
{
    let (top, count, w) = hub;
    let (path, i) = at;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let n = e0.sorted + e0.tail;
    let arrays = leaf_arrays(e0.leaf, w, e0.ids);
    let (t, v) = arrays;
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    lemma_entry(e);
    assert(leaf_ok(before, e0, w));
    lemma_leaf(w, n, e0.ids);
    lemma_leaf_apart(before, hub, path);
    assert(w * (n - 1) <= w * n && 0 <= w * n) by (nonlinear_arith) requires 0 <= w, 1 <= n;
    assert forall|x: nat| t <= x < t + e0.ids.off(n - 1) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + PAGE);
        assert(!entry_set(d, l).contains(x));
        assert(before.owned().dom().contains(x));
    }
    assert forall|x: nat| v <= x < v + w * (n - 1) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + PAGE);
        assert(!entry_set(d, l).contains(x));
        assert(before.owned().dom().contains(x));
    }
    lemma_same_edges(after, mid, arrays, n - 1, w, e0.ids);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] nth_of(after, e.leaf as int, a, e0.ids) <= #[trigger] nth_of(after, e.leaf as int, b, e0.ids) by {
        assert(run_edges(after, arrays, n - 1, w, e0.ids)[a] == run_edges(mid, arrays, n - 1, w, e0.ids)[a]);
        assert(run_edges(after, arrays, n - 1, w, e0.ids)[b] == run_edges(mid, arrays, n - 1, w, e0.ids)[b]);
        assert(nth_of(mid, t as int, a, e0.ids) <= nth_of(mid, t as int, b, e0.ids));
    }
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(mid.owned(), entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(e.leaf <= a < e.leaf + PAGE)
        && !entry_set(d, l).contains(a) implies after.owned()[a] == before.owned()[a] by {
        assert(!(t <= a < t + e0.ids.off(n)));
        assert(!(v <= a < v + w * n));
    }
}

/// The entry of a leaf left with its first `keep` edges.
pub(in crate::bucket) open spec fn cut_entry(e: Entry, keep: int) -> Entry {
    let sorted = if e.sorted <= keep { e.sorted } else { keep as u32 };
    Entry { sorted, tail: (keep - sorted) as u32, ..e }
}

/// With the entry of the leaf of `at.0` rewritten to list its first `at.1` edges alone, the hub is
/// right and holds what it did but for the leaf's others.
pub(super) proof fn lemma_leaf_cut<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int))
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        path_ok(before, hub.0, at.0),
        ({
            let (d, l) = (at.0.directory as int, at.0.leaf as int);
            let e0 = entry_in(before, d, l);
            &&& 0 <= at.1 <= e0.sorted + e0.tail
            &&& after.owned() == placed_map(before.owned(), entry_spec(d, l), entry_bytes(cut_entry(e0, at.1)))
        }),
    ensures
        ({
            let (top, count, w) = hub;
            let (path, keep) = at;
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            &&& hub_ok(after, top, count - (e0.sorted + e0.tail - keep), w)
            &&& hub_edges(after, top, w).to_multiset().add(leaf_edges(before, e0, w).skip(keep).to_multiset())
                == hub_edges(before, top, w).to_multiset()
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
        }),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (path, keep) = at;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = cut_entry(e0, keep);
    let n = e0.sorted + e0.tail;
    let arrays = leaf_arrays(e0.leaf, w, e0.ids);
    let (t, v) = arrays;
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    lemma_entry(e);
    assert(leaf_ok(before, e0, w));
    lemma_leaf(w, n, e0.ids);
    lemma_leaf_apart(before, hub, path);
    assert(w * keep <= w * n && 0 <= w * keep) by (nonlinear_arith) requires 0 <= w, 0 <= keep <= n;
    assert forall|x: nat| t <= x < t + e0.ids.off(keep) implies #[trigger] after.owned()[x] == before.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + PAGE);
        assert(!entry_set(d, l).contains(x));
        assert(before.owned().dom().contains(x));
    }
    assert forall|x: nat| v <= x < v + w * keep implies #[trigger] after.owned()[x] == before.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + PAGE);
        assert(!entry_set(d, l).contains(x));
        assert(before.owned().dom().contains(x));
    }
    lemma_same_edges(after, before, arrays, keep, w, e0.ids);
    let (olds, news) = (leaf_edges(before, e0, w), leaf_edges(after, e, w));
    assert(news =~= olds.take(keep));
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] nth_of(after, e.leaf as int, a, e0.ids) <= #[trigger] nth_of(after, e.leaf as int, b, e0.ids) by {
        assert(nth_of(after, t as int, a, e0.ids) == news[a].0 && nth_of(after, t as int, b, e0.ids) == news[b].0);
        assert(nth_of(before, t as int, a, e0.ids) == olds[a].0 && nth_of(before, t as int, b, e0.ids) == olds[b].0);
        assert(nth_of(before, t as int, a, e0.ids) <= nth_of(before, t as int, b, e0.ids));
    }
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(before.owned(), entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
    assert(touched_leaf(after, before, (e.leaf as int, d, l), e));
    lemma_touched_leaf(after, before, hub, path, e);
    let pos = path_pos(before, top, path);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    let (tn, to) = (news.map_values(|x: (u32, Seq<u8>)| x.0), olds.map_values(|x: (u32, Seq<u8>)| x.0));
    assert(fences[pos] == e0.fence);
    assert(targets[pos] == to);
    assert(to =~= tn + to.skip(keep));
    vstd::seq_lib::lemma_multiset_commutative(tn, to.skip(keep));
    lemma_fewer_keeps(fences, targets, pos, tn);
    assert(fences =~= fences.update(pos, e.fence));
    lemma_leaf_rewrite(after, before, hub, path, e);
    assert(olds =~= news + olds.skip(keep));
    vstd::seq_lib::lemma_multiset_commutative(news, olds.skip(keep));
    let (m2, m0) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset());
    let gone = olds.skip(keep).to_multiset();
    assert(m2.add(gone) =~= m0) by {
        assert forall|y: (u32, Seq<u8>)| #[trigger] m2.add(gone).count(y) == m0.count(y) by {
            assert(m2.add(olds.to_multiset()).count(y) == m0.add(news.to_multiset()).count(y));
            assert(olds.to_multiset().count(y) == news.to_multiset().add(gone).count(y));
        }
    }
}

/// After [`leaf_removed`] the hub is right and holds one edge fewer, the one removed.
pub(super) proof fn lemma_leaf_removed<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int), e: Entry)
    requires
        leaf_removed(after, mid, before, hub, at, e),
    ensures
        ({
            let (top, count, w) = hub;
            let (path, i) = at;
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            &&& hub_ok(after, top, count - 1, w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset().remove(leaf_edges(before, e0, w)[i])
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& path_ok(after, top, path)
            &&& entry_in(after, d, l) == e
        }),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (path, i) = at;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let pos = path_pos(before, top, path);
    lemma_removed_leaf(after, mid, before, hub, at, e);
    lemma_path(before, top, count, w, path);
    lemma_entry(e);
    let old_edges = leaf_edges(before, e0, w);
    let news = leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0);
    let olds = old_edges.map_values(|x: (u32, Seq<u8>)| x.0);
    let new_edges = leaf_edges(after, e, w);
    let target = |x: (u32, Seq<u8>)| x.0;
    assert(old_edges.to_multiset().count(old_edges[i]) > 0) by {
        assert(old_edges.contains(old_edges[i]));
    }
    assert(new_edges.push(old_edges[i]).to_multiset() =~= old_edges.to_multiset());
    lemma_map_multiset(new_edges.push(old_edges[i]), old_edges, target);
    assert(new_edges.push(old_edges[i]).map_values(target) =~= news.push(olds[i]));
    assert(news =~= new_edges.map_values(target));
    assert(olds =~= old_edges.map_values(target));
    assert forall|x: u32| #[trigger] news.to_multiset().count(x) <= olds.to_multiset().count(x) by {
        assert(news.push(olds[i]).to_multiset().count(x) >= news.to_multiset().count(x));
    }
    lemma_touched_leaf(after, before, hub, path, e);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    assert(fences[pos] == e0.fence);
    assert(targets[pos] == olds);
    lemma_fewer_keeps(fences, targets, pos, news);
    assert(fences =~= fences.update(pos, e.fence));
    lemma_leaf_rewrite(after, before, hub, path, e);
    let (m2, m0, mo) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), old_edges.to_multiset());
    let x = old_edges[i];
    assert(mo.count(x) > 0) by {
        assert(old_edges.contains(x));
    }
    assert(m2 =~= m0.remove(x)) by {
        assert forall|y: (u32, Seq<u8>)| #[trigger] m2.count(y) == m0.remove(x).count(y) by {
            assert(m2.add(mo).count(y) == m0.add(mo.remove(x)).count(y));
        }
    }
}

/// A full leaf of a right hub, its tail merged, holds two edges or more, the last of which is
/// its greatest target and not below its fence.
pub(super) proof fn lemma_full_leaf<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path, e: Entry, ids: Ids)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
        e == entry_in(store, path.directory as int, path.leaf as int),
        e.tail == 0,
        e.sorted >= leaf_cap_of(hub.2, ids),
    ensures
        2 <= e.sorted <= leaf_cap_of(hub.2, e.ids),
        leaf_ok(store, e, hub.2),
        store.owns(e.leaf + e.ids.off(e.sorted - 1), e.ids.size()),
        e.leaf + e.ids.off(e.sorted as int) <= u64::MAX,
        hub_fences(store, hub.0)[path_pos(store, hub.0, path)] <= nth_of(store, e.leaf as int, e.sorted - 1, e.ids),
        forall|x: u32| #[trigger] hub_targets(store, hub.0, hub.2)[path_pos(store, hub.0, path)].contains(x)
            ==> x <= nth_of(store, e.leaf as int, e.sorted - 1, e.ids),
{
    let (top, count, w) = hub;
    let pos = path_pos(store, top, path);
    let n = e.sorted as int;
    lemma_path(store, top, count, w, path);
    assert(leaf_ok(store, e, w));
    lemma_leaf(w, n, e.ids);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(BODY as int, ids.size() + w, 36);
    assert(BODY as int / 36 == 112) by (compute);
    assert(store.owns(e.leaf + e.ids.off(n - 1), e.ids.size())) by {
        assert forall|a: nat| e.leaf + e.ids.off(n - 1) <= a < e.leaf + e.ids.off(n - 1) + e.ids.size() implies #[trigger] store.owned().dom().contains(a) by {
            assert(e.leaf <= a < e.leaf + PAGE);
        }
    }
    lemma_leaf_word(store, e, w);
    let last = nth_of(store, e.leaf as int, n - 1, e.ids);
    let ts = hub_targets(store, top, w)[pos];
    assert(ts == leaf_edges(store, e, w).map_values(|x: (u32, Seq<u8>)| x.0));
    assert(ts[n - 1] == last);
    assert(ts.contains(last));
    assert forall|x: u32| #[trigger] ts.contains(x) implies x <= last by {
        let k = choose|k: int| 0 <= k < ts.len() && ts[k] == x;
        assert(ts[k] == nth_of(store, e.leaf as int, k, e.ids));
    }
}

/// A leaf split after `k` with fence `f` for its upper half: `t`, which went to `k`, goes to the
/// upper half when not below `f`, else to the lower.
pub(in crate::bucket) proof fn lemma_split_for(fences: Seq<u32>, t: u32, k: int, f: u32)
    requires
        leaf_for(fences, t, k),
    ensures
        t >= f ==> leaf_for(fences.insert(k + 1, f), t, k + 1),
        t < f ==> leaf_for(fences.insert(k + 1, f), t, k),
{
    let g = fences.insert(k + 1, f);
    assert forall|j: int| k + 1 < j < g.len() implies #[trigger] g[j] > t by {
        assert(g[j] == fences[j - 1]);
    }
    if t < f {
        assert forall|j: int| k < j < g.len() implies #[trigger] g[j] > t by {
            if j > k + 1 {
                assert(g[j] == fences[j - 1]);
            }
        }
    }
}

/// Twelve bytes are the bytes of the entry they hold.
pub(super) proof fn lemma_entry_bytes(bytes: Seq<u8>)
    requires
        bytes.len() == ENTRY,
    ensures
        entry_bytes(entry_of(bytes)) == bytes,
{
    lemma_u32();
    le::lemma_u16();
    let e = entry_of(bytes);
    let page = u32_of(bytes.subrange(4, 8));
    assert((page as int * 4096) / 4096 == page as int) by (nonlinear_arith)
        requires 0 <= page as int;
    assert(page_spec(e.leaf) == page);
    assert(e.sorted as u16 == u16_of(bytes.subrange(8, 10)));
    let x = u16_of(bytes.subrange(10, 12));
    assert((x & 0x7FFF) | 0u16 == x || x & 0x8000 != 0) by (bit_vector);
    assert((x & 0x7FFF) | 0x8000u16 == x || x & 0x8000 == 0) by (bit_vector);
    assert(tail_bits(e) == x);
    assert(bytes =~= bytes.subrange(0, 4) + bytes.subrange(4, 8) + bytes.subrange(8, 10) + bytes.subrange(10, 12));
}

/// What [`lemma_leaf_set`] asks: a write of `value` over value `at.1` of the leaf of `at.0`.
pub(super) open spec fn leaf_set<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int), value: Seq<u8>) -> bool {
    &&& hub_ok(before, hub.0, hub.1, hub.2)
    &&& path_ok(before, hub.0, at.0)
    &&& 0 <= at.1 < entry_in(before, at.0.directory as int, at.0.leaf as int).sorted
        + entry_in(before, at.0.directory as int, at.0.leaf as int).tail
    &&& value.len() == hub.2
    &&& after.owned() == placed_map(
        before.owned(),
        leaf_arrays(entry_in(before, at.0.directory as int, at.0.leaf as int).leaf, hub.2, entry_in(before, at.0.directory as int, at.0.leaf as int).ids).1 + hub.2 * at.1,
        value,
    )
}

/// The leaf after [`leaf_set`]: right, its edge's value replaced, and the only page written.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_set_leaf<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int), value: Seq<u8>)
    requires
        leaf_set(after, before, hub, at, value),
    ensures
        entry_fits(entry_in(before, at.0.directory as int, at.0.leaf as int)),
        leaf_ok(after, entry_in(before, at.0.directory as int, at.0.leaf as int), hub.2),
        leaf_edges(after, entry_in(before, at.0.directory as int, at.0.leaf as int), hub.2)
            == leaf_edges(before, entry_in(before, at.0.directory as int, at.0.leaf as int), hub.2).update(
                at.1,
                (leaf_edges(before, entry_in(before, at.0.directory as int, at.0.leaf as int), hub.2)[at.1].0, value),
            ),
        touched_leaf(
            after,
            before,
            (
                entry_in(before, at.0.directory as int, at.0.leaf as int).leaf as int,
                at.0.directory as int,
                at.0.leaf as int,
            ),
            entry_in(before, at.0.directory as int, at.0.leaf as int),
        ),
{
    let top = hub.0;
    let count = hub.1;
    let w = hub.2;
    let path = at.0;
    let i = at.1;
    let d = path.directory as int;
    let l = path.leaf as int;
    let e = entry_in(before, d, l);
    let n = e.sorted + e.tail;
    let arrays = leaf_arrays(e.leaf, w, e.ids);
    let t = arrays.0;
    let v = arrays.1;
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    assert(leaf_ok(before, e, w));
    lemma_leaf(w, n, e.ids);
    lemma_leaf_apart(before, hub, path);
    assert(0 <= w * i && w * i + w <= w * n && 0 <= w * n) by (nonlinear_arith)
        requires 0 <= w, 0 <= i < n;
    assert(before.owns(t as int, e.ids.off(n)));
    assert(w > 0 ==> before.owns(v as int, w * n));
    crate::bucket::run::lemma_set_value(before, after, arrays, n, w, i, value, e.ids);
    let l0 = leaf_edges(before, e, w);
    let l1 = leaf_edges(after, e, w);
    assert(after.owned().dom() =~= before.owned().dom());
    lemma_leaf_word(before, e, w);
    lemma_leaf_word(after, e, w);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] nth_of(after, e.leaf as int, a, e.ids) <= #[trigger] nth_of(after, e.leaf as int, b, e.ids) by {
        assert(l1[a].0 == l0[a].0 && l1[b].0 == l0[b].0);
        assert(nth_of(before, e.leaf as int, a, e.ids) <= nth_of(before, e.leaf as int, b, e.ids));
    }
    let entry = bytes_of(before.owned(), entry_spec(d, l) as nat, ENTRY as nat);
    lemma_directory(before, top, count, w, path_r(before, hub.0, path));
    assert(entry_spec(d, l) + ENTRY <= d + PAGE);
    let wat = v + w * i;
    if w == 0 {
        assert(after.owned() =~= before.owned());
    } else {
        let ea = entry_spec(d, l);
        assert(e.leaf <= wat && wat + w <= e.leaf + PAGE);
        if !(ea + ENTRY <= wat || wat + w <= ea) {
            let p: nat = if ea <= wat { wat as nat } else { ea as nat };
            assert(e.leaf <= p < e.leaf + PAGE);
            assert(entry_set(d, l).contains(p));
            assert(false);
        }
        lemma_outside(before.owned(), wat, value, ea, ENTRY as int);
    }
    lemma_entry_bytes(entry);
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(e.leaf <= a < e.leaf + PAGE)
        && !entry_set(d, l).contains(a) implies after.owned()[a] == before.owned()[a] by {}
}

/// After [`leaf_set`] the hub is right, with the same pages, and the edge's value is replaced
/// in its multiset.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub(super) proof fn lemma_leaf_set<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int), value: Seq<u8>)
    requires
        leaf_set(after, before, hub, at, value),
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_edges(after, hub.0, hub.2).to_multiset() == hub_edges(before, hub.0, hub.2).to_multiset()
            .remove(leaf_edges(before, entry_in(before, at.0.directory as int, at.0.leaf as int), hub.2)[at.1])
            .insert((leaf_edges(before, entry_in(before, at.0.directory as int, at.0.leaf as int), hub.2)[at.1].0, value)),
        hub_frame(after, before, hub.0),
        hub_pages(after, hub.0) == hub_pages(before, hub.0),
{
    let top = hub.0;
    let count = hub.1;
    let w = hub.2;
    let path = at.0;
    let i = at.1;
    let e = entry_in(before, path.directory as int, path.leaf as int);
    lemma_set_leaf(after, before, hub, at, value);
    lemma_path(before, top, count, w, path);
    lemma_touched_leaf(after, before, hub, path, e);
    let pos = path_pos(before, top, path);
    let l0 = leaf_edges(before, e, w);
    let l1 = leaf_edges(after, e, w);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    let news = l1.map_values(|x: (u32, Seq<u8>)| x.0);
    assert(targets[pos] == l0.map_values(|x: (u32, Seq<u8>)| x.0));
    assert(news =~= targets[pos]);
    assert(targets.update(pos, news) =~= targets);
    assert(fences.update(pos, e.fence) =~= fences);
    lemma_leaf_rewrite(after, before, hub, path, e);
    assert(hub_leaves(before, top)[pos] == e);
    let m2 = hub_edges(after, top, w).to_multiset();
    let m0 = hub_edges(before, top, w).to_multiset();
    let old = l0[i];
    let new = (l0[i].0, value);
    let leaves = hub_leaves(before, top);
    let seqs = leaves.map_values(|f: Entry| leaf_edges(before, f, w));
    assert(seqs[pos] == l0);
    assert(l0[i] == old);
    assert(seqs[pos].contains(old));
    lemma_flat_has(seqs, old);
    assert(hub_edges(before, top, w).contains(old));
    assert(m2 =~= m0.remove(old).insert(new)) by {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(l0.contains(old));
        assert(m0.count(old) > 0);
        assert(l1.to_multiset() == l0.to_multiset().insert(new).remove(old));
        assert(m2.add(l0.to_multiset()) == m0.add(l1.to_multiset()));
        assert forall|y: (u32, Seq<u8>)| #[trigger] m2.count(y) == m0.remove(old).insert(new).count(y) by {
            assert(m2.add(l0.to_multiset()).count(y) == m0.add(l1.to_multiset()).count(y));
            if y == old {
                assert(l0.to_multiset().count(old) > 0);
            }
        }
    }
}
} // verus!
