//! Lemmas for splitting a full directory under a root of a level-2 top: its upper half moved to
//! a new directory listed after it in the root. The hub keeps its roots, leaves, edges and
//! fences, and grows by the new page.

use super::Path;
use super::lift::{
    entries_ascend, lemma_ascend, lemma_fine, lemma_fresh_apart, lemma_grown_in,
    lemma_kept_off_two, lemma_listing_insert, lemma_listing_kept, lemma_page_beside, lemma_rebuilt,
};
use super::model::*;
use super::regroup::{
    cut_off, cut_tables, lemma_cut_off, lemma_kept_page, lemma_pages_apart, lemma_path_moved,
    lemma_regrouped, lemma_root_grown, listing, path_moved, regrouped, root_grown,
};
use super::shape::*;
use crate::bucket::DIRECTORY_MAX;
use crate::bucket::hub::fence::fenced;
use crate::bucket::search::word_of;
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store};
use vstd::prelude::*;

verus! {

/// What [`lemma_branched`] asks: the full directory of `path` under a root of a level-2 top with
/// room cut in half, its upper half moved to the fresh page at `m` and listed after it in the
/// root with its first fence; the graph's bytes changed only in the directory and the root, and
/// the new ones are `m`'s.
#[verifier::opaque]
pub(super) open spec fn branched<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int) -> bool {
    let top = hub.0;
    let x = path.root.unwrap();
    let p = x.0 as int;
    let d = path.directory as int;
    let t = table(before, d);
    let h = (t.len() / 2) as int;
    &&& hub_ok(before, top, hub.1, hub.2)
    &&& level_of(word_of(before, top)) == 2
    &&& path_ok(before, top, path)
    &&& path.root is Some
    &&& x.2 < DIRECTORY_MAX
    &&& t.len() >= 2
    &&& fresh_off(before, m)
    &&& page_ok(after, m)
    &&& page_ok(after, d)
    &&& page_ok(after, p)
    &&& table(after, d) == t.take(h)
    &&& level_of(word_of(after, d)) == 0
    &&& table(after, m) == t.skip(h)
    &&& level_of(word_of(after, m)) == 0
    &&& table(after, p) == table(before, p).insert(x.1 + 1, listing(m, t[h].fence))
    &&& level_of(word_of(after, p)) == 1
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(d <= a < d + PAGE) && !(p <= a < p + PAGE)
        ==> after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) ==> m <= a < m + PAGE
}

/// A directory cut ([`cut_off`]) under a root of a level-2 top, then listed in the root
/// (`after`), leaves the hub [`branched`].
pub(super) proof fn lemma_branch_made<M: Memory>(after: &Store<M>, cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int)
    requires
        cut_off(cut, before, hub, path, m),
        level_of(word_of(before, hub.0)) == 2,
        path.root is Some,
        path.root.unwrap().2 < DIRECTORY_MAX,
        only_page(after, cut, path.root.unwrap().0 as int),
        table(after, path.root.unwrap().0 as int) == table(cut, path.root.unwrap().0 as int).insert(
            path.root.unwrap().1 + 1, listing(m, word_of(cut, entry_spec(m, 0)))),
        level_of(word_of(after, path.root.unwrap().0 as int)) == 1,
    ensures
        branched(after, before, hub, path, m),
{
    reveal(branched);
    let (top, count, w) = hub;
    let x = path.root.unwrap();
    let p = x.0 as int;
    let d = path.directory as int;
    let u = path_u(path);
    let pages = hub_pages(before, top);
    lemma_cut_off(cut, before, hub, path, m);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_root(before, top, count, w, u);
    assert(pages[1 + u] == p);
    let r = path_r(before, top, path);
    assert(pages[dir_at(before, top, r)] == d);
    assert(pages[1 + u] != pages[dir_at(before, top, r)]);
    assert(page_kept(cut, before, p, Set::empty()));
    lemma_directory_kept(cut, before, p);
    assert(table(before, d).len() == DIRECTORY_MAX);
    assert(table(cut, d).len() == count_of(word_of(cut, d)));
    assert(table(cut, m).len() == count_of(word_of(cut, m)));
    assert(directory_ok(cut, d));
    assert(directory_ok(cut, m));
    lemma_pages_apart(p, d);
    lemma_pages_apart(p, m);
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] cut.owned().contains_key(a) by {
        assert(cut.owned().dom().contains(a));
    }
    lemma_page_beside(after, cut, p, d);
    lemma_page_beside(after, cut, p, m);
    lemma_directory_kept(after, cut, d);
    lemma_directory_kept(after, cut, m);
    assert(after.owned().dom() == cut.owned().dom());
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies after.owned().contains_key(a) by {
        assert(cut.owned().contains_key(a));
        assert(cut.owned().dom().contains(a));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(d <= a < d + PAGE) && !(p <= a < p + PAGE)
        implies after.owned()[a] == before.owned()[a] by {
        assert(cut.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) implies m <= a < m + PAGE by {
        assert(after.owned().dom().contains(a));
        assert(cut.owned().contains_key(a));
    }
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(cut.owned().dom().contains(a));
    }
    assert(page_ok(after, p));
}

/// The pages of a hub [`branched`] other than the directory and the root are kept: the top, the
/// other roots, and the other directories, right and with their tables.
#[verifier::rlimit(40)]
proof fn lemma_branch_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int)
    requires
        branched(after, before, hub, path, m),
    ensures
        ({
            let top = hub.0;
            let rs = roots(before, top);
            let ds = dirs(before, top);
            let u = path_u(path);
            let r = path_r(before, top, path);
            &&& 0 <= u < rs.len()
            &&& rs[u] == path.root.unwrap().0
            &&& ds[r] == path.directory
            &&& word_of(after, top) == word_of(before, top)
            &&& table(after, top) == table(before, top)
            &&& directory_ok(after, top)
            &&& forall|v: int| 0 <= v < rs.len() && v != u ==> {
                &&& table(after, #[trigger] rs[v]) == table(before, rs[v])
                &&& word_of(after, rs[v]) == word_of(before, rs[v])
                &&& directory_ok(after, rs[v])
            }
            &&& forall|k: int| 0 <= k < ds.len() && k != r ==> {
                &&& table(after, #[trigger] ds[k]) == table(before, ds[k])
                &&& directory_ok(after, ds[k])
                &&& level_of(word_of(after, ds[k])) == 0
            }
            &&& forall|k: int| 0 <= k < ds.len() ==> #[trigger] ds[k] != m
            &&& forall|i: int| 0 <= i < hub_leaves(before, top).len()
                ==> page_kept(after, before, #[trigger] hub_leaves(before, top)[i].leaf as int, Set::empty())
        }),
{
    reveal(branched);
    let (top, count, w) = hub;
    let rs = roots(before, top);
    let ds = dirs(before, top);
    let u = path_u(path);
    let r = path_r(before, top, path);
    let p = path.root.unwrap().0 as int;
    let d = path.directory as int;
    let pages = hub_pages(before, top);
    lemma_tables(before, top, count, w);
    lemma_pages(before, top, count, w);
    lemma_upper(before, top, count, w);
    lemma_root(before, top, count, w, u);
    lemma_directory(before, top, count, w, r);
    lemma_kept_off_two(after, before, hub, (d, p));
    lemma_fresh_apart(before, hub, m);
    let dr = dir_at(before, top, r);
    assert(pages[0] == top && pages[1 + u] == p && pages[dr] == d);
    assert(pages[0] != pages[1 + u] && pages[0] != pages[dr]);
    lemma_directory_kept(after, before, top);
    assert forall|v: int| 0 <= v < rs.len() && v != u implies {
        &&& table(after, #[trigger] rs[v]) == table(before, rs[v])
        &&& word_of(after, rs[v]) == word_of(before, rs[v])
        &&& directory_ok(after, rs[v])
    } by {
        lemma_root(before, top, count, w, v);
        assert(pages[1 + v] == rs[v]);
        assert(pages[1 + v] != pages[1 + u]);
        assert(pages[1 + v] != pages[dr]);
        lemma_directory_kept(after, before, rs[v]);
    }
    assert forall|k: int| 0 <= k < ds.len() && k != r implies {
        &&& table(after, #[trigger] ds[k]) == table(before, ds[k])
        &&& directory_ok(after, ds[k])
        &&& level_of(word_of(after, ds[k])) == 0
    } by {
        lemma_directory(before, top, count, w, k);
        let i = dir_at(before, top, k);
        assert(pages[i] == ds[k]);
        assert(pages[1 + u] != pages[i]);
        assert(pages[dr] != pages[i]);
        lemma_directory_kept(after, before, ds[k]);
    }
    assert forall|k: int| 0 <= k < ds.len() implies #[trigger] ds[k] != m by {
        assert(pages[dir_at(before, top, k)] == ds[k]);
    }
    assert forall|i: int| 0 <= i < hub_leaves(before, top).len()
        implies page_kept(after, before, #[trigger] hub_leaves(before, top)[i].leaf as int, Set::empty()) by {
        let j = leaf_at(before, top, i);
        assert(pages[j] == hub_leaves(before, top)[i].leaf);
        assert(pages[1 + u] != pages[j]);
        assert(pages[dr] != pages[j]);
    }
}

/// A hub [`branched`] has the same roots, and the new directory after the cut one.
#[verifier::rlimit(40)]
proof fn lemma_branch_groups<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int)
    requires
        branched(after, before, hub, path, m),
    ensures
        ({
            let top = hub.0;
            let x = path.root.unwrap();
            let r = path_r(before, top, path);
            let u = path_u(path);
            let gs = groups(before, top);
            &&& roots(after, top) == roots(before, top)
            &&& groups(after, top) == gs.update(u, gs[u].insert(x.1 + 1, m))
            &&& dirs(after, top) == dirs(before, top).insert(r + 1, m)
            &&& heads(after, top) == heads(before, top)
        }),
{
    reveal(branched);
    let (top, count, w) = hub;
    let x = path.root.unwrap();
    let p = x.0 as int;
    let u = path_u(path);
    let rs = roots(before, top);
    let gs = groups(before, top);
    lemma_branch_kept(after, before, hub, path, m);
    lemma_tables(before, top, count, w);
    lemma_root(before, top, count, w, u);
    assert(roots(after, top) =~= rs);
    let gs2 = gs.update(u, gs[u].insert(x.1 + 1, m));
    assert(gs[u] == listed(before, p));
    assert forall|v: int| 0 <= v < gs2.len() implies #[trigger] groups(after, top)[v] == gs2[v] by {
        if v != u {
            assert(table(after, rs[v]) == table(before, rs[v]));
        } else {
            assert(listed(after, p) =~= gs[u].insert(x.1 + 1, m));
        }
    }
    assert(groups(after, top) =~= gs2);
    lemma_flat_insert(gs, u, x.1 + 1, m);
    assert(heads(after, top) =~= heads(before, top));
}

/// A hub [`branched`] has the cut directory's halves for tables, the same leaves, and the new
/// page among its pages after the cut directory.
#[verifier::rlimit(40)]
proof fn lemma_branch_shape<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int)
    requires
        branched(after, before, hub, path, m),
    ensures
        ({
            let top = hub.0;
            let x = path.root.unwrap();
            let t = table(before, path.directory as int);
            let h = (t.len() / 2) as int;
            let r = path_r(before, top, path);
            let u = path_u(path);
            let gs = groups(before, top);
            &&& roots(after, top) == roots(before, top)
            &&& groups(after, top) == gs.update(u, gs[u].insert(x.1 + 1, m))
            &&& dirs(after, top) == dirs(before, top).insert(r + 1, m)
            &&& tables(after, top) == cut_tables(tables(before, top), r, h)
            &&& hub_leaves(after, top) == hub_leaves(before, top)
            &&& heads(after, top) == heads(before, top)
            &&& hub_pages(after, top) == hub_pages(before, top).insert(dir_at(before, top, r + 1), m)
            &&& 0 < h < t.len()
        }),
{
    reveal(branched);
    let (top, count, w) = hub;
    let d = path.directory as int;
    let t = table(before, d);
    let n = t.len() as int;
    let h = n / 2;
    let r = path_r(before, top, path);
    let ds = dirs(before, top);
    let ts = tables(before, top);
    lemma_branch_kept(after, before, hub, path, m);
    lemma_branch_groups(after, before, hub, path, m);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, r);
    let ts2 = cut_tables(ts, r, h);
    assert forall|k: int| 0 <= k < ts2.len() implies #[trigger] tables(after, top)[k] == ts2[k] by {
        if k < r {
            assert(table(after, ds[k]) == table(before, ds[k]));
        } else if k > r + 1 {
            assert(table(after, ds[k - 1]) == table(before, ds[k - 1]));
        }
    }
    assert(tables(after, top) =~= ts2);
    lemma_flat_cut(ts, r, h);
    assert(hub_pages(after, top) =~= hub_pages(before, top).insert(dir_at(before, top, r + 1), m));
}

/// The first fence of the half a hub [`branched`] moved lies between those of the root's entries
/// around it.
#[verifier::rlimit(40)]
proof fn lemma_branch_fences<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int)
    requires
        branched(after, before, hub, path, m),
    ensures
        ({
            let x = path.root.unwrap();
            let tp = table(before, x.0 as int);
            let t = table(before, path.directory as int);
            let h = (t.len() / 2) as int;
            let u = path_u(path);
            &&& tp[x.1 as int].leaf == path.directory
            &&& (x.1 > 0 || u > 0) ==> tp[x.1 as int].fence == t[0].fence
            &&& x.1 == 0 && u == 0 ==> tp[0].fence == 0
            &&& t[0].fence <= t[h].fence
            &&& x.1 + 1 < tp.len() ==> t[h].fence <= tp[x.1 + 1].fence
        }),
{
    reveal(branched);
    reveal(root_ok);
    let (top, count, w) = hub;
    let x = path.root.unwrap();
    let p = x.0 as int;
    let d = path.directory as int;
    let tp = table(before, p);
    let t = table(before, d);
    let n = t.len() as int;
    let h = n / 2;
    let r = path_r(before, top, path);
    let u = path_u(path);
    let ds = dirs(before, top);
    let ts = tables(before, top);
    lemma_tables(before, top, count, w);
    lemma_root(before, top, count, w, u);
    lemma_directory(before, top, count, w, r);
    assert(tp[x.1 as int] == entry_in(before, p, x.1 as int));
    assert(root_fine(before, p, u == 0));
    lemma_fine(before, p, u == 0);
    lemma_ascend(before, d);
    assert(entries_ascend(t));
    assert(t[0].fence <= t[h].fence);
    if x.1 + 1 < tp.len() {
        let q = ds[r + 1];
        assert(tp[x.1 + 1] == entry_in(before, p, x.1 + 1));
        lemma_directory(before, top, count, w, r + 1);
        assert(ts[r + 1] == table(before, q));
        let leaves = hub_leaves(before, top);
        assert(leaves[flat_at(ts, r) + h] == entry_in(before, d, h));
        assert(leaves[flat_at(ts, r + 1) + 0] == entry_in(before, q, 0));
        assert(fenced(hub_fences(before, top), hub_targets(before, top, w)));
        assert(hub_fences(before, top)[flat_at(ts, r) + h] <= hub_fences(before, top)[flat_at(ts, r + 1)]);
    }
}

/// The roots of a hub [`branched`] are right.
#[verifier::rlimit(100)]
proof fn lemma_branch_roots<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int)
    requires
        branched(after, before, hub, path, m),
    ensures
        root_ok(after, hub.0),
        directory_ok(after, hub.0),
{
    let (top, count, w) = hub;
    let x = path.root.unwrap();
    let p = x.0 as int;
    let d = path.directory as int;
    let tp = table(before, p);
    let t = table(before, d);
    let n = t.len() as int;
    let h = n / 2;
    let f = t[h].fence;
    let r = path_r(before, top, path);
    let u = path_u(path);
    let rs = roots(before, top);
    let ds = dirs(before, top);
    lemma_branch_kept(after, before, hub, path, m);
    lemma_branch_shape(after, before, hub, path, m);
    lemma_branch_fences(after, before, hub, path, m);
    reveal(branched);
    reveal(root_ok);
    lemma_tables(before, top, count, w);
    lemma_upper(before, top, count, w);
    lemma_root(before, top, count, w, u);
    lemma_directory(before, top, count, w, r);
    let tt = table(before, top);
    assert(table(after, d).len() == h);
    assert(table(after, m).len() == n - h);
    assert(directory_ok(after, d));
    assert(directory_ok(after, m));
    // Every directory is right.
    let ds2 = ds.insert(r + 1, m);
    assert forall|k: int| 0 <= k < ds2.len() implies {
        &&& directory_ok(after, #[trigger] ds2[k])
        &&& level_of(word_of(after, ds2[k])) == 0
    } by {
        if k < r {
            assert(ds2[k] == ds[k]);
        } else if k > r + 1 {
            assert(ds2[k] == ds[k - 1]);
        }
    }
    // The cut directory's root is right.
    assert(root_fine(before, p, u == 0));
    lemma_fine(before, p, u == 0);
    assert forall|j: int| 0 <= j < tp.len() implies table(after, #[trigger] tp[j].leaf as int)[0].fence
        == table(before, tp[j].leaf as int)[0].fence by {
        assert(tp[j] == entry_in(before, p, j));
        assert(ds[root_base(before, top, u) + j] == tp[j].leaf);
        if j == x.1 {
            assert(t.take(h)[0] == t[0]);
        }
    }
    lemma_listing_kept(after, before, tp, u == 0);
    assert(t.skip(h)[0] == t[h]);
    lemma_listing_insert(after, tp, u == 0, x.1 + 1, listing(m, f));
    lemma_fine(after, p, u == 0);
    assert(table(after, p).len() == tp.len() + 1);
    assert(directory_ok(after, p));
    assert(table(after, p)[0] == tp[0]);
    // So is every other root.
    assert forall|v: int| 0 <= v < count_of(word_of(after, top)) implies {
        let q = #[trigger] table(after, top)[v].leaf as int;
        &&& directory_ok(after, q)
        &&& level_of(word_of(after, q)) == 1
        &&& root_fine(after, q, v == 0)
        &&& v > 0 ==> table(after, top)[v].fence == table(after, q)[0].fence
    } by {
        assert(tt[v].leaf == rs[v]);
        if v != u {
            lemma_branch_other(after, before, hub, path, m, v);
        }
    }
    lemma_ascend(before, top);
    lemma_ascend(after, top);
}

/// Root `v` of a hub [`branched`], not the one over the cut directory, is still right.
#[verifier::rlimit(40)]
proof fn lemma_branch_other<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int, v: int)
    requires
        branched(after, before, hub, path, m),
        0 <= v < roots(before, hub.0).len(),
        v != path_u(path),
    ensures
        directory_ok(after, roots(before, hub.0)[v]),
        level_of(word_of(after, roots(before, hub.0)[v])) == 1,
        root_fine(after, roots(before, hub.0)[v], v == 0),
        v > 0 ==> table(before, hub.0)[v].fence == table(after, roots(before, hub.0)[v])[0].fence,
{
    let (top, count, w) = hub;
    let rs = roots(before, top);
    let q = rs[v];
    let tq = table(before, q);
    let r = path_r(before, top, path);
    let u = path_u(path);
    lemma_branch_kept(after, before, hub, path, m);
    reveal(branched);
    reveal(root_ok);
    lemma_tables(before, top, count, w);
    lemma_root(before, top, count, w, v);
    lemma_root(before, top, count, w, u);
    assert(table(before, top)[v].leaf == q);
    assert(root_fine(before, q, v == 0));
    lemma_fine(before, q, v == 0);
    let (bv, bu) = (root_base(before, top, v), root_base(before, top, u));
    if v < u {
        lemma_flat_bounds_mono(groups(before, top), v + 1, u);
    } else {
        lemma_flat_bounds_mono(groups(before, top), u + 1, v);
    }
    assert forall|j: int| 0 <= j < tq.len() implies table(after, #[trigger] tq[j].leaf as int)[0].fence
        == table(before, tq[j].leaf as int)[0].fence by {
        assert(tq[j] == entry_in(before, q, j));
        assert(dirs(before, top)[bv + j] == tq[j].leaf);
        assert(bv + j != r);
    }
    lemma_listing_kept(after, before, tq, v == 0);
    lemma_fine(after, q, v == 0);
}

/// Flattening more sequences never gives fewer elements.
proof fn lemma_flat_bounds_mono<A>(seqs: Seq<Seq<A>>, a: int, b: int)
    requires
        0 <= a <= b <= seqs.len(),
    ensures
        flat_at(seqs, a) <= flat_at(seqs, b),
    decreases b - a,
{
    if a < b {
        lemma_flat_bounds_mono(seqs, a, b - 1);
        lemma_flat_bounds(seqs, b - 1);
    }
}

/// A hub [`branched`] is right, holds the same roots, leaves and edges, has the cut directory's
/// halves for tables, and grew by the new directory.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_branched<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int)
    requires
        branched(after, before, hub, path, m),
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_leaves(after, hub.0) == hub_leaves(before, hub.0),
        hub_edges(after, hub.0, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_fences(after, hub.0) == hub_fences(before, hub.0),
        tables(after, hub.0) == cut_tables(tables(before, hub.0), path_r(before, hub.0, path),
            (table(before, path.directory as int).len() / 2) as int),
        hub_grown(after, before, (hub.0, hub.0)),
{
    let (top, count, w) = hub;
    let p = path.root.unwrap().0 as int;
    let d = path.directory as int;
    let r = path_r(before, top, path);
    let pages = hub_pages(before, top);
    lemma_branch_kept(after, before, hub, path, m);
    lemma_branch_shape(after, before, hub, path, m);
    lemma_branch_roots(after, before, hub, path, m);
    reveal(branched);
    lemma_tables(before, top, count, w);
    lemma_pages(before, top, count, w);
    lemma_upper(before, top, count, w);
    lemma_fresh_apart(before, hub, m);
    let j = dir_at(before, top, r + 1);
    lemma_insert_distinct(pages, j, m);
    lemma_rebuilt(after, before, hub, top);
    let dr = dir_at(before, top, r);
    assert(pages[1 + path_u(path)] == p && pages[dr] == d);
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(pages, a as int)
        implies after.owned()[a] == before.owned()[a] by {
        if p <= a < p + PAGE {
            assert(in_pages(pages, a as int));
        }
        if d <= a < d + PAGE {
            assert(in_pages(pages, a as int));
        }
    }
    lemma_grown_in(after, before, (top, top), j, m);
}

/// The path `new` from `path` after its directory is [`branched`]: below the cut it keeps the
/// directory, from it on it moves to the new one, under the same root, which lists one more.
pub(super) open spec fn path_branched(path: Path, new: Path, m: int) -> bool {
    let x = path.root.unwrap();
    let h = path.leaves / 2;
    &&& new.upper == path.upper
    &&& path.leaf < h ==> new.root == Some((x.0, x.1, (x.2 + 1) as u32)) && new.directory == path.directory
        && new.leaves == h && new.leaf == path.leaf
    &&& path.leaf >= h ==> new.root == Some((x.0, (x.1 + 1) as u32, (x.2 + 1) as u32)) && new.directory == m as u64
        && new.leaves == path.leaves - h && new.leaf == path.leaf - h
}

/// A path [`path_branched`] names the same leaf of the hub [`branched`], in a directory with room.
#[verifier::rlimit(60)]
pub(super) proof fn lemma_branch_path<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), m: int, path: Path, new: Path)
    requires
        branched(after, before, hub, path, m),
        path_branched(path, new, m),
    ensures
        path_ok(after, hub.0, new),
        path_pos(after, hub.0, new) == path_pos(before, hub.0, path),
        new.leaves < path.leaves,
        entry_in(after, new.directory as int, new.leaf as int) == entry_in(before, path.directory as int, path.leaf as int),
{
    let (top, count, w) = hub;
    let u = path_u(path);
    let x = path.root.unwrap();
    let d = path.directory as int;
    let t = table(before, d);
    let h = (t.len() / 2) as int;
    let r = path_r(before, top, path);
    let gs = groups(before, top);
    let ts = tables(before, top);
    lemma_branched(after, before, hub, path, m);
    lemma_branch_shape(after, before, hub, path, m);
    lemma_branch_kept(after, before, hub, path, m);
    reveal(branched);
    lemma_tables(before, top, count, w);
    lemma_tables(after, top, count, w);
    lemma_root(before, top, count, w, u);
    lemma_directory(before, top, count, w, r);
    let gs2 = gs.update(u, gs[u].insert(x.1 + 1, m));
    assert(gs2.take(u) =~= gs.take(u));
    assert(root_base(after, top, u) == root_base(before, top, u));
    let r2 = path_r(after, top, new);
    assert(r2 == if path.leaf < h { r } else { r + 1 });
    let ts2 = cut_tables(ts, r, h);
    assert(ts2.take(r) =~= ts.take(r));
    lemma_flat(ts2, r, 0);
    assert(table(after, new.directory as int).len() == count_of(word_of(after, new.directory as int)));
    assert(table(after, p_of(path)).len() == count_of(word_of(after, p_of(path))));
    assert(path_ok(after, top, new));
    lemma_path(after, top, count, w, new);
    lemma_path(before, top, count, w, path);
}

/// The page of the root over `path`'s directory.
pub(super) open spec fn p_of(path: Path) -> int {
    path.root.unwrap().0 as int
}

/// After the directory of `path` is cut ([`cut_off`]), its root is the graph's and lists as many
/// as it did.
pub(super) proof fn lemma_cut_root<M: Memory>(cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int)
    requires
        cut_off(cut, before, hub, path, m),
        path.root is Some,
    ensures
        page_ok(cut, path.root.unwrap().0 as int),
        count_of(word_of(cut, path.root.unwrap().0 as int)) == path.root.unwrap().2,
{
    let (top, count, w) = hub;
    let u = path_u(path);
    let root = path.root.unwrap().0 as int;
    lemma_cut_off(cut, before, hub, path, m);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_root(before, top, count, w, u);
    let i = if level_of(word_of(before, top)) == 2 { 1 + u } else { 0 };
    assert(hub_pages(before, top)[i] == root);
    assert(hub_pages(before, top)[dir_at(before, top, path_r(before, top, path))] == path.directory);
    assert(hub_pages(before, top)[i] != path.directory);
    lemma_page_ok(before, top, count, w, i);
    lemma_kept_page(cut, before, root);
    lemma_directory_kept(cut, before, root);
}

/// The directory of `path` cut ([`cut_off`]) and its upper half listed after it in its root
/// (`after`) leave the hub [`branched`] under a level-2 top, or else [`regrouped`].
pub(super) proof fn lemma_half_listed<M: Memory>(after: &Store<M>, cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: int)
    requires
        cut_off(cut, before, hub, path, m),
        path.root is Some,
        path.root.unwrap().2 < DIRECTORY_MAX,
        only_page(after, cut, path.root.unwrap().0 as int),
        table(after, path.root.unwrap().0 as int) == table(cut, path.root.unwrap().0 as int).insert(
            path.root.unwrap().1 + 1, listing(m, word_of(cut, entry_spec(m, 0)))),
        level_of(word_of(after, path.root.unwrap().0 as int)) == 1,
    ensures
        level_of(word_of(before, hub.0)) == 2 ==> branched(after, before, hub, path, m),
        level_of(word_of(before, hub.0)) != 2 ==> regrouped(after, before, hub,
            (path_r(before, hub.0, path), (path.leaves / 2) as int), (hub.0, m)),
{
    if level_of(word_of(before, hub.0)) == 2 {
        lemma_branch_made(after, cut, before, hub, path, m);
    } else {
        lemma_tables(before, hub.0, hub.1, hub.2);
        lemma_root(before, hub.0, hub.1, hub.2, 0);
        lemma_cut_root(cut, before, hub, path, m);
        assert(table(cut, hub.0).len() == count_of(word_of(cut, hub.0)));
        assert(root_grown(after, cut, before, hub, path, m));
        lemma_root_grown(after, cut, before, hub, path, m);
    }
}

/// A hub [`branched`] or [`regrouped`], with the path to the leaf moved to match, is right, holds
/// the same leaves, edges and fences, and grew; the path leads to the same leaf.
pub(super) proof fn lemma_split_done<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (int, int), pages: (int, int), path: Path, new: Path)
    requires
        path_ok(before, hub.0, path),
        at.0 == path_r(before, hub.0, path),
        level_of(word_of(before, hub.0)) == 2 ==> branched(after, before, hub, path, pages.1)
            && path_branched(path, new, pages.1),
        level_of(word_of(before, hub.0)) != 2 ==> regrouped(after, before, hub, at, pages)
            && path_moved(after, path, new, at, pages),
    ensures
        ({
            let top = if level_of(word_of(before, hub.0)) == 2 { hub.0 } else { pages.0 };
            &&& hub_ok(after, top, hub.1, hub.2)
            &&& hub_leaves(after, top) == hub_leaves(before, hub.0)
            &&& hub_edges(after, top, hub.2) == hub_edges(before, hub.0, hub.2)
            &&& hub_fences(after, top) == hub_fences(before, hub.0)
            &&& hub_grown(after, before, (top, hub.0))
            &&& path_ok(after, top, new)
            &&& path_pos(after, top, new) == path_pos(before, hub.0, path)
            &&& new.leaves < path.leaves
            &&& entry_in(after, new.directory as int, new.leaf as int) == entry_in(before, path.directory as int, path.leaf as int)
        }),
{
    if level_of(word_of(before, hub.0)) == 2 {
        lemma_branched(after, before, hub, path, pages.1);
        lemma_branch_path(after, before, hub, pages.1, path, new);
    } else {
        lemma_regrouped(after, before, hub, at, pages);
        lemma_path_moved(after, before, hub, at, pages, path, new);
    }
}

} // verus!
