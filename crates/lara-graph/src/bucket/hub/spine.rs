//! Lemmas for a hub's spine, the pages above its leaves: a write that keeps every page above the
//! directories keeps the hub's roots and directories, and one that also keeps every directory but
//! one, whose first fence it keeps, keeps the roots right.

use super::model::*;
use super::shape::lemma_directory_kept;
use super::{Entry, Path};
use crate::bucket::hub::fence::{fence_of, fences_ascend};
use crate::bucket::search::word_of;
use crate::store::Store;
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use vstd::prelude::*;

verus! {

/// A write keeping every page of a right hub but those of directory `r` and leaf `i` keeps every
/// page above the directories, every other directory's, and every other leaf's.
pub(in crate::bucket) proof fn lemma_kept_but<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), r: int, i: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        0 <= r < tables(before, hub.0).len(),
        0 <= i < hub_leaves(before, hub.0).len(),
        forall|j: int| 0 <= j < hub_pages(before, hub.0).len() && hub_pages(before, hub.0)[j] != directory_of(before, hub.0, r)
            && hub_pages(before, hub.0)[j] != hub_leaves(before, hub.0)[i].leaf
            ==> page_kept(after, before, #[trigger] hub_pages(before, hub.0)[j], Set::empty()),
    ensures
        forall|h: int| 0 <= h < heads(before, hub.0).len()
            ==> page_kept(after, before, #[trigger] heads(before, hub.0)[h], Set::empty()),
        forall|k: int| 0 <= k < tables(before, hub.0).len() && k != r
            ==> page_kept(after, before, #[trigger] directory_of(before, hub.0, k), Set::empty()),
        forall|j: int| 0 <= j < hub_leaves(before, hub.0).len() && j != i
            ==> page_kept(after, before, #[trigger] hub_leaves(before, hub.0)[j].leaf as int, Set::empty()),
        dir_at(before, hub.0, r) != leaf_at(before, hub.0, i),
        hub_pages(before, hub.0)[dir_at(before, hub.0, r)] == directory_of(before, hub.0, r),
        hub_pages(before, hub.0)[leaf_at(before, hub.0, i)] == hub_leaves(before, hub.0)[i].leaf,
        directory_of(before, hub.0, r) != hub_leaves(before, hub.0)[i].leaf,
{
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    let (d, leaf) = (directory_of(before, top, r), hub_leaves(before, top)[i].leaf as int);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    let (di, li) = (dir_at(before, top, r), leaf_at(before, top, i));
    assert(pages[di] == d && pages[li] == leaf);
    assert forall|h: int| 0 <= h < heads(before, top).len() implies page_kept(after, before, #[trigger] heads(before, top)[h], Set::empty()) by {
        assert(pages[h] == heads(before, top)[h]);
        assert(h != di && h != li);
    }
    assert forall|k: int| 0 <= k < tables(before, top).len() && k != r
        implies page_kept(after, before, #[trigger] directory_of(before, top, k), Set::empty()) by {
        assert(pages[dir_at(before, top, k)] == directory_of(before, top, k));
        assert(dir_at(before, top, k) != di && dir_at(before, top, k) != li);
    }
    assert forall|j: int| 0 <= j < hub_leaves(before, top).len() && j != i
        implies page_kept(after, before, #[trigger] hub_leaves(before, top)[j].leaf as int, Set::empty()) by {
        assert(pages[leaf_at(before, top, j)] == hub_leaves(before, top)[j].leaf);
        assert(leaf_at(before, top, j) != di && leaf_at(before, top, j) != li);
    }
}

/// Every page of a right hub above its directories kept, and a lone directory still at level 0:
/// the hub's levels, roots and directories are as they were.
pub(in crate::bucket) proof fn lemma_heads_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int))
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        forall|h: int| 0 <= h < heads(before, hub.0).len()
            ==> page_kept(after, before, #[trigger] heads(before, hub.0)[h], Set::empty()),
        level_of(word_of(before, hub.0)) == 0 ==> level_of(word_of(after, hub.0)) == 0,
    ensures
        ({
            let top = hub.0;
            let level = level_of(word_of(before, top));
            &&& level_of(word_of(after, top)) == level
            &&& level >= 1 ==> word_of(after, top) == word_of(before, top) && table(after, top) == table(before, top)
            &&& heads(after, top) == heads(before, top)
            &&& roots(after, top) == roots(before, top)
            &&& groups(after, top) == groups(before, top)
            &&& dirs(after, top) == dirs(before, top)
            &&& forall|u: int| 0 <= u < roots(before, top).len() ==> {
                &&& table(after, #[trigger] roots(before, top)[u]) == table(before, roots(before, top)[u])
                &&& word_of(after, roots(before, top)[u]) == word_of(before, roots(before, top)[u])
                &&& directory_ok(after, roots(before, top)[u])
            }
        }),
{
    let (top, count, w) = hub;
    let level = level_of(word_of(before, top));
    lemma_tables(before, top, count, w);
    lemma_pages(before, top, count, w);
    if level >= 1 {
        assert(heads(before, top)[0] == top);
        lemma_directory_kept(after, before, top);
        let rs = roots(before, top);
        assert forall|u: int| 0 <= u < rs.len() implies {
            &&& table(after, #[trigger] rs[u]) == table(before, rs[u])
            &&& word_of(after, rs[u]) == word_of(before, rs[u])
            &&& directory_ok(after, rs[u])
        } by {
            lemma_root(before, top, count, w, u);
            if level == 2 {
                assert(heads(before, top)[1 + u] == rs[u]);
            }
            lemma_directory_kept(after, before, rs[u]);
        }
        assert(roots(after, top) =~= rs);
        assert(groups(after, top) =~= groups(before, top));
        assert(dirs(after, top) =~= dirs(before, top));
        assert(heads(after, top) =~= heads(before, top));
    } else {
        assert(roots(after, top) =~= roots(before, top));
        assert(heads(after, top) =~= heads(before, top));
        assert(groups(after, top) =~= groups(before, top));
    }
}

/// A right hub with every page above its directories kept, and every directory but directory `r`,
/// which now lists `t` at level 0: its directories are as they were, its tables `t` in place of
/// directory `r`'s, and its roots stay right if directory `r` is right and keeps its first fence
/// (or is the first).
#[verifier::rlimit(40)]
pub(in crate::bucket) proof fn lemma_spine<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), r: int, t: Seq<Entry>)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        0 <= r < tables(before, hub.0).len(),
        table(after, directory_of(before, hub.0, r)) == t,
        level_of(word_of(after, directory_of(before, hub.0, r))) == 0,
        forall|h: int| 0 <= h < heads(before, hub.0).len()
            ==> page_kept(after, before, #[trigger] heads(before, hub.0)[h], Set::empty()),
        forall|k: int| 0 <= k < tables(before, hub.0).len() && k != r
            ==> page_kept(after, before, #[trigger] directory_of(before, hub.0, k), Set::empty()),
    ensures
        ({
            let top = hub.0;
            let ts = tables(before, top);
            let level = level_of(word_of(before, top));
            &&& level_of(word_of(after, top)) == level
            &&& level >= 1 ==> word_of(after, top) == word_of(before, top) && table(after, top) == table(before, top)
            &&& heads(after, top) == heads(before, top)
            &&& roots(after, top) == roots(before, top)
            &&& groups(after, top) == groups(before, top)
            &&& dirs(after, top) == dirs(before, top)
            &&& tables(after, top) == ts.update(r, t)
            &&& forall|u: int| 0 <= u < roots(before, top).len() ==> {
                &&& table(after, #[trigger] roots(before, top)[u]) == table(before, roots(before, top)[u])
                &&& word_of(after, roots(before, top)[u]) == word_of(before, roots(before, top)[u])
            }
            &&& forall|k: int| 0 <= k < ts.len() ==> #[trigger] directory_of(after, top, k) == directory_of(before, top, k)
            &&& forall|k: int| 0 <= k < ts.len() && k != r ==> {
                &&& directory_ok(after, #[trigger] directory_of(before, top, k))
                &&& word_of(after, directory_of(before, top, k)) == word_of(before, directory_of(before, top, k))
            }
            &&& directory_ok(after, directory_of(before, top, r)) && t.len() >= 1
                && (r > 0 ==> t.len() >= 1 && t[0].fence == ts[r][0].fence)
                ==> root_ok(after, top) && directory_ok(after, top)
        }),
{
    let (top, count, w) = hub;
    let ts = tables(before, top);
    let level = level_of(word_of(before, top));
    let ds = dirs(before, top);
    lemma_tables(before, top, count, w);
    if level == 0 {
        assert(ds[0] == top);
    }
    lemma_heads_kept(after, before, hub);
    assert forall|k: int| 0 <= k < ts.len() && k != r implies {
        &&& directory_ok(after, #[trigger] directory_of(before, top, k))
        &&& word_of(after, directory_of(before, top, k)) == word_of(before, directory_of(before, top, k))
        &&& table(after, directory_of(before, top, k)) == table(before, directory_of(before, top, k))
    } by {
        lemma_directory(before, top, count, w, k);
        lemma_directory_kept(after, before, directory_of(before, top, k));
    }
    assert forall|k: int| 0 <= k < ts.len() implies #[trigger] tables(after, top)[k] == ts.update(r, t)[k] by {
        if k != r {
            assert(table(after, directory_of(before, top, k)) == table(before, directory_of(before, top, k)));
        }
    }
    assert(tables(after, top) =~= ts.update(r, t));
    if directory_ok(after, directory_of(before, top, r)) && t.len() >= 1 && (r > 0 ==> t[0].fence == ts[r][0].fence) {
        assert(spine_kept(after, before, hub, r, t));
        lemma_spine_ok(after, before, hub, r, t);
    }
}

/// What [`lemma_spine`] asks: every page of a right hub above its directories kept, and every
/// directory but directory `r`, which now lists `t` at level 0.
pub(in crate::bucket) open spec fn spine_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), r: int, t: Seq<Entry>) -> bool {
    &&& hub_ok(before, hub.0, hub.1, hub.2)
    &&& 0 <= r < tables(before, hub.0).len()
    &&& table(after, directory_of(before, hub.0, r)) == t
    &&& level_of(word_of(after, directory_of(before, hub.0, r))) == 0
    &&& forall|h: int| 0 <= h < heads(before, hub.0).len()
        ==> page_kept(after, before, #[trigger] heads(before, hub.0)[h], Set::empty())
    &&& forall|k: int| 0 <= k < tables(before, hub.0).len() && k != r
        ==> page_kept(after, before, #[trigger] directory_of(before, hub.0, k), Set::empty())
}

/// The first fence of every directory of a hub kept as [`spine_kept`] has it, but directory `r`'s
/// when it is the first, is as it was, and every directory is right.
proof fn lemma_dirs_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), r: int, t: Seq<Entry>)
    requires
        spine_kept(after, before, hub, r, t),
        directory_ok(after, directory_of(before, hub.0, r)),
        t.len() >= 1,
        r > 0 ==> t[0].fence == tables(before, hub.0)[r][0].fence,
    ensures
        forall|k: int| 0 <= k < dirs(before, hub.0).len() ==> {
            &&& directory_ok(after, #[trigger] dirs(before, hub.0)[k])
            &&& level_of(word_of(after, dirs(before, hub.0)[k])) == 0
            &&& k > 0 ==> table(after, dirs(before, hub.0)[k])[0].fence == table(before, dirs(before, hub.0)[k])[0].fence
        },
{
    let (top, count, w) = hub;
    let ts = tables(before, top);
    let ds = dirs(before, top);
    lemma_tables(before, top, count, w);
    assert forall|k: int| 0 <= k < ds.len() implies {
        &&& directory_ok(after, #[trigger] ds[k])
        &&& level_of(word_of(after, ds[k])) == 0
        &&& k > 0 ==> table(after, ds[k])[0].fence == table(before, ds[k])[0].fence
    } by {
        lemma_directory(before, top, count, w, k);
        if k != r {
            assert(page_kept(after, before, directory_of(before, top, k), Set::empty()));
            lemma_directory_kept(after, before, ds[k]);
        } else {
            assert(ts[r] == table(before, ds[r]));
        }
    }
}

/// Root `u` of a hub kept as [`spine_kept`] has it, with directory `r` right and its first fence
/// kept (or the first), is right.
#[verifier::rlimit(40)]
proof fn lemma_root_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), r: int, t: Seq<Entry>, u: int)
    requires
        spine_kept(after, before, hub, r, t),
        directory_ok(after, directory_of(before, hub.0, r)),
        t.len() >= 1,
        r > 0 ==> t[0].fence == tables(before, hub.0)[r][0].fence,
        0 <= u < roots(before, hub.0).len(),
    ensures
        root_fine(after, roots(before, hub.0)[u], u == 0),
        table(after, roots(before, hub.0)[u]) == table(before, roots(before, hub.0)[u]),
        directory_ok(after, roots(before, hub.0)[u]),
        level_of(word_of(after, roots(before, hub.0)[u])) == 1,
{
    reveal(root_ok);
    let (top, count, w) = hub;
    let ds = dirs(before, top);
    let level = level_of(word_of(before, top));
    let p = roots(before, top)[u];
    let b = root_base(before, top, u);
    lemma_tables(before, top, count, w);
    lemma_pages(before, top, count, w);
    lemma_root(before, top, count, w, u);
    lemma_dirs_kept(after, before, hub, r, t);
    if level == 2 {
        assert(heads(before, top)[1 + u] == p);
        assert(table(before, top)[u].leaf == p);
    } else {
        assert(heads(before, top)[0] == p);
    }
    lemma_directory_kept(after, before, p);
    assert(root_fine(before, p, u == 0));
    if u > 0 {
        lemma_root(before, top, count, w, u - 1);
        lemma_directory(before, top, count, w, root_base(before, top, u - 1));
    }
    let n = count_of(word_of(after, p));
    assert forall|j: int| 0 <= j < n && (j > 0 || !(u == 0))
        implies #[trigger] table(after, p)[j].fence == table(after, table(after, p)[j].leaf as int)[0].fence by {
        assert(table(before, p)[j] == entry_in(before, p, j));
        assert(table(before, p)[j].fence == table(before, table(before, p)[j].leaf as int)[0].fence);
        assert(ds[b + j] == table(before, p)[j].leaf);
    }
    assert(fences_ascend(after, p, n as int)) by {
        assert forall|a: int, c: int| 0 <= a <= c < n implies
            #[trigger] fence_of(after, p, a) <= #[trigger] fence_of(after, p, c) by {
            assert(fence_of(before, p, a) <= fence_of(before, p, c));
        }
    }
}

/// The roots of a hub kept as [`spine_kept`] has it, with directory `r` right and its first
/// fence kept (or the first), are right.
#[verifier::rlimit(40)]
proof fn lemma_spine_ok<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), r: int, t: Seq<Entry>)
    requires
        spine_kept(after, before, hub, r, t),
        directory_ok(after, directory_of(before, hub.0, r)),
        t.len() >= 1,
        r > 0 ==> t[0].fence == tables(before, hub.0)[r][0].fence,
    ensures
        root_ok(after, hub.0),
        directory_ok(after, hub.0),
{
    reveal(root_ok);
    let (top, count, w) = hub;
    let level = level_of(word_of(before, top));
    let ds = dirs(before, top);
    lemma_tables(before, top, count, w);
    lemma_heads_kept(after, before, hub);
    lemma_dirs_kept(after, before, hub, r, t);
    if level == 0 {
        assert(ds[0] == top);
    }
    assert forall|k: int| 0 <= k < dirs(after, top).len() implies {
        &&& directory_ok(after, #[trigger] dirs(after, top)[k])
        &&& level_of(word_of(after, dirs(after, top)[k])) == 0
    } by {
        assert(dirs(after, top)[k] == ds[k]);
    }
    if level >= 1 {
        let rs = roots(before, top);
        assert forall|u: int| 0 <= u < rs.len() implies root_fine(after, #[trigger] rs[u], u == 0) by {
            lemma_root_kept(after, before, hub, r, t, u);
        }
        if level == 2 {
            lemma_upper(before, top, count, w);
            assert(heads(before, top)[0] == top);
            lemma_directory_kept(after, before, top);
            assert forall|u: int| 0 <= u < count_of(word_of(after, top)) implies {
                let p = #[trigger] table(after, top)[u].leaf as int;
                &&& directory_ok(after, p)
                &&& level_of(word_of(after, p)) == 1
                &&& root_fine(after, p, u == 0)
                &&& u > 0 ==> table(after, top)[u].fence == table(after, p)[0].fence
            } by {
                assert(table(before, top)[u].leaf == rs[u]);
                lemma_root_kept(after, before, hub, r, t, u);
            }
            assert(fences_ascend(after, top, count_of(word_of(after, top)) as int)) by {
                assert forall|a: int, c: int| 0 <= a <= c < count_of(word_of(after, top)) implies
                    #[trigger] fence_of(after, top, a) <= #[trigger] fence_of(after, top, c) by {
                    assert(fence_of(before, top, a) <= fence_of(before, top, c));
                }
            }
        } else {
            assert(rs[0] == top);
            lemma_root_kept(after, before, hub, r, t, 0);
        }
    }
}

/// A right hub whose every page is kept is the same hub, still right.
pub(in crate::bucket) proof fn lemma_hub_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int))
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        forall|i: int| 0 <= i < hub_pages(before, hub.0).len()
            ==> page_kept(after, before, #[trigger] hub_pages(before, hub.0)[i], Set::empty()),
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_leaves(after, hub.0) == hub_leaves(before, hub.0),
        hub_pages(after, hub.0) == hub_pages(before, hub.0),
        hub_edges(after, hub.0, hub.2) == hub_edges(before, hub.0, hub.2),
        tables(after, hub.0) == tables(before, hub.0),
        forall|i: int| 0 <= i < hub_leaves(before, hub.0).len()
            ==> #[trigger] leaf_edges(after, hub_leaves(before, hub.0)[i], hub.2) == leaf_edges(before, hub_leaves(before, hub.0)[i], hub.2),
        word_of(after, hub.0) == word_of(before, hub.0),
        heads(after, hub.0) == heads(before, hub.0),
        roots(after, hub.0) == roots(before, hub.0),
        groups(after, hub.0) == groups(before, hub.0),
        dirs(after, hub.0) == dirs(before, hub.0),
        forall|u: int| 0 <= u < roots(before, hub.0).len()
            ==> word_of(after, #[trigger] roots(before, hub.0)[u]) == word_of(before, roots(before, hub.0)[u]),
{
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    let ts = tables(before, top);
    let leaves = hub_leaves(before, top);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    assert forall|h: int| 0 <= h < heads(before, top).len() implies page_kept(after, before, #[trigger] heads(before, top)[h], Set::empty()) by {
        assert(pages[h] == heads(before, top)[h]);
    }
    assert forall|k: int| 0 <= k < ts.len() && k != 0 implies page_kept(after, before, #[trigger] directory_of(before, top, k), Set::empty()) by {
        assert(pages[dir_at(before, top, k)] == directory_of(before, top, k));
    }
    let d0 = directory_of(before, top, 0);
    assert(pages[dir_at(before, top, 0)] == d0);
    lemma_directory(before, top, count, w, 0);
    lemma_directory_kept(after, before, d0);
    lemma_spine(after, before, hub, 0, ts[0]);
    assert(ts.update(0, ts[0]) =~= ts);
    if level_of(word_of(before, top)) == 0 {
        assert(d0 == top);
    }
    assert forall|u: int| 0 <= u < roots(before, top).len()
        implies word_of(after, #[trigger] roots(before, top)[u]) == word_of(before, roots(before, top)[u]) by {
        assert(table(after, roots(before, top)[u]) == table(before, roots(before, top)[u]));
    }
    assert(hub_leaves(after, top) == leaves);
    assert forall|i: int| 0 <= i < leaves.len() implies {
        &&& #[trigger] leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w)
        &&& leaf_ok(after, leaves[i], w)
    } by {
        assert(pages[leaf_at(before, top, i)] == leaves[i].leaf);
        assert(leaf_ok(before, leaves[i], w));
        lemma_leaf_kept(after, before, leaves[i], w);
    }
    assert forall|i: int| 0 <= i < leaves.len() implies leaf_ok(after, #[trigger] hub_leaves(after, top)[i], w) by {
        assert(leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w));
    }
    assert(hub_pages(after, top) =~= pages);
    assert(leaves.map_values(|e: Entry| leaf_edges(after, e, w)) =~= leaves.map_values(|e: Entry| leaf_edges(before, e, w)));
    assert(hub_targets(after, top, w) =~= hub_targets(before, top, w));
    assert(hub_fences(after, top) =~= hub_fences(before, top));
}

/// A path stays right when the hub's top, roots, directories and the directory's header are
/// as they were.
pub(super) proof fn lemma_path_kept<M: Memory>(after: &Store<M>, before: &Store<M>, top: int, path: Path)
    requires
        path_ok(before, top, path),
        word_of(after, top) == word_of(before, top),
        roots(after, top) == roots(before, top),
        groups(after, top) == groups(before, top),
        dirs(after, top) == dirs(before, top),
        forall|u: int| 0 <= u < roots(before, top).len()
            ==> word_of(after, #[trigger] roots(before, top)[u]) == word_of(before, roots(before, top)[u]),
        word_of(after, path.directory as int) == word_of(before, path.directory as int),
    ensures
        path_ok(after, top, path),
        path_r(after, top, path) == path_r(before, top, path),
{
    assert(tables(after, top).len() == tables(before, top).len());
    if path.root is Some {
        assert(word_of(after, roots(before, top)[path_u(path)]) == word_of(before, roots(before, top)[path_u(path)]));
    }
}

} // verus!
