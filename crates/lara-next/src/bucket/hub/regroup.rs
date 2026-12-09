//! Lemmas for splitting a full hub directory: its upper half moved to a new directory listed
//! after it in a root, made for the two when there was none. The hub keeps its leaves, edges and
//! fences, and grows by the new pages.

use super::model::*;
use super::shape::*;
use super::{Entry, Path};
use crate::bucket::fence::{fence_of, fenced, fences_ascend};
use crate::bucket::search::word_of;
use crate::bucket::{DIRECTORY_HEADER, DIRECTORY_MAX, ENTRY};
use crate::store::le::{lemma_u32, u32_bytes};
use crate::store::{PAGE, Store, bytes_of, lemma_inside, lemma_outside, placed_map};
use vstd::prelude::*;

verus! {

/// Two aligned pages that are not the same lie apart.
pub(in crate::bucket) proof fn lemma_pages_apart(p: int, q: int)
    requires
        p % PAGE as int == 0,
        q % PAGE as int == 0,
        p != q,
    ensures
        p + PAGE <= q || q + PAGE <= p,
{
    assert(p + 4096 <= q || q + 4096 <= p) by (nonlinear_arith)
        requires p % 4096 == 0, q % 4096 == 0, p != q;
}

/// The upper entries, from `h` on, of the `n` of the directory at `d` copied to the start of the
/// page at `m` (`maps.0`), its header written (`maps.1`), then `d`'s header cut to `h` (`after`):
/// the two list the halves, and only their pages changed.
pub(in crate::bucket) proof fn lemma_directory_cut<M>(after: &Store<M>, before: &Store<M>, pages: (int, int), n: int, maps: (Map<nat, u8>, Map<nat, u8>))
    requires
        page_ok(before, pages.0),
        page_ok(before, pages.1),
        pages.0 != pages.1,
        count_of(word_of(before, pages.0)) == n,
        2 <= n <= DIRECTORY_MAX,
        maps.0 == placed_map(before.owned(), entry_spec(pages.1, 0),
            bytes_of(before.owned(), entry_spec(pages.0, n / 2) as nat, (ENTRY * (n - n / 2)) as nat)),
        maps.1 == placed_map(maps.0, pages.1, u32_bytes(header_word((n - n / 2) as u32, 0))),
        after.owned() == placed_map(maps.1, pages.0, u32_bytes(header_word((n / 2) as u32, 0))),
    ensures
        table(after, pages.0) == table(before, pages.0).take(n / 2),
        table(after, pages.1) == table(before, pages.0).skip(n / 2),
        level_of(word_of(after, pages.0)) == 0,
        level_of(word_of(after, pages.1)) == 0,
        after.owned().dom() == before.owned().dom(),
        forall|a: nat| #[trigger] before.owned().contains_key(a) && !(pages.0 <= a < pages.0 + PAGE)
            && !(pages.1 <= a < pages.1 + PAGE) ==> after.owned()[a] == before.owned()[a],
{
    let (d, m) = pages;
    let h = n / 2;
    let (m0, m1, m2) = (before.owned(), maps.0, maps.1);
    let data = bytes_of(m0, entry_spec(d, h) as nat, (ENTRY * (n - h)) as nat);
    lemma_pages_apart(d, m);
    lemma_u32();
    let (wd, wm) = (header_word(h as u32, 0), header_word((n - h) as u32, 0));
    assert(u32_bytes(wd).len() == 4 && u32_bytes(wm).len() == 4);
    lemma_header_word(h as u32, 0);
    lemma_header_word((n - h) as u32, 0);
    lemma_entry_place(d, n - 1);
    lemma_entry_place(m, n - h - 1);
    lemma_header_written(after, m2, d, wd);
    lemma_outside(m2, d, u32_bytes(wd), m, 4);
    assert(word_of(after, m) == wm) by {
        lemma_inside(m1, m, u32_bytes(wm), 0, 4);
        assert(u32_bytes(wm).subrange(0, 4) =~= u32_bytes(wm));
    }
    assert forall|i: int| 0 <= i < h implies #[trigger] entry_in(after, d, i) == table(before, d).take(h)[i] by {
        let x = entry_spec(d, i);
        lemma_entry_place(d, i);
        lemma_outside(m2, d, u32_bytes(wd), x, ENTRY as int);
        lemma_outside(m1, m, u32_bytes(wm), x, ENTRY as int);
        lemma_outside(m0, entry_spec(m, 0), data, x, ENTRY as int);
    }
    assert(table(after, d) =~= table(before, d).take(h));
    assert forall|j: int| 0 <= j < n - h implies #[trigger] entry_in(after, m, j) == table(before, d).skip(h)[j] by {
        let x = entry_spec(m, j);
        lemma_entry_place(m, j);
        lemma_outside(m2, d, u32_bytes(wd), x, ENTRY as int);
        lemma_outside(m1, m, u32_bytes(wm), x, ENTRY as int);
        lemma_inside(m0, entry_spec(m, 0), data, ENTRY * j, ENTRY as int);
        assert(data.subrange(ENTRY * j, ENTRY * j + ENTRY) =~= bytes_of(m0, entry_spec(d, h + j) as nat, ENTRY as nat));
    }
    assert(table(after, m) =~= table(before, d).skip(h));
    assert(after.owned().dom() =~= m0.dom());
    assert forall|a: nat| #[trigger] m0.contains_key(a) && !(d <= a < d + PAGE) && !(m <= a < m + PAGE)
        implies after.owned()[a] == m0[a] by {
        assert(m2[a] == m1[a] && m1[a] == m0[a]);
    }
}

/// The directories of the hub under `top`, in order.
pub(in crate::bucket) open spec fn dirs_of<M>(store: &Store<M>, top: int) -> Seq<int> {
    Seq::new(tables(store, top).len(), |k: int| directory_of(store, top, k))
}

/// The directories of a hub after its directory `r` is cut at `h`.
pub(in crate::bucket) open spec fn cut_tables(ts: Seq<Seq<Entry>>, r: int, h: int) -> Seq<Seq<Entry>> {
    ts.update(r, ts[r].take(h)).insert(r + 1, ts[r].skip(h))
}

/// The pages of a hub [`regrouped`]: the root, the directories with the new one after directory
/// `r`, then the leaves.
pub(in crate::bucket) open spec fn regrouped_pages<M>(before: &Store<M>, top: int, r: int, pages: (int, int)) -> Seq<int> {
    seq![pages.0] + dirs_of(before, top).insert(r + 1, pages.1) + hub_leaves(before, top).map_values(|e: Entry| e.leaf as int)
}

/// What [`lemma_regrouped`] asks: directory `at.0` of the hub cut at `at.1`, its upper part moved
/// to the page at `pages.1`, listed after it in a root at `pages.0` whose first fence is 0 and
/// whose others are their directories' first, every leaf page kept, and the pages apart. The
/// root's fences ascend as the leaves' do.
#[verifier::opaque]
pub(super) open spec fn regrouped<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (int, int), pages: (int, int)) -> bool {
    let top = hub.0;
    let ts = tables(before, top);
    let (r, h) = (at.0, at.1);
    let ts2 = cut_tables(ts, r, h);
    let dirs2 = dirs_of(before, top).insert(r + 1, pages.1);
    let root = table(after, pages.0);
    let leaves = hub_leaves(before, top);
    &&& hub_ok(before, top, hub.1, hub.2)
    &&& 0 <= r < ts.len()
    &&& 0 < h < ts[r].len()
    &&& level_of(word_of(after, pages.0)) == 1
    &&& page_ok(after, pages.0)
    &&& count_of(word_of(after, pages.0)) == ts.len() + 1 <= DIRECTORY_MAX
    &&& forall|k: int| 0 <= k < ts2.len() ==> {
        &&& #[trigger] root[k].leaf == dirs2[k]
        &&& table(after, dirs2[k]) == ts2[k]
        &&& level_of(word_of(after, dirs2[k])) == 0
        &&& page_ok(after, dirs2[k])
    }
    &&& root[0].fence == 0
    &&& forall|k: int| 0 < k < ts2.len() ==> #[trigger] root[k].fence == ts2[k][0].fence
    &&& forall|i: int| 0 <= i < leaves.len() ==> page_kept(after, before, #[trigger] leaves[i].leaf as int, Set::empty())
    &&& forall|i: int, j: int| 0 <= i < j < regrouped_pages(before, hub.0, r, pages).len()
        ==> #[trigger] regrouped_pages(before, hub.0, r, pages)[i] != #[trigger] regrouped_pages(before, hub.0, r, pages)[j]
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, top), a as int)
        ==> after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        ==> (pages.0 <= a < pages.0 + PAGE || pages.1 <= a < pages.1 + PAGE)
    &&& level_of(word_of(before, top)) == 1 ==> pages.0 == top
    &&& level_of(word_of(before, top)) == 0 ==> fresh_off(before, pages.0)
    &&& fresh_off(before, pages.1)
}

/// The shape of a hub [`regrouped`] under a root: its directories are the cut ones, so its leaves
/// and pages are as they were, with the new pages among the pages.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_regrouped_shape<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (int, int), pages: (int, int))
    requires
        regrouped(after, before, hub, at, pages),
    ensures
        tables(after, pages.0) == cut_tables(tables(before, hub.0), at.0, at.1),
        hub_leaves(after, pages.0) == hub_leaves(before, hub.0),
        hub_pages(after, pages.0) == regrouped_pages(before, hub.0, at.0, pages),
        forall|k: int| 0 <= k < tables(before, hub.0).len() + 1 ==> #[trigger] directory_of(after, pages.0, k)
            == dirs_of(before, hub.0).insert(at.0 + 1, pages.1)[k],
{
    reveal(regrouped);    let (top, count, w) = hub;
    let ts = tables(before, top);
    let (r, h) = at;
    let ts2 = cut_tables(ts, r, h);
    let dirs2 = dirs_of(before, top).insert(r + 1, pages.1);
    let root = table(after, pages.0);
    lemma_tables(before, top, count, w);
    assert(root.len() == ts2.len());
    assert forall|k: int| 0 <= k < ts2.len() implies #[trigger] tables(after, pages.0)[k] == ts2[k] by {
        assert(root[k].leaf == dirs2[k]);
    }
    assert(tables(after, pages.0) =~= ts2);
    lemma_flat_cut(ts, r, h);
    assert(hub_leaves(after, pages.0) == hub_leaves(before, top));
    let below = root.map_values(|e: Entry| e.leaf as int);
    assert forall|k: int| 0 <= k < ts2.len() implies #[trigger] below[k] == dirs2[k] by {
        assert(root[k].leaf == dirs2[k]);
    }
    assert(below =~= dirs2);
    assert forall|k: int| 0 <= k < ts.len() + 1 implies #[trigger] directory_of(after, pages.0, k) == dirs2[k] by {
        assert(root[k].leaf == dirs2[k]);
    }
}

/// The root of a hub [`regrouped`] is right.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_regrouped_root<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (int, int), pages: (int, int))
    requires
        regrouped(after, before, hub, at, pages),
    ensures
        root_ok(after, pages.0),
        directory_ok(after, pages.0),
{
    reveal(regrouped);    reveal(root_ok);
    let (top, count, w) = hub;
    let ts = tables(before, top);
    let (r, h) = at;
    let ts2 = cut_tables(ts, r, h);
    let dirs2 = dirs_of(before, top).insert(r + 1, pages.1);
    let root = table(after, pages.0);
    let t = pages.0;
    lemma_tables(before, top, count, w);
    assert forall|k: int| 0 <= k < count_of(word_of(after, t)) implies {
        let d = #[trigger] table(after, t)[k].leaf as int;
        &&& directory_ok(after, d)
        &&& level_of(word_of(after, d)) == 0
        &&& k > 0 ==> table(after, t)[k].fence == table(after, d)[0].fence
    } by {
        assert(root[k].leaf == dirs2[k]);
        let d = dirs2[k];
        assert(table(after, d) == ts2[k]);
        if k < r {
            lemma_directory(before, top, count, w, k);
        } else if k > r + 1 {
            lemma_directory(before, top, count, w, k - 1);
        } else {
            lemma_directory(before, top, count, w, r);
        }
        assert(table(after, d).len() == count_of(word_of(after, d)));
    }
    lemma_cut_ascends(before, hub, at);
    assert forall|a: int, b: int| 0 <= a <= b < count_of(word_of(after, t)) implies
        #[trigger] fence_of(after, t, a) <= #[trigger] fence_of(after, t, b) by {
        lemma_entry_place(t, a);
        lemma_entry_place(t, b);
        lemma_fence(after, t, a);
        lemma_fence(after, t, b);
        assert(root[a] == entry_in(after, t, a) && root[b] == entry_in(after, t, b));
        if a > 0 {
            assert(ts2[a][0].fence <= ts2[b][0].fence);
        }
        assert(root[a].fence <= root[b].fence);
    }
}

/// The first fences of the directories of a right hub cut at `at` ascend.
pub(super) proof fn lemma_cut_ascends<M>(before: &Store<M>, hub: (int, int, int), at: (int, int))
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        0 <= at.0 < tables(before, hub.0).len(),
        0 < at.1 < tables(before, hub.0)[at.0].len(),
    ensures
        forall|k: int| 0 <= k < cut_tables(tables(before, hub.0), at.0, at.1).len()
            ==> #[trigger] cut_tables(tables(before, hub.0), at.0, at.1)[k].len() >= 1,
        forall|a: int, b: int| 0 <= a <= b < cut_tables(tables(before, hub.0), at.0, at.1).len()
            ==> #[trigger] cut_tables(tables(before, hub.0), at.0, at.1)[a][0].fence
            <= #[trigger] cut_tables(tables(before, hub.0), at.0, at.1)[b][0].fence,
{
    let (top, count, w) = hub;
    let ts = tables(before, top);
    let ts2 = cut_tables(ts, at.0, at.1);
    let leaves = hub_leaves(before, top);
    assert forall|k: int| 0 <= k < ts2.len() implies #[trigger] ts2[k].len() >= 1 by {
        if k < at.0 {
            lemma_directory(before, top, count, w, k);
        } else if k > at.0 + 1 {
            lemma_directory(before, top, count, w, k - 1);
        }
    }
    lemma_flat_cut(ts, at.0, at.1);
    assert forall|a: int, b: int| 0 <= a <= b < ts2.len() implies #[trigger] ts2[a][0].fence <= #[trigger] ts2[b][0].fence by {
        lemma_flat(ts2, a, 0);
        lemma_flat(ts2, b, 0);
        if a < b {
            lemma_flat_mono(ts2, a, b);
        }
        let (i, j) = (flat_at(ts2, a), flat_at(ts2, b));
        assert(hub_fences(before, top)[i] <= hub_fences(before, top)[j]);
    }
}

/// The leaves of a hub [`regrouped`] are its leaves before, with the same edges, and right.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_regrouped_leaves<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (int, int), pages: (int, int))
    requires
        regrouped(after, before, hub, at, pages),
    ensures
        forall|i: int| 0 <= i < hub_leaves(after, pages.0).len() ==> leaf_ok(after, #[trigger] hub_leaves(after, pages.0)[i], hub.2),
        hub_edges(after, pages.0, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_targets(after, pages.0, hub.2) == hub_targets(before, hub.0, hub.2),
        hub_fences(after, pages.0) == hub_fences(before, hub.0),
{
    reveal(regrouped);    let (top, count, w) = hub;
    let leaves = hub_leaves(before, top);
    lemma_regrouped_shape(after, before, hub, at, pages);
    assert forall|i: int| 0 <= i < leaves.len() implies {
        &&& #[trigger] leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w)
        &&& leaf_ok(after, leaves[i], w)
    } by {
        assert(leaf_ok(before, leaves[i], w));
        lemma_leaf_kept(after, before, leaves[i], w);
    }
    assert forall|i: int| 0 <= i < hub_leaves(after, pages.0).len() implies leaf_ok(after, #[trigger] hub_leaves(after, pages.0)[i], w) by {
        assert(hub_leaves(after, pages.0)[i] == leaves[i]);
        assert(leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w));
    }
    assert(hub_leaves(after, pages.0).map_values(|e: Entry| leaf_edges(after, e, w))
        =~= leaves.map_values(|e: Entry| leaf_edges(before, e, w)));
    assert(hub_targets(after, pages.0, w) =~= hub_targets(before, top, w));
    assert(hub_fences(after, pages.0) =~= hub_fences(before, top));
}

/// A hub [`regrouped`] is right, holds the same edges, leaves and fences, and grew by its new
/// pages.
pub(super) proof fn lemma_regrouped<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (int, int), pages: (int, int))
    requires
        regrouped(after, before, hub, at, pages),
    ensures
        hub_ok(after, pages.0, hub.1, hub.2),
        hub_leaves(after, pages.0) == hub_leaves(before, hub.0),
        hub_edges(after, pages.0, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_fences(after, pages.0) == hub_fences(before, hub.0),
        hub_grown(after, before, (pages.0, hub.0)),
        tables(after, pages.0) == cut_tables(tables(before, hub.0), at.0, at.1),
        forall|k: int| 0 <= k < tables(before, hub.0).len() + 1 ==> #[trigger] directory_of(after, pages.0, k)
            == dirs_of(before, hub.0).insert(at.0 + 1, pages.1)[k],
{
    reveal(hub_grown);    reveal(regrouped);    let (top, count, w) = hub;
    let (r, h) = at;
    lemma_regrouped_shape(after, before, hub, at, pages);
    lemma_regrouped_root(after, before, hub, at, pages);
    lemma_regrouped_leaves(after, before, hub, at, pages);
    lemma_tables(before, top, count, w);
    lemma_pages(before, top, count, w);
    let (p0, p2) = (hub_pages(before, top), hub_pages(after, pages.0));
    let dirs = dirs_of(before, top);
    let dirs2 = dirs.insert(r + 1, pages.1);
    let n = tables(before, top).len() as int;
    assert(p2[0] == pages.0 && p2[1 + r + 1] == pages.1);
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies in_pages(p2, a as int) by {
        if pages.0 <= a < pages.0 + PAGE {
            assert(p2[0] <= a < p2[0] + PAGE);
        } else {
            assert(p2[1 + r + 1] <= a < p2[1 + r + 1] + PAGE);
        }
    }
    assert forall|i: int| 0 <= i < p2.len() implies p0.contains(#[trigger] p2[i]) || fresh_off(before, p2[i]) by {
        let below = if level_of(word_of(before, top)) == 0 { 0 } else { n };
        if i == 0 {
            if level_of(word_of(before, top)) == 1 {
                assert(p0[0] == p2[0]);
            }
        } else if i < 1 + n + 1 {
            let j = i - 1;
            if j != r + 1 {
                let k = if j <= r { j } else { j - 1 };
                assert(p2[i] == dirs[k]);
                if level_of(word_of(before, top)) == 1 {
                    assert(p0[1 + k] == dirs[k]);
                } else {
                    assert(dirs[k] == top);
                    assert(p0[0] == top);
                }
            }
        } else {
            assert(p2[i] == p0[1 + below + (i - 1 - n - 1)]);
        }
    }
    assert forall|i: int| 0 <= i < p0.len() implies p2.contains(#[trigger] p0[i]) by {
        let below = if level_of(word_of(before, top)) == 0 { 0 } else { n };
        if i == 0 {
            if level_of(word_of(before, top)) == 1 {
                assert(p2[0] == p0[0]);
            } else {
                assert(dirs[0] == top);
                assert(p2[1] == p0[0]);
            }
        } else if i < 1 + below {
            let k = i - 1;
            assert(directory_of(before, top, k) == p0[i]);
            let j = if k <= r { k } else { k + 1 };
            assert(p2[1 + j] == dirs2[j]);
        } else {
            assert(p2[1 + n + 1 + (i - 1 - below)] == p0[i]);
        }
    }
}

/// A full directory of `path` cut in half (`cut`), its upper half moved to the fresh page at
/// `moved_to`, and nothing else changed.
pub(super) open spec fn cut_off<M>(cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, moved_to: int) -> bool {
    let d = path.directory as int;
    let t = table(before, d);
    let h = (path.leaves / 2) as int;
    &&& hub_ok(before, hub.0, hub.1, hub.2)
    &&& path_ok(before, hub.0, path)
    &&& path.leaves == DIRECTORY_MAX
    &&& page_ok(cut, moved_to)
    &&& page_ok(cut, d)
    &&& forall|a: nat| moved_to <= a < moved_to + PAGE ==> !#[trigger] before.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> cut.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] cut.owned().contains_key(a) && !before.owned().contains_key(a) ==> moved_to <= a < moved_to + PAGE
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(d <= a < d + PAGE) ==> cut.owned()[a] == before.owned()[a]
    &&& table(cut, d) == t.take(h)
    &&& table(cut, moved_to) == t.skip(h)
    &&& level_of(word_of(cut, d)) == 0
    &&& level_of(word_of(cut, moved_to)) == 0
}

/// The entry listing the directory at `page` in a root, with fence `fence`.
pub(in crate::bucket) open spec fn listing(page: int, fence: u32) -> Entry {
    Entry { fence, leaf: page as u64, sorted: 0, tail: 0 }
}

/// A page kept is still the graph's.
pub(in crate::bucket) proof fn lemma_kept_page<M>(after: &Store<M>, before: &Store<M>, p: int)
    requires
        page_ok(before, p),
        page_kept(after, before, p, Set::empty()),
    ensures
        page_ok(after, p),
{
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(!Set::<nat>::empty().contains(a));
        assert(after.owned()[a] == before.owned()[a]);
        assert(after.owned().contains_key(a));
    }
}

/// After [`cut_off`], the upper half's first fence is the fence of the cut directory's entry at
/// the cut, every page the hub had but the directory is kept, and the directories other than
/// the cut one list what they did.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_cut_off<M>(cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, moved_to: int)
    requires
        cut_off(cut, before, hub, path, moved_to),
    ensures
        ({
            let top = hub.0;
            let d = path.directory as int;
            let ts = tables(before, top);
            let h = (path.leaves / 2) as int;
            &&& word_of(cut, entry_spec(moved_to, 0)) == table(before, d)[h].fence
            &&& 0 < h < table(before, d).len()
            &&& forall|i: int| 0 <= i < hub_pages(before, top).len() && hub_pages(before, top)[i] != d
                ==> page_kept(cut, before, #[trigger] hub_pages(before, top)[i], Set::empty())
            &&& forall|k: int| 0 <= k < ts.len() && k != path_r(path) ==> {
                &&& table(cut, #[trigger] directory_of(before, top, k)) == ts[k]
                &&& level_of(word_of(cut, directory_of(before, top, k))) == 0
                &&& page_ok(cut, directory_of(before, top, k))
            }
            &&& moved_to != d
            &&& forall|i: int| 0 <= i < hub_pages(before, top).len() ==> #[trigger] hub_pages(before, top)[i] != moved_to
        }),
{
    let (top, count, w) = hub;
    let d = path.directory as int;
    let ts = tables(before, top);
    let pages = hub_pages(before, top);
    let h = (path.leaves / 2) as int;
    reveal(root_ok);
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, path_r(path));
    lemma_entry_place(moved_to, 0);
    lemma_fence(cut, moved_to, 0);
    assert(table(cut, moved_to)[0] == table(before, d)[h]);
    assert(table(before, d).len() == DIRECTORY_MAX);
    assert(0 < h < table(before, d).len());
    assert(table(cut, moved_to).len() > 0);
    assert(table(cut, moved_to)[0] == entry_in(cut, moved_to, 0));
    assert(entry_spec(moved_to, 0) == moved_to + DIRECTORY_HEADER + ENTRY * 0);
    assert(fence_of(cut, moved_to, 0) == word_of(cut, entry_spec(moved_to, 0)));
    assert forall|i: int| 0 <= i < pages.len() implies #[trigger] pages[i] != moved_to by {
        lemma_page_ok(before, top, count, w, i);
        assert(before.owned().dom().contains(pages[i] as nat));
        assert(!before.owned().contains_key(moved_to as nat));
    }
    let di = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + path_r(path) };
    assert(pages[di] == d);
    assert forall|i: int| 0 <= i < pages.len() && pages[i] != d implies page_kept(cut, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, top, count, w, i);
        lemma_pages_apart(pages[i], d);
        assert forall|a: nat| pages[i] <= a < pages[i] + PAGE implies #[trigger] cut.owned().contains_key(a) by {
            assert(before.owned().dom().contains(a));
            assert(before.owned().contains_key(a));
        }
        assert forall|a: nat| pages[i] <= a < pages[i] + PAGE implies #[trigger] cut.owned()[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            assert(before.owned().contains_key(a));
        }
    }
    assert forall|k: int| 0 <= k < ts.len() && k != path_r(path) implies {
        &&& table(cut, #[trigger] directory_of(before, top, k)) == ts[k]
        &&& level_of(word_of(cut, directory_of(before, top, k))) == 0
        &&& page_ok(cut, directory_of(before, top, k))
    } by {
        lemma_directory(before, top, count, w, k);
        let dk = directory_of(before, top, k);
        assert(pages[1 + k] == dk);
        assert(pages[1 + k] != pages[di]);
        assert(page_kept(cut, before, pages[1 + k], Set::empty()));
        lemma_directory_kept(cut, before, dk);
    }
    assert(pages[di] != moved_to);
    assert(word_of(cut, entry_spec(moved_to, 0)) == table(before, d)[h].fence);
    assert(0 < h < table(before, d).len());
}

/// A full directory cut ([`cut_off`]) whose upper half is then listed after it in the hub's root
/// (`after`).
pub(super) open spec fn root_grown<M>(after: &Store<M>, cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, moved_to: int) -> bool {
    &&& cut_off(cut, before, hub, path, moved_to)
    &&& level_of(word_of(before, hub.0)) == 1
    &&& count_of(word_of(before, hub.0)) < DIRECTORY_MAX
    &&& only_page(after, cut, hub.0)
    &&& path_r(path) + 1 <= table(cut, hub.0).len()
    &&& table(after, hub.0) == table(cut, hub.0).insert(path_r(path) + 1, listing(moved_to, word_of(cut, entry_spec(moved_to, 0))))
    &&& level_of(word_of(after, hub.0)) == 1
}

/// Entry `k` of the root at `top` lists directory `dirs[k]`, which holds `ts[k]`.
pub(in crate::bucket) open spec fn dir_listed<M>(after: &Store<M>, top: int, dirs: Seq<int>, ts: Seq<Seq<Entry>>, k: int) -> bool {
    &&& table(after, top)[k].leaf == dirs[k]
    &&& table(after, dirs[k]) == ts[k]
    &&& level_of(word_of(after, dirs[k])) == 0
    &&& page_ok(after, dirs[k])
}

/// After [`root_grown`], the root lists the directories, the new one after the cut one.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_grown_listing<M>(after: &Store<M>, cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, moved_to: int)
    requires
        root_grown(after, cut, before, hub, path, moved_to),
    ensures
        cut_tables(tables(before, hub.0), path_r(path), (path.leaves / 2) as int).len() == count_of(word_of(after, hub.0)),
        page_ok(after, hub.0),
        forall|k: int| 0 <= k < cut_tables(tables(before, hub.0), path_r(path), (path.leaves / 2) as int).len()
            ==> #[trigger] dir_listed(after, hub.0, dirs_of(before, hub.0).insert(path_r(path) + 1, moved_to),
                cut_tables(tables(before, hub.0), path_r(path), (path.leaves / 2) as int), k),
{
    reveal(root_ok);
    let (top, count, w) = hub;
    let d = path.directory as int;
    let r = path_r(path);
    let ts = tables(before, top);
    let h = (path.leaves / 2) as int;
    let ts2 = cut_tables(ts, r, h);
    let dirs = dirs_of(before, top);
    let dirs2 = dirs.insert(r + 1, moved_to);
    let pages = hub_pages(before, top);
    let root0 = table(before, top);
    let root = table(after, top);
    lemma_cut_off(cut, before, hub, path, moved_to);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, r);
    assert(pages[0] == top && pages[1 + r] == d);
    assert(pages[0] != pages[1 + r]);
    assert(page_kept(cut, before, pages[0], Set::empty()));
    lemma_directory_kept(cut, before, top);
    assert forall|a: nat| top <= a < top + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(cut.owned().dom().contains(a));
    }
    assert(page_ok(after, top));
    assert(table(cut, top) == root0);
    assert(root.len() == root0.len() + 1);
    assert(ts2.len() == ts.len() + 1);
    assert forall|k: int| 0 <= k < ts2.len() implies #[trigger] dir_listed(after, top, dirs2, ts2, k) by {
        let dk = dirs2[k];
        if k != r + 1 {
            let o = if k <= r { k } else { k - 1 };
            assert(root[k] == root0[o]);
            assert(dk == directory_of(before, top, o));
            lemma_directory(before, top, count, w, o);
            assert(pages[1 + o] == dk);
            assert(pages[1 + o] != pages[0]);
            if o == r {
                assert(table(cut, d).len() == h);
            }
        } else {
            assert(dk == moved_to);
            assert(pages[0] != moved_to);
            assert(table(cut, moved_to).len() == ts[r].len() - h);
        }
        lemma_pages_apart(dk, top);
        lemma_other_page(after, cut, top, dk);
        assert(directory_ok(cut, dk));
        lemma_directory_kept(after, cut, dk);
    }
}

/// After [`root_grown`], every leaf page the hub had is kept and its pages, the new one with
/// them, are apart.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_grown_pages<M>(after: &Store<M>, cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, moved_to: int)
    requires
        root_grown(after, cut, before, hub, path, moved_to),
    ensures
        forall|i: int| 0 <= i < hub_leaves(before, hub.0).len()
            ==> page_kept(after, before, #[trigger] hub_leaves(before, hub.0)[i].leaf as int, Set::empty()),
        forall|i: int, j: int| 0 <= i < j < regrouped_pages(before, hub.0, path_r(path), (hub.0, moved_to)).len()
            ==> #[trigger] regrouped_pages(before, hub.0, path_r(path), (hub.0, moved_to))[i]
            != #[trigger] regrouped_pages(before, hub.0, path_r(path), (hub.0, moved_to))[j],
{
    let (top, count, w) = hub;
    let d = path.directory as int;
    let r = path_r(path);
    let ts = tables(before, top);
    let pages = hub_pages(before, top);
    let root0 = table(before, top);
    let leaves = hub_leaves(before, top);
    let below = ts.len() as int;
    lemma_cut_off(cut, before, hub, path, moved_to);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_path(before, top, count, w, path);
    assert(pages[1 + r] == d);
    assert forall|i: int| 0 <= i < leaves.len() implies page_kept(after, before, #[trigger] leaves[i].leaf as int, Set::empty()) by {
        let p = leaves[i].leaf as int;
        assert(pages[1 + below + i] == p);
        assert(pages[1 + below + i] != pages[1 + r]);
        assert(pages[1 + below + i] != pages[0]);
        lemma_page_ok(before, top, count, w, 1 + below + i);
        assert(page_kept(cut, before, pages[1 + below + i], Set::empty()));
        lemma_kept_page(cut, before, p);
        assert(pages[0] == top);
        lemma_page_ok(before, top, count, w, 0);
        lemma_kept_page(cut, before, top);
        lemma_other_page(after, cut, top, p);
        lemma_kept_twice(after, cut, before, p);
    }
    assert(root0.map_values(|e: Entry| e.leaf as int) =~= dirs_of(before, top));
    assert(regrouped_pages(before, top, r, (top, moved_to)) =~= pages.insert(1 + r + 1, moved_to));
    lemma_insert_distinct(pages, 1 + r + 1, moved_to);
}

/// [`root_grown`] leaves the hub [`regrouped`].
#[verifier::rlimit(40)]
pub(super) proof fn lemma_root_grown<M>(after: &Store<M>, cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, moved_to: int)
    requires
        root_grown(after, cut, before, hub, path, moved_to),
    ensures
        regrouped(after, before, hub, (path_r(path), (path.leaves / 2) as int), (hub.0, moved_to)),
{
    reveal(regrouped);    reveal(root_ok);
    let (top, count, w) = hub;
    let d = path.directory as int;
    let r = path_r(path);
    let ts = tables(before, top);
    let h = (path.leaves / 2) as int;
    let ts2 = cut_tables(ts, r, h);
    let root0 = table(before, top);
    let root = table(after, top);
    lemma_cut_off(cut, before, hub, path, moved_to);
    lemma_grown_listing(after, cut, before, hub, path, moved_to);
    lemma_grown_pages(after, cut, before, hub, path, moved_to);
    lemma_tables(before, top, count, w);
    lemma_path(before, top, count, w, path);
    assert(table(cut, top) == root0) by {
        lemma_pages(before, top, count, w);
        assert(hub_pages(before, top)[0] == top && hub_pages(before, top)[1 + r] == d);
        assert(hub_pages(before, top)[0] != hub_pages(before, top)[1 + r]);
        assert(page_kept(cut, before, hub_pages(before, top)[0], Set::empty()));
        lemma_directory_kept(cut, before, top);
    }
    let dirs2 = dirs_of(before, top).insert(r + 1, moved_to);
    assert forall|k: int| 0 <= k < ts2.len() implies {
        &&& #[trigger] root[k].leaf == dirs2[k]
        &&& table(after, dirs2[k]) == ts2[k]
        &&& level_of(word_of(after, dirs2[k])) == 0
        &&& page_ok(after, dirs2[k])
    } by {
        assert(dir_listed(after, top, dirs2, ts2, k));
    }
    assert(root[0] == root0[0]);
    assert forall|k: int| 0 < k < ts2.len() implies #[trigger] root[k].fence == ts2[k][0].fence by {
        if k <= r {
            assert(root[k] == root0[k]);
            assert(root0[k].leaf == directory_of(before, top, k));
        } else if k > r + 1 {
            assert(root[k] == root0[k - 1]);
            assert(root0[k - 1].leaf == directory_of(before, top, k - 1));
        } else {
            assert(ts2[k][0] == table(before, d)[h]);
        }
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies after.owned().contains_key(a) by {
        assert(cut.owned().contains_key(a));
        assert(cut.owned().dom().contains(a));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, top), a as int)
        implies after.owned()[a] == before.owned()[a] by {
        lemma_pages(before, top, count, w);
        assert(hub_pages(before, top)[0] == top && hub_pages(before, top)[1 + r] == d);
        assert(!(hub_pages(before, top)[0] <= a < hub_pages(before, top)[0] + PAGE));
        assert(!(hub_pages(before, top)[1 + r] <= a < hub_pages(before, top)[1 + r] + PAGE));
        assert(cut.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies (top <= a < top + PAGE || moved_to <= a < moved_to + PAGE) by {
        assert(after.owned().dom().contains(a));
        assert(cut.owned().dom().contains(a));
    }
    assert(fresh_off(before, moved_to));
}

/// A full directory cut ([`cut_off`]) with no root over it, then a fresh page made a root listing the cut directory with fence 0 and its upper half after it (`after`).
pub(super) open spec fn root_made<M>(after: &Store<M>, cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, moved_to: int, root: int) -> bool {
    &&& cut_off(cut, before, hub, path, moved_to)
    &&& level_of(word_of(before, hub.0)) == 0
    &&& fresh_page(after, cut, root)
    &&& table(after, root) == seq![listing(path.directory as int, 0), listing(moved_to, word_of(cut, entry_spec(moved_to, 0)))]
    &&& level_of(word_of(after, root)) == 1
}

/// After [`root_made`], a page of the graph's in `cut` is kept, and is not the root.
pub(super) proof fn lemma_made_kept<M>(after: &Store<M>, cut: &Store<M>, root: int, p: int)
    requires
        fresh_page(after, cut, root),
        page_ok(cut, p),
    ensures
        page_kept(after, cut, p, Set::empty()),
        page_ok(after, p),
        p != root,
{
    lemma_fresh_kept(after, cut, root, p);
    assert(cut.owned().dom().contains(p as nat));
    assert(cut.owned().contains_key(p as nat));
}

/// A fresh page then written changes only it.
pub(in crate::bucket) proof fn lemma_fresh_written<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, p: int)
    requires
        fresh_page(mid, before, p),
        only_page(after, mid, p),
    ensures
        fresh_page(after, before, p),
{
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(mid.owned().dom().contains(a));
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) implies before.owned().contains_key(a) || p <= a < p + PAGE by {
        assert(after.owned().dom().contains(a));
        assert(mid.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(mid.owned().contains_key(a));
        assert(mid.owned().dom().contains(a));
        assert(!(p <= a < p + PAGE));
    }
}

/// [`root_made`] leaves the hub [`regrouped`].
#[verifier::rlimit(40)]
pub(super) proof fn lemma_root_made<M>(after: &Store<M>, cut: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, moved_to: int, root: int)
    requires
        root_made(after, cut, before, hub, path, moved_to, root),
    ensures
        regrouped(after, before, hub, (0, (path.leaves / 2) as int), (root, moved_to)),
{
    reveal(regrouped);    let (top, count, w) = hub;
    let d = path.directory as int;
    let ts = tables(before, top);
    let h = (path.leaves / 2) as int;
    let ts2 = cut_tables(ts, 0, h);
    let dirs2 = dirs_of(before, top).insert(1, moved_to);
    let pages = hub_pages(before, top);
    let leaves = hub_leaves(before, top);
    let rt = table(after, root);
    lemma_cut_off(cut, before, hub, path, moved_to);
    lemma_tables(before, top, count, w);
    lemma_pages(before, top, count, w);
    assert(d == top);
    assert(pages[0] == top);
    assert(ts2.len() == 2);
    // The root lists the two halves.
    assert(page_ok(after, root));
    assert(rt.len() == 2);
    assert(count_of(word_of(after, root)) == ts.len() + 1);
    assert forall|k: int| 0 <= k < ts2.len() implies {
        &&& #[trigger] rt[k].leaf == dirs2[k]
        &&& table(after, dirs2[k]) == ts2[k]
        &&& level_of(word_of(after, dirs2[k])) == 0
        &&& page_ok(after, dirs2[k])
    } by {
        let dk = dirs2[k];
        if k == 0 {
            assert(dk == d);
            assert(table(cut, d).len() == h);
        } else {
            assert(dk == moved_to);
            assert(table(cut, moved_to).len() == ts[0].len() - h);
        }
        assert(directory_ok(cut, dk));
        lemma_made_kept(after, cut, root, dk);
        lemma_directory_kept(after, cut, dk);
    }
    assert(rt[1].fence == ts2[1][0].fence);
    // Every leaf page is kept.
    assert forall|i: int| 0 <= i < leaves.len() implies page_kept(after, before, #[trigger] leaves[i].leaf as int, Set::empty()) by {
        let p = leaves[i].leaf as int;
        assert(pages[1 + i] == p);
        assert(pages[1 + i] != pages[0]);
        lemma_page_ok(before, top, count, w, 1 + i);
        assert(page_kept(cut, before, pages[1 + i], Set::empty()));
        lemma_kept_page(cut, before, p);
        lemma_made_kept(after, cut, root, p);
        lemma_kept_twice(after, cut, before, p);
    }
    // The pages are apart.
    assert forall|i: int| 0 <= i < pages.len() implies #[trigger] pages[i] != root by {
        lemma_page_ok(before, top, count, w, i);
        assert(before.owned().dom().contains(pages[i] as nat));
        assert(cut.owned().contains_key(pages[i] as nat));
    }
    assert(cut.owned().dom().contains(moved_to as nat));
    assert(cut.owned().contains_key(moved_to as nat));
    lemma_insert_distinct(pages, 1, moved_to);
    let grown = pages.insert(1, moved_to);
    assert forall|i: int| 0 <= i < grown.len() implies #[trigger] grown[i] != root by {
        if i > 1 {
            assert(grown[i] == pages[i - 1]);
        } else if i == 0 {
            assert(grown[i] == pages[0]);
        }
    }
    lemma_insert_distinct(grown, 0, root);
    assert(dirs_of(before, top) =~= seq![top]);
    assert(regrouped_pages(before, top, 0, (root, moved_to)) =~= grown.insert(0, root));
    // Bytes outside the hub's pages are kept, and the new ones are the two new pages'.
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies after.owned().contains_key(a) by {
        assert(cut.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(pages, a as int)
        implies after.owned()[a] == before.owned()[a] by {
        assert(!(pages[0] <= a < pages[0] + PAGE));
        assert(cut.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies (root <= a < root + PAGE || moved_to <= a < moved_to + PAGE) by {
        if !(root <= a < root + PAGE) {
            assert(cut.owned().contains_key(a));
        }
    }
    assert forall|a: nat| root <= a < root + PAGE implies !#[trigger] before.owned().contains_key(a) by {
        if before.owned().contains_key(a) {
            assert(cut.owned().contains_key(a));
        }
    }
    assert(fresh_off(before, moved_to));
}

/// The path `new` leads to the leaf `path` led to in a hub [`regrouped`] at the cut of its
/// directory: below the cut it keeps the directory, from it on it moves to the new one.
pub(super) open spec fn path_moved<M>(after: &Store<M>, path: Path, new: Path, at: (int, int), pages: (int, int)) -> bool {
    &&& new.root == Some((pages.0 as u64, (if path.leaf < at.1 { at.0 } else { at.0 + 1 }) as u32, count_of(word_of(after, pages.0))))
    &&& path.leaf < at.1 ==> new.directory == path.directory && new.leaves == at.1 && new.leaf == path.leaf
    &&& path.leaf >= at.1 ==> new.directory == pages.1 && new.leaves == path.leaves - at.1 && new.leaf == path.leaf - at.1
}

/// A path [`path_moved`] names the same leaf of the hub [`regrouped`], in a directory with room.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_path_moved<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (int, int), pages: (int, int), path: Path, new: Path)
    requires
        regrouped(after, before, hub, at, pages),
        path_ok(before, hub.0, path),
        path_r(path) == at.0,
        path_moved(after, path, new, at, pages),
    ensures
        path_ok(after, pages.0, new),
        path_pos(after, pages.0, new) == path_pos(before, hub.0, path),
        new.leaves < path.leaves,
        entry_in(after, new.directory as int, new.leaf as int) == entry_in(before, path.directory as int, path.leaf as int),
{
    reveal(regrouped);    let (top, count, w) = hub;
    let (r, h) = at;
    let ts = tables(before, top);
    let ts2 = cut_tables(ts, r, h);
    let root = pages.0;
    lemma_regrouped(after, before, hub, at, pages);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, r);
    let r2 = path_r(new);
    assert(r2 == if path.leaf < h { r } else { r + 1 });
    assert(tables(after, root) == ts2);
    assert(directory_of(after, root, r2) == dirs_of(before, top).insert(r + 1, pages.1)[r2]);
    assert(dirs_of(before, top)[r] == path.directory);
    lemma_directory(after, root, count, w, r2);
    assert(new.directory == directory_of(after, root, r2));
    assert(level_of(word_of(after, root)) == 1);
    assert(path_ok(after, root, new));
    assert(ts2.take(r) =~= ts.take(r));
    lemma_flat(ts2, r, 0);
    lemma_path(after, root, count, w, new);
    lemma_path(before, top, count, w, path);
}

/// A header written in a page changes only that page.
pub(in crate::bucket) proof fn lemma_header_only<M>(after: &Store<M>, before: &Store<M>, d: int, word: u32)
    requires
        page_ok(before, d),
        after.owned() == placed_map(before.owned(), d, u32_bytes(word)),
    ensures
        only_page(after, before, d),
{
    lemma_u32();
    assert(u32_bytes(word).len() == 4);
    assert(after.owned().dom() == before.owned().dom());
}

/// Two writes that each change only a page change only it.
pub(in crate::bucket) proof fn lemma_only_twice<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, p: int)
    requires
        only_page(mid, before, p),
        only_page(after, mid, p),
    ensures
        only_page(after, before, p),
{
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(p <= a < p + PAGE)
        implies after.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
        assert(mid.owned().dom().contains(a));
        assert(mid.owned().contains_key(a));
    }
}

/// A page taken (`taken`), then the directory at `d` cut into it (`cut`): the graph's bytes
/// before are still its, and as they were outside `d`; the new ones are the taken page's.
pub(in crate::bucket) proof fn lemma_cut_frame<M>(cut: &Store<M>, taken: &Store<M>, before: &Store<M>, d: int, moved_to: int)
    requires
        fresh_page(taken, before, moved_to),
        cut.owned().dom() == taken.owned().dom(),
        forall|a: nat| #[trigger] taken.owned().contains_key(a) && !(d <= a < d + PAGE)
            && !(moved_to <= a < moved_to + PAGE) ==> cut.owned()[a] == taken.owned()[a],
    ensures
        page_ok(cut, moved_to),
        forall|a: nat| moved_to <= a < moved_to + PAGE ==> !#[trigger] before.owned().contains_key(a),
        forall|a: nat| #[trigger] before.owned().contains_key(a) ==> cut.owned().contains_key(a),
        forall|a: nat| #[trigger] cut.owned().contains_key(a) && !before.owned().contains_key(a) ==> moved_to <= a < moved_to + PAGE,
        forall|a: nat| #[trigger] before.owned().contains_key(a) && !(d <= a < d + PAGE) ==> cut.owned()[a] == before.owned()[a],
{
    assert forall|a: nat| moved_to <= a < moved_to + PAGE implies #[trigger] cut.owned().dom().contains(a) by {
        assert(taken.owned().dom().contains(a));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies cut.owned().contains_key(a) by {
        assert(taken.owned().contains_key(a));
        assert(taken.owned().dom().contains(a));
    }
    assert forall|a: nat| #[trigger] cut.owned().contains_key(a) && !before.owned().contains_key(a)
        implies moved_to <= a < moved_to + PAGE by {
        assert(cut.owned().dom().contains(a));
        assert(taken.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(d <= a < d + PAGE)
        implies cut.owned()[a] == before.owned()[a] by {
        assert(taken.owned().contains_key(a));
        assert(!(moved_to <= a < moved_to + PAGE));
    }
}

/// A right hub whose pages are all kept is still right, with the same leaves, pages and edges.
#[verifier::rlimit(40)]
pub(in crate::bucket) proof fn lemma_hub_kept<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int))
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
{
    reveal(root_ok);
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    let ts = tables(before, top);
    let leaves = hub_leaves(before, top);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    assert(page_kept(after, before, pages[0], Set::empty()));
    lemma_directory_kept(after, before, top);
    let below = if level_of(word_of(before, top)) == 0 { 0 } else { ts.len() as int };
    if level_of(word_of(before, top)) == 1 {
        assert forall|k: int| 0 <= k < ts.len() implies #[trigger] tables(after, top)[k] == ts[k] by {
            lemma_directory(before, top, count, w, k);
            let d = directory_of(before, top, k);
            assert(pages[1 + k] == d);
            assert(page_kept(after, before, pages[1 + k], Set::empty()));
            lemma_directory_kept(after, before, d);
        }
        assert forall|k: int| 0 <= k < ts.len() implies {
            let d = #[trigger] table(after, top)[k].leaf as int;
            &&& directory_ok(after, d)
            &&& level_of(word_of(after, d)) == 0
            &&& table(after, d) == table(before, d)
        } by {
            lemma_directory(before, top, count, w, k);
            let d = directory_of(before, top, k);
            assert(pages[1 + k] == d);
            assert(page_kept(after, before, pages[1 + k], Set::empty()));
            lemma_directory_kept(after, before, d);
        }
        assert forall|a: int, b: int| 0 <= a <= b < ts.len() implies
            #[trigger] fence_of(after, top, a) <= #[trigger] fence_of(after, top, b) by {
            assert(fence_of(before, top, a) <= fence_of(before, top, b));
        }
    }
    assert(tables(after, top) =~= ts);
    assert(hub_leaves(after, top) == leaves);
    assert forall|i: int| 0 <= i < leaves.len() implies {
        &&& #[trigger] leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w)
        &&& leaf_ok(after, leaves[i], w)
    } by {
        assert(pages[1 + below + i] == leaves[i].leaf);
        assert(page_kept(after, before, pages[1 + below + i], Set::empty()));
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

} // verus!
