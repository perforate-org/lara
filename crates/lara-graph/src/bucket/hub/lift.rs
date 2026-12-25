//! Lemmas for growing a hub above its roots: a level-2 top put over a lone root, and a full root
//! cut in half, its upper half a new root listed after it in the top. The hub keeps its
//! directories, leaves, edges and fences, and grows by the new pages.

use super::model::*;
use super::regroup::{cut_tables, lemma_pages_apart, listing};
use super::shape::*;
use super::spine::lemma_hub_kept;
use super::{Entry, Path};
use crate::bucket::hub::fence::{fence_of, fenced, fences_ascend};
use crate::bucket::search::word_of;
use crate::bucket::{BODY, DIRECTORY_MAX, ENTRY};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store};
use vstd::prelude::*;

verus! {

broadcast use lemma_aligned_end;

/// The fences of `t` ascend.
pub(in crate::bucket) open spec fn entries_ascend(t: Seq<Entry>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < t.len() ==> #[trigger] t[a].fence <= #[trigger] t[b].fence
}

/// A directory's fences ascend just when its entries' do.
pub(in crate::bucket) proof fn lemma_ascend<M: Memory>(store: &Store<M>, d: int)
    requires
        directory_ok(store, d),
    ensures
        fences_ascend(store, d, count_of(word_of(store, d)) as int) == entries_ascend(table(store, d)),
{
    let n = count_of(word_of(store, d)) as int;
    let t = table(store, d);
    assert forall|i: int| 0 <= i < n implies #[trigger] t[i].fence == fence_of(store, d, i) by {
        lemma_entry_place(d, i);
        assert forall|a: nat| entry_spec(d, i) <= a < entry_spec(d, i) + ENTRY implies #[trigger] store.owned().dom().contains(a) by {}
        lemma_fence(store, d, i);
    }
    if fences_ascend(store, d, n) {
        assert forall|a: int, b: int| 0 <= a <= b < t.len() implies #[trigger] t[a].fence <= #[trigger] t[b].fence by {
            assert(fence_of(store, d, a) <= fence_of(store, d, b));
        }
    }
    if entries_ascend(t) {
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] fence_of(store, d, a) <= #[trigger] fence_of(store, d, b) by {
            assert(t[a].fence <= t[b].fence);
        }
    }
}

/// [`root_fine`] for a root listing `t`: each fence its directory's first (but the hub's first
/// root's first, 0), ascending.
pub(in crate::bucket) open spec fn listing_fine<M: Memory>(store: &Store<M>, t: Seq<Entry>, first: bool) -> bool {
    &&& forall|r: int| 0 <= r < t.len() && (r > 0 || !first) ==> #[trigger] t[r].fence == table(store, t[r].leaf as int)[0].fence
    &&& entries_ascend(t)
    &&& first ==> t[0].fence == 0
}

/// A root is [`root_fine`] just when its entries are [`listing_fine`].
pub(in crate::bucket) proof fn lemma_fine<M: Memory>(store: &Store<M>, p: int, first: bool)
    requires
        directory_ok(store, p),
    ensures
        root_fine(store, p, first) == listing_fine(store, table(store, p), first),
{
    lemma_ascend(store, p);
}

/// A listing stays fine when the directories it lists keep their tables.
pub(in crate::bucket) proof fn lemma_listing_kept<M: Memory>(after: &Store<M>, before: &Store<M>, t: Seq<Entry>, first: bool)
    requires
        listing_fine(before, t, first),
        forall|r: int| 0 <= r < t.len() ==> table(after, #[trigger] t[r].leaf as int)[0].fence == table(before, t[r].leaf as int)[0].fence,
    ensures
        listing_fine(after, t, first),
{
    assert forall|r: int| 0 <= r < t.len() && (r > 0 || !first) implies #[trigger] t[r].fence == table(after, t[r].leaf as int)[0].fence by {
        assert(table(after, t[r].leaf as int)[0].fence == table(before, t[r].leaf as int)[0].fence);
    }
}

/// A fine listing's first `h` entries are fine, and so are those from `h` on, not first.
pub(in crate::bucket) proof fn lemma_listing_cut<M: Memory>(store: &Store<M>, t: Seq<Entry>, first: bool, h: int)
    requires
        listing_fine(store, t, first),
        0 < h < t.len(),
    ensures
        listing_fine(store, t.take(h), first),
        listing_fine(store, t.skip(h), false),
{
    let (a, b) = (t.take(h), t.skip(h));
    assert forall|r: int| 0 <= r < a.len() && (r > 0 || !first) implies #[trigger] a[r].fence == table(store, a[r].leaf as int)[0].fence by {
        assert(a[r] == t[r]);
    }
    assert forall|i: int, j: int| 0 <= i <= j < a.len() implies #[trigger] a[i].fence <= #[trigger] a[j].fence by {
        assert(a[i] == t[i] && a[j] == t[j]);
    }
    assert forall|r: int| 0 <= r < b.len() implies #[trigger] b[r].fence == table(store, b[r].leaf as int)[0].fence by {
        assert(b[r] == t[h + r]);
    }
    assert forall|i: int, j: int| 0 <= i <= j < b.len() implies #[trigger] b[i].fence <= #[trigger] b[j].fence by {
        assert(b[i] == t[h + i] && b[j] == t[h + j]);
    }
    assert(a[0] == t[0]);
}

/// A fine listing with `e` inserted at `k` past the first, between the fences around it and with
/// its directory's first fence, is fine.
pub(in crate::bucket) proof fn lemma_listing_insert<M: Memory>(store: &Store<M>, t: Seq<Entry>, first: bool, k: int, e: Entry)
    requires
        listing_fine(store, t, first),
        0 < k <= t.len(),
        t[k - 1].fence <= e.fence,
        k < t.len() ==> e.fence <= t[k].fence,
        e.fence == table(store, e.leaf as int)[0].fence,
    ensures
        listing_fine(store, t.insert(k, e), first),
{
    let s = t.insert(k, e);
    assert forall|r: int| 0 <= r < s.len() && (r > 0 || !first) implies #[trigger] s[r].fence == table(store, s[r].leaf as int)[0].fence by {
        if r < k {
            assert(s[r] == t[r]);
        } else if r > k {
            assert(s[r] == t[r - 1]);
        }
    }
    assert forall|i: int, j: int| 0 <= i <= j < s.len() implies #[trigger] s[i].fence <= #[trigger] s[j].fence by {
        let fi = if i < k { t[i].fence } else if i == k { e.fence } else { t[i - 1].fence };
        let fj = if j < k { t[j].fence } else if j == k { e.fence } else { t[j - 1].fence };
        assert(s[i].fence == fi && s[j].fence == fj);
        if i < k && j == k {
            assert(t[i].fence <= t[k - 1].fence);
        } else if i == k && j > k {
            assert(t[k].fence <= t[j - 1].fence);
        } else if i < k && j > k {
            assert(t[i].fence <= t[j - 1].fence);
        } else if i > k {
            assert(t[i - 1].fence <= t[j - 1].fence);
        } else if j < k {
            assert(t[i].fence <= t[j].fence);
        }
    }
    assert(s[0] == t[0]);
}

/// A write that keeps the graph's bytes, as they were outside the pages at `pq.0` and `pq.1`,
/// keeps every other page of a right hub.
pub(in crate::bucket) proof fn lemma_kept_off_two<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), pq: (int, int))
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        level_of(word_of(before, hub.0)) >= 1,
        pq.0 % PAGE as int == 0,
        pq.1 % PAGE as int == 0,
        forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a),
        forall|a: nat| #[trigger] before.owned().contains_key(a) && !(pq.0 <= a < pq.0 + PAGE)
            && !(pq.1 <= a < pq.1 + PAGE) ==> after.owned()[a] == before.owned()[a],
    ensures
        forall|i: int| 0 <= i < hub_pages(before, hub.0).len() && hub_pages(before, hub.0)[i] != pq.0
            && hub_pages(before, hub.0)[i] != pq.1 ==> page_kept(after, before, #[trigger] hub_pages(before, hub.0)[i], Set::empty()),
{
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    assert forall|i: int| 0 <= i < pages.len() && pages[i] != pq.0 && pages[i] != pq.1
        implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, top, count, w, i);
        lemma_pages_apart(pages[i], pq.0);
        lemma_pages_apart(pages[i], pq.1);
        assert forall|a: nat| pages[i] <= a < pages[i] + PAGE implies #[trigger] after.owned().contains_key(a) by {
            assert(before.owned().dom().contains(a));
            assert(before.owned().contains_key(a));
        }
        assert forall|a: nat| pages[i] <= a < pages[i] + PAGE implies #[trigger] after.owned()[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            assert(before.owned().contains_key(a));
        }
    }
}

/// A fresh page is none of a right hub's.
pub(in crate::bucket) proof fn lemma_fresh_apart<M: Memory>(before: &Store<M>, hub: (int, int, int), m: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        fresh_off(before, m),
    ensures
        forall|i: int| 0 <= i < hub_pages(before, hub.0).len() ==> #[trigger] hub_pages(before, hub.0)[i] != m,
{
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    assert forall|i: int| 0 <= i < pages.len() implies #[trigger] pages[i] != m by {
        lemma_page_ok(before, top, count, w, i);
        assert(before.owned().dom().contains(pages[i] as nat));
        assert(before.owned().contains_key(pages[i] as nat));
    }
}

/// A hub whose bytes changed only in its pages, with a fresh page added to its pages at `j`, grew
/// by that page.
pub(in crate::bucket) proof fn lemma_grown_in<M: Memory>(after: &Store<M>, before: &Store<M>, tops: (int, int), j: int, fresh: int)
    requires
        0 <= j <= hub_pages(before, tops.1).len(),
        hub_pages(after, tops.0) == hub_pages(before, tops.1).insert(j, fresh),
        forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a),
        forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, tops.1), a as int)
            ==> after.owned()[a] == before.owned()[a],
        forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) ==> fresh <= a < fresh + PAGE,
        fresh_off(before, fresh),
    ensures
        hub_grown(after, before, tops),
{
    reveal(hub_grown);
    let (pages, pages2) = (hub_pages(before, tops.1), hub_pages(after, tops.0));
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies in_pages(pages2, a as int) by {
        assert(pages2[j] == fresh);
        lemma_not_extent(fresh);
        assert(page_start(pages2[j]) <= a < page_end(pages2[j]));
    }
    assert forall|i: int| 0 <= i < pages.len() implies pages2.contains(#[trigger] pages[i]) by {
        let x = if i < j { i } else { i + 1 };
        assert(pages2[x] == pages[i]);
    }
    assert forall|i: int| 0 <= i < pages2.len() implies pages.contains(#[trigger] pages2[i]) || fresh_off(before, pages2[i]) by {
        if i < j {
            assert(pages2[i] == pages[i]);
        } else if i > j {
            assert(pages2[i] == pages[i - 1]);
        }
    }
}

/// A hub at `top` (a page, or an extent its leaves lie off) whose leaves are those of the right
/// hub `hub`, each leaf page kept, with right roots and directories and pages apart, is right and
/// holds the same edges.
pub(in crate::bucket) proof fn lemma_rebuilt<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), top: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        directory_ok(after, top),
        top % PAGE as int == 0 || (in_extent(top) && dir_max(top) < DIRECTORY_MAX && level_of(word_of(after, top)) == 0
            && forall|i: int| 0 <= i < hub_leaves(after, top).len()
                ==> off_page(top - top % 16, page_end(top), #[trigger] hub_leaves(after, top)[i].leaf as int)),
        level_of(word_of(after, top)) <= 2,
        root_ok(after, top),
        hub_leaves(after, top) == hub_leaves(before, hub.0),
        forall|i: int| 0 <= i < hub_leaves(before, hub.0).len()
            ==> page_kept(after, before, #[trigger] hub_leaves(before, hub.0)[i].leaf as int, Set::empty()),
        forall|i: int, j: int| 0 <= i < j < hub_pages(after, top).len() ==> #[trigger] hub_pages(after, top)[i] != #[trigger] hub_pages(after, top)[j],
    ensures
        hub_ok(after, top, hub.1, hub.2),
        hub_edges(after, top, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_fences(after, top) == hub_fences(before, hub.0),
{
    let w = hub.2;
    let leaves = hub_leaves(before, hub.0);
    if top % PAGE as int == 0 {
        lemma_not_extent(top);
    } else {
        lemma_extent_apart(top);
    }
    assert forall|i: int| 0 <= i < leaves.len() implies {
        &&& #[trigger] leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w)
        &&& leaf_ok(after, leaves[i], w)
    } by {
        assert(leaf_ok(before, leaves[i], w));
        lemma_leaf_kept(after, before, leaves[i], w);
    }
    assert forall|i: int| 0 <= i < leaves.len() implies leaf_ok(after, #[trigger] hub_leaves(after, top)[i], w) by {
        assert(leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w));
    }
    assert(leaves.map_values(|e: Entry| leaf_edges(after, e, w)) =~= leaves.map_values(|e: Entry| leaf_edges(before, e, w)));
    assert(hub_targets(after, top, w) =~= hub_targets(before, hub.0, w));
    assert(hub_fences(after, top) =~= hub_fences(before, hub.0));
}

/// What [`lemma_lifted`] asks: a fresh page at `up` made a level-2 top listing the level-1 top of
/// the right hub `hub` alone, with fence 0.
pub(super) open spec fn lifted<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), up: int) -> bool {
    &&& hub_ok(before, hub.0, hub.1, hub.2)
    &&& level_of(word_of(before, hub.0)) == 1
    &&& fresh_page(after, before, up)
    &&& table(after, up) == seq![listing(hub.0, 0)]
    &&& level_of(word_of(after, up)) == 2
}

/// A hub [`lifted`] under the top at `up` is right, with the same directories, leaves and edges,
/// the old top its lone root, and grew by the new top.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_lifted<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), up: int)
    requires
        lifted(after, before, hub, up),
    ensures
        hub_ok(after, up, hub.1, hub.2),
        hub_leaves(after, up) == hub_leaves(before, hub.0),
        hub_edges(after, up, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_fences(after, up) == hub_fences(before, hub.0),
        tables(after, up) == tables(before, hub.0),
        roots(after, up) == seq![hub.0],
        groups(after, up) == groups(before, hub.0),
        count_of(word_of(after, up)) == 1,
        hub_grown(after, before, (up, hub.0)),
{
    reveal(root_ok);
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    assert forall|i: int| 0 <= i < pages.len() implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, top, count, w, i);
        lemma_fresh_kept(after, before, up, pages[i]);
    }
    lemma_hub_kept(after, before, hub);
    lemma_fresh_apart(before, hub, up);
    // The new top lists the old one alone.
    let t = table(after, up);
    assert(t.len() == 1);
    assert(listed(after, up) =~= seq![top]);
    assert(roots(after, up) =~= seq![top]);
    assert(groups(after, up) =~= seq![listed(after, top)]);
    assert(groups(after, top) =~= seq![listed(after, top)]);
    lemma_flat_one(listed(after, top));
    assert(dirs(after, up) == dirs(after, top));
    assert(tables(after, up) =~= tables(after, top));
    assert(heads(after, up) =~= seq![up, top]);
    assert(hub_pages(after, up) =~= pages.insert(0, up));
    // Its roots are right.
    assert(root_ok(after, top));
    assert(directory_ok(after, top));
    assert(root_fine(after, top, true));
    assert(page_ok(after, up));
    assert(directory_ok(after, up));
    assert(fences_ascend(after, up, 1)) by {
        assert forall|a: int, b: int| 0 <= a <= b < 1 implies #[trigger] fence_of(after, up, a) <= #[trigger] fence_of(after, up, b) by {}
    }
    assert(t[0] == listing(top, 0));
    assert(root_ok(after, up));
    lemma_insert_distinct(pages, 0, up);
    lemma_rebuilt(after, before, hub, up);
    lemma_grown_by(after, before, (up, top), (0, 0), up);
}

/// A small hub's directory, in the nook at `hub.0`, listed again on the fresh page at `page`
/// (`after`): the hub under that page is right, with the same leaves and edges, and grew.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_promoted<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), page: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        hub.0 % PAGE as int == BODY,
        fresh_page(after, before, page),
        table(after, page) == table(before, hub.0),
        level_of(word_of(after, page)) == 0,
    ensures
        hub_ok(after, page, hub.1, hub.2),
        hub_leaves(after, page) == hub_leaves(before, hub.0),
        hub_edges(after, page, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_fences(after, page) == hub_fences(before, hub.0),
        tables(after, page) == tables(before, hub.0),
        count_of(word_of(after, page)) == count_of(word_of(before, hub.0)),
        hub_grown(after, before, (page, hub.0)),
{
    reveal(root_ok);
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, 0);
    assert forall|i: int| 0 <= i < pages.len() implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, top, count, w, i);
        lemma_fresh_kept(after, before, page, pages[i]);
    }
    assert(fresh_off(before, page));
    lemma_fresh_apart(before, hub, page);
    // The page lists what the nook did, as the hub's lone directory.
    assert(table(after, page).len() == table(before, top).len());
    assert(count_of(word_of(after, page)) == count_of(word_of(before, top)));
    assert(dirs(after, page) =~= seq![page]);
    assert(dirs(before, top) =~= seq![top]);
    assert(tables(after, page) =~= tables(before, top));
    assert(heads(after, page) =~= Seq::<int>::empty());
    assert(heads(before, top) =~= Seq::<int>::empty());
    let pages2 = hub_pages(after, page);
    assert(pages2 =~= pages.update(0, page));
    assert(directory_ok(after, page));
    assert(root_ok(after, page));
    assert forall|a: int, b: int| 0 <= a < b < pages2.len() implies #[trigger] pages2[a] != #[trigger] pages2[b] by {
        if a > 0 {
            assert(pages[a] != pages[b]);
        }
    }
    lemma_rebuilt(after, before, hub, page);
    // It grew by the page, and the nook lies in its first leaf's page.
    reveal(hub_grown);
    let leaf0 = top - BODY;
    assert(pages[1] == leaf0);
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies in_pages(pages2, a as int) by {
        assert(page_start(pages2[0]) <= a < page_end(pages2[0]));
    }
    assert((page, top).0 == page && (page, top).1 == top);
    assert forall|i: int| 0 <= i < pages.len() implies page_in(pages2, #[trigger] pages[i]) by {
        if i == 0 {
            assert(pages2[1] == pages[0] - BODY);
        } else {
            assert(pages2[i] == pages[i]);
        }
    }
    assert forall|i: int| 0 <= i < pages2.len() implies pages.contains(#[trigger] pages2[i]) || fresh_off(before, pages2[i]) by {
        if i > 0 {
            assert(pages2[i] == pages[i]);
        }
    }
}

/// A path to a leaf of a hub [`lifted`] that names the top as its upper is right, to the same
/// leaf.
pub(super) proof fn lemma_lifted_path<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), up: int, path: Path, new: Path)
    requires
        lifted(after, before, hub, up),
        path_ok(before, hub.0, path),
        new == (Path { upper: Some((up as u64, 0u32, 1u32)), ..path }),
    ensures
        path_ok(after, up, new),
        path_pos(after, up, new) == path_pos(before, hub.0, path),
        entry_in(after, new.directory as int, new.leaf as int) == entry_in(before, path.directory as int, path.leaf as int),
{
    let (top, count, w) = hub;
    lemma_lifted(after, before, hub, up);
    lemma_tables(before, top, count, w);
    lemma_tables(after, up, count, w);
    lemma_pages(before, top, count, w);
    let r = path_r(before, top, path);
    assert(path_r(after, up, new) == r);
    lemma_directory(before, top, count, w, r);
    let d = path.directory as int;
    lemma_fresh_kept(after, before, up, d);
    lemma_directory_kept(after, before, d);
    lemma_fresh_kept(after, before, up, top);
    lemma_directory_kept(after, before, top);
    assert(table(after, d)[path.leaf as int] == table(before, d)[path.leaf as int]);
}

/// What [`lemma_root_cut`] asks: root `u` of the right hub `hub` under a level-2 top with room
/// cut in half, its upper half moved to the fresh page at `m` at level 1 and listed after it in
/// the top with its first fence; the graph's bytes changed only in the root and the top, and the
/// new ones are `m`'s.
#[verifier::opaque]
pub(super) open spec fn root_cut<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), u: int, m: int) -> bool {
    let top = hub.0;
    let p = roots(before, top)[u];
    let t = table(before, p);
    let h = (t.len() / 2) as int;
    &&& hub_ok(before, top, hub.1, hub.2)
    &&& level_of(word_of(before, top)) == 2
    &&& 0 <= u < count_of(word_of(before, top)) < DIRECTORY_MAX
    &&& t.len() >= 2
    &&& fresh_off(before, m)
    &&& page_ok(after, m)
    &&& page_ok(after, p)
    &&& page_ok(after, top)
    &&& table(after, p) == t.take(h)
    &&& level_of(word_of(after, p)) == 1
    &&& table(after, m) == t.skip(h)
    &&& level_of(word_of(after, m)) == 1
    &&& table(after, top) == table(before, top).insert(u + 1, listing(m, t[h].fence))
    &&& level_of(word_of(after, top)) == 2
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(p <= a < p + PAGE) && !(top <= a < top + PAGE)
        ==> after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) ==> m <= a < m + PAGE
}

/// The pages of a hub [`root_cut`] other than the root and the top are kept: its roots but the
/// cut one, with their tables, and its directories, right and with their tables.
#[verifier::rlimit(40)]
proof fn lemma_cut_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), u: int, m: int)
    requires
        root_cut(after, before, hub, u, m),
    ensures
        ({
            let top = hub.0;
            let rs = roots(before, top);
            let ds = dirs(before, top);
            &&& rs[u] != top
            &&& forall|v: int| 0 <= v < rs.len() && v != u ==> {
                &&& table(after, #[trigger] rs[v]) == table(before, rs[v])
                &&& word_of(after, rs[v]) == word_of(before, rs[v])
                &&& directory_ok(after, rs[v])
                &&& rs[v] != top
                &&& rs[v] != m
            }
            &&& forall|k: int| 0 <= k < ds.len() ==> {
                &&& table(after, #[trigger] ds[k]) == table(before, ds[k])
                &&& directory_ok(after, ds[k])
                &&& level_of(word_of(after, ds[k])) == 0
                &&& ds[k] != m
            }
            &&& forall|i: int| 0 <= i < hub_leaves(before, top).len()
                ==> page_kept(after, before, #[trigger] hub_leaves(before, top)[i].leaf as int, Set::empty())
        }),
{
    reveal(root_cut);
    reveal(root_ok);
    let (top, count, w) = hub;
    let rs = roots(before, top);
    let ds = dirs(before, top);
    let p = rs[u];
    let pages = hub_pages(before, top);
    lemma_tables(before, top, count, w);
    lemma_pages(before, top, count, w);
    lemma_upper(before, top, count, w);
    lemma_root(before, top, count, w, u);
    lemma_kept_off_two(after, before, hub, (p, top));
    lemma_fresh_apart(before, hub, m);
    assert(pages[0] == top && pages[1 + u] == p);
    assert(pages[0] != pages[1 + u]);
    assert forall|v: int| 0 <= v < rs.len() && v != u implies {
        &&& table(after, #[trigger] rs[v]) == table(before, rs[v])
        &&& word_of(after, rs[v]) == word_of(before, rs[v])
        &&& directory_ok(after, rs[v])
        &&& rs[v] != top
        &&& rs[v] != m
    } by {
        lemma_root(before, top, count, w, v);
        assert(pages[1 + v] == rs[v]);
        assert(pages[1 + v] != pages[1 + u]);
        assert(pages[0] != pages[1 + v]);
        lemma_directory_kept(after, before, rs[v]);
    }
    assert forall|k: int| 0 <= k < ds.len() implies {
        &&& table(after, #[trigger] ds[k]) == table(before, ds[k])
        &&& directory_ok(after, ds[k])
        &&& level_of(word_of(after, ds[k])) == 0
        &&& ds[k] != m
    } by {
        lemma_directory(before, top, count, w, k);
        let i = dir_at(before, top, k);
        assert(pages[i] == ds[k]);
        assert(pages[0] != pages[i]);
        assert(pages[1 + u] != pages[i]);
        lemma_directory_kept(after, before, ds[k]);
    }
    assert forall|i: int| 0 <= i < hub_leaves(before, top).len()
        implies page_kept(after, before, #[trigger] hub_leaves(before, top)[i].leaf as int, Set::empty()) by {
        let j = leaf_at(before, top, i);
        assert(pages[j] == hub_leaves(before, top)[i].leaf);
        assert(pages[0] != pages[j]);
        assert(pages[1 + u] != pages[j]);
    }
}

/// A hub [`root_cut`] has the cut root's halves for roots, the same directories, and the first
/// fence of the moved half between those of the roots around it.
#[verifier::rlimit(60)]
proof fn lemma_cut_shape<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), u: int, m: int)
    requires
        root_cut(after, before, hub, u, m),
    ensures
        ({
            let top = hub.0;
            let rs = roots(before, top);
            let t = table(before, rs[u]);
            let h = (t.len() / 2) as int;
            let tt = table(before, top);
            &&& roots(after, top) == rs.insert(u + 1, m)
            &&& groups(after, top) == cut_tables(groups(before, top), u, h)
            &&& dirs(after, top) == dirs(before, top)
            &&& tables(after, top) == tables(before, top)
            &&& hub_leaves(after, top) == hub_leaves(before, top)
            &&& heads(after, top) == heads(before, top).insert(u + 2, m)
            &&& hub_pages(after, top) == hub_pages(before, top).insert(u + 2, m)
            &&& 0 < h < t.len()
            &&& t[0].fence <= t[h].fence
            &&& u + 1 < tt.len() ==> t[h].fence <= tt[u + 1].fence
        }),
{
    reveal(root_cut);
    reveal(root_ok);
    let (top, count, w) = hub;
    let rs = roots(before, top);
    let p = rs[u];
    let t = table(before, p);
    let n = t.len() as int;
    let h = n / 2;
    let tt = table(before, top);
    let gs = groups(before, top);
    let ts = tables(before, top);
    let b = root_base(before, top, u);
    lemma_cut_kept(after, before, hub, u, m);
    lemma_tables(before, top, count, w);
    lemma_upper(before, top, count, w);
    lemma_root(before, top, count, w, u);
    assert(listed(before, top) == rs);
    assert(listed(after, top) =~= rs.insert(u + 1, m));
    assert(roots(after, top) == rs.insert(u + 1, m));
    let gs2 = cut_tables(gs, u, h);
    assert(gs[u] == listed(before, p));
    assert forall|v: int| 0 <= v < gs2.len() implies #[trigger] groups(after, top)[v] == gs2[v] by {
        if v < u {
            assert(table(after, rs[v]) == table(before, rs[v]));
        } else if v == u {
            assert(listed(after, p) =~= gs[u].take(h));
        } else if v == u + 1 {
            assert(listed(after, m) =~= gs[u].skip(h));
        } else {
            assert(table(after, rs[v - 1]) == table(before, rs[v - 1]));
        }
    }
    assert(groups(after, top) =~= gs2);
    lemma_flat_cut(gs, u, h);
    assert(dirs(after, top) == dirs(before, top));
    let ds = dirs(before, top);
    assert forall|k: int| 0 <= k < ts.len() implies #[trigger] tables(after, top)[k] == ts[k] by {
        assert(table(after, ds[k]) == table(before, ds[k]));
    }
    assert(tables(after, top) =~= ts);
    assert(heads(after, top) =~= heads(before, top).insert(u + 2, m));
    assert(hub_pages(after, top) =~= hub_pages(before, top).insert(u + 2, m));
    // The moved half's first fence lies between the roots'.
    assert(root_fine(before, p, u == 0));
    lemma_fine(before, p, u == 0);
    assert(t[0].fence <= t[h].fence);
    if u + 1 < tt.len() {
        lemma_root(before, top, count, w, u + 1);
        assert forall|k: int| 0 <= k < ts.len() implies #[trigger] ts[k].len() >= 1 by {
            lemma_directory(before, top, count, w, k);
        }
        let q = rs[u + 1];
        lemma_directory(before, top, count, w, b + n);
        lemma_flat_mono(ts, b + h, b + n);
        lemma_flat_bounds(ts, b + h);
        lemma_fence(before, p, h);
        lemma_fence(before, top, u + 1);
        assert(tt[u + 1] == entry_in(before, top, u + 1));
        let leaves = hub_fences(before, top);
        assert(fenced(leaves, hub_targets(before, top, w)));
        assert(leaves[flat_at(ts, b + h)] <= leaves[flat_at(ts, b + n)]);
    }
}

/// The roots of a hub [`root_cut`] are right.
#[verifier::rlimit(100)]
proof fn lemma_cut_roots<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), u: int, m: int)
    requires
        root_cut(after, before, hub, u, m),
    ensures
        root_ok(after, hub.0),
        directory_ok(after, hub.0),
{
    let (top, count, w) = hub;
    let rs = roots(before, top);
    let p = rs[u];
    let t = table(before, p);
    let n = t.len() as int;
    let h = n / 2;
    let f = t[h].fence;
    let tt = table(before, top);
    lemma_cut_kept(after, before, hub, u, m);
    lemma_cut_shape(after, before, hub, u, m);
    reveal(root_cut);
    reveal(root_ok);
    lemma_tables(before, top, count, w);
    lemma_upper(before, top, count, w);
    lemma_root(before, top, count, w, u);
    let tt2 = table(after, top);
    assert(root_fine(before, p, u == 0));
    lemma_fine(before, p, u == 0);
    assert forall|r: int| 0 <= r < t.len() implies table(after, #[trigger] t[r].leaf as int)[0].fence
        == table(before, t[r].leaf as int)[0].fence by {
        assert(t[r] == entry_in(before, p, r));
        assert(dirs(before, top)[root_base(before, top, u) + r] == t[r].leaf);
    }
    lemma_listing_kept(after, before, t, u == 0);
    lemma_listing_cut(after, t, u == 0, h);
    assert(t.len() <= DIRECTORY_MAX);
    assert(table(after, m).len() == n - h);
    assert(table(after, p).len() == h);
    assert(directory_ok(after, m));
    assert(directory_ok(after, p));
    assert forall|v: int| 0 <= v < count_of(word_of(after, top)) implies {
        let q = #[trigger] tt2[v].leaf as int;
        &&& directory_ok(after, q)
        &&& level_of(word_of(after, q)) == 1
        &&& root_fine(after, q, v == 0)
        &&& v > 0 ==> tt2[v].fence == table(after, q)[0].fence
    } by {
        let q = tt2[v].leaf as int;
        if v == u {
            assert(q == p);
            lemma_fine(after, p, u == 0);
        } else if v == u + 1 {
            assert(q == m);
            lemma_fine(after, m, false);
            assert(t.skip(h)[0] == t[h]);
        } else {
            let o = if v < u { v } else { v - 1 };
            lemma_cut_other(after, before, hub, u, m, o);
            assert(tt[o].leaf == rs[o]);
            assert(q == rs[o]);
        }
    }
    // The top's fences ascend.
    assert(root_fine(before, top, true)) by {
        assert forall|v: int| 0 <= v < count_of(word_of(before, top)) && (v > 0 || !true)
            implies #[trigger] table(before, top)[v].fence == table(before, table(before, top)[v].leaf as int)[0].fence by {}
    }
    lemma_fine(before, top, true);
    assert forall|v: int| 0 <= v < tt.len() implies table(after, #[trigger] tt[v].leaf as int)[0].fence
        == table(before, tt[v].leaf as int)[0].fence by {
        assert(tt[v].leaf == rs[v]);
        if v == u {
            assert(t.take(h)[0] == t[0]);
        }
    }
    lemma_listing_kept(after, before, tt, true);
    if u > 0 {
        assert(tt[u].fence == t[0].fence);
    }
    assert(t.skip(h)[0] == t[h]);
    lemma_listing_insert(after, tt, true, u + 1, listing(m, f));
    lemma_fine(after, top, true);
}

/// Root `o` of a hub [`root_cut`] at `u`, not the cut one, is right in its place after the cut.
#[verifier::rlimit(40)]
proof fn lemma_cut_other<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), u: int, m: int, o: int)
    requires
        root_cut(after, before, hub, u, m),
        0 <= o < roots(before, hub.0).len(),
        o != u,
    ensures
        directory_ok(after, roots(before, hub.0)[o]),
        level_of(word_of(after, roots(before, hub.0)[o])) == 1,
        root_fine(after, roots(before, hub.0)[o], o == 0),
        o > 0 ==> table(before, hub.0)[o].fence == table(after, roots(before, hub.0)[o])[0].fence,
{
    let (top, count, w) = hub;
    let rs = roots(before, top);
    let q = rs[o];
    let tq = table(before, q);
    lemma_cut_kept(after, before, hub, u, m);
    reveal(root_cut);
    reveal(root_ok);
    lemma_tables(before, top, count, w);
    lemma_root(before, top, count, w, o);
    assert(table(before, top)[o].leaf == q);
    assert(root_fine(before, q, o == 0));
    lemma_fine(before, q, o == 0);
    assert forall|r: int| 0 <= r < tq.len() implies table(after, #[trigger] tq[r].leaf as int)[0].fence
        == table(before, tq[r].leaf as int)[0].fence by {
        assert(tq[r] == entry_in(before, q, r));
        assert(dirs(before, top)[root_base(before, top, o) + r] == tq[r].leaf);
    }
    lemma_listing_kept(after, before, tq, o == 0);
    lemma_fine(after, q, o == 0);
}

/// A hub [`root_cut`] is right, holds the same directories, leaves and edges, has the cut root's
/// halves for roots, and grew by the new one.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_root_cut<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), u: int, m: int)
    requires
        root_cut(after, before, hub, u, m),
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_leaves(after, hub.0) == hub_leaves(before, hub.0),
        hub_edges(after, hub.0, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_fences(after, hub.0) == hub_fences(before, hub.0),
        tables(after, hub.0) == tables(before, hub.0),
        dirs(after, hub.0) == dirs(before, hub.0),
        roots(after, hub.0) == roots(before, hub.0).insert(u + 1, m),
        groups(after, hub.0) == cut_tables(groups(before, hub.0), u, (table(before, roots(before, hub.0)[u]).len() / 2) as int),
        level_of(word_of(after, hub.0)) == 2,
        count_of(word_of(after, hub.0)) == count_of(word_of(before, hub.0)) + 1,
        hub_grown(after, before, (hub.0, hub.0)),
{
    let (top, count, w) = hub;
    let p = roots(before, top)[u];
    let pages = hub_pages(before, top);
    lemma_cut_kept(after, before, hub, u, m);
    lemma_cut_shape(after, before, hub, u, m);
    lemma_cut_roots(after, before, hub, u, m);
    reveal(root_cut);
    lemma_tables(before, top, count, w);
    lemma_pages(before, top, count, w);
    lemma_upper(before, top, count, w);
    lemma_fresh_apart(before, hub, m);
    lemma_insert_distinct(pages, u + 2, m);
    lemma_rebuilt(after, before, hub, top);
    assert(pages[0] == top && pages[1 + u] == p);
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(pages, a as int)
        implies after.owned()[a] == before.owned()[a] by {
        if p <= a < p + PAGE {
            assert(in_pages(pages, a as int));
        }
        if top <= a < top + PAGE {
            assert(in_pages(pages, a as int));
        }
    }
    lemma_grown_in(after, before, (top, top), u + 2, m);
}

/// The path `new` from a path to a leaf under the cut root of a hub [`root_cut`]: below the cut it
/// keeps the root, from it on it moves to the new one.
pub(super) open spec fn path_cut(path: Path, new: Path, top: int, m: int) -> bool {
    let x = path.root.unwrap();
    let y = path.upper.unwrap();
    let h = x.2 / 2;
    &&& new.directory == path.directory
    &&& new.leaves == path.leaves
    &&& new.leaf == path.leaf
    &&& x.1 < h ==> new.upper == Some((top as u64, y.1, (y.2 + 1) as u32)) && new.root == Some((x.0, x.1, h))
    &&& x.1 >= h ==> new.upper == Some((top as u64, (y.1 + 1) as u32, (y.2 + 1) as u32))
        && new.root == Some((m as u64, (x.1 - h) as u32, (x.2 - h) as u32))
}

/// A path [`path_cut`] names the same leaf of the hub [`root_cut`], under a root with room.
#[verifier::rlimit(60)]
pub(super) proof fn lemma_cut_path<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), m: int, path: Path, new: Path)
    requires
        path_ok(before, hub.0, path),
        path.upper is Some,
        root_cut(after, before, hub, path_u(path), m),
        path_cut(path, new, hub.0, m),
    ensures
        path_ok(after, hub.0, new),
        path_pos(after, hub.0, new) == path_pos(before, hub.0, path),
        new.root is Some,
        new.root.unwrap().2 < DIRECTORY_MAX,
        entry_in(after, new.directory as int, new.leaf as int) == entry_in(before, path.directory as int, path.leaf as int),
{
    let (top, count, w) = hub;
    let u = path_u(path);
    let x = path.root.unwrap();
    let rs = roots(before, top);
    let p = rs[u];
    let t = table(before, p);
    let h = (t.len() / 2) as int;
    let gs = groups(before, top);
    lemma_root_cut(after, before, hub, u, m);
    lemma_cut_kept(after, before, hub, u, m);
    reveal(root_cut);
    lemma_tables(before, top, count, w);
    lemma_tables(after, top, count, w);
    lemma_root(before, top, count, w, u);
    let gs2 = cut_tables(gs, u, h);
    assert(gs2.take(u) =~= gs.take(u));
    assert(gs2.take(u + 1) =~= gs.take(u) + seq![gs[u].take(h)]);
    assert(gs.take(u + 1) =~= gs.take(u) + seq![gs[u]]);
    lemma_flat_bounds(gs2, u);
    assert(root_base(after, top, u) == root_base(before, top, u));
    assert(root_base(after, top, u + 1) == root_base(before, top, u) + h);
    assert(path_r(after, top, new) == path_r(before, top, path));
    let r = path_r(before, top, path);
    lemma_directory(before, top, count, w, r);
    let d = path.directory as int;
    assert(dirs(before, top)[r] == d);
    assert(table(after, d) == table(before, d));
    assert(table(after, d)[path.leaf as int] == table(before, d)[path.leaf as int]);
    assert(count_of(word_of(after, d)) == count_of(word_of(before, d)));
    assert(x.2 == t.len());
    let y = new.root.unwrap();
    assert(count_of(word_of(after, y.0 as int)) == table(after, y.0 as int).len());
    assert(path_ok(after, top, new));
}

/// A write only to the page at `p` keeps the graph's page at `q`, apart from it.
pub(in crate::bucket) proof fn lemma_page_beside<M: Memory>(after: &Store<M>, before: &Store<M>, p: int, q: int)
    requires
        only_page(after, before, p),
        page_ok(before, q),
        p + PAGE <= q || q + PAGE <= p,
    ensures
        page_kept(after, before, q, Set::empty()),
        page_ok(after, q),
{
    assert forall|a: nat| q <= a < q + PAGE implies #[trigger] after.owned().contains_key(a) by {
        assert(before.owned().dom().contains(a));
        assert(after.owned().dom().contains(a));
    }
    assert forall|a: nat| q <= a < q + PAGE implies #[trigger] after.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
        assert(before.owned().contains_key(a));
    }
    assert forall|a: nat| q <= a < q + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(before.owned().dom().contains(a));
    }
}

/// What a root of a right hub under a level-2 top leaves after a fresh page at `m` is taken
/// (`taken`) and the root cut into it (`cut`): the top as it was, and the moved half's first
/// fence where the cut was.
pub(super) proof fn lemma_cut_top<M: Memory>(cut: &Store<M>, taken: &Store<M>, before: &Store<M>, hub: (int, int, int), u: int, m: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        level_of(word_of(before, hub.0)) == 2,
        0 <= u < count_of(word_of(before, hub.0)),
        fresh_page(taken, before, m),
        cut.owned().dom() == taken.owned().dom(),
        forall|a: nat| #[trigger] taken.owned().contains_key(a) && !(roots(before, hub.0)[u] <= a < roots(before, hub.0)[u] + PAGE)
            && !(m <= a < m + PAGE) ==> cut.owned()[a] == taken.owned()[a],
        table(before, roots(before, hub.0)[u]).len() >= 2,
        table(cut, m) == table(before, roots(before, hub.0)[u]).skip((table(before, roots(before, hub.0)[u]).len() / 2) as int),
    ensures
        page_ok(cut, hub.0),
        page_ok(cut, m),
        word_of(cut, hub.0) == word_of(before, hub.0),
        table(cut, hub.0) == table(before, hub.0),
        word_of(cut, entry_spec(m, 0)) == table(before, roots(before, hub.0)[u])[(table(before, roots(before, hub.0)[u]).len() / 2) as int].fence,
{
    let (top, count, w) = hub;
    let p = roots(before, top)[u];
    let pages = hub_pages(before, top);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_upper(before, top, count, w);
    lemma_fresh_apart(before, hub, m);
    assert(pages[0] == top && pages[1 + u] == p);
    assert(pages[0] != pages[1 + u]);
    lemma_root(before, top, count, w, u);
    lemma_fresh_kept(taken, before, m, top);
    lemma_pages_apart(top, p);
    lemma_pages_apart(top, m);
    assert forall|a: nat| top <= a < top + PAGE implies #[trigger] cut.owned().contains_key(a) by {
        assert(taken.owned().dom().contains(a));
    }
    assert forall|a: nat| top <= a < top + PAGE implies #[trigger] cut.owned()[a] == taken.owned()[a] by {
        assert(taken.owned().dom().contains(a));
        assert(taken.owned().contains_key(a));
    }
    assert(page_kept(cut, taken, top, Set::empty()));
    lemma_kept_twice(cut, taken, before, top);
    lemma_directory_kept(cut, before, top);
    assert forall|a: nat| m <= a < m + PAGE implies #[trigger] cut.owned().dom().contains(a) by {
        assert(taken.owned().dom().contains(a));
    }
    lemma_entry_place(m, 0);
    lemma_fence(cut, m, 0);
    let t = table(before, p);
    assert(table(cut, m).len() == t.len() - (t.len() / 2) as int);
    assert(table(cut, m)[0] == entry_in(cut, m, 0));
}

/// A fresh page at `m` taken (`taken`), root `u` of a right hub under a level-2 top with room cut
/// into it (`cut`), and the top listing it after the root (`after`), leave the hub [`root_cut`].
pub(super) proof fn lemma_root_cut_made<M: Memory>(after: &Store<M>, cut: &Store<M>, taken: &Store<M>, before: &Store<M>, hub: (int, int, int), u: int, m: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        level_of(word_of(before, hub.0)) == 2,
        0 <= u < count_of(word_of(before, hub.0)) < DIRECTORY_MAX,
        table(before, roots(before, hub.0)[u]).len() >= 2,
        fresh_page(taken, before, m),
        cut.owned().dom() == taken.owned().dom(),
        forall|a: nat| #[trigger] taken.owned().contains_key(a) && !(roots(before, hub.0)[u] <= a < roots(before, hub.0)[u] + PAGE)
            && !(m <= a < m + PAGE) ==> cut.owned()[a] == taken.owned()[a],
        table(cut, roots(before, hub.0)[u]) == table(before, roots(before, hub.0)[u]).take((table(before, roots(before, hub.0)[u]).len() / 2) as int),
        table(cut, m) == table(before, roots(before, hub.0)[u]).skip((table(before, roots(before, hub.0)[u]).len() / 2) as int),
        level_of(word_of(cut, roots(before, hub.0)[u])) == 1,
        level_of(word_of(cut, m)) == 1,
        page_ok(cut, roots(before, hub.0)[u]),
        only_page(after, cut, hub.0),
        table(after, hub.0) == table(cut, hub.0).insert(u + 1, listing(m, word_of(cut, entry_spec(m, 0)))),
        level_of(word_of(after, hub.0)) == 2,
    ensures
        root_cut(after, before, hub, u, m),
{
    reveal(root_cut);
    let (top, count, w) = hub;
    let p = roots(before, top)[u];
    let t = table(before, p);
    let pages = hub_pages(before, top);
    lemma_cut_top(cut, taken, before, hub, u, m);
    lemma_pages(before, top, count, w);
    lemma_upper(before, top, count, w);
    lemma_root(before, top, count, w, u);
    lemma_fresh_apart(before, hub, m);
    assert(pages[0] == top && pages[1 + u] == p);
    assert(pages[0] != pages[1 + u]);
    lemma_pages_apart(top, p);
    lemma_pages_apart(top, m);
    assert(t.len() <= DIRECTORY_MAX);
    assert(table(cut, p).len() == count_of(word_of(cut, p)));
    assert(table(cut, m).len() == count_of(word_of(cut, m)));
    lemma_page_beside(after, cut, top, p);
    lemma_page_beside(after, cut, top, m);
    lemma_directory_kept(after, cut, p);
    lemma_directory_kept(after, cut, m);
    assert forall|a: nat| top <= a < top + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(cut.owned().dom().contains(a));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies after.owned().contains_key(a) by {
        assert(taken.owned().contains_key(a));
        assert(cut.owned().dom().contains(a));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(p <= a < p + PAGE) && !(top <= a < top + PAGE)
        implies after.owned()[a] == before.owned()[a] by {
        assert(taken.owned().contains_key(a));
        assert(cut.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) implies m <= a < m + PAGE by {
        assert(cut.owned().dom().contains(a));
        assert(taken.owned().contains_key(a));
    }
}

} // verus!
