//! Lemmas for gathering two directories of a hub under a root at its top: the second's entries
//! copied after the first's, and the root no longer listing the second. The hub keeps its leaves,
//! edges and fences, and lists every page but the second directory's.

use super::Entry;
use super::joined::{lemma_flat_join, lemma_remove_distinct};
use super::model::*;
use super::regroup::lemma_pages_apart;
use super::shape::*;
use crate::bucket::hub::fence::{fence_of, fences_ascend};
use crate::bucket::search::word_of;
use crate::bucket::{DIRECTORY_MAX, ENTRY};
use crate::store::le::{lemma_u32, u32_bytes};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of, lemma_inside, lemma_outside, owned, placed_map};
use vstd::prelude::*;

verus! {

/// The `ab.1` entries of the directory at `pages.1` copied after the `ab.0` of the directory at
/// `pages.0` (`moved`), then its header rewritten to count them all at level 0 (`after`): it
/// lists both, and only its page changed.
pub(super) proof fn lemma_entries_appended<M: Memory>(after: &Store<M>, before: &Store<M>, pages: (int, int), ab: (int, int), moved: Map<nat, u8>)
    requires
        page_ok(before, pages.0),
        page_ok(before, pages.1),
        pages.0 != pages.1,
        count_of(word_of(before, pages.0)) == ab.0,
        count_of(word_of(before, pages.1)) == ab.1,
        1 <= ab.0,
        0 <= ab.1,
        ab.0 + ab.1 <= DIRECTORY_MAX,
        moved == placed_map(before.owned(), entry_spec(pages.0, ab.0),
            bytes_of(before.owned(), entry_spec(pages.1, 0) as nat, (ENTRY * ab.1) as nat)),
        after.owned() == placed_map(moved, pages.0, u32_bytes(header_word((ab.0 + ab.1) as u32, 0))),
    ensures
        table(after, pages.0) == table(before, pages.0) + table(before, pages.1),
        level_of(word_of(after, pages.0)) == 0,
        after.owned().dom() == before.owned().dom(),
        forall|a: nat| #[trigger] before.owned().contains_key(a) && !(pages.0 <= a < pages.0 + PAGE)
            ==> after.owned()[a] == before.owned()[a],
{
    let (d, m) = pages;
    let (a, b) = ab;
    let m0 = before.owned();
    let data = bytes_of(m0, entry_spec(m, 0) as nat, (ENTRY * b) as nat);
    lemma_pages_apart(d, m);
    lemma_u32();
    let wd = header_word((a + b) as u32, 0);
    assert(u32_bytes(wd).len() == 4);
    lemma_header_word((a + b) as u32, 0);
    lemma_entry_place(d, a + b - 1);
    if b > 0 {
        lemma_entry_place(m, b - 1);
    }
    assert(owned(moved, d, 4)) by {
        assert forall|x: int| d <= x < d + 4 implies #[trigger] moved.dom().contains(x as nat) by {
            assert(m0.dom().contains(x as nat));
        }
    }
    lemma_header_written(after, moved, d, wd);
    let t = table(before, d) + table(before, m);
    assert forall|i: int| 0 <= i < a + b implies #[trigger] entry_in(after, d, i) == t[i] by {
        let x = entry_spec(d, i);
        lemma_entry_place(d, i);
        assert(owned(moved, x, ENTRY as int)) by {
            assert forall|y: int| x <= y < x + ENTRY implies #[trigger] moved.dom().contains(y as nat) by {
                assert(m0.dom().contains(y as nat));
            }
        }
        lemma_outside(moved, d, u32_bytes(wd), x, ENTRY as int);
        if i < a {
            lemma_outside(m0, entry_spec(d, a), data, x, ENTRY as int);
        } else {
            let j = i - a;
            lemma_entry_place(m, j);
            assert(data.len() == ENTRY * b);
            lemma_inside(m0, entry_spec(d, a), data, ENTRY * j, ENTRY as int);
            assert(x == entry_spec(d, a) + ENTRY * j);
            assert(data.subrange(ENTRY * j, ENTRY * j + ENTRY) =~= bytes_of(m0, entry_spec(m, j) as nat, ENTRY as nat));
        }
    }
    assert(table(after, d) =~= t);
    assert(after.owned().dom() =~= m0.dom());
    assert forall|x: nat| #[trigger] m0.contains_key(x) && !(d <= x < d + PAGE)
        implies after.owned()[x] == m0[x] by {
        assert(moved[x] == m0[x]);
    }
}

/// What [`lemma_gathered`] asks: directories `k` and `k + 1` of a right hub under a root at its
/// top, listing at most a directory of leaves between them; the first lists both's entries, the
/// root no longer lists the second, and only their pages changed.
pub(super) open spec fn gathered<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), k: int) -> bool {
    let top = hub.0;
    let (d0, d1) = (dirs(before, top)[k], dirs(before, top)[k + 1]);
    &&& hub_ok(before, top, hub.1, hub.2)
    &&& level_of(word_of(before, top)) == 1
    &&& 0 <= k
    &&& k + 1 < count_of(word_of(before, top))
    &&& table(before, d0).len() + table(before, d1).len() <= DIRECTORY_MAX
    &&& table(after, top) == table(before, top).remove(k + 1)
    &&& level_of(word_of(after, top)) == 1
    &&& table(after, d0) == table(before, d0) + table(before, d1)
    &&& level_of(word_of(after, d0)) == 0
    &&& after.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(top <= a < top + PAGE)
        && !(d0 <= a < d0 + PAGE) ==> after.owned()[a] == before.owned()[a]
}

/// A page of a hub that is neither of two pages it lists is kept when only those changed.
proof fn lemma_other_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), k: int, j: int)
    requires
        gathered(after, before, hub, k),
        0 <= j < hub_pages(before, hub.0).len(),
        hub_pages(before, hub.0)[j] != hub.0,
        hub_pages(before, hub.0)[j] != dirs(before, hub.0)[k],
    ensures
        page_kept(after, before, hub_pages(before, hub.0)[j], Set::empty()),
{
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    let d0 = dirs(before, top)[k];
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, k);
    lemma_page_ok(before, top, count, w, j);
    assert(pages[0] == top);
    assert(pages[dir_at(before, top, k)] == d0);
    assert forall|a: nat| pages[j] <= a < pages[j] + PAGE && !Set::<nat>::empty().contains(a)
        implies after.owned().contains_key(a) && #[trigger] after.owned()[a] == before.owned()[a] by {
        if top <= a < top + PAGE {
            lemma_page_apart(pages[j], top, a as int);
        }
        if d0 <= a < d0 + PAGE {
            lemma_page_apart(pages[j], d0, a as int);
        }
        assert(before.owned().dom().contains(a));
    }
}

/// After [`gathered`], the hub's directories and tables.
#[verifier::rlimit(40)]
proof fn lemma_gathered_tables<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), k: int)
    requires
        gathered(after, before, hub, k),
    ensures
        ({
            let top = hub.0;
            let (ds, ts) = (dirs(before, top), tables(before, top));
            &&& dirs(after, top) == ds.remove(k + 1)
            &&& tables(after, top) == ts.update(k, ts[k] + ts[k + 1]).remove(k + 1)
            &&& heads(after, top) == heads(before, top)
            &&& forall|i: int| 0 <= i < ds.len() && i != k
                ==> page_kept(after, before, #[trigger] ds[i], Set::empty())
        }),
{
    let (top, count, w) = hub;
    let (ds, ts) = (dirs(before, top), tables(before, top));
    let pages = hub_pages(before, top);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    assert(heads(before, top) =~= seq![top]);
    assert(roots(after, top) =~= seq![top]);
    assert(heads(after, top) =~= seq![top]);
    assert(ds =~= listed(before, top));
    assert(dirs(after, top) =~= ds.remove(k + 1));
    assert forall|i: int| 0 <= i < ds.len() && i != k implies page_kept(after, before, #[trigger] ds[i], Set::empty()) by {
        assert(pages[dir_at(before, top, i)] == ds[i]);
        assert(pages[dir_at(before, top, k)] == ds[k]);
        lemma_other_kept(after, before, hub, k, dir_at(before, top, i));
    }
    let t2 = ts.update(k, ts[k] + ts[k + 1]).remove(k + 1);
    assert forall|i: int| 0 <= i < t2.len() implies #[trigger] tables(after, top)[i] == t2[i] by {
        if i < k {
            lemma_directory(before, top, count, w, i);
            lemma_directory_kept(after, before, ds[i]);
        } else if i == k {
            lemma_directory(before, top, count, w, k);
            lemma_directory(before, top, count, w, k + 1);
        } else {
            lemma_directory(before, top, count, w, i + 1);
            lemma_directory_kept(after, before, ds[i + 1]);
        }
    }
    assert(tables(after, top) =~= t2);
}

/// After [`gathered`], the root and its directories are right.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_gathered_root<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), k: int)
    requires
        gathered(after, before, hub, k),
    ensures
        root_ok(after, hub.0),
        directory_ok(after, hub.0),
{
    reveal(root_ok);
    let (top, count, w) = hub;
    let (ds, ts) = (dirs(before, top), tables(before, top));
    let n = count_of(word_of(before, top)) as int;
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_root(before, top, count, w, 0);
    lemma_gathered_tables(after, before, hub, k);
    lemma_directory(before, top, count, w, k);
    lemma_directory(before, top, count, w, k + 1);
    let d0 = ds[k];
    let pages = hub_pages(before, top);
    assert(pages[0] == top);
    assert(pages[dir_at(before, top, k)] == d0);
    assert(top != d0);
    assert(page_ok(after, top) && page_ok(after, d0)) by {
        assert forall|a: nat| top <= a < top + PAGE implies #[trigger] after.owned().dom().contains(a) by {
            assert(before.owned().dom().contains(a));
        }
        assert forall|a: nat| d0 <= a < d0 + PAGE implies #[trigger] after.owned().dom().contains(a) by {
            assert(before.owned().dom().contains(a));
        }
    }
    assert(count_of(word_of(after, top)) == n - 1) by {
        assert(table(after, top).len() == n - 1);
    }
    assert(count_of(word_of(after, d0)) == ts[k].len() + ts[k + 1].len()) by {
        assert(table(after, d0).len() == ts[k].len() + ts[k + 1].len());
    }
    let ds2 = dirs(after, top);
    assert forall|i: int| 0 <= i < ds2.len() implies {
        &&& directory_ok(after, #[trigger] ds2[i])
        &&& level_of(word_of(after, ds2[i])) == 0
    } by {
        if i != k {
            let j = if i < k { i } else { i + 1 };
            assert(ds2[i] == ds[j]);
            lemma_directory(before, top, count, w, j);
            lemma_directory_kept(after, before, ds[j]);
        }
    }
    let (t, t2) = (table(before, top), table(after, top));
    assert forall|j: int| 0 <= j < n - 1 && j > 0
        implies #[trigger] t2[j].fence == table(after, t2[j].leaf as int)[0].fence by {
        let i = if j <= k { j } else { j + 1 };
        assert(t2[j] == t[i]);
        assert(t[i].leaf == ds[i]);
        assert(t[i].fence == table(before, ds[i])[0].fence);
        if i != k {
            lemma_directory(before, top, count, w, i);
            lemma_directory_kept(after, before, ds[i]);
        } else {
            assert(table(after, d0)[0] == table(before, d0)[0]);
        }
    }
    assert(fences_ascend(after, top, n - 1)) by {
        assert forall|a: int, c: int| 0 <= a <= c < n - 1 implies
            #[trigger] fence_of(after, top, a) <= #[trigger] fence_of(after, top, c) by {
            let (x, y) = (if a <= k { a } else { a + 1 }, if c <= k { c } else { c + 1 });
            lemma_entry_place(top, a);
            lemma_entry_place(top, c);
            lemma_entry_place(top, x);
            lemma_entry_place(top, y);
            lemma_fence(after, top, a);
            lemma_fence(after, top, c);
            lemma_fence(before, top, x);
            lemma_fence(before, top, y);
            assert(fence_of(after, top, a) == t2[a].fence && t2[a] == t[x]);
            assert(fence_of(after, top, c) == t2[c].fence && t2[c] == t[y]);
            assert(fence_of(before, top, x) <= fence_of(before, top, y));
        }
    }
    assert(t2[0] == t[0]);
}

/// Gathering directories `k` and `k + 1` ([`gathered`]) leaves the hub right, with the same
/// leaves and edges, and lists every page but the second directory's.
#[verifier::rlimit(60)]
pub(super) proof fn lemma_gathered<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), k: int)
    requires
        gathered(after, before, hub, k),
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_leaves(after, hub.0) == hub_leaves(before, hub.0),
        hub_edges(after, hub.0, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_pages(after, hub.0) == hub_pages(before, hub.0).remove(k + 2),
        hub_pages(before, hub.0)[k + 2] == dirs(before, hub.0)[k + 1],
        k + 2 < hub_pages(before, hub.0).len(),
        hub_frame(after, before, hub.0),
{
    let (top, count, w) = hub;
    let (ds, ts) = (dirs(before, top), tables(before, top));
    let pages = hub_pages(before, top);
    let leaves = hub_leaves(before, top);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_gathered_tables(after, before, hub, k);
    lemma_gathered_root(after, before, hub, k);
    lemma_flat_join(ts, k);
    assert(hub_leaves(after, top) == leaves);
    assert(pages[dir_at(before, top, k + 1)] == ds[k + 1]);
    assert(pages[dir_at(before, top, k)] == ds[k]);
    assert forall|i: int| 0 <= i < leaves.len() implies {
        &&& #[trigger] leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w)
        &&& leaf_ok(after, leaves[i], w)
    } by {
        let j = leaf_at(before, top, i);
        assert(pages[j] == leaves[i].leaf);
        assert(leaf_ok(before, leaves[i], w));
        lemma_other_kept(after, before, hub, k, j);
        lemma_leaf_kept(after, before, leaves[i], w);
    }
    assert forall|i: int| 0 <= i < leaves.len() implies leaf_ok(after, #[trigger] hub_leaves(after, top)[i], w) by {
        assert(leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w));
    }
    assert(leaves.map_values(|e: Entry| leaf_edges(after, e, w)) =~= leaves.map_values(|e: Entry| leaf_edges(before, e, w)));
    assert(hub_targets(after, top, w) =~= hub_targets(before, top, w));
    assert(hub_fences(after, top) =~= hub_fences(before, top));
    assert(hub_pages(after, top) =~= pages.remove(k + 2));
    lemma_remove_distinct(pages, k + 2);
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(pages, a as int)
        implies after.owned()[a] == before.owned()[a] by {
        if top <= a < top + PAGE {
            assert(in_pages(pages, a as int));
        }
        if ds[k] <= a < ds[k] + PAGE {
            assert(in_pages(pages, a as int));
        }
    }
}

} // verus!
