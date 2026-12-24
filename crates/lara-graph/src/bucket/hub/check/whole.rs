//! What a right hub gives [`super::hub_checked`] at each step: its pages are apart, its top is
//! free to take, and what is left of its pages stays free after the top and the directories.

use super::*;
use crate::bucket::BODY;
use crate::store::memory::Memory;
use crate::store::{Marks, PAGE, Store};

verus! {

/// The pages of the hub under `top` past its top: its roots and directories, then its leaves'.
pub(super) open spec fn below<M: Memory>(store: &Store<M>, top: int) -> Seq<int> {
    mids(store, top) + leaf_pages(hub_leaves(store, top))
}

/// The first of [`below`] a step may find taken: the leaf whose page holds a nook top.
pub(super) open spec fn nook_skip(top: int) -> int {
    if top % PAGE as int == BODY { 1 } else { 0 }
}

/// A right directory on an aligned page lists its entries on a page of the graph's.
proof fn lemma_lists<M: Memory>(store: &Store<M>, d: int)
    requires
        directory_ok(store, d),
        d % PAGE as int == 0,
    ensures
        page_ok(store, d),
        lists(store, d),
{
    if in_extent(d) {
        lemma_extent_apart(d);
    }
    let n = count_of(word_of(store, d)) as int;
    assert(dir_max(d) == DIRECTORY_MAX);
    assert(DIRECTORY_HEADER + ENTRY * n <= PAGE) by (nonlinear_arith)
        requires n <= DIRECTORY_MAX, DIRECTORY_MAX <= 335;
    assert forall|a: nat| d <= a < d + DIRECTORY_HEADER + ENTRY * n implies #[trigger] store.owned().dom().contains(a) by {}
}

/// The shape of a right hub: its pages are its top then [`below`], those apart; its leaves are
/// its directories', ranged, holding `count` edges; and its roots and directories are fine.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_hub_shape<M: Memory>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
        0 <= top,
    ensures
        hub_pages(store, top) == seq![top] + below(store, top),
        hub_leaves(store, top) == leaves_of(store, dirs(store, top)),
        apart(below(store, top)),
        hub_leaves(store, top).len() > 0,
        ranged(store, hub_leaves(store, top), width),
        edges_in(store, hub_leaves(store, top), width).len() == count,
        dirs_fine(store, top),
        level_of(word_of(store, top)) == 0 ==> mids(store, top).len() == 0,
{
    reveal(root_ok);
    let (hs, ds, ls) = (heads(store, top), dirs(store, top), hub_leaves(store, top));
    let level = level_of(word_of(store, top));
    let pages = hub_pages(store, top);
    let ms = mids(store, top);
    let lp = leaf_pages(ls);
    assert(tables(store, top) =~= tables_of(store, ds));
    assert(ls == leaves_of(store, ds));
    assert(ls.map_values(|e: Entry| e.leaf as int) =~= lp);
    assert((hs + ds)[0] == top);
    assert(hs + ds =~= seq![top] + ms);
    assert(pages =~= seq![top] + below(store, top));
    lemma_pages_placed(store, top);
    lemma_pages(store, top, count, width);
    let q = below(store, top);
    assert forall|i: int| 0 <= i < q.len() implies 0 <= #[trigger] q[i] && q[i] % PAGE as int == 0 by {
        let h = i + 1;
        assert(pages[h] == q[i]);
        if h < hs.len() {
            assert(level == 2);
            assert(hs[h] == listed(store, top)[h - 1]);
            assert(listed(store, top)[h - 1] == table(store, top)[h - 1].leaf as int);
        } else if h < hs.len() + ds.len() {
            let r = h - hs.len();
            assert(directory_of(store, top, r) == pages[dir_at(store, top, r)]);
            assert(ds[r] % PAGE as int == 0);
        } else {
            let j = h - hs.len() - ds.len();
            assert(ls[j].leaf == pages[leaf_at(store, top, j)]);
            assert(leaf_ok(store, ls[j], width));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < q.len() implies #[trigger] q[i] != #[trigger] q[j] by {
        assert(pages[i + 1] == q[i] && pages[j + 1] == q[j]);
    }
    assert(hub_fences(store, top).len() == ls.len());
    assert forall|a: int, b: int| 0 <= a <= b < ls.len() implies #[trigger] ls[a].fence <= #[trigger] ls[b].fence by {
        assert(hub_fences(store, top)[a] <= hub_fences(store, top)[b]);
    }
    assert forall|j: int, x: u32| 0 <= j < ls.len() && #[trigger] targets_of(store, ls[j], width).contains(x) implies {
        &&& ls[j].fence <= x
        &&& j + 1 < ls.len() ==> x <= ls[j + 1].fence
    } by {
        assert(hub_targets(store, top, width)[j] == targets_of(store, ls[j], width));
        assert(hub_targets(store, top, width)[j].contains(x));
    }
    assert(ls.map_values(|e: Entry| leaf_edges(store, e, width)) =~= ls.map_values(|e: Entry| leaf_edges(store, e, width)));
    assert(hub_edges(store, top, width) == edges_in(store, ls, width));
    if level == 1 {
        assert forall|k: int| 0 <= k < listed(store, top).len() implies lists_at(store, #[trigger] listed(store, top)[k], 0) by {
            assert(listed(store, top)[k] == ds[k]);
            lemma_lists(store, ds[k]);
        }
    }
    if level == 2 {
        assert forall|u: int| 0 <= u < listed(store, top).len() implies {
            &&& lists_at(store, #[trigger] listed(store, top)[u], 1)
            &&& root_fine(store, listed(store, top)[u], u == 0)
        } by {
            assert(listed(store, top)[u] == table(store, top)[u].leaf as int);
            lemma_lists(store, listed(store, top)[u]);
        }
        assert forall|k: int| 0 <= k < groups(store, top).flatten().len()
            implies lists_at(store, #[trigger] groups(store, top).flatten()[k], 0) by {
            assert(groups(store, top).flatten()[k] == ds[k]);
            lemma_lists(store, ds[k]);
        }
        assert forall|r: int| 0 <= r < count_of(word_of(store, top)) && (r > 0 || !true)
            implies #[trigger] table(store, top)[r].fence == table(store, table(store, top)[r].leaf as int)[0].fence by {
            let p = table(store, top)[r].leaf as int;
            assert(p == table(store, top)[r].leaf as int);
        }
    }
}

/// A right hub whose pages are free can have its top taken, and [`below`] is free.
pub(super) proof fn lemma_top_left<M: Memory>(store: &Store<M>, top: int, count: int, width: int, marks: Marks)
    requires
        hub_ok(store, top, count, width),
        0 <= top,
        forall|x: int| #[trigger] in_pages(hub_pages(store, top), x) ==> marks.free_at(x),
    ensures
        top_left(store, top, marks),
        free_from(below(store, top), 0, marks),
{
    lemma_hub_shape(store, top, count, width);
    let pages = hub_pages(store, top);
    let q = below(store, top);
    let ls = hub_leaves(store, top);
    assert forall|i: int, x: int| 0 <= i < q.len() && #[trigger] in_page(q[i], x) implies marks.free_at(x) by {
        assert(pages[i + 1] == q[i]);
        assert(in_pages(pages, x));
    }
    assert(pages[0] == top);
    let (start, len) = top_span(top);
    if top % PAGE as int == BODY {
        lemma_not_extent(top);
        let l0 = ls[0].leaf as int;
        assert(leaf_ok(store, ls[0], width));
        assert(mids(store, top).len() == 0);
        assert(q[0] == l0);
        assert forall|x: int| start <= x < start + len implies #[trigger] marks.free_at(x) by {
            assert(in_page(q[0], x));
        }
    } else {
        if in_extent(top) {
            lemma_extent_apart(top);
        } else if top % PAGE as int != 0 {
            assert(!directory_ok(store, top));
        }
        assert forall|x: int| start <= x < start + len implies #[trigger] marks.free_at(x) by {
            assert(page_start(pages[0]) <= x < page_end(pages[0]));
            assert(in_pages(pages, x));
        }
    }
}

/// [`below`] stays free, past the nook's leaf, once just the top's bytes are taken.
pub(super) proof fn lemma_topped<M: Memory>(store: &Store<M>, top: int, count: int, width: int, before: Marks, now: Marks)
    requires
        hub_ok(store, top, count, width),
        0 <= top,
        free_from(below(store, top), 0, before),
        after(now, before),
        forall|x: int| #[trigger] fresh(before, now, x) ==> top_span(top).0 <= x < top_span(top).0 + top_span(top).1,
    ensures
        free_from(below(store, top), nook_skip(top), now),
{
    lemma_hub_shape(store, top, count, width);
    let pages = hub_pages(store, top);
    let q = below(store, top);
    let ls = hub_leaves(store, top);
    let (start, len) = top_span(top);
    assert(pages[0] == top);
    assert forall|i: int, x: int| nook_skip(top) <= i < q.len() && #[trigger] in_page(q[i], x) implies now.free_at(x) by {
        assert(before.free_at(x));
        if now.taken(x / 16) {
            assert(fresh(before, now, x));
            assert(pages[i + 1] == q[i]);
            if top % PAGE as int == 0 {
                lemma_page_apart(top, q[i], x);
            } else if top % PAGE as int == BODY {
                assert(mids(store, top).len() == 0);
                assert(q[0] == ls[0].leaf as int);
                lemma_page_apart(q[0], q[i], x);
            } else {
                assert(directory_ok(store, top));
                assert(in_extent(top));
                assert(mids(store, top).len() == 0);
                assert(q[i] == ls[i].leaf as int);
                assert(off_page(top - top % 16, page_end(top), ls[i].leaf as int));
            }
        }
    }
}

/// Taking a right hub's top, then just its roots and directories, then just its leaves,
/// takes just its pages.
pub(super) proof fn lemma_hub_only<M: Memory>(store: &Store<M>, top: int, count: int, width: int, m: (Marks, Marks, Marks, Marks))
    requires
        hub_ok(store, top, count, width),
        0 <= top,
        after(m.1, m.0),
        after(m.2, m.1),
        after(m.3, m.2),
        forall|x: int| #[trigger] fresh(m.0, m.1, x) ==> top_span(top).0 <= x < top_span(top).0 + top_span(top).1,
        only(mids(store, top), m.1, m.2),
        only(leaf_pages(hub_leaves(store, top)), m.2, m.3),
    ensures
        only(hub_pages(store, top), m.0, m.3),
{
    let (m0, m1, m2, m3) = m;
    lemma_hub_shape(store, top, count, width);
    let pages = hub_pages(store, top);
    let q = below(store, top);
    let ls = hub_leaves(store, top);
    lemma_only_join(mids(store, top), leaf_pages(ls), m1, m2, m3);
    m0.lemma_len();
    assert(pages[0] == top);
    let (start, len) = top_span(top);
    assert forall|x: int| #[trigger] fresh(m0, m3, x) implies in_pages(pages, x) by {
        assert(0 <= x / 16 < m0.len() / 16) by (nonlinear_arith)
            requires 0 <= x < m0.len(), m0.len() % 16 == 0;
        if m1.taken(x / 16) {
            assert(fresh(m0, m1, x));
            assert(start <= x < start + len);
            if top % PAGE as int == BODY {
                lemma_not_extent(top);
                assert(leaf_ok(store, ls[0], width));
                assert(mids(store, top).len() == 0);
                assert(q[0] == ls[0].leaf as int);
                assert(pages[1] == q[0]);
                if x < top {
                    assert(page_start(pages[1]) <= x < page_end(pages[1]));
                } else {
                    assert(page_start(pages[0]) <= x < page_end(pages[0]));
                }
            } else {
                if in_extent(top) {
                    lemma_extent_apart(top);
                } else if top % PAGE as int != 0 {
                    assert(!directory_ok(store, top));
                }
                assert(page_start(pages[0]) <= x < page_end(pages[0]));
            }
        } else {
            assert(fresh(m1, m3, x));
            let i = choose|i: int| 0 <= i < q.len() && page_start(#[trigger] q[i]) <= x < page_end(q[i]);
            assert(pages[i + 1] == q[i]);
        }
    }
}

} // verus!
