//! Checking a hub where its head says it is, for an open that takes nothing on trust: its pages
//! are the graph's and apart from all taken before, which they take, its directories send each
//! target to the right leaf, and its leaves are right and hold as many edges as the head counts.

use super::rise::room;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Entry, header};
use crate::bucket::seat::{extent_size, is_extent};
use crate::bucket::{BODY, DIRECTORY_MAX};
use crate::edge::Width;
use crate::store::memory::Memory;
use crate::store::{Marks, PAGE, Store};
use alloc::vec::Vec;

mod leaves;

#[cfg(verus_keep_ghost)]
verus! {

/// Byte `x` is one of those the graph holds for the hub page at `p`.
pub(in crate::bucket) open spec fn in_page(p: int, x: int) -> bool {
    page_start(p) <= x < page_end(p)
}

/// The unit of byte `x`, which `before` covers, was free in `before` and is taken in `now`.
pub(in crate::bucket) open spec fn fresh(before: Marks, now: Marks, x: int) -> bool {
    &&& 0 <= x < before.len()
    &&& !before.taken(x / 16)
    &&& now.taken(x / 16)
}

/// `pages` are apart, and the units of their bytes were free in `before` and are taken in
/// `now`.
pub(in crate::bucket) open spec fn kept(pages: Seq<int>, before: Marks, now: Marks) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < pages.len() ==> #[trigger] pages[i] != #[trigger] pages[j]
    &&& forall|i: int, x: int| 0 <= i < pages.len() && #[trigger] in_page(pages[i], x) ==> fresh(before, now, x)
}

/// `now` took more than `before`, both covering as many bytes.
pub(in crate::bucket) open spec fn after(now: Marks, before: Marks) -> bool {
    &&& now.grew(&before)
    &&& now.len() == before.len()
}

/// The exec directories are the model's.
pub(in crate::bucket) open spec fn same(v: Seq<u64>, s: Seq<int>) -> bool {
    &&& v.len() == s.len()
    &&& forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] as int == s[i]
}

/// The directory at `d` is right and the graph's, entries and all.
pub(in crate::bucket) open spec fn lists<M: Memory>(store: &Store<M>, d: int) -> bool {
    &&& directory_ok(store, d)
    &&& store.owns(d, DIRECTORY_HEADER + ENTRY * count_of(word_of(store, d)))
    &&& d + DIRECTORY_HEADER + ENTRY * count_of(word_of(store, d)) <= u64::MAX
}

/// The directory at `d` is a page of the graph's at `level`.
pub(in crate::bucket) open spec fn lists_at<M: Memory>(store: &Store<M>, d: int, level: u8) -> bool {
    &&& lists(store, d)
    &&& page_ok(store, d)
    &&& level_of(word_of(store, d)) == level
}

/// The targets of the leaf of `e`, with values of `width` bytes.
pub(in crate::bucket) open spec fn targets_of<M: Memory>(store: &Store<M>, e: Entry, width: int) -> Seq<u32> {
    leaf_edges(store, e, width).map_values(|x: (u32, Seq<u8>)| x.0)
}

/// The edges of `leaves`, with values of `width` bytes.
pub(in crate::bucket) open spec fn edges_in<M: Memory>(store: &Store<M>, leaves: Seq<Entry>, width: int) -> Seq<(u32, Seq<u8>)> {
    leaves.map_values(|e: Entry| leaf_edges(store, e, width)).flatten()
}

/// The pages of `leaves`.
pub(in crate::bucket) open spec fn leaf_pages(leaves: Seq<Entry>) -> Seq<int> {
    leaves.map_values(|e: Entry| e.leaf as int)
}

/// The entries of the directories `ds`, by directory.
pub(in crate::bucket) open spec fn tables_of<M: Memory>(store: &Store<M>, ds: Seq<int>) -> Seq<Seq<Entry>> {
    ds.map_values(|d: int| table(store, d))
}

/// The leaves of the directories `ds`, in order.
pub(in crate::bucket) open spec fn leaves_of<M: Memory>(store: &Store<M>, ds: Seq<int>) -> Seq<Entry> {
    tables_of(store, ds).flatten()
}

/// `leaves` are right, their fences ascend, and each one's targets lie between its fence and
/// the next one's.
pub(in crate::bucket) open spec fn ranged<M: Memory>(store: &Store<M>, leaves: Seq<Entry>, width: int) -> bool {
    &&& forall|j: int| 0 <= j < leaves.len() ==> leaf_ok(store, #[trigger] leaves[j], width)
    &&& forall|a: int, b: int| 0 <= a <= b < leaves.len() ==> #[trigger] leaves[a].fence <= #[trigger] leaves[b].fence
    &&& forall|j: int, x: u32| 0 <= j < leaves.len() && #[trigger] targets_of(store, leaves[j], width).contains(x) ==> {
        &&& leaves[j].fence <= x
        &&& j + 1 < leaves.len() ==> x <= leaves[j + 1].fence
    }
}

/// Bytes `offset` up to `offset + len` lie in units `offset / 16` up to `(offset + len) / 16`.
pub(in crate::bucket) proof fn lemma_units(offset: int, len: int, x: int)
    requires
        0 <= offset,
        offset % 16 == 0,
        len % 16 == 0,
        offset <= x < offset + len,
    ensures
        offset / 16 <= x / 16 < (offset + len) / 16,
{
    assert(offset / 16 <= x / 16 < (offset + len) / 16) by (nonlinear_arith)
        requires 0 <= offset, offset % 16 == 0, len % 16 == 0, offset <= x < offset + len;
}

/// Pages kept stay kept as more is taken.
pub(in crate::bucket) proof fn lemma_kept_grew(pages: Seq<int>, before: Marks, mid: Marks, now: Marks)
    requires
        kept(pages, before, mid),
        after(mid, before),
        after(now, mid),
    ensures
        kept(pages, before, now),
{
    before.lemma_len();
    assert forall|i: int, x: int| 0 <= i < pages.len() && #[trigger] in_page(pages[i], x) implies fresh(before, now, x) by {
        assert(fresh(before, mid, x));
        assert(0 <= x / 16 < before.len() / 16) by (nonlinear_arith)
            requires 0 <= x < before.len(), before.len() % 16 == 0;
    }
}

/// A page more, its units free until just now, keeps the pages kept.
pub(in crate::bucket) proof fn lemma_kept_push(pages: Seq<int>, before: Marks, mid: Marks, now: Marks, p: int)
    requires
        kept(pages, before, mid),
        after(mid, before),
        after(now, mid),
        page_start(p) < page_end(p),
        forall|x: int| #[trigger] in_page(p, x) ==> fresh(mid, now, x),
    ensures
        kept(pages.push(p), before, now),
{
    lemma_kept_grew(pages, before, mid, now);
    before.lemma_len();
    let next = pages.push(p);
    assert forall|i: int, j: int| 0 <= i < j < next.len() implies #[trigger] next[i] != #[trigger] next[j] by {
        if j == pages.len() && next[i] == p {
            let x = page_start(p);
            assert(in_page(pages[i], x));
            assert(fresh(mid, now, x));
        }
        if j < pages.len() {
            assert(pages[i] != pages[j]);
        }
    }
    assert forall|i: int, x: int| 0 <= i < next.len() && #[trigger] in_page(next[i], x) implies fresh(before, now, x) by {
        if i < pages.len() {
            assert(in_page(pages[i], x));
        } else {
            assert(fresh(mid, now, x));
            assert(0 <= x / 16 < before.len() / 16) by (nonlinear_arith)
                requires 0 <= x < before.len(), before.len() % 16 == 0;
            if before.taken(x / 16) {
                assert(mid.taken(x / 16));
            }
        }
    }
}

/// The entries of a directory the graph holds, header and all, are the graph's.
pub(in crate::bucket) proof fn lemma_entries<M: Memory>(store: &Store<M>, d: int, n: int)
    requires
        0 <= d,
        store.owns(d, DIRECTORY_HEADER + ENTRY * n),
        d + DIRECTORY_HEADER + ENTRY * n <= u64::MAX,
    ensures
        forall|i: int| 0 <= i < n ==> {
            &&& store.owns(#[trigger] entry_spec(d, i), ENTRY as int)
            &&& entry_spec(d, i) + ENTRY <= u64::MAX
            &&& entry_spec(d, i) >= 0
        },
{
    assert forall|i: int| 0 <= i < n implies {
        &&& store.owns(#[trigger] entry_spec(d, i), ENTRY as int)
        &&& entry_spec(d, i) + ENTRY <= u64::MAX
        &&& entry_spec(d, i) >= 0
    } by {
        assert(ENTRY * i + ENTRY <= ENTRY * n) by (nonlinear_arith) requires 0 <= i < n;
        assert forall|a: nat| entry_spec(d, i) <= a < entry_spec(d, i) + ENTRY implies #[trigger] store.owned().dom().contains(a) by {}
    }
}

} // verus!

/// Takes the `len` bytes at `offset` unless some are not the graph's or taken already.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        len > 0,
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        r ==> {
            &&& store.owns(offset as int, len as int)
            &&& offset + len < 0x1000_0000_0000
            &&& offset % 16 == 0
            &&& forall|x: int| offset <= x < offset + len ==> #[trigger] fresh(*old(marks), *final(marks), x)
        },
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the store is for the proofs")
)]
fn take<M: Memory>(store: &Store<M>, marks: &mut Marks, offset: u64, len: u64) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *marks;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(store.owned()));
    let r = marks.mark(offset, len);
    #[cfg(verus_keep_ghost)]
    proof! {
        before.lemma_len();
        if r {
            store.lemma_bounded(offset as int, len as int);
            assert forall|x: int| offset <= x < offset + len implies #[trigger] fresh(before, *marks, x) by {
                lemma_units(offset as int, len as int, x);
                assert((offset + len) as int / 16 <= before.len() / 16) by (nonlinear_arith)
                    requires offset + len <= before.len(), before.len() % 16 == 0;
                assert(marks.taken(x / 16));
            }
        }
    }
    r
}

/// Takes the aligned page at `p`, keeping `pages` and it, unless it is not the graph's or
/// some of it is taken.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(before): Ghost<Marks>, Ghost(pages): Ghost<Seq<int>>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        after(*old(marks), before),
        kept(pages, before, *old(marks)),
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        after(*final(marks), before),
        kept(pages, before, *final(marks)),
        r ==> {
            &&& page_ok(store, p as int)
            &&& kept(pages.push(p as int), before, *final(marks))
            &&& forall|x: int| p <= x < p + PAGE ==> #[trigger] fresh(*old(marks), *final(marks), x)
        },
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
fn take_page<M: Memory>(store: &Store<M>, marks: &mut Marks, p: u64) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *marks;
    }
    if p % PAGE != 0 {
        return false;
    }
    let r = take(store, marks, p, PAGE);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_kept_grew(pages, before, mid, *marks);
        if r {
            lemma_not_extent(p as int);
            assert(page_start(p as int) == p && page_end(p as int) == p + PAGE);
            assert forall|x: int| #[trigger] in_page(p as int, x) implies fresh(mid, *marks, x) by {
                assert(fresh(mid, *marks, x));
            }
            lemma_kept_push(pages, before, mid, *marks, p as int);
        }
    }
    r
}

/// Takes the directory page at `d`, of `level`, listing one to a page's worth of entries, and
/// says how many.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(before): Ghost<Marks>, Ghost(pages): Ghost<Seq<int>>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        after(*old(marks), before),
        kept(pages, before, *old(marks)),
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        after(*final(marks), before),
        kept(pages, before, *final(marks)),
        r matches Some(n) ==> {
            &&& kept(pages.push(d as int), before, *final(marks))
            &&& lists(store, d as int)
            &&& page_ok(store, d as int)
            &&& level_of(word_of(store, d as int)) == level
            &&& n == count_of(word_of(store, d as int))
            &&& 1 <= n <= DIRECTORY_MAX
        },
))]
fn take_dir<M: Memory>(store: &Store<M>, marks: &mut Marks, d: u64, level: u8) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(before), Ghost(pages));
    let taken = take_page(store, marks, d);
    if !taken {
        return None;
    }
    let (n, at) = header(store, d);
    if at != level || n == 0 || n > DIRECTORY_MAX {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_not_extent(d as int);
        assert(dir_max(d as int) == DIRECTORY_MAX);
        assert(DIRECTORY_HEADER + ENTRY * n <= PAGE) by (nonlinear_arith)
            requires n <= DIRECTORY_MAX, DIRECTORY_MAX <= 335;
        assert forall|a: nat| d <= a < d + DIRECTORY_HEADER + ENTRY * n implies #[trigger] store.owned().dom().contains(a) by {}
    }
    Some(n)
}

/// Takes the hub's top directory at `top`: a page, the nook at the end of its first leaf's page
/// (taking the whole page), or a slab extent; and reads how many entries it lists and its level.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        r matches Some((n, level)) ==> {
            &&& kept(seq![top as int], *old(marks), *final(marks))
            &&& lists(store, top as int)
            &&& n == count_of(word_of(store, top as int))
            &&& level == level_of(word_of(store, top as int))
            &&& level <= 2
            &&& level >= 1 ==> page_ok(store, top as int)
            &&& top % PAGE == BODY ==> {
                &&& level == 0
                &&& store.owns(top - BODY, PAGE as int)
                &&& top - BODY + PAGE <= u64::MAX
                &&& forall|x: int| top - BODY <= x < top - BODY + PAGE ==> #[trigger] fresh(*old(marks), *final(marks), x)
            }
            &&& in_extent(top as int) ==> dir_max(top as int) < DIRECTORY_MAX && level == 0
        },
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
fn take_top<M: Memory>(store: &Store<M>, marks: &mut Marks, top: u64) -> Option<(u32, u8)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *marks;
    }
    let tag = top % 16;
    let (start, len) = if top % PAGE == 0 {
        (top, PAGE)
    } else if top % PAGE == BODY {
        (top - BODY, PAGE)
    } else if is_extent(top) {
        (top - tag, extent_size(tag))
    } else {
        return None;
    };
    let taken = take(store, marks, start, len);
    if !taken {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let t = top as int;
        if top % PAGE == 0 || top % PAGE == BODY {
            lemma_not_extent(t);
        }
        assert(start <= t && t + 4 <= start + len);
        assert forall|a: nat| t <= a < t + 4 implies #[trigger] store.owned().dom().contains(a) by {}
    }
    let (n, level) = header(store, top);
    let most = room(top);
    if n == 0 || n > most || level > 2 {
        return None;
    }
    if top % PAGE != 0 && level != 0 {
        return None;
    }
    if is_extent(top) && most >= DIRECTORY_MAX {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let t = top as int;
        let ghost now = *marks;
        assert(n <= dir_max(t));
        if top % PAGE == 0 {
            assert(DIRECTORY_HEADER + ENTRY * n <= PAGE) by (nonlinear_arith)
                requires n <= DIRECTORY_MAX, DIRECTORY_MAX <= 335;
            assert(page_start(t) == t && page_end(t) == t + PAGE);
        } else if top % PAGE == BODY {
            assert(DIRECTORY_HEADER + ENTRY * n <= PAGE - BODY) by (nonlinear_arith)
                requires n <= NOOK_MAX, NOOK_MAX == 4;
            assert(page_start(t) == t && page_end(t) == t - BODY + PAGE);
            assert forall|a: nat| t <= a < t + (PAGE - BODY) implies #[trigger] store.owned().dom().contains(a) by {}
        } else {
            let l = extent_len(tag as int);
            assert(tag + DIRECTORY_HEADER + ENTRY * n <= l) by (nonlinear_arith)
                requires n <= (l - tag - 4) / 12, 1 <= tag <= 5, l >= 128;
            assert(page_start(t) == start && page_end(t) == start + len);
        }
        assert forall|a: nat| t <= a < t + DIRECTORY_HEADER + ENTRY * n implies #[trigger] store.owned().dom().contains(a) by {}
        assert forall|i: int, x: int| 0 <= i < seq![t].len() && #[trigger] in_page(seq![t][i], x) implies fresh(before, now, x) by {
            assert(seq![t][i] == t);
        }
    }
    Some((n, level))
}

/// Whether the `k`-th entry of a root, its `place`-th, fenced at `fence`, is fenced as the
/// directory it lists leads, `lead`, or at 0 if it is the hub's first, and no lower than the one
/// before it, fenced at `prev`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == ((if at.0 == 0 && at.1 == 0 { fence == 0 } else { fence == lead })
            && (at.0 > 0 ==> fence >= at.2)),
))]
const fn fence_fits(fence: u32, lead: u32, at: (u32, u32, u32)) -> bool {
    let (k, place, prev) = at;
    let right = if k == 0 && place == 0 {
        fence == 0
    } else {
        fence == lead
    };
    right && (k == 0 || fence >= prev)
}

/// Takes the directories of level `at.1` the root at `root` lists, its `at.0`-th, checking that
/// it sends each target to the right one (`root_fine`); and lists them after `dirs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(before): Ghost<Marks>, Ghost(pages): Ghost<Seq<int>>, Ghost(ds): Ghost<Seq<int>>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        after(*old(marks), before),
        kept(pages, before, *old(marks)),
        lists(store, root as int),
        same(old(dirs)@, ds),
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        after(*final(marks), before),
        r ==> {
            &&& kept(pages + listed(store, root as int), before, *final(marks))
            &&& same(final(dirs)@, ds + listed(store, root as int))
            &&& root_fine(store, root as int, at.0 == 0)
            &&& forall|k: int| 0 <= k < listed(store, root as int).len() ==> lists_at(store, #[trigger] listed(store, root as int)[k], at.1)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn take_listed<M: Memory>(
    store: &Store<M>,
    marks: &mut Marks,
    root: u64,
    at: (u32, u8),
    dirs: &mut Vec<u64>,
) -> bool {
    let (place, level) = at;
    let (n, _) = header(store, root);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost r = root as int;
        let ghost all = listed(store, r);
        let ghost first = place == 0;
        lemma_entries(store, r, n as int);
        assert(all.len() == n);
    }
    let mut prev: u32 = 0;
    let mut k: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            marks.spares(store.owned()),
            after(*marks, *old(marks)),
            after(*marks, before),
            kept(pages + all.take(k as int), before, *marks),
            same(dirs@, ds + all.take(k as int)),
            forall|j: int| 0 <= j < k ==> lists_at(store, #[trigger] all[j], level),
            forall|j: int| 0 <= j < k && (j > 0 || !first)
                ==> #[trigger] table(store, r)[j].fence == table(store, table(store, r)[j].leaf as int)[0].fence,
            forall|a: int, b: int| 0 <= a <= b < k ==> #[trigger] fence_of(store, r, a) <= #[trigger] fence_of(store, r, b),
            k > 0 ==> prev == fence_of(store, r, k - 1),
            first && k > 0 ==> table(store, r)[0].fence == 0,
        decreases n - k,
    ))]
    while k < n {
        let e = Entry::read(store, root, k);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *marks;
            lemma_fence(store, r, k as int);
            assert(table(store, r)[k as int] == e);
            assert(all[k as int] == e.leaf as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(before), Ghost(pages + all.take(k as int)));
        let got = take_dir(store, marks, e.leaf, level);
        if got.is_none() {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_entries(store, e.leaf as int, 1);
        }
        let lead = Entry::read(store, e.leaf, 0);
        if !fence_fits(e.fence, lead.fence, (k, place, prev)) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(table(store, e.leaf as int)[0] == lead);
            assert(all.take(k + 1) =~= all.take(k as int).push(all[k as int]));
            assert(pages + all.take(k + 1) =~= (pages + all.take(k as int)).push(e.leaf as int));
            assert(ds + all.take(k + 1) =~= (ds + all.take(k as int)).push(e.leaf as int));
            assert forall|a: int, b: int| 0 <= a <= b < k + 1 implies #[trigger] fence_of(store, r, a) <= #[trigger] fence_of(store, r, b) by {
                if b == k as int && a < k {
                    assert(fence_of(store, r, a) <= fence_of(store, r, k - 1));
                }
            }
        }
        dirs.push(e.leaf);
        prev = e.fence;
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(all.take(n as int) =~= all);
    }
    true
}

/// Takes the directories each of the roots the top at `top` lists lists, `heads`, checking that
/// each sends each target to the right one; and lists them in `dirs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(before): Ghost<Marks>, Ghost(pages): Ghost<Seq<int>>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        after(*old(marks), before),
        kept(pages, before, *old(marks)),
        level_of(word_of(store, top as int)) == 2,
        same(heads@, listed(store, top as int)),
        forall|u: int| 0 <= u < heads@.len() ==> lists_at(store, #[trigger] listed(store, top as int)[u], 1),
        old(dirs)@.len() == 0,
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        after(*final(marks), before),
        r ==> {
            &&& kept(pages + groups(store, top as int).flatten(), before, *final(marks))
            &&& same(final(dirs)@, groups(store, top as int).flatten())
            &&& forall|u: int| 0 <= u < heads@.len() ==> root_fine(store, #[trigger] listed(store, top as int)[u], u == 0)
            &&& forall|k: int| 0 <= k < groups(store, top as int).flatten().len()
                ==> lists_at(store, #[trigger] groups(store, top as int).flatten()[k], 0)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs name the top")
)]
fn take_groups<M: Memory>(
    store: &Store<M>,
    marks: &mut Marks,
    top: u64,
    heads: &[u64],
    dirs: &mut Vec<u64>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t = top as int;
        let ghost gs = groups(store, t);
        assert(roots(store, t) == listed(store, t));
        assert(gs.len() == heads@.len());
    }
    let mut u: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            u <= heads@.len(),
            u <= u32::MAX,
            marks.spares(store.owned()),
            after(*marks, *old(marks)),
            after(*marks, before),
            kept(pages + gs.take(u as int).flatten(), before, *marks),
            same(dirs@, gs.take(u as int).flatten()),
            forall|j: int| 0 <= j < u ==> root_fine(store, #[trigger] listed(store, t)[j], j == 0),
            forall|k: int| 0 <= k < gs.take(u as int).flatten().len()
                ==> lists_at(store, #[trigger] gs.take(u as int).flatten()[k], 0),
        decreases heads@.len() - u,
    ))]
    while u < heads.len() {
        let Some(&root) = heads.get(u) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(root as int == listed(store, t)[u as int]);
            assert(lists_at(store, root as int, 1));
            assert(gs[u as int] == listed(store, root as int));
        }
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "a top lists at most a page's worth of roots"
        )]
        let place = u as u32;
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(before),
            Ghost(pages + gs.take(u as int).flatten()),
            Ghost(gs.take(u as int).flatten())
        );
        let fine = take_listed(store, marks, root, (place, 0), dirs);
        if !fine {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_flat_push(gs, u as int);
            let (g, more) = (gs.take(u as int).flatten(), listed(store, root as int));
            assert(gs.take(u + 1).flatten() == g + more);
            assert(pages + (g + more) =~= (pages + g) + more);
            assert forall|k: int| 0 <= k < (g + more).len() implies lists_at(store, #[trigger] (g + more)[k], 0) by {
                if k >= g.len() {
                    assert((g + more)[k] == more[k - g.len()]);
                } else {
                    assert((g + more)[k] == g[k]);
                }
            }
        }
        u += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(gs.take(u as int) =~= gs);
    }
    true
}

/// Takes the directories under the top at `top`, of `level`: the top itself if it lists leaves, else those its roots list; and lists them, none if any is wrong.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(before): Ghost<Marks>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        after(*old(marks), before),
        kept(seq![top as int], before, *old(marks)),
        lists(store, top as int),
        level == level_of(word_of(store, top as int)),
        level <= 2,
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        after(*final(marks), before),
        level == 0 ==> *final(marks) == *old(marks),
        r matches Some(d) ==> {
            &&& d@.len() > 0
            &&& same(d@, dirs(store, top as int))
            &&& kept(heads(store, top as int) + dirs(store, top as int), before, *final(marks))
            &&& level == 0 ==> dirs(store, top as int) == seq![top as int]
            &&& level >= 1 ==> forall|k: int| 0 <= k < dirs(store, top as int).len()
                ==> lists_at(store, #[trigger] dirs(store, top as int)[k], 0)
            &&& level >= 1 ==> root_fine(store, top as int, true)
            &&& level == 2 ==> forall|u: int| 0 <= u < count_of(word_of(store, top as int)) ==> {
                &&& lists_at(store, #[trigger] listed(store, top as int)[u], 1)
                &&& root_fine(store, listed(store, top as int)[u], u == 0)
            }
        },
))]
fn take_dirs<M: Memory>(
    store: &Store<M>,
    marks: &mut Marks,
    top: u64,
    level: u8,
) -> Option<Vec<u64>> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t = top as int;
        let ghost hs = heads(store, t);
        let ghost ds = dirs(store, t);
        let ghost one = seq![t];
        let ghost none = Seq::<int>::empty();
        let ghost upper = one + listed(store, t);
    }
    let mut dirs = Vec::new();
    if level == 0 {
        dirs.push(top);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hs + ds =~= seq![t]);
            assert(dirs@.len() == 1 && dirs@[0] == top);
        }
    } else if level == 1 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(before), Ghost(one), Ghost(none));
        let fine = take_listed(store, marks, top, (0, 0), &mut dirs);
        if !fine {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hs == seq![t]);
            assert(Seq::<int>::empty() + listed(store, t) =~= ds);
        }
    } else {
        let mut ups = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(before), Ghost(one), Ghost(none));
        let fine = take_listed(store, marks, top, (0, 1), &mut ups);
        if !fine {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(Seq::<int>::empty() + listed(store, t) =~= listed(store, t));
            assert(hs =~= seq![t] + listed(store, t));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(before), Ghost(upper));
        let fine = take_groups(store, marks, top, &ups, &mut dirs);
        if !fine {
            return None;
        }
    }
    if dirs.is_empty() {
        return None;
    }
    Some(dirs)
}

#[cfg(verus_keep_ghost)]
verus! {

/// A hub whose pages are kept, whose directories and roots are right, and whose leaves are
/// right, fenced and hold `count` edges, is right.
proof fn lemma_hub_ok<M: Memory>(store: &Store<M>, top: int, count: int, width: int, before: Marks, now: Marks)
    requires
        0 <= width <= MAX_WIDTH,
        0 <= top,
        lists(store, top),
        level_of(word_of(store, top)) <= 2,
        level_of(word_of(store, top)) >= 1 ==> forall|k: int| 0 <= k < dirs(store, top).len()
            ==> lists_at(store, #[trigger] dirs(store, top)[k], 0),
        level_of(word_of(store, top)) >= 1 ==> root_fine(store, top, true),
        level_of(word_of(store, top)) == 2 ==> forall|u: int| 0 <= u < count_of(word_of(store, top)) ==> {
            &&& lists_at(store, #[trigger] listed(store, top)[u], 1)
            &&& root_fine(store, listed(store, top)[u], u == 0)
        },
        ranged(store, leaves_of(store, dirs(store, top)), width),
        leaves_of(store, dirs(store, top)).len() > 0,
        count == edges_in(store, leaves_of(store, dirs(store, top)), width).len(),
        kept(heads(store, top) + dirs(store, top) + leaf_pages(leaves_of(store, dirs(store, top))), before, now),
        top % PAGE as int == BODY ==> level_of(word_of(store, top)) == 0 && leaves_of(store, dirs(store, top))[0].leaf == top - BODY,
        in_extent(top) ==> {
            &&& dir_max(top) < DIRECTORY_MAX
            &&& level_of(word_of(store, top)) == 0
            &&& forall|i: int| 0 <= i < leaves_of(store, dirs(store, top)).len()
                ==> off_page(top - top % 16, page_end(top), #[trigger] leaves_of(store, dirs(store, top))[i].leaf as int)
        },
    ensures
        hub_ok(store, top, count, width),
        forall|x: nat| #[trigger] pages_set(hub_pages(store, top)).contains(x) ==> !before.taken(x as int / 16) && now.taken(x as int / 16),
{
    reveal(root_ok);
    let ls = hub_leaves(store, top);
    let w = word_of(store, top);
    let ds = dirs(store, top);
    assert(tables(store, top) =~= tables_of(store, ds));
    assert(ls == leaves_of(store, ds));
    assert(hub_pages(store, top) =~= heads(store, top) + ds + leaf_pages(ls));
    assert forall|k: int| 0 <= k < ds.len() implies {
        &&& directory_ok(store, #[trigger] ds[k])
        &&& level_of(word_of(store, ds[k])) == 0
        &&& level_of(w) >= 1 ==> ds[k] % PAGE as int == 0
    } by {
        if level_of(w) == 0 {
            assert(ds[k] == top);
        } else {
            assert(lists_at(store, ds[k], 0));
        }
    }
    if level_of(w) == 2 {
        assert forall|u: int| 0 <= u < count_of(w) implies {
            let p = #[trigger] table(store, top)[u].leaf as int;
            &&& directory_ok(store, p)
            &&& p % PAGE as int == 0
            &&& level_of(word_of(store, p)) == 1
            &&& root_fine(store, p, u == 0)
            &&& u > 0 ==> table(store, top)[u].fence == table(store, p)[0].fence
        } by {
            assert(listed(store, top)[u] == table(store, top)[u].leaf as int);
            assert(lists_at(store, listed(store, top)[u], 1));
        }
    }
    assert(root_ok(store, top));
    assert(hub_fences(store, top).len() == ls.len());
    assert(hub_targets(store, top, width).len() == ls.len());
    assert forall|a: int, b: int| 0 <= a <= b < hub_fences(store, top).len()
        implies #[trigger] hub_fences(store, top)[a] <= #[trigger] hub_fences(store, top)[b] by {
        assert(ls[a].fence <= ls[b].fence);
    }
    assert forall|k: int, x: u32| 0 <= k < hub_targets(store, top, width).len() && #[trigger] hub_targets(store, top, width)[k].contains(x) implies {
        &&& hub_fences(store, top)[k] <= x
        &&& (k + 1 < hub_fences(store, top).len() ==> x <= hub_fences(store, top)[k + 1])
    } by {
        assert(hub_targets(store, top, width)[k] == targets_of(store, ls[k], width));
    }
    assert(fenced(hub_fences(store, top), hub_targets(store, top, width)));
    assert(ls.map_values(|e: Entry| leaf_edges(store, e, width)) =~= ls.map_values(|e: Entry| leaf_edges(store, e, width)));
    assert(hub_edges(store, top, width) == edges_in(store, ls, width));
    let pages = hub_pages(store, top);
    assert forall|i: int, j: int| 0 <= i < j < pages.len() implies #[trigger] pages[i] != #[trigger] pages[j] by {}
    assert forall|i: int| 0 <= i < ls.len() implies leaf_ok(store, #[trigger] ls[i], width) by {}
    lemma_pages_placed(store, top);
    assert forall|x: nat| #[trigger] pages_set(pages).contains(x) implies !before.taken(x as int / 16) && now.taken(x as int / 16) by {
        assert(in_pages(pages, x as int));
        let i = choose|i: int| 0 <= i < pages.len() && page_start(#[trigger] pages[i]) <= x < page_end(pages[i]);
        assert(in_page(pages[i], x as int));
    }
}

} // verus!

/// Whether the hub under `top`, which its head says holds `count` edges with values of `width`
/// bytes, is right (`hub_ok`), its pages the graph's apart from all taken in `marks`, which
/// takes them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
    ensures
        final(marks).spares(store.owned()),
        final(marks).grew(old(marks)),
        r ==> {
            &&& hub_ok(store, top as int, count as int, width.size() as int)
            &&& forall|x: nat| #[trigger] pages_set(hub_pages(store, top as int)).contains(x)
                ==> !old(marks).taken(x as int / 16) && final(marks).taken(x as int / 16)
        },
        hub_ok(store, top as int, count as int, width.size() as int)
            && (forall|x: nat| #[trigger] pages_set(hub_pages(store, top as int)).contains(x) ==> old(marks).free_at(x as int))
            ==> r,
))]
pub(in crate::bucket) fn hub_checked<M: Memory>(
    store: &Store<M>,
    top: u64,
    count: u32,
    width: Width,
    marks: &mut Marks,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *marks;
        let ghost t = top as int;
    }
    let Some((_, level)) = take_top(store, marks, top) else {
        return false;
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost topped = *marks;
        let ghost hs = heads(store, t);
        let ghost ds = dirs(store, t);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(before));
    let Some(dirs) = take_dirs(store, marks, top, level) else {
        return false;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(same(dirs@, ds));
        assert(kept(hs + ds, before, *marks));
        assert forall|k: int| 0 <= k < ds.len() implies lists(store, #[trigger] ds[k]) by {
            if level == 0 {
                assert(ds[k] == t);
            } else {
                assert(lists_at(store, ds[k], 0));
            }
        }
        if top % PAGE == BODY {
            assert(*marks == topped);
            assert(ds == seq![t] && hs + ds == seq![t]);
        }
        if in_extent(t) {
            assert((hs + ds)[0] == t);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(before), Ghost(hs + ds), Ghost(ds));
    let Some(total) = leaves::take_leaves(store, marks, top, &dirs, width) else {
        return false;
    };
    let whole = total == u64::from(count);
    #[cfg(verus_keep_ghost)]
    proof! {
        if whole {
            lemma_hub_ok(store, t, count as int, width.size() as int, before, *marks);
        }
    }
    whole
}
