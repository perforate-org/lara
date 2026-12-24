//! Checking a hub's leaves, for [`super::hub_checked`]: each leaf's page is the graph's and
//! apart from all taken before, its directory's table sends each target to it, and the leaves
//! hold as many edges as the head counts.

use super::super::{Entry, header, leaf_cap};
use super::take_page;
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::bucket::search::nth_of;
use crate::bucket::search::{ascends, nth};
use crate::bucket::{BODY, MAX_TAIL};
use crate::edge::Width;
use crate::store::memory::Memory;
use crate::store::{Marks, PAGE, Store};

/// Where a walk over a hub's leaves is: the last leaf's fence and its greatest target (0 before
/// any), and the edges so far.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Walk {
    /// The fence of the last leaf walked.
    fence: u32,
    /// The greatest target of the last leaf walked.
    hi: u32,
    /// The edges of the leaves walked.
    total: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The leaves walked so far are [`ranged`], the last's targets at most `hi` (none walked, its
/// fence and `hi` 0), and they hold `total` edges.
spec fn walked<M: Memory>(store: &Store<M>, leaves: Seq<Entry>, width: int, walk: Walk) -> bool {
    &&& ranged(store, leaves, width)
    &&& leaves.len() > 0 ==> {
        &&& walk.fence == leaves.last().fence
        &&& forall|x: u32| #[trigger] targets_of(store, leaves.last(), width).contains(x) ==> x <= walk.hi
        &&& walk.hi == 0 || targets_of(store, leaves.last(), width).contains(walk.hi)
    }
    &&& leaves.len() == 0 ==> walk.fence == 0 && walk.hi == 0
    &&& walk.total == edges_in(store, leaves, width).len()
}

} // verus!

/// Whether the leaf of `e`, an aligned page of the graph's, is right for values of `width`
/// bytes and its targets are at least its fence; and if so its greatest target, 0 if none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        e.leaf % PAGE == 0,
        store.owns(e.leaf as int, PAGE as int),
        e.leaf + PAGE <= u64::MAX,
    ensures
        r matches Some(hi) ==> {
            &&& leaf_ok(store, *e, width.size() as int)
            &&& forall|x: u32| #[trigger] targets_of(store, *e, width.size() as int).contains(x) ==> e.fence <= x <= hi
            &&& hi == 0 || targets_of(store, *e, width.size() as int).contains(hi)
        },
        leaf_ok(store, *e, width.size() as int)
            && (forall|x: u32| #[trigger] targets_of(store, *e, width.size() as int).contains(x) ==> e.fence <= x)
            ==> r is Some,
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn leaf_checked<M: Memory>(store: &Store<M>, e: &Entry, width: Width) -> Option<u32> {
    let cap = leaf_cap(e.ids, width.len());
    if e.tail > MAX_TAIL || e.sorted > cap || e.sorted + e.tail > cap {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width.size() as int;
        lemma_leaf(w, cap as int, e.ids);
        assert forall|a: nat| e.leaf <= a < e.leaf + e.ids.off(cap as int) implies #[trigger] store.owned().dom().contains(a) by {}
    }
    if !ascends(store, e.leaf, e.sorted, e.ids) {
        return None;
    }
    let n = e.sorted + e.tail;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width.size() as int;
        let ghost left = leaf_ok(store, *e, w)
            && (forall|x: u32| #[trigger] targets_of(store, *e, w).contains(x) ==> e.fence <= x);
        lemma_leaf_word(store, *e, w);
        if left {
            assert forall|j: int| 0 <= j < n implies e.fence <= #[trigger] nth_of(store, e.leaf as int, j, e.ids) by {
                let ts = targets_of(store, *e, w);
                assert(ts[j] == leaf_edges(store, *e, w)[j].0);
                assert(ts.contains(ts[j]));
            }
        }
    }
    let mut hi: u32 = 0;
    let mut i: u32 = 0;
    // Bound: constant: a leaf's sorted part and tail are u16 fields of its entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            forall|j: int| 0 <= j < i ==> e.fence <= #[trigger] nth_of(store, e.leaf as int, j, e.ids) <= hi,
            hi == 0 || exists|j: int| 0 <= j < i && #[trigger] nth_of(store, e.leaf as int, j, e.ids) == hi,
            left ==> forall|j: int| 0 <= j < n ==> e.fence <= #[trigger] nth_of(store, e.leaf as int, j, e.ids),
        decreases n - i,
    ))]
    while i < n {
        let w = nth(store, e.leaf, i, e.ids);
        if w < e.fence {
            return None;
        }
        if w > hi {
            hi = w;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let ts = targets_of(store, *e, w);
        assert(ts.len() == n);
        assert forall|x: u32| #[trigger] ts.contains(x) implies e.fence <= x <= hi by {
            let j = choose|j: int| 0 <= j < ts.len() && ts[j] == x;
            assert(ts[j] == leaf_edges(store, *e, w)[j].0);
        }
        if hi != 0 {
            let j = choose|j: int| 0 <= j < i && #[trigger] nth_of(store, e.leaf as int, j, e.ids) == hi;
            assert(ts[j] == leaf_edges(store, *e, w)[j].0);
            assert(ts.contains(ts[j]));
        }
    }
    Some(hi)
}

#[cfg(verus_keep_ghost)]
verus! {

/// A leaf more, right, its targets from its fence, which is at least the last's fence and
/// greatest target, up to `hi`, keeps the walk right.
proof fn lemma_walk<M: Memory>(store: &Store<M>, leaves: Seq<Entry>, width: int, walk: Walk, e: Entry, hi: u32, total: u64)
    requires
        walked(store, leaves, width, walk),
        leaf_ok(store, e, width),
        forall|x: u32| #[trigger] targets_of(store, e, width).contains(x) ==> e.fence <= x <= hi,
        hi == 0 || targets_of(store, e, width).contains(hi),
        walk.fence <= e.fence,
        walk.hi <= e.fence,
        total == walk.total + e.sorted + e.tail,
    ensures
        walked(store, leaves.push(e), width, Walk { fence: e.fence, hi, total }),
{
    let next = leaves.push(e);
    let n = leaves.len() as int;
    assert(next[n] == e);
    assert forall|j: int| 0 <= j < next.len() implies leaf_ok(store, #[trigger] next[j], width) by {
        if j < n {
            assert(next[j] == leaves[j]);
        }
    }
    assert forall|a: int, b: int| 0 <= a <= b < next.len() implies #[trigger] next[a].fence <= #[trigger] next[b].fence by {
        if b < n {
            assert(next[a] == leaves[a] && next[b] == leaves[b]);
        } else if a < n {
            assert(leaves[a].fence <= leaves[n - 1].fence);
        }
    }
    assert forall|j: int, x: u32| 0 <= j < next.len() && #[trigger] targets_of(store, next[j], width).contains(x) implies {
        &&& next[j].fence <= x
        &&& j + 1 < next.len() ==> x <= next[j + 1].fence
    } by {
        if j < n {
            assert(next[j] == leaves[j]);
            if j + 1 < n {
                assert(next[j + 1] == leaves[j + 1]);
            } else {
                assert(leaves.last() == leaves[j]);
            }
        }
    }
    let f = |x: Entry| leaf_edges(store, x, width);
    let s = next.map_values(f);
    lemma_flat_push(s, n);
    assert(s.take(n + 1) =~= s);
    assert(s.take(n) =~= leaves.map_values(f));
    assert(next.map_values(|x: Entry| leaf_edges(store, x, width)) =~= s);
    assert(leaves.map_values(|x: Entry| leaf_edges(store, x, width)) =~= leaves.map_values(f));
    assert(leaf_edges(store, e, width).len() == e.sorted + e.tail);
}

/// The first leaf of a hub whose top at `t` is a nook, the page the nook is in, is kept with
/// the top: taking the top took it.
proof fn lemma_nook_kept(t: int, before: Marks, mid: Marks, now: Marks)
    requires
        t % PAGE as int == BODY,
        kept(seq![t], before, now),
        after(mid, before),
        after(now, mid),
        forall|x: int| t - BODY <= x < t - BODY + PAGE ==> #[trigger] fresh(before, mid, x),
    ensures
        kept(seq![t].push(t - BODY), before, now),
{
    let p = t - BODY;
    lemma_not_extent(p);
    assert(page_start(p) == p && page_end(p) == p + PAGE);
    let next = seq![t].push(p);
    before.lemma_len();
    assert forall|i: int, x: int| 0 <= i < next.len() && #[trigger] in_page(next[i], x) implies fresh(before, now, x) by {
        if i == 0 {
            assert(in_page(seq![t][0], x));
        } else {
            assert(fresh(before, mid, x));
            assert(0 <= x / 16 < before.len() / 16) by (nonlinear_arith)
                requires 0 <= x < before.len(), before.len() % 16 == 0;
        }
    }
}

/// A page whose units were free until just now is apart from the extent of the hub's top,
/// `held[0]`, taken before.
proof fn lemma_off_page(held: Seq<int>, before: Marks, mid: Marks, now: Marks, p: int)
    requires
        held.len() >= 1,
        in_extent(held[0]),
        kept(held, before, mid),
        forall|x: int| p <= x < p + PAGE ==> #[trigger] fresh(mid, now, x),
    ensures
        off_page(held[0] - held[0] % 16, page_end(held[0]), p),
{
    let t = held[0];
    assert(!(t % PAGE as int == 0 || t % PAGE as int == BODY));
    let (lo, hi) = (t - t % 16, page_end(t));
    assert(page_start(t) == lo);
    if !off_page(lo, hi, p) {
        let x = if lo <= p { p } else { lo };
        assert(in_page(held[0], x));
        assert(fresh(before, mid, x));
        assert(fresh(mid, now, x));
    }
}

/// The edges of the first `k` of `leaves`, and of the `k`-th, are no more than all theirs.
proof fn lemma_edges_grow<M: Memory>(store: &Store<M>, leaves: Seq<Entry>, k: int, width: int)
    requires
        0 <= k < leaves.len(),
    ensures
        edges_in(store, leaves.take(k), width).len() + leaves[k].sorted + leaves[k].tail
            <= edges_in(store, leaves, width).len(),
{
    let f = |x: Entry| leaf_edges(store, x, width);
    let m = leaves.map_values(f);
    lemma_flat_push(m, k);
    lemma_flat_prefix(m, k + 1);
    assert(leaves.map_values(|x: Entry| leaf_edges(store, x, width)) =~= m);
    assert(leaves.take(k).map_values(|x: Entry| leaf_edges(store, x, width)) =~= m.take(k));
    assert(m[k] == leaf_edges(store, leaves[k], width));
}

/// The first `k` of leaves [`ranged`] are ranged.
proof fn lemma_ranged_take<M: Memory>(store: &Store<M>, leaves: Seq<Entry>, k: int, width: int)
    requires
        ranged(store, leaves, width),
        0 <= k <= leaves.len(),
    ensures
        ranged(store, leaves.take(k), width),
{
    let head = leaves.take(k);
    assert forall|j: int| 0 <= j < head.len() implies leaf_ok(store, #[trigger] head[j], width) by {
        assert(head[j] == leaves[j]);
    }
    assert forall|a: int, b: int| 0 <= a <= b < head.len() implies #[trigger] head[a].fence <= #[trigger] head[b].fence by {
        assert(head[a] == leaves[a] && head[b] == leaves[b]);
    }
    assert forall|j: int, x: u32| 0 <= j < head.len() && #[trigger] targets_of(store, head[j], width).contains(x) implies {
        &&& head[j].fence <= x
        &&& j + 1 < head.len() ==> x <= head[j + 1].fence
    } by {
        assert(head[j] == leaves[j]);
        if j + 1 < head.len() {
            assert(head[j + 1] == leaves[j + 1]);
        }
    }
}

/// What [`take_table`] needs to take the leaves of the directory at `d`, after `leaves`, in the
/// hub under `top`: they and those before are ranged, hold at most `u64::MAX` edges, and their
/// pages are apart and free in `marks`, but the first of a hub whose top is a nook, the page of
/// the nook.
spec fn table_left<M: Memory>(store: &Store<M>, top: int, leaves: Seq<Entry>, d: int, width: int, marks: Marks) -> bool {
    &&& ranged(store, leaves + table(store, d), width)
    &&& edges_in(store, leaves + table(store, d), width).len() <= u64::MAX
    &&& apart(leaf_pages(table(store, d)))
    &&& free_from(leaf_pages(table(store, d)), if top % PAGE as int == BODY { 1 } else { 0 }, marks)
    &&& top % PAGE as int == BODY ==> leaf_pages(table(store, d))[0] == top - BODY
}

/// What [`table_left`] gives [`take_table`] for the `l`-th leaf of the directory at `d`, the
/// leaves before it taken and walked: it is right, its page is free (but a nook's), and it
/// comes after them.
#[verifier::spinoff_prover]
proof fn lemma_leaf_left<M: Memory>(store: &Store<M>, top: int, leaves: Seq<Entry>, d: int, l: int, width: int, start: Marks, now: Marks, walk: Walk)
    requires
        table_left(store, top, leaves, d, width, start),
        0 <= l < table(store, d).len(),
        only(leaf_pages(table(store, d).take(l)), start, now),
        after(now, start),
        walked(store, leaves + table(store, d).take(l), width, walk),
        top % PAGE as int == BODY ==> leaves.len() == 0,
    ensures
        ({
            let e = table(store, d)[l];
            &&& leaf_ok(store, e, width)
            &&& forall|x: u32| #[trigger] targets_of(store, e, width).contains(x) ==> e.fence <= x
            &&& !(top % PAGE as int == BODY && l == 0) ==> page_ok(store, e.leaf as int) && page_free(e.leaf as int, now)
            &&& top % PAGE as int == BODY && l == 0 ==> e.leaf == top - BODY
            &&& walk.fence <= e.fence
            &&& walk.hi <= e.fence
            &&& walk.total + e.sorted + e.tail <= u64::MAX
        }),
{
    let listing = table(store, d);
    let e = listing[l];
    let ps = leaf_pages(listing);
    let whole = leaves + listing;
    let cur = leaves + listing.take(l);
    let k = leaves.len() + l;
    let skip: int = if top % PAGE as int == BODY { 1 } else { 0 };
    assert(whole[k] == e);
    assert(ps[l] == e.leaf as int);
    assert(leaf_pages(listing.take(l)) =~= ps.take(l));
    if !(top % PAGE as int == BODY && l == 0) {
        lemma_still_free(ps, skip, l, start, now);
        lemma_free_page(ps, l, now);
    }
    if top % PAGE as int == BODY && l == 0 {
        assert(ps[0] == e.leaf as int);
    }
    assert forall|x: u32| #[trigger] targets_of(store, e, width).contains(x) implies e.fence <= x by {
        assert(targets_of(store, whole[k], width).contains(x));
    }
    assert(cur =~= whole.take(k));
    lemma_edges_grow(store, whole, k, width);
    if k > 0 {
        assert(cur.last() == whole[k - 1]);
        assert(whole[k - 1].fence <= whole[k].fence);
        if walk.hi != 0 {
            assert(targets_of(store, whole[k - 1], width).contains(walk.hi));
        }
    }
}

/// What [`take_leaves`] needs to take the leaves of the directories `ds` of the hub under
/// `top`: as [`table_left`], for them all.
pub(super) open spec fn leaves_left<M: Memory>(store: &Store<M>, top: int, ds: Seq<int>, width: int, marks: Marks) -> bool {
    &&& ranged(store, leaves_of(store, ds), width)
    &&& edges_in(store, leaves_of(store, ds), width).len() <= u64::MAX
    &&& apart(leaf_pages(leaves_of(store, ds)))
    &&& free_from(leaf_pages(leaves_of(store, ds)), if top % PAGE as int == BODY { 1 } else { 0 }, marks)
    &&& top % PAGE as int == BODY ==> leaves_of(store, ds)[0].leaf == top - BODY
}

} // verus!

/// Takes the page of the leaf of `e`, entry `l` of the hub's first directory or a later
/// one's, after `held`; but the first leaf of a hub whose top is a nook, the page the nook is
/// in, taken with the top.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(before): Ghost<Marks>, Ghost(held): Ghost<Seq<int>>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        after(*old(marks), before),
        kept(held, before, *old(marks)),
        top % PAGE == BODY && l == 0 ==> {
            &&& held == seq![top as int]
            &&& store.owns(top - BODY, PAGE as int)
            &&& top - BODY + PAGE <= u64::MAX
            &&& forall|x: int| top - BODY <= x < top - BODY + PAGE ==> #[trigger] fresh(before, *old(marks), x)
        },
        in_extent(top as int) ==> held.len() >= 1 && held[0] == top,
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        after(*final(marks), before),
        r ==> {
            &&& kept(held.push(e.leaf as int), before, *final(marks))
            &&& e.leaf % PAGE == 0
            &&& store.owns(e.leaf as int, PAGE as int)
            &&& e.leaf + PAGE <= u64::MAX
            &&& top % PAGE == BODY && l == 0 ==> e.leaf == top - BODY
            &&& in_extent(top as int) ==> off_page(top - top % 16, page_end(top as int), e.leaf as int)
        },
        only(seq![e.leaf as int], *old(marks), *final(marks)),
        (top % PAGE == BODY && l == 0 ==> e.leaf == top - BODY)
            && (!(top % PAGE == BODY && l == 0) ==> page_ok(store, e.leaf as int) && page_free(e.leaf as int, *old(marks)))
            ==> r,
))]
fn take_leaf<M: Memory>(store: &Store<M>, marks: &mut Marks, top: u64, e: &Entry, l: u32) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *marks;
        let ghost t = top as int;
    }
    if top % PAGE == BODY && l == 0 {
        if e.leaf != top - BODY {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_nook_kept(t, before, mid, *marks);
            lemma_not_extent(t);
        }
        return true;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(before), Ghost(held));
    let taken = take_page(store, marks, e.leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        if taken && in_extent(t) {
            lemma_off_page(held, before, mid, *marks, e.leaf as int);
        }
    }
    taken
}

/// Takes the leaves the directory at `dir.0` lists, `dir.1` of them, after `leaves`, walking on
/// from `walk`, in the hub under `hub.0` with values of `hub.1`; but the first leaf of a hub
/// whose top is a nook, the page the nook is in, taken with the top.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(before): Ghost<Marks>, Ghost(pages): Ghost<Seq<int>>, Ghost(leaves): Ghost<Seq<Entry>>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        after(*old(marks), before),
        kept(pages + leaf_pages(leaves), before, *old(marks)),
        lists(store, dir.0 as int),
        count_of(word_of(store, dir.0 as int)) == dir.1,
        walked(store, leaves, hub.1.size() as int, *old(walk)),
        hub.0 % PAGE == BODY ==> {
            &&& leaves.len() == 0
            &&& dir.0 == hub.0
            &&& pages == seq![hub.0 as int]
            &&& store.owns(hub.0 - BODY, PAGE as int)
            &&& hub.0 - BODY + PAGE <= u64::MAX
            &&& forall|x: int| hub.0 - BODY <= x < hub.0 - BODY + PAGE ==> #[trigger] fresh(before, *old(marks), x)
        },
        in_extent(hub.0 as int) ==> {
            &&& pages.len() >= 1
            &&& pages[0] == hub.0
            &&& forall|j: int| 0 <= j < leaves.len() ==> off_page(hub.0 - hub.0 % 16, page_end(hub.0 as int), #[trigger] leaves[j].leaf as int)
        },
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        after(*final(marks), before),
        r ==> {
            let all = leaves + table(store, dir.0 as int);
            &&& kept(pages + leaf_pages(all), before, *final(marks))
            &&& walked(store, all, hub.1.size() as int, *final(walk))
            &&& hub.0 % PAGE == BODY ==> all[0].leaf == hub.0 - BODY
            &&& in_extent(hub.0 as int) ==> forall|j: int| 0 <= j < all.len()
                ==> off_page(hub.0 - hub.0 % 16, page_end(hub.0 as int), #[trigger] all[j].leaf as int)
        },
        table_left(store, hub.0 as int, leaves, dir.0 as int, hub.1.size() as int, *old(marks))
            ==> r && only(leaf_pages(table(store, dir.0 as int)), *old(marks), *final(marks)),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that the check takes what was saved"
)]
fn take_table<M: Memory>(
    store: &Store<M>,
    marks: &mut Marks,
    hub: (u64, Width),
    dir: (u64, u32),
    walk: &mut Walk,
) -> bool {
    let (top, width) = hub;
    let (d, n) = dir;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width.size() as int;
        let ghost listing = table(store, d as int);
        let ghost t = top as int;
        lemma_entries(store, d as int, n as int);
        before.lemma_len();
        if in_extent(t) {
            assert(!(t % PAGE as int == 0 || t % PAGE as int == BODY));
            assert(page_start(t) == t - t % 16);
        }
        let ghost ps = leaf_pages(listing);
        let ghost whole = leaves + listing;
        let ghost skip: int = if t % PAGE as int == BODY { 1 } else { 0 };
        let ghost left = table_left(store, t, leaves, d as int, w, *marks);
        assert(leaf_pages(listing.take(0)) =~= Seq::<int>::empty());
    }
    let mut l: u32 = 0;
    // Bound: constant: a directory's entries are the low 16 bits of its header.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            l <= n,
            marks.spares(store.owned()),
            after(*marks, *old(marks)),
            after(*marks, before),
            kept(pages + leaf_pages(leaves + listing.take(l as int)), before, *marks),
            walked(store, leaves + listing.take(l as int), w, *walk),
            top % PAGE == BODY && l > 0 ==> (leaves + listing.take(l as int))[0].leaf == top - BODY,
            in_extent(t) ==> forall|j: int| 0 <= j < (leaves + listing.take(l as int)).len()
                ==> off_page(t - t % 16, page_end(t), #[trigger] (leaves + listing.take(l as int))[j].leaf as int),
            left ==> only(leaf_pages(listing.take(l as int)), *old(marks), *marks),
        decreases n - l,
    ))]
    while l < n {
        let e = Entry::read(store, d, l);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *marks;
            let ghost cur = leaves + listing.take(l as int);
            let ghost held = pages + leaf_pages(cur);
            assert(listing[l as int] == e);
            assert(leaves + listing.take(l + 1) =~= cur.push(e));
            assert(leaf_pages(cur.push(e)) =~= leaf_pages(cur).push(e.leaf as int));
            assert(pages + leaf_pages(cur.push(e)) =~= held.push(e.leaf as int));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if top % PAGE == BODY && l == 0 {
                assert(cur =~= Seq::<Entry>::empty());
                assert(held =~= seq![t]);
                assert forall|x: int| top - BODY <= x < top - BODY + PAGE implies #[trigger] fresh(before, *marks, x) by {
                    assert(fresh(before, *old(marks), x));
                    assert(0 <= x / 16 < before.len() / 16) by (nonlinear_arith)
                        requires 0 <= x < before.len(), before.len() % 16 == 0;
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                lemma_leaf_left(store, t, leaves, d as int, l as int, w, *old(marks), *marks, *walk);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(before), Ghost(held));
        let taken = take_leaf(store, marks, top, &e, l);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                lemma_only_join(leaf_pages(listing.take(l as int)), seq![e.leaf as int], *old(marks), mid, *marks);
                assert(leaf_pages(listing.take(l + 1)) =~= leaf_pages(listing.take(l as int)) + seq![e.leaf as int]);
            }
        }
        let Some(hi) = leaf_checked(store, &e, width) else {
            return false;
        };
        if e.fence < walk.fence || walk.hi > e.fence {
            return false;
        }
        let Some(total) = walk
            .total
            .checked_add(u64::from(e.sorted) + u64::from(e.tail))
        else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_walk(store, cur, w, *walk, e, hi, total);
            if in_extent(t) {
                let next = cur.push(e);
                assert forall|j: int| 0 <= j < next.len() implies off_page(t - t % 16, page_end(t), #[trigger] next[j].leaf as int) by {
                    if j < cur.len() {
                        assert(next[j] == cur[j]);
                    }
                }
            }
            if top % PAGE == BODY && l > 0 {
                assert(cur.push(e)[0] == cur[0]);
            }
        }
        *walk = Walk {
            fence: e.fence,
            hi,
            total,
        };
        l += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(listing.take(n as int) =~= listing);
    }
    true
}

/// Takes the leaves the directories `dirs` list, in order, but the first leaf of a hub whose
/// top is a nook, taken with the top; and says how many edges they hold.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(before): Ghost<Marks>, Ghost(pages): Ghost<Seq<int>>, Ghost(ds): Ghost<Seq<int>>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        after(*old(marks), before),
        kept(pages, before, *old(marks)),
        same(dirs@, ds),
        forall|k: int| 0 <= k < ds.len() ==> lists(store, #[trigger] ds[k]),
        top % PAGE == BODY ==> {
            &&& ds == seq![top as int]
            &&& pages == seq![top as int]
            &&& store.owns(top - BODY, PAGE as int)
            &&& top - BODY + PAGE <= u64::MAX
            &&& forall|x: int| top - BODY <= x < top - BODY + PAGE ==> #[trigger] fresh(before, *old(marks), x)
        },
        in_extent(top as int) ==> pages.len() >= 1 && pages[0] == top,
    ensures
        final(marks).spares(store.owned()),
        after(*final(marks), *old(marks)),
        after(*final(marks), before),
        r matches Some(total) ==> {
            let all = leaves_of(store, ds);
            &&& kept(pages + leaf_pages(all), before, *final(marks))
            &&& ranged(store, all, width.size() as int)
            &&& total == edges_in(store, all, width.size() as int).len()
            &&& ds.len() > 0 ==> all.len() > 0
            &&& top % PAGE == BODY ==> all[0].leaf == top - BODY
            &&& in_extent(top as int) ==> forall|j: int| 0 <= j < all.len()
                ==> off_page(top - top % 16, page_end(top as int), #[trigger] all[j].leaf as int)
        },
        leaves_left(store, top as int, ds, width.size() as int, *old(marks))
            ==> r is Some && only(leaf_pages(leaves_of(store, ds)), *old(marks), *final(marks)),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that the check takes what was saved"
)]
pub(super) fn take_leaves<M: Memory>(
    store: &Store<M>,
    marks: &mut Marks,
    top: u64,
    dirs: &[u64],
    width: Width,
) -> Option<u64> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width.size() as int;
        let ghost ts = tables_of(store, ds);
        assert(leaves_of(store, ds.take(0)) =~= Seq::<Entry>::empty()) by {
            assert(tables_of(store, ds.take(0)) =~= Seq::<Seq<Entry>>::empty());
        }
        assert(pages + leaf_pages(Seq::<Entry>::empty()) =~= pages);
        assert(edges_in(store, Seq::<Entry>::empty(), w) =~= Seq::<(u32, Seq<u8>)>::empty()) by {
            assert(Seq::<Entry>::empty().map_values(|e: Entry| leaf_edges(store, e, w)) =~= Seq::<Seq<(u32, Seq<u8>)>>::empty());
        }
        let ghost all = leaves_of(store, ds);
        let ghost ps = leaf_pages(all);
        let ghost skip: int = if top % PAGE == BODY { 1 } else { 0 };
        let ghost left = leaves_left(store, top as int, ds, w, *marks);
        assert(leaf_pages(Seq::<Entry>::empty()) =~= Seq::<int>::empty());
    }
    let mut walk = Walk {
        fence: 0,
        hi: 0,
        total: 0,
    };
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= dirs@.len(),
            marks.spares(store.owned()),
            after(*marks, *old(marks)),
            after(*marks, before),
            kept(pages + leaf_pages(leaves_of(store, ds.take(k as int))), before, *marks),
            walked(store, leaves_of(store, ds.take(k as int)), w, walk),
            k > 0 ==> leaves_of(store, ds.take(k as int)).len() > 0,
            top % PAGE == BODY && k > 0 ==> leaves_of(store, ds.take(k as int))[0].leaf == top - BODY,
            in_extent(top as int) ==> forall|j: int| 0 <= j < leaves_of(store, ds.take(k as int)).len()
                ==> off_page(top - top % 16, page_end(top as int), #[trigger] leaves_of(store, ds.take(k as int))[j].leaf as int),
            left ==> only(leaf_pages(leaves_of(store, ds.take(k as int))), *old(marks), *marks),
        decreases dirs@.len() - k,
    ))]
    while k < dirs.len() {
        let &d = dirs.get(k)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost cur = leaves_of(store, ds.take(k as int));
            assert(d as int == ds[k as int]);
            assert(lists(store, d as int));
            assert forall|a: nat| d <= a < d + 4 implies #[trigger] store.owned().dom().contains(a) by {}
            if top % PAGE == BODY {
                assert(k == 0 && d == top);
                assert(cur =~= Seq::<Entry>::empty());
                assert forall|x: int| top - BODY <= x < top - BODY + PAGE implies #[trigger] fresh(before, *marks, x) by {
                    assert(fresh(before, *old(marks), x));
                    before.lemma_len();
                    assert(0 <= x / 16 < before.len() / 16) by (nonlinear_arith)
                        requires 0 <= x < before.len(), before.len() % 16 == 0;
                }
            }
        }
        let (n, _) = header(store, d);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *marks;
            let ghost more = table(store, d as int);
            lemma_flat_push(ts, k as int);
            lemma_flat_prefix(ts, k as int);
            lemma_flat_prefix(ts, k + 1);
            assert(tables_of(store, ds.take(k + 1)) =~= ts.take(k + 1));
            assert(tables_of(store, ds.take(k as int)) =~= ts.take(k as int));
            assert(ts[k as int] == more);
            assert(leaves_of(store, ds.take(k + 1)) == cur + more);
            if left {
                let next = cur + more;
                assert(next =~= all.take(next.len() as int));
                lemma_ranged_take(store, all, next.len() as int, w);
                if next.len() < all.len() {
                    lemma_edges_grow(store, all, next.len() as int, w);
                } else {
                    assert(all.take(next.len() as int) =~= all);
                }
                assert(leaf_pages(cur) =~= ps.take(cur.len() as int));
                lemma_still_free(ps, skip, cur.len() as int, *old(marks), *marks);
                let sk: int = if top % PAGE == BODY { 1 } else { 0 };
                assert forall|j: int| 0 <= j < leaf_pages(more).len() implies #[trigger] leaf_pages(more)[j] == ps[cur.len() + j] by {
                    assert(next[cur.len() + j] == more[j]);
                }
                lemma_part(ps, cur.len() as int, sk, leaf_pages(more), *marks);
                if top % PAGE == BODY {
                    assert(more[0] == all[0]);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(before), Ghost(pages), Ghost(cur));
        let fine = take_table(store, marks, (top, width), (d, n), &mut walk);
        if !fine {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(table(store, d as int).len() == n);
            if left {
                lemma_only_join(leaf_pages(cur), leaf_pages(more), *old(marks), mid, *marks);
                assert(leaf_pages(cur + more) =~= leaf_pages(cur) + leaf_pages(more));
            }
            if k > 0 {
                assert((cur + table(store, d as int))[0] == cur[0]);
            }
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ds.take(k as int) =~= ds);
    }
    Some(walk.total)
}
