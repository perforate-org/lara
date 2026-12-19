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
#[cfg(verus_keep_ghost)]
pub(in crate::bucket) use crate::store::anew as fresh;
use crate::store::memory::Memory;
use crate::store::{Marks, PAGE, Store};
use alloc::vec::Vec;

mod leaves;
#[cfg(verus_keep_ghost)]
mod whole;

#[cfg(verus_keep_ghost)]
verus! {

/// Byte `x` is one of those the graph holds for the hub page at `p`.
pub(in crate::bucket) open spec fn in_page(p: int, x: int) -> bool {
    page_start(p) <= x < page_end(p)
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

/// `now` took of `before` just the units of the `len` bytes at `offset`, if `took`, else none.
pub(in crate::bucket) open spec fn took_just(before: Marks, now: Marks, offset: int, len: int, took: bool) -> bool {
    forall|u: int| 0 <= u < before.len() / 16
        ==> #[trigger] now.taken(u) == (before.taken(u) || (took && offset / 16 <= u < (offset + len) / 16))
}

/// The bytes of the aligned page at `p` are free in `marks`.
pub(in crate::bucket) open spec fn page_free(p: int, marks: Marks) -> bool {
    forall|x: int| p <= x < p + PAGE ==> #[trigger] marks.free_at(x)
}

/// `pages` are aligned pages, apart.
pub(in crate::bucket) open spec fn apart(pages: Seq<int>) -> bool {
    &&& forall|i: int| 0 <= i < pages.len() ==> 0 <= #[trigger] pages[i] && pages[i] % PAGE as int == 0
    &&& forall|i: int, j: int| 0 <= i < j < pages.len() ==> #[trigger] pages[i] != #[trigger] pages[j]
}

/// The bytes of `pages` from the `from`-th on are free in `marks`.
pub(in crate::bucket) open spec fn free_from(pages: Seq<int>, from: int, marks: Marks) -> bool {
    forall|i: int, x: int| from <= i < pages.len() && #[trigger] in_page(pages[i], x) ==> marks.free_at(x)
}

/// Every byte whose unit `now` took of `before` is in one of `pages`.
pub(in crate::bucket) open spec fn only(pages: Seq<int>, before: Marks, now: Marks) -> bool {
    forall|x: int| #[trigger] fresh(before, now, x) ==> in_pages(pages, x)
}

/// Taking just the units of the `len` bytes at `offset`, if any, takes just bytes of them.
pub(in crate::bucket) proof fn lemma_took_bytes(before: Marks, now: Marks, offset: int, len: int, took: bool)
    requires
        0 <= offset,
        offset % 16 == 0,
        len % 16 == 0,
        took_just(before, now, offset, len, took),
    ensures
        forall|x: int| #[trigger] fresh(before, now, x) ==> took && offset <= x < offset + len,
{
    before.lemma_len();
    assert forall|x: int| #[trigger] fresh(before, now, x) implies took && offset <= x < offset + len by {
        assert(0 <= x / 16 < before.len() / 16) by (nonlinear_arith)
            requires 0 <= x < before.len(), before.len() % 16 == 0;
        assert(took && offset / 16 <= x / 16 < (offset + len) / 16);
        assert(offset <= x < offset + len) by (nonlinear_arith)
            requires offset % 16 == 0, len % 16 == 0, offset / 16 <= x / 16 < (offset + len) / 16, 0 <= offset, 0 <= x;
    }
}

/// Taking just the units of the aligned page at `p`, if any, takes only it.
pub(in crate::bucket) proof fn lemma_only_page(before: Marks, now: Marks, p: int, took: bool)
    requires
        0 <= p,
        p % PAGE as int == 0,
        took_just(before, now, p, PAGE as int, took),
    ensures
        only(seq![p], before, now),
        forall|x: int| #[trigger] fresh(before, now, x) ==> took,
{
    lemma_took_bytes(before, now, p, PAGE as int, took);
    assert forall|x: int| #[trigger] fresh(before, now, x) implies in_pages(seq![p], x) by {
        assert(seq![p][0] == p);
    }
}

/// Where the bytes [`take_top`] takes for the top at `t` start, and how many: its page, the
/// page its nook is in, or its extent.
pub(in crate::bucket) open spec fn top_span(t: int) -> (int, int) {
    if t % PAGE as int == 0 {
        (t, PAGE as int)
    } else if t % PAGE as int == BODY {
        (t - BODY, PAGE as int)
    } else {
        (t - t % 16, extent_len(t % 16))
    }
}

/// What [`take_top`] needs to take the top at `t`: it is a right directory whose level, room
/// and page are as a hub's top's, and its bytes are free in `marks`.
pub(in crate::bucket) open spec fn top_left<M: Memory>(store: &Store<M>, t: int, marks: Marks) -> bool {
    let (start, len) = top_span(t);
    &&& 0 <= t
    &&& directory_ok(store, t)
    &&& level_of(word_of(store, t)) <= 2
    &&& t % PAGE as int != 0 ==> level_of(word_of(store, t)) == 0
    &&& in_extent(t) ==> dir_max(t) < DIRECTORY_MAX
    &&& t % PAGE as int == BODY ==> store.owns(t - BODY, PAGE as int) && t - BODY + PAGE <= u64::MAX
    &&& forall|x: int| start <= x < start + len ==> #[trigger] marks.free_at(x)
}

/// Taking only `a` then only `b` takes only `a + b`.
pub(in crate::bucket) proof fn lemma_only_join(a: Seq<int>, b: Seq<int>, before: Marks, mid: Marks, now: Marks)
    requires
        only(a, before, mid),
        only(b, mid, now),
        after(mid, before),
        after(now, mid),
    ensures
        only(a + b, before, now),
{
    before.lemma_len();
    assert forall|x: int| #[trigger] fresh(before, now, x) implies in_pages(a + b, x) by {
        assert(0 <= x / 16 < before.len() / 16) by (nonlinear_arith)
            requires 0 <= x < before.len(), before.len() % 16 == 0;
        if mid.taken(x / 16) {
            assert(fresh(before, mid, x));
            let i = choose|i: int| 0 <= i < a.len() && page_start(#[trigger] a[i]) <= x < page_end(a[i]);
            assert((a + b)[i] == a[i]);
        } else {
            assert(fresh(mid, now, x));
            let i = choose|i: int| 0 <= i < b.len() && page_start(#[trigger] b[i]) <= x < page_end(b[i]);
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
}

/// Pages apart, free from the `s`-th on, stay free from the `k`-th on (and the `s`-th) after
/// only the first `k` were taken.
pub(in crate::bucket) proof fn lemma_still_free(pages: Seq<int>, s: int, k: int, before: Marks, now: Marks)
    requires
        apart(pages),
        0 <= s,
        0 <= k <= pages.len(),
        free_from(pages, s, before),
        only(pages.take(k), before, now),
        after(now, before),
    ensures
        free_from(pages, if k < s { s } else { k }, now),
{
    let from = if k < s { s } else { k };
    assert forall|i: int, x: int| from <= i < pages.len() && #[trigger] in_page(pages[i], x) implies now.free_at(x) by {
        assert(before.free_at(x));
        if now.taken(x / 16) {
            assert(fresh(before, now, x));
            let ps = pages.take(k);
            let j = choose|j: int| 0 <= j < ps.len() && page_start(#[trigger] ps[j]) <= x < page_end(ps[j]);
            assert(ps[j] == pages[j]);
            lemma_page_apart(pages[j], pages[i], x);
        }
    }
}

/// The page `k`-th of pages apart, free from the `k`-th on, is free.
pub(in crate::bucket) proof fn lemma_free_page(pages: Seq<int>, k: int, marks: Marks)
    requires
        apart(pages),
        0 <= k < pages.len(),
        free_from(pages, k, marks),
    ensures
        page_free(pages[k], marks),
{
    assert forall|x: int| pages[k] <= x < pages[k] + PAGE implies #[trigger] marks.free_at(x) by {
        assert(in_page(pages[k], x));
    }
}

/// Pages that run as `part` from the `lo`-th of pages apart, free from `s` past there on, are
/// apart and free from the `s`-th on.
pub(in crate::bucket) proof fn lemma_part(pages: Seq<int>, lo: int, s: int, part: Seq<int>, marks: Marks)
    requires
        apart(pages),
        0 <= lo,
        0 <= s,
        lo + part.len() <= pages.len(),
        free_from(pages, lo + s, marks),
        forall|j: int| 0 <= j < part.len() ==> #[trigger] part[j] == pages[lo + j],
    ensures
        apart(part),
        free_from(part, s, marks),
{
    assert forall|i: int, j: int| 0 <= i < j < part.len() implies #[trigger] part[i] != #[trigger] part[j] by {
        assert(pages[lo + i] != pages[lo + j]);
    }
    assert forall|i: int, x: int| s <= i < part.len() && #[trigger] in_page(part[i], x) implies marks.free_at(x) by {
        assert(in_page(pages[lo + i], x));
    }
}

/// The pages of the hub under `top` below its top and above its leaves: none under a lone
/// directory, else its roots and directories.
pub(in crate::bucket) open spec fn mids<M: Memory>(store: &Store<M>, top: int) -> Seq<int> {
    (heads(store, top) + dirs(store, top)).skip(1)
}

/// The roots of the hub under `top` send each target to the right directory, and its roots and
/// directories are pages of the graph's at their levels.
pub(in crate::bucket) open spec fn dirs_fine<M: Memory>(store: &Store<M>, top: int) -> bool {
    &&& level_of(word_of(store, top)) >= 1 ==> root_fine(store, top, true)
    &&& level_of(word_of(store, top)) == 1 ==> (forall|k: int| 0 <= k < listed(store, top).len()
        ==> lists_at(store, #[trigger] listed(store, top)[k], 0))
    &&& level_of(word_of(store, top)) == 2 ==> {
        &&& forall|k: int| 0 <= k < listed(store, top).len() ==> lists_at(store, #[trigger] listed(store, top)[k], 1)
        &&& forall|u: int| 0 <= u < listed(store, top).len() ==> root_fine(store, #[trigger] listed(store, top)[u], u == 0)
        &&& forall|k: int| 0 <= k < groups(store, top).flatten().len()
            ==> lists_at(store, #[trigger] groups(store, top).flatten()[k], 0)
    }
}

/// What [`take_dirs`] needs to take the directories under `top`: they are [`dirs_fine`], apart
/// and free in `marks`.
pub(in crate::bucket) open spec fn dirs_left<M: Memory>(store: &Store<M>, top: int, marks: Marks) -> bool {
    &&& apart(mids(store, top))
    &&& free_from(mids(store, top), 0, marks)
    &&& dirs_fine(store, top)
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
        took_just(*old(marks), *final(marks), offset as int, len as int, r),
        store.owns(offset as int, len as int) && offset % 16 == 0 && len % 16 == 0
            && (forall|x: int| offset <= x < offset + len ==> #[trigger] old(marks).free_at(x))
            ==> r,
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the store is for the proofs")
)]
fn take<M: Memory>(store: &Store<M>, marks: &mut Marks, offset: u64, len: u64) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *marks;
        if store.owns(offset as int, len as int) && offset % 16 == 0 && len % 16 == 0
            && (forall|x: int| offset <= x < offset + len ==> #[trigger] before.free_at(x)) {
            store.lemma_bounded(offset as int, len as int);
            before.lemma_fits(offset as int, len as int);
        }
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
        only(seq![p as int], *old(marks), *final(marks)),
        page_ok(store, p as int) && page_free(p as int, *old(marks)) ==> r,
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
        lemma_only_page(mid, *marks, p as int, r);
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
        only(seq![d as int], *old(marks), *final(marks)),
        lists_at(store, d as int, level) && page_free(d as int, *old(marks)) ==> r is Some,
))]
fn take_dir<M: Memory>(store: &Store<M>, marks: &mut Marks, d: u64, level: u8) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(before), Ghost(pages));
    let taken = take_page(store, marks, d);
    if !taken {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_not_extent(d as int);
        assert(dir_max(d as int) == DIRECTORY_MAX);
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
        forall|x: int| #[trigger] fresh(*old(marks), *final(marks), x)
            ==> top_span(top as int).0 <= x < top_span(top as int).0 + top_span(top as int).1,
        top_left(store, top as int, *old(marks)) ==> r is Some,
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
    #[cfg(verus_keep_ghost)]
    proof! {
        let t = top as int;
        assert((start as int, len as int) == top_span(t));
        assert(start % 16 == 0 && len % 16 == 0) by (nonlinear_arith)
            requires
                t % 4096 == 0 ==> start == t && len == 4096,
                t % 4096 == 4032 ==> start == t - 4032 && len == 4096,
                t % 4096 != 0 && t % 4096 != 4032 ==> start == t - t % 16
                    && (len == 2048 || len == 1024 || len == 512 || len == 256 || len == 128);
        if top_left(store, t, before) {
            if in_extent(t) {
                lemma_extent_apart(t);
            }
            if top % PAGE == 0 {
                assert(page_ok(store, t));
            } else if top % PAGE != BODY {
                assert(extent_ok(store, t));
            }
        }
    }
    let taken = take(store, marks, start, len);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_took_bytes(before, *marks, start as int, len as int, taken);
    }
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
        root_fine(store, root as int, at.0 == 0)
            && apart(listed(store, root as int))
            && free_from(listed(store, root as int), 0, *old(marks))
            && (forall|k: int| 0 <= k < listed(store, root as int).len() ==> lists_at(store, #[trigger] listed(store, root as int)[k], at.1))
            ==> r && only(listed(store, root as int), *old(marks), *final(marks)),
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
        let ghost left = root_fine(store, r, first) && apart(all) && free_from(all, 0, *marks)
            && (forall|k: int| 0 <= k < all.len() ==> lists_at(store, #[trigger] all[k], level));
        lemma_entries(store, r, n as int);
        assert(all.len() == n);
        assert(all.take(0) =~= Seq::<int>::empty());
    }
    let mut prev: u32 = 0;
    let mut k: u32 = 0;
    // Bound: constant: a directory's entries are the low 16 bits of its header.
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
            left ==> only(all.take(k as int), *old(marks), *marks),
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
            if left {
                lemma_still_free(all, 0, k as int, *old(marks), *marks);
                lemma_free_page(all, k as int, *marks);
                assert(lists_at(store, all[k as int], level));
            }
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
            if left {
                lemma_only_join(all.take(k as int), seq![e.leaf as int], *old(marks), mid, *marks);
                assert(all.take(k + 1) =~= all.take(k as int) + seq![e.leaf as int]);
            }
        }
        let lead = Entry::read(store, e.leaf, 0);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(table(store, e.leaf as int)[0] == lead);
            if left && k > 0 {
                assert(fence_of(store, r, k - 1) <= fence_of(store, r, k as int));
            }
        }
        if !fence_fits(e.fence, lead.fence, (k, place, prev)) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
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
        (forall|u: int| 0 <= u < heads@.len() ==> root_fine(store, #[trigger] listed(store, top as int)[u], u == 0))
            && apart(groups(store, top as int).flatten())
            && free_from(groups(store, top as int).flatten(), 0, *old(marks))
            && (forall|k: int| 0 <= k < groups(store, top as int).flatten().len()
                ==> lists_at(store, #[trigger] groups(store, top as int).flatten()[k], 0))
            ==> r && only(groups(store, top as int).flatten(), *old(marks), *final(marks)),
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
        let ghost flat = gs.flatten();
        let ghost left = (forall|u: int| 0 <= u < heads@.len() ==> root_fine(store, #[trigger] listed(store, t)[u], u == 0))
            && apart(flat) && free_from(flat, 0, *marks)
            && (forall|k: int| 0 <= k < flat.len() ==> lists_at(store, #[trigger] flat[k], 0));
        assert(gs.take(0).flatten() =~= Seq::<int>::empty()) by {
            assert(gs.take(0) =~= Seq::<Seq<int>>::empty());
        }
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
            left ==> only(gs.take(u as int).flatten(), *old(marks), *marks),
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
            if left {
                let g = gs.take(u as int).flatten();
                let more = gs[u as int];
                lemma_flat_prefix(gs, u as int);
                lemma_flat_prefix(gs, u + 1);
                lemma_flat_push(gs, u as int);
                assert(flat.take(g.len() as int) =~= g);
                lemma_still_free(flat, 0, g.len() as int, *old(marks), *marks);
                assert forall|j: int| 0 <= j < more.len() implies #[trigger] more[j] == flat[g.len() + j] by {
                    assert(gs.take(u + 1).flatten()[g.len() + j] == more[j]);
                }
                lemma_part(flat, g.len() as int, 0, more, *marks);
                assert forall|j: int| 0 <= j < more.len() implies lists_at(store, #[trigger] more[j], 0) by {
                    assert(more[j] == flat[g.len() + j]);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *marks;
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
            if left {
                lemma_only_join(g, more, *old(marks), mid, *marks);
            }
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
        dirs_left(store, top as int, *old(marks)) ==> r is Some && only(mids(store, top as int), *old(marks), *final(marks)),
))]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that the check takes what was saved"
)]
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
        let ghost left = dirs_left(store, t, *marks);
        let ghost up = listed(store, t);
        let ghost ms = mids(store, t);
        let ghost start = *marks;
        lemma_entries(store, t, count_of(word_of(store, t)) as int);
        assert(up.len() == count_of(word_of(store, t)));
    }
    let mut dirs = Vec::new();
    if level == 0 {
        dirs.push(top);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hs + ds =~= seq![t]);
            assert(dirs@.len() == 1 && dirs@[0] == top);
            assert(ms =~= Seq::<int>::empty());
        }
    } else if level == 1 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ms =~= up);

        }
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
        proof! {
            let flat = groups(store, t).flatten();
            assert(ms =~= up + flat);
            if left {
                assert forall|j: int| 0 <= j < up.len() implies #[trigger] up[j] == ms[0 + j] by {}
                lemma_part(ms, 0, 0, up, *marks);
            }
        }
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
            let flat = groups(store, t).flatten();
            if left {
                assert(ms.take(up.len() as int) =~= up);
                lemma_still_free(ms, 0, up.len() as int, start, *marks);
                assert forall|j: int| 0 <= j < flat.len() implies #[trigger] flat[j] == ms[up.len() + j] by {}
                lemma_part(ms, up.len() as int, 0, flat, *marks);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *marks;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(before), Ghost(upper));
        let fine = take_groups(store, marks, top, &ups, &mut dirs);
        if !fine {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                let gs = groups(store, t);
                lemma_only_join(up, gs.flatten(), start, mid, *marks);
                assert(gs.len() == up.len());
                assert(gs[0] == listed(store, up[0]));
                assert(lists_at(store, up[0], 1));
                lemma_entries(store, up[0], count_of(word_of(store, up[0])) as int);
                lemma_flat_push(gs, 0);
                lemma_flat_prefix(gs, 1);
                assert(gs.take(0).flatten() =~= Seq::<int>::empty()) by {
                    assert(gs.take(0) =~= Seq::<Seq<int>>::empty());
                }
                assert(gs.take(1).flatten().len() >= 1);
            }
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
            ==> r && forall|x: int| #[trigger] fresh(*old(marks), *final(marks), x)
                ==> pages_set(hub_pages(store, top as int)).contains(x as nat),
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
        let ghost w = width.size() as int;
        let ghost left = hub_ok(store, t, count as int, w)
            && (forall|x: nat| #[trigger] pages_set(hub_pages(store, t)).contains(x) ==> before.free_at(x as int));
        let ghost q = whole::below(store, t);
        let ghost ms = mids(store, t);
        let ghost lp = leaf_pages(hub_leaves(store, t));
        if left {
            lemma_pages_placed(store, t);
            assert forall|x: int| #[trigger] in_pages(hub_pages(store, t), x) implies before.free_at(x) by {
                if x >= 0 {
                    assert(pages_set(hub_pages(store, t)).contains(x as nat));
                } else {
                    let i = choose|i: int| 0 <= i < hub_pages(store, t).len()
                        && page_start(#[trigger] hub_pages(store, t)[i]) <= x < page_end(hub_pages(store, t)[i]);
                    assert(hub_pages(store, t)[i] >= 0);
                }
            }
            whole::lemma_top_left(store, t, count as int, w, before);
        }
    }
    let Some((_, level)) = take_top(store, marks, top) else {
        return false;
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost topped = *marks;
        let ghost hs = heads(store, t);
        let ghost ds = dirs(store, t);
        if left {
            whole::lemma_topped(store, t, count as int, w, before, topped);
            whole::lemma_hub_shape(store, t, count as int, w);
            if top % PAGE != BODY {
                assert forall|j: int| 0 <= j < ms.len() implies #[trigger] ms[j] == q[0 + j] by {}
                lemma_part(q, 0, 0, ms, topped);
            }
        }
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
    proof! {
        if left {
            let skip = whole::nook_skip(t);
            assert(q.take(ms.len() as int) =~= ms);
            lemma_still_free(q, skip, ms.len() as int, topped, *marks);
            assert forall|j: int| 0 <= j < lp.len() implies #[trigger] lp[j] == q[ms.len() + j] by {}
            lemma_part(q, ms.len() as int, skip, lp, *marks);
            assert(hub_leaves(store, t) == leaves_of(store, ds));
            if top % PAGE == BODY {
                assert(hub_leaves(store, t)[0].leaf == t - BODY);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost dirsed = *marks;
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
        if left {
            whole::lemma_hub_only(store, t, count as int, w, (before, topped, dirsed, *marks));
            lemma_pages_placed(store, t);
        }
    }
    whole
}
