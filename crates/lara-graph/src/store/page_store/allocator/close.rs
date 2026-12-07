//! Proofs that writing back an open chunk page, freeing a page and taking a whole page leave the
//! directory well formed.

use vstd::prelude::*;

use super::model::*;
use super::steps::*;
use super::{Listing, OpenChunk};
use crate::store::page_store::Extent;
use crate::store::page_store::class::{bytes, lemma_class, per};
use crate::store::page_store::{ByteClass, PageId, PageRecord};

verus! {

/// Nothing but the open page's record differs between `o` and `f`, and the records that do keep
/// their use: so every page but the open one stays as well formed as it was.
pub(super) open spec fn same_use(a: PageRecord, b: PageRecord) -> bool {
    match (a, b) {
        (
            PageRecord::Chunk { class: c1, pool: p1, used: u1, slots: s1, .. },
            PageRecord::Chunk { class: c2, pool: p2, used: u2, slots: s2, .. },
        ) => c1 == c2 && p1 == p2 && u1 == u2 && s1 == s2,
        _ => a == b,
    }
}

/// Page `q` keeps its use and its slab links: it stays well formed, and owns the same extents.
pub(super) proof fn lemma_page_kept(o: DirView, f: DirView, wo: Lists, wf: Lists, q: u32, open: bool, open2: bool)
    requires
        q < o.minted,
        o.minted == f.minted,
        page_ok(o, q, (wo.slabs)(q), open),
        same_use((o.records)(q), (f.records)(q)),
        (wf.slabs)(q) == (wo.slabs)(q),
        forall|i: u16| #[trigger] (f.links)((q, i)) == (o.links)((q, i)),
        open2 || !open || match (o.records)(q) {
            PageRecord::Chunk { used, .. } => 1 <= used,
            _ => true,
        },
    ensures
        page_ok(f, q, (wf.slabs)(q), open2),
        forall|c: u8, i: u16| #[trigger] owns(f, wf.slabs, (q, c, i)) == owns(o, wo.slabs, (q, c, i)),
{
}

/// A change to partial list `l` and its pages leaves every other partial list as it was.
proof fn lemma_other_lanes(o: DirView, f: DirView, w: Lists, l: u64, p: u32)
    requires
        holds_x(o, w, Some(p)),
        l < lanes(),
        p < o.minted,
        lane_of_record((o.records)(p)) == Some(l),
        f.minted == o.minted,
        forall|l2: u64| l2 != l ==> #[trigger] (f.heads)(l2) == (o.heads)(l2),
        forall|q: u32| !(w.lanes)(l).contains(q) && q != p ==> #[trigger] (f.records)(q) == (o.records)(q),
    ensures
        forall|l2: u64| l2 < lanes() && l2 != l ==> lane_chain(f, l2, #[trigger] (w.lanes)(l2), None),
{
    let s = (w.lanes)(l);
    assert forall|l2: u64| l2 < lanes() && l2 != l implies lane_chain(f, l2, #[trigger] (w.lanes)(l2), None) by {
        let s2 = (w.lanes)(l2);
        assert forall|j: int| 0 <= j < s2.len() implies (f.records)(#[trigger] s2[j]) == (o.records)(s2[j]) by {
            assert(s2.contains(s2[j]));
            lemma_in_lane(o, l2, s2, Some(p), s2[j]);
            if s.contains(s2[j]) {
                lemma_in_lane(o, l, s, Some(p), s2[j]);
            }
        }
        if s2.contains(p) {
            lemma_in_lane(o, l2, s2, Some(p), p);
        }
        lemma_lane_frame(o, f, l2, s2, Some(p), None);
    }
}

/// A change to partial list `l`, its pages and chunk page `p` leaves the free list as it was.
proof fn lemma_free_kept(o: DirView, f: DirView, w: Lists, l: u64, p: u32)
    requires
        holds_x(o, w, Some(p)),
        l < lanes(),
        is_chunk((o.records)(p)),
        f.minted == o.minted,
        f.free_head == o.free_head,
        f.free_count == o.free_count,
        forall|q: u32| !(w.lanes)(l).contains(q) && q != p ==> #[trigger] (f.records)(q) == (o.records)(q),
    ensures
        free_chain(f, w.free),
{
    let s = (w.lanes)(l);
    assert forall|j: int| 0 <= j < w.free.len() implies (f.records)(#[trigger] w.free[j]) == (o.records)(w.free[j]) by {
        assert(w.free.contains(w.free[j]));
        lemma_in_free(o, w.free, w.free[j]);
        if s.contains(w.free[j]) {
            lemma_in_lane(o, l, s, Some(p), w.free[j]);
        }
    }
    lemma_free_frame(o, f, w.free);
}

/// A change to partial list `l` and its pages leaves the free list and every other partial list
/// as they were.
proof fn lemma_other_lists(o: DirView, f: DirView, w: Lists, l: u64, p: u32)
    requires
        holds_x(o, w, Some(p)),
        l < lanes(),
        p < o.minted,
        lane_of_record((o.records)(p)) == Some(l),
        f.minted == o.minted,
        f.free_head == o.free_head,
        f.free_count == o.free_count,
        forall|l2: u64| l2 != l ==> #[trigger] (f.heads)(l2) == (o.heads)(l2),
        forall|q: u32| !(w.lanes)(l).contains(q) && q != p ==> #[trigger] (f.records)(q) == (o.records)(q),
    ensures
        free_chain(f, w.free),
        forall|l2: u64| l2 < lanes() && l2 != l ==> lane_chain(f, l2, #[trigger] (w.lanes)(l2), None),
{
    lemma_free_kept(o, f, w, l, p);
    lemma_other_lanes(o, f, w, l, p);
}

/// A change that keeps every page's use and slab links, with each listed page still filed, keeps
/// every page well formed and the same extents allocated.
proof fn lemma_pages(o: DirView, f: DirView, w: Lists, w2: Lists, l: u64, p: u32)
    requires
        holds_x(o, w, Some(p)),
        p < o.minted,
        f.minted == o.minted,
        w2.slabs == w.slabs,
        w2.free == w.free,
        forall|l2: u64| l2 != l ==> #[trigger] (w2.lanes)(l2) == (w.lanes)(l2),
        forall|q: u32| #[trigger] same_use((o.records)(q), (f.records)(q)),
        forall|q: u32, i: u16| #[trigger] (f.links)((q, i)) == (o.links)((q, i)),
        match (o.records)(p) {
            PageRecord::Chunk { used, .. } => 1 <= used,
            _ => true,
        },
        forall|q: u32| q != p && (w.lanes)(l).contains(q) ==> #[trigger] (w2.lanes)(l).contains(q),
        filed(f, w2, p),
    ensures
        forall|q: u32| q < f.minted ==> page_ok(f, q, #[trigger] (w2.slabs)(q), None::<u32> == Some(q)),
        forall|q: u32| q < f.minted && None::<u32> != Some(q) ==> #[trigger] filed(f, w2, q),
        kept(o, w.slabs, f, w2.slabs),
{
    assert forall|q: u32| q < f.minted implies page_ok(f, q, #[trigger] (w2.slabs)(q), None::<u32> == Some(q)) by {
        assert(page_ok(o, q, (w.slabs)(q), Some(p) == Some(q)));
        lemma_page_kept(o, f, w, w2, q, Some(p) == Some(q), false);
    }
    assert forall|q: u32| q < f.minted && None::<u32> != Some(q) implies #[trigger] filed(f, w2, q) by {
        if q != p {
            assert(filed(o, w, q));
            assert(same_use((o.records)(q), (f.records)(q)));
        }
    }
    assert forall|key: Key| #[trigger] owns(f, w2.slabs, key) == owns(o, w.slabs, key) by {
        if key.0 < f.minted {
            assert(page_ok(o, key.0, (w.slabs)(key.0), Some(p) == Some(key.0)));
            lemma_page_kept(o, f, w, w2, key.0, Some(p) == Some(key.0), Some(p) == Some(key.0));
        }
    }
}

/// A chunk page off every partial list, or one written as it was.
proof fn lemma_settle_keep(v: DirView, w: Lists, c: OpenChunk, class: ByteClass)
    requires
        checked_out(v, w, c, class),
        1 <= c.used,
        c.listed() == (c.used < per(class)),
    ensures
        holds(overlay(v, c, class), w),
{
    lemma_class(class);
    let p = c.page.0;
    let l = lane_of(c.pool, class);
    let o = overlay(v, c, class);
    assert forall|l2: u64| l2 < lanes() implies lane_chain(o, l2, #[trigger] (w.lanes)(l2), None) by {
        let s = (w.lanes)(l2);
        if l2 != l && s.contains(p) {
            lemma_in_lane(o, l2, s, Some(p), p);
        }
        lemma_lane_keep(o, o, l2, s, Some(p), None);
    }
    assert forall|q: u32| q < o.minted implies page_ok(o, q, #[trigger] (w.slabs)(q), None::<u32> == Some(q)) by {
        assert(page_ok(o, q, (w.slabs)(q), Some(p) == Some(q)));
    }
    assert forall|q: u32| q < o.minted && None::<u32> != Some(q) implies #[trigger] filed(o, w, q) by {
        if q != p {
            assert(filed(o, w, q));
        }
    }
}

/// What a full chunk page coming off its partial list does to the directory: the list loses it.
proof fn lemma_unlink_view(v: DirView, w: Lists, c: OpenChunk, class: ByteClass) -> (k: int)
    requires
        checked_out(v, w, c, class),
        c.listed(),
    ensures
        0 <= k < (w.lanes)(lane_of(c.pool, class)).len(),
        (w.lanes)(lane_of(c.pool, class))[k] == c.page.0,
        link_ok(v, c.prev),
        link_ok(v, c.next),
        ({
            let l = lane_of(c.pool, class);
            let s = (w.lanes)(l);
            let o = overlay(v, c, class);
            let f = with_record(unlinked(v, l, c.prev, c.next), c.page.0, chunk_record(OpenChunk { prev: None, next: None, ..c }, class));
            &&& lane_chain(f, l, s.remove(k), None)
            &&& f.minted == o.minted
            &&& f.free_head == o.free_head
            &&& f.links == o.links
            &&& forall|l2: u64| l2 != l ==> #[trigger] (f.heads)(l2) == (o.heads)(l2)
            &&& forall|q: u32| !s.contains(q) ==> #[trigger] (f.records)(q) == (o.records)(q)
            &&& forall|q: u32| s.contains(q) && q != c.page.0 ==> #[trigger] same_use((o.records)(q), (f.records)(q))
            &&& same_use((o.records)(c.page.0), (f.records)(c.page.0))
        }),
{
    lemma_class(class);
    let p = c.page.0;
    let l = lane_of(c.pool, class);
    let o = overlay(v, c, class);
    let s = (w.lanes)(l);
    let k = choose|k: int| 0 <= k < s.len() && s[k] == p;
    assert(listed((o.records)(s[k]), l, at(s, k - 1), at(s, k + 1), Some(p) == Some(s[k])));
    if k > 0 {
        assert(listed((o.records)(s[k - 1]), l, at(s, k - 2), at(s, k), Some(p) == Some(s[k - 1])));
    }
    if k + 1 < s.len() {
        assert(listed((o.records)(s[k + 1]), l, at(s, k), at(s, k + 2), Some(p) == Some(s[k + 1])));
    }
    let r0 = chunk_record(OpenChunk { prev: None, next: None, ..c }, class);
    lemma_unlink(o, l, s, Some(p), k, r0);
    let g = with_record(unlinked(o, l, at(s, k - 1), at(s, k + 1)), p, r0);
    let f = with_record(unlinked(v, l, c.prev, c.next), p, r0);
    assert(f.records =~= g.records);
    assert(f.heads =~= g.heads);
    assert(f == g);
    lemma_remove_distinct(s, k);
    lemma_lane_closed(f, l, s.remove(k), p);
    assert forall|q: u32| s.contains(q) && q != p implies #[trigger] same_use((o.records)(q), (f.records)(q)) by {
        lemma_in_lane(o, l, s, Some(p), q);
    }
    k
}

/// A full chunk page comes off its partial list.
proof fn lemma_settle_unlink(v: DirView, w: Lists, c: OpenChunk, class: ByteClass) -> (w2: Lists)
    requires
        checked_out(v, w, c, class),
        c.listed(),
        c.used == per(class),
    ensures
        link_ok(v, c.prev),
        link_ok(v, c.next),
        holds(settled(v, class, c), w2),
        kept(overlay(v, c, class), w.slabs, settled(v, class, c), w2.slabs),
{
    lemma_class(class);
    let p = c.page.0;
    let l = lane_of(c.pool, class);
    let o = overlay(v, c, class);
    let s = (w.lanes)(l);
    let k = lemma_unlink_view(v, w, c, class);
    let f = settled(v, class, c);
    let t = s.remove(k);
    lemma_remove_distinct(s, k);
    let w2 = Lists { lanes: put(w.lanes, l, t), ..w };
    lemma_other_lists(o, f, w, l, p);
    assert forall|q: u32| #[trigger] same_use((o.records)(q), (f.records)(q)) by {
        if !s.contains(q) {
            assert((f.records)(q) == (o.records)(q));
        }
    }
    assert forall|q: u32| q != p && s.contains(q) implies #[trigger] (w2.lanes)(l).contains(q) by {}
    lemma_pages(o, f, w, w2, l, p);
    w2
}

/// A chunk page with a free extent, off its partial list, goes on it.
proof fn lemma_settle_push(v: DirView, w: Lists, c: OpenChunk, class: ByteClass) -> (w2: Lists)
    requires
        checked_out(v, w, c, class),
        !c.listed(),
        1 <= c.used < per(class),
    ensures
        link_ok(v, (v.heads)(lane_of(c.pool, class))),
        holds(settled(v, class, c), w2),
        kept(overlay(v, c, class), w.slabs, settled(v, class, c), w2.slabs),
{
    lemma_class(class);
    let p = c.page.0;
    let l = lane_of(c.pool, class);
    let o = overlay(v, c, class);
    let s = (w.lanes)(l);
    if s.len() > 0 {
        assert(listed((o.records)(s[0]), l, at(s, -1), at(s, 1), Some(p) == Some(s[0])));
        assert(s.contains(s[0]));
    }
    let r1 = chunk_record(OpenChunk { prev: None, next: (v.heads)(l), ..c }, class);
    lemma_push(o, l, s, Some(p), p, r1);
    let t = seq![p] + s;
    let g = with_record(pushed(o, l, PageId(p)), p, r1);
    let f = settled(v, class, c);
    assert(f.records =~= g.records);
    assert(f.heads =~= g.heads);
    assert(f == g);
    lemma_push_distinct(s, p);
    let w2 = Lists { lanes: put(w.lanes, l, t), ..w };
    assert(lane_chain(f, l, t, None)) by {
        lemma_lane_keep(f, f, l, t, Some(p), None);
    }
    lemma_other_lists(o, f, w, l, p);
    assert forall|l2: u64| l2 < lanes() implies lane_chain(f, l2, #[trigger] (w2.lanes)(l2), None) by {
        if l2 != l {
            assert(lane_chain(f, l2, (w.lanes)(l2), None));
        }
    }
    assert forall|q: u32| q < f.minted implies page_ok(f, q, #[trigger] (w2.slabs)(q), None::<u32> == Some(q)) by {
        assert(page_ok(o, q, (w.slabs)(q), Some(p) == Some(q)));
        if s.contains(q) {
            lemma_in_lane(o, l, s, Some(p), q);
        }
        lemma_page_kept(o, f, w, w2, q, Some(p) == Some(q), false);
    }
    assert forall|q: u32| q < f.minted && None::<u32> != Some(q) implies #[trigger] filed(f, w2, q) by {
        if q != p {
            assert(filed(o, w, q));
            if s.contains(q) {
                lemma_in_lane(o, l, s, Some(p), q);
            }
        }
    }
    assert forall|key: Key| #[trigger] owns(f, w2.slabs, key) == owns(o, w.slabs, key) by {
        if key.0 < f.minted {
            if s.contains(key.0) {
                lemma_in_lane(o, l, s, Some(p), key.0);
            }
            assert(page_ok(o, key.0, (w.slabs)(key.0), Some(p) == Some(key.0)));
            lemma_page_kept(o, f, w, w2, key.0, Some(p) == Some(key.0), Some(p) == Some(key.0));
        }
    }
    w2
}

/// Writing back an open chunk page that holds an extent leaves the directory well formed, with
/// the extents it had.
pub(super) proof fn lemma_settle(v: DirView, w: Lists, c: OpenChunk, class: ByteClass) -> (w2: Lists)
    requires
        checked_out(v, w, c, class),
        1 <= c.used,
    ensures
        settle_ready(v, c, class),
        holds(settled(v, class, c), w2),
        kept(overlay(v, c, class), w.slabs, settled(v, class, c), w2.slabs),
{
    lemma_checked_slots(v, w, c, class);
    let room = c.used < per(class);
    if c.listed() && !room {
        lemma_settle_unlink(v, w, c, class)
    } else if !c.listed() && room {
        lemma_settle_push(v, w, c, class)
    } else {
        lemma_settle_keep(v, w, c, class);
        assert(settled(v, class, c) == overlay(v, c, class));
        w
    }
}

// --- returning extents ------------------------------------------------------------------------

/// Opening the chunk page an extent is returned to.
pub(super) proof fn lemma_release_open(v: DirView, w: Lists, p: PageId, class: ByteClass)
    requires
        holds(v, w),
        p.0 < v.minted,
        is_chunk((v.records)(p.0)),
        match (v.records)(p.0) {
            PageRecord::Chunk { class: c2, .. } => c2.spec_id() == class.spec_id(),
            _ => false,
        },
    ensures
        checked_out(v, w, release_chunk(p, (v.records)(p.0), class), class),
        overlay(v, release_chunk(p, (v.records)(p.0), class), class) == v,
        1 <= release_chunk(p, (v.records)(p.0), class).used,
{
    let r = (v.records)(p.0);
    let c = release_chunk(p, r, class);
    assert(page_ok(v, p.0, (w.slabs)(p.0), None::<u32> == Some(p.0)));
    match r {
        PageRecord::Chunk { class: c2, .. } => {
            crate::store::page_store::class::lemma_same_class(c2, class);
        },
        _ => {},
    }
    lemma_class(class);
    assert(chunk_record(c, class) == r);
    assert(put(v.records, p.0, r) =~= v.records);
    assert(overlay(v, c, class) == v);
    lemma_weaken(v, w, p.0);
    let l = lane_of(c.pool, class);
    assert(filed(v, w, p.0));
    if (w.lanes)(l).contains(p.0) {
        let s = (w.lanes)(l);
        let k = choose|k: int| 0 <= k < s.len() && s[k] == p.0;
        assert(lane_chain(v, l, s, None));
        assert(listed((v.records)(s[k]), l, at(s, k - 1), at(s, k + 1), None::<u32> == Some(s[k])));
    }
}

/// Returning an extent of an open chunk page: it frees that extent alone.
pub(super) proof fn lemma_untake(
    v: DirView,
    w: Lists,
    c: OpenChunk,
    v2: DirView,
    c2: OpenChunk,
    class: ByteClass,
    free2: Seq<u16>,
    index: u16,
)
    requires
        checked_out(v, w, c, class),
        c2.page == c.page,
        c2.pool == c.pool,
        c2.prev == c.prev,
        c2.next == c.next,
        c2.listed() == c.listed(),
        c2.used + 1 == c.used,
        v2.minted == v.minted,
        v2.free_head == v.free_head,
        v2.free_count == v.free_count,
        v2.heads == v.heads,
        v2.records == v.records,
        forall|q: u32, i: u16| q != c.page.0 ==> #[trigger] (v2.links)((q, i)) == (v.links)((q, i)),
        slots_ok(v2, c.page.0, class, c2.used, c2.slots, free2),
        taken(c.slots, per(class), (w.slabs)(c.page.0), index),
        !taken(c2.slots, per(class), free2, index),
        forall|i: u16| i != index ==> taken(c2.slots, per(class), free2, i) == taken(c.slots, per(class), (w.slabs)(c.page.0), i),
    ensures
        checked_out(v2, Lists { slabs: put(w.slabs, c.page.0, free2), ..w }, c2, class),
        shrank(overlay(v, c, class), w.slabs, overlay(v2, c2, class), put(w.slabs, c.page.0, free2), (c.page.0, class.spec_id(), index)),
{
    lemma_class(class);
    let p = c.page.0;
    let o1 = overlay(v, c, class);
    let o2 = overlay(v2, c2, class);
    let w2 = Lists { slabs: put(w.slabs, p, free2), ..w };
    assert(!w.free.contains(p)) by {
        if w.free.contains(p) {
            lemma_in_free(o1, w.free, p);
        }
    }
    assert forall|k: int| 0 <= k < w.free.len() implies (o2.records)(#[trigger] w.free[k]) == (o1.records)(w.free[k]) by {
        assert(w.free.contains(w.free[k]));
    }
    lemma_free_frame(o1, o2, w.free);
    assert forall|l: u64| l < lanes() implies lane_chain(o2, l, #[trigger] (w2.lanes)(l), Some(p)) by {
        lemma_lane_keep(o1, o2, l, (w.lanes)(l), Some(p), Some(p));
    }
    assert forall|q: u32| q < o2.minted implies page_ok(o2, q, #[trigger] (w2.slabs)(q), Some(p) == Some(q)) by {
        assert(page_ok(o1, q, (w.slabs)(q), Some(p) == Some(q)));
        if q != p {
            lemma_page_kept(o1, o2, w, w2, q, false, false);
        }
    }
    assert forall|q: u32| q < o2.minted && Some(p) != Some(q) implies #[trigger] filed(o2, w2, q) by {
        assert(filed(o1, w, q));
    }
    assert forall|k: Key| #[trigger] owns(o2, w2.slabs, k) == (owns(o1, w.slabs, k) && k != (p, class.spec_id(), index)) by {
        if k.0 == p && k.2 != index {
            assert(taken(c2.slots, per(class), free2, k.2) == taken(c.slots, per(class), (w.slabs)(p), k.2));
        }
        if k.0 != p && k.0 < o1.minted {
            assert(page_ok(o1, k.0, (w.slabs)(k.0), false));
            lemma_page_kept(o1, o2, w, w2, k.0, false, false);
        }
    }
}

/// An open chunk page that holds nothing.
proof fn lemma_nothing_taken(v: DirView, w: Lists, c: OpenChunk, class: ByteClass)
    requires
        checked_out(v, w, c, class),
        c.used == 0,
    ensures
        forall|i: u16| !#[trigger] taken(c.slots, per(class), (w.slabs)(c.page.0), i),
{
    lemma_class(class);
    lemma_checked_slots(v, w, c, class);
    lemma_tally_empty(c.slots, (w.slabs)(c.page.0), per(class), per(class) as nat);
    assert forall|i: u16| !#[trigger] taken(c.slots, per(class), (w.slabs)(c.page.0), i) by {
        if (i as nat) < per(class) as nat {
        }
    }
}

/// An empty open chunk page goes back to the free list: the directory stays well formed, with the
/// extents it had.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_empty(v: DirView, w: Lists, c: OpenChunk, class: ByteClass) -> (w2: Lists)
    requires
        checked_out(v, w, c, class),
        c.used == 0,
    ensures
        lane_of(c.pool, class) < lanes(),
        c.page.0 < v.minted,
        c.listed() ==> link_ok(v, c.prev) && link_ok(v, c.next),
        holds(emptied(v, c, class), w2),
        kept(overlay(v, c, class), w.slabs, emptied(v, c, class), w2.slabs),
{
    lemma_class(class);
    lemma_nothing_taken(v, w, c, class);
    let p = c.page.0;
    let l = lane_of(c.pool, class);
    let o = overlay(v, c, class);
    let s = (w.lanes)(l);
    let e = emptied(v, c, class);
    let fr = PageRecord::Free { next: v.free_head };
    let u = if c.listed() { unlinked(o, l, c.prev, c.next) } else { o };
    let w2 = if c.listed() {
        Lists { free: seq![p] + w.free, lanes: put(w.lanes, l, s.remove(choose|k: int| 0 <= k < s.len() && s[k] == p)), ..w }
    } else {
        Lists { free: seq![p] + w.free, ..w }
    };
    if c.listed() {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == p;
        assert(listed((o.records)(s[k]), l, at(s, k - 1), at(s, k + 1), Some(p) == Some(s[k])));
        if k > 0 {
            assert(listed((o.records)(s[k - 1]), l, at(s, k - 2), at(s, k), Some(p) == Some(s[k - 1])));
        }
        if k + 1 < s.len() {
            assert(listed((o.records)(s[k + 1]), l, at(s, k), at(s, k + 2), Some(p) == Some(s[k + 1])));
        }
        lemma_unlink(o, l, s, Some(p), k, fr);
        lemma_remove_distinct(s, k);
        lemma_lane_closed(with_record(u, p, fr), l, s.remove(k), p);
        lemma_other_lists(o, u, w, l, p);
        assert forall|q: u32| s.contains(q) && q != p implies #[trigger] same_use((o.records)(q), (u.records)(q)) by {
            lemma_in_lane(o, l, s, Some(p), q);
        }
    } else {
        lemma_free_frame(o, u, w.free);
    }
    assert(!w.free.contains(p)) by {
        if w.free.contains(p) {
            lemma_in_free(o, w.free, p);
        }
    }
    lemma_free_push(u, w.free, p);
    assert(e.records =~= given(u, c.page).records);
    assert(e.heads =~= given(u, c.page).heads);
    assert(e == given(u, c.page));
    assert forall|l2: u64| l2 < lanes() implies lane_chain(e, l2, #[trigger] (w2.lanes)(l2), None) by {
        if c.listed() && l2 == l {
            lemma_lane_frame(with_record(u, p, fr), e, l, (w2.lanes)(l), None, None);
        } else {
            let s2 = (w.lanes)(l2);
            if s2.contains(p) {
                lemma_in_lane(o, l2, s2, Some(p), p);
            }
            assert forall|j: int| 0 <= j < s2.len() implies (e.records)(#[trigger] s2[j]) == (o.records)(s2[j]) by {
                assert(s2.contains(s2[j]));
                lemma_in_lane(o, l2, s2, Some(p), s2[j]);
                if c.listed() && s.contains(s2[j]) {
                    lemma_in_lane(o, l, s, Some(p), s2[j]);
                }
            }
            lemma_lane_frame(o, e, l2, s2, Some(p), None);
        }
    }
    assert forall|q: u32| q < e.minted implies page_ok(e, q, #[trigger] (w2.slabs)(q), None::<u32> == Some(q)) by {
        if q != p {
            assert(page_ok(o, q, (w.slabs)(q), false));
            if c.listed() && s.contains(q) {
                lemma_in_lane(o, l, s, Some(p), q);
            }
            lemma_page_kept(o, e, w, w2, q, false, false);
        }
    }
    assert forall|q: u32| q < e.minted && None::<u32> != Some(q) implies #[trigger] filed(e, w2, q) by {
        if q != p {
            assert(filed(o, w, q));
            if c.listed() && s.contains(q) {
                lemma_in_lane(o, l, s, Some(p), q);
            }
        }
    }
    assert forall|key: Key| #[trigger] owns(e, w2.slabs, key) == owns(o, w.slabs, key) by {
        if key.0 < e.minted && key.0 != p {
            assert(page_ok(o, key.0, (w.slabs)(key.0), false));
            if c.listed() && s.contains(key.0) {
                lemma_in_lane(o, l, s, Some(p), key.0);
            }
            lemma_page_kept(o, e, w, w2, key.0, false, false);
        }
    }
    w2
}

// --- whole pages -------------------------------------------------------------------------------

/// Taking a page as a whole-page extent allocates that extent alone.
pub(super) proof fn lemma_take_whole(v0: DirView, v1: DirView, w: Lists, p: PageId) -> (w2: Lists)
    requires
        holds(v0, w),
        took_page(v0, v1, Ok(p)),
    ensures
        holds(with_record(v1, p.0, PageRecord::Whole), w2),
        grew(v0, w.slabs, with_record(v1, p.0, PageRecord::Whole), w2.slabs, (p.0, 13u8, 0u16)),
{
    let f = with_record(v1, p.0, PageRecord::Whole);
    let w2 = Lists { free: if v0.free_head is Some { w.free.drop_first() } else { w.free }, ..w };
    match v0.free_head {
        Some(q) => {
            lemma_free_pop(v0, w.free, PageRecord::Whole);
            lemma_in_free(v0, w.free, p.0);
        },
        None => {
            assert(w.free.len() == 0);
        },
    }
    lemma_off_lanes(v0, w, None, p.0);
    assert forall|l: u64| l < lanes() implies lane_chain(f, l, #[trigger] (w2.lanes)(l), None) by {
        let s = (w.lanes)(l);
        assert forall|k: int| 0 <= k < s.len() implies (f.records)(#[trigger] s[k]) == (v0.records)(s[k]) by {
            assert(s.contains(s[k]));
        }
        lemma_lane_frame(v0, f, l, s, None, None);
    }
    assert forall|q: u32| q < f.minted implies page_ok(f, q, #[trigger] (w2.slabs)(q), None::<u32> == Some(q)) by {
        if q != p.0 {
            assert(page_ok(v0, q, (w.slabs)(q), None::<u32> == Some(q)));
        }
    }
    assert forall|q: u32| q < f.minted && None::<u32> != Some(q) implies #[trigger] filed(f, w2, q) by {
        if q != p.0 {
            assert(filed(v0, w, q));
        }
    }
    w2
}

/// Freeing a whole-page extent frees that extent alone.
pub(super) proof fn lemma_give_whole(v: DirView, w: Lists, p: PageId) -> (w2: Lists)
    requires
        holds(v, w),
        p.0 < v.minted,
        (v.records)(p.0) == PageRecord::Whole,
    ensures
        holds(given(v, p), w2),
        shrank(v, w.slabs, given(v, p), w2.slabs, (p.0, 13u8, 0u16)),
{
    let f = given(v, p);
    let w2 = Lists { free: seq![p.0] + w.free, ..w };
    assert(!w.free.contains(p.0)) by {
        if w.free.contains(p.0) {
            lemma_in_free(v, w.free, p.0);
        }
    }
    lemma_free_push(v, w.free, p.0);
    assert(f == DirView { records: put(v.records, p.0, PageRecord::Free { next: v.free_head }), free_head: Some(PageId(p.0)), free_count: v.free_count + 1, ..v });
    lemma_off_lanes(v, w, None, p.0);
    assert forall|l: u64| l < lanes() implies lane_chain(f, l, #[trigger] (w2.lanes)(l), None) by {
        let s = (w.lanes)(l);
        assert forall|k: int| 0 <= k < s.len() implies (f.records)(#[trigger] s[k]) == (v.records)(s[k]) by {
            assert(s.contains(s[k]));
        }
        lemma_lane_frame(v, f, l, s, None, None);
    }
    assert forall|q: u32| q < f.minted implies page_ok(f, q, #[trigger] (w2.slabs)(q), None::<u32> == Some(q)) by {
        if q != p.0 {
            assert(page_ok(v, q, (w.slabs)(q), None::<u32> == Some(q)));
        }
    }
    assert forall|q: u32| q < f.minted && None::<u32> != Some(q) implies #[trigger] filed(f, w2, q) by {
        if q != p.0 {
            assert(filed(v, w, q));
        }
    }
    w2
}

// --- extents -----------------------------------------------------------------------------------

pub(super) proof fn lemma_kept_set(v1: DirView, s1: spec_fn(u32) -> Seq<u16>, v2: DirView, s2: spec_fn(u32) -> Seq<u16>)
    requires
        kept(v1, s1, v2, s2),
    ensures
        allocated_with(v2, s2) == allocated_with(v1, s1),
{
    assert(allocated_with(v2, s2) =~= allocated_with(v1, s1));
}

pub(super) proof fn lemma_grew_set(v1: DirView, s1: spec_fn(u32) -> Seq<u16>, v2: DirView, s2: spec_fn(u32) -> Seq<u16>, key: Key)
    requires
        grew(v1, s1, v2, s2, key),
    ensures
        !allocated_with(v1, s1).contains(key),
        allocated_with(v2, s2) == allocated_with(v1, s1).insert(key),
{
    assert(allocated_with(v2, s2) =~= allocated_with(v1, s1).insert(key));
}

pub(super) proof fn lemma_shrank_set(v1: DirView, s1: spec_fn(u32) -> Seq<u16>, v2: DirView, s2: spec_fn(u32) -> Seq<u16>, key: Key)
    requires
        shrank(v1, s1, v2, s2, key),
    ensures
        allocated_with(v2, s2) == allocated_with(v1, s1).remove(key),
{
    assert(allocated_with(v2, s2) =~= allocated_with(v1, s1).remove(key));
}

// --- whole steps -------------------------------------------------------------------------------

/// Taking an extent of an opened chunk page and settling it: the directory stays well formed and
/// has that extent, before free, more.
pub(super) proof fn lemma_settle_after_take(
    v0: DirView,
    w: Lists,
    v1: DirView,
    w1: Lists,
    c1: OpenChunk,
    c2: OpenChunk,
    class: ByteClass,
    free2: Seq<u16>,
    index: u16,
) -> (w3: Lists)
    requires
        checked_out(v1, w1, c1, class),
        kept(v0, w.slabs, overlay(v1, c1, class), w1.slabs),
        c1.used < per(class),
        c2.page == c1.page,
        c2.pool == c1.pool,
        c2.prev == c1.prev,
        c2.next == c1.next,
        c2.listed() == c1.listed(),
        c2.used == c1.used + 1,
        slots_ok(v1, c1.page.0, class, c2.used, c2.slots, free2),
        !taken(c1.slots, per(class), (w1.slabs)(c1.page.0), index),
        taken(c2.slots, per(class), free2, index),
        forall|i: u16| i != index ==> taken(c2.slots, per(class), free2, i) == taken(c1.slots, per(class), (w1.slabs)(c1.page.0), i),
    ensures
        settle_ready(v1, c2, class),
        holds(settled(v1, class, c2), w3),
        !allocated_with(v0, w.slabs).contains((c1.page.0, class.spec_id(), index)),
        allocated_with(settled(v1, class, c2), w3.slabs) == allocated_with(v0, w.slabs).insert((c1.page.0, class.spec_id(), index)),
{
    let k = (c1.page.0, class.spec_id(), index);
    let wt = Lists { slabs: put(w1.slabs, c1.page.0, free2), ..w1 };
    lemma_take(v1, w1, c1, c2, class, free2, index);
    let w3 = lemma_settle(v1, wt, c2, class);
    lemma_kept_set(v0, w.slabs, overlay(v1, c1, class), w1.slabs);
    lemma_grew_set(overlay(v1, c1, class), w1.slabs, overlay(v1, c2, class), wt.slabs, k);
    lemma_kept_set(overlay(v1, c2, class), wt.slabs, settled(v1, class, c2), w3.slabs);
    w3
}

/// The key of extent `index` of `class` in `page`.
pub(super) proof fn lemma_key_at(page: PageId, index: u16, class: ByteClass)
    requires
        class.spec_id() < 13,
    ensures
        forall|e: Extent| e.spec_page() == page && e.spec_class() == class && e.spec_start() == index * bytes(class)
            ==> #[trigger] key(e) == (page.0, class.spec_id(), index),
{
    lemma_class(class);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(index as int, bytes(class) as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(index as int, bytes(class) as int);
}

} // verus!
