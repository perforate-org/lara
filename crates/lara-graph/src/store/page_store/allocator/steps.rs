//! Proofs that each step of the allocator keeps the directory well formed, and how each changes
//! the extents handed out.

use vstd::prelude::*;

use super::model::*;
use super::{Link, Listing, OpenChunk};
use crate::store::page_store::class::{lemma_class, per};
use crate::store::page_store::{ByteClass, PageId, PageRecord, Pool, Slots};

verus! {

// --- what changes ------------------------------------------------------------------------------

/// The same extents are allocated in both directories.
pub(super) open spec fn kept(v1: DirView, s1: spec_fn(u32) -> Seq<u16>, v2: DirView, s2: spec_fn(u32) -> Seq<u16>) -> bool {
    forall|k: Key| #[trigger] owns(v2, s2, k) == owns(v1, s1, k)
}

/// The second directory has allocated extent `key`, free in the first, and nothing else.
pub(super) open spec fn grew(v1: DirView, s1: spec_fn(u32) -> Seq<u16>, v2: DirView, s2: spec_fn(u32) -> Seq<u16>, key: Key) -> bool {
    &&& !owns(v1, s1, key)
    &&& forall|k: Key| #[trigger] owns(v2, s2, k) == (owns(v1, s1, k) || k == key)
}

/// The second directory has freed extent `key`, and nothing else.
pub(super) open spec fn shrank(v1: DirView, s1: spec_fn(u32) -> Seq<u16>, v2: DirView, s2: spec_fn(u32) -> Seq<u16>, key: Key) -> bool {
    forall|k: Key| #[trigger] owns(v2, s2, k) == (owns(v1, s1, k) && k != key)
}

// --- lists -------------------------------------------------------------------------------------

/// With nothing open, any page may be called open.
pub(super) proof fn lemma_weaken(v: DirView, w: Lists, p: u32)
    requires
        holds(v, w),
    ensures
        holds_x(v, w, Some(p)),
{
    assert forall|l: u64| l < lanes() implies lane_chain(v, l, #[trigger] (w.lanes)(l), Some(p)) by {
        let s = (w.lanes)(l);
        assert(lane_chain(v, l, s, None));
        assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] < v.minted && listed(
            (v.records)(s[k]),
            l,
            at(s, k - 1),
            at(s, k + 1),
            Some(p) == Some(s[k]),
        ) by {
            assert(listed((v.records)(s[k]), l, at(s, k - 1), at(s, k + 1), None::<u32> == Some(s[k])));
        }
    }
    assert forall|q: u32| q < v.minted implies page_ok(v, q, #[trigger] (w.slabs)(q), Some(p) == Some(q)) by {
        assert(page_ok(v, q, (w.slabs)(q), None::<u32> == Some(q)));
    }
}

/// A page on a partial list is a chunk page of that list's pool and class.
pub(super) proof fn lemma_in_lane(v: DirView, l: u64, s: Seq<u32>, o: Option<u32>, p: u32)
    requires
        lane_chain(v, l, s, o),
        s.contains(p),
    ensures
        p < v.minted,
        is_chunk((v.records)(p)),
        lane_of_record((v.records)(p)) == Some(l),
{
    let k = choose|k: int| 0 <= k < s.len() && s[k] == p;
    assert(listed((v.records)(s[k]), l, at(s, k - 1), at(s, k + 1), o == Some(s[k])));
}

/// A page on the free list is free.
pub(super) proof fn lemma_in_free(v: DirView, s: Seq<u32>, p: u32)
    requires
        free_chain(v, s),
        s.contains(p),
    ensures
        p < v.minted,
        is_free((v.records)(p)),
{
    let k = choose|k: int| 0 <= k < s.len() && s[k] == p;
    assert((v.records)(s[k]) == PageRecord::Free { next: at(s, k + 1) });
}

/// A partial list stays one when its pages keep what makes them listed.
pub(super) proof fn lemma_lane_frame(v: DirView, v2: DirView, l: u64, s: Seq<u32>, o: Option<u32>, o2: Option<u32>)
    requires
        lane_chain(v, l, s, o),
        (v2.heads)(l) == (v.heads)(l),
        v.minted <= v2.minted,
        forall|k: int| 0 <= k < s.len() ==> (v2.records)(#[trigger] s[k]) == (v.records)(s[k]),
        forall|k: int| 0 <= k < s.len() && o == Some(#[trigger] s[k]) ==> o2 == Some(s[k]),
    ensures
        lane_chain(v2, l, s, o2),
{
    assert forall|k: int| 0 <= k < s.len() && listed((v.records)(#[trigger] s[k]), l, at(s, k - 1), at(s, k + 1), o == Some(s[k]))
        implies listed((v2.records)(s[k]), l, at(s, k - 1), at(s, k + 1), o2 == Some(s[k])) by {}
    lemma_lane_keep(v, v2, l, s, o, o2);
}

/// A partial list stays one when its pages stay listed.
pub(super) proof fn lemma_lane_keep(v: DirView, v2: DirView, l: u64, s: Seq<u32>, o: Option<u32>, o2: Option<u32>)
    requires
        lane_chain(v, l, s, o),
        (v2.heads)(l) == (v.heads)(l),
        v.minted <= v2.minted,
        forall|k: int| 0 <= k < s.len() && listed((v.records)(#[trigger] s[k]), l, at(s, k - 1), at(s, k + 1), o == Some(s[k]))
            ==> listed((v2.records)(s[k]), l, at(s, k - 1), at(s, k + 1), o2 == Some(s[k])),
    ensures
        lane_chain(v2, l, s, o2),
{
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] < v2.minted && listed(
        (v2.records)(s[k]),
        l,
        at(s, k - 1),
        at(s, k + 1),
        o2 == Some(s[k]),
    ) by {
        assert(listed((v.records)(s[k]), l, at(s, k - 1), at(s, k + 1), o == Some(s[k])));
    }
}

/// The free list stays one when its pages keep their records.
pub(super) proof fn lemma_free_frame(v: DirView, v2: DirView, s: Seq<u32>)
    requires
        free_chain(v, s),
        v2.free_head == v.free_head,
        v2.free_count == v.free_count,
        v.minted <= v2.minted,
        forall|k: int| 0 <= k < s.len() ==> (v2.records)(#[trigger] s[k]) == (v.records)(s[k]),
    ensures
        free_chain(v2, s),
{
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] < v2.minted && (v2.records)(s[k])
        == PageRecord::Free { next: at(s, k + 1) } by {
        assert((v.records)(s[k]) == PageRecord::Free { next: at(s, k + 1) });
    }
}

/// A sequence without duplicates has none once an element is removed.
pub(super) proof fn lemma_remove_distinct(s: Seq<u32>, k: int)
    requires
        s.no_duplicates(),
        0 <= k < s.len(),
    ensures
        s.remove(k).no_duplicates(),
        !s.remove(k).contains(s[k]),
        forall|q: u32| q != s[k] ==> s.remove(k).contains(q) == s.contains(q),
{
    let t = s.remove(k);
    assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j implies t[i] != t[j] by {
        let a = if i < k { i } else { i + 1 };
        let b = if j < k { j } else { j + 1 };
        assert(t[i] == s[a] && t[j] == s[b]);
    }
    assert(!t.contains(s[k])) by {
        if t.contains(s[k]) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == s[k];
            let a = if i < k { i } else { i + 1 };
            assert(t[i] == s[a]);
        }
    }
    assert forall|q: u32| q != s[k] implies t.contains(q) == s.contains(q) by {
        if s.contains(q) {
            let a = choose|a: int| 0 <= a < s.len() && s[a] == q;
            let i = if a < k { a } else { a - 1 };
            assert(t[i] == q);
        }
        if t.contains(q) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == q;
            let a = if i < k { i } else { i + 1 };
            assert(s[a] == q);
        }
    }
}

/// Taking page `s[k]` off partial list `l`, then writing it as `r`: the list loses it.
pub(super) proof fn lemma_unlink(v: DirView, l: u64, s: Seq<u32>, o: Option<u32>, k: int, r: PageRecord)
    requires
        lane_chain(v, l, s, o),
        0 <= k < s.len(),
    ensures
        ({
            let f = with_record(unlinked(v, l, at(s, k - 1), at(s, k + 1)), s[k], r);
            &&& lane_chain(f, l, s.remove(k), o)
            &&& f.free_head == v.free_head
            &&& f.minted == v.minted
            &&& f.links == v.links
            &&& forall|l2: u64| l2 != l ==> #[trigger] (f.heads)(l2) == (v.heads)(l2)
            &&& forall|q: u32| !s.contains(q) ==> #[trigger] (f.records)(q) == (v.records)(q)
            &&& forall|q: u32| s.contains(q) && q != s[k] ==> #[trigger] (f.records)(q) == relinked((v.records)(q), Link::Next(at(s, k + 1))) || (f.records)(q) == relinked((v.records)(q), Link::Prev(at(s, k - 1))) || (f.records)(q) == (v.records)(q)
            &&& (f.records)(s[k]) == r
        }),
{
    let prev = at(s, k - 1);
    let next = at(s, k + 1);
    let v1 = match prev {
        Some(q) => with_record(v, q.0, relinked((v.records)(q.0), Link::Next(next))),
        None => DirView { heads: put(v.heads, l, next), ..v },
    };
    let f = with_record(unlinked(v, l, prev, next), s[k], r);
    let t = s.remove(k);
    lemma_remove_distinct(s, k);
    if k > 0 {
        assert(s[k - 1] != s[k]);
    }
    if k + 1 < s.len() {
        assert(s[k + 1] != s[k]);
        if k > 0 {
            assert(s[k + 1] != s[k - 1]);
        }
    }
    assert((f.heads)(l) == at(t, 0));
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] < f.minted && listed(
        (f.records)(t[j]),
        l,
        at(t, j - 1),
        at(t, j + 1),
        o == Some(t[j]),
    ) by {
        if j < k {
            assert(t[j] == s[j]);
            assert(listed((v.records)(s[j]), l, at(s, j - 1), at(s, j + 1), o == Some(s[j])));
            if j > 0 {
                assert(t[j - 1] == s[j - 1]);
            }
            if j + 1 < k {
                assert(t[j + 1] == s[j + 1]);
                assert(s[j] != s[k - 1]);
            } else {
                assert(j == k - 1);
                if k + 1 < s.len() {
                    assert(t[k] == s[k + 1]);
                }
            }
        } else {
            assert(t[j] == s[j + 1]);
            assert(listed((v.records)(s[j + 1]), l, at(s, j), at(s, j + 2), o == Some(s[j + 1])));
            if j > k {
                assert(t[j - 1] == s[j]);
                assert(s[j + 1] != s[k + 1]);
                if k > 0 {
                    assert(s[j + 1] != s[k - 1]);
                }
            } else if k > 0 {
                assert(t[k - 1] == s[k - 1]);
            }
            if j + 1 < t.len() {
                assert(t[j + 1] == s[j + 2]);
            }
        }
    }
    assert forall|q: u32| !s.contains(q) implies (f.records)(q) == (v.records)(q) by {
        if k > 0 {
            assert(s.contains(s[k - 1]));
        }
        if k + 1 < s.len() {
            assert(s.contains(s[k + 1]));
        }
        assert(s.contains(s[k]));
    }
}

/// A partial list that no longer holds the open page holds without it.
pub(super) proof fn lemma_lane_closed(v: DirView, l: u64, t: Seq<u32>, p: u32)
    requires
        lane_chain(v, l, t, Some(p)),
        !t.contains(p),
    ensures
        lane_chain(v, l, t, None),
{
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] < v.minted && listed(
        (v.records)(t[j]),
        l,
        at(t, j - 1),
        at(t, j + 1),
        None::<u32> == Some(t[j]),
    ) by {
        assert(listed((v.records)(t[j]), l, at(t, j - 1), at(t, j + 1), Some(p) == Some(t[j])));
        assert(t.contains(t[j]));
    }
}

/// Putting page `p` first on partial list `l` and writing it as `r`: the list gains it.
pub(super) proof fn lemma_push(v: DirView, l: u64, s: Seq<u32>, o: Option<u32>, p: u32, r: PageRecord)
    requires
        lane_chain(v, l, s, o),
        !s.contains(p),
        p < v.minted,
        listed(r, l, None, at(s, 0), o == Some(p)),
    ensures
        ({
            let f = with_record(pushed(v, l, PageId(p)), p, r);
            &&& lane_chain(f, l, seq![p] + s, o)
            &&& f.free_head == v.free_head
            &&& f.minted == v.minted
            &&& f.links == v.links
            &&& forall|l2: u64| l2 != l ==> #[trigger] (f.heads)(l2) == (v.heads)(l2)
            &&& forall|q: u32| !s.contains(q) && q != p ==> #[trigger] (f.records)(q) == (v.records)(q)
            &&& forall|q: u32| s.contains(q) ==> #[trigger] (f.records)(q) == relinked((v.records)(q), Link::Prev(Some(PageId(p)))) || (f.records)(q) == (v.records)(q)
            &&& (f.records)(p) == r
        }),
{
    let f = with_record(pushed(v, l, PageId(p)), p, r);
    let t = seq![p] + s;
    lemma_push_distinct(s, p);
    if s.len() > 0 {
        assert(s.contains(s[0]));
    }
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] < f.minted && listed(
        (f.records)(t[j]),
        l,
        at(t, j - 1),
        at(t, j + 1),
        o == Some(t[j]),
    ) by {
        if j > 0 {
            assert(t[j] == s[j - 1]);
            assert(s.contains(s[j - 1]));
            assert(listed((v.records)(s[j - 1]), l, at(s, j - 2), at(s, j), o == Some(s[j - 1])));
            if j > 1 {
                assert(t[j - 1] == s[j - 2]);
                assert(s[j - 1] != s[0]);
            }
            if j + 1 < t.len() {
                assert(t[j + 1] == s[j]);
            }
        } else if s.len() > 0 {
            assert(t[1] == s[0]);
        }
    }
    assert forall|q: u32| s.contains(q) implies (f.records)(q) == relinked((v.records)(q), Link::Prev(Some(PageId(p)))) || (f.records)(q) == (v.records)(q) by {
        if s.len() > 0 && q == s[0] {
        }
    }
}

/// Popping free page `s[0]` and writing it as `r`: the free list loses it.
pub(super) proof fn lemma_free_pop(v: DirView, s: Seq<u32>, r: PageRecord)
    requires
        free_chain(v, s),
        s.len() > 0,
    ensures
        free_chain(with_record(DirView { free_head: next_free((v.records)(s[0])), free_count: (v.free_count - 1) as nat, ..v }, s[0], r), s.drop_first()),
        forall|q: u32| q != s[0] ==> s.drop_first().contains(q) == s.contains(q),
        !s.drop_first().contains(s[0]),
{
    let f = with_record(DirView { free_head: next_free((v.records)(s[0])), free_count: (v.free_count - 1) as nat, ..v }, s[0], r);
    let t = s.drop_first();
    assert((v.records)(s[0]) == PageRecord::Free { next: at(s, 1) });
    assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k] < f.minted && (f.records)(t[k])
        == PageRecord::Free { next: at(t, k + 1) } by {
        assert(t[k] == s[k + 1]);
        assert(s[k + 1] != s[0]);
        assert((v.records)(s[k + 1]) == PageRecord::Free { next: at(s, k + 2) });
    }
    assert forall|q: u32| q != s[0] implies t.contains(q) == s.contains(q) by {
        if s.contains(q) {
            let a = choose|a: int| 0 <= a < s.len() && s[a] == q;
            assert(t[a - 1] == q);
        }
        if t.contains(q) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == q;
            assert(s[i + 1] == q);
        }
    }
    assert(!t.contains(s[0])) by {
        if t.contains(s[0]) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == s[0];
            assert(s[i + 1] == s[0]);
        }
    }
}

/// Giving page `p` to the free list: the list gains it.
pub(super) proof fn lemma_free_push(v: DirView, s: Seq<u32>, p: u32)
    requires
        free_chain(v, s),
        !s.contains(p),
        p < v.minted,
    ensures
        free_chain(
            DirView {
                records: put(v.records, p, PageRecord::Free { next: v.free_head }),
                free_head: Some(PageId(p)),
                free_count: v.free_count + 1,
                ..v
            },
            seq![p] + s,
        ),
        forall|q: u32| (seq![p] + s).contains(q) == (q == p || s.contains(q)),
{
    let f = DirView {
        records: put(v.records, p, PageRecord::Free { next: v.free_head }),
        free_head: Some(PageId(p)),
        free_count: v.free_count + 1,
        ..v
    };
    let t = seq![p] + s;
    lemma_push_distinct(s, p);
    assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k] < f.minted && (f.records)(t[k])
        == PageRecord::Free { next: at(t, k + 1) } by {
        if k > 0 {
            assert(t[k] == s[k - 1]);
            assert(s.contains(s[k - 1]));
            assert(s[k - 1] != p);
            assert((v.records)(s[k - 1]) == PageRecord::Free { next: at(s, k) });
            assert(at(t, k + 1) == at(s, k));
        } else {
            assert(t[0] == p);
            assert(at(t, 1) == at(s, 0));
        }
    }
    assert(f.free_head == at(t, 0));
    assert forall|q: u32| t.contains(q) == (q == p || s.contains(q)) by {
        if s.contains(q) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == q;
            assert(t[i + 1] == q);
        }
        if t.contains(q) && q != p {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == q;
            assert(s[i - 1] == q);
        }
        if q == p {
            assert(t[0] == p);
        }
    }
}

// --- slabs -------------------------------------------------------------------------------------

/// A slab's list is the one its head and links name.
pub(super) proof fn lemma_slab_agree(v: DirView, page: u32, head: Option<u16>, bump: u16, s: Seq<u16>, t: Seq<u16>, k: int)
    requires
        slab_chain(v, page, head, bump, s),
        slab_chain(v, page, head, bump, t),
        0 <= k < s.len(),
    ensures
        k < t.len(),
        s[k] == t[k],
    decreases k,
{
    if k > 0 {
        lemma_slab_agree(v, page, head, bump, s, t, k - 1);
        assert((v.links)((page, s[k - 1])) == Some(s[k]));
    }
}

pub(super) proof fn lemma_slab_unique(v: DirView, page: u32, head: Option<u16>, bump: u16, s: Seq<u16>, t: Seq<u16>)
    requires
        slab_chain(v, page, head, bump, s),
        slab_chain(v, page, head, bump, t),
    ensures
        s == t,
{
    assert forall|k: int| 0 <= k < s.len() implies k < t.len() && s[k] == t[k] by {
        lemma_slab_agree(v, page, head, bump, s, t, k);
    }
    assert forall|k: int| 0 <= k < t.len() implies k < s.len() && t[k] == s[k] by {
        lemma_slab_agree(v, page, head, bump, t, s, k);
    }
    if s.len() < t.len() {
        lemma_slab_agree(v, page, head, bump, t, s, s.len() as int);
    } else if t.len() < s.len() {
        lemma_slab_agree(v, page, head, bump, s, t, t.len() as int);
    }
    assert(s =~= t);
}

/// Every list a well-formed directory can have gives the same allocated extents.
pub(in crate::store::page_store) proof fn lemma_allocated(v: DirView, w: Lists)
    requires
        holds(v, w),
    ensures
        allocated(v) == allocated_with(v, w.slabs),
{
    let u = choose|u: Lists| holds(v, u);
    assert forall|k: Key| owns(v, u.slabs, k) == owns(v, w.slabs, k) by {
        if k.0 < v.minted {
            assert(page_ok(v, k.0, (w.slabs)(k.0), false));
            assert(page_ok(v, k.0, (u.slabs)(k.0), false));
            match (v.records)(k.0) {
                PageRecord::Chunk { slots, .. } => match slots {
                    Slots::Slab { head, bump } => {
                        lemma_slab_unique(v, k.0, head, bump, (u.slabs)(k.0), (w.slabs)(k.0));
                    },
                    _ => {},
                },
                _ => {},
            }
        }
    }
    assert(allocated_with(v, u.slabs) =~= allocated_with(v, w.slabs));
}

/// A page that is no chunk page, or not yet minted, is on no partial list.
pub(super) proof fn lemma_off_lanes(v: DirView, w: Lists, o: Option<u32>, p: u32)
    requires
        holds_x(v, w, o),
        p >= v.minted || !is_chunk((v.records)(p)),
    ensures
        forall|l: u64| l < lanes() ==> !(#[trigger] (w.lanes)(l)).contains(p),
{
    assert forall|l: u64| l < lanes() implies !(#[trigger] (w.lanes)(l)).contains(p) by {
        if (w.lanes)(l).contains(p) {
            lemma_in_lane(v, l, (w.lanes)(l), o, p);
        }
    }
}

/// An open chunk page's slots, as its lists say.
pub(super) proof fn lemma_checked_slots(v: DirView, w: Lists, c: OpenChunk, class: ByteClass)
    requires
        checked_out(v, w, c, class),
    ensures
        slots_ok(v, c.page.0, class, c.used, c.slots, (w.slabs)(c.page.0)),
        c.used <= per(class),
        lane_of(c.pool, class) < lanes(),
{
    lemma_class(class);
    let o = overlay(v, c, class);
    assert(page_ok(o, c.page.0, (w.slabs)(c.page.0), true));
}

/// Nothing is allocated in a chunk page that counts nothing.
pub(super) proof fn lemma_tally_none(slots: Slots, per: u16, free: Seq<u16>, n: nat)
    requires
        n <= 65536,
        forall|i: u16| !#[trigger] taken(slots, per, free, i),
    ensures
        tally(slots, per, free, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_tally_none(slots, per, free, (n - 1) as nat);
    }
}

/// Opening the head of a partial list.
pub(super) proof fn lemma_open_head(v: DirView, w: Lists, class: ByteClass, pool: Pool, h: PageId)
    requires
        holds(v, w),
        class.spec_id() < 13,
        (v.heads)(lane_of(pool, class)) == Some(h),
    ensures
        h.0 < v.minted,
        is_chunk((v.records)(h.0)),
        checked_out(v, w, head_chunk(h, (v.records)(h.0), pool), class),
        overlay(v, head_chunk(h, (v.records)(h.0), pool), class) == v,
        head_chunk(h, (v.records)(h.0), pool).used < per(class),
{
    lemma_class(class);
    let l = lane_of(pool, class);
    let s = (w.lanes)(l);
    assert(lane_chain(v, l, s, None));
    assert(s[0] == h.0);
    assert(listed((v.records)(s[0]), l, at(s, -1), at(s, 1), None::<u32> == Some(s[0])));
    assert(page_ok(v, h.0, (w.slabs)(h.0), None::<u32> == Some(h.0)));
    let c = head_chunk(h, (v.records)(h.0), pool);
    match (v.records)(h.0) {
        PageRecord::Chunk { class: c2, pool: p2, .. } => {
            assert(c2.spec_id() == class.spec_id());
            crate::store::page_store::class::lemma_same_class(c2, class);
            assert(p2 == pool);
        },
        _ => {},
    }
    assert(chunk_record(c, class) == (v.records)(h.0));
    assert(put(v.records, h.0, (v.records)(h.0)) =~= v.records);
    assert(overlay(v, c, class) == v);
    lemma_weaken(v, w, h.0);
    assert(s.contains(h.0));
}

/// Opening a fresh page as a chunk page.
pub(super) proof fn lemma_open_fresh(v0: DirView, v1: DirView, w: Lists, class: ByteClass, pool: Pool, p: PageId)
    requires
        holds(v0, w),
        class.spec_id() < 13,
        (v0.heads)(lane_of(pool, class)) == None::<PageId>,
        took_page(v0, v1, Ok(p)),
    ensures
        checked_out(v1, fresh_lists(v0, w, p), fresh_chunk(p, pool, class), class),
        kept(v0, w.slabs, overlay(v1, fresh_chunk(p, pool, class), class), fresh_lists(v0, w, p).slabs),
        fresh_chunk(p, pool, class).used < per(class),
{
    lemma_class(class);
    let c = fresh_chunk(p, pool, class);
    let w2 = fresh_lists(v0, w, p);
    let o = overlay(v1, c, class);
    let l = lane_of(pool, class);
    let empty = Seq::<u16>::empty();
    assert forall|i: u16| !#[trigger] taken(c.slots, per(class), empty, i) by {
        if class.spec_id() != 0 {
            let x = i as u128;
            assert((0u128 >> x) & 1 == 0) by (bit_vector);
        }
    }
    lemma_tally_none(c.slots, per(class), empty, per(class) as nat);
    match v0.free_head {
        Some(q) => {
            assert(q == p);
            lemma_free_pop(v0, w.free, chunk_record(c, class));
            assert(o == with_record(DirView { free_head: next_free((v0.records)(w.free[0])), free_count: (v0.free_count - 1) as nat, ..v0 }, w.free[0], chunk_record(c, class)));
            lemma_in_free(v0, w.free, p.0);
            lemma_off_lanes(v0, w, None, p.0);
        },
        None => {
            assert(w.free.len() == 0);
            lemma_off_lanes(v0, w, None, p.0);
            assert(free_chain(o, w2.free));
        },
    }
    assert forall|l2: u64| l2 < lanes() implies lane_chain(o, l2, #[trigger] (w2.lanes)(l2), Some(p.0)) by {
        let s = (w.lanes)(l2);
        assert(lane_chain(v0, l2, s, None));
        assert forall|k: int| 0 <= k < s.len() implies (o.records)(#[trigger] s[k]) == (v0.records)(s[k]) by {
            assert(s.contains(s[k]));
        }
        lemma_lane_frame(v0, o, l2, s, None, Some(p.0));
    }
    assert forall|q: u32| q < o.minted implies page_ok(o, q, #[trigger] (w2.slabs)(q), Some(p.0) == Some(q)) by {
        if q != p.0 {
            assert(page_ok(v0, q, (w.slabs)(q), None::<u32> == Some(q)));
        }
    }
    assert forall|q: u32| q < o.minted && Some(p.0) != Some(q) implies #[trigger] filed(o, w2, q) by {
        assert(filed(v0, w, q));
    }
    assert((w.lanes)(l).len() == 0);
    assert forall|k: Key| #[trigger] owns(o, w2.slabs, k) == owns(v0, w.slabs, k) by {
        if k.0 == p.0 {
            assert(!taken(c.slots, per(class), empty, k.2));
        }
    }
}

/// Taking an extent of an open chunk page: it allocates that extent alone.
pub(super) proof fn lemma_take(v: DirView, w: Lists, c: OpenChunk, c2: OpenChunk, class: ByteClass, free2: Seq<u16>, index: u16)
    requires
        checked_out(v, w, c, class),
        c2.page == c.page,
        c2.pool == c.pool,
        c2.prev == c.prev,
        c2.next == c.next,
        c2.listed() == c.listed(),
        c2.used <= per(class),
        slots_ok(v, c.page.0, class, c2.used, c2.slots, free2),
        !taken(c.slots, per(class), (w.slabs)(c.page.0), index),
        taken(c2.slots, per(class), free2, index),
        forall|i: u16| i != index ==> taken(c2.slots, per(class), free2, i) == taken(c.slots, per(class), (w.slabs)(c.page.0), i),
    ensures
        checked_out(v, Lists { slabs: put(w.slabs, c.page.0, free2), ..w }, c2, class),
        grew(overlay(v, c, class), w.slabs, overlay(v, c2, class), put(w.slabs, c.page.0, free2), (c.page.0, class.spec_id(), index)),
{
    lemma_class(class);
    let p = c.page.0;
    let o1 = overlay(v, c, class);
    let o2 = overlay(v, c2, class);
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
    }
    assert forall|q: u32| q < o2.minted && Some(p) != Some(q) implies #[trigger] filed(o2, w2, q) by {
        assert(filed(o1, w, q));
    }
    assert forall|k: Key| #[trigger] owns(o2, w2.slabs, k) == (owns(o1, w.slabs, k) || k == (p, class.spec_id(), index)) by {
        if k.0 == p && k.2 != index {
            assert(taken(c2.slots, per(class), free2, k.2) == taken(c.slots, per(class), (w.slabs)(p), k.2));
        }
    }
}

/// The free list's head, if any, is a free page.
pub(super) proof fn lemma_free_head(v: DirView, w: Lists)
    requires
        holds(v, w),
    ensures
        match v.free_head {
            Some(p) => p.0 < v.minted && is_free((v.records)(p.0)) && v.free_count >= 1,
            None => true,
        },
{
    if w.free.len() > 0 {
        assert(w.free[0] < v.minted);
    }
}

} // verus!
