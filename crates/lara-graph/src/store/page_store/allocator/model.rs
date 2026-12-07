//! What the proofs see of the directory: a [`DirView`] of the records, list heads and slab links,
//! when it is well formed ([`holds`]), and which extents it has handed out ([`allocated`]).

use vstd::prelude::*;
use vstd::seq::seq;

use super::{Link, Listing, OpenChunk};
use crate::store::page_store::class::{CLASS_BYTES, bytes, per};
pub(in crate::store::page_store) use crate::store::page_store::record::{
    id_canon, link_canon, record_canon, restated, slots_canon, state_canon, state_record,
};
use crate::store::page_store::{ByteClass, Extent, PageId, PageRecord, Pool, Slots};

verus! {

/// Page ids an extent can name: 2^30.
pub(in crate::store::page_store) open spec fn max_pages() -> nat {
    1073741824
}

/// The partial lists: one per pool and chunk class.
pub(in crate::store::page_store) open spec fn lanes() -> u64 {
    26
}

/// The directory: what [`super::Directory`]'s reads return.
pub(in crate::store::page_store) ghost struct DirView {
    pub minted: nat,
    pub free_head: Option<PageId>,
    /// How many pages the free list holds.
    pub free_count: nat,
    pub heads: spec_fn(u64) -> Option<PageId>,
    pub records: spec_fn(u32) -> PageRecord,
    /// The link each freed slab extent holds, by page and index.
    pub links: spec_fn((u32, u16)) -> Option<u16>,
    /// The bytes of each page's 16-byte granules, by page and granule: what the extents hold,
    /// which only a slab link written changes.
    pub cells: spec_fn((u32, u16)) -> Seq<u8>,
}

/// The directory a [`super::Directory`] holds.
pub(in crate::store::page_store) uninterp spec fn view<D: ?Sized>(dir: &D) -> DirView;

/// `f` with `k` mapped to `x`.
pub(in crate::store::page_store) open spec fn put<K, V>(f: spec_fn(K) -> V, k: K, x: V) -> spec_fn(K) -> V {
    |q: K| if q == k { x } else { f(q) }
}

pub(in crate::store::page_store) open spec fn with_record(v: DirView, page: u32, record: PageRecord) -> DirView {
    DirView { records: put(v.records, page, record), ..v }
}

/// The partial list of `pool`'s chunk pages of `class`.
pub(in crate::store::page_store) open spec fn lane_of(pool: Pool, class: ByteClass) -> u64 {
    ((if pool == Pool::Edges { 0u64 } else { 13u64 }) + class.spec_id()) as u64
}

pub(in crate::store::page_store) open spec fn is_free(r: PageRecord) -> bool {
    r is Free
}

pub(in crate::store::page_store) open spec fn is_chunk(r: PageRecord) -> bool {
    r is Chunk
}

/// The partial list a chunk page belongs on.
pub(in crate::store::page_store) open spec fn lane_of_record(r: PageRecord) -> Option<u64> {
    match r {
        PageRecord::Chunk { class, pool, .. } => Some(lane_of(pool, class)),
        _ => None,
    }
}

/// The free list link of a free page.
pub(in crate::store::page_store) open spec fn next_free(r: PageRecord) -> Option<PageId> {
    match r {
        PageRecord::Free { next } => next,
        _ => None,
    }
}

/// A chunk page's record with one link set anew.
pub(in crate::store::page_store) open spec fn relinked(r: PageRecord, link: Link) -> PageRecord {
    match r {
        PageRecord::Chunk { class, pool, used, prev, next, slots } => match link {
            Link::Prev(to) => PageRecord::Chunk { class, pool, used, prev: to, next, slots },
            Link::Next(to) => PageRecord::Chunk { class, pool, used, prev, next: to, slots },
        },
        _ => r,
    }
}

/// Open chunk page `c`'s record is a chunk page's of `class` and its pool: its state can be
/// written alone.
pub(super) open spec fn stated_in(v: DirView, c: OpenChunk, class: ByteClass) -> bool {
    (v.records)(c.page.0) matches PageRecord::Chunk { class: k, pool: p, .. } && k == class && p == c.pool
}

/// The record an open chunk page is written back as.
pub(super) open spec fn chunk_record(c: OpenChunk, class: ByteClass) -> PageRecord {
    PageRecord::Chunk {
        class,
        pool: c.pool,
        used: c.used,
        prev: c.prev,
        next: c.next,
        slots: c.slots,
    }
}

/// The directory after [`super::unlink_partial`].
pub(super) open spec fn unlinked(v: DirView, lane: u64, prev: Option<PageId>, next: Option<PageId>) -> DirView {
    let v1 = match prev {
        Some(q) => with_record(v, q.0, relinked((v.records)(q.0), Link::Next(next))),
        None => DirView { heads: put(v.heads, lane, next), ..v },
    };
    match next {
        Some(q) => with_record(v1, q.0, relinked((v1.records)(q.0), Link::Prev(prev))),
        None => v1,
    }
}

/// The directory after [`super::push_partial`] puts `page` first on `lane`.
pub(super) open spec fn pushed(v: DirView, lane: u64, page: PageId) -> DirView {
    let v1 = match (v.heads)(lane) {
        Some(h) => with_record(v, h.0, relinked((v.records)(h.0), Link::Prev(Some(page)))),
        None => v,
    };
    DirView { heads: put(v1.heads, lane, Some(page)), ..v1 }
}

/// What [`super::take_page`] does: pops the free list, or mints a page.
pub(in crate::store::page_store) open spec fn took_page(v: DirView, v2: DirView, r: Result<PageId, crate::store::memory::WriteError>) -> bool {
    match v.free_head {
        Some(p) => r == Ok::<PageId, crate::store::memory::WriteError>(p) && v2 == DirView {
            free_head: next_free((v.records)(p.0)),
            free_count: (v.free_count - 1) as nat,
            ..v
        },
        None => match r {
            Ok(p) => p.0 == v.minted && v.minted < max_pages() && v2 == DirView {
                minted: v.minted + 1,
                ..v
            },
            Err(_) => v2 == v,
        },
    }
}

// --- slots -----------------------------------------------------------------------------------

/// Bit `i` of a slot bitmap: extent `i` is allocated.
pub(in crate::store::page_store) open spec fn bit(bits: u128, i: int) -> bool {
    (bits >> (i as u128)) & 1 == 1
}

/// `s` is slab `page`'s list of freed extents, from `head` through their links, each below
/// `bump`.
pub(in crate::store::page_store) open spec fn slab_chain(v: DirView, page: u32, head: Option<u16>, bump: u16, s: Seq<u16>) -> bool {
    &&& head == (if s.len() == 0 { None } else { Some(s[0]) })
    &&& s.no_duplicates()
    &&& forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < bump && (v.links)((page, s[k])) == (if k + 1 < s.len() {
        Some(s[k + 1])
    } else {
        None::<u16>
    })
}

/// Whether extent `i` of a chunk page is allocated, `free` its slab's freed extents.
pub(in crate::store::page_store) open spec fn taken(slots: Slots, per: u16, free: Seq<u16>, i: u16) -> bool {
    match slots {
        Slots::Bitmap(bits) => i < per && bit(bits, i as int),
        Slots::Slab { bump, .. } => i < bump && !free.contains(i),
    }
}

/// Allocated extents of a chunk page below index `n`.
pub(in crate::store::page_store) open spec fn tally(slots: Slots, per: u16, free: Seq<u16>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        tally(slots, per, free, (n - 1) as nat) + if taken(slots, per, free, (n - 1) as u16) { 1nat } else { 0nat }
    }
}

/// A chunk page's slots agree with its class and count `used` allocated extents.
pub(in crate::store::page_store) open spec fn slots_ok(v: DirView, page: u32, class: ByteClass, used: u16, slots: Slots, free: Seq<u16>) -> bool {
    &&& used == tally(slots, per(class), free, per(class) as nat)
    &&& match slots {
        Slots::Bitmap(_) => class.spec_id() != 0,
        Slots::Slab { head, bump } => class.spec_id() == 0 && bump <= 256 && slab_chain(v, page, head, bump, free),
    }
}

/// Setting bit `index` sets that bit alone.
pub(super) proof fn lemma_set(bits: u128, index: u16)
    requires
        index < 128,
    ensures
        forall|i: int| 0 <= i < 128 ==> #[trigger] bit(bits | (1u128 << index), i) == (i == index || bit(bits, i)),
{
    assert forall|i: int| 0 <= i < 128 implies #[trigger] bit(bits | (1u128 << index), i) == (i == index || bit(bits, i)) by {
        let (x, k) = (index as u128, i as u128);
        assert((((bits | (1u128 << x)) >> k) & 1 == 1) == (k == x || (bits >> k) & 1 == 1)) by (bit_vector)
            requires
                x < 128,
                k < 128,
        ;
    }
}

/// Clearing bit `index` clears that bit alone.
pub(super) proof fn lemma_clear(bits: u128, index: u16)
    requires
        index < 128,
    ensures
        bits & (1u128 << index) == 0 <==> !bit(bits, index as int),
        forall|i: int| 0 <= i < 128 ==> #[trigger] bit(bits & !(1u128 << index), i) == (i != index && bit(bits, i)),
{
    let x = index as u128;
    assert((bits & (1u128 << x) == 0) == !((bits >> x) & 1 == 1)) by (bit_vector)
        requires
            x < 128,
    ;
    assert forall|i: int| 0 <= i < 128 implies #[trigger] bit(bits & !(1u128 << index), i) == (i != index && bit(bits, i)) by {
        let k = i as u128;
        assert((((bits & !(1u128 << x)) >> k) & 1 == 1) == (k != x && (bits >> k) & 1 == 1)) by (bit_vector)
            requires
                x < 128,
                k < 128,
        ;
    }
}

/// Two pages whose slots differ in extent `index` alone, free in `a` and allocated in `b`, count
/// one apart from it on.
pub(super) proof fn lemma_tally_flip(a: Slots, fa: Seq<u16>, b: Slots, fb: Seq<u16>, per: u16, index: u16, n: nat)
    requires
        n <= 65536,
        !taken(a, per, fa, index),
        taken(b, per, fb, index),
        forall|i: u16| i != index ==> #[trigger] taken(a, per, fa, i) == taken(b, per, fb, i),
    ensures
        tally(b, per, fb, n) == tally(a, per, fa, n) + if (index as nat) < n { 1nat } else { 0nat },
    decreases n,
{
    if n > 0 {
        lemma_tally_flip(a, fa, b, fb, per, index, (n - 1) as nat);
        let j = (n - 1) as u16;
        if j != index {
            assert(taken(a, per, fa, j) == taken(b, per, fb, j));
        }
    }
}

/// A page whose extents below `n` are all allocated counts `n`.
pub(super) proof fn lemma_tally_full(a: Slots, fa: Seq<u16>, per: u16, n: nat)
    requires
        n <= 65536,
        forall|i: u16| (i as nat) < n ==> #[trigger] taken(a, per, fa, i),
    ensures
        tally(a, per, fa, n) == n,
    decreases n,
{
    if n > 0 {
        lemma_tally_full(a, fa, per, (n - 1) as nat);
        assert(taken(a, per, fa, (n - 1) as u16));
    }
}

/// A page that counts nothing below `n` has nothing allocated there.
pub(super) proof fn lemma_tally_empty(a: Slots, fa: Seq<u16>, per: u16, n: nat)
    requires
        n <= 65536,
        tally(a, per, fa, n) == 0,
    ensures
        forall|i: u16| (i as nat) < n ==> !#[trigger] taken(a, per, fa, i),
    decreases n,
{
    if n > 0 {
        lemma_tally_empty(a, fa, per, (n - 1) as nat);
    }
}

/// A page that counts an extent below `n` counts at least one.
pub(super) proof fn lemma_tally_some(a: Slots, fa: Seq<u16>, per: u16, n: nat, i: u16)
    requires
        n <= 65536,
        (i as nat) < n,
        taken(a, per, fa, i),
    ensures
        tally(a, per, fa, n) >= 1,
    decreases n,
{
    if (i as nat) < n - 1 {
        lemma_tally_some(a, fa, per, (n - 1) as nat, i);
    }
}

/// Popping a slab's freed extent: the rest of its list starts at the link the extent held.
pub(super) proof fn lemma_slab_pop(v: DirView, page: u32, head: Option<u16>, bump: u16, s: Seq<u16>)
    requires
        slab_chain(v, page, head, bump, s),
        s.len() > 0,
    ensures
        slab_chain(v, page, (v.links)((page, s[0])), bump, s.drop_first()),
        s[0] < bump,
        !s.drop_first().contains(s[0]),
        s.contains(s[0]),
        forall|i: u16| i != s[0] ==> (s.drop_first().contains(i) == s.contains(i)),
{
    let t = s.drop_first();
    assert(s[0] < bump);
    assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k] < bump && (v.links)((page, t[k])) == (if k + 1 < t.len() {
        Some(t[k + 1])
    } else {
        None::<u16>
    }) by {
        assert(t[k] == s[k + 1]);
    }
    assert(!t.contains(s[0])) by {
        if t.contains(s[0]) {
            let k = choose|k: int| 0 <= k < t.len() && t[k] == s[0];
            assert(s[k + 1] == s[0]);
        }
    }
    assert forall|i: u16| i != s[0] implies (t.contains(i) == s.contains(i)) by {
        if s.contains(i) {
            let k = choose|k: int| 0 <= k < s.len() && s[k] == i;
            assert(k > 0);
            assert(t[k - 1] == i);
        }
        if t.contains(i) {
            let k = choose|k: int| 0 <= k < t.len() && t[k] == i;
            assert(s[k + 1] == i);
        }
    }
}

/// Freeing slab extent `index`, allocated, puts it first on the slab's list.
pub(super) proof fn lemma_slab_push(v: DirView, page: u32, head: Option<u16>, bump: u16, s: Seq<u16>, index: u16)
    requires
        slab_chain(v, page, head, bump, s),
        index < bump,
        !s.contains(index),
    ensures
        slab_chain(
            DirView { links: put(v.links, (page, index), head), ..v },
            page,
            Some(index),
            bump,
            seq![index] + s,
        ),
        forall|i: u16| (seq![index] + s).contains(i) == (i == index || s.contains(i)),
{
    let v2 = DirView { links: put(v.links, (page, index), head), ..v };
    let t = seq![index] + s;
    assert(t[0] == index);
    assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k] < bump && (v2.links)((page, t[k])) == (if k + 1 < t.len() {
        Some(t[k + 1])
    } else {
        None::<u16>
    }) by {
        if k > 0 {
            assert(t[k] == s[k - 1]);
            assert(s[k - 1] != index);
        }
    }
    lemma_push_distinct(s, index);
}

/// A sequence without duplicates has none with a new element in front.
pub(super) proof fn lemma_push_distinct<A>(s: Seq<A>, p: A)
    requires
        s.no_duplicates(),
        !s.contains(p),
    ensures
        (seq![p] + s).no_duplicates(),
        forall|q: A| (seq![p] + s).contains(q) == (q == p || s.contains(q)),
{
    let t = seq![p] + s;
    assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j implies t[i] != t[j] by {
        if i > 0 && j > 0 {
            assert(t[i] == s[i - 1] && t[j] == s[j - 1]);
        } else if i == 0 {
            assert(t[j] == s[j - 1]);
        } else {
            assert(t[i] == s[i - 1]);
        }
    }
    assert forall|q: A| t.contains(q) == (q == p || s.contains(q)) by {
        if s.contains(q) {
            let a = choose|a: int| 0 <= a < s.len() && s[a] == q;
            assert(t[a + 1] == q);
        }
        if t.contains(q) && q != p {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == q;
            assert(s[i - 1] == q);
        }
        if q == p {
            assert(t[0] == q);
        }
    }
}

// --- the whole directory ----------------------------------------------------------------------

/// Page `s[k]` as a link, `None` past either end.
pub(in crate::store::page_store) open spec fn at(s: Seq<u32>, k: int) -> Option<PageId> {
    if 0 <= k < s.len() { Some(PageId(s[k])) } else { None }
}

/// `s` is the free list: from its head through each free page's link.
pub(in crate::store::page_store) open spec fn free_chain(v: DirView, s: Seq<u32>) -> bool {
    &&& v.free_head == at(s, 0)
    &&& s.no_duplicates()
    &&& forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < v.minted && (v.records)(s[k]) == PageRecord::Free { next: at(s, k + 1) }
}

/// The free list names each page once, every one minted: it holds no more pages than were minted,
/// and a free list with a head holds one at least.
pub(in crate::store::page_store) proof fn lemma_free_len(v: DirView, s: Seq<u32>)
    requires
        free_chain(v, s),
    ensures
        s.len() <= v.minted,
        v.free_head is Some ==> s.len() >= 1,
{
    let t = s.map_values(|x: u32| x as int);
    assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j implies t[i] != t[j] by {
        assert(s[i] != s[j]);
    }
    assert(t.no_duplicates());
    t.unique_seq_to_set();
    let range = vstd::set_lib::set_int_range(0, v.minted as int);
    vstd::set_lib::lemma_int_range(0, v.minted as int);
    assert forall|x: int| t.to_set().contains(x) implies range.contains(x) by {
        let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
        assert(s[i] < v.minted);
    }
    vstd::set_lib::lemma_len_subset(t.to_set(), range);
}

/// A record on partial list `lane` between `prev` and `next`. An `open` page, being worked on,
/// may be full.
pub(in crate::store::page_store) open spec fn listed(r: PageRecord, lane: u64, prev: Option<PageId>, next: Option<PageId>, open: bool) -> bool {
    match r {
        PageRecord::Chunk { class, pool, used, prev: p, next: n, .. } =>
            lane_of(pool, class) == lane && (open || used < per(class)) && p == prev && n == next,
        _ => false,
    }
}

/// `s` is partial list `lane`, linked both ways; `open` is the page being worked on, if any.
pub(in crate::store::page_store) open spec fn lane_chain(v: DirView, lane: u64, s: Seq<u32>, open: Option<u32>) -> bool {
    &&& (v.heads)(lane) == at(s, 0)
    &&& s.no_duplicates()
    &&& forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < v.minted && listed((v.records)(s[k]), lane, at(s, k - 1), at(s, k + 1), open == Some(s[k]))
}

/// A chunk page's record agrees with itself; `free` is its slab's list. An `open` page may hold
/// nothing.
pub(in crate::store::page_store) open spec fn page_ok(v: DirView, page: u32, free: Seq<u16>, open: bool) -> bool {
    match (v.records)(page) {
        PageRecord::Chunk { class, used, slots, .. } => {
            &&& class.spec_id() < 13
            &&& (open || 1 <= used)
            &&& used <= per(class)
            &&& slots_ok(v, page, class, used, slots, free)
        },
        _ => true,
    }
}

/// The lists a well-formed directory is made of: they are not stored, only followed.
pub(in crate::store::page_store) ghost struct Lists {
    pub free: Seq<u32>,
    pub lanes: spec_fn(u64) -> Seq<u32>,
    pub slabs: spec_fn(u32) -> Seq<u16>,
}

/// A page is on the list its record calls for: every free page on the free list, every chunk page
/// with a free extent on its partial list.
pub(in crate::store::page_store) open spec fn filed(v: DirView, w: Lists, page: u32) -> bool {
    match (v.records)(page) {
        PageRecord::Free { .. } => w.free.contains(page),
        PageRecord::Chunk { class, pool, used, .. } => used < per(class) ==> (w.lanes)(lane_of(pool, class)).contains(page),
        PageRecord::Whole => true,
    }
}

/// The directory is well formed, its lists `w`, except that page `open` may be in the middle of
/// a change: full on its partial list, or empty.
pub(in crate::store::page_store) open spec fn holds_x(v: DirView, w: Lists, open: Option<u32>) -> bool {
    &&& v.minted <= max_pages()
    &&& free_chain(v, w.free)
    &&& v.free_count == w.free.len()
    &&& forall|l: u64| l < lanes() ==> lane_chain(v, l, #[trigger] (w.lanes)(l), open)
    &&& forall|p: u32| p < v.minted ==> page_ok(v, p, #[trigger] (w.slabs)(p), open == Some(p))
    &&& forall|p: u32| p < v.minted && open != Some(p) ==> #[trigger] filed(v, w, p)
}

/// The directory is well formed, its lists `w`.
pub(in crate::store::page_store) open spec fn holds(v: DirView, w: Lists) -> bool {
    holds_x(v, w, None)
}

/// The directory is well formed.
pub(in crate::store::page_store) open spec fn valid(v: DirView) -> bool {
    exists|w: Lists| holds(v, w)
}

/// An extent as the directory keys it: page, class id and index.
pub(in crate::store::page_store) type Key = (u32, u8, u16);

/// Whether extent `k` is allocated, `slabs` the slabs' lists.
pub(in crate::store::page_store) open spec fn owns(v: DirView, slabs: spec_fn(u32) -> Seq<u16>, k: Key) -> bool {
    &&& k.0 < v.minted
    &&& match (v.records)(k.0) {
        PageRecord::Whole => k.1 == 13 && k.2 == 0,
        PageRecord::Chunk { class, slots, .. } => k.1 == class.spec_id() && taken(slots, per(class), slabs(k.0), k.2),
        PageRecord::Free { .. } => false,
    }
}

pub(in crate::store::page_store) open spec fn allocated_with(v: DirView, slabs: spec_fn(u32) -> Seq<u16>) -> ISet<Key> {
    ISet::new(|k: Key| owns(v, slabs, k))
}

/// The extents a well-formed directory has handed out.
pub(in crate::store::page_store) open spec fn allocated(v: DirView) -> ISet<Key> {
    allocated_with(v, (choose|w: Lists| holds(v, w)).slabs)
}

/// Settling an open chunk page writes records and list heads only: the granules stay.
pub(super) proof fn lemma_cells_stay(v: DirView, class: ByteClass, c: OpenChunk)
    ensures
        settled(v, class, c).cells == v.cells,
{
}

/// Unlinking a page from a partial list, or giving it to the free list, keeps the granules.
pub(super) proof fn lemma_cells_relinked(v: DirView)
    ensures
        forall|l: u64, prev: Option<PageId>, next: Option<PageId>| #[trigger] unlinked(v, l, prev, next).cells == v.cells,
        forall|p: PageId| #[trigger] given(v, p).cells == v.cells,
{
}

/// Freeing extent `e` changes no granule outside it: a slab link, written only on a slab page of
/// 16-byte extents, is the freed extent's own granule.
pub(super) proof fn lemma_freed_cells(v0: DirView, v1: DirView, e: Extent, slots: Slots)
    requires
        slots is Bitmap ==> v1 == v0,
        slots is Slab ==> e.spec_class().spec_id() == 0,
        forall|k: (u32, u16)| k != (e.spec_page().0, key(e).2) ==> #[trigger] (v1.cells)(k) == (v0.cells)(k),
    ensures
        forall|k: (u32, u16)| !granule_in(e, k) ==> #[trigger] (v1.cells)(k) == (v0.cells)(k),
{
    if slots is Slab {
        let id = e.spec_class().spec_id();
        assert(id & 15 == 0) by (bit_vector)
            requires
                id == 0,
        ;
        assert(CLASS_BYTES[0] == 16);
        assert(granule_in(e, (e.spec_page().0, key(e).2)));
    }
}

/// Granule `k` lies inside extent `e`, as its key places it: on its page, from its index on.
pub(in crate::store::page_store) open spec fn granule_in(e: Extent, k: (u32, u16)) -> bool {
    let n = bytes(e.spec_class()) as int;
    &&& k.0 == e.spec_page().0
    &&& key(e).2 * n <= 16 * k.1 < key(e).2 * n + n
}

/// An extent's key.
pub(in crate::store::page_store) open spec fn key(e: Extent) -> Key {
    (e.spec_page().0, e.spec_class().spec_id(), (e.spec_start() as int / bytes(e.spec_class()) as int) as u16)
}

// --- an open chunk page ------------------------------------------------------------------------

/// The directory with open chunk page `c` written back as it stands.
pub(super) open spec fn overlay(v: DirView, c: OpenChunk, class: ByteClass) -> DirView {
    with_record(v, c.page.0, chunk_record(c, class))
}

/// Chunk page `c` of `class` is open: written back as it stands, the directory would be well
/// formed but for `c` itself, which may be full and listed, or empty.
pub(super) open spec fn checked_out(v: DirView, w: Lists, c: OpenChunk, class: ByteClass) -> bool {
    &&& class.spec_id() < 13
    &&& c.page.0 < v.minted
    &&& holds_x(overlay(v, c, class), w, Some(c.page.0))
    &&& c.listed() == (w.lanes)(lane_of(c.pool, class)).contains(c.page.0)
}

/// Partial list head `h`, opened.
pub(super) open spec fn head_chunk(h: PageId, r: PageRecord, pool: Pool) -> OpenChunk {
    match r {
        PageRecord::Chunk { used, prev, next, slots, .. } => OpenChunk { page: h, pool, used, prev, next, slots, listing: Listing::Listed },
        _ => OpenChunk { page: h, pool, used: 0, prev: None, next: None, slots: Slots::Bitmap(0), listing: Listing::Listed },
    }
}

/// A fresh page `p`, opened as a chunk page of `class` for `pool`.
pub(super) open spec fn fresh_chunk(p: PageId, pool: Pool, class: ByteClass) -> OpenChunk {
    OpenChunk {
        page: p,
        pool,
        used: 0,
        prev: None,
        next: None,
        slots: if class.spec_id() == 0 { Slots::Slab { head: None, bump: 0 } } else { Slots::Bitmap(0) },
        listing: Listing::Unlisted,
    }
}

/// The lists once [`super::take_page`] took `p`, a fresh page with an empty slab list.
pub(super) open spec fn fresh_lists(v: DirView, w: Lists, p: PageId) -> Lists {
    Lists {
        free: if v.free_head is Some { w.free.drop_first() } else { w.free },
        lanes: w.lanes,
        slabs: put(w.slabs, p.0, Seq::empty()),
    }
}

/// The directory after [`super::give_page`] frees `p`.
pub(super) open spec fn given(v: DirView, p: PageId) -> DirView {
    DirView {
        records: put(v.records, p.0, PageRecord::Free { next: v.free_head }),
        free_head: Some(p),
        free_count: v.free_count + 1,
        ..v
    }
}

/// `x` names no page, or a chunk page the directory has.
pub(super) open spec fn link_ok(v: DirView, x: Option<PageId>) -> bool {
    match x {
        Some(q) => q.0 < v.minted && is_chunk((v.records)(q.0)),
        None => true,
    }
}

/// What [`super::settle`] needs of the directory.
pub(super) open spec fn settle_ready(v: DirView, c: OpenChunk, class: ByteClass) -> bool {
    &&& lane_of(c.pool, class) < lanes()
    &&& c.page.0 < v.minted
    &&& c.listed() && c.used >= per(class) ==> link_ok(v, c.prev) && link_ok(v, c.next)
    &&& !c.listed() && c.used < per(class) ==> link_ok(v, (v.heads)(lane_of(c.pool, class)))
}

/// Chunk page `p` with record `r`, opened to return an extent.
pub(super) open spec fn release_chunk(p: PageId, r: PageRecord, class: ByteClass) -> OpenChunk {
    match r {
        PageRecord::Chunk { pool, used, prev, next, slots, .. } => OpenChunk {
            page: p,
            pool,
            used,
            prev,
            next,
            slots,
            listing: if used < per(class) { Listing::Listed } else { Listing::Unlisted },
        },
        _ => OpenChunk { page: p, pool: Pool::Edges, used: 0, prev: None, next: None, slots: Slots::Bitmap(0), listing: Listing::Unlisted },
    }
}

/// The directory after an empty open chunk page goes back to the free list.
pub(super) open spec fn emptied(v: DirView, c: OpenChunk, class: ByteClass) -> DirView {
    given(if c.listed() { unlinked(v, lane_of(c.pool, class), c.prev, c.next) } else { v }, c.page)
}

/// The directory after [`super::settle`].
pub(super) open spec fn settled(v: DirView, class: ByteClass, c: OpenChunk) -> DirView {
    let l = lane_of(c.pool, class);
    let room = c.used < per(class);
    if c.listed() && !room {
        with_record(unlinked(v, l, c.prev, c.next), c.page.0, chunk_record(OpenChunk { prev: None, next: None, ..c }, class))
    } else if !c.listed() && room {
        with_record(pushed(v, l, c.page), c.page.0, chunk_record(OpenChunk { prev: None, next: (v.heads)(l), ..c }, class))
    } else {
        with_record(v, c.page.0, chunk_record(c, class))
    }
}

impl OpenChunk {
    /// Whether the page is on its partial list.
    pub(super) open spec fn listed(self) -> bool {
        self.listing is Listed
    }
}

/// The lists once [`super::open_chunk`] opened `c`.
pub(super) open spec fn opened_lists(v: DirView, w: Lists, c: OpenChunk) -> Lists {
    if c.listed() { w } else { fresh_lists(v, w, c.page) }
}

/// Slab list `free` once [`super::free_slot`] returned extent `index`.
pub(in crate::store::page_store) open spec fn freed(slots: Slots, free: Seq<u16>, index: u16) -> Seq<u16> {
    match slots {
        Slots::Slab { .. } => seq![index] + free,
        Slots::Bitmap(_) => free,
    }
}

/// An open chunk page whose record an encoding can hold.
pub(super) open spec fn chunk_canon(c: OpenChunk, class: ByteClass) -> bool {
    id_canon(c.page) && record_canon(chunk_record(c, class))
}

/// The page a link names.
pub(in crate::store::page_store) open spec fn link_target(link: Link) -> Option<PageId> {
    match link {
        Link::Prev(to) => to,
        Link::Next(to) => to,
    }
}

} // verus!
