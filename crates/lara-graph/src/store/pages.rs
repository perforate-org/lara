//! Pages: the store's 4 KiB units, taken from the memory once and reused once freed.
//!
//! Page 0 is the header. A page is *minted* when it is first taken; the memory grows only to mint.
//! A freed page goes on the free list, a list linked through the pages themselves (the first four
//! bytes of a free page name the next, 0 ending the list), and is taken again before any page is
//! minted. The header holds the list's head and length and how many pages are minted.
//!
//! Every write that needs pages first makes sure it can have them ([`Pages::ensure`]): taking a
//! page then cannot fail, so a write never stops half done.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). `Pages::wf`: the pages the free list holds are
//! distinct, the allocator holds each one's token, and each one's first bytes name the next; the
//! allocator holds the token of every page not yet minted that the memory holds; the header holds
//! the list and the minted count. Proved: [`Pages::take`] keeps it, returns the token of a page
//! that is neither the header nor one held elsewhere, and uses one page of what
//! [`Pages::ensure`] made sure of; [`Pages::give`] keeps it for any page whose token it is given.
//! That a page given back is not on the free list already, or the header, needs no check: a
//! token for it could not be held beside the allocator's.

use super::bytes::{Bytes, MEMORY_PAGE};
use super::claims::Claims;
use super::header::{Header, PAGE, field};
use crate::error::Error;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u32_bytes, u32_of};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

#[cfg(verus_keep_ghost)]
use super::claims::in_unit;
#[cfg(verus_keep_ghost)]
use super::span::{Span, agrees, gather_all, lemma_written_inside, range, reach, take};
#[cfg(verus_keep_ghost)]
use vstd::modes::tracked_swap;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::GhostMapAuth;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::GhostSubmap;

/// Store pages per page of the memory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PER_MEMORY_PAGE: u64 = 16;
const _: () = assert!(PER_MEMORY_PAGE * PAGE == MEMORY_PAGE);

/// Pages past which ids do not reach: a page id is a `u32` below this.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX_PAGES: u64 = 0xFFFF_FFFF;

/// A page of the store.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct PageId(u32);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PageId {
    /// The page whose first byte is `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            offset % PAGE == 0,
            offset / PAGE <= MAX_PAGES,
        ensures
            r.id() * PAGE == offset,
    ))]
    pub(crate) fn at(offset: u64) -> Self {
        #[expect(
            clippy::cast_possible_truncation,
            clippy::as_conversions,
            reason = "below u32::MAX: required"
        )]
        let page = (offset / PAGE) as u32;
        Self(page)
    }

    /// The page's number.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.id(),
    ))]
    pub(crate) const fn get(self) -> u32 {
        self.0
    }

    /// The page's first byte.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.id() * PAGE,
            self.id() <= MAX_PAGES,
    ))]
    pub(crate) const fn offset(self) -> u64 {
        #[expect(clippy::as_conversions, reason = "u64::from is not const; widening")]
        let page = self.0 as u64;
        page * PAGE
    }
}

/// [`PAGE`] as a length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const PAGE_LEN: usize = 4096;
const _: () = assert!(PAGE == 4096 && PAGE_LEN == 4096);

/// What a memory being formatted holds past the header.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Contents {
    /// Zeros: the memory was empty and grew.
    Zeros,
    /// Whatever it held before.
    Unknown,
}

/// The page allocator.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(crate) struct Pages {
    /// Pages minted, the header's included.
    minted: u32,
    /// Pages the memory holds.
    backed: u64,
    /// The first free page, or 0.
    free_head: u32,
    /// How many pages are free.
    free_count: u64,
    /// The first page from which the pages not yet minted are known to hold zeros, as the
    /// memory's growth gives them: past the memory's end when the store was opened, or formatted
    /// over bytes it did not write.
    clean: u64,
    /// The free list, in order.
    #[cfg(verus_keep_ghost)]
    list: Ghost<Seq<u32>>,
    /// The token of each free page.
    #[cfg(verus_keep_ghost)]
    free: Tracked<Map<u32, Span>>,
    /// The token of the pages not yet minted that the memory holds.
    #[cfg(verus_keep_ghost)]
    fresh: Tracked<Span>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl PageId {
    /// The page's number.
    pub(crate) closed spec fn id(self) -> nat {
        self.0 as nat
    }

    /// A page's number fits a `u32`.
    pub(crate) proof fn lemma_fits(self)
        ensures
            self.id() <= MAX_PAGES,
    {
    }

    /// Pages with the same number are the same.
    pub(crate) proof fn lemma_numbered(a: Self, b: Self)
        ensures
            a.id() == b.id() ==> a == b,
    {
    }
}

/// The page that follows the `i`-th of free list `list`, or 0 after the last.
pub(crate) open spec fn next_of(list: Seq<u32>, i: int) -> u32 {
    if i + 1 < list.len() { list[i + 1] } else { 0 }
}

/// `list` is a free list a store left in `contents` with `minted` pages minted: distinct pages,
/// each minted and not the header, each naming the next in its first bytes.
pub(crate) open spec fn lies(list: Seq<u32>, minted: nat, contents: Seq<u8>) -> bool {
    &&& list.no_duplicates()
    &&& forall|i: int| 0 <= i < list.len() ==> {
        let p = #[trigger] list[i];
        &&& 0 < p < minted
        &&& u32_of(contents.subrange(p * PAGE, p * PAGE + 4)) == next_of(list, i)
    }
}

/// No unit of the pages in `list` is taken in `claims`.
pub(crate) open spec fn spared(claims: Claims, list: Seq<u32>) -> bool {
    forall|u: int| 0 <= u < claims.len() / 16 && list.contains((u / 256) as u32) ==> !#[trigger] claims.taken(u)
}

/// What [`Pages::check`] needs to read the pages a store left: the header's page fields as it
/// wrote them, with `list` its free list, and none of the pages past those minted or on the
/// list taken.
pub(crate) open spec fn left(header: &Header, contents: Seq<u8>, claims: Claims, list: Seq<u32>) -> bool {
    let minted = header.value(field::MINTED as int);
    &&& 1 <= minted
    &&& minted * PAGE <= contents.len() <= MAX_PAGES * PAGE
    &&& header.value(field::FREE_COUNT as int) == list.len()
    &&& header.value(field::FREE_HEAD as int) == (if list.len() > 0 { list[0] } else { 0 })
    &&& lies(list, minted as nat, contents)
    &&& spared(claims, list)
    &&& forall|u: int| minted * 256 <= u < claims.len() / 16 ==> !#[trigger] claims.taken(u)
}

/// Unit `u` lies in a page that the allocator left with free list `list` and `minted` pages
/// minted holds: one not yet minted, or one on the list.
pub(crate) open spec fn unit(list: Seq<u32>, minted: nat, u: int) -> bool {
    u / 256 >= minted || list.contains((u / 256) as u32)
}

/// Units below those of page `minted` lie in pages below it.
proof fn lemma_page_of(u: int, minted: nat)
    requires
        u >= 0,
    ensures
        (minted * PAGE) / 16 == minted * 256,
        u / 256 < minted <==> u < minted * 256,
{
    assert((minted * PAGE) / 16 == minted * 256) by (nonlinear_arith);
    assert(u / 256 < minted <==> u < minted * 256) by (nonlinear_arith) requires u >= 0;
}

/// The pages past those minted are whole untaken units of the memory, when none of their units
/// is taken.
proof fn lemma_fresh_fits(claims: Claims, minted: nat, backed: nat)
    requires
        minted < backed,
        claims.len() == backed * PAGE,
        backed * PAGE <= u64::MAX,
        forall|u: int| minted * 256 <= u < claims.len() / 16 ==> !#[trigger] claims.taken(u),
    ensures
        claims.fits(minted * PAGE, (backed - minted) * PAGE),
{
    assert(claims.len() / 16 == backed * 256 && (minted * PAGE) / 16 == minted * 256
        && (minted * PAGE + (backed - minted) * PAGE) / 16 == backed * 256) by (nonlinear_arith)
        requires claims.len() == backed * 4096, minted < backed;
    assert((minted * PAGE) % 16 == 0 && ((backed - minted) * PAGE) % 16 == 0
        && minted * PAGE + (backed - minted) * PAGE == backed * PAGE) by (nonlinear_arith)
        requires minted < backed;
}

/// Taking the pages past those minted leaves the minted pages of `list` untaken.
proof fn lemma_still_spared(start: Claims, claims: Claims, list: Seq<u32>, minted: nat)
    requires
        spared(start, list),
        claims.len() == start.len(),
        start.len() <= MAX_PAGES * PAGE,
        forall|i: int| 0 <= i < list.len() ==> #[trigger] list[i] < minted,
        forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u) ==> start.taken(u) || u >= minted * 256,
    ensures
        spared(claims, list),
{
    assert forall|u: int| 0 <= u < claims.len() / 16 && list.contains((u / 256) as u32)
        implies !#[trigger] claims.taken(u) by {
        let j = choose|j: int| 0 <= j < list.len() && list[j] == (u / 256) as u32;
        assert(u / 256 <= u32::MAX) by (nonlinear_arith)
            requires 0 <= u < claims.len() / 16, claims.len() <= 0xFFFF_FFFF * 4096;
        assert(list[j] < minted);
        lemma_page_of(u, minted);
        assert(!start.taken(u));
    }
}

/// The page a free page's first bytes name.
pub(crate) open spec fn link(span: Span) -> u32 {
    u32_of(span.bytes().take(4))
}

/// Entry `j` of a free list read so far: a page other than 0, taken in `claims`, whose token is
/// in `free`, of authority `id`, linked to the next entry.
spec fn walked_at(list: Seq<u32>, free: Map<u32, Span>, claims: Claims, id: Loc, j: int) -> bool {
    let p = list[j];
    &&& p != 0
    &&& p * 256 < claims.len() / 16
    &&& claims.taken(p * 256)
    &&& free[p].id() == id
    &&& free[p].start() == p * PAGE
    &&& free[p].bytes().len() == PAGE
    &&& j + 1 < list.len() ==> link(free[p]) == list[j + 1]
}

/// A free list read so far: `list`'s pages are distinct and each entry is as
/// `walked_at` says, with a token in `free` for each and nothing else.
spec fn walked(list: Seq<u32>, free: Map<u32, Span>, claims: Claims, id: Loc) -> bool {
    &&& list.no_duplicates()
    &&& forall|k: u32| #[trigger] free.contains_key(k) <==> list.contains(k)
    &&& forall|j: int| #![trigger list[j]] 0 <= j < list.len() ==> walked_at(list, free, claims, id, j)
}

/// Reading page `p`, which the last page links to, whose units `claims` took and `before` had
/// not, extends the list.
proof fn lemma_walk(list: Seq<u32>, free: Map<u32, Span>, before: Claims, claims: Claims, id: Loc, p: u32, span: Span)
    requires
        walked(list, free, before, id),
        claims.grew(&before),
        p != 0,
        p * 256 < before.len() / 16,
        !before.taken(p * 256),
        claims.taken(p * 256),
        list.len() > 0 ==> link(free[list.last()]) == p,
        span.id() == id,
        span.start() == p * PAGE,
        span.bytes().len() == PAGE,
    ensures
        walked(list.push(p), free.insert(p, span), claims, id),
{
    let (l, f) = (list.push(p), free.insert(p, span));
    assert(!list.contains(p)) by {
        if list.contains(p) {
            let j = choose|j: int| 0 <= j < list.len() && list[j] == p;
            assert(before.taken(list[j] * 256));
        }
    }
    assert forall|k: u32| #[trigger] f.contains_key(k) <==> l.contains(k) by {
        if k == p {
            assert(l[list.len() as int] == p);
        } else if list.contains(k) {
            let j = choose|j: int| 0 <= j < list.len() && list[j] == k;
            assert(l[j] == k);
        } else if l.contains(k) {
            let j = choose|j: int| 0 <= j < l.len() && l[j] == k;
            assert(l[j] == list[j]);
        }
    }
    assert forall|j: int| #![trigger l[j]] 0 <= j < l.len() implies walked_at(l, f, claims, id, j) by {
        if j < list.len() {
            assert(l[j] == list[j]);
            assert(list[j] != p);
            assert(before.taken(list[j] * 256));
        }
    }
}

/// A list of distinct pages, none 0, is no longer than there are ids.
proof fn lemma_list_bound(list: Seq<u32>)
    requires
        list.no_duplicates(),
        forall|i: int| 0 <= i < list.len() ==> #[trigger] list[i] != 0,
    ensures
        list.len() <= MAX_PAGES,
{
    broadcast use Set::lemma_map_contains;
    list.unique_seq_to_set();
    let pages = list.to_set();
    let widen = |p: u32| p as int;
    let ints = pages.map(widen);
    assert(pages.injective_on(widen));
    vstd::set_lib::lemma_map_size(pages, ints, widen);
    let ids = vstd::set_lib::set_int_range(1, 0x1_0000_0000);
    vstd::set_lib::lemma_int_range(1, 0x1_0000_0000);
    assert forall|x: int| ints.contains(x) implies ids.contains(x) by {
        let p = choose|p: u32| pages.contains(p) && widen(p) == x;
        let i = choose|i: int| 0 <= i < list.len() && list[i] == p;
        assert(list[i] != 0);
    }
    vstd::set_lib::lemma_len_subset(ints, ids);
}

impl Pages {
    /// The allocator agrees with its tokens, the memory and the header.
    pub(crate) open spec fn wf<M: Memory>(&self, header: &Header, bytes: &Bytes<M>) -> bool {
        &&& header.wf()
        &&& bytes.wf()
        &&& bytes.id() == header.id()
        &&& self.inner_wf(header, bytes.backed())
    }

    /// The allocator agrees with its tokens, the memory and the header's page fields.
    pub(crate) closed spec fn inner_wf(&self, header: &Header, backed: nat) -> bool {
        &&& self.fresh@.id() == header.id()
        &&& header.value(field::MINTED as int) == self.minted
        &&& header.value(field::FREE_HEAD as int) == self.free_head
        &&& header.value(field::FREE_COUNT as int) == self.free_count
        &&& 1 <= self.minted <= self.backed <= MAX_PAGES
        &&& backed == self.backed * PAGE
        &&& self.fresh@.start() == self.minted * PAGE
        &&& self.fresh@.end() == self.backed * PAGE
        &&& forall|k: int| 0 <= k < self.fresh@.bytes().len() && self.clean * PAGE <= self.fresh@.start() + k
            ==> #[trigger] self.fresh@.bytes()[k] == 0
        &&& self.list@.len() == self.free_count
        &&& self.list@.no_duplicates()
        &&& self.free_head == (if self.list@.len() > 0 { self.list@[0] } else { 0 })
        &&& forall|k: u32| #[trigger] self.free@.contains_key(k) <==> self.list@.contains(k)
        &&& forall|i: int| 0 <= i < self.list@.len() ==> {
            let p = #[trigger] self.list@[i];
            &&& p != 0
            &&& self.free@[p].id() == header.id()
            &&& self.free@[p].start() == p * PAGE
            &&& self.free@[p].bytes().len() == PAGE
            &&& link(self.free@[p]) == next_of(self.list@, i)
        }
    }

    /// A token of the store held beside the allocator lies in the pages minted: those not yet
    /// minted are the allocator's, and the memory ends with them.
    pub(crate) proof fn lemma_minted<M: Memory>(tracked &mut self, header: &Header, tracked bytes: &Bytes<M>, tracked t: &Span)
        requires
            old(self).wf(header, bytes),
            t.id() == header.id(),
            t.bytes().len() > 0,
        ensures
            final(self).wf(header, bytes),
            final(self).spare() == old(self).spare(),
            final(self).free_list() == old(self).free_list(),
            t.end() <= header.value(field::MINTED as int) * PAGE,
    {
        bytes.within(t);
        if self.fresh@.bytes().len() > 0 {
            let tracked fresh = self.fresh.borrow_mut();
            fresh.disjoint(t);
        }
    }

    /// [`Self::lemma_minted`] of an allocator saved beside `auth`, the authority of memory
    /// holding `contents`.
    pub(crate) proof fn lemma_minted_in(tracked &mut self, header: &Header, tracked auth: &GhostMapAuth<nat, u8>, contents: Seq<u8>, tracked t: &Span)
        requires
            old(self).inner_wf(header, contents.len()),
            auth.id() == header.id(),
            auth@ == super::bytes::as_map(contents),
            t.id() == header.id(),
            t.bytes().len() > 0,
        ensures
            final(self).inner_wf(header, contents.len()),
            final(self).spare() == old(self).spare(),
            final(self).free_list() == old(self).free_list(),
            t.end() <= header.value(field::MINTED as int) * PAGE,
    {
        t.lemma_in(auth, contents);
        if self.fresh@.bytes().len() > 0 {
            let tracked fresh = self.fresh.borrow_mut();
            fresh.disjoint(t);
        }
    }

    /// The pages on the free list of the first `n` lie below those minted.
    proof fn lemma_listed_below<M: Memory>(tracked &mut self, header: &Header, tracked bytes: &Bytes<M>, n: int)
        requires
            old(self).wf(header, bytes),
            0 <= n <= old(self).free_list().len(),
        ensures
            final(self).wf(header, bytes),
            final(self).spare() == old(self).spare(),
            final(self).free_list() == old(self).free_list(),
            forall|i: int| 0 <= i < n ==> #[trigger] final(self).free_list()[i] < header.value(field::MINTED as int),
        decreases n,
    {
        if n > 0 {
            self.lemma_listed_below(header, bytes, n - 1);
            let p = self.list@[n - 1];
            assert(self.list@.contains(p));
            let tracked t = self.free.borrow().tracked_borrow(p);
            let tracked fresh = self.fresh.borrow_mut();
            bytes.within(t);
            if fresh.bytes().len() > 0 {
                fresh.disjoint(t);
            }
            assert(p * PAGE < self.minted * PAGE);
            assert(p < self.minted) by (nonlinear_arith)
                requires p * 4096 < self.minted * 4096;
        }
    }

    /// The header's page fields lie below the pages minted: the free list holds fewer pages,
    /// none of them the header's, and starts with one of them.
    pub(crate) proof fn lemma_fields<M: Memory>(tracked &mut self, header: &Header, tracked bytes: &Bytes<M>)
        requires
            old(self).wf(header, bytes),
        ensures
            final(self).wf(header, bytes),
            final(self).spare() == old(self).spare(),
            final(self).free_list() == old(self).free_list(),
            1 <= header.value(field::MINTED as int) <= MAX_PAGES,
            header.value(field::MINTED as int) * PAGE <= bytes.backed(),
            header.value(field::FREE_COUNT as int) < header.value(field::MINTED as int),
            header.value(field::FREE_HEAD as int) < header.value(field::MINTED as int),
    {
        let ghost n = self.list@.len() as int;
        self.lemma_listed_below(header, bytes, n);
        let list = self.list@;
        let minted = self.minted as int;
        let ids = list.map_values(|p: u32| p as int);
        assert(ids.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < ids.len() && 0 <= j < ids.len() && i != j implies ids[i] != ids[j] by {
                assert(list[i] != list[j]);
            }
        }
        assert forall|i: int| 0 <= i < ids.len() implies 1 <= #[trigger] ids[i] < minted by {
            assert(list[i] != 0);
        }
        super::span::lemma_few(ids, 1, minted);
        assert(self.minted * PAGE <= bytes.backed()) by (nonlinear_arith)
            requires self.minted <= self.backed, bytes.backed() == self.backed * 4096;
    }

    /// Gives every token of the allocator to `into`, which held none of their bytes: the free
    /// pages and those not yet minted. Any memory holding what `into` then holds holds the free
    /// list as the allocator left it.
    #[verifier::spinoff_prover]
    pub(crate) proof fn gather(tracked self, header: &Header, backed: nat, tracked into: &mut GhostSubmap<nat, u8>)
        requires
            self.inner_wf(header, backed),
            old(into).id() == header.id(),
        ensures
            final(into).id() == old(into).id(),
            forall|a: nat| #[trigger] old(into)@.dom().contains(a)
                ==> final(into)@.dom().contains(a) && final(into)@[a] == old(into)@[a],
            forall|u: int| 0 <= u < backed / 16 && #[trigger] unit(self.free_list(), header.value(field::MINTED as int) as nat, u)
                ==> final(into)@.dom().contains((16 * u) as nat) && !old(into)@.dom().contains((16 * u) as nat),
            forall|u: int, a: nat| 0 <= u < backed / 16 && #[trigger] unit(self.free_list(), header.value(field::MINTED as int) as nat, u)
                && #[trigger] in_unit(u, a) ==> final(into)@.dom().contains(a) && !old(into)@.dom().contains(a),
            forall|contents: Seq<u8>| contents.len() == backed && agrees(final(into)@, contents)
                ==> #[trigger] lies(self.free_list(), header.value(field::MINTED as int) as nat, contents),
            1 <= header.value(field::MINTED as int),
            header.value(field::MINTED as int) * PAGE <= backed <= MAX_PAGES * PAGE,
            backed % (PAGE as nat) == 0,
            header.value(field::FREE_COUNT as int) == self.free_list().len(),
            header.value(field::FREE_HEAD as int) == (if self.free_list().len() > 0 { self.free_list()[0] } else { 0 }),
    {
        assert(backed % (PAGE as nat) == 0) by (nonlinear_arith) requires backed == self.backed * 4096;
        assert(self.minted * PAGE <= backed <= MAX_PAGES * PAGE) by (nonlinear_arith)
            requires backed == self.backed * 4096, self.minted <= self.backed <= MAX_PAGES;
        let ghost (list, minted, top) = (self.list@, self.minted as nat, self.backed as nat);
        let ghost (free, span) = (self.free@, self.fresh@);
        let ghost first = into@;
        let tracked Pages { free: map, fresh, .. } = self;
        let tracked map = map.get();
        let tracked fresh = fresh.get();
        assert forall|i: int| 0 <= i < list.len() implies #[trigger] map.contains_key(list[i]) && map[list[i]].id() == into.id() by {
            assert(list.contains(list[i]));
        }
        gather_all(map, list, into);
        let ghost mid = into@;
        fresh.gather(into);
        assert forall|i: int| 0 <= i < list.len() implies #[trigger] reach(free, list[i]) == range((list[i] * PAGE) as nat, PAGE as nat) by {}
        assert forall|u: int| 0 <= u < backed / 16 && #[trigger] unit(list, minted, u)
            implies into@.dom().contains((16 * u) as nat) && !first.dom().contains((16 * u) as nat) by {
            let a = (16 * u) as nat;
            if u / 256 >= minted {
                assert(span.start() <= a < span.end()) by (nonlinear_arith)
                    requires u / 256 >= minted, 0 <= u < backed / 16, span.start() == minted * 4096,
                        span.end() == top * 4096, backed == top * 4096, a == 16 * u;
                assert(range(span.start(), span.bytes().len()).contains(a));
            } else {
                let i = choose|i: int| 0 <= i < list.len() && list[i] == (u / 256) as u32;
                assert(list[i] * PAGE <= a < list[i] * PAGE + PAGE) by (nonlinear_arith)
                    requires list[i] == u / 256, a == 16 * u, u >= 0;
                assert(reach(free, list[i]).contains(a));
            }
        }
        assert forall|u: int, a: nat| 0 <= u < backed / 16 && #[trigger] unit(list, minted, u) && #[trigger] in_unit(u, a)
            implies into@.dom().contains(a) && !first.dom().contains(a) by {
            if u / 256 >= minted {
                assert(span.start() <= a < span.end()) by (nonlinear_arith)
                    requires u / 256 >= minted, 0 <= u < backed / 16, span.start() == minted * 4096,
                        span.end() == top * 4096, backed == top * 4096, 16 * u <= a < 16 * u + 16;
                assert(range(span.start(), span.bytes().len()).contains(a));
            } else {
                let i = choose|i: int| 0 <= i < list.len() && list[i] == (u / 256) as u32;
                assert(list[i] * PAGE <= a < list[i] * PAGE + PAGE) by (nonlinear_arith)
                    requires list[i] == u / 256, 16 * u <= a < 16 * u + 16, u >= 0;
                assert(reach(free, list[i]).contains(a));
            }
        }
        assert forall|contents: Seq<u8>| contents.len() == backed && agrees(into@, contents)
            implies #[trigger] lies(list, minted, contents) by {
            assert forall|i: int| 0 <= i < list.len() implies {
                let p = #[trigger] list[i];
                &&& 0 < p < minted
                &&& u32_of(contents.subrange(p * PAGE, p * PAGE + 4)) == next_of(list, i)
            } by {
                let p = list[i];
                let at = (p * PAGE) as nat;
                assert(reach(free, p).contains(at));
                assert(into@.dom().contains(at));
                if p >= minted {
                    assert(span.start() <= at < span.end()) by (nonlinear_arith)
                        requires p >= minted, at == p * 4096, at < backed, span.start() == minted * 4096,
                            span.end() == top * 4096, backed == top * 4096;
                    assert(range(span.start(), span.bytes().len()).contains(at));
                    assert(mid.dom().contains(at));
                }
                assert forall|k: int| 0 <= k < 4 implies #[trigger] contents.subrange(p * PAGE, p * PAGE + 4)[k]
                    == free[p].bytes().take(4)[k] by {
                    let b = (at + k) as nat;
                    assert(reach(free, p).contains(b));
                    assert(into@.dom().contains(b));
                }
                assert(contents.subrange(p * PAGE, p * PAGE + 4) =~= free[p].bytes().take(4));
            }
        }
    }

    /// The allocator stays well formed under a header whose page fields are the same, over a
    /// memory written outside its pages.
    pub(crate) proof fn lemma_keeps<M: Memory>(&self, a: &Header, b: &Header, x: &Bytes<M>, y: &Bytes<M>)
        requires
            self.wf(a, x),
            b.wf(),
            b.id() == a.id(),
            y.kept(x),
            forall|f: int| 0 <= f < 3 ==> #[trigger] b.value(f) == a.value(f),
        ensures
            self.wf(b, y),
    {
        assert(b.value(field::MINTED as int) == a.value(field::MINTED as int));
        assert(b.value(field::FREE_HEAD as int) == a.value(field::FREE_HEAD as int));
        assert(b.value(field::FREE_COUNT as int) == a.value(field::FREE_COUNT as int));
    }

    /// The memory holds no more bytes than page ids reach.
    pub(crate) proof fn lemma_backed<M: Memory>(&self, header: &Header, bytes: &Bytes<M>)
        requires
            self.wf(header, bytes),
        ensures
            bytes.backed() <= MAX_PAGES * PAGE,
    {
    }

    /// What [`Self::check_list`] needs to read `model`, the free list a store left: the list
    /// lies in the memory as the fields say, and none of its pages is taken.
    spec fn walks<M: Memory>(&self, model: Seq<u32>, bytes: &Bytes<M>, claims: Claims) -> bool {
        &&& self.minted * PAGE <= bytes.backed()
        &&& lies(model, self.minted as nat, bytes.contents())
        &&& self.free_count == model.len()
        &&& self.free_head == (if model.len() > 0 { model[0] } else { 0 })
        &&& spared(claims, model)
    }

    /// Whether unit `u` lies in a page the allocator holds: free, or not yet minted.
    pub(crate) closed spec fn holds_unit(&self, u: int) -> bool {
        u / 256 >= self.minted || self.list@.contains((u / 256) as u32)
    }

    /// The free list, in order.
    pub(crate) closed spec fn free_list(&self) -> Seq<u32> {
        self.list@
    }

    /// A unit lies in a page the allocator holds exactly when [`unit`] names it.
    pub(crate) proof fn lemma_holds_unit(&self, header: &Header, backed: nat, u: int)
        requires
            self.inner_wf(header, backed),
        ensures
            self.holds_unit(u) == unit(self.free_list(), header.value(field::MINTED as int) as nat, u),
    {
    }

    /// Pages that can be taken without growing the memory.
    pub(crate) closed spec fn spare(&self) -> nat {
        (self.free_count + (self.backed - self.minted)) as nat
    }

    /// The next page taken is a fresh one known to hold zeros.
    pub(crate) closed spec fn blank_next(&self) -> bool {
        self.list@.len() == 0 && self.clean <= self.minted
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pages {
    /// Whether a page can be taken without growing the memory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(header): Ghost<Header>, Ghost(backed): Ghost<nat>
        requires
            self.inner_wf(&header, backed),
        ensures
            r == (self.spare() >= 1),
    ))]
    pub(crate) fn has_spare(&self) -> bool {
        self.free_count > 0 || self.backed > u64::from(self.minted)
    }

    /// How many bytes the memory holds, as the allocator keeps it: no call to the memory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(header): Ghost<Header>, Ghost(backed): Ghost<nat>
        requires
            self.inner_wf(&header, backed),
        ensures
            r as nat == backed,
    ))]
    pub(crate) fn backed_bytes(&self) -> u64 {
        self.backed * PAGE
    }

    /// Whether the byte at `offset` lies in a page minted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(header): Ghost<Header>, Ghost(backed): Ghost<nat>
        requires
            self.inner_wf(&header, backed),
        ensures
            r == (offset / PAGE < header.value(field::MINTED as int)),
    ))]
    pub(crate) fn mints(&self, offset: u64) -> bool {
        offset / PAGE < u64::from(self.minted)
    }

    /// The allocator of a store being formatted: the header minted, the rest of the memory's
    /// pages fresh.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(fresh): Tracked<Span>
        requires
            old(header).wf(),
            old(bytes).serves(old(header).id()),
            forall|f: int| 0 <= f < 3 ==> #[trigger] old(header).value(f) == 0,
            fresh.id() == old(header).id(),
            fresh.start() == PAGE,
            fresh.end() == old(bytes).backed(),
            2 * PAGE <= old(bytes).backed() <= MAX_PAGES * PAGE,
            old(bytes).backed() % (PAGE as nat) == 0,
            contents is Zeros ==> forall|k: int| 0 <= k < fresh.bytes().len() ==> #[trigger] fresh.bytes()[k] == 0,
        ensures
            final(bytes).kept(old(bytes)),
            r.wf(final(header), final(bytes)),
            r.spare() >= 1,
            final(header).wf(),
            final(header).same_outside(old(header), 0, 3),
    ))]
    pub(crate) fn format<M: Memory>(
        bytes: &mut Bytes<M>,
        header: &mut Header,
        contents: Contents,
    ) -> Self {
        header.set(bytes, field::MINTED, 1);
        let backed = bytes.len() / PAGE;
        let clean = match contents {
            Contents::Zeros => 1,
            Contents::Unknown => backed,
        };
        #[cfg(verus_keep_ghost_body)]
        proof_with! {
            list: Ghost(Seq::empty()),
            free: Tracked(Map::tracked_empty()),
            fresh: Tracked(fresh)
        }
        Self {
            minted: 1,
            backed,
            free_head: 0,
            free_count: 0,
            clean,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            list: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            free: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            fresh: erased!(Tracked),
        }
    }

    /// Makes sure `count` pages can be taken without growing the memory, growing it now if it
    /// must.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] when the memory cannot grow, [`Error::AddressSpaceExhausted`] when
    /// the pages would pass the ids; nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(header, old(bytes)),
            count <= MAX_PAGES,
        ensures
            final(self).wf(header, final(bytes)),
            final(bytes).id() == old(bytes).id(),
            r is Ok ==> final(self).spare() >= count,
            old(self).spare() >= count ==> r is Ok,
            final(self).spare() >= old(self).spare(),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proofs read the header")
    )]
    pub(crate) fn ensure<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &Header,
        count: u64,
    ) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_list_bound(self.list@);
        }
        let spare = self.free_count + (self.backed - u64::from(self.minted));
        if spare >= count {
            return Ok(());
        }
        let short = count - spare;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(short <= MAX_PAGES);
        }
        #[expect(
            clippy::manual_div_ceil,
            reason = "Verus has no specification of `div_ceil`"
        )]
        let grow = (short + (PER_MEMORY_PAGE - 1)) / PER_MEMORY_PAGE;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(grow * 16 >= short) by (nonlinear_arith)
                requires grow == (short + 15) / 16;
        }
        if grow > (MAX_PAGES - self.backed) / PER_MEMORY_PAGE {
            return Err(Error::AddressSpaceExhausted);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(more)))]
        let grown = bytes.grow(grow);
        match grown {
            Ok(()) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let tracked old = take(self.fresh.borrow_mut());
                    let ghost f0 = old.bytes();
                    *self.fresh.borrow_mut() = old.join(more);
                    assert forall|k: int| 0 <= k < self.fresh@.bytes().len() && self.clean * PAGE <= self.fresh@.start() + k
                        implies #[trigger] self.fresh@.bytes()[k] == 0 by {
                        if k >= f0.len() {
                            assert(self.fresh@.bytes()[k] == more.bytes()[k - f0.len()]);
                        } else {
                            assert(self.fresh@.bytes()[k] == f0[k]);
                        }
                    }
                }
                self.backed += grow * PER_MEMORY_PAGE;
                Ok(())
            }
            Err(failed) => Err(Error::OutOfMemory(failed)),
        }
    }

    /// Takes a page: a free one if any is, else a fresh one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> page: Tracked<Span>
        requires
            old(self).wf(old(header), old(bytes)),
            old(self).spare() >= 1,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header), final(bytes)),
            final(header).wf(),
            final(self).spare() == old(self).spare() - 1,
            final(header).same_outside(old(header), 0, 3),
            r.id() != 0,
            r.id() <= MAX_PAGES,
            page@.id() == old(header).id(),
            page@.start() == r.id() * PAGE,
            page@.bytes().len() == PAGE,
            old(self).blank_next() ==> page@.bytes() == Seq::new(PAGE as nat, |_i: int| 0u8),
    ))]
    pub(crate) fn take<M: Memory>(&mut self, bytes: &mut Bytes<M>, header: &mut Header) -> PageId {
        if self.free_head != 0 {
            let page = PageId(self.free_head);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost list = self.list@;
                assert(list[0] == page.0);
                let tracked span = self.free.borrow_mut().tracked_remove(page.0);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&span));
            let next = bytes.read_u32(page.offset());
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(span.at(page.0 * PAGE, 4) =~= span.bytes().take(4));
                self.list@ = list.drop_first();
                assert forall|k: u32| #[trigger] self.free@.contains_key(k) <==> self.list@.contains(k) by {
                    if self.list@.contains(k) {
                        let j = choose|j: int| 0 <= j < self.list@.len() && self.list@[j] == k;
                        assert(list[j + 1] == k);
                    }
                    if list.contains(k) && k != page.0 {
                        let j = choose|j: int| 0 <= j < list.len() && list[j] == k;
                        assert(j != 0);
                        assert(self.list@[j - 1] == k);
                    }
                }
                assert forall|i: int| 0 <= i < self.list@.len() implies {
                    let p = #[trigger] self.list@[i];
                    &&& p != 0
                    &&& self.free@[p].id() == header.id()
                    &&& self.free@[p].start() == p * PAGE
                    &&& self.free@[p].bytes().len() == PAGE
                    &&& link(self.free@[p]) == next_of(self.list@, i)
                } by {
                    assert(list[i + 1] == self.list@[i]);
                    assert(self.list@[i] != page.0);
                }
            }
            self.free_head = next;
            self.free_count -= 1;
            header.set(bytes, field::FREE_HEAD, u64::from(next));
            header.set(bytes, field::FREE_COUNT, self.free_count);
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            page
        } else {
            let page = PageId(self.minted);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost f0 = self.fresh@;
                let tracked rest = take(self.fresh.borrow_mut());
                let tracked (span, rest) = rest.split(PAGE as nat);
                *self.fresh.borrow_mut() = rest;
                assert forall|k: int| 0 <= k < rest.bytes().len() && self.clean * PAGE <= rest.start() + k
                    implies #[trigger] rest.bytes()[k] == 0 by {
                    assert(rest.bytes()[k] == f0.bytes()[k + PAGE]);
                }
                if old(self).blank_next() {
                    assert forall|k: int| 0 <= k < PAGE implies #[trigger] span.bytes()[k] == 0u8 by {
                        assert(span.bytes()[k] == f0.bytes()[k]);
                    }
                    assert(span.bytes() =~= Seq::new(PAGE as nat, |_i: int| 0u8));
                }
            }
            self.minted += 1;
            header.set(bytes, field::MINTED, u64::from(self.minted));
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            page
        }
    }

    /// Takes a page that holds zeros: a fresh one known to, else one zeroed now.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> page: Tracked<Span>
        requires
            old(self).wf(old(header), old(bytes)),
            old(self).spare() >= 1,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header), final(bytes)),
            final(header).wf(),
            final(self).spare() == old(self).spare() - 1,
            final(header).same_outside(old(header), 0, 3),
            r.id() != 0,
            r.id() <= MAX_PAGES,
            page@.id() == old(header).id(),
            page@.start() == r.id() * PAGE,
            page@.bytes() == Seq::new(PAGE as nat, |_i: int| 0u8),
    ))]
    pub(crate) fn take_zeroed<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
    ) -> PageId {
        let blank = self.free_head == 0 && self.clean <= u64::from(self.minted);
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(taken)))]
        let page = self.take(bytes, header);
        if blank {
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(taken));
            page
        } else {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost t0 = taken.bytes();
                let tracked mut span = taken;
                let ghost before = *bytes;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut span));
            bytes.write(page.offset(), &[0; PAGE_LEN]);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_keeps(header, header, &before, bytes);
                lemma_written_inside(t0, 0, Seq::new(PAGE as nat, |_i: int| 0u8));
                assert(span.bytes() =~= Seq::new(PAGE as nat, |_i: int| 0u8));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            page
        }
    }

    /// Frees `page`, given its token.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<Span>
        requires
            old(self).wf(old(header), old(bytes)),
            span.id() == old(header).id(),
            span.start() == page.id() * PAGE,
            span.bytes().len() == PAGE,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header), final(bytes)),
            final(header).wf(),
            final(self).spare() == old(self).spare() + 1,
            final(header).same_outside(old(header), 0, 3),
    ))]
    pub(crate) fn give<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        page: PageId,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut span = span;
            let ghost list = self.list@;
            header.apart(&mut span);
            assert(page.0 != 0);
            if list.contains(page.0) {
                let j = choose|j: int| 0 <= j < list.len() && list[j] == page.0;
                assert(self.free@.contains_key(page.0));
                span.disjoint(self.free.borrow().tracked_borrow(page.0));
            }
            lemma_list_bound(list);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = span.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut span));
        bytes.write_u32(page.offset(), self.free_head);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_u32();
            let data = u32_bytes(self.free_head);
            assert(data.len() == 4);
            lemma_written_inside(before, 0, data);
            assert(span.bytes().take(4) =~= span.bytes().subrange(0, 4));
            assert(link(span) == self.free_head);
            self.free.borrow_mut().tracked_insert(page.0, span);
            self.list@ = seq![page.0] + list;
            assert forall|k: u32| #[trigger] self.free@.contains_key(k) <==> self.list@.contains(k) by {
                if list.contains(k) {
                    let j = choose|j: int| 0 <= j < list.len() && list[j] == k;
                    assert(self.list@[j + 1] == k);
                }
                if k == page.0 {
                    assert(self.list@[0] == k);
                }
                if self.list@.contains(k) && k != page.0 {
                    let j = choose|j: int| 0 <= j < self.list@.len() && self.list@[j] == k;
                    assert(list[j - 1] == k);
                }
            }
            assert forall|i: int| 0 <= i < self.list@.len() implies {
                let p = #[trigger] self.list@[i];
                &&& p != 0
                &&& self.free@[p].id() == header.id()
                &&& self.free@[p].start() == p * PAGE
                &&& self.free@[p].bytes().len() == PAGE
                &&& link(self.free@[p]) == next_of(self.list@, i)
            } by {
                if i > 0 {
                    assert(self.list@[i] == list[i - 1]);
                    assert(self.list@[i] != page.0);
                }
            }
            assert(self.list@.no_duplicates()) by {
                assert forall|a: int, b: int| 0 <= a < b < self.list@.len() implies self.list@[a] != self.list@[b] by {
                    if a == 0 {
                        assert(list.contains(self.list@[b]) ==> list[b - 1] == self.list@[b]);
                        assert(list[b - 1] == self.list@[b]);
                    } else {
                        assert(list[a - 1] == self.list@[a]);
                        assert(list[b - 1] == self.list@[b]);
                    }
                }
            }
        }
        self.free_head = page.0;
        self.free_count += 1;
        header.set(bytes, field::FREE_HEAD, u64::from(page.0));
        header.set(bytes, field::FREE_COUNT, self.free_count);
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PageId {
    /// The page numbered `page`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.id() == page,
    ))]
    pub(crate) const fn new(page: u32) -> Self {
        Self(page)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pages {
    /// The allocator of a store being reopened, given what the store saved of it: its fields
    /// are read back from the header and the memory's size.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<Pages>
        requires
            saved.wf(header, bytes),
        ensures
            r.wf(header, bytes),
            r.spare() == saved.spare(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "the header holds these as u64; proved below u32::MAX"
    )]
    pub(crate) fn reopen<M: Memory>(bytes: &Bytes<M>, header: &Header) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked Pages { list: Ghost(list), free: Tracked(free), fresh: Tracked(fresh), .. } = saved;
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {list: Ghost(list), free: Tracked(free), fresh: Tracked(fresh)}
        Self {
            minted: header.get(bytes, field::MINTED) as u32,
            backed: bytes.len() / PAGE,
            free_head: header.get(bytes, field::FREE_HEAD) as u32,
            free_count: header.get(bytes, field::FREE_COUNT),
            clean: bytes.len() / PAGE,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            list: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            free: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            fresh: erased!(Tracked),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pages {
    /// The allocator of a memory opened with nothing saved, read from the header and the free
    /// list, taking from `claims` the token of every free page and of the pages not yet minted.
    /// `None` when the fields contradict the memory's size, or the list names a page twice, the
    /// header, a page past those minted, or does not end where its length says.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(list): Ghost<Seq<u32>>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(pages) ==> pages.inner_wf(header, bytes.backed()),
            r matches Some(pages) ==> forall|u: int| 0 <= u < old(claims).len() / 16 && #[trigger] final(claims).taken(u)
                ==> old(claims).taken(u) || pages.holds_unit(u),
            left(header, bytes.contents(), *old(claims), list) ==> (r matches Some(pages) && pages.free_list() == list),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "the header holds these as u64; checked below u32::MAX"
    )]
    pub(crate) fn check<M: Memory>(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
    ) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof! {
            bytes.lemma_contents();
        }
        let len = bytes.len();
        let backed = len / PAGE;
        let minted = header.get(bytes, field::MINTED);
        let free_head = header.get(bytes, field::FREE_HEAD);
        let free_count = header.get(bytes, field::FREE_COUNT);
        if minted == 0 || minted > backed || backed > MAX_PAGES || free_head > MAX_PAGES {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(len == backed * PAGE) by (nonlinear_arith)
                requires len % 65536 == 0, backed == len / 4096;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *claims;
            if left(header, bytes.contents(), *claims, list) && backed > minted {
                lemma_fresh_fits(*claims, minted as nat, backed as nat);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(fresh)))]
        let claimed = claims.claim(minted * PAGE, (backed - minted) * PAGE);
        if !claimed {
            return None;
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {list: Ghost(Seq::empty()), free: Tracked(Map::tracked_empty()), fresh: Tracked(fresh)}
        let mut pages = Self {
            minted: minted as u32,
            backed,
            free_head: free_head as u32,
            free_count,
            clean: backed,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            list: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            free: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            fresh: erased!(Tracked),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if left(header, bytes.contents(), start, list) {
                lemma_still_spared(start, *claims, list, minted as nat);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(list)))]
        let listed = pages.check_list(bytes, header, claims);
        if listed {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u)
                    implies start.taken(u) || pages.holds_unit(u) by {
                    lemma_page_of(u, minted as nat);
                }
                assert forall|k: int| 0 <= k < pages.fresh@.bytes().len() && pages.clean * PAGE <= pages.fresh@.start() + k
                    implies #[trigger] pages.fresh@.bytes()[k] == 0 by {
                    assert(pages.fresh@.start() + k < backed * PAGE);
                }
            }
            Some(pages)
        } else {
            None
        }
    }

    /// Reads the free list into the allocator, which holds none of it yet, taking each page's
    /// token from `claims`; false when it names a page twice, the header, a page held elsewhere,
    /// or does not end where its length says.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(model): Ghost<Seq<u32>>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
            old(self).list@ == Seq::<u32>::empty(),
            old(self).free@ == Map::<u32, Span>::empty(),
            old(self).free_head <= MAX_PAGES,
        ensures
            final(claims).grew(old(claims)),
            final(self).minted == old(self).minted,
            final(self).backed == old(self).backed,
            final(self).free_head == old(self).free_head,
            final(self).free_count == old(self).free_count,
            final(self).fresh == old(self).fresh,
            final(self).clean == old(self).clean,
            r ==> forall|u: int| 0 <= u < old(claims).len() / 16 && #[trigger] final(claims).taken(u)
                ==> old(claims).taken(u) || final(self).list@.contains((u / 256) as u32),
            old(self).walks(model, bytes, *old(claims)) ==> r && final(self).list@ == model,
            r ==> {
                let l = final(self).list@;
                &&& l.len() == final(self).free_count
                &&& l.no_duplicates()
                &&& final(self).free_head == (if l.len() > 0 { l[0] } else { 0 })
                &&& forall|k: u32| #[trigger] final(self).free@.contains_key(k) <==> l.contains(k)
                &&& forall|j: int| 0 <= j < l.len() ==> {
                    let p = #[trigger] l[j];
                    &&& p != 0
                    &&& final(self).free@[p].id() == header.id()
                    &&& final(self).free@[p].start() == p * PAGE
                    &&& final(self).free@[p].bytes().len() == PAGE
                    &&& link(final(self).free@[p]) == next_of(l, j)
                }
            },
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proofs read the header")
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that a free list left whole is taken back as it was"
    )]
    fn check_list<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
    ) -> bool {
        let (free_head, free_count) = (u64::from(self.free_head), self.free_count);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mut list: Seq<u32> = Seq::empty();
            let tracked mut free: Map<u32, Span> = Map::tracked_empty();
            tracked_swap(self.free.borrow_mut(), &mut free);
        }
        let mut next = free_head;
        let mut i: u64 = 0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ok = self.walks(model, bytes, *claims);
            let ghost start = *claims;
        }
        // Bound: capped: the free pages, fewer than the pages made, as `open` checks.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                self.minted == old(self).minted,
                self.backed == old(self).backed,
                self.free_head == old(self).free_head,
                self.free_count == old(self).free_count,
                self.fresh == old(self).fresh,
                free_head == self.free_head,
                free_count == self.free_count,
                i <= free_count,
                next <= MAX_PAGES,
                list.len() == i,
                i == 0 ==> next == free_head,
                i > 0 ==> list[0] == free_head,
                i > 0 ==> link(free[list[i - 1]]) == next,
                walked(list, free, *claims, header.id()),
                start == *old(claims),
                ok == old(self).walks(model, bytes, start),
                forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u)
                    ==> start.taken(u) || list.contains((u / 256) as u32),
                ok ==> list == model.take(i as int),
                ok ==> next == (if i < model.len() { model[i as int] } else { 0 }),
                ok ==> forall|j: int, u: int| #![trigger claims.taken(u), model[j]]
                    i <= j < model.len() && 0 <= u < start.len() / 16 && u / 256 == model[j] ==> !claims.taken(u),
            decreases free_count - i,
        ))]
        while i < free_count {
            if next == 0 {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *claims;
                if ok {
                    let p = model[i as int];
                    assert(0 < p < self.minted);
                    assert((next * PAGE) % 16 == 0 && (next * PAGE + PAGE) / 16 == next * 256 + 256
                        && (next * PAGE) / 16 == next * 256 && next * PAGE + PAGE <= self.minted * PAGE) by (nonlinear_arith)
                        requires next == p, p < self.minted;
                    assert forall|u: int| (next * PAGE) / 16 <= u < (next * PAGE + PAGE) / 16 implies !#[trigger] claims.taken(u) by {
                        assert(u / 256 == next) by (nonlinear_arith) requires next * 256 <= u < next * 256 + 256;
                        assert(u < start.len() / 16) by (nonlinear_arith)
                            requires u < next * 256 + 256, next * 4096 + 4096 <= self.minted * 4096,
                                self.minted * 4096 <= start.len();
                        assert(u / 256 == model[i as int]);
                    }
                    assert(claims.fits((next * PAGE) as int, PAGE as int));
                }
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let claimed = claims.claim(next * PAGE, PAGE);
            if !claimed {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                bytes.lemma_holds(&span, (next * PAGE) as int, 4);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&span));
            let after = bytes.read_u32(next * PAGE);
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = next as u32;
                assert(span.at(next * PAGE, 4) =~= span.bytes().take(4));
                assert((next * PAGE) / 16 == p * 256 && p * 256 < before.len() / 16) by (nonlinear_arith)
                    requires p == next, p * 4096 + 4096 <= before.len();
                assert(claims.taken(p * 256) && !before.taken(p * 256));
                lemma_walk(list, free, before, *claims, header.id(), p, span);
                assert forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u)
                    implies start.taken(u) || list.push(p).contains((u / 256) as u32) by {
                    if !before.taken(u) {
                        assert(u / 256 == next) by (nonlinear_arith)
                            requires next * 256 <= u < (next * 4096 + 4096) / 16, (next * 4096 + 4096) / 16 == next * 256 + 256;
                        assert(list.push(p)[list.len() as int] == p);
                    } else if !start.taken(u) {
                        let j = choose|j: int| 0 <= j < list.len() && list[j] == (u / 256) as u32;
                        assert(list.push(p)[j] == list[j]);
                    }
                }
                if ok {
                    assert(model.take(i + 1) == model.take(i as int).push(p));
                    assert(after == next_of(model, i as int));
                    assert forall|j: int, u: int| #![trigger claims.taken(u), model[j]]
                        i + 1 <= j < model.len() && 0 <= u < start.len() / 16 && u / 256 == model[j]
                        implies !claims.taken(u) by {
                        assert(model[j] != model[i as int]);
                        assert(!before.taken(u));
                    }
                }
                list = list.push(p);
                free.tracked_insert(p, span);
            }
            next = u64::from(after);
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                assert(model.take(model.len() as int) =~= model);
            }
            self.list = Ghost(list);
            tracked_swap(self.free.borrow_mut(), &mut free);
            if next == 0 {
                assert forall|j: int| 0 <= j < list.len() implies #[trigger] list[j] != 0
                    && link(self.free@[list[j]]) == next_of(list, j) by {
                }
            }
        }
        next == 0
    }
}

#[cfg(test)]
impl Pages {
    /// Pages minted.
    pub(crate) const fn minted(&self) -> u32 {
        self.minted
    }
}
