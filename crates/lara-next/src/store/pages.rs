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
//! Checked by Verus (`just verus-next`). `Pages::wf`: the pages the free list holds are
//! distinct, the allocator holds each one's token, and each one's first bytes name the next; the
//! allocator holds the token of every page not yet minted that the memory holds; the header holds
//! the list and the minted count. Proved: [`Pages::take`] keeps it, returns the token of a page
//! that is neither the header nor one held elsewhere, and uses one page of what
//! [`Pages::ensure`] made sure of; [`Pages::give`] keeps it for any page whose token it is given.
//! That a page given back is not on the free list already, or the header, needs no check: a
//! token for it could not be held beside the allocator's.

use super::bytes::{Bytes, MEMORY_PAGE};
use super::header::{Header, PAGE, field};
use crate::error::Error;
#[cfg(verus_keep_ghost)]
use crate::le::{lemma_u32, u32_bytes, u32_of};
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::span::{Span, lemma_written_inside, take};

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

/// The page allocator.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Pages {
    /// Pages minted, the header's included.
    minted: u32,
    /// Pages the memory holds.
    backed: u64,
    /// The first free page, or 0.
    free_head: u32,
    /// How many pages are free.
    free_count: u64,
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
}

/// The page that follows the `i`-th of free list `list`, or 0 after the last.
pub(crate) open spec fn next_of(list: Seq<u32>, i: int) -> u32 {
    if i + 1 < list.len() { list[i + 1] } else { 0 }
}

/// The page a free page's first bytes name.
pub(crate) open spec fn link(span: Span) -> u32 {
    u32_of(span.bytes().take(4))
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
    pub(crate) open spec fn wf<M>(&self, header: &Header, bytes: &Bytes<M>) -> bool {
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

    /// The allocator stays well formed under a header whose page fields are the same, over a
    /// memory written outside its pages.
    pub(crate) proof fn lemma_keeps<M>(&self, a: &Header, b: &Header, x: &Bytes<M>, y: &Bytes<M>)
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
    pub(crate) proof fn lemma_backed<M>(&self, header: &Header, bytes: &Bytes<M>)
        requires
            self.wf(header, bytes),
        ensures
            bytes.backed() <= MAX_PAGES * PAGE,
    {
    }

    /// Pages that can be taken without growing the memory.
    pub(crate) closed spec fn spare(&self) -> nat {
        (self.free_count + (self.backed - self.minted)) as nat
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pages {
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
        ensures
            final(bytes).kept(old(bytes)),
            r.wf(final(header), final(bytes)),
            r.spare() >= 1,
            final(header).wf(),
            final(header).same_outside(old(header), 0, 3),
    ))]
    pub(crate) fn format<M: Memory>(bytes: &mut Bytes<M>, header: &mut Header) -> Self {
        header.set(bytes, field::MINTED, 1);
        let backed = bytes.len() / PAGE;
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
                    *self.fresh.borrow_mut() = old.join(more);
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
                let tracked rest = take(self.fresh.borrow_mut());
                let tracked (span, rest) = rest.split(PAGE as nat);
                *self.fresh.borrow_mut() = rest;
            }
            self.minted += 1;
            header.set(bytes, field::MINTED, u64::from(self.minted));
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
            r == saved,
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
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            list: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            free: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            fresh: erased!(Tracked),
        }
    }
}

#[cfg(test)]
impl Pages {
    /// Pages minted.
    pub(crate) const fn minted(&self) -> u32 {
        self.minted
    }
}
