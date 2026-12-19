//! Giving a page back whole: what the slabs do when the counts show every extent of a page
//! free.
//!
//! An extent freed is counted on its page ([`Slabs::count`]); when the count reaches what the
//! page holds, the page's extents leave the class's free list, wherever on it they are, and the
//! page goes back to [`Pages`] ([`Slabs::release`]). The counts live in memory, so a store
//! opened again counts its lists a little with each free (`walk.rs`). A class whose counts are
//! lost later, when a page cannot count more, is counted again from nothing once enough extents
//! were freed to it ([`Slabs::owe`]).

use super::super::bytes::Bytes;
#[cfg(verus_keep_ghost)]
use super::super::header::{FIELDS, field};
use super::super::header::{Header, PAGE};
use super::super::pages::{PageId, Pages};
#[cfg(verus_keep_ghost)]
use super::super::span::Span;
use super::counts::{Added, Mark};
#[cfg(verus_keep_ghost)]
use super::counts::{page_of, tracked};
#[cfg(verus_keep_ghost)]
use super::fronts::front_of;
#[cfg(verus_keep_ghost)]
use super::tally::{
    all, index_of, lemma_slot_at, lemma_slot_index, lemma_tally_given, lemma_tally_gone,
    lemma_tally_less, lemma_tally_same, lemma_tally_uncounted, lemma_tally_whole, per_of, slot,
    slot_at, tallied, with,
};
use super::{Class, Slabs};
#[cfg(verus_keep_ghost)]
use super::{SLAB_CLASSES, lemma_page_divides, lemma_sizes_rise, marking, next_of, size_of};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// `header` is `before` but for the pages' fields and class `c`'s first free extent and page.
pub(crate) open spec fn swept_but(header: &Header, before: &Header, c: int) -> bool {
    &&& header.wf()
    &&& header.id() == before.id()
    &&& header.named() == before.named()
    &&& forall|f: int| 3 <= f < FIELDS && f != field::SLAB_HEADS + c && f != field::SLAB_PAGES + c
        ==> #[trigger] header.value(f) == before.value(f)
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// Gives `pages` the page at `at` of `class`, a class with front bytes, given the token of
    /// the rest of the page, its extents: takes the page out of the class's list for its front.
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(50))]
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(extents): Tracked<Span>
        requires
            old(self).laid(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
            old(self).fronts.holds(class.id(), at),
            old(self).walk_wf(),
            extents.id() == old(header).id(),
            extents.start() == at + front_of(class.id()),
            extents.bytes().len() + front_of(class.id()) == PAGE,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).laid(final(header)),
            final(pages).wf(final(header), final(bytes)),
            swept_but(final(header), old(header), class.id()),
            final(pages).spare() >= old(pages).spare(),
            forall|p: u64| #[trigger] final(self).fronts.holds(class.id(), p)
                == (old(self).fronts.holds(class.id(), p) && p != at),
            forall|k: int, q: u64| k != class.id() ==> #[trigger] final(self).fronts.holds(k, q) == old(self).fronts.holds(k, q),
            final(self).lists@ == old(self).lists@,
            final(self).seen == old(self).seen,
            final(self).counts == old(self).counts,
            final(self).walks == old(self).walks,
            final(self).done == old(self).done,
            final(self).walk_wf(),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    pub(super) fn give_fronted<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
        at: u64,
    ) {
        let c = usize::from(class.0);
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
        }
        if self.marks[c].is_at(at) {
            self.marks[c] = Mark::At(self.fronts.after(bytes, header, class, at));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            self.lemma_recounted(old(self), old(header));
            assert(self.marks[class.id()] != Mark::At(at));
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies marking(self.fronts, k, #[trigger] self.marks[k]) by {
                assert(marking(old(self).fronts, k, old(self).marks[k]));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(edge)))]
        let _after = self.fronts.unlink(bytes, header, class, at);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.fronts.lemma_others_hold(&was.fronts, class.id());
            pages.lemma_keeps(old(header), header, old(bytes), bytes);
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(old(header), k) by {
                assert(was.class_wf(old(header), k));
            }
            self.lemma_classes(old(header), header);
            let tracked page = edge.join(extents);
            let ghost mid = *header;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(page));
        self.give_page(bytes, header, pages, at);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|f: int| 3 <= f < FIELDS && f != field::SLAB_HEADS + class.id() && f != field::SLAB_PAGES + class.id()
                implies #[trigger] header.value(f) == old(header).value(f) by {
                assert(header.value(f) == mid.value(f));
            }
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies marking(self.fronts, k, #[trigger] self.marks[k]) by {
                assert(marking(was.fronts, k, was.marks[k]));
            }
            assert(self.counted() =~= old(self).counted());
        }
    }

    /// Gives `pages` the page at `at`, given its token.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(page): Tracked<Span>
        requires
            old(self).laid(old(header)),
            old(pages).wf(old(header), old(bytes)),
            page.id() == old(header).id(),
            page.start() == at,
            page.bytes().len() == PAGE,
            at % PAGE == 0,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).laid(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).same_outside(old(header), 0, 3),
            final(pages).spare() >= old(pages).spare(),
            final(self).tally_as(old(self)),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the slabs' tokens are ghost: only the proofs read them"
        )
    )]
    pub(super) fn give_page<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        at: u64,
    ) {
        #[cfg(verus_keep_ghost)]
        proof! {
            bytes.within(&page);
            pages.lemma_backed(header, bytes);
        }
        let id = PageId::at(at);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(page));
        pages.give(bytes, header, id);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_stays(old(header), header);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// Counts the extent of `class` at `offset`, just freed, on its page.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(was): Ghost<Seq<Seq<u64>>>
        requires
            old(self).laid(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
            old(self).counts.wf(),
            tallied(was, old(self).seen@, old(self).counts, old(self).fronts),
            was.len() == SLAB_CLASSES,
            with(old(self).counted(), was, class.id(), offset),
            old(self).walk_wf(),
            all(old(self).seen@, class.id()),
            slot(class.id(), offset),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).named() == old(header).named(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    pub(super) fn count<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
        offset: u64,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pushed = *self;
            let ghost c = class.id();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(was), Ghost(self.counted()));
        let added = self.note(class, offset);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_recounted(&pushed, header);
            lemma_page_divides(c);
        }
        if matches!(added, Added::Joined | Added::Began)
            && self
                .counts
                .whole(offset, class.0, class.per(), class.front())
        {
            self.release(bytes, header, pages, class, offset);
        }
    }

    /// Counts the extent of `class` at `offset`, which its list now holds, on its page, and
    /// answers what the count did: after `Full`, the class is no longer counted in full.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<Seq<Seq<u64>>>, Ghost(now): Ghost<Seq<Seq<u64>>>
        requires
            class.slab(),
            old(self).counts.wf(),
            tallied(was, old(self).seen@, old(self).counts, old(self).fronts),
            was.len() == SLAB_CLASSES,
            with(now, was, class.id(), offset),
            all(old(self).seen@, class.id()),
            slot(class.id(), offset),
        ensures
            final(self).counts.wf(),
            tallied(now, final(self).seen@, final(self).counts, final(self).fronts),
            final(self).same_but_counts(old(self)),
            r == Added::Joined || r == Added::Began ==> final(self).seen == old(self).seen,
            r != Added::Full ==> all(final(self).seen@, class.id()),
            r == Added::Full ==> !all(final(self).seen@, class.id()),
    ))]
    fn note(&mut self, class: Class, offset: u64) -> Added {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost c = class.id();
        }
        let added = self.counts.add(offset, class.0);
        match added {
            Added::Displaced(other) => self.uncount(other),
            Added::Full => self.uncount(class.0),
            Added::Joined | Added::Began | Added::Untracked => {}
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            match added {
                Added::Displaced(other) => {
                    if other < SLAB_CLASSES {
                        lemma_tally_less(was, before.seen@, before.counts, self.fronts, other as int);
                    }
                    lemma_tally_given(was, now, self.seen@, before.counts, self.counts, self.fronts, c, offset, added);
                }
                Added::Full => {
                    assert(self.counts.entry(page_of(offset)) == before.counts.entry(page_of(offset)));
                    lemma_tally_same(was, before.seen@, before.counts, self.counts, self.fronts);
                    lemma_tally_less(was, before.seen@, self.counts, self.fronts, c);
                    lemma_tally_uncounted(was, now, self.seen@, self.counts, self.fronts, c, offset);
                }
                Added::Untracked => {
                    lemma_tally_same(was, self.seen@, before.counts, self.counts, self.fronts);
                    lemma_tally_uncounted(was, now, self.seen@, self.counts, self.fronts, c, offset);
                }
                Added::Joined | Added::Began => {
                    lemma_tally_given(was, now, self.seen@, before.counts, self.counts, self.fronts, c, offset, added);
                }
            }
        }
        added
    }

    /// Gives `pages` the page holding `offset`, a page of `class` every extent of which is
    /// free: takes the extents out of the class's free list, and the page out of the class's
    /// list for its front bytes if it has any.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
            all(old(self).seen@, class.id()),
            tracked(offset),
            old(self).counts.class(page_of(offset)) == class.id(),
            old(self).counts.count(page_of(offset)) == per_of(class.id()),
            front_of(class.id()) != 0 ==> old(self).counts.fronted(page_of(offset)),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).named() == old(header).named(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            forall|f: int| field::DIRECTED <= f < FIELDS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves the extents within their page"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the extents taken out are the page's"
    )]
    #[cold]
    #[inline(never)]
    pub(super) fn release<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
        offset: u64,
    ) {
        let size = class.bytes();
        let front = PAGE % size;
        let per = PAGE / size;
        let base = offset - offset % PAGE;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *self;
            let ghost c = class.id();
            let ghost p = page_of(offset);
            lemma_page_divides(c);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(offset as int, PAGE as int);
            assert(base == p * PAGE) by (nonlinear_arith)
                requires
                    offset == PAGE as int * p + offset as int % PAGE as int,
                    base == offset - offset as int % PAGE as int,
            ;
            lemma_tally_whole(self.counted(), self.seen@, self.counts, self.fronts, c, p);
            assert(per_of(c) >= 1) by (nonlinear_arith)
                requires
                    0 < size_of(c) <= PAGE,
                    per_of(c) == PAGE as int / size_of(c) as int,
            ;
            lemma_slot_at(c, p, 0);
            pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
        }
        let mut at = base + front;
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(first)))]
        let _first = self.unlink_counted(bytes, header, class, at);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            pages.lemma_keeps(old(header), header, old(bytes), bytes);
            let tracked mut extents = first;
            assert forall|o: u64| #[trigger] self.counted()[c].contains(o) == (start.counted()[c].contains(o) && !(slot(c, o)
                && page_of(o) == p && index_of(c, o) < 1)) by {
                if slot(c, o) && page_of(o) == p {
                    lemma_slot_index(c, o);
                }
            }
        }
        let mut k: u64 = 1;
        at += size;
        // Bound: constant: the extents of one size a page holds.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= k <= per,
                per == per_of(c),
                size == size_of(c),
                front == front_of(c),
                c == class.id(),
                class.slab(),
                p == page_of(offset),
                0 <= p < 0x1_0000_0000,
                base == p * PAGE,
                at == slot_at(c, p, k as int),
                self.laid(header),
                pages.wf(header, bytes),
                bytes.kept(old(bytes)),
                bytes.serves(header.id()),
                header.same_but(old(header), field::SLAB_HEADS + c),
                self.seen == start.seen,
                self.counts == start.counts,
                self.fronts == start.fronts,
                self.walk_wf(),
                self.counted().len() == SLAB_CLASSES,
                forall|j: int| 0 <= j < SLAB_CLASSES && j != c ==> #[trigger] self.counted()[j] == start.counted()[j],
                forall|o: u64| #[trigger] self.counted()[c].contains(o) == (start.counted()[c].contains(o) && !(slot(c, o)
                    && page_of(o) == p && index_of(c, o) < k)),
                forall|j: int| 0 <= j < per_of(c) ==> start.counted()[c].contains(#[trigger] slot_at(c, p, j) as u64),
                extents.id() == header.id(),
                extents.start() == base + front,
                extents.bytes().len() == k * size,
            decreases per - k,
        ))]
        while k < per {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost head = *header;
                let ghost held = *bytes;
                let ghost before = *self;
                lemma_slot_at(c, p, k as int);
                assert(start.counted()[c].contains(at));
                lemma_slot_index(c, at);
                assert(self.counted()[c].contains(at));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
            let _next = self.unlink_counted(bytes, header, class, at);
            #[cfg(verus_keep_ghost)]
            proof! {
                pages.lemma_keeps(&head, header, &held, bytes);
                assert(extents.end() == at) by (nonlinear_arith)
                    requires
                        extents.end() == base + front + k * size,
                        at == p * PAGE + front + k * size,
                        base == p * PAGE,
                ;
                extents = extents.join(extent);
                assert((k + 1) * size == k * size + size) by (nonlinear_arith);
                assert forall|o: u64| #[trigger] self.counted()[c].contains(o) == (start.counted()[c].contains(o) && !(slot(c, o)
                    && page_of(o) == p && index_of(c, o) < k + 1)) by {
                    assert(self.counted()[c].contains(o) == (before.counted()[c].contains(o) && o != at));
                    if slot(c, o) && page_of(o) == p {
                        lemma_slot_index(c, o);
                    }
                }
            }
            k += 1;
            at += size;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost emptied = *self;
        }
        self.counts.clear(offset);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_recounted(&emptied, header);
            let ghost mid = *header;
            assert(k * size + front == PAGE) by (nonlinear_arith)
                requires
                    k == PAGE / size,
                    front == PAGE % size,
                    size > 0,
            ;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(p, PAGE as int);
            assert forall|o: u64| #[trigger] self.counted()[c].contains(o) == (start.counted()[c].contains(o) && !(slot(c, o)
                && page_of(o) == p)) by {
                if slot(c, o) && page_of(o) == p {
                    lemma_slot_index(c, o);
                }
            }
        }
        if front == 0 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extents));
            self.give_page(bytes, header, pages, base);
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extents));
            self.give_fronted(bytes, header, pages, class, base);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.counted() =~= emptied.counted());
            lemma_tally_gone(
                start.counted(), self.counted(), self.seen@, start.counts, self.counts, start.fronts, self.fronts, c, p,
            );
            assert forall|f: int| field::NODES <= f < field::SLAB_HEADS implies #[trigger] header.value(f) == old(header).value(f) by {
                assert(mid.value(f) == old(header).value(f));
            }
            assert forall|f: int| field::DIRECTED <= f < FIELDS implies #[trigger] header.value(f) == old(header).value(f) by {
                assert(mid.value(f) == old(header).value(f));
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Slabs {
    /// Class `c`'s first free extent is the first of its list.
    pub(super) proof fn lemma_first(&self, header: &Header, c: int)
        requires
            self.laid(header),
            0 <= c < SLAB_CLASSES,
        ensures
            self.heads[c] == (if self.lists@[c].len() > 0 { self.lists@[c][0] } else { 0 }),
            self.lists@[c].len() > 0 ==> self.lists@[c][0] != 0,
    {
        assert(self.class_wf(header, c));
        if self.lists@[c].len() > 0 {
            assert(self.entry_wf(header.id(), c, self.lists@[c], 0));
        }
    }

    /// Entry `i` of class `c`'s list is a free extent, and the list up to it is the list
    /// before it with the entry, which was not there, put on.
    pub(super) proof fn lemma_walked(&self, header: &Header, c: int, i: int)
        requires
            self.laid(header),
            0 <= c < SLAB_CLASSES,
            0 <= i < self.lists@[c].len(),
        ensures
            self.entry_wf(header.id(), c, self.lists@[c], i),
            with(
                self.lists@.update(c, self.lists@[c].take(i + 1)),
                self.lists@.update(c, self.lists@[c].take(i)),
                c,
                self.lists@[c][i],
            ),
            i + 1 < self.lists@[c].len() ==> self.lists@[c][i + 1] != 0,
    {
        let list = self.lists@[c];
        assert(self.class_wf(header, c));
        assert(self.entry_wf(header.id(), c, list, i));
        if i + 1 < list.len() {
            assert(self.entry_wf(header.id(), c, list, i + 1));
        }
        let (a, b) = (list.take(i), list.take(i + 1));
        assert(b =~= a.push(list[i]));
        assert forall|o: u64| #[trigger] b.contains(o) == (a.contains(o) || o == list[i]) by {
            if a.contains(o) {
                let j = choose|j: int| 0 <= j < a.len() && a[j] == o;
                assert(b[j] == o);
            }
            assert(b[i] == list[i]);
        }
        if a.contains(list[i]) {
            let j = choose|j: int| 0 <= j < a.len() && a[j] == list[i];
            assert(list[j] == list[i]);
        }
    }
}

} // verus!
