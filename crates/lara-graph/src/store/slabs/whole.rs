//! Giving a page back whole: what the slabs do when the counts show every extent of a page
//! free.
//!
//! An extent freed is counted on its page ([`Slabs::count`]); when the count reaches what the
//! page holds, the page's extents leave the class's free list, wherever on it they are, and the
//! page goes back to [`Pages`] ([`Slabs::release`]). The counts live in memory, so a store
//! opened again counts every class in full as it opens ([`Slabs::settle`]), and the pages found
//! whole then go back too. A class whose counts are lost later, when a page cannot count more,
//! is counted in full again once enough extents were freed to it ([`Slabs::owe`]).

use super::super::bytes::Bytes;
#[cfg(verus_keep_ghost)]
use super::super::header::{FIELDS, field};
use super::super::header::{Header, PAGE};
use super::super::pages::{PageId, Pages};
#[cfg(verus_keep_ghost)]
use super::super::span::Span;
use super::counts::{Added, Fronting, Seen};
#[cfg(verus_keep_ghost)]
use super::counts::{page_of, tracked};
#[cfg(verus_keep_ghost)]
use super::fronts::front_of;
#[cfg(verus_keep_ghost)]
use super::tally::{
    all, index_of, lemma_slot_at, lemma_slot_index, lemma_tally_adopted, lemma_tally_fronted,
    lemma_tally_given, lemma_tally_gone, lemma_tally_less, lemma_tally_relisted, lemma_tally_same,
    lemma_tally_uncounted, lemma_tally_whole, per_of, slot, slot_at, tallied, with,
};
use super::{ADOPT_AFTER, Class, SLAB_CLASSES, Slabs};
#[cfg(verus_keep_ghost)]
use super::{lemma_page_divides, lemma_sizes_rise, next_of, size_of};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// `header` is `before` but for the pages' fields and class `c`'s first free extent and page.
pub(crate) open spec fn swept_but(header: &Header, before: &Header, c: int) -> bool {
    &&& header.wf()
    &&& header.id() == before.id()
    &&& header.area() == before.area()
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
    ))]
    pub(super) fn give_fronted<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
        at: u64,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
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
            with(old(self).lists@, was, class.id(), offset),
            all(old(self).seen@, class.id()),
            slot(class.id(), offset),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).area() == old(header).area(),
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
        proof_with!(Ghost(was), Ghost(self.lists@));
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

    /// Notes an extent freed to `class` that the counts do not count, and counts the class in
    /// full once enough of them were: see [`ADOPT_AFTER`].
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "Verus proves the index in bounds and the tally below its bound"
    )]
    pub(super) fn owe<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) {
        let c = usize::from(class.0);
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
        }
        match self.seen[c] {
            Seen::All => {}
            Seen::Some => {
                let owed = self.owed[c];
                if owed < ADOPT_AFTER {
                    self.owed[c] = owed + 1;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_recounted(old(self), header);
                    }
                } else {
                    self.owed[c] = 0;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_recounted(old(self), header);
                    }
                    self.adopt(bytes, header, pages, class);
                }
            }
        }
    }

    /// Counts every class in full that is not, as a store opened again must: done once, when it
    /// opens, so that no free later stops to count a whole class ([`Self::adopt`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            old(bytes).serves(old(header).id()),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            forall|f: int| field::ASIDE_ROOT <= f < FIELDS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "Verus proves the index in bounds and the class below its bound"
    )]
    pub(crate) fn settle<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
    ) {
        let mut c: u8 = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= SLAB_CLASSES,
                self.wf(header),
                pages.wf(header, bytes),
                bytes.kept(old(bytes)),
                bytes.serves(header.id()),
                header.wf(),
                header.id() == old(header).id(),
                header.area() == old(header).area(),
                forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] header.value(f) == old(header).value(f),
                forall|f: int| field::ASIDE_ROOT <= f < FIELDS ==> #[trigger] header.value(f) == old(header).value(f),
                pages.spare() >= old(pages).spare(),
            decreases SLAB_CLASSES - c,
        ))]
        while c < SLAB_CLASSES {
            if matches!(self.seen[usize::from(c)], Seen::Some) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost was = *self;
                }
                self.owed[usize::from(c)] = 0;
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_recounted(&was, header);
                }
                self.adopt(bytes, header, pages, Class(c));
            }
            c += 1;
        }
    }

    /// Counts `class`'s free list in full, from nothing: marks the class's pages with front
    /// bytes, counts every extent on the list, and gives `pages` the pages found whole.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            old(bytes).serves(old(header).id()),
            class.slab(),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            forall|f: int| field::ASIDE_ROOT <= f < FIELDS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    #[cold]
    #[inline(never)]
    fn adopt<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *self;
            let ghost c = class.id();
            let ghost none = self.lists@.update(c, Seq::<u64>::empty());
        }
        self.counts.wipe(class.0);
        self.seen[usize::from(class.0)] = Seen::All;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.seen@ == start.seen@.update(c, Seen::All));
            lemma_tally_adopted(start.lists@, start.seen@, start.counts, self.counts, self.fronts, c);
            self.lemma_recounted(&start, header);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(none));
        self.mark(bytes, header, class);
        let whole = self.recount(bytes, header, class);
        let size = class.bytes();
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                class.slab(),
                self.wf(header),
                pages.wf(header, bytes),
                bytes.kept(old(bytes)),
                header.wf(),
                header.id() == old(header).id(),
                header.area() == old(header).area(),
                forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] header.value(f) == old(header).value(f),
                forall|f: int| field::ASIDE_ROOT <= f < FIELDS ==> #[trigger] header.value(f) == old(header).value(f),
                pages.spare() >= old(pages).spare(),
                size == size_of(class.id()),
            decreases whole@.len() - j,
        ))]
        while j < whole.len() {
            let offset = whole[j];
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_page_divides(class.id());
            }
            if self.counts_it(class, offset)
                && self.counts.whole(offset, class.0, PAGE / size, PAGE % size)
            {
                self.release(bytes, header, pages, class, offset);
            }
            j += 1;
        }
    }

    /// Marks the pages on `class`'s list of pages with front bytes as on it.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(lists): Ghost<Seq<Seq<u64>>>
        requires
            old(self).laid(header),
            bytes.serves(header.id()),
            class.slab(),
            old(self).counts.wf(),
            tallied(lists, old(self).seen@, old(self).counts, old(self).fronts),
        ensures
            final(self).laid(header),
            final(self).counts.wf(),
            tallied(lists, final(self).seen@, final(self).counts, final(self).fronts),
            final(self).same_but_counts(old(self)),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn mark<M: Memory>(&mut self, bytes: &Bytes<M>, header: &Header, class: Class) {
        let fronted = self.fronts.walk(bytes, header, class);
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                class.slab(),
                self.counts.wf(),
                tallied(lists, self.seen@, self.counts, self.fronts),
                self.same_but_counts(old(self)),
                old(self).laid(header),
                forall|p: u64| fronted@.contains(p) ==> #[trigger] self.fronts.holds(class.id(), p),
            decreases fronted@.len() - i,
        ))]
        while i < fronted.len() {
            let page = fronted[i];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                assert(fronted@.contains(fronted@[i as int]));
                self.fronts.lemma_held(header, class.id(), page);
            }
            let fronting = self.counts.front(page, class.0);
            if let Fronting::Displaced(other) = fronting {
                self.uncount(other);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if let Fronting::Displaced(other) = fronting {
                    if other < SLAB_CLASSES {
                        lemma_tally_less(lists, before.seen@, before.counts, before.fronts, other as int);
                    }
                }
                lemma_tally_fronted(
                    lists, self.seen@, before.counts, self.counts, self.fronts, self.fronts, class.id(), page, fronting,
                );
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_recounted(old(self), header);
        }
    }

    /// Counts every extent on `class`'s free list, of which the counts count none, and answers
    /// the extents whose pages the counts then found whole. Stops, with the class not counted
    /// in full, if a page cannot count more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).laid(header),
            bytes.serves(header.id()),
            class.slab(),
            old(self).counts.wf(),
            tallied(
                old(self).lists@.update(class.id(), Seq::<u64>::empty()),
                old(self).seen@,
                old(self).counts,
                old(self).fronts,
            ),
        ensures
            final(self).wf(header),
            final(self).same_but_counts(old(self)),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs read the header")
    )]
    fn recount<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        class: Class,
    ) -> alloc::vec::Vec<u64> {
        let mut whole = alloc::vec::Vec::new();
        let size = class.bytes();
        let mut at = self.heads[usize::from(class.0)];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = class.id();
            let ghost list = self.lists@[c];
            let ghost mut i: int = 0;
            self.lemma_first(header, c);
            assert(list.take(0) =~= Seq::<u64>::empty());
            lemma_page_divides(c);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                class.slab(),
                c == class.id(),
                size == size_of(c),
                0 < size <= PAGE,
                old(self).laid(header),
                bytes.serves(header.id()),
                list == old(self).lists@[c],
                0 <= i <= list.len(),
                at == (if i < list.len() { list[i] } else { 0 }),
                i < list.len() ==> at != 0,
                self.counts.wf(),
                self.same_but_counts(old(self)),
                tallied(old(self).lists@.update(c, list.take(i)), self.seen@, self.counts, self.fronts),
            decreases list.len() - i,
        ))]
        while at != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost was = old(self).lists@.update(c, list.take(i));
                let ghost now = old(self).lists@.update(c, list.take(i + 1));
                old(self).lemma_walked(header, c, i);
                let tracked t = self.free.borrow().tracked_borrow((c, at));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(t));
            let next = bytes.read_u64(at);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_sizes_rise(c);
                assert(t.at(at as int, 8) =~= t.bytes().take(8));
                assert(next == next_of(list, i));
            }
            if self.counts_it(class, at) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(was), Ghost(now));
                let added = self.note(class, at);
                if matches!(added, Added::Full) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_tally_relisted(now, old(self).lists@, self.seen@, self.counts, self.fronts, c);
                        self.lemma_recounted(old(self), header);
                    }
                    return whole;
                }
                if matches!(added, Added::Joined | Added::Began)
                    && self.counts.whole(at, class.0, PAGE / size, PAGE % size)
                {
                    whole.push(at);
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_tally_uncounted(was, now, self.seen@, self.counts, self.fronts, c, at);
                }
            }
            at = next;
            #[cfg(verus_keep_ghost)]
            proof! {
                i = i + 1;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(list.take(i) =~= list);
            assert(old(self).lists@.update(c, list) =~= old(self).lists@);
            self.lemma_recounted(old(self), header);
        }
        whole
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
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            forall|f: int| field::ASIDE_ROOT <= f < FIELDS ==> #[trigger] final(header).value(f) == old(header).value(f),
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
    fn release<M: Memory>(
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
            lemma_tally_whole(self.lists@, self.seen@, self.counts, self.fronts, c, p);
            assert(per_of(c) >= 1) by (nonlinear_arith)
                requires
                    0 < size_of(c) <= PAGE,
                    per_of(c) == PAGE as int / size_of(c) as int,
            ;
            lemma_slot_at(c, p, 0);
            assert(self.listed(c, slot_at(c, p, 0) as u64));
            pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
        }
        let mut at = base + front;
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(first)))]
        let _first = self.unlink(bytes, header, class, at);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            pages.lemma_keeps(old(header), header, old(bytes), bytes);
            let tracked mut extents = first;
            assert forall|o: u64| #[trigger] self.lists@[c].contains(o) == (start.lists@[c].contains(o) && !(slot(c, o)
                && page_of(o) == p && index_of(c, o) < 1)) by {
                assert(self.listed(c, o) == (start.listed(c, o) && o != at));
                if slot(c, o) && page_of(o) == p {
                    lemma_slot_index(c, o);
                }
            }
        }
        let mut k: u64 = 1;
        at += size;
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
                self.lists@.len() == SLAB_CLASSES,
                forall|j: int| 0 <= j < SLAB_CLASSES && j != c ==> #[trigger] self.lists@[j] == start.lists@[j],
                forall|o: u64| #[trigger] self.lists@[c].contains(o) == (start.lists@[c].contains(o) && !(slot(c, o)
                    && page_of(o) == p && index_of(c, o) < k)),
                forall|j: int| 0 <= j < per_of(c) ==> start.lists@[c].contains(#[trigger] slot_at(c, p, j) as u64),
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
                let ghost lists = self.lists@;
                lemma_slot_at(c, p, k as int);
                assert(start.lists@[c].contains(slot_at(c, p, k as int) as u64));
                assert(self.listed(c, at));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
            let _next = self.unlink(bytes, header, class, at);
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
                assert forall|o: u64| #[trigger] self.lists@[c].contains(o) == (start.lists@[c].contains(o) && !(slot(c, o)
                    && page_of(o) == p && index_of(c, o) < k + 1)) by {
                    assert(self.listed(c, o) == (lists[c].contains(o) && o != at));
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
            assert forall|o: u64| #[trigger] self.lists@[c].contains(o) == (start.lists@[c].contains(o) && !(slot(c, o)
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
            lemma_tally_gone(
                start.lists@, self.lists@, self.seen@, start.counts, self.counts, start.fronts, self.fronts, c, p,
            );
            assert forall|f: int| field::NODES <= f < field::SLAB_HEADS implies #[trigger] header.value(f) == old(header).value(f) by {
                assert(mid.value(f) == old(header).value(f));
            }
            assert forall|f: int| field::ASIDE_ROOT <= f < FIELDS implies #[trigger] header.value(f) == old(header).value(f) by {
                assert(mid.value(f) == old(header).value(f));
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Slabs {
    /// Class `c`'s first free extent is the first of its list.
    proof fn lemma_first(&self, header: &Header, c: int)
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
    proof fn lemma_walked(&self, header: &Header, c: int, i: int)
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
