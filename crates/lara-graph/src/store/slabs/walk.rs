//! Counting a class's free list a little at a time: what lets a store open without walking
//! every list first.
//!
//! The counts live in memory, so a store opened again counts nothing yet. Each class keeps how
//! far the count of its list has got ([`Slabs::walks`]): extents freed later join the list
//! ahead of that point, counted as they are freed, and each free counts a few more extents past
//! it ([`Slabs::step`]). The pages with front bytes are marked as such the same way
//! ([`Slabs::mark`]). A page found whole along the way goes back to the pages.

use super::super::bytes::Bytes;
#[cfg(verus_keep_ghost)]
use super::super::header::field;
use super::super::header::{Header, PAGE};
use super::super::pages::Pages;
use super::counts::{Fronting, Mark, Seen};
#[cfg(verus_keep_ghost)]
use super::tally::{
    lemma_tally_adopted, lemma_tally_empty, lemma_tally_fronted, lemma_tally_less,
    lemma_tally_uncounted, with, without,
};
#[cfg(verus_keep_ghost)]
use super::unlink::lemma_take_removed;
use super::{ADOPT_AFTER, Class, Slabs};
#[cfg(verus_keep_ghost)]
use super::{SLAB_CLASSES, first_of, lemma_sizes_rise, next_of};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How many extents of a class's list each free counts past where the count has got, and how
/// many of its pages with front bytes it marks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const STEPS: u8 = 2;

#[cfg(verus_keep_ghost)]
verus! {

/// Taking the first `done + 1` entries of `list` takes the first `done` and the next.
proof fn lemma_take_next(list: Seq<u64>, done: int)
    requires
        list.no_duplicates(),
        0 <= done < list.len(),
    ensures
        forall|o: u64| #[trigger] list.take(done + 1).contains(o) == (list.take(done).contains(o) || o == list[done]),
        !list.take(done).contains(list[done]),
        first_of(list.skip(done + 1)) == next_of(list, done),
{
    let (a, b) = (list.take(done), list.take(done + 1));
    assert(b =~= a.push(list[done]));
    assert forall|o: u64| #[trigger] b.contains(o) == (a.contains(o) || o == list[done]) by {
        if a.contains(o) {
            let j = choose|j: int| 0 <= j < a.len() && a[j] == o;
            assert(b[j] == o);
        }
        assert(b[done] == list[done]);
    }
    if a.contains(list[done]) {
        let j = choose|j: int| 0 <= j < a.len() && a[j] == list[done];
        assert(list[j] == list[done]);
    }
}

/// Putting `x`, not on `list`, first on it, with one more entry counted, keeps what is not
/// counted, and counts `x` with what was.
proof fn lemma_take_pushed(list: Seq<u64>, done: int, x: u64)
    requires
        0 <= done <= list.len(),
        !list.contains(x),
    ensures
        (seq![x] + list).skip(done + 1) == list.skip(done),
        forall|o: u64| #[trigger] (seq![x] + list).take(done + 1).contains(o) == (list.take(done).contains(o) || o == x),
        !list.take(done).contains(x),
{
    let l = seq![x] + list;
    assert(l.skip(done + 1) =~= list.skip(done));
    assert(l.take(done + 1) =~= seq![x] + list.take(done));
    assert forall|o: u64| #[trigger] l.take(done + 1).contains(o) == (list.take(done).contains(o) || o == x) by {
        let t = l.take(done + 1);
        if list.take(done).contains(o) {
            let j = choose|j: int| 0 <= j < done && list.take(done)[j] == o;
            assert(t[j + 1] == o);
        }
        if t.contains(o) && o != x {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == o;
            assert(list.take(done)[j - 1] == o);
        }
        assert(t[0] == x);
    }
    if list.take(done).contains(x) {
        let j = choose|j: int| 0 <= j < done && list.take(done)[j] == x;
        assert(list[j] == x);
    }
}

impl Slabs {
    /// After a free's work on the slabs: they and `pages` are well formed, the header changed
    /// in the allocator's fields alone, and no page `pages` had to spare was used.
    pub(super) open spec fn freed<M: Memory>(
        &self,
        pages: &Pages,
        header: &Header,
        bytes: &Bytes<M>,
        before: (&Pages, &Header, &Bytes<M>),
    ) -> bool {
        &&& bytes.kept(before.2)
        &&& self.wf(header)
        &&& pages.wf(header, bytes)
        &&& header.wf()
        &&& header.id() == before.1.id()
        &&& header.named() == before.1.named()
        &&& forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] header.value(f) == before.1.value(f)
        &&& pages.spare() >= before.0.spare()
    }

    /// Slabs that count nothing of any list count empty lists.
    pub(super) proof fn lemma_counted_empty(&self)
        requires
            self.done@ == Seq::new(SLAB_CLASSES as nat, |_c: int| 0int),
            self.lists@.len() == SLAB_CLASSES,
        ensures
            forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] self.counted()[c] == Seq::<u64>::empty(),
            self.counted().len() == SLAB_CLASSES,
    {
        assert forall|c: int| 0 <= c < SLAB_CLASSES implies #[trigger] self.counted()[c] == Seq::<u64>::empty() by {
            assert(self.lists@[c].take(0) =~= Seq::<u64>::empty());
        }
    }

    /// The walks stay well formed when the lists, the counts and the walks stay, and the pages
    /// with front bytes only grow.
    pub(super) proof fn lemma_marks_kept(&self, before: &Slabs)
        requires
            before.walk_wf(),
            self.walks == before.walks,
            self.marks == before.marks,
            self.done == before.done,
            self.lists@ == before.lists@,
            forall|k: int, q: u64| before.fronts.holds(k, q) ==> #[trigger] self.fronts.holds(k, q),
        ensures
            self.walk_wf(),
            self.counted() == before.counted(),
    {
        assert(self.counted() =~= before.counted());
    }

    /// After the first extent of class `c`'s list, the count of which had not begun, is taken
    /// and the count begins at the new first, the walks are well formed and count as before.
    pub(super) proof fn lemma_took_uncounted(&self, before: &Slabs, header: &Header, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.walk_wf(),
            before.lists@.len() == SLAB_CLASSES,
            before.lists@[c].no_duplicates(),
            before.lists@[c].len() > 0,
            before.lists@[c][0] != 0,
            before.walks[c] == before.lists@[c][0],
            self.laid(header),
            self.lists@[c] == before.lists@[c].drop_first(),
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.lists@[k] == before.lists@[k],
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.walks[k] == before.walks[k],
            self.walks[c] == self.heads[c],
            self.done == before.done,
            self.marks == before.marks,
            self.fronts == before.fronts,
        ensures
            self.walk_wf(),
            self.counted() == before.counted(),
    {
        let list = before.lists@[c];
        let d = before.done@[c];
        if d > 0 {
            if d < list.len() {
                assert(list[d] != list[0]);
            } else {
                assert(list.skip(d).len() == 0);
            }
        }
        assert(d == 0);
        self.lemma_first(header, c);
        assert(self.lists@[c].skip(0) =~= self.lists@[c]);
        self.lemma_counted_but(before, c);
        assert(self.lists@[c].take(0) =~= list.take(0));
        assert(self.counted() =~= before.counted());
    }

    /// After the first extent of class `c`'s list, counted, is taken and the count is one
    /// fewer, the walks are well formed and count what `before` does without it.
    pub(super) proof fn lemma_took_counted(&self, before: &Slabs, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.walk_wf(),
            before.lists@.len() == SLAB_CLASSES,
            before.lists@[c].no_duplicates(),
            before.lists@[c].len() > 0,
            before.lists@[c][0] != 0,
            before.walks[c] != before.lists@[c][0],
            self.lists@.len() == SLAB_CLASSES,
            self.lists@[c] == before.lists@[c].drop_first(),
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.lists@[k] == before.lists@[k],
            self.walks == before.walks,
            self.done@ == before.done@.update(c, before.done@[c] - 1),
            self.marks == before.marks,
            self.fronts == before.fronts,
        ensures
            self.walk_wf(),
            without(self.counted(), before.counted(), c, before.lists@[c][0]),
            before.counted()[c].contains(before.lists@[c][0]),
            self.counted().len() == SLAB_CLASSES,
    {
        let list = before.lists@[c];
        let d = before.done@[c];
        if d == 0 {
            assert(list.skip(0) =~= list);
        }
        assert(d > 0);
        assert(list.drop_first() =~= list.remove(0));
        lemma_take_removed(list, d, 0);
        assert(list.take(d)[0] == list[0]);
        self.lemma_counted_but(before, c);
    }

    /// After `x` is put first on class `c`'s list and counted as the count's first, the walks
    /// are well formed and count what `before` does with `x`.
    pub(super) proof fn lemma_gave_counted(&self, before: &Slabs, c: int, x: u64)
        requires
            0 <= c < SLAB_CLASSES,
            before.walk_wf(),
            before.lists@.len() == SLAB_CLASSES,
            with(self.lists@, before.lists@, c, x),
            self.lists@[c] == seq![x] + before.lists@[c],
            self.walks == before.walks,
            self.done@ == before.done@.update(c, before.done@[c] + 1),
            self.marks == before.marks,
            self.fronts == before.fronts,
        ensures
            self.walk_wf(),
            with(self.counted(), before.counted(), c, x),
    {
        let list = before.lists@[c];
        let d = before.done@[c];
        lemma_take_pushed(list, d, x);
        self.lemma_counted_but(before, c);
    }

    /// After the extent where class `c`'s count had got to is counted and the count goes past
    /// it, the walks are well formed and count what `before` does with it.
    proof fn lemma_stepped(&self, before: &Slabs, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.walk_wf(),
            before.lists@.len() == SLAB_CLASSES,
            before.lists@[c].no_duplicates(),
            before.done@[c] < before.lists@[c].len(),
            self.lists@ == before.lists@,
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.walks[k] == before.walks[k],
            self.walks[c] == next_of(before.lists@[c], before.done@[c]),
            self.done@ == before.done@.update(c, before.done@[c] + 1),
            self.marks == before.marks,
            self.fronts == before.fronts,
        ensures
            self.walk_wf(),
            with(self.counted(), before.counted(), c, before.lists@[c][before.done@[c]]),
    {
        lemma_take_next(before.lists@[c], before.done@[c]);
        self.lemma_counted_but(before, c);
    }

}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// Whether the counts count `class` in full.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            class.slab(),
        ensures
            r == super::tally::all(self.seen@, class.id()),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn counts_all(&self, class: Class) -> bool {
        matches!(self.seen[usize::from(class.0)], Seen::All)
    }

    /// Counts a little more of `class`'s free list, and marks a little more of its pages with
    /// front bytes, giving `pages` the pages found whole.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
        ensures
            final(self).freed(final(pages), final(header), final(bytes), (old(pages), old(header), old(bytes))),
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves the steps below their bound"
    )]
    pub(super) fn advance<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) {
        let mut n: u8 = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= STEPS,
                class.slab(),
                self.freed(pages, header, bytes, (old(pages), old(header), old(bytes))),
            decreases STEPS - n,
        ))]
        while n < STEPS {
            self.step(bytes, header, pages, class);
            self.mark(bytes, header, pages, class);
            n += 1;
        }
    }

    /// Counts the extent of `class`'s free list where the count has got to, if the class is
    /// counted in full and the count has not got through the list.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
        ensures
            final(self).freed(final(pages), final(header), final(bytes), (old(pages), old(header), old(bytes))),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn step<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) {
        let c = usize::from(class.0);
        let at = self.walks[c];
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
        }
        if at != 0 && self.counts_all(class) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                let ghost ci = class.id();
                let ghost list = self.lists@[ci];
                let ghost i = self.done@[ci];
                assert(i < list.len());
                assert(at == list[i]);
                assert(self.class_wf(header, ci));
                self.lemma_walked(header, ci, i);
                let tracked t = self.free.borrow().tracked_borrow((ci, at));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(t));
            let next = bytes.read_u64(at);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_sizes_rise(ci);
                assert(t.at(at as int, 8) =~= t.bytes().take(8));
                assert(next == next_of(list, i));
            }
            self.walks[c] = next;
            #[cfg(verus_keep_ghost)]
            proof! {
                self.done@ = self.done@.update(ci, i + 1);
                self.lemma_stepped(&before, ci);
                self.lemma_recounted(&before, header);
            }
            if self.counts_it(class, at) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(*header), Ghost(bytes.backed()));
                let minted = pages.mints(at);
                // In a memory opened on trust that is not well formed the list can name an extent
                // past the pages minted, and counting it would track every page up to it.
                if !minted {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let tracked t = self.free.borrow().tracked_borrow((ci, at));
                        pages.lemma_minted(header, bytes, t);
                        assert(false);
                    }
                    return;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(before.counted()));
                self.count(bytes, header, pages, class, at);
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_tally_uncounted(
                        before.counted(), self.counted(), self.seen@, self.counts, self.fronts, ci, at,
                    );
                }
            }
        }
    }

    /// Marks the page of `class` with front bytes where the marking has got to as on the
    /// class's list of them, and gives it to `pages` if it is whole.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
        ensures
            final(self).freed(final(pages), final(header), final(bytes), (old(pages), old(header), old(bytes))),
    ))]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "Verus proves every index in bounds and the class's size above zero"
    )]
    fn mark<M: Memory>(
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *self;
        }
        let page = match self.marks[c] {
            Mark::Unbegun => {
                self.marks[c] = Mark::At(self.fronts.first(bytes, header, class));
                0
            }
            Mark::At(page) => page,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_recounted(&start, header);
            assert(self.counted() =~= start.counted());
        }
        if page != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                let ghost ci = class.id();
                assert(self.fronts.holds(ci, page));
                self.fronts.lemma_held(header, ci, page);
            }
            self.marks[c] = Mark::At(self.fronts.after(bytes, header, class, page));
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(*header), Ghost(bytes.backed()));
            let minted = pages.mints(page);
            // In a memory opened on trust that is not well formed the list can name a page
            // past those minted, and counting it would track every page up to it.
            if !minted {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.fronts.lemma_held_minted(header, pages, bytes, ci, page);
                    assert(false);
                }
                return;
            }
            let fronting = self.counts.front(page, class.0);
            if let Fronting::Displaced(other) = fronting {
                self.uncount(other);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if let Fronting::Displaced(other) = fronting {
                    if other < SLAB_CLASSES {
                        lemma_tally_less(before.counted(), before.seen@, before.counts, before.fronts, other as int);
                    }
                }
                assert(self.counted() =~= before.counted());
                lemma_tally_fronted(
                    self.counted(), self.seen@, before.counts, self.counts, self.fronts, self.fronts, ci, page, fronting,
                );
                self.lemma_recounted(&before, header);
                super::lemma_page_divides(ci);
            }
            let size = class.bytes();
            if self.counts_all(class) && self.counts.whole(page, class.0, PAGE / size, PAGE % size)
            {
                self.release(bytes, header, pages, class, page);
            }
        }
    }

    /// Notes an extent freed to `class` that the counts do not count, and counts the class in
    /// full again once enough of them were: see [`ADOPT_AFTER`].
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(header),
            class.slab(),
        ensures
            final(self).wf(header),
    ))]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "Verus proves the index in bounds and the tally below its bound"
    )]
    pub(super) fn owe(&mut self, header: &Header, class: Class) {
        let c = usize::from(class.0);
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
                    self.restart(header, class);
                }
            }
        }
    }

    /// Counts `class` in full again from nothing: its count begins at the head of its list,
    /// and its marking at its first page with front bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(header),
            class.slab(),
        ensures
            final(self).wf(header),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs read the header")
    )]
    fn restart(&mut self, header: &Header, class: Class) {
        let c = usize::from(class.0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *self;
            let ghost ci = class.id();
        }
        self.counts.wipe(class.0);
        self.seen[c] = Seen::All;
        self.walks[c] = self.heads[c];
        self.marks[c] = Mark::Unbegun;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.done@ = self.done@.update(ci, 0);
            assert(self.seen@ == start.seen@.update(ci, Seen::All));
            lemma_tally_adopted(start.counted(), start.seen@, start.counts, self.counts, self.fronts, ci);
            self.lemma_recounted(&start, header);
            self.lemma_first(header, ci);
            assert(self.lists@[ci].skip(0) =~= self.lists@[ci]);
            assert(self.lists@[ci].take(0) =~= Seq::<u64>::empty());
            self.lemma_counted_but(&start, ci);
            assert(self.counted() =~= start.counted().update(ci, Seq::<u64>::empty()));
        }
    }

    /// Counts every class in full from nothing, the counts empty: how slabs read from a header
    /// begin.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).laid(header),
            old(self).counts.wf(),
            forall|p: int| #[trigger] old(self).counts.entry(p) == 0,
            old(self).done@ == Seq::new(SLAB_CLASSES as nat, |_c: int| 0int),
        ensures
            final(self).wf(header),
            final(self).lists == old(self).lists,
            final(self).bumps == old(self).bumps,
            final(self).fronts == old(self).fronts,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs read the header")
    )]
    pub(super) fn begin(&mut self, header: &Header) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
        }
        self.walks = self.heads;
        self.marks = [Mark::Unbegun; 14];
        self.seen = [Seen::All; 14];
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_recounted(&was, header);
            self.lemma_counted_empty();
            lemma_tally_empty(self.counted(), self.seen@, self.counts, self.fronts);
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.walks[k] == first_of(self.lists@[k].skip(self.done@[k])) by {
                self.lemma_first(header, k);
                assert(self.lists@[k].skip(0) =~= self.lists@[k]);
            }
        }
    }
}
