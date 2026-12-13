//! Sweeping a class: the pages all of whose extents are free go back to [`Pages`], so that pages
//! a class no longer needs serve others.
//!
//! A class's free list does not say which page an extent is on, so a sweep takes the whole list,
//! orders it by offset ([`sort`]), and gives back each page whose extents then follow one
//! another from the first; the rest go back on the list. The slabs sweep only before the memory
//! would grow, and only a class that holds free as much as the memory would grow by and twice
//! what it held free when last swept, so a sweep costs a bounded share of the frees before it.
//!
//! A class whose extents do not tile a page gives a page back with the bytes at its front, and
//! takes the page out of the list those bytes link ([`super::fronts`]): the sweep reads the list
//! first, so that it gives back only pages it finds on it.

use super::super::bytes::{Bytes, MEMORY_PAGE};
#[cfg(verus_keep_ghost)]
use super::super::header::{FIELDS, field};
use super::super::header::{Header, PAGE};
use super::super::pages::{PageId, Pages};
use super::super::sort::sort;
#[cfg(verus_keep_ghost)]
use super::super::span::Span;
#[cfg(verus_keep_ghost)]
use super::fronts::front_of;
use super::{Class, SLAB_CLASSES, Slabs};
#[cfg(verus_keep_ghost)]
use super::{extent_of, lemma_page_divides, lemma_sizes_rise, size_of};
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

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

/// `held` holds, by offset, the token of each extent of class `c` that `taken` lists from
/// `from` on.
#[verifier::opaque]
pub(crate) open spec fn holds_from(held: Map<u64, Span>, taken: Seq<u64>, from: int, c: int, id: Loc) -> bool {
    forall|j: int| from <= j < taken.len() ==> #[trigger] held.contains_key(taken[j])
        && extent_of(held[taken[j]], taken[j], c, id)
}

/// The first extent listed from `from` is held, and what is held without it holds the rest.
proof fn lemma_held_first(held: Map<u64, Span>, taken: Seq<u64>, from: int, c: int, id: Loc)
    requires
        holds_from(held, taken, from, c, id),
        taken.no_duplicates(),
        0 <= from < taken.len(),
    ensures
        held.contains_key(taken[from]),
        extent_of(held[taken[from]], taken[from], c, id),
        holds_from(held.remove(taken[from]), taken, from + 1, c, id),
{
    reveal(holds_from);
    assert(held.contains_key(taken[from]));
    let rest = held.remove(taken[from]);
    assert forall|j: int| from + 1 <= j < taken.len() implies #[trigger] rest.contains_key(taken[j])
        && extent_of(rest[taken[j]], taken[j], c, id) by {
        assert(held.contains_key(taken[j]));
        assert(taken[j] != taken[from]);
    }
}

/// Holding from `from` holds from any later index.
proof fn lemma_held_later(held: Map<u64, Span>, taken: Seq<u64>, from: int, later: int, c: int, id: Loc)
    requires
        holds_from(held, taken, from, c, id),
        from <= later,
    ensures
        holds_from(held, taken, later, c, id),
{
    reveal(holds_from);
}

/// Whether `f` is the field of a class's first free extent or page.
pub(crate) open spec fn first_field(f: int) -> bool {
    ||| field::SLAB_HEADS <= f < field::SLAB_HEADS + SLAB_CLASSES
    ||| field::SLAB_PAGES <= f < field::SLAB_PAGES + SLAB_CLASSES
}

/// `header` is `before` but for the pages' fields and the classes' first free extents and pages.
pub(crate) open spec fn swept_all(header: &Header, before: &Header) -> bool {
    &&& header.wf()
    &&& header.id() == before.id()
    &&& header.area() == before.area()
    &&& forall|f: int| 3 <= f < FIELDS && !first_field(f) ==> #[trigger] header.value(f) == before.value(f)
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// Gives back to `pages` the pages all of whose extents are free, of the classes that hold
    /// free as much as the memory grows by at once, and twice what they held free when last
    /// swept.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            swept_all(final(header), old(header)),
            final(pages).spare() >= old(pages).spare(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    pub(crate) fn reclaim<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
    ) {
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(*header)))]
        let due = self.due();
        if !due {
            return;
        }
        let mut c: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= SLAB_CLASSES,
                bytes.kept(old(bytes)),
                self.wf(header),
                pages.wf(header, bytes),
                swept_all(header, old(header)),
                pages.spare() >= old(pages).spare(),
            decreases SLAB_CLASSES - c,
        ))]
        while c < SLAB_CLASSES {
            let class = Class(c);
            let size = class.bytes();
            let frees = self.frees[usize::from(c)];
            if u64::from(frees) >= MEMORY_PAGE / size && frees / 2 >= self.swept[usize::from(c)] {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost before = *header;
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(*header)))]
                let fruitful = self.fruitful(bytes, class);
                if fruitful {
                    self.sweep(bytes, header, pages, class);
                } else {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(*header));
                    self.mark_swept(class);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|f: int| 3 <= f < FIELDS && !first_field(f)
                        implies #[trigger] header.value(f) == old(header).value(f) by {
                        assert(header.value(f) == before.value(f));
                    }
                }
            }
            c += 1;
        }
    }

    /// Whether a sweep of `class` would give back a page: reads the class's free list, without
    /// changing it, and orders it.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(header): Ghost<Header>
        requires
            self.wf(&header),
            bytes.serves(header.id()),
            class.slab(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn fruitful<M: Memory>(&self, bytes: &Bytes<M>, class: Class) -> bool {
        let c = usize::from(class.0);
        let size = class.bytes();
        let mut listed: Vec<u64> = Vec::new();
        let mut at = self.heads[c];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost list = self.lists@[c as int];
            let ghost mut i: int = 0;
            assert(self.class_wf(&header, c as int));
            lemma_sizes_rise(c as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(&header),
                bytes.serves(header.id()),
                c == class.id(),
                class.slab(),
                list == self.lists@[c as int],
                0 <= i <= list.len(),
                at == (if i < list.len() { list[i] } else { 0 }),
            decreases list.len() - i,
        ))]
        while at != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert(self.class_wf(&header, c as int));
                assert(self.entry_wf(header.id(), c as int, list, i));
                let tracked span = self.free.borrow().tracked_borrow((c as int, at));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(span));
            let next = bytes.read_u64(at);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(span.at(at as int, 8) =~= span.bytes().take(8));
                if i + 1 < list.len() {
                    assert(self.entry_wf(header.id(), c as int, list, i + 1));
                }
                i = i + 1;
            }
            listed.push(at);
            at = next;
        }
        sort(&mut listed);
        let front = PAGE % size;
        let per = per_page(size);
        let len = listed.len();
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= len,
                len == listed@.len(),
            decreases len - j,
        ))]
        while j < len {
            if listed[j] % PAGE == front && whole(&listed, j, size, per) {
                return true;
            }
            j += 1;
        }
        false
    }

    /// Gives back to `pages` every page of `class` all of whose extents are free: takes the
    /// class's whole free list, orders it, and puts back the extents of the other pages.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            swept_but(final(header), old(header), class.id()),
            final(pages).spare() >= old(pages).spare(),
    ))]
    fn sweep<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(held)))]
        let mut taken = self.take_all(bytes, header, pages, class);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost listed = taken@;
            let ghost mid = *header;
        }
        sort(&mut taken);
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(holds_from);
            assert forall|i: int| 0 <= i < taken@.len() implies #[trigger] held.contains_key(taken@[i])
                && extent_of(held[taken@[i]], taken@[i], class.id(), old(header).id()) by {
                assert(listed.contains(taken@[i]));
                let j = choose|j: int| 0 <= j < listed.len() && listed[j] == taken@[i];
                assert(held.contains_key(listed[j]));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(held));
        self.put_back(bytes, header, pages, class, &taken);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|f: int| 3 <= f < FIELDS && f != field::SLAB_HEADS + class.id() && f != field::SLAB_PAGES + class.id()
                implies #[trigger] header.value(f) == old(header).value(f) by {
                assert(header.value(f) == mid.value(f));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(*header));
        self.mark_swept(class);
    }

    /// Takes every extent on `class`'s free list, handing out their tokens by offset.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> held: Tracked<Map<u64, Span>>
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            swept_but(final(header), old(header), class.id()),
            final(pages).spare() == old(pages).spare(),
            r@.no_duplicates(),
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] held@.contains_key(r@[i])
                && extent_of(held@[r@[i]], r@[i], class.id(), old(header).id()),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proofs read the pages")
    )]
    fn take_all<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) -> Vec<u64> {
        let c = usize::from(class.0);
        let mut taken: Vec<u64> = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost h0 = *header;
            let tracked mut held: Map<u64, Span> = Map::tracked_empty();
            lemma_sizes_rise(c as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c == class.id(),
                class.slab(),
                size_of(c as int) >= 16,
                bytes.kept(old(bytes)),
                self.wf(header),
                pages.wf(header, bytes),
                swept_but(header, &h0, c as int),
                h0 == *old(header),
                pages.spare() == old(pages).spare(),
                taken@.no_duplicates(),
                forall|i: int| 0 <= i < taken@.len() ==> #[trigger] held.contains_key(taken@[i])
                    && extent_of(held[taken@[i]], taken@[i], c as int, h0.id()),
            decreases self.lists@[c as int].len(),
        ))]
        while self.heads[c] != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost mid = *header;
                let ghost mid_bytes = *bytes;
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
            let at = self.pop(bytes, header, class);
            #[cfg(verus_keep_ghost)]
            proof! {
                let tracked mut extent = extent;
                pages.lemma_keeps(&mid, header, &mid_bytes, bytes);
                assert(extent.id() == h0.id());
                if taken@.contains(at) {
                    let j = choose|j: int| 0 <= j < taken@.len() && taken@[j] == at;
                    assert(held.contains_key(taken@[j]));
                    assert(held[at].id() == h0.id());
                    extent.disjoint(held.tracked_borrow(at));
                    assert(false);
                }
                assert(!taken@.contains(at));
                held.tracked_insert(at, extent);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost old_taken = taken@;
            }
            taken.push(at);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|a: int, b: int| 0 <= a < taken@.len() && 0 <= b < taken@.len() && a != b
                    implies taken@[a] != taken@[b] by {
                    let n = taken@.len() - 1;
                    if a == n || b == n {
                        let o = if a == n { b } else { a };
                        assert(taken@[n] == at);
                        assert(taken@[o] == old_taken[o]);
                        assert(old_taken.contains(old_taken[o]));
                    } else {
                        assert(taken@[a] == old_taken[a] && taken@[b] == old_taken[b]);
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(held));
        taken
    }

    /// Gives `pages` each page whose extents of `class` follow one another in `taken`, all of
    /// them from the first on, and that is on the class's list of pages for a class with front
    /// bytes; puts the rest of `taken` back on the class's free list.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(held): Tracked<Map<u64, Span>>
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
            taken@.no_duplicates(),
            holds_from(held, taken@, 0, class.id(), old(header).id()),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            swept_but(final(header), old(header), class.id()),
            final(pages).spare() >= old(pages).spare(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "Verus proves every index in bounds and a page's first extent past its front"
    )]
    fn put_back<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
        taken: &[u64],
    ) {
        let size = class.bytes();
        let front = PAGE % size;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost h0 = *header;
            let ghost c = class.id();
            let tracked mut held = held;
            lemma_sizes_rise(c);
            lemma_page_divides(c);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(PAGE as int, size as int);
            assert((PAGE / size) * size + front == PAGE) by (nonlinear_arith)
                requires PAGE as int == size * (PAGE as int / size as int) + (PAGE as int % size as int), front == PAGE % size, size > 0;
        }
        let per = per_page(size);
        let chain = self.chain(bytes, header, class);
        let len = taken.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                class.slab(),
                c == class.id(),
                size == size_of(c),
                size >= 16,
                front == front_of(c),
                front < PAGE,
                per * size + front == PAGE,
                i <= len,
                len == taken@.len(),
                bytes.kept(old(bytes)),
                self.wf(header),
                pages.wf(header, bytes),
                swept_but(header, &h0, c),
                h0 == *old(header),
                pages.spare() >= old(pages).spare(),
                taken@.no_duplicates(),
                holds_from(held, taken@, i as int, c, h0.id()),
                forall|p: u64| chain@.contains(p) && #[trigger] held.contains_key(#[verifier::truncate] ((p + front) as u64))
                    ==> self.fronts.holds(c, p),
            decreases len - i,
        ))]
        while i < len {
            let first = taken[i];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                lemma_held_first(held, taken@, i as int, c, h0.id());
            }
            if first % PAGE == front
                && whole(taken, i, size, per)
                && (front == 0 || found(&chain, first - front))
            {
                let at = first - front;
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    assert(at + front == first);
                    if front != 0 {
                        assert(chain@.contains(at));
                        assert(held.contains_key(#[verifier::truncate] ((at + front) as u64)));
                        assert(self.fronts.holds(c, at));
                    }
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(first as int, PAGE as int);
                    assert(at % PAGE == 0);
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(&mut held), Ghost(c), Ghost(h0.id()) => Tracked(extents)))]
                let joined = join_page(taken, i, per);
                if front == 0 {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Tracked(extents));
                    self.give_page(bytes, header, pages, at);
                } else {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Tracked(extents));
                    self.give_fronted(bytes, header, pages, class, at);
                }
                i += joined;
            } else {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let tracked extent = held.tracked_remove(first);
                    let ghost mid = *header;
                    let ghost mid_bytes = *bytes;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(extent));
                self.push(bytes, header, class, first);
                #[cfg(verus_keep_ghost)]
                proof! {
                    pages.lemma_keeps(&mid, header, &mid_bytes, bytes);
                }
                i += 1;
            }
        }
    }

    /// Gives `pages` the page at `at` of `class`, a class with front bytes, given the token of
    /// the rest of the page, its extents: takes the page out of the class's list for its front.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(extents): Tracked<Span>
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
            old(self).fronts.holds(class.id(), at),
            extents.id() == old(header).id(),
            extents.start() == at + front_of(class.id()),
            extents.bytes().len() + front_of(class.id()) == PAGE,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            swept_but(final(header), old(header), class.id()),
            final(pages).spare() >= old(pages).spare(),
            forall|p: u64| #[trigger] final(self).fronts.holds(class.id(), p)
                == (old(self).fronts.holds(class.id(), p) && p != at),
    ))]
    fn give_fronted<M: Memory>(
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

    /// The pages of `class`, ordered, for a class with front bytes; none for one without.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(header),
            bytes.serves(header.id()),
            class.slab(),
        ensures
            forall|p: u64| r@.contains(p) ==> #[trigger] self.fronts.holds(class.id(), p),
    ))]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `is_multiple_of`"
    )]
    fn chain<M: Memory>(&self, bytes: &Bytes<M>, header: &Header, class: Class) -> Vec<u64> {
        if PAGE % class.bytes() == 0 {
            return Vec::new();
        }
        let mut pages = self.fronts.walk(bytes, header, class);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost walked = pages@;
        }
        sort(&mut pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|p: u64| pages@.contains(p) implies #[trigger] self.fronts.holds(class.id(), p) by {
                let j = choose|j: int| 0 <= j < pages@.len() && pages@[j] == p;
                assert(walked.contains(pages@[j]));
            }
        }
        pages
    }

    /// Gives `pages` the page at `at`, given its token.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(page): Tracked<Span>
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            page.id() == old(header).id(),
            page.start() == at,
            page.bytes().len() == PAGE,
            at % PAGE == 0,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).same_outside(old(header), 0, 3),
            final(pages).spare() >= old(pages).spare(),
            final(self).fronts == old(self).fronts,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the slabs' tokens are ghost: only the proofs read them"
        )
    )]
    fn give_page<M: Memory>(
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
            self.lemma_keeps(old(header), header);
        }
    }
}

/// Whether `sorted`, ordered least first, holds `value`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r ==> sorted@.contains(value),
))]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "Verus proves every index and step in bounds"
)]
fn found(sorted: &[u64], value: u64) -> bool {
    let mut low: usize = 0;
    let mut high = sorted.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= sorted@.len(),
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        let at = sorted[mid];
        if at == value {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(sorted@[mid as int] == value);
            }
            return true;
        }
        if at < value {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    false
}

/// Joins into one token the tokens in `held` of the `per` extents of class `c` that are the
/// items of `taken` from `at`, which follow one another; `per`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    r => with Tracked(held): Tracked<&mut Map<u64, Span>>, Ghost(c): Ghost<int>, Ghost(id): Ghost<Loc> -> page: Tracked<Span>
    requires
        0 <= c < SLAB_CLASSES,
        per >= 1,
        per * size_of(c) <= PAGE,
        at + per <= taken@.len(),
        taken@.no_duplicates(),
        forall|m: int| 0 <= m < per ==> #[trigger] taken@[at + m] == taken@[at as int] + m * size_of(c),
        holds_from(*old(held), taken@, at as int, c, id),
    ensures
        r == per,
        page@.id() == id,
        page@.start() == taken@[at as int],
        page@.bytes().len() == per * size_of(c),
        holds_from(*final(held), taken@, at + per, c, id),
        forall|k: u64| #[trigger] final(held).contains_key(k) ==> old(held).contains_key(k),
        !final(held).contains_key(taken@[at as int]),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proofs read the offsets")
)]
fn join_page(taken: &[u64], at: usize, per: usize) -> usize {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost first = taken@[at as int];
        let ghost size = size_of(c);
        assert(taken@[at + 0] == first);
        lemma_held_first(*held, taken@, at as int, c, id);
        let tracked mut page = held.tracked_remove(first);
        assert(1 * size == size);
    }
    let mut k: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= k <= per,
            per * size <= PAGE,
            forall|key: u64| #[trigger] held.contains_key(key) ==> old(held).contains_key(key),
            !held.contains_key(first),
            at + per <= taken@.len(),
            taken@.no_duplicates(),
            first == taken@[at as int],
            size == size_of(c),
            forall|m: int| 0 <= m < per ==> #[trigger] taken@[at + m] == first + m * size,
            page.id() == id,
            page.start() == first,
            page.bytes().len() == k * size,
            holds_from(*held, taken@, at + k, c, id),
        decreases per - k,
    ))]
    while k < per {
        #[cfg(verus_keep_ghost)]
        proof! {
            let ghost next_at = taken@[at + k];
            assert(next_at == first + k * size);
            lemma_held_first(*held, taken@, at + k, c, id);
            let tracked next = held.tracked_remove(next_at);
            page = page.join(next);
            assert((k + 1) * size == k * size + size) by (nonlinear_arith);
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Tracked(page));
    k
}

/// How many extents of `size` bytes, at least 16, a page holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        size >= 16,
    ensures
        r == PAGE / size,
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no specification of `usize::try_from(u64)`; the count is at most 256"
)]
const fn per_page(size: u64) -> usize {
    (PAGE / size) as usize
}

/// Whether the `per` items of `taken` from `at` are the extents of `size` bytes, from the first
/// on, of one page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r ==> at + per <= taken@.len(),
        r ==> forall|m: int| 0 <= m < per ==> #[trigger] taken@[at + m] == taken@[at as int] + m * size,
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
fn whole(taken: &[u64], at: usize, size: u64, per: usize) -> bool {
    let len = taken.len();
    if at >= len || per > len - at {
        return false;
    }
    let first = taken[at];
    let mut m: usize = 1;
    let mut gap: u64 = size;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(taken@[at + 0] == first + 0 * size);
        assert(gap == 1 * size);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at + per <= len,
            len == taken@.len(),
            first == taken@[at as int],
            1 <= m,
            gap == m * size,
            forall|n: int| 0 <= n < m && n < per ==> #[trigger] taken@[at + n] == first + n * size,
        decreases per - m,
    ))]
    while m < per {
        let next = taken[at + m];
        if next < first || next - first != gap {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((m + 1) * size == m * size + size) by (nonlinear_arith);
        }
        m += 1;
        if gap > u64::MAX - size {
            return false;
        }
        gap += size;
    }
    true
}
