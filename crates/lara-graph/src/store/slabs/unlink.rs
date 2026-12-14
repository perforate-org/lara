//! Taking a free extent out of its class's list from anywhere on it: what the links back are
//! for. The first extent leaves as any extent taken does; another has the one before it link to
//! the one after, and that one back. An extent the counts count leaves the part of the list
//! they count ([`Slabs::unlink_counted`]).

use super::super::bytes::Bytes;
use super::super::header::Header;
#[cfg(verus_keep_ghost)]
use super::super::header::field;
#[cfg(verus_keep_ghost)]
use super::super::le::{lemma_u64, u64_bytes};
#[cfg(verus_keep_ghost)]
use super::super::span::{Span, lemma_written_inside, lemma_written_outside};
use super::{Class, Slabs};
#[cfg(verus_keep_ghost)]
use super::{
    SLAB_CLASSES, back, backs, extent_of, lemma_backs_same, lemma_sizes_rise, link, next_of,
};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

impl Slabs {
    /// The classes other than `c`, and the page `c` carves, are well formed in slabs the same but
    /// for `c`'s list.
    proof fn lemma_others(&self, before: &Slabs, header: &Header, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.laid(header),
            self.same_but_list(before, c),
        ensures
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.class_wf(header, k),
            self.carve_wf(header, c),
            self.fronts.wf(header),
            self.lists@.len() == SLAB_CLASSES,
    {
        assert(before.class_wf(header, c));
        assert forall|k: int| 0 <= k < SLAB_CLASSES && k != c implies #[trigger] self.class_wf(header, k) by {
            assert(before.class_wf(header, k));
            let l = self.lists@[k];
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), k, l, i) by {
                assert(before.entry_wf(header.id(), k, l, i));
                assert(self.free@.contains_key((k, l[i])) == before.free@.contains_key((k, l[i])));
            }
            assert forall|i: int| #![trigger l[i]] 0 < i < l.len() implies self.free@[(k, l[i])] == before.free@[(k, l[i])] by {
                assert(self.free@.contains_key((k, l[i])) == before.free@.contains_key((k, l[i])));
            }
            lemma_backs_same(l, before.free@, self.free@, k);
        }
    }

    /// After entry `i`, not the first, of class `c`'s free list leaves it, the entry before
    /// linking to the one after and that one back, the class's list is well formed.
    #[verifier::spinoff_prover]
    proof fn lemma_unlinked(&self, before: &Slabs, header: &Header, c: int, i: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.lists@.len() == SLAB_CLASSES,
            self.lists@.len() == SLAB_CLASSES,
            before.list_wf(header, c),
            0 < i < before.lists@[c].len(),
            self.lists@[c] == before.lists@[c].remove(i),
            self.heads[c] == before.heads[c],
            forall|o: u64| o != before.lists@[c][i] && o != before.lists@[c][i - 1] && o != next_of(before.lists@[c], i) ==> {
                &&& #[trigger] self.free@.contains_key((c, o)) == before.free@.contains_key((c, o))
                &&& self.free@[(c, o)] == before.free@[(c, o)]
            },
            ({
                let p = before.lists@[c][i - 1];
                &&& self.free@.contains_key((c, p))
                &&& extent_of(self.free@[(c, p)], p, c, header.id())
                &&& link(self.free@[(c, p)]) == next_of(before.lists@[c], i)
                &&& back(self.free@[(c, p)]) == back(before.free@[(c, p)])
            }),
            i + 1 < before.lists@[c].len() ==> {
                let n = before.lists@[c][i + 1];
                &&& self.free@.contains_key((c, n))
                &&& extent_of(self.free@[(c, n)], n, c, header.id())
                &&& link(self.free@[(c, n)]) == link(before.free@[(c, n)])
                &&& back(self.free@[(c, n)]) == before.lists@[c][i - 1]
            },
        ensures
            self.list_wf(header, c),
            forall|o: u64| #[trigger] self.listed(c, o) == (before.listed(c, o) && o != before.lists@[c][i]),
    {
        let list = before.lists@[c];
        let l = self.lists@[c];
        assert forall|j: int| 0 <= j < l.len() implies l[j] == list[if j < i { j } else { j + 1 }] by {}
        assert(l.no_duplicates()) by {
            assert forall|a: int, b: int| 0 <= a < l.len() && 0 <= b < l.len() && a != b implies l[a] != l[b] by {
                let (a0, b0) = (if a < i { a } else { a + 1 }, if b < i { b } else { b + 1 });
                assert(l[a] == list[a0] && l[b] == list[b0]);
            }
        }
        assert(before.entry_wf(header.id(), c, list, i));
        assert forall|j: int| 0 <= j < l.len() implies #[trigger] self.entry_wf(header.id(), c, l, j) by {
            let j0 = if j < i { j } else { j + 1 };
            assert(l[j] == list[j0]);
            assert(before.entry_wf(header.id(), c, list, j0));
            assert(list[j0] != list[i]);
            if j0 == i - 1 {
                assert(next_of(l, j) == next_of(list, i)) by {
                    if i + 1 < list.len() {
                        assert(l[i] == list[i + 1]);
                    }
                }
            } else if j0 == i + 1 {
                assert(next_of(l, j) == next_of(list, j0)) by {
                    if j0 + 1 < list.len() {
                        assert(l[j + 1] == list[j0 + 1]);
                    }
                }
            } else {
                assert(self.free@.contains_key((c, list[j0])) == before.free@.contains_key((c, list[j0])));
                assert(list[j0] != list[i - 1]);
                assert(list[j0] != next_of(list, i)) by {
                    if i + 1 < list.len() {
                        assert(list[j0] != list[i + 1]);
                    }
                }
                assert(next_of(l, j) == next_of(list, j0)) by {
                    if j + 1 < l.len() {
                        assert(l[j + 1] == list[if j + 1 < i { j + 1 } else { j + 2 }]);
                    }
                }
            }
        }
        assert(backs(l, self.free@, c)) by {
            reveal(backs);
            assert forall|j: int| #![trigger l[j]] 0 < j < l.len() implies back(self.free@[(c, l[j])]) == l[j - 1] by {
                let j0 = if j < i { j } else { j + 1 };
                assert(l[j] == list[j0]);
                assert(l[j - 1] == list[if j - 1 < i { j - 1 } else { j }]);
                assert(before.entry_wf(header.id(), c, list, j0));
                if j0 != i - 1 && j0 != i + 1 {
                    assert(self.free@.contains_key((c, list[j0])) == before.free@.contains_key((c, list[j0])));
                    assert(list[j0] != list[i] && list[j0] != list[i - 1]);
                    assert(list[j0] != next_of(list, i)) by {
                        if i + 1 < list.len() {
                            assert(list[j0] != list[i + 1]);
                        }
                    }
                }
            }
        }
        assert(l[0] == list[0]);
        assert forall|o: u64| #[trigger] self.listed(c, o) == (before.listed(c, o) && o != list[i]) by {
            if l.contains(o) {
                let j = choose|j: int| 0 <= j < l.len() && l[j] == o;
                assert(list[if j < i { j } else { j + 1 }] == o);
            }
            if list.contains(o) && o != list[i] {
                let j = choose|j: int| 0 <= j < list.len() && list[j] == o;
                assert(l[if j < i { j } else { j - 1 }] == o);
            }
        }
    }
}


/// Taking entry `i`, counted, out of `list` keeps what is not counted, with one fewer counted.
pub(super) proof fn lemma_take_removed(list: Seq<u64>, done: int, i: int)
    requires
        list.no_duplicates(),
        0 <= i < done <= list.len(),
    ensures
        list.remove(i).skip(done - 1) == list.skip(done),
        forall|o: u64| #[trigger] list.remove(i).take(done - 1).contains(o) == (list.take(done).contains(o) && o != list[i]),
{
    let l = list.remove(i);
    assert(l.skip(done - 1) =~= list.skip(done));
    let (a, t) = (list.take(done), l.take(done - 1));
    assert forall|j: int| 0 <= j < t.len() implies t[j] == a[if j < i { j } else { j + 1 }] by {}
    assert forall|o: u64| #[trigger] t.contains(o) == (a.contains(o) && o != list[i]) by {
        if t.contains(o) {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == o;
            let j0 = if j < i { j } else { j + 1 };
            assert(a[j0] == o);
            assert(list[j0] != list[i]);
        }
        if a.contains(o) && o != list[i] {
            let j = choose|j: int| 0 <= j < a.len() && a[j] == o;
            assert(j != i);
            assert(t[if j < i { j } else { j - 1 }] == o);
        }
    }
}

/// An entry among the first `done` of `list`, which names nothing twice, is on it before
/// `done` wherever it is.
pub(super) proof fn lemma_take_place(list: Seq<u64>, done: int, x: u64)
    requires
        list.no_duplicates(),
        0 <= done <= list.len(),
        list.take(done).contains(x),
    ensures
        list.contains(x),
        forall|i: int| 0 <= i < list.len() && list[i] == x ==> i < done,
{
    let j = choose|j: int| 0 <= j < done && list.take(done)[j] == x;
    assert(list[j] == x);
    assert forall|i: int| 0 <= i < list.len() && list[i] == x implies i < done by {
        assert(i == j);
    }
}

impl Slabs {
    /// What the slabs count of their lists is what `before` counts but for class `c`.
    pub(super) proof fn lemma_counted_but(&self, before: &Slabs, c: int)
        requires
            self.lists@.len() == SLAB_CLASSES,
            before.lists@.len() == SLAB_CLASSES,
            self.done@.len() == SLAB_CLASSES,
            before.done@.len() == SLAB_CLASSES,
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.lists@[k] == before.lists@[k],
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.done@[k] == before.done@[k],
        ensures
            self.counted().len() == before.counted().len(),
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.counted()[k] == before.counted()[k],
            0 <= c < SLAB_CLASSES ==> self.counted()[c] == self.lists@[c].take(self.done@[c]),
    {
    }

    /// The walks stay well formed, and the slabs count what `before` does without `x`, after
    /// `x`, counted, leaves class `c`'s list, which names nothing twice, from place `i`, with one
    /// fewer counted.
    pub(super) proof fn lemma_unlinked_counted(&self, before: &Slabs, c: int, i: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.walk_wf(),
            before.lists@.len() == SLAB_CLASSES,
            before.lists@[c].no_duplicates(),
            0 <= i < before.done@[c],
            self.lists@.len() == SLAB_CLASSES,
            self.lists@[c] == before.lists@[c].remove(i),
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.lists@[k] == before.lists@[k],
            self.walks == before.walks,
            self.done@ == before.done@.update(c, before.done@[c] - 1),
            self.marks == before.marks,
            self.fronts == before.fronts,
        ensures
            self.walk_wf(),
            forall|o: u64| #[trigger] self.counted()[c].contains(o) == (before.counted()[c].contains(o) && o != before.lists@[c][i]),
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.counted()[k] == before.counted()[k],
            self.counted().len() == SLAB_CLASSES,
    {
        lemma_take_removed(before.lists@[c], before.done@[c], i);
        self.lemma_counted_but(before, c);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// Takes the extent at `at` out of `class`'s free list, wherever on the list it is, and
    /// returns `at`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).serves(old(header), old(bytes), class),
            old(self).listed(class.id(), at),
        ensures
            r == at,
            final(bytes).kept(old(bytes)),
            final(self).moved(final(header), old(header), field::SLAB_HEADS + class.id()),
            extent_of(extent@, at, class.id(), old(header).id()),
            final(self).same_but_list(old(self), class.id()),
            forall|o: u64| #[trigger] final(self).listed(class.id(), o) == (old(self).listed(class.id(), o) && o != at),
            final(self).lists@[class.id()] == old(self).lists@[class.id()].remove(old(self).place(class.id(), at)),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    pub(super) fn unlink<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        class: Class,
        at: u64,
    ) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let ci = class.id();
            assert(self.class_wf(header, ci));
            assert(self.entry_wf(header.id(), ci, self.lists@[ci], self.place(ci, at)));
        }
        if at == self.heads[usize::from(class.0)] {
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let head = self.pop(bytes, header, class);
            #[cfg(verus_keep_ghost)]
            proof! {
                let ci = class.id();
                let list = old(self).lists@[ci];
                assert(list[old(self).place(ci, at)] == at);
                assert(list[0] == at);
                assert(old(self).place(ci, at) == 0);
                assert(list.drop_first() =~= list.remove(0));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            head
        } else {
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let it = self.unlink_inner(bytes, header, class, at);
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            it
        }
    }

    /// Takes the extent at `at`, not the first, out of `class`'s free list: the entry before it
    /// links to the one after, and that one back.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).serves(old(header), old(bytes), class),
            old(self).listed(class.id(), at),
            at != old(self).heads[class.id()],
        ensures
            r == at,
            final(bytes).kept(old(bytes)),
            final(self).moved(final(header), old(header), field::SLAB_HEADS + class.id()),
            extent_of(extent@, at, class.id(), old(header).id()),
            final(self).same_but_list(old(self), class.id()),
            forall|o: u64| #[trigger] final(self).listed(class.id(), o) == (old(self).listed(class.id(), o) && o != at),
            final(self).lists@[class.id()] == old(self).lists@[class.id()].remove(old(self).place(class.id(), at)),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves the links within their extents"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the list and its tokens are ghost: only the proofs read them and the header"
        )
    )]
    fn unlink_inner<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        class: Class,
        at: u64,
    ) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ci = class.id();
            let ghost list = self.lists@[ci];
            let ghost i = self.place(ci, at);
            assert(self.class_wf(header, ci));
            assert(self.entry_wf(header.id(), ci, list, i));
            lemma_sizes_rise(ci);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(i > 0);
            assert(self.entry_wf(header.id(), ci, list, i - 1));
            if i + 1 < list.len() {
                assert(self.entry_wf(header.id(), ci, list, i + 1));
            }
            assert(back(self.free@[(ci, at)]) == list[i - 1]) by {
                reveal(backs);
            }
            let tracked t = self.free.borrow_mut().tracked_remove((ci, at));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&t));
        let next = bytes.read_u64(at);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&t));
        let prev = bytes.read_u64(at + 8);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(t.at(at as int, 8) =~= t.bytes().take(8));
            assert(t.at(at + 8, 8) =~= t.bytes().subrange(8, 16));
            assert(next == next_of(list, i));
            assert(prev == list[i - 1]);
            assert(next != 0 <==> i + 1 < list.len());
            let tracked mut ta = self.free.borrow_mut().tracked_remove((ci, prev));
            let ghost old_a = ta.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut ta));
        bytes.write_u64(prev, next);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_u64();
            lemma_written_inside(old_a, 0, u64_bytes(next));
            lemma_written_outside(old_a, 0, u64_bytes(next), 8, 8);
            assert(ta.bytes().take(8) =~= ta.bytes().subrange(0, 8));
            assert(link(ta) == next);
            assert(back(ta) == back(old(self).free@[(ci, prev)]));
            self.free.borrow_mut().tracked_insert((ci, prev), ta);
        }
        if next != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert(list[i + 1] != list[i - 1]);
                let tracked mut tb = self.free.borrow_mut().tracked_remove((ci, next));
                let ghost old_b = tb.bytes();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut tb));
            bytes.write_u64(next + 8, prev);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_u64();
                lemma_written_inside(old_b, 8, u64_bytes(prev));
                lemma_written_outside(old_b, 8, u64_bytes(prev), 0, 8);
                assert(tb.bytes().take(8) =~= tb.bytes().subrange(0, 8));
                assert(old_b.take(8) =~= old_b.subrange(0, 8));
                assert(link(tb) == link(old(self).free@[(ci, next)]));
                assert(back(tb) == prev);
                self.free.borrow_mut().tracked_insert((ci, next), tb);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lists@ = self.lists@.update(ci, list.remove(i));
            assert(self.same_but_list(old(self), ci));
            self.lemma_unlinked(old(self), header, ci, i);
            self.lemma_others(old(self), header, ci);
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(header, k) by {
                if k != ci {
                    assert(self.class_wf(header, k));
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(t));
        at
    }

    /// Takes the extent at `at`, which the counts count, out of `class`'s free list, wherever on
    /// it it is: one fewer of the list is counted, and what is not counted stays.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).serves(old(header), old(bytes), class),
            old(self).walk_wf(),
            old(self).counted()[class.id()].contains(at),
        ensures
            r == at,
            final(bytes).kept(old(bytes)),
            final(self).moved(final(header), old(header), field::SLAB_HEADS + class.id()),
            extent_of(extent@, at, class.id(), old(header).id()),
            final(self).seen == old(self).seen,
            final(self).counts == old(self).counts,
            final(self).fronts == old(self).fronts,
            final(self).walk_wf(),
            final(self).counted().len() == SLAB_CLASSES,
            forall|k: int| 0 <= k < SLAB_CLASSES && k != class.id() ==> #[trigger] final(self).counted()[k] == old(self).counted()[k],
            forall|o: u64| #[trigger] final(self).counted()[class.id()].contains(o)
                == (old(self).counted()[class.id()].contains(o) && o != at),
    ))]
    pub(super) fn unlink_counted<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        class: Class,
        at: u64,
    ) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = class.id();
            assert(self.class_wf(old(header), c));
            lemma_take_place(self.lists@[c], self.done@[c], at);
            let ghost i = self.place(c, at);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let it = self.unlink(bytes, header, class, at);
        #[cfg(verus_keep_ghost)]
        proof! {
            let ghost unlinked = *self;
            self.done@ = self.done@.update(c, self.done@[c] - 1);
            self.lemma_recounted(&unlinked, header);
            self.lemma_unlinked_counted(old(self), c, i);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(span));
        it
    }
}
