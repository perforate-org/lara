//! Opening the slabs again: trusting what a store saved ([`Slabs::reopen`]), or reading every
//! free list and carved page back and taking their tokens ([`Slabs::check`]).

use super::super::bytes::Bytes;
use super::super::claims::{Claims, UNIT};
use super::super::header::{Header, PAGE, field};
#[cfg(verus_keep_ghost)]
use super::super::span::Span;
use super::counts::{Counts, Mark, Seen};
use super::fronts::Fronts;
use super::{Class, SLAB_CLASSES, Slabs};
#[cfg(verus_keep_ghost)]
use super::{
    back, backs, checking, extent_of, lemma_backs_same, lemma_page_divides, lemma_sizes_rise, link,
    next_of, size_of,
};
#[cfg(verus_keep_ghost)]
use crate::store::le::u64_of;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

#[cfg(verus_keep_ghost)]
verus! {

/// `list` is a free list of class `c` a store left in `contents`: extents past the header,
/// apart from each other and fewer than the memory has units, each naming the next and, but the
/// first, the one before.
#[verifier::opaque]
pub(crate) open spec fn lies(list: Seq<u64>, c: int, contents: Seq<u8>) -> bool {
    &&& list.len() < contents.len() / 16
    &&& forall|i: int| 0 <= i < list.len() ==> {
        let o = #[trigger] list[i];
        &&& o >= PAGE
        &&& o % 16 == 0
        &&& o + size_of(c) <= contents.len()
        &&& u64_of(contents.subrange(o as int, o + 8)) == next_of(list, i)
        &&& i > 0 ==> u64_of(contents.subrange(o + 8, o + 16)) == list[i - 1]
    }
    &&& forall|i: int, j: int| #![trigger list[i], list[j]]
        0 <= i < j < list.len() ==> list[i] + size_of(c) <= list[j] || list[j] + size_of(c) <= list[i]
}

/// No unit of the extents of class `c` on `list` is taken in `claims`.
pub(crate) open spec fn spared(claims: Claims, list: Seq<u64>, c: int) -> bool {
    forall|i: int, u: int| #![trigger list[i], claims.taken(u)]
        0 <= i < list.len() && list[i] / 16 <= u < (list[i] + size_of(c)) / 16 ==> !claims.taken(u)
}

/// What `lies` says of entry `i` of `list`, and of it and entry `j`.
proof fn lemma_lies(list: Seq<u64>, c: int, contents: Seq<u8>, i: int, j: int)
    requires
        lies(list, c, contents),
        0 <= i < list.len(),
        0 <= j < list.len(),
    ensures
        list.len() < contents.len() / 16,
        list[i] >= PAGE,
        list[i] % 16 == 0,
        list[i] + size_of(c) <= contents.len(),
        u64_of(contents.subrange(list[i] as int, list[i] + 8)) == next_of(list, i),
        i > 0 ==> u64_of(contents.subrange(list[i] + 8, list[i] + 16)) == list[i - 1],
        i != j ==> list[i] + size_of(c) <= list[j] || list[j] + size_of(c) <= list[i],
{
    reveal(lies);
    if i > j {
        assert(list[j] + size_of(c) <= list[i] || list[i] + size_of(c) <= list[j]);
    }
}

/// Where class `c` carves, `bump`, is as a store left it: nowhere, or past the header with
/// room for whole extents to the end of its page, which lies in a memory of `len` bytes.
pub(crate) open spec fn carves(bump: u64, c: int, len: nat) -> bool {
    bump != 0 ==> {
        &&& bump >= PAGE
        &&& bump % 16 == 0
        &&& (PAGE - bump % PAGE) % (size_of(c) as int) == 0
        &&& bump + (PAGE - bump % PAGE) <= len
    }
}

/// The units of the rest of the page class `c` carves from `bump`, if it carves.
pub(crate) open spec fn rest_of(bump: u64, u: int) -> bool {
    bump != 0 && bump / 16 <= u < (bump + (PAGE - bump % PAGE)) / 16
}

/// Unit `u` lies in an extent of class `c` on `list`.
#[verifier::opaque]
pub(crate) open spec fn covered(list: Seq<u64>, c: int, u: int) -> bool {
    exists|i: int| 0 <= i < list.len() && #[trigger] list[i] / 16 <= u < (list[i] + size_of(c)) / 16
}

/// No unit of the extents of class `c` on `list` from the `k`-th on is taken in `claims`.
#[verifier::opaque]
spec fn spared_from(claims: Claims, list: Seq<u64>, c: int, k: int) -> bool {
    forall|j: int, u: int| #![trigger list[j], claims.taken(u)]
        k <= j < list.len() && list[j] / 16 <= u < (list[j] + size_of(c)) / 16 ==> !claims.taken(u)
}

/// What `claims` took since `start` lies in the extents of `list`.
spec fn took_only(claims: Claims, start: Claims, list: Seq<u64>, c: int) -> bool {
    forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u) ==> start.taken(u) || covered(list, c, u)
}

/// Taking the extent at `o` after `list` took only the extents of `list` and it.
proof fn lemma_took_more(claims: Claims, before: Claims, start: Claims, list: Seq<u64>, c: int, o: u64)
    requires
        took_only(before, start, list, c),
        forall|u: int| 0 <= u < before.len() / 16 && #[trigger] claims.taken(u) ==> before.taken(u) || o / 16 <= u < (o + size_of(c)) / 16,
        before.len() == start.len(),
    ensures
        took_only(claims, start, list.push(o), c),
{
    reveal(covered);
    let l2 = list.push(o);
    assert(l2[list.len() as int] == o);
    assert forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u) implies start.taken(u) || covered(l2, c, u) by {
        if !before.taken(u) {
            assert(l2[list.len() as int] / 16 <= u < (l2[list.len() as int] + size_of(c)) / 16);
        } else if !start.taken(u) {
            let i = choose|i: int| 0 <= i < list.len() && #[trigger] list[i] / 16 <= u < (list[i] + size_of(c)) / 16;
            assert(l2[i] == list[i]);
        }
    }
}

/// Taking the `k`-th extent of `model` leaves the ones after it untaken.
proof fn lemma_spared_on(claims: Claims, before: Claims, model: Seq<u64>, c: int, k: int, contents: Seq<u8>)
    requires
        0 <= c < SLAB_CLASSES,
        0 <= k < model.len(),
        lies(model, c, contents),
        contents.len() == before.len(),
        spared_from(before, model, c, k),
        forall|u: int| 0 <= u < before.len() / 16 && #[trigger] claims.taken(u) ==> before.taken(u)
            || model[k] / 16 <= u < (model[k] + size_of(c)) / 16,
        model[k] + size_of(c) <= before.len(),
    ensures
        spared_from(claims, model, c, k + 1),
{
    reveal(spared_from);
    assert forall|j: int, u: int| #![trigger model[j], claims.taken(u)]
        k + 1 <= j < model.len() && model[j] / 16 <= u < (model[j] + size_of(c)) / 16 implies !claims.taken(u) by {
        lemma_lies(model, c, contents, j, k);
        lemma_lies(model, c, contents, k, j);
        assert(u < before.len() / 16) by (nonlinear_arith)
            requires u < (model[j] + size_of(c)) / 16, model[j] + size_of(c) <= before.len();
        if model[k] / 16 <= u < (model[k] + size_of(c)) / 16 {
            lemma_apart(model[j], model[k], c, u);
        }
        assert(!before.taken(u));
    }
}

/// Extents of class `c` at `a` and `b`, 16-byte aligned, that do not overlap have no unit in
/// common.
proof fn lemma_apart(a: u64, b: u64, c: int, u: int)
    requires
        0 <= c < SLAB_CLASSES,
        a % 16 == 0,
        b % 16 == 0,
        a + size_of(c) <= b || b + size_of(c) <= a,
        a / 16 <= u < (a + size_of(c)) / 16,
    ensures
        !(b / 16 <= u < (b + size_of(c)) / 16),
{
    lemma_page_divides(c);
    let n = size_of(c) as int;
    assert(!(b / 16 <= u < (b + n) / 16)) by (nonlinear_arith)
        requires a % 16 == 0, b % 16 == 0, n % 16 == 0, a + n <= b || b + n <= a, a / 16 <= u < (a + n) / 16;
}

/// Entry `j` of class `c`'s free list read so far: an extent taken in `claims`, whose token is
/// in `free`, of authority `id`, linked to the next entry.
spec fn walked_at(list: Seq<u64>, free: Map<(int, u64), Span>, claims: Claims, id: Loc, c: int, j: int) -> bool {
    let o = list[j];
    &&& o / 16 < claims.len() / 16
    &&& claims.taken(o as int / 16)
    &&& free.contains_key((c, o))
    &&& extent_of(free[(c, o)], o, c, id)
    &&& j + 1 < list.len() ==> link(free[(c, o)]) == list[j + 1]
}

/// Class `c`'s free list read so far: `list`'s extents are distinct and each entry is as
/// `walked_at` says.
#[verifier::opaque]
spec fn walked(list: Seq<u64>, free: Map<(int, u64), Span>, claims: Claims, id: Loc, c: int) -> bool {
    &&& list.no_duplicates()
    &&& forall|j: int| #![trigger list[j]] 0 <= j < list.len() ==> walked_at(list, free, claims, id, c, j)
    &&& backs(list, free, c)
}

/// Reading the extent at `o`, which the last extent links to, whose first unit `claims` took
/// and `before` had not, extends the list.
proof fn lemma_walk(
    list: Seq<u64>,
    free: Map<(int, u64), Span>,
    before: Claims,
    claims: Claims,
    id: Loc,
    c: int,
    o: u64,
    span: Span,
)
    requires
        walked(list, free, before, id, c),
        claims.grew(&before),
        o / 16 < before.len() / 16,
        !before.taken(o as int / 16),
        claims.taken(o as int / 16),
        list.len() > 0 ==> link(free[(c, list.last())]) == o,
        list.len() > 0 ==> back(span) == list.last(),
        extent_of(span, o, c, id),
    ensures
        walked(list.push(o), free.insert((c, o), span), claims, id, c),
{
    reveal(walked);
    let (l, f) = (list.push(o), free.insert((c, o), span));
    assert(!list.contains(o)) by {
        if list.contains(o) {
            let j = choose|j: int| 0 <= j < list.len() && list[j] == o;
            assert(before.taken(list[j] as int / 16));
        }
    }
    assert forall|j: int| #![trigger l[j]] 0 <= j < l.len() implies walked_at(l, f, claims, id, c, j) by {
        if j < list.len() {
            assert(l[j] == list[j]);
            assert(list[j] != o);
            assert(before.taken(list[j] as int / 16));
        }
    }
    assert(backs(l, f, c)) by {
        reveal(backs);
        assert forall|i: int| #![trigger l[i]] 0 < i < l.len() implies back(f[(c, l[i])]) == l[i - 1] by {
            assert(l[i - 1] == list[i - 1]);
            if i < list.len() {
                assert(l[i] == list[i]);
                assert(list[i] != o);
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// The slabs of a memory opened with nothing saved, read from the header and the free
    /// lists, taking from `claims` the token of every free extent and of the rest of every page
    /// being carved. `None` when a list names an extent twice, the header, or bytes held
    /// elsewhere, or a class carves from where its extents do not fit.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            checking(header, bytes, old(claims)),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(slabs) ==> slabs.wf(header),
    ))]
    pub(crate) fn check<M: Memory>(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
    ) -> Option<Self> {
        let mut slabs = Self::empty(Fronts::unread(), Seen::Some);
        let mut c: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= SLAB_CLASSES,
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                slabs.lists@.len() == SLAB_CLASSES,
                slabs.counts.wf(),
                forall|p: int| #[trigger] slabs.counts.entry(p) == 0,
                slabs.seen@ == Seq::new(SLAB_CLASSES as nat, |_c: int| Seen::Some),
                slabs.done@ == Seq::new(SLAB_CLASSES as nat, |_c: int| 0int),
                forall|k: int| 0 <= k < c ==> #[trigger] slabs.class_wf(header, k),
                forall|key: (int, u64)| #[trigger] slabs.free@.contains_key(key) ==> 0 <= key.0 < c,
                forall|k: int| #[trigger] slabs.carved@.contains_key(k) ==> 0 <= k < c,
            decreases SLAB_CLASSES - c,
        ))]
        while c < SLAB_CLASSES {
            if !slabs.check_class(bytes, header, claims, Class(c)) {
                return None;
            }
            c += 1;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(Seq::empty())))]
        let fronts = Fronts::check(bytes, header, claims);
        match fronts {
            Some(fronts) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost was = slabs;
                }
                slabs.fronts = fronts;
                #[cfg(verus_keep_ghost)]
                proof! {
                    slabs.lemma_same_classes(&was, header);
                }
                slabs.begin(header);
                Some(slabs)
            }
            None => None,
        }
    }

    /// Reads class `class`'s free list and carved page into the slabs, which hold nothing of it
    /// yet; false when they are not as [`Self::check`] needs.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            class.slab(),
            checking(header, bytes, old(claims)),
            old(self).lists@.len() == SLAB_CLASSES,
            forall|k: int| 0 <= k < class.id() ==> #[trigger] old(self).class_wf(header, k),
            forall|key: (int, u64)| #[trigger] old(self).free@.contains_key(key) ==> 0 <= key.0 < class.id(),
            forall|k: int| #[trigger] old(self).carved@.contains_key(k) ==> 0 <= k < class.id(),
        ensures
            final(claims).grew(old(claims)),
            final(self).lists@.len() == SLAB_CLASSES,
            final(self).counts == old(self).counts,
            final(self).seen == old(self).seen,
            final(self).done == old(self).done,
            r ==> forall|k: int| 0 <= k <= class.id() ==> #[trigger] final(self).class_wf(header, k),
            forall|key: (int, u64)| #[trigger] final(self).free@.contains_key(key) ==> 0 <= key.0 <= class.id(),
            forall|k: int| #[trigger] final(self).carved@.contains_key(k) ==> 0 <= k <= class.id(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn check_class<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        class: Class,
    ) -> bool {
        let c = class.0;
        let head = header.get(bytes, field::SLAB_HEADS + u64::from(c));
        let bump = header.get(bytes, field::SLAB_BUMPS + u64::from(c));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(Seq::empty())))]
        let listed = self.check_list(bytes, header, claims, class, head);
        if !listed {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost listed_state = *self;
        }
        let carved = self.check_carve(bytes, header, claims, class, bump);
        if !carved {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost carved_state = *self;
        }
        self.heads[usize::from(c)] = head;
        self.bumps[usize::from(c)] = bump;
        #[cfg(verus_keep_ghost)]
        proof! {
            let ci = c as int;
            assert forall|k: int| #![trigger self.lists@[k]] 0 <= k < ci implies {
                &&& self.heads[k] == before.heads[k]
                &&& self.bumps[k] == before.bumps[k]
                &&& self.lists@[k] == before.lists@[k]
                &&& self.carved@.contains_key(k) == before.carved@.contains_key(k)
                &&& self.carved@.contains_key(k) ==> self.carved@[k] == before.carved@[k]
            } by {
                assert(self.heads[k] == carved_state.heads[k]);
                assert(carved_state.heads[k] == listed_state.heads[k]);
                assert(listed_state.heads[k] == before.heads[k]);
                assert(listed_state.lists@[k] == before.lists@[k]);
                assert(carved_state.carved@.contains_key(k) == listed_state.carved@.contains_key(k));
            }
            assert forall|key: (int, u64)| 0 <= key.0 < ci implies {
                &&& #[trigger] self.free@.contains_key(key) == before.free@.contains_key(key)
                &&& self.free@.contains_key(key) ==> self.free@[key] == before.free@[key]
            } by {
                assert(listed_state.free@.contains_key(key) == before.free@.contains_key(key));
            }
            assert(self.lists@.len() == before.lists@.len());
            assert(self.same_below(&before, ci));
            self.lemma_below(&before, header, c as int);
            assert(self.class_wf(header, c as int)) by {
                let l = self.lists@[c as int];
                assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), c as int, l, i) by {
                }
            }
        }
        true
    }

    /// Reads class `class`'s free list, from `head`, into the slabs, taking each extent's token
    /// from `claims`; false when it names bytes held elsewhere or the header, or does not end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(model): Ghost<Seq<u64>>
        requires
            class.slab(),
            checking(header, bytes, old(claims)),
            old(self).lists@.len() == SLAB_CLASSES,
            forall|key: (int, u64)| #[trigger] old(self).free@.contains_key(key) ==> 0 <= key.0 < class.id(),
        ensures
            final(claims).grew(old(claims)),
            final(self).counts == old(self).counts,
            final(self).seen == old(self).seen,
            final(self).done == old(self).done,
            final(self).same_below(old(self), class.id()),
            final(self).heads == old(self).heads,
            final(self).bumps == old(self).bumps,
            final(self).carved == old(self).carved,
            forall|key: (int, u64)| #[trigger] final(self).free@.contains_key(key) ==> 0 <= key.0 <= class.id(),
            r ==> forall|u: int| 0 <= u < old(claims).len() / 16 && #[trigger] final(claims).taken(u) ==> old(claims).taken(u)
                || covered(final(self).lists@[class.id()], class.id(), u),
            lies(model, class.id(), bytes.contents()) && spared(*old(claims), model, class.id())
                && head == (if model.len() > 0 { model[0] } else { 0 })
                ==> r && final(self).lists@[class.id()] == model,
            r ==> {
                let l = final(self).lists@[class.id()];
                &&& l.no_duplicates()
                &&& head == (if l.len() > 0 { l[0] } else { 0 })
                &&& forall|i: int| #![trigger l[i]] 0 <= i < l.len() ==> final(self).entry_wf(header.id(), class.id(), l, i)
                &&& backs(l, final(self).free@, class.id())
            },
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the lists and their tokens are ghost: only the proofs read the header and write them"
        )
    )]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `is_multiple_of`"
    )]
    fn check_list<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        class: Class,
        head: u64,
    ) -> bool {
        let size = class.bytes();
        let limit = bytes.len() / UNIT;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ci = class.0 as int;
            let ghost mut list: Seq<u64> = Seq::empty();
            reveal(walked);
            assert(backs(list, self.free@, ci)) by {
                reveal(backs);
            }
        }
        let mut next = head;
        let mut prior: u64 = 0;
        let mut steps: u64 = 0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *claims;
            let ghost ok = lies(model, ci, bytes.contents()) && spared(start, model, ci)
                && head == (if model.len() > 0 { model[0] } else { 0 });
            lemma_page_divides(ci);
            bytes.lemma_contents();
            if ok {
                reveal(spared_from);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ci == class.id(),
                size == size_of(ci),
                0 <= ci < SLAB_CLASSES,
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                self.lists@ == old(self).lists@,
                self.heads == old(self).heads,
                self.bumps == old(self).bumps,
                self.carved == old(self).carved,
                forall|key: (int, u64)| 0 <= key.0 < ci ==> {
                    &&& #[trigger] self.free@.contains_key(key) == old(self).free@.contains_key(key)
                    &&& self.free@.contains_key(key) ==> self.free@[key] == old(self).free@[key]
                },
                forall|key: (int, u64)| #[trigger] self.free@.contains_key(key) ==> 0 <= key.0 <= ci,
                steps <= limit,
                list.len() == steps,
                steps == 0 ==> next == head,
                steps > 0 ==> list[0] == head,
                steps > 0 ==> link(self.free@[(ci, list[steps - 1])]) == next,
                steps > 0 ==> list[steps - 1] == prior,
                walked(list, self.free@, *claims, header.id(), ci),
                start == *old(claims),
                size_of(ci) % 16 == 0,
                limit == bytes.backed() / 16,
                ok == (lies(model, ci, bytes.contents()) && spared(start, model, ci)
                    && head == (if model.len() > 0 { model[0] } else { 0 })),
                claims.len() == start.len(),
                took_only(*claims, start, list, ci),
                ok ==> steps <= model.len(),
                ok ==> list == model.take(steps as int),
                ok ==> next == (if steps < model.len() { model[steps as int] } else { 0 }),
                ok ==> spared_from(*claims, model, ci, steps as int),
            decreases limit - steps,
        ))]
        while next != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                bytes.lemma_contents();
                if ok {
                    lemma_lies(model, ci, bytes.contents(), steps as int, steps as int);
                }
            }
            if steps == limit || next < PAGE || next % 16 != 0 {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *claims;
                lemma_page_divides(ci);
                if ok {
                    reveal(spared_from);
                    lemma_lies(model, ci, bytes.contents(), steps as int, steps as int);
                    let o = model[steps as int];
                    assert(o + size <= claims.len());
                    assert forall|u: int| next / 16 <= u < (next + size) / 16 implies !#[trigger] claims.taken(u) by {
                        assert(model[steps as int] == next);
                    }
                    assert(claims.fits(next as int, size as int));
                }
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let claimed = claims.claim(next, size);
            if !claimed {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                bytes.lemma_holds(&span, next as int, 8);
                bytes.lemma_holds(&span, next + 8, 8);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&span));
            let after = bytes.read_u64(next);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_sizes_rise(ci);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&span));
            let behind = bytes.read_u64(next + 8);
            if steps > 0 && behind != prior {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(span.at(next as int + 8, 8) =~= span.bytes().subrange(8, 16));
                assert(span.at(next as int, 8) =~= span.bytes().take(8));
                assert(next / 16 < (next + size) / 16);
                assert(claims.taken(next as int / 16) && !before.taken(next as int / 16));
                lemma_walk(list, self.free@, before, *claims, header.id(), ci, next, span);
                lemma_took_more(*claims, before, start, list, ci, next);
                if ok {
                    let k = steps as int;
                    assert(model.take(k + 1) =~= model.take(k).push(next));
                    lemma_lies(model, ci, bytes.contents(), k, k);
                    assert(after == next_of(model, k));
                    lemma_spared_on(*claims, before, model, ci, k, bytes.contents());
                }
                list = list.push(next);
                self.free.borrow_mut().tracked_insert((ci, next), span);
            }
            prior = next;
            next = after;
            steps += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                if steps < model.len() {
                    lemma_lies(model, ci, bytes.contents(), steps as int, steps as int);
                }
                assert(model.take(model.len() as int) =~= model);
            }
            reveal(walked);
            self.lists = Ghost(self.lists@.update(ci, list));
            let l = self.lists@[ci];
            assert(l == list);
            assert forall|i: int| #![trigger l[i]] 0 <= i < l.len() implies self.entry_wf(header.id(), ci, l, i) by {
            }
        }
        true
    }

    /// Reads where class `class` carves, `bump`, into the slabs, taking the token of the rest of
    /// its page from `claims`; false when the class's extents do not fit what is left of the page
    /// or its bytes are held elsewhere or are the header.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            class.slab(),
            checking(header, bytes, old(claims)),
            forall|k: int| #[trigger] old(self).carved@.contains_key(k) ==> 0 <= k < class.id(),
        ensures
            final(claims).grew(old(claims)),
            final(self).counts == old(self).counts,
            final(self).seen == old(self).seen,
            final(self).heads == old(self).heads,
            final(self).bumps == old(self).bumps,
            final(self).lists == old(self).lists,
            final(self).free == old(self).free,
            final(self).done == old(self).done,
            forall|k: int| k != class.id() ==> {
                &&& #[trigger] final(self).carved@.contains_key(k) == old(self).carved@.contains_key(k)
                &&& final(self).carved@.contains_key(k) ==> final(self).carved@[k] == old(self).carved@[k]
            },
            forall|u: int| 0 <= u < old(claims).len() / 16 && #[trigger] final(claims).taken(u)
                ==> old(claims).taken(u) || rest_of(bump, u),
            carves(bump, class.id(), bytes.backed())
                && (forall|u: int| rest_of(bump, u) ==> !#[trigger] old(claims).taken(u)) ==> r,
            r ==> {
                &&& (bump == 0 <==> !final(self).carved@.contains_key(class.id()))
                &&& bump != 0 ==> {
                    let rest = final(self).carved@[class.id()];
                    &&& rest.id() == header.id()
                    &&& rest.start() == bump
                    &&& rest.bytes().len() > 0
                    &&& rest.bytes().len() % size_of(class.id()) == 0
                    &&& rest.bytes().len() <= PAGE
                    &&& rest.end() % (PAGE as nat) == 0
                    &&& rest.end() <= u64::MAX
                    &&& bump >= PAGE
                }
            },
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the carved pages' tokens are ghost: only the proofs read the header and write them"
        )
    )]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `is_multiple_of`"
    )]
    fn check_carve<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        class: Class,
        bump: u64,
    ) -> bool {
        if bump == 0 {
            return true;
        }
        let rest = PAGE - bump % PAGE;
        if bump < PAGE || rest % class.bytes() != 0 {
            return false;
        }
        let len = bytes.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            bytes.lemma_contents();
            if carves(bump, class.id(), bytes.backed()) && (forall|u: int| rest_of(bump, u) ==> !#[trigger] claims.taken(u)) {
                lemma_page_divides(class.id());
                assert(rest % 16 == 0) by (nonlinear_arith) requires bump % 16 == 0, rest == 4096 - bump % 4096;
                assert forall|u: int| bump / 16 <= u < (bump + rest) / 16 implies !#[trigger] claims.taken(u) by {
                    assert(rest_of(bump, u));
                }
                assert(claims.fits(bump as int, rest as int));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let claimed = claims.claim(bump, rest);
        #[cfg(verus_keep_ghost)]
        proof! {
            if claimed {
                assert((bump + rest) % 4096 == 0) by (nonlinear_arith)
                    requires rest == 4096 - bump % 4096;
                assert(bump + rest <= len);
                self.carved.borrow_mut().tracked_insert(class.id(), span);
            }
        }
        claimed
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// The slabs of a store being reopened, given what the store saved of them: their heads and
    /// bumps are read back from the header.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<Slabs>
        requires
            saved.wf(header),
            bytes.serves(header.id()),
        ensures
            r.wf(header),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    pub(crate) fn reopen<M: Memory>(bytes: &Bytes<M>, header: &Header) -> Self {
        let mut heads = [0; 14];
        let mut bumps = [0; 14];
        let mut c: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= SLAB_CLASSES,
                saved.laid(header),
                bytes.serves(header.id()),
                forall|k: int| 0 <= k < c ==> #[trigger] heads[k] == saved.heads[k] && bumps[k] == saved.bumps[k],
            decreases SLAB_CLASSES - c,
        ))]
        while c < SLAB_CLASSES {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(saved.class_wf(header, c as int));
            }
            let head = header.get(bytes, field::SLAB_HEADS + u64::from(c));
            let bump = header.get(bytes, field::SLAB_BUMPS + u64::from(c));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(head == saved.heads[c as int] && bump == saved.bumps[c as int]);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost (h0, b0) = (heads, bumps);
            }
            heads[usize::from(c)] = head;
            bumps[usize::from(c)] = bump;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: int| 0 <= k < c + 1 implies #[trigger] heads[k] == saved.heads[k] && bumps[k] == saved.bumps[k] by {
                    if k < c {
                        assert(heads[k] == h0[k] && bumps[k] == b0[k]);
                    }
                }
            }
            c += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = saved;
            let tracked Slabs { lists: Ghost(lists), free: Tracked(free), carved: Tracked(carved), fronts: saved_fronts, .. } = saved;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(saved_fronts)))]
        let fronts = Fronts::reopen(header);
        #[cfg(verus_keep_ghost_body)]
        proof_with! {
            lists: Ghost(lists),
            free: Tracked(free),
            carved: Tracked(carved),
            done: Ghost(Seq::new(SLAB_CLASSES as nat, |_c: int| 0int))
        }
        let mut r = Self {
            heads,
            bumps,
            counts: Counts::new(),
            seen: [Seen::Some; 14],
            owed: [0; 14],
            walks: [0; 14],
            marks: [Mark::Unbegun; 14],
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            done: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            lists: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            free: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            carved: erased!(Tracked),
            fronts,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] r.class_wf(header, k) by {
                assert(s0.class_wf(header, k));
                assert(r.heads[k] == s0.heads[k]);
                assert(r.bumps[k] == s0.bumps[k]);
                assert(r.lists@ == s0.lists@);
                assert(r.free@ == s0.free@);
                assert(r.carved@ == s0.carved@);
                let l = r.lists@[k];
                assert forall|i: int| 0 <= i < l.len() implies #[trigger] r.entry_wf(header.id(), k, l, i) by {
                    assert(s0.entry_wf(header.id(), k, l, i));
                }
            }
        }
        r.begin(header);
        r
    }
}
