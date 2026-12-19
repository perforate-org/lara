//! The pages of each slab class whose extents leave bytes at the front of a page.
//!
//! Such a class carves its extents after the first `PAGE % size` bytes of a page, at least 16,
//! and those bytes link the class's pages into a list: the first eight hold the page before (its
//! offset, 0 for none) and the next eight the page after, and header field `SLAB_PAGES + c` the
//! first. A page joins the list when the class takes it and leaves when the slabs give it back,
//! all its extents free, with its front bytes: what they need to join the page's token again, and
//! a checked open finds them by the list.

use super::super::bytes::Bytes;
use super::super::claims::Claims;
#[cfg(verus_keep_ghost)]
use super::super::claims::{in_extents, in_unit, lemma_took_more, took_only};
use super::super::header::{Header, PAGE, field};
#[cfg(verus_keep_ghost)]
use super::super::le::{lemma_u64, u64_bytes, u64_of};
#[cfg(verus_keep_ghost)]
use super::super::pages::Pages;
#[cfg(verus_keep_ghost)]
use super::super::span::{
    Span, agrees, gather_lists, lemma_few, lemma_written_inside, lemma_written_outside, range,
    reach_at,
};
use super::{Class, SLAB_CLASSES};
#[cfg(verus_keep_ghost)]
use super::{checking, lemma_page_divides, lemma_prepended_has, link, next_of, size_of};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::GhostSubmap;

/// The pages of each class with front bytes, in the order their fronts link them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(crate) struct Fronts {
    /// Each class's pages, by offset, first to last.
    #[cfg(verus_keep_ghost)]
    lists: Ghost<Seq<Seq<u64>>>,
    /// The token of each listed page's front bytes, by class and page offset.
    #[cfg(verus_keep_ghost)]
    tokens: Tracked<Map<(int, u64), Span>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The bytes at the front of a page of class `c` that its extents leave: 0 when they tile it.
pub(crate) open spec fn front_of(c: int) -> nat {
    (PAGE as nat) % size_of(c)
}

/// The page before the `i`-th of `list`, or 0 before the first.
pub(crate) open spec fn back_of(list: Seq<u64>, i: int) -> u64 {
    if i > 0 { list[i - 1] } else { 0 }
}

/// The page a front's second eight bytes name: the next.
spec fn on(span: Span) -> u64 {
    u64_of(span.bytes().subrange(8, 16))
}

/// Front bytes, where any, are whole units of at least 16 bytes.
pub(super) proof fn lemma_front(c: int)
    requires
        0 <= c < SLAB_CLASSES,
    ensures
        front_of(c) % 16 == 0,
        front_of(c) < PAGE,
        front_of(c) != 0 ==> front_of(c) >= 16,
{
    lemma_page_divides(c);
}

/// The tokens `tokens` hold the front bytes of every page on `lists`, of authority `id`.
spec fn fronts_held(tokens: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, id: Loc) -> bool {
    &&& lists.len() == SLAB_CLASSES
    &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> (#[trigger] lists[c]).no_duplicates() && (front_of(c) == 0 ==> lists[c].len() == 0)
    &&& forall|c: int, i: int| #![trigger lists[c][i]] 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len()
        ==> front_held(tokens, id, c, lists[c][i], back_of(lists[c], i), next_of(lists[c], i))
}

/// The token `tokens` hold of the front bytes of page `p` of class `c`, of authority `id`,
/// links back to `back` and on to `next`.
spec fn front_held(tokens: Map<(int, u64), Span>, id: Loc, c: int, p: u64, back: u64, next: u64) -> bool {
    let t = tokens[(c, p)];
    &&& tokens.contains_key((c, p))
    &&& t.id() == id
    &&& p >= PAGE
    &&& p % PAGE == 0
    &&& t.start() == p
    &&& t.bytes().len() == front_of(c)
    &&& link(t) == back
    &&& on(t) == next
}

/// What gathering the front tokens `tokens` from `first` to `all` tells, as [`gather_lists`]
/// says it.
spec fn fronts_gathered(tokens: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, first: Map<nat, u8>, all: Map<nat, u8>) -> bool {
    &&& forall|c: int, i: int| 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len() ==> first.dom().disjoint(#[trigger] reach_at(tokens, lists, c, i))
    &&& forall|c: int, i: int, d: int, j: int| 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len() && 0 <= d < SLAB_CLASSES && 0 <= j < lists[d].len()
        && (c != d || i != j) ==> #[trigger] reach_at(tokens, lists, c, i).disjoint(#[trigger] reach_at(tokens, lists, d, j))
    &&& forall|c: int, i: int, a: nat| 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len() && #[trigger] reach_at(tokens, lists, c, i).contains(a)
        ==> all.dom().contains(a) && all[a] == tokens[(c, lists[c][i])].bytes()[a - tokens[(c, lists[c][i])].start()]
}

/// Each unit of the gathered fronts is new in `all`.
proof fn lemma_fronts_units(tokens: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, id: Loc, first: Map<nat, u8>, all: Map<nat, u8>)
    requires
        fronts_held(tokens, lists, id),
        fronts_gathered(tokens, lists, first, all),
    ensures
        forall|d: int, u: int| 0 <= d < SLAB_CLASSES && #[trigger] covered(lists[d], d, u)
            ==> all.dom().contains((16 * u) as nat) && !first.dom().contains((16 * u) as nat),
        forall|d: int, u: int, a: nat| 0 <= d < SLAB_CLASSES && #[trigger] covered(lists[d], d, u) && #[trigger] in_unit(u, a)
            ==> all.dom().contains(a) && !first.dom().contains(a),
{
    assert forall|d: int, u: int, a: nat| 0 <= d < SLAB_CLASSES && #[trigger] covered(lists[d], d, u) && #[trigger] in_unit(u, a)
        implies all.dom().contains(a) && !first.dom().contains(a) by {
        reveal(in_extents);
        let i = choose|i: int| 0 <= i < lists[d].len() && #[trigger] lists[d][i] / 16 <= u < (lists[d][i] + front_of(d)) / 16;
        let p = lists[d][i];
        assert(p % PAGE == 0);
        lemma_front(d);
        assert(p <= a < p + front_of(d)) by (nonlinear_arith)
            requires p / 16 <= u < (p + front_of(d)) / 16, p % 4096 == 0, front_of(d) % 16 == 0, 16 * u <= a < 16 * u + 16;
        assert(reach_at(tokens, lists, d, i).contains(a));
    }
    assert forall|d: int, u: int| 0 <= d < SLAB_CLASSES && #[trigger] covered(lists[d], d, u)
        implies all.dom().contains((16 * u) as nat) && !first.dom().contains((16 * u) as nat) by {
        reveal(in_extents);
        assert(u >= 0);
        assert(in_unit(u, (16 * u) as nat));
    }
}

/// Pages of two classes with fronts are distinct.
proof fn lemma_fronts_apart(tokens: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, id: Loc, first: Map<nat, u8>, all: Map<nat, u8>)
    requires
        fronts_held(tokens, lists, id),
        fronts_gathered(tokens, lists, first, all),
    ensures
        forall|c: int, d: int, i: int, j: int| #![trigger lists[c][i], lists[d][j]]
            0 <= c < d < SLAB_CLASSES && 0 <= i < lists[c].len() && 0 <= j < lists[d].len() ==> lists[c][i] != lists[d][j],
{
    assert forall|c: int, d: int, i: int, j: int| #![trigger lists[c][i], lists[d][j]]
        0 <= c < d < SLAB_CLASSES && 0 <= i < lists[c].len() && 0 <= j < lists[d].len() implies lists[c][i] != lists[d][j] by {
        lemma_front(c);
        lemma_front(d);
        assert(reach_at(tokens, lists, c, i).contains(lists[c][i] as nat));
        assert(reach_at(tokens, lists, c, i).disjoint(reach_at(tokens, lists, d, j)));
        if lists[c][i] == lists[d][j] {
            assert(reach_at(tokens, lists, d, j).contains(lists[c][i] as nat));
        }
    }
}

/// Entry `i` of class `c`'s pages lies within a memory of whole pages holding what `all` does,
/// its front naming the pages before and after it.
#[verifier::spinoff_prover]
proof fn lemma_front_entry(tokens: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, id: Loc, c: int, i: int, first: Map<nat, u8>, all: Map<nat, u8>, contents: Seq<u8>)
    requires
        0 <= c < SLAB_CLASSES,
        0 <= i < lists[c].len(),
        fronts_held(tokens, lists, id),
        fronts_gathered(tokens, lists, first, all),
        contents.len() % (PAGE as nat) == 0,
        agrees(all, contents),
    ensures
        ({
            let p = lists[c][i];
            &&& p + PAGE <= contents.len()
            &&& u64_of(contents.subrange(p as int, p + 8)) == back_of(lists[c], i)
            &&& u64_of(contents.subrange(p + 8, p + 16)) == next_of(lists[c], i)
        }),
{
    let len = contents.len();
    lemma_front(c);
    let p = lists[c][i];
    let t = tokens[(c, p)];
    assert(front_held(tokens, id, c, p, back_of(lists[c], i), next_of(lists[c], i)));
    assert(t.bytes().len() >= 16);
    assert(reach_at(tokens, lists, c, i).contains(p as nat));
    assert(p < len);
    assert(p + PAGE <= len) by (nonlinear_arith) requires p < len, p % 4096 == 0, len % 4096 == 0;
    assert forall|k: int| 0 <= k < 16 implies contents[p + k] == #[trigger] t.bytes()[k] by {
        assert(reach_at(tokens, lists, c, i).contains((p + k) as nat));
    }
    assert forall|k: int| 0 <= k < 8 implies #[trigger] contents.subrange(p as int, p + 8)[k] == t.bytes().take(8)[k] by {
        assert(contents[p + k] == t.bytes()[k]);
    }
    assert forall|k: int| 0 <= k < 8 implies #[trigger] contents.subrange(p + 8, p + 16)[k] == t.bytes().subrange(8, 16)[k] by {
        assert(contents[p + (8 + k)] == t.bytes()[8 + k]);
    }
    assert(contents.subrange(p as int, p + 8) =~= t.bytes().take(8));
    assert(contents.subrange(p + 8, p + 16) =~= t.bytes().subrange(8, 16));
}

/// Class `c` has fewer pages than the memory, of whole pages, has.
#[verifier::spinoff_prover]
proof fn lemma_front_few(list: Seq<u64>, len: nat)
    requires
        list.no_duplicates(),
        PAGE <= len,
        forall|i: int| 0 <= i < list.len() ==> #[trigger] list[i] >= PAGE && list[i] % PAGE == 0 && list[i] + PAGE <= len,
    ensures
        list.len() < len / (PAGE as nat),
{
    if list.len() > 0 {
        let pages = Seq::new(list.len(), |i: int| list[i] as int / 4096);
        assert(pages.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < j < list.len() implies pages[i] != pages[j] by {
                assert(list[i] != list[j]);
                assert(list[i] as int / 4096 != list[j] as int / 4096) by (nonlinear_arith)
                    requires list[i] != list[j], list[i] % 4096 == 0, list[j] % 4096 == 0;
            }
        }
        assert forall|i: int| 0 <= i < pages.len() implies 1 <= #[trigger] pages[i] < len / 4096 by {
            assert(1 <= list[i] as int / 4096 < len / 4096) by (nonlinear_arith)
                requires list[i] >= 4096, list[i] + 4096 <= len;
        }
        assert(1 <= len / 4096) by (nonlinear_arith) requires len >= 4096;
        lemma_few(pages, 1, len as int / 4096);
    } else {
        assert(len / 4096 >= 1) by (nonlinear_arith) requires len >= 4096;
    }
}

/// Class `c`'s pages lie as their list says in any memory of whole pages holding what `all`
/// does, and are untaken by claims that took nothing past page 0.
#[verifier::spinoff_prover]
proof fn lemma_front_left(tokens: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, id: Loc, c: int, first: Map<nat, u8>, all: Map<nat, u8>, contents: Seq<u8>, claims: Claims)
    requires
        0 <= c < SLAB_CLASSES,
        fronts_held(tokens, lists, id),
        fronts_gathered(tokens, lists, first, all),
        PAGE <= contents.len() && contents.len() % (PAGE as nat) == 0,
        agrees(all, contents),
        claims.len() == contents.len(),
        forall|u: int| 0 <= u < claims.len() / 16 && #[trigger] claims.taken(u) ==> u < 256,
    ensures
        lies(lists[c], c, contents),
        spared_from(claims, lists[c], c, 0),
{
    let list = lists[c];
    let len = contents.len();
    lemma_front(c);
    assert forall|i: int| 0 <= i < list.len() implies {
        let p = #[trigger] list[i];
        &&& p >= PAGE
        &&& p % PAGE == 0
        &&& p + PAGE <= len
        &&& u64_of(contents.subrange(p as int, p + 8)) == back_of(list, i)
        &&& u64_of(contents.subrange(p + 8, p + 16)) == next_of(list, i)
    } by {
        assert(lists[c][i] == list[i]);
        lemma_front_entry(tokens, lists, id, c, i, first, all, contents);
    }
    lemma_front_few(list, len);
    reveal(lies);
    reveal(spared_from);
    assert forall|j: int, u: int| #![trigger list[j], claims.taken(u)]
        0 <= j < list.len() && list[j] / 16 <= u < (list[j] + front_of(c)) / 16 implies !claims.taken(u) by {
        assert(256 <= u < len / 16) by (nonlinear_arith)
            requires list[j] / 16 <= u < (list[j] + front_of(c)) / 16, list[j] >= 4096, front_of(c) < 4096,
                list[j] + 4096 <= len;
    }
}

impl Fronts {
    /// Entry `i` of `list`, class `c`'s pages, is a page whose front's token is held and names
    /// the pages before and after it.
    closed spec fn entry_wf(&self, id: Loc, c: int, list: Seq<u64>, i: int) -> bool {
        let p = list[i];
        let t = self.tokens@[(c, p)];
        &&& p >= PAGE
        &&& p % PAGE == 0
        &&& p <= u64::MAX - PAGE
        &&& self.tokens@.contains_key((c, p))
        &&& t.id() == id
        &&& t.start() == p
        &&& t.bytes().len() == front_of(c)
        &&& link(t) == back_of(list, i)
        &&& on(t) == next_of(list, i)
    }

    /// Class `c`'s pages agree with their fronts and the header: none for a class whose extents
    /// tile a page.
    closed spec fn class_wf(&self, header: &Header, c: int) -> bool {
        let list = self.lists@[c];
        &&& header.value(field::SLAB_PAGES + c) == (if list.len() > 0 { list[0] } else { 0 })
        &&& front_of(c) == 0 ==> list.len() == 0
        &&& list.no_duplicates()
        &&& forall|i: int| #![trigger list[i]] 0 <= i < list.len() ==> self.entry_wf(header.id(), c, list, i)
    }

    /// Every class's pages agree with their fronts and the header.
    pub(crate) closed spec fn wf(&self, header: &Header) -> bool {
        &&& self.lists@.len() == SLAB_CLASSES
        &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] self.class_wf(header, c)
    }

    /// The header's field naming class `c`'s first page with front bytes is 0, or the start of
    /// a page past the header's, of those minted.
    pub(crate) proof fn lemma_field<M: Memory>(tracked &self, header: &Header, tracked pages: &mut Pages, tracked bytes: &Bytes<M>, c: int)
        requires
            self.wf(header),
            old(pages).wf(header, bytes),
            0 <= c < SLAB_CLASSES,
        ensures
            final(pages).wf(header, bytes),
            final(pages).spare() == old(pages).spare(),
            final(pages).free_list() == old(pages).free_list(),
            ({
                let p = header.value(field::SLAB_PAGES + c);
                &&& p == 0 || (PAGE <= p < header.value(field::MINTED as int) * PAGE)
                &&& p % PAGE == 0
            }),
    {
        assert(self.class_wf(header, c));
        let list = self.lists@[c];
        if list.len() > 0 {
            assert(self.entry_wf(header.id(), c, list, 0));
            let tracked t = self.tokens.borrow().tracked_borrow((c, list[0]));
            pages.lemma_minted(header, bytes, t);
        }
    }

    /// Gives the token of every page's front bytes to `into`, which held none of their bytes.
    /// Any memory, of whole pages, holding what `into` then holds holds the fronts, for claims
    /// that took nothing past page 0.
    #[verifier::spinoff_prover]
    pub(crate) proof fn gather(tracked self, header: &Header, tracked into: &mut GhostSubmap<nat, u8>)
        requires
            self.wf(header),
            old(into).id() == header.id(),
        ensures
            final(into).id() == old(into).id(),
            forall|a: nat| #[trigger] old(into)@.dom().contains(a)
                ==> final(into)@.dom().contains(a) && final(into)@[a] == old(into)@[a],
            forall|d: int, u: int| 0 <= d < SLAB_CLASSES && #[trigger] covered(self.lists()[d], d, u)
                ==> final(into)@.dom().contains((16 * u) as nat) && !old(into)@.dom().contains((16 * u) as nat),
            forall|d: int, u: int, a: nat| 0 <= d < SLAB_CLASSES && #[trigger] covered(self.lists()[d], d, u) && #[trigger] in_unit(u, a)
                ==> final(into)@.dom().contains(a) && !old(into)@.dom().contains(a),
            forall|contents: Seq<u8>, claims: Claims| PAGE <= contents.len() && contents.len() % (PAGE as nat) == 0 && agrees(final(into)@, contents)
                && claims.len() == contents.len()
                && (forall|u: int| 0 <= u < claims.len() / 16 && #[trigger] claims.taken(u) ==> u < 256)
                ==> #[trigger] left(self.lists(), header, contents, claims),
    {
        let ghost (lists, tokens, id) = (self.lists@, self.tokens@, header.id());
        assert forall|c: int| 0 <= c < SLAB_CLASSES implies (#[trigger] lists[c]).no_duplicates() && (front_of(c) == 0 ==> lists[c].len() == 0) by {
            assert(self.class_wf(header, c));
        }
        assert forall|c: int, i: int| #![trigger lists[c][i]] 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len()
            implies front_held(tokens, id, c, lists[c][i], back_of(lists[c], i), next_of(lists[c], i)) by {
            assert(self.class_wf(header, c));
            assert(self.entry_wf(id, c, lists[c], i));
        }
        assert(fronts_held(tokens, lists, id));
        let ghost first = into@;
        let tracked Fronts { tokens: map, .. } = self;
        let tracked map = map.get();
        gather_lists(map, lists, SLAB_CLASSES as int, into);
        let ghost all = into@;
        assert(fronts_gathered(tokens, lists, first, all));
        lemma_fronts_units(tokens, lists, id, first, all);
        lemma_fronts_apart(tokens, lists, id, first, all);
        assert forall|contents: Seq<u8>, claims: Claims| PAGE <= contents.len() && contents.len() % (PAGE as nat) == 0 && agrees(all, contents)
            && claims.len() == contents.len()
            && (forall|u: int| 0 <= u < claims.len() / 16 && #[trigger] claims.taken(u) ==> u < 256)
            implies #[trigger] left(lists, header, contents, claims) by {
            assert forall|c: int| 0 <= c < SLAB_CLASSES implies {
                &&& lies(#[trigger] lists[c], c, contents)
                &&& spared_from(claims, lists[c], c, 0)
                &&& header.value(field::SLAB_PAGES + c) == (if lists[c].len() > 0 { lists[c][0] } else { 0 })
            } by {
                assert(self.class_wf(header, c));
                lemma_front_left(tokens, lists, id, c, first, all, contents, claims);
            }
        }
    }

    /// Every class's pages with front bytes, in order.
    pub(crate) closed spec fn lists(&self) -> Seq<Seq<u64>> {
        self.lists@
    }

    /// Whether unit `u` lies in front bytes the fronts hold.
    pub(crate) closed spec fn covers(&self, u: int) -> bool {
        exists|k: int| 0 <= k < SLAB_CLASSES && covered(#[trigger] self.lists@[k], k, u)
    }

    /// What [`Self::covers`] says.
    pub(crate) proof fn lemma_covers(&self, u: int)
        ensures
            self.covers(u) == exists|k: int| 0 <= k < SLAB_CLASSES && #[trigger] covered(self.lists()[k], k, u),
    {
        if self.covers(u) {
            let k = choose|k: int| 0 <= k < SLAB_CLASSES && covered(#[trigger] self.lists@[k], k, u);
            assert(covered(self.lists()[k], k, u));
        }
        if exists|k: int| 0 <= k < SLAB_CLASSES && #[trigger] covered(self.lists()[k], k, u) {
            let k = choose|k: int| 0 <= k < SLAB_CLASSES && #[trigger] covered(self.lists()[k], k, u);
            assert(covered(self.lists@[k], k, u));
        }
    }

    /// Whether `page` is one of class `c`'s pages.
    pub(crate) closed spec fn holds(&self, c: int, page: u64) -> bool {
        self.lists@[c].contains(page)
    }

    /// Whether the classes other than `c` have the pages they have in `before`.
    #[verifier::opaque]
    pub(crate) closed spec fn others(&self, before: &Fronts, c: int) -> bool {
        forall|k: int, q: u64| k != c ==> #[trigger] self.holds(k, q) == before.holds(k, q)
    }

    /// What [`Self::others`] says.
    pub(crate) proof fn lemma_others_hold(&self, before: &Fronts, c: int)
        requires
            self.others(before, c),
        ensures
            forall|k: int, q: u64| k != c ==> #[trigger] self.holds(k, q) == before.holds(k, q),
    {
        reveal(Fronts::others);
    }

    /// The fronts stay well formed under a header whose pages' fields are the same.
    pub(crate) proof fn lemma_keeps(&self, a: &Header, b: &Header)
        requires
            self.wf(a),
            b.id() == a.id(),
            forall|f: int| field::SLAB_PAGES <= f < field::SLAB_PAGES + SLAB_CLASSES ==> #[trigger] b.value(f) == a.value(f),
        ensures
            self.wf(b),
    {
        assert forall|c: int| 0 <= c < SLAB_CLASSES implies #[trigger] self.class_wf(b, c) by {
            assert(self.class_wf(a, c));
            assert(b.value(field::SLAB_PAGES + c) == a.value(field::SLAB_PAGES + c));
        }
    }

    /// A page of class `c` is a page past the header that a whole page fits after.
    pub(crate) proof fn lemma_held(&self, header: &Header, c: int, page: u64)
        requires
            self.wf(header),
            0 <= c < SLAB_CLASSES,
            self.holds(c, page),
        ensures
            page >= PAGE,
            page % PAGE == 0,
            page <= u64::MAX - PAGE,
            front_of(c) > 0,
    {
        assert(self.class_wf(header, c));
        let list = self.lists@[c];
        let i = choose|i: int| 0 <= i < list.len() && list[i] == page;
        assert(self.entry_wf(header.id(), c, list, i));
    }

    /// A page on class `c`'s list is minted.
    pub(crate) proof fn lemma_held_minted<M: Memory>(tracked &self, header: &Header, tracked pages: &mut Pages, tracked bytes: &Bytes<M>, c: int, page: u64)
        requires
            self.wf(header),
            old(pages).wf(header, bytes),
            0 <= c < SLAB_CLASSES,
            self.holds(c, page),
        ensures
            final(pages).wf(header, bytes),
            final(pages).spare() == old(pages).spare(),
            final(pages).free_list() == old(pages).free_list(),
            page / PAGE < header.value(field::MINTED as int),
    {
        assert(self.class_wf(header, c));
        let list = self.lists@[c];
        let i = choose|i: int| 0 <= i < list.len() && list[i] == page;
        assert(self.entry_wf(header.id(), c, list, i));
        let tracked t = self.tokens.borrow().tracked_borrow((c, page));
        pages.lemma_minted(header, bytes, t);
    }

    /// Where `page` is on class `c`'s list: its entry and those beside it are well formed and
    /// are other pages, and the header names the first of the list.
    #[verifier::spinoff_prover]
    proof fn lemma_at(&self, header: &Header, c: int, page: u64) -> (i: int)
        requires
            self.wf(header),
            0 <= c < SLAB_CLASSES,
            self.holds(c, page),
        ensures
            0 <= i < self.lists@[c].len(),
            self.lists@[c][i] == page,
            self.entry_wf(header.id(), c, self.lists@[c], i),
            i > 0 ==> self.entry_wf(header.id(), c, self.lists@[c], i - 1) && self.lists@[c][i - 1] != page,
            i + 1 < self.lists@[c].len() ==> {
                &&& self.entry_wf(header.id(), c, self.lists@[c], i + 1)
                &&& self.lists@[c][i + 1] != page
                &&& i > 0 ==> self.lists@[c][i + 1] != self.lists@[c][i - 1]
            },
            header.value(field::SLAB_PAGES + c) == self.lists@[c][0],
            front_of(c) > 0,
    {
        assert(self.class_wf(header, c));
        let list = self.lists@[c];
        let i = choose|i: int| 0 <= i < list.len() && list[i] == page;
        assert(self.entry_wf(header.id(), c, list, i));
        if i > 0 {
            assert(self.entry_wf(header.id(), c, list, i - 1));
        }
        if i + 1 < list.len() {
            assert(self.entry_wf(header.id(), c, list, i + 1));
        }
        i
    }

    /// After entry `i` of class `c`'s list left it, as [`Self::lemma_unlinked`] has it, with
    /// the header naming the list's first page and nothing else changed, the fronts are well
    /// formed, the class has the pages it had but that one, and the others theirs.
    #[verifier::spinoff_prover]
    proof fn lemma_left(&self, before: &Fronts, mid: &Header, header: &Header, c: int, i: int)
        requires
            before.wf(mid),
            0 <= c < SLAB_CLASSES,
            0 <= i < before.lists@[c].len(),
            header.id() == mid.id(),
            self.lists@ == before.lists@.update(c, before.lists@[c].remove(i)),
            forall|key: (int, u64)|
                key.0 != c || (key.1 != before.lists@[c][i] && key.1 != back_of(before.lists@[c], i) && key.1 != next_of(
                    before.lists@[c],
                    i,
                )) ==> {
                    &&& #[trigger] self.tokens@.contains_key(key) == before.tokens@.contains_key(key)
                    &&& self.tokens@.contains_key(key) ==> self.tokens@[key] == before.tokens@[key]
                },
            i > 0 ==> {
                let p = before.lists@[c][i - 1];
                &&& self.tokens@.contains_key((c, p))
                &&& self.tokens@[(c, p)].id() == before.tokens@[(c, p)].id()
                &&& self.tokens@[(c, p)].start() == before.tokens@[(c, p)].start()
                &&& self.tokens@[(c, p)].bytes().len() == before.tokens@[(c, p)].bytes().len()
                &&& link(self.tokens@[(c, p)]) == link(before.tokens@[(c, p)])
                &&& on(self.tokens@[(c, p)]) == next_of(before.lists@[c], i)
            },
            i + 1 < before.lists@[c].len() ==> {
                let p = before.lists@[c][i + 1];
                &&& self.tokens@.contains_key((c, p))
                &&& self.tokens@[(c, p)].id() == before.tokens@[(c, p)].id()
                &&& self.tokens@[(c, p)].start() == before.tokens@[(c, p)].start()
                &&& self.tokens@[(c, p)].bytes().len() == before.tokens@[(c, p)].bytes().len()
                &&& link(self.tokens@[(c, p)]) == back_of(before.lists@[c], i)
                &&& on(self.tokens@[(c, p)]) == on(before.tokens@[(c, p)])
            },
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c
                ==> #[trigger] header.value(field::SLAB_PAGES + k) == mid.value(field::SLAB_PAGES + k),
            header.value(field::SLAB_PAGES + c) == (if i == 0 {
                next_of(before.lists@[c], i)
            } else {
                mid.value(field::SLAB_PAGES + c)
            }),
        ensures
            self.wf(header),
            forall|p: u64| #[trigger] self.holds(c, p) == (before.holds(c, p) && p != before.lists@[c][i]),
            self.others(before, c),
    {
        let list = before.lists@[c];
        let l = list.remove(i);
        assert(before.class_wf(mid, c));
        assert(self.lists@[c] == l);
        assert forall|p: u64| p != list[i] && p != back_of(list, i) && p != next_of(list, i) implies {
            &&& #[trigger] self.tokens@.contains_key((c, p)) == before.tokens@.contains_key((c, p))
            &&& self.tokens@.contains_key((c, p)) ==> self.tokens@[(c, p)] == before.tokens@[(c, p)]
        } by {}
        self.lemma_unlinked(before, mid.id(), c, i);
        Self::lemma_removed(list, i);
        assert forall|p: u64| #[trigger] self.holds(c, p) == (before.holds(c, p) && p != list[i]) by {
            Self::lemma_removed_holds(list, i, p);
        }
        assert(header.value(field::SLAB_PAGES + c) == (if l.len() > 0 { l[0] } else { 0 })) by {
            if i == 0 && l.len() > 0 {
                assert(l[0] == list[1]);
            } else if l.len() > 0 {
                assert(l[0] == list[0]);
            }
        }
        assert(front_of(c) == 0 ==> l.len() == 0);
        assert(self.class_wf(header, c));
        assert forall|k: int| k != c implies #[trigger] self.lists@[k] == before.lists@[k] by {}
        self.lemma_others(before, mid, header, c);
    }

    /// Classes other than `c` stay well formed when their lists, tokens and fields do.
    #[verifier::spinoff_prover]
    proof fn lemma_others(&self, before: &Fronts, mid: &Header, header: &Header, c: int)
        requires
            before.wf(mid),
            header.id() == mid.id(),
            self.lists@.len() == SLAB_CLASSES,
            forall|k: int| k != c ==> #[trigger] self.lists@[k] == before.lists@[k],
            forall|key: (int, u64)| key.0 != c ==> {
                &&& #[trigger] self.tokens@.contains_key(key) == before.tokens@.contains_key(key)
                &&& self.tokens@.contains_key(key) ==> self.tokens@[key] == before.tokens@[key]
            },
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c
                ==> #[trigger] header.value(field::SLAB_PAGES + k) == mid.value(field::SLAB_PAGES + k),
            self.class_wf(header, c),
        ensures
            self.wf(header),
            self.others(before, c),
    {
        assert(self.others(before, c)) by {
            reveal(Fronts::others);
            assert forall|k: int, q: u64| k != c implies #[trigger] self.holds(k, q) == before.holds(k, q) by {
                assert(self.lists@[k] == before.lists@[k]);
            }
        }
        assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(header, k) by {
            if k != c {
                assert(before.class_wf(mid, k));
                let lk = self.lists@[k];
                assert forall|j: int| 0 <= j < lk.len() implies #[trigger] self.entry_wf(header.id(), k, lk, j) by {
                    assert(before.entry_wf(mid.id(), k, lk, j));
                    assert(self.tokens@.contains_key((k, lk[j])) == before.tokens@.contains_key((k, lk[j])));
                    assert(self.tokens@[(k, lk[j])] == before.tokens@[(k, lk[j])]);
                }
            }
        }
    }

    /// Removing entry `i` of a list without duplicates leaves one without.
    proof fn lemma_removed(list: Seq<u64>, i: int)
        requires
            list.no_duplicates(),
            0 <= i < list.len(),
        ensures
            list.remove(i).no_duplicates(),
    {
        let l = list.remove(i);
        assert forall|a: int, b: int| 0 <= a < b < l.len() implies l[a] != l[b] by {
            let a0 = if a < i { a } else { a + 1 };
            let b0 = if b < i { b } else { b + 1 };
            assert(l[a] == list[a0] && l[b] == list[b0]);
        }
    }

    /// Removing entry `i` of a list without duplicates removes its value alone.
    proof fn lemma_removed_holds(list: Seq<u64>, i: int, p: u64)
        requires
            list.no_duplicates(),
            0 <= i < list.len(),
        ensures
            list.remove(i).contains(p) == (list.contains(p) && p != list[i]),
    {
        let l = list.remove(i);
        if list.contains(p) && p != list[i] {
            let j = choose|j: int| 0 <= j < list.len() && list[j] == p;
            if j < i {
                assert(l[j] == p);
            } else {
                assert(l[j - 1] == p);
            }
        }
        if l.contains(p) {
            let j = choose|j: int| 0 <= j < l.len() && l[j] == p;
            let j0 = if j < i { j } else { j + 1 };
            assert(list[j0] == p);
        }
    }

    /// After entry `i` of class `c`'s list leaves it, the pages before and after it naming each
    /// other and the rest unchanged, every entry of the shorter list is well formed.
    #[verifier::spinoff_prover]
    proof fn lemma_unlinked(&self, before: &Fronts, id: Loc, c: int, i: int)
        requires
            0 <= i < before.lists@[c].len(),
            before.lists@[c].no_duplicates(),
            forall|j: int| #![trigger before.lists@[c][j]] 0 <= j < before.lists@[c].len()
                ==> before.entry_wf(id, c, before.lists@[c], j),
            self.lists@[c] == before.lists@[c].remove(i),
            forall|p: u64| p != before.lists@[c][i] && p != back_of(before.lists@[c], i) && p != next_of(before.lists@[c], i) ==> {
                &&& #[trigger] self.tokens@.contains_key((c, p)) == before.tokens@.contains_key((c, p))
                &&& self.tokens@.contains_key((c, p)) ==> self.tokens@[(c, p)] == before.tokens@[(c, p)]
            },
            i > 0 ==> {
                let p = before.lists@[c][i - 1];
                &&& self.tokens@.contains_key((c, p))
                &&& self.tokens@[(c, p)].id() == before.tokens@[(c, p)].id()
                &&& self.tokens@[(c, p)].start() == before.tokens@[(c, p)].start()
                &&& self.tokens@[(c, p)].bytes().len() == before.tokens@[(c, p)].bytes().len()
                &&& link(self.tokens@[(c, p)]) == link(before.tokens@[(c, p)])
                &&& on(self.tokens@[(c, p)]) == next_of(before.lists@[c], i)
            },
            i + 1 < before.lists@[c].len() ==> {
                let p = before.lists@[c][i + 1];
                &&& self.tokens@.contains_key((c, p))
                &&& self.tokens@[(c, p)].id() == before.tokens@[(c, p)].id()
                &&& self.tokens@[(c, p)].start() == before.tokens@[(c, p)].start()
                &&& self.tokens@[(c, p)].bytes().len() == before.tokens@[(c, p)].bytes().len()
                &&& link(self.tokens@[(c, p)]) == back_of(before.lists@[c], i)
                &&& on(self.tokens@[(c, p)]) == on(before.tokens@[(c, p)])
            },
        ensures
            forall|j: int| #![trigger self.lists@[c][j]] 0 <= j < self.lists@[c].len()
                ==> self.entry_wf(id, c, self.lists@[c], j),
    {
        let list = before.lists@[c];
        let l = self.lists@[c];
        assert forall|j: int| #![trigger l[j]] 0 <= j < l.len() implies self.entry_wf(id, c, l, j) by {
            let j0 = if j < i { j } else { j + 1 };
            assert(l[j] == list[j0]);
            assert(before.entry_wf(id, c, list, j0));
            assert(list[j0] != list[i]);
            if j + 1 < i || j > i {
                assert(list[j0] != back_of(list, i)) by {
                    if i > 0 {
                        assert(j0 != i - 1);
                    }
                }
                assert(list[j0] != next_of(list, i)) by {
                    if i + 1 < list.len() {
                        assert(j0 != i + 1);
                    }
                }
                let p = list[j0];
                assert(self.tokens@.contains_key((c, p)) == before.tokens@.contains_key((c, p)));
                assert(self.tokens@[(c, p)] == before.tokens@[(c, p)]);
                assert(next_of(l, j) == next_of(list, j0));
                assert(back_of(l, j) == back_of(list, j0));
            } else if j + 1 == i {
                assert(next_of(l, j) == next_of(list, i));
                assert(back_of(l, j) == back_of(list, j0));
            } else {
                assert(back_of(l, j) == back_of(list, i));
                assert(next_of(l, j) == next_of(list, j0));
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fronts {
    /// No class with a page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            forall|f: int| field::SLAB_PAGES <= f < field::SLAB_PAGES + SLAB_CLASSES ==> #[trigger] header.value(f) == 0,
        ensures
            r.wf(header),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proofs read the header")
    )]
    pub(crate) fn format(header: &Header) -> Self {
        let r = Self::empty();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|c: int| 0 <= c < SLAB_CLASSES implies #[trigger] r.class_wf(header, c) by {
                assert(r.lists@[c] == Seq::<u64>::empty());
                assert(header.value(field::SLAB_PAGES + c) == 0);
            }
        }
        r
    }

    /// No pages in any class.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.lists@ == Seq::new(SLAB_CLASSES as nat, |_c: int| Seq::<u64>::empty()),
            r.tokens@ == Map::<(int, u64), Span>::empty(),
    ))]
    fn empty() -> Self {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {
            lists: Ghost(Seq::new(SLAB_CLASSES as nat, |_c: int| Seq::empty())),
            tokens: Tracked(Map::tracked_empty())
        }
        Self {
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            lists: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            tokens: erased!(Tracked),
        }
    }

    /// Fronts to be replaced by those a check reads.
    pub(crate) fn unread() -> Self {
        Self::empty()
    }

    /// The fronts of a store being reopened, given what the store saved of them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<Fronts>
        requires
            saved.wf(header),
        ensures
            r.wf(header),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proofs read the header")
    )]
    pub(crate) fn reopen(header: &Header) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = saved;
            let tracked Fronts { lists: Ghost(lists), tokens: Tracked(tokens) } = saved;
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {lists: Ghost(lists), tokens: Tracked(tokens)}
        let r = Self {
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            lists: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            tokens: erased!(Tracked),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|c: int| 0 <= c < SLAB_CLASSES implies #[trigger] r.class_wf(header, c) by {
                assert(s0.class_wf(header, c));
                let l = r.lists@[c];
                assert forall|i: int| 0 <= i < l.len() implies #[trigger] r.entry_wf(header.id(), c, l, i) by {
                    assert(s0.entry_wf(header.id(), c, l, i));
                }
            }
        }
        r
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fronts {
    /// Puts `page`, which `class` takes and whose front's token is `front`, first in the class's
    /// list.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(front): Tracked<Span>
        requires
            old(self).wf(old(header)),
            old(header).wf(),
            old(bytes).serves(old(header).id()),
            class.slab(),
            front_of(class.id()) > 0,
            front.id() == old(header).id(),
            front.start() == page,
            front.bytes().len() == front_of(class.id()),
            page >= PAGE,
            page % PAGE == 0,
            page <= u64::MAX - PAGE,
        ensures
            final(bytes).kept(old(bytes)),
            final(header).wf(),
            final(self).wf(final(header)),
            final(header).same_but(old(header), field::SLAB_PAGES + class.id()),
            forall|k: int, q: u64| #[trigger] final(self).holds(k, q)
                == (old(self).holds(k, q) || (k == class.id() && q == page)),
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves the front's second word lies within the page"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the lists hold the page and nothing else new"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the lists and their tokens are ghost: only the proofs read them"
        )
    )]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
    pub(crate) fn link<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        class: Class,
        page: u64,
    ) {
        let f = field::SLAB_PAGES + u64::from(class.0);
        let head = header.get(bytes, f);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = class.id();
            let ghost list = self.lists@[c];
            let ghost before = *header;
            let tracked mut front = front;
            lemma_front(c);
            assert(self.class_wf(header, c));
            if list.contains(page) {
                let j = choose|j: int| 0 <= j < list.len() && list[j] == page;
                assert(self.entry_wf(header.id(), c, list, j));
                front.disjoint(self.tokens.borrow().tracked_borrow((c, page)));
            }
            if list.len() > 0 {
                assert(self.entry_wf(header.id(), c, list, 0));
            }
            let ghost was = front.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut front));
        bytes.write_u64(page, 0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_u64();
            let ghost mid = front.bytes();
            lemma_written_inside(was, 0, u64_bytes(0));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut front));
        bytes.write_u64(page + 8, head);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_written_inside(mid, 8, u64_bytes(head));
            lemma_written_outside(mid, 8, u64_bytes(head), 0, 8);
            assert(front.bytes().take(8) =~= front.bytes().subrange(0, 8));
            assert(mid.take(8) =~= mid.subrange(0, 8));
            assert(link(front) == 0);
            assert(on(front) == head);
        }
        if head != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let tracked mut t = self.tokens.borrow_mut().tracked_remove((c, head));
                let ghost old_t = t.bytes();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut t));
            bytes.write_u64(head, page);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_written_inside(old_t, 0, u64_bytes(page));
                lemma_written_outside(old_t, 0, u64_bytes(page), 8, 8);
                assert(t.bytes().take(8) =~= t.bytes().subrange(0, 8));
                assert(link(t) == page);
                assert(on(t) == next_of(list, 0));
                self.tokens.borrow_mut().tracked_insert((c, head), t);
            }
        }
        header.set(bytes, f, page);
        #[cfg(verus_keep_ghost)]
        proof! {
            let l = seq![page] + list;
            self.tokens.borrow_mut().tracked_insert((c, page), front);
            self.lists@ = self.lists@.update(c, l);
            assert(l.no_duplicates()) by {
                assert forall|a: int, b: int| 0 <= a < b < l.len() implies l[a] != l[b] by {
                    if a == 0 {
                        assert(list.contains(l[b]));
                    }
                }
            }
            assert forall|i: int| #![trigger l[i]] 0 <= i < l.len() implies self.entry_wf(header.id(), c, l, i) by {
                if i == 0 {
                    assert(next_of(l, 0) == head);
                } else if i == 1 {
                    assert(l[1] == list[0] && list[0] == head);
                    assert(back_of(l, 1) == page);
                    assert(next_of(l, 1) == next_of(list, 0));
                } else {
                    assert(l[i] == list[i - 1]);
                    assert(old(self).entry_wf(before.id(), c, list, i - 1));
                    assert(list[i - 1] != head && list[i - 1] != page);
                    assert(back_of(l, i) == back_of(list, i - 1));
                    assert(next_of(l, i) == next_of(list, i - 1));
                }
            }
            assert(self.class_wf(header, c));
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(header, k) by {
                if k != c {
                    assert(old(self).class_wf(&before, k));
                    let lk = self.lists@[k];
                    assert(header.value(field::SLAB_PAGES + k) == before.value(field::SLAB_PAGES + k));
                    assert forall|i: int| 0 <= i < lk.len() implies #[trigger] self.entry_wf(header.id(), k, lk, i) by {
                        assert(old(self).entry_wf(before.id(), k, lk, i));
                    }
                }
            }
            assert forall|k: int, q: u64| #[trigger] self.holds(k, q) == (old(self).holds(k, q) || (k == c && q == page)) by {
                if k == c {
                    lemma_prepended_has(list, page);
                    assert(self.lists@[c] == l);
                }
            }
        }
    }

    /// Takes `page` out of `class`'s list, returning the page after it, or 0, and the token of
    /// its front.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> front: Tracked<Span>
        requires
            old(self).wf(old(header)),
            old(header).wf(),
            old(bytes).serves(old(header).id()),
            class.slab(),
            old(self).holds(class.id(), page),
        ensures
            final(bytes).kept(old(bytes)),
            final(header).wf(),
            final(self).wf(final(header)),
            final(header).same_but(old(header), field::SLAB_PAGES + class.id()),
            forall|p: u64| #[trigger] final(self).holds(class.id(), p) == (old(self).holds(class.id(), p) && p != page),
            final(self).others(old(self), class.id()),
            front@.id() == old(header).id(),
            front@.start() == page,
            front@.bytes().len() == front_of(class.id()),
            page >= PAGE,
            page % PAGE == 0,
            page <= u64::MAX - PAGE,
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves the fronts' second words lie within their pages"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the lists and their tokens are ghost: only the proofs read them"
        )
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
    pub(crate) fn unlink<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        class: Class,
        page: u64,
    ) -> u64 {
        let f = field::SLAB_PAGES + u64::from(class.0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = class.id();
            let ghost list = self.lists@[c];
            let ghost before = *header;
            let ghost i = self.lemma_at(header, c, page);
            lemma_front(c);
            let tracked t = self.tokens.borrow_mut().tracked_remove((c, page));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&t));
        let back = bytes.read_u64(page);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&t));
        let after = bytes.read_u64(page + 8);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(t.at(page as int, 8) =~= t.bytes().take(8));
            assert(t.at(page + 8, 8) =~= t.bytes().subrange(8, 16));
            assert(back == back_of(list, i));
            assert(after == next_of(list, i));
            assert(back != 0 <==> i > 0);
            assert(after != 0 <==> i + 1 < list.len());
        }
        if back == 0 {
            header.set(bytes, f, after);
        } else {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let tracked mut ta = self.tokens.borrow_mut().tracked_remove((c, back));
                let ghost old_a = ta.bytes();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut ta));
            bytes.write_u64(back + 8, after);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_u64();
                lemma_written_inside(old_a, 8, u64_bytes(after));
                lemma_written_outside(old_a, 8, u64_bytes(after), 0, 8);
                assert(ta.bytes().take(8) =~= ta.bytes().subrange(0, 8));
                assert(old_a.take(8) =~= old_a.subrange(0, 8));
                assert(on(ta) == after);
                assert(link(ta) == back_of(list, i - 1));
                self.tokens.borrow_mut().tracked_insert((c, back), ta);
            }
        }
        if after != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert(after != back);
                let tracked mut tb = self.tokens.borrow_mut().tracked_remove((c, after));
                let ghost old_b = tb.bytes();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut tb));
            bytes.write_u64(after, back);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_u64();
                lemma_written_inside(old_b, 0, u64_bytes(back));
                lemma_written_outside(old_b, 0, u64_bytes(back), 8, 8);
                assert(tb.bytes().take(8) =~= tb.bytes().subrange(0, 8));
                assert(link(tb) == back);
                assert(on(tb) == next_of(list, i + 1));
                self.tokens.borrow_mut().tracked_insert((c, after), tb);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lists@ = self.lists@.update(c, list.remove(i));
            let (was, now) = (old(self).tokens@, self.tokens@);
            assert forall|key: (int, u64)| key.0 != c || (key.1 != list[i] && key.1 != back_of(list, i) && key.1 != next_of(list, i)) implies {
                &&& #[trigger] now.contains_key(key) == was.contains_key(key)
                &&& now.contains_key(key) ==> now[key] == was[key]
            } by {}
            if i > 0 {
                let t = now[(c, list[i - 1])];
                assert(back == list[i - 1]);
                assert(now.contains_key((c, back)));
                assert(on(t) == after && link(t) == link(was[(c, back)]));
            }
            if i + 1 < list.len() {
                let t = now[(c, list[i + 1])];
                assert(after == list[i + 1]);
                assert(now.contains_key((c, after)));
                assert(link(t) == back && on(t) == on(was[(c, after)]));
            }
            self.lemma_left(old(self), &before, header, c, i);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(t));
        after
    }

    /// Class `class`'s first page with front bytes, or 0 when it has none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(header),
            header.wf(),
            bytes.serves(header.id()),
            class.slab(),
        ensures
            r == 0 || self.holds(class.id(), r),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the lists are ghost: only the proofs read them"
        )
    )]
    pub(crate) fn first<M: Memory>(&self, bytes: &Bytes<M>, header: &Header, class: Class) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.class_wf(header, class.id()));
            if self.lists@[class.id()].len() > 0 {
                assert(self.lists@[class.id()].contains(self.lists@[class.id()][0]));
            }
        }
        header.get(bytes, field::SLAB_PAGES + u64::from(class.0))
    }

    /// The page after `page` on class `class`'s list of pages with front bytes, or 0 after the
    /// last.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(header),
            bytes.serves(header.id()),
            class.slab(),
            self.holds(class.id(), page),
        ensures
            r == 0 || self.holds(class.id(), r),
            r != page,
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves the front's second word lies within the page"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            unused_variables,
            reason = "the tokens are ghost: only the proofs read them, the header and the class"
        )
    )]
    pub(crate) fn after<M: Memory>(
        &self,
        bytes: &Bytes<M>,
        header: &Header,
        class: Class,
        page: u64,
    ) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = class.id();
            let ghost list = self.lists@[c];
            let ghost i = self.lemma_at(header, c, page);
            let tracked t = self.tokens.borrow().tracked_borrow((c, page));
            lemma_front(c);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(t));
        let next = bytes.read_u64(page + 8);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(t.at(page + 8, 8) =~= t.bytes().subrange(8, 16));
            if i + 1 < list.len() {
                assert(list.contains(list[i + 1]));
            }
        }
        next
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Entry `j` of class `c`'s pages read so far: a page whose front `claims` took and `tokens`
/// holds, linked back to the page before it and on to the next, but the last, whose next is to
/// come.
spec fn walked_at(list: Seq<u64>, tokens: Map<(int, u64), Span>, claims: Claims, id: Loc, c: int, j: int) -> bool {
    let p = list[j];
    let t = tokens[(c, p)];
    &&& p >= PAGE
    &&& p % PAGE == 0
    &&& p <= u64::MAX - PAGE
    &&& p / 16 < claims.len() / 16
    &&& claims.taken(p as int / 16)
    &&& tokens.contains_key((c, p))
    &&& t.id() == id
    &&& t.start() == p
    &&& t.bytes().len() == front_of(c)
    &&& link(t) == back_of(list, j)
    &&& j + 1 < list.len() ==> on(t) == list[j + 1]
}

/// Class `c`'s pages read so far: distinct, and each as `walked_at` says.
#[verifier::opaque]
spec fn walked(list: Seq<u64>, tokens: Map<(int, u64), Span>, claims: Claims, id: Loc, c: int) -> bool {
    &&& list.no_duplicates()
    &&& forall|j: int| #![trigger list[j]] 0 <= j < list.len() ==> walked_at(list, tokens, claims, id, c, j)
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// Reading the front at `next`, which the last page links on to and which names `back`, the
/// last page, before it, and whose first unit `claims` took and `was` had not, extends the list.
proof fn lemma_walked_on(
    list: Seq<u64>,
    tokens: Map<(int, u64), Span>,
    was: Claims,
    claims: Claims,
    id: Loc,
    c: int,
    next: u64,
    back: u64,
    span: Span,
)
    requires
        walked(list, tokens, was, id, c),
        claims.grew(&was),
        next / 16 < was.len() / 16,
        !was.taken(next as int / 16),
        claims.taken(next as int / 16),
        list.len() > 0 ==> on(tokens[(c, list.last())]) == next,
        back == back_of(list, list.len() as int),
        next >= PAGE,
        next % PAGE == 0,
        next <= u64::MAX - PAGE,
        span.id() == id,
        span.start() == next,
        span.bytes().len() == front_of(c),
        link(span) == back,
    ensures
        walked(list.push(next), tokens.insert((c, next), span), claims, id, c),
{
    reveal(walked);
    let (l, t) = (list.push(next), tokens.insert((c, next), span));
    assert(!list.contains(next)) by {
        if list.contains(next) {
            let j = choose|j: int| 0 <= j < list.len() && list[j] == next;
            assert(was.taken(list[j] as int / 16));
        }
    }
    assert forall|j: int| #![trigger l[j]] 0 <= j < l.len() implies walked_at(l, t, claims, id, c, j) by {
        if j < list.len() {
            assert(l[j] == list[j]);
            assert(list[j] != next);
            assert(was.taken(list[j] as int / 16));
            assert(back_of(l, j) == back_of(list, j));
            if j + 1 == list.len() {
                assert(list.last() == list[j]);
            }
        }
    }
    assert(l.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < b < l.len() implies l[a] != l[b] by {
            if b == list.len() {
                assert(list.contains(l[a]));
            }
        }
    }
}

/// `list` is the list of pages with front bytes of class `c` a store left in `contents`:
/// distinct pages past the header, fewer than the memory has, none at all when the class's
/// extents tile a page, each front naming the page before and the next.
#[verifier::opaque]
pub(crate) open spec fn lies(list: Seq<u64>, c: int, contents: Seq<u8>) -> bool {
    &&& list.len() < contents.len() / (PAGE as nat)
    &&& front_of(c) == 0 ==> list.len() == 0
    &&& list.no_duplicates()
    &&& forall|i: int| 0 <= i < list.len() ==> {
        let p = #[trigger] list[i];
        &&& p >= PAGE
        &&& p % PAGE == 0
        &&& p + PAGE <= contents.len()
        &&& u64_of(contents.subrange(p as int, p + 8)) == back_of(list, i)
        &&& u64_of(contents.subrange(p + 8, p + 16)) == next_of(list, i)
    }
}

/// What `lies` says of entry `i` of `list`.
pub(super) proof fn lemma_lies(list: Seq<u64>, c: int, contents: Seq<u8>, i: int)
    requires
        lies(list, c, contents),
        0 <= i < list.len(),
    ensures
        list.len() < contents.len() / (PAGE as nat),
        front_of(c) != 0,
        list[i] >= PAGE,
        list[i] % PAGE == 0,
        list[i] + PAGE <= contents.len(),
        u64_of(contents.subrange(list[i] as int, list[i] + 8)) == back_of(list, i),
        u64_of(contents.subrange(list[i] + 8, list[i] + 16)) == next_of(list, i),
        forall|j: int| 0 <= j < list.len() && j != i ==> #[trigger] list[j] != list[i],
{
    reveal(lies);
}

/// Unit `u` lies in the front bytes of a page of class `c` on `list`.
pub(crate) open spec fn covered(list: Seq<u64>, c: int, u: int) -> bool {
    in_extents(list, front_of(c), u)
}

/// No unit of the front bytes of class `c`'s pages on `list` from the `k`-th on is taken in
/// `claims`.
#[verifier::opaque]
pub(crate) open spec fn spared_from(claims: Claims, list: Seq<u64>, c: int, k: int) -> bool {
    forall|j: int, u: int| #![trigger list[j], claims.taken(u)]
        k <= j < list.len() && list[j] / 16 <= u < (list[j] + front_of(c)) / 16 ==> !claims.taken(u)
}

/// Taking the front bytes of the `k`-th page of `model` leaves those after it untaken.
proof fn lemma_spared_on(claims: Claims, before: Claims, model: Seq<u64>, c: int, k: int, contents: Seq<u8>)
    requires
        0 <= c < SLAB_CLASSES,
        0 <= k < model.len(),
        lies(model, c, contents),
        contents.len() == before.len(),
        spared_from(before, model, c, k),
        forall|u: int| 0 <= u < before.len() / 16 && #[trigger] claims.taken(u) ==> before.taken(u)
            || model[k] / 16 <= u < (model[k] + front_of(c)) / 16,
    ensures
        spared_from(claims, model, c, k + 1),
{
    reveal(spared_from);
    lemma_front(c);
    lemma_lies(model, c, contents, k);
    assert forall|j: int, u: int| #![trigger model[j], claims.taken(u)]
        k + 1 <= j < model.len() && model[j] / 16 <= u < (model[j] + front_of(c)) / 16 implies !claims.taken(u) by {
        lemma_lies(model, c, contents, j);
        let (a, b, n) = (model[j] as int, model[k] as int, front_of(c) as int);
        assert(u < before.len() / 16) by (nonlinear_arith)
            requires u < (a + n) / 16, a + 4096 <= before.len(), n < 4096;
        assert(!(b / 16 <= u < (b + n) / 16)) by (nonlinear_arith)
            requires a % 4096 == 0, b % 4096 == 0, a != b, n < 4096, n >= 0, a / 16 <= u < (a + n) / 16;
        assert(!before.taken(u));
    }
}

/// `lists` are the lists of pages with front bytes of every class a store left in `contents`
/// under `header`, no page on two of them, and none of their units taken in `claims`.
pub(crate) open spec fn left(lists: Seq<Seq<u64>>, header: &Header, contents: Seq<u8>, claims: Claims) -> bool {
    &&& lists.len() == SLAB_CLASSES
    &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> {
        &&& lies(#[trigger] lists[c], c, contents)
        &&& spared_from(claims, lists[c], c, 0)
        &&& header.value(field::SLAB_PAGES + c) == (if lists[c].len() > 0 { lists[c][0] } else { 0 })
    }
    &&& forall|c: int, d: int, i: int, j: int| #![trigger lists[c][i], lists[d][j]]
        0 <= c < d < SLAB_CLASSES && 0 <= i < lists[c].len() && 0 <= j < lists[d].len() ==> lists[c][i] != lists[d][j]
}

/// Taking the front bytes of class `c`'s pages leaves those of the classes after it untaken.
proof fn lemma_left_on(claims: Claims, before: Claims, lists: Seq<Seq<u64>>, header: &Header, contents: Seq<u8>, c: int)
    requires
        0 <= c < SLAB_CLASSES,
        lists.len() == SLAB_CLASSES,
        forall|d: int| 0 <= d < SLAB_CLASSES ==> lies(#[trigger] lists[d], d, contents),
        forall|d: int| c <= d < SLAB_CLASSES ==> spared_from(before, #[trigger] lists[d], d, 0),
        forall|d: int, e: int, i: int, j: int| #![trigger lists[d][i], lists[e][j]]
            0 <= d < e < SLAB_CLASSES && 0 <= i < lists[d].len() && 0 <= j < lists[e].len() ==> lists[d][i] != lists[e][j],
        contents.len() == before.len(),
        forall|u: int| 0 <= u < before.len() / 16 && #[trigger] claims.taken(u) ==> before.taken(u) || covered(lists[c], c, u),
    ensures
        forall|d: int| c < d < SLAB_CLASSES ==> spared_from(claims, #[trigger] lists[d], d, 0),
{
    assert forall|d: int| c < d < SLAB_CLASSES implies spared_from(claims, #[trigger] lists[d], d, 0) by {
        reveal(spared_from);
        assert forall|j: int, u: int| #![trigger lists[d][j], claims.taken(u)]
            0 <= j < lists[d].len() && lists[d][j] / 16 <= u < (lists[d][j] + front_of(d)) / 16 implies !claims.taken(u) by {
            lemma_lies(lists[d], d, contents, j);
            lemma_front(d);
            lemma_front(c);
            let a = lists[d][j] as int;
            assert(u < before.len() / 16) by (nonlinear_arith)
                requires u < (a + front_of(d)) / 16, a + 4096 <= before.len(), front_of(d) < 4096;
            assert(spared_from(before, lists[d], d, 0));
            if covered(lists[c], c, u) {
                reveal(in_extents);
                let i = choose|i: int| 0 <= i < lists[c].len() && #[trigger] lists[c][i] / 16 <= u < (lists[c][i] + front_of(c)) / 16;
                lemma_lies(lists[c], c, contents, i);
                let b = lists[c][i] as int;
                assert(lists[c][i] != lists[d][j]);
                assert(false) by (nonlinear_arith)
                    requires a % 4096 == 0, b % 4096 == 0, a != b, front_of(c) < 4096, front_of(d) < 4096,
                        a / 16 <= u < (a + front_of(d)) / 16, b / 16 <= u < (b + front_of(c)) / 16;
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fronts {
    /// The fronts of a memory opened with nothing saved, read from the header and the fronts,
    /// taking each front's token from `claims`. `None` when a class whose extents tile a page
    /// names a page, or a list names a page twice, the header, bytes held elsewhere, a page
    /// before that is not the one before, or does not end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(model): Ghost<Seq<Seq<u64>>>
        requires
            checking(header, bytes, old(claims)),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(fronts) ==> fronts.wf(header),
            r matches Some(fronts) ==> forall|u: int| 0 <= u < old(claims).len() / 16 && #[trigger] final(claims).taken(u)
                ==> old(claims).taken(u) || fronts.covers(u),
            left(model, header, bytes.contents(), *old(claims)) ==> (r matches Some(fronts) && fronts.lists() == model),
    ))]
    pub(crate) fn check<M: Memory>(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
    ) -> Option<Self> {
        let mut fronts = Self::empty();
        let mut c: u8 = 0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *claims;
            let ghost ok = left(model, header, bytes.contents(), start);
            bytes.lemma_contents();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= SLAB_CLASSES,
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                fronts.lists@.len() == SLAB_CLASSES,
                forall|k: int| 0 <= k < c ==> #[trigger] fronts.class_wf(header, k),
                forall|k: int| c <= k < SLAB_CLASSES ==> #[trigger] fronts.lists@[k] == Seq::<u64>::empty(),
                forall|key: (int, u64)| #[trigger] fronts.tokens@.contains_key(key) ==> 0 <= key.0 < c,
                start == *old(claims),
                claims.len() == start.len(),
                ok == left(model, header, bytes.contents(), start),
                forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u) ==> start.taken(u)
                    || exists|k: int| 0 <= k < c && covered(#[trigger] fronts.lists@[k], k, u),
                ok ==> forall|k: int| 0 <= k < c ==> #[trigger] fronts.lists@[k] == model[k],
                ok ==> forall|d: int| c <= d < SLAB_CLASSES ==> spared_from(*claims, #[trigger] model[d], d, 0),
            decreases SLAB_CLASSES - c,
        ))]
        while c < SLAB_CLASSES {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = fronts;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost was = *claims;
                let ghost m = if ok { model[c as int] } else { Seq::empty() };
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(m)))]
            let read = fronts.check_class(bytes, header, claims, Class(c));
            if !read {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let ci = c as int;
                assert forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u) implies start.taken(u)
                    || exists|k: int| 0 <= k < ci + 1 && covered(#[trigger] fronts.lists@[k], k, u) by {
                    if !was.taken(u) {
                        assert(covered(fronts.lists@[ci], ci, u));
                    } else if !start.taken(u) {
                        let k = choose|k: int| 0 <= k < ci && covered(#[trigger] before.lists@[k], k, u);
                        assert(fronts.lists@[k] == before.lists@[k]);
                    }
                }
                if ok {
                    bytes.lemma_contents();
                    lemma_left_on(*claims, was, model, header, bytes.contents(), ci);
                }
                assert forall|k: int| 0 <= k < c implies #[trigger] fronts.class_wf(header, k) by {
                    assert(before.class_wf(header, k));
                    let l = fronts.lists@[k];
                    assert(l == before.lists@[k]);
                    assert forall|i: int| 0 <= i < l.len() implies #[trigger] fronts.entry_wf(header.id(), k, l, i) by {
                        assert(before.entry_wf(header.id(), k, l, i));
                        assert(before.tokens@.contains_key((k, l[i])));
                    }
                }
            }
            c += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                assert(fronts.lists@ =~= model);
            }
        }
        Some(fronts)
    }

    /// Reads class `class`'s pages into the fronts, which hold none of them yet; false when they
    /// are not as [`Self::check`] needs.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(model): Ghost<Seq<u64>>
        requires
            class.slab(),
            checking(header, bytes, old(claims)),
            old(self).lists@.len() == SLAB_CLASSES,
            old(self).lists@[class.id()] == Seq::<u64>::empty(),
            forall|key: (int, u64)| #[trigger] old(self).tokens@.contains_key(key) ==> 0 <= key.0 < class.id(),
        ensures
            final(claims).grew(old(claims)),
            final(self).lists@.len() == SLAB_CLASSES,
            forall|k: int| k != class.id() ==> #[trigger] final(self).lists@[k] == old(self).lists@[k],
            forall|key: (int, u64)| #[trigger] final(self).tokens@.contains_key(key) ==> 0 <= key.0 <= class.id(),
            forall|key: (int, u64)| key.0 != class.id() ==> {
                &&& #[trigger] final(self).tokens@.contains_key(key) == old(self).tokens@.contains_key(key)
                &&& final(self).tokens@.contains_key(key) ==> final(self).tokens@[key] == old(self).tokens@[key]
            },
            r ==> final(self).class_wf(header, class.id()),
            r ==> forall|u: int| 0 <= u < old(claims).len() / 16 && #[trigger] final(claims).taken(u) ==> old(claims).taken(u)
                || covered(final(self).lists@[class.id()], class.id(), u),
            lies(model, class.id(), bytes.contents()) && spared_from(*old(claims), model, class.id(), 0)
                && header.value(field::SLAB_PAGES + class.id()) == (if model.len() > 0 { model[0] } else { 0 })
                ==> r && final(self).lists@[class.id()] == model,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the lists and their tokens are ghost: only the proofs write them"
        )
    )]
    #[expect(
        clippy::manual_is_multiple_of,
        clippy::arithmetic_side_effects,
        reason = "Verus has no specification of `is_multiple_of`, and proves the fronts' second words lie within their pages"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the fronts left whole are taken back as they were"
    )]
    fn check_class<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        class: Class,
    ) -> bool {
        let head = header.get(bytes, field::SLAB_PAGES + u64::from(class.0));
        let front = PAGE % class.bytes();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *claims;
            let ghost ok = lies(model, class.id(), bytes.contents()) && spared_from(start, model, class.id(), 0)
                && head == (if model.len() > 0 { model[0] } else { 0 });
            bytes.lemma_contents();
            if ok && model.len() > 0 {
                lemma_lies(model, class.id(), bytes.contents(), 0);
            }
            reveal(in_extents);
        }
        if front == 0 {
            return head == 0;
        }
        let limit = bytes.len() / PAGE;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ci = class.id();
            let ghost mut list: Seq<u64> = Seq::empty();
            lemma_front(ci);
            reveal(walked);
        }
        let mut back: u64 = 0;
        let mut next = head;
        let mut steps: u64 = 0;
        // Bound: memory: the memory's pages.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ci == class.id(),
                0 <= ci < SLAB_CLASSES,
                front == front_of(ci),
                front >= 16,
                front % 16 == 0,
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                self.lists@ == old(self).lists@,
                self.lists@.len() == SLAB_CLASSES,
                forall|key: (int, u64)| key.0 != ci ==> {
                    &&& #[trigger] self.tokens@.contains_key(key) == old(self).tokens@.contains_key(key)
                    &&& self.tokens@.contains_key(key) ==> self.tokens@[key] == old(self).tokens@[key]
                },
                forall|key: (int, u64)| #[trigger] self.tokens@.contains_key(key) ==> 0 <= key.0 <= ci,
                steps <= limit,
                list.len() == steps,
                steps == 0 ==> next == head && back == 0,
                steps > 0 ==> list[0] == head,
                steps > 0 ==> back == list[steps - 1],
                steps > 0 ==> on(self.tokens@[(ci, list[steps - 1])]) == next,
                walked(list, self.tokens@, *claims, header.id(), ci),
                start == *old(claims),
                head == header.value(field::SLAB_PAGES + ci),
                limit == bytes.backed() / (PAGE as nat),
                ok == (lies(model, ci, bytes.contents()) && spared_from(start, model, ci, 0)
                    && head == (if model.len() > 0 { model[0] } else { 0 })),
                claims.len() == start.len(),
                took_only(*claims, start, list, front_of(ci)),
                ok ==> steps <= model.len(),
                ok ==> list == model.take(steps as int),
                ok ==> next == (if steps < model.len() { model[steps as int] } else { 0 }),
                ok ==> back == back_of(model, steps as int),
                ok ==> spared_from(*claims, model, ci, steps as int),
            decreases limit - steps,
        ))]
        while next != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                bytes.lemma_contents();
                if ok {
                    lemma_lies(model, ci, bytes.contents(), steps as int);
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    assert(model[steps as int] == next);
                }
            }
            if steps == limit || next < PAGE || next % PAGE != 0 || next > u64::MAX - PAGE {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost was = *claims;
                if ok {
                    reveal(spared_from);
                    assert(next + front <= claims.len());
                    assert forall|u: int| next / 16 <= u < (next + front) / 16 implies !#[trigger] claims.taken(u) by {
                        assert(model[steps as int] == next);
                    }
                    assert(claims.fits(next as int, front as int));
                }
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let claimed = claims.claim(next, front);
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
            let before = bytes.read_u64(next);
            if before != back {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&span));
            let after = bytes.read_u64(next + 8);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(span.at(next as int, 8) =~= span.bytes().take(8));
                assert(span.at(next + 8, 8) =~= span.bytes().subrange(8, 16));
                assert(next / 16 < (next + front) / 16);
                assert(claims.taken(next as int / 16) && !was.taken(next as int / 16));
                lemma_walked_on(list, self.tokens@, was, *claims, header.id(), ci, next, back, span);
                lemma_took_more(*claims, was, start, list, front_of(ci), next);
                if ok {
                    let k = steps as int;
                    assert(model.take(k + 1) =~= model.take(k).push(next));
                    lemma_spared_on(*claims, was, model, ci, k, bytes.contents());
                }
                self.tokens.borrow_mut().tracked_insert((ci, next), span);
                list = list.push(next);
            }
            back = next;
            next = after;
            steps += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                if steps < model.len() {
                    lemma_lies(model, ci, bytes.contents(), steps as int);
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
}
