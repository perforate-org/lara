//! What a store saved of its slabs is there to read again, for the proofs: `Slabs::gather`
//! gives every token the slabs hold to one piece of the memory, and from what that piece holds
//! follows what `Slabs::check` needs to read the slabs back.

#[cfg(verus_keep_ghost)]
use super::super::claims::{Claims, in_extents, in_unit};
#[cfg(verus_keep_ghost)]
use super::super::header::{FIELDS, Header, PAGE, field};
#[cfg(verus_keep_ghost)]
use super::super::span::{
    Span, agrees, gather_lists, gather_some, lemma_few, range, reach, reach_at,
};
#[cfg(verus_keep_ghost)]
use super::check::{carves, covered, left, lies, region, rest_of, unit};
#[cfg(verus_keep_ghost)]
use super::{SLAB_CLASSES, Slabs, back, backs, fronts, lemma_page_divides, link, next_of, size_of};
#[cfg(verus_keep_ghost)]
use crate::store::le::u64_of;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::GhostSubmap;

#[cfg(verus_keep_ghost)]
verus! {

/// The tokens `free` hold every free extent on `lists`, of authority `id`, each linked to the
/// next and, but the first, to the one before.
spec fn free_held(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, id: Loc) -> bool {
    &&& lists.len() == SLAB_CLASSES
    &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> (#[trigger] lists[c]).no_duplicates()
    &&& forall|c: int, i: int| #![trigger lists[c][i]] 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len()
        ==> extent_held(free, id, c, lists[c][i], next_of(lists[c], i), if i > 0 { Some(lists[c][i - 1]) } else { None })
}

/// The token `free` holds of the free extent at `o` of class `c`, of authority `id`, links on to
/// `next` and, when `before` names one, back to it.
spec fn extent_held(free: Map<(int, u64), Span>, id: Loc, c: int, o: u64, next: u64, before: Option<u64>) -> bool {
    let t = free[(c, o)];
    &&& free.contains_key((c, o))
    &&& t.id() == id
    &&& o >= PAGE
    &&& o % 16 == 0
    &&& t.start() == o
    &&& t.bytes().len() == size_of(c)
    &&& link(t) == next
    &&& before matches Some(b) ==> back(t) == b
}

/// The tokens `carved` hold the rest of the page each class carves, at `bumps`, of authority
/// `id`.
spec fn carved_held(carved: Map<int, Span>, bumps: Seq<u64>, id: Loc) -> bool {
    &&& bumps.len() == SLAB_CLASSES
    &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> (bumps[c] == 0 <==> !#[trigger] carved.contains_key(c))
    &&& forall|c: int| 0 <= c < SLAB_CLASSES && #[trigger] carved.contains_key(c) ==> {
        let rest = carved[c];
        &&& rest.id() == id
        &&& rest.start() == bumps[c]
        &&& rest.bytes().len() > 0
        &&& rest.bytes().len() % size_of(c) == 0
        &&& rest.bytes().len() <= PAGE
        &&& rest.end() % (PAGE as nat) == 0
        &&& bumps[c] >= PAGE
    }
}

/// What gathering the free extents' tokens from `one` to `two`, then the carved pages' from
/// `two` to `three`, tells, as [`gather_lists`] and [`gather_some`] say it.
spec fn gathered(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, one: Map<nat, u8>, two: Map<nat, u8>, three: Map<nat, u8>) -> bool {
    &&& forall|a: nat| #[trigger] one.dom().contains(a) ==> two.dom().contains(a) && two[a] == one[a]
    &&& forall|a: nat| #[trigger] two.dom().contains(a) ==> three.dom().contains(a) && three[a] == two[a]
    &&& forall|c: int, i: int| 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len() ==> one.dom().disjoint(#[trigger] reach_at(free, lists, c, i))
    &&& forall|c: int, i: int, d: int, j: int| 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len() && 0 <= d < SLAB_CLASSES && 0 <= j < lists[d].len()
        && (c != d || i != j) ==> #[trigger] reach_at(free, lists, c, i).disjoint(#[trigger] reach_at(free, lists, d, j))
    &&& forall|c: int, i: int, a: nat| 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len() && #[trigger] reach_at(free, lists, c, i).contains(a)
        ==> two.dom().contains(a) && two[a] == free[(c, lists[c][i])].bytes()[a - free[(c, lists[c][i])].start()]
    &&& forall|c: int| 0 <= c < SLAB_CLASSES && carved.contains_key(c) ==> two.dom().disjoint(#[trigger] reach(carved, c))
    &&& forall|c: int, d: int| 0 <= c < SLAB_CLASSES && 0 <= d < SLAB_CLASSES && c != d && carved.contains_key(c) && carved.contains_key(d)
        ==> #[trigger] reach(carved, c).disjoint(#[trigger] reach(carved, d))
    &&& forall|c: int, a: nat| 0 <= c < SLAB_CLASSES && carved.contains_key(c) && #[trigger] reach(carved, c).contains(a)
        ==> three.dom().contains(a)
}

/// Address `a` lies in a token of class `c`: a free extent's or the carved page's.
spec fn in_class(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, c: int, a: nat) -> bool {
    ||| exists|i: int| 0 <= i < lists[c].len() && #[trigger] reach_at(free, lists, c, i).contains(a)
    ||| carved.contains_key(c) && reach(carved, c).contains(a)
}

/// A whole number of extents of a size of whole units is whole units, and so is what ends a
/// page with it.
proof fn lemma_sixteenths(b: int, l: int, s: int)
    requires
        l % s == 0,
        s % 16 == 0,
        s > 0,
        l > 0,
        b >= 0,
        (b + l) % 4096 == 0,
    ensures
        l % 16 == 0,
        b % 16 == 0,
{
    let k = l / s;
    assert(l == s * k) by (nonlinear_arith) requires l % s == 0, s > 0, k == l / s;
    let m = s / 16;
    assert(s == 16 * m) by (nonlinear_arith) requires s % 16 == 0, m == s / 16;
    assert(l == 16 * (m * k)) by (nonlinear_arith) requires l == s * k, s == 16 * m;
    assert(l % 16 == 0) by (nonlinear_arith) requires l == 16 * (m * k);
    let q = (b + l) / 4096;
    assert(b + l == 4096 * q) by (nonlinear_arith) requires (b + l) % 4096 == 0, q == (b + l) / 4096;
    assert(b == 16 * (256 * q - m * k)) by (nonlinear_arith) requires b + l == 4096 * q, l == 16 * (m * k);
    assert(b % 16 == 0) by (nonlinear_arith) requires b == 16 * (256 * q - m * k);
}

/// The unit of a free extent of class `c` has its address in that extent's token.
#[verifier::spinoff_prover]
proof fn lemma_covered_at(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, id: Loc, c: int, u: int, a: nat) -> (i: int)
    requires
        0 <= c < SLAB_CLASSES,
        free_held(free, lists, id),
        covered(lists[c], c, u),
        in_unit(u, a),
    ensures
        0 <= i < lists[c].len(),
        reach_at(free, lists, c, i).contains(a),
        16 * u >= PAGE,
{
    lemma_page_divides(c);
    reveal(in_extents);
    let i = choose|i: int| 0 <= i < lists[c].len() && #[trigger] lists[c][i] / 16 <= u < (lists[c][i] + size_of(c)) / 16;
    let o = lists[c][i];
    assert(o % 16 == 0);
    assert(o <= 16 * u < o + size_of(c)) by (nonlinear_arith)
        requires o / 16 <= u < (o + size_of(c)) / 16, o % 16 == 0, size_of(c) % 16 == 0;
    assert(o <= a < o + size_of(c)) by (nonlinear_arith)
        requires o / 16 <= u < (o + size_of(c)) / 16, o % 16 == 0, size_of(c) % 16 == 0, 16 * u <= a < 16 * u + 16;
    i
}

/// The unit of the page class `c` carves has its address in the carved page's token.
#[verifier::spinoff_prover]
proof fn lemma_rest_at(carved: Map<int, Span>, bumps: Seq<u64>, id: Loc, c: int, u: int, a: nat)
    requires
        0 <= c < SLAB_CLASSES,
        carved_held(carved, bumps, id),
        rest_of(bumps[c], u),
        in_unit(u, a),
    ensures
        carved.contains_key(c),
        reach(carved, c).contains(a),
        16 * u >= PAGE,
{
    lemma_page_divides(c);
    let b = bumps[c] as int;
    assert(carved.contains_key(c));
    let l = carved[c].bytes().len() as int;
    lemma_sixteenths(b, l, size_of(c) as int);
    assert(l == 4096 - b % 4096) by (nonlinear_arith)
        requires (b + l) % 4096 == 0, 0 < l <= 4096, b >= 0;
    assert(b <= 16 * u < b + l) by (nonlinear_arith)
        requires b / 16 <= u < (b + (4096 - b % 4096)) / 16, l == 4096 - b % 4096, b % 16 == 0, l % 16 == 0;
    assert(b <= a < b + l) by (nonlinear_arith)
        requires b / 16 <= u < (b + (4096 - b % 4096)) / 16, l == 4096 - b % 4096, b % 16 == 0, l % 16 == 0,
            16 * u <= a < 16 * u + 16;
}

/// The carved page of class `c` reaches from its bump to the end of its page, within the
/// memory.
#[verifier::spinoff_prover]
proof fn lemma_carve(carved: Map<int, Span>, bumps: Seq<u64>, id: Loc, c: int, three: Map<nat, u8>, contents: Seq<u8>)
    requires
        0 <= c < SLAB_CLASSES,
        carved_held(carved, bumps, id),
        carved.contains_key(c),
        forall|a: nat| reach(carved, c).contains(a) ==> #[trigger] three.dom().contains(a),
        agrees(three, contents),
    ensures
        carved[c].bytes().len() == PAGE - bumps[c] % PAGE,
        carves(bumps[c], c, contents.len()),
{
    let (b, l) = (bumps[c] as int, carved[c].bytes().len() as int);
    let s = size_of(c) as int;
    lemma_page_divides(c);
    assert(l == 4096 - b % 4096) by (nonlinear_arith)
        requires (b + l) % 4096 == 0, 0 < l <= 4096, b >= 0;
    lemma_sixteenths(b, l, s);
    assert(reach(carved, c).contains((b + l - 1) as nat));
    assert(three.dom().contains((b + l - 1) as nat));
}

/// A unit of class `c`'s region has its address in a token of the class, new since `one`, and
/// within the memory.
#[verifier::spinoff_prover]
proof fn lemma_region_at(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, bumps: Seq<u64>, id: Loc, one: Map<nat, u8>, two: Map<nat, u8>, three: Map<nat, u8>, c: int, u: int, a: nat)
    requires
        0 <= c < SLAB_CLASSES,
        free_held(free, lists, id),
        carved_held(carved, bumps, id),
        gathered(free, lists, carved, one, two, three),
        region(lists, bumps, c, u),
        in_unit(u, a),
    ensures
        in_class(free, lists, carved, c, a),
        three.dom().contains(a),
        !one.dom().contains(a),
        16 * u >= PAGE,
{
    if covered(lists[c], c, u) {
        let i = lemma_covered_at(free, lists, id, c, u, a);
        assert(one.dom().disjoint(reach_at(free, lists, c, i)));
        assert(two.dom().contains(a));
    } else {
        lemma_rest_at(carved, bumps, id, c, u, a);
        assert(two.dom().disjoint(reach(carved, c)));
    }
}

/// No address lies in tokens of two classes, nor in a class's free extent and its carved page.
#[verifier::spinoff_prover]
proof fn lemma_in_class_apart(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, one: Map<nat, u8>, two: Map<nat, u8>, three: Map<nat, u8>, c: int, d: int, a: nat)
    requires
        0 <= c < SLAB_CLASSES,
        0 <= d < SLAB_CLASSES,
        c != d,
        lists.len() == SLAB_CLASSES,
        gathered(free, lists, carved, one, two, three),
        in_class(free, lists, carved, c, a),
        in_class(free, lists, carved, d, a),
    ensures
        false,
{
    if exists|i: int| 0 <= i < lists[c].len() && #[trigger] reach_at(free, lists, c, i).contains(a) {
        let i = choose|i: int| 0 <= i < lists[c].len() && #[trigger] reach_at(free, lists, c, i).contains(a);
        assert(two.dom().contains(a));
        if exists|j: int| 0 <= j < lists[d].len() && #[trigger] reach_at(free, lists, d, j).contains(a) {
            let j = choose|j: int| 0 <= j < lists[d].len() && #[trigger] reach_at(free, lists, d, j).contains(a);
            assert(reach_at(free, lists, c, i).disjoint(reach_at(free, lists, d, j)));
        } else {
            assert(two.dom().disjoint(reach(carved, d)));
        }
    } else {
        if exists|j: int| 0 <= j < lists[d].len() && #[trigger] reach_at(free, lists, d, j).contains(a) {
            let j = choose|j: int| 0 <= j < lists[d].len() && #[trigger] reach_at(free, lists, d, j).contains(a);
            assert(two.dom().contains(a));
            assert(two.dom().disjoint(reach(carved, c)));
        } else {
            assert(reach(carved, c).disjoint(reach(carved, d)));
        }
    }
}

/// A unit of class `c` is not both in a free extent of the class and in its carved page.
#[verifier::spinoff_prover]
proof fn lemma_covered_apart(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, bumps: Seq<u64>, id: Loc, one: Map<nat, u8>, two: Map<nat, u8>, three: Map<nat, u8>, c: int, u: int)
    requires
        0 <= c < SLAB_CLASSES,
        free_held(free, lists, id),
        carved_held(carved, bumps, id),
        gathered(free, lists, carved, one, two, three),
        covered(lists[c], c, u),
        rest_of(bumps[c], u),
    ensures
        false,
{
    let a = (16 * u) as nat;
    let i = lemma_covered_at(free, lists, id, c, u, a);
    assert(two.dom().contains(a));
    lemma_rest_at(carved, bumps, id, c, u, a);
    assert(two.dom().disjoint(reach(carved, c)));
}

/// Entry `i` of class `c`'s free list lies within any memory holding what `three` does, linked
/// as the list says.
#[verifier::spinoff_prover]
proof fn lemma_free_entry(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, id: Loc, one: Map<nat, u8>, two: Map<nat, u8>, three: Map<nat, u8>, c: int, i: int, contents: Seq<u8>)
    requires
        0 <= c < SLAB_CLASSES,
        0 <= i < lists[c].len(),
        free_held(free, lists, id),
        gathered(free, lists, carved, one, two, three),
        agrees(three, contents),
    ensures
        ({
            let o = lists[c][i];
            &&& o + size_of(c) <= contents.len()
            &&& u64_of(contents.subrange(o as int, o + 8)) == next_of(lists[c], i)
            &&& i > 0 ==> u64_of(contents.subrange(o + 8, o + 16)) == lists[c][i - 1]
        }),
{
    lemma_page_divides(c);
    let s = size_of(c);
    let o = lists[c][i];
    let t = free[(c, o)];
    assert(s >= 16) by (nonlinear_arith) requires s % 16 == 0, s > 0;
    assert(reach_at(free, lists, c, i).contains((o + s - 1) as nat));
    assert(three.dom().contains((o + s - 1) as nat));
    assert forall|k: int| 0 <= k < 16 implies contents[o + k] == #[trigger] t.bytes()[k] by {
        assert(reach_at(free, lists, c, i).contains((o + k) as nat));
        assert(three.dom().contains((o + k) as nat));
    }
    assert forall|k: int| 0 <= k < 8 implies #[trigger] contents.subrange(o as int, o + 8)[k] == t.bytes().take(8)[k] by {
        assert(contents[o + k] == t.bytes()[k]);
    }
    assert forall|k: int| 0 <= k < 8 implies #[trigger] contents.subrange(o + 8, o + 16)[k] == t.bytes().subrange(8, 16)[k] by {
        assert(contents[o + (8 + k)] == t.bytes()[8 + k]);
    }
    assert(contents.subrange(o as int, o + 8) =~= t.bytes().take(8));
    assert(contents.subrange(o + 8, o + 16) =~= t.bytes().subrange(8, 16));
}

/// Two free extents of class `c` do not overlap.
#[verifier::spinoff_prover]
proof fn lemma_free_apart(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, id: Loc, one: Map<nat, u8>, two: Map<nat, u8>, three: Map<nat, u8>, c: int)
    requires
        0 <= c < SLAB_CLASSES,
        free_held(free, lists, id),
        gathered(free, lists, carved, one, two, three),
    ensures
        forall|i: int, j: int| #![trigger lists[c][i], lists[c][j]] 0 <= i < j < lists[c].len()
            ==> lists[c][i] + size_of(c) <= lists[c][j] || lists[c][j] + size_of(c) <= lists[c][i],
{
    let list = lists[c];
    let s = size_of(c);
    assert forall|i: int, j: int| #![trigger list[i], list[j]]
        0 <= i < j < list.len() implies list[i] + s <= list[j] || list[j] + s <= list[i] by {
        assert(reach_at(free, lists, c, i).disjoint(reach_at(free, lists, c, j)));
        if list[i] <= list[j] < list[i] + s {
            assert(reach_at(free, lists, c, i).contains(list[j] as nat));
            assert(reach_at(free, lists, c, j).contains(list[j] as nat));
        } else if list[j] <= list[i] < list[j] + s {
            assert(reach_at(free, lists, c, i).contains(list[i] as nat));
            assert(reach_at(free, lists, c, j).contains(list[i] as nat));
        }
    }
}

/// Class `c`'s free list, distinct extents of whole units past the header within the memory, is
/// shorter than the memory has units.
#[verifier::spinoff_prover]
proof fn lemma_free_few(list: Seq<u64>, s: nat, len: nat)
    requires
        list.no_duplicates(),
        PAGE <= len,
        s >= 16,
        forall|i: int| 0 <= i < list.len() ==> #[trigger] list[i] >= PAGE && list[i] % 16 == 0 && list[i] + s <= len,
    ensures
        list.len() < len / 16,
{
    let units = Seq::new(list.len(), |i: int| list[i] as int / 16);
    assert(units.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < j < list.len() implies units[i] != units[j] by {
            assert(list[i] != list[j]);
            assert(list[i] as int / 16 != list[j] as int / 16) by (nonlinear_arith)
                requires list[i] != list[j], list[i] % 16 == 0, list[j] % 16 == 0;
        }
    }
    assert forall|i: int| 0 <= i < units.len() implies 256 <= #[trigger] units[i] < len / 16 by {
        assert(256 <= list[i] as int / 16 < len / 16) by (nonlinear_arith)
            requires list[i] >= 4096, list[i] + s <= len, s >= 16;
    }
    assert(len / 16 >= 256) by (nonlinear_arith) requires len >= 4096;
    lemma_few(units, 256, len as int / 16);
}

/// Class `c`'s free list lies as it says in any memory holding what `three` does.
#[verifier::spinoff_prover]
proof fn lemma_class_lies(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, id: Loc, one: Map<nat, u8>, two: Map<nat, u8>, three: Map<nat, u8>, c: int, contents: Seq<u8>)
    requires
        0 <= c < SLAB_CLASSES,
        free_held(free, lists, id),
        gathered(free, lists, carved, one, two, three),
        PAGE <= contents.len(),
        agrees(three, contents),
    ensures
        lies(lists[c], c, contents),
{
    let list = lists[c];
    lemma_page_divides(c);
    assert(size_of(c) >= 16) by (nonlinear_arith) requires size_of(c) % 16 == 0, size_of(c) > 0;
    assert forall|i: int| 0 <= i < list.len() implies {
        let o = #[trigger] list[i];
        &&& o >= PAGE
        &&& o % 16 == 0
        &&& o + size_of(c) <= contents.len()
        &&& u64_of(contents.subrange(o as int, o + 8)) == next_of(list, i)
        &&& i > 0 ==> u64_of(contents.subrange(o + 8, o + 16)) == list[i - 1]
    } by {
        assert(lists[c][i] == list[i]);
        lemma_free_entry(free, lists, carved, id, one, two, three, c, i, contents);
    }
    lemma_free_apart(free, lists, carved, id, one, two, three, c);
    lemma_free_few(list, size_of(c), contents.len());
    reveal(lies);
}

/// Class `c`'s free list and carved page are as [`left`] needs them in any memory of whole pages
/// holding what `three` does, for claims that took nothing past page 0.
#[verifier::spinoff_prover]
proof fn lemma_class_left(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, bumps: Seq<u64>, id: Loc, header: &Header, one: Map<nat, u8>, two: Map<nat, u8>, three: Map<nat, u8>, c: int, contents: Seq<u8>, claims: Claims)
    requires
        0 <= c < SLAB_CLASSES,
        free_held(free, lists, id),
        carved_held(carved, bumps, id),
        gathered(free, lists, carved, one, two, three),
        header.value(field::SLAB_HEADS + c) == (if lists[c].len() > 0 { lists[c][0] } else { 0 }),
        header.value(field::SLAB_BUMPS + c) == bumps[c],
        PAGE <= contents.len(),
        contents.len() % (PAGE as nat) == 0,
        agrees(three, contents),
        claims.len() == contents.len(),
        forall|u: int| 0 <= u < claims.len() / 16 && #[trigger] claims.taken(u) ==> u < 256,
    ensures
        super::check::class_left(lists[c], bumps[c], c, header, contents, claims),
{
    lemma_class_lies(free, lists, carved, id, one, two, three, c, contents);
    if bumps[c] != 0 {
        assert(carved.contains_key(c));
        assert forall|a: nat| reach(carved, c).contains(a) implies #[trigger] three.dom().contains(a) by {}
        lemma_carve(carved, bumps, id, c, three, contents);
    }
    assert forall|u: int| (covered(lists[c], c, u) || rest_of(bumps[c], u)) implies !#[trigger] claims.taken(u) by {
        reveal(in_extents);
        assert(u >= 0);
        lemma_region_at(free, lists, carved, bumps, id, one, two, three, c, u, (16 * u) as nat);
        assert(three.dom().contains((16 * u) as nat));
        assert(16 * u < contents.len());
        assert(256 <= u < claims.len() / 16) by (nonlinear_arith)
            requires 16 * u < claims.len(), 16 * u >= 4096, claims.len() % 4096 == 0;
    }
    assert forall|u: int| !(#[trigger] covered(lists[c], c, u) && rest_of(bumps[c], u)) by {
        if covered(lists[c], c, u) && rest_of(bumps[c], u) {
            lemma_covered_apart(free, lists, carved, bumps, id, one, two, three, c, u);
        }
    }
}

/// What the slabs left under a header they left under any header of the same fields.
pub(crate) proof fn lemma_same_fields(model: (Seq<Seq<u64>>, Seq<u64>, Seq<Seq<u64>>), a: &Header, b: &Header, contents: Seq<u8>, claims: Claims)
    requires
        forall|f: int| 0 <= f < FIELDS ==> #[trigger] a.value(f) == b.value(f),
        left(model, a, contents, claims),
    ensures
        left(model, b, contents, claims),
{
    assert forall|c: int| 0 <= c < SLAB_CLASSES implies super::check::class_left(#[trigger] model.0[c], model.1[c], c, b, contents, claims) by {
        assert(super::check::class_left(model.0[c], model.1[c], c, a, contents, claims));
        assert(a.value(field::SLAB_HEADS + c) == b.value(field::SLAB_HEADS + c));
        assert(a.value(field::SLAB_BUMPS + c) == b.value(field::SLAB_BUMPS + c));
    }
    assert forall|c: int| 0 <= c < SLAB_CLASSES implies #[trigger] b.value(field::SLAB_PAGES + c)
        == (if model.2[c].len() > 0 { model.2[c][0] } else { 0 }) by {
        assert(a.value(field::SLAB_PAGES + c) == b.value(field::SLAB_PAGES + c));
    }
}

/// Every byte of every unit of the slabs is in `three` and was not in `first`.
#[verifier::spinoff_prover]
proof fn lemma_units_gathered(free: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, carved: Map<int, Span>, bumps: Seq<u64>, id: Loc,
    model: (Seq<Seq<u64>>, Seq<u64>, Seq<Seq<u64>>), first: Map<nat, u8>, one: Map<nat, u8>, two: Map<nat, u8>, three: Map<nat, u8>)
    requires
        model.0 == lists,
        model.1 == bumps,
        free_held(free, lists, id),
        carved_held(carved, bumps, id),
        gathered(free, lists, carved, one, two, three),
        forall|a: nat| #[trigger] first.dom().contains(a) ==> one.dom().contains(a),
        forall|d: int, u: int, a: nat| 0 <= d < SLAB_CLASSES && #[trigger] fronts::covered(model.2[d], d, u) && #[trigger] in_unit(u, a)
            ==> one.dom().contains(a) && !first.dom().contains(a),
    ensures
        forall|u: int, a: nat| #[trigger] unit(model, u) && #[trigger] in_unit(u, a)
            ==> three.dom().contains(a) && !first.dom().contains(a),
        forall|u: int| #[trigger] unit(model, u)
            ==> three.dom().contains((16 * u) as nat) && !first.dom().contains((16 * u) as nat),
{
    assert forall|u: int, a: nat| #[trigger] unit(model, u) && #[trigger] in_unit(u, a)
        implies three.dom().contains(a) && !first.dom().contains(a) by {
        if exists|c: int| 0 <= c < SLAB_CLASSES && #[trigger] region(lists, bumps, c, u) {
            let c = choose|c: int| 0 <= c < SLAB_CLASSES && #[trigger] region(lists, bumps, c, u);
            lemma_region_at(free, lists, carved, bumps, id, one, two, three, c, u, a);
        } else {
            let d = choose|d: int| 0 <= d < SLAB_CLASSES && #[trigger] fronts::covered(model.2[d], d, u);
            assert(one.dom().contains(a));
            assert(two.dom().contains(a));
        }
    }
    assert forall|u: int| #[trigger] unit(model, u)
        implies three.dom().contains((16 * u) as nat) && !first.dom().contains((16 * u) as nat) by {
        reveal(in_extents);
        assert(u >= 0);
        assert(in_unit(u, (16 * u) as nat));
    }
}

impl Slabs {
    /// Gives every token the slabs hold to `into`, which held none of their bytes: the free
    /// extents, the pages being carved and the pages' front bytes. Any memory of whole pages
    /// holding what `into` then holds holds the slabs as their model says, for claims that took
    /// nothing past page 0.
    #[verifier::spinoff_prover]
    pub(crate) proof fn gather(tracked self, header: &Header, tracked into: &mut GhostSubmap<nat, u8>)
        requires
            self.wf(header),
            old(into).id() == header.id(),
        ensures
            final(into).id() == old(into).id(),
            forall|a: nat| #[trigger] old(into)@.dom().contains(a)
                ==> final(into)@.dom().contains(a) && final(into)@[a] == old(into)@[a],
            forall|u: int| #[trigger] unit(self.model(), u)
                ==> final(into)@.dom().contains((16 * u) as nat) && !old(into)@.dom().contains((16 * u) as nat),
            forall|u: int, a: nat| #[trigger] unit(self.model(), u) && #[trigger] in_unit(u, a)
                ==> final(into)@.dom().contains(a) && !old(into)@.dom().contains(a),
            forall|contents: Seq<u8>, claims: Claims| PAGE <= contents.len() && contents.len() % (PAGE as nat) == 0
                && agrees(final(into)@, contents) && claims.len() == contents.len()
                && (forall|u: int| 0 <= u < claims.len() / 16 && #[trigger] claims.taken(u) ==> u < 256)
                ==> #[trigger] left(self.model(), header, contents, claims),
    {
        let ghost (lists, bumps, free, carved, id) = (self.lists@, self.bumps@, self.free@, self.carved@, header.id());
        let ghost fl = self.fronts.lists();
        let ghost model = self.model();
        assert(self.laid(header));
        assert forall|c: int| 0 <= c < SLAB_CLASSES implies {
            &&& (#[trigger] lists[c]).no_duplicates()
            &&& header.value(field::SLAB_HEADS + c) == (if lists[c].len() > 0 { lists[c][0] } else { 0 })
            &&& header.value(field::SLAB_BUMPS + c) == bumps[c]
            &&& (bumps[c] == 0 <==> !carved.contains_key(c))
        } by {
            assert(self.class_wf(header, c));
        }
        assert forall|c: int, i: int| #![trigger lists[c][i]] 0 <= c < SLAB_CLASSES && 0 <= i < lists[c].len()
            implies extent_held(free, id, c, lists[c][i], next_of(lists[c], i), if i > 0 { Some(lists[c][i - 1]) } else { None }) by {
            assert(self.class_wf(header, c));
            assert(self.entry_wf(id, c, lists[c], i));
            reveal(backs);
        }
        assert(free_held(free, lists, id));
        assert forall|c: int| 0 <= c < SLAB_CLASSES && #[trigger] carved.contains_key(c) implies {
            let rest = carved[c];
            &&& rest.id() == id
            &&& rest.start() == bumps[c]
            &&& rest.bytes().len() > 0
            &&& rest.bytes().len() % size_of(c) == 0
            &&& rest.bytes().len() <= PAGE
            &&& rest.end() % (PAGE as nat) == 0
            &&& bumps[c] >= PAGE
        } by {
            assert(self.class_wf(header, c));
        }
        assert(bumps.len() == SLAB_CLASSES);
        assert forall|c: int| 0 <= c < SLAB_CLASSES implies (bumps[c] == 0 <==> !#[trigger] carved.contains_key(c)) by {
            assert(self.class_wf(header, c));
        }
        assert(carved_held(carved, bumps, id));
        let ghost first = into@;
        let tracked Slabs { free: fm, carved: cm, fronts, .. } = self;
        fronts.gather(header, into);
        let ghost one = into@;
        let tracked fm = fm.get();
        gather_lists(fm, lists, SLAB_CLASSES as int, into);
        let ghost two = into@;
        let tracked cm = cm.get();
        gather_some(cm, SLAB_CLASSES as int, into);
        let ghost three = into@;
        assert(gathered(free, lists, carved, one, two, three));
        assert(model.2 == fl);
        lemma_units_gathered(free, lists, carved, bumps, id, model, first, one, two, three);
        assert forall|contents: Seq<u8>, claims: Claims| PAGE <= contents.len() && contents.len() % (PAGE as nat) == 0
            && agrees(three, contents) && claims.len() == contents.len()
            && (forall|u: int| 0 <= u < claims.len() / 16 && #[trigger] claims.taken(u) ==> u < 256)
            implies #[trigger] left(model, header, contents, claims) by {
            assert forall|c: int| 0 <= c < SLAB_CLASSES implies super::check::class_left(#[trigger] lists[c], bumps[c], c, header, contents, claims) by {
                lemma_class_left(free, lists, carved, bumps, id, header, one, two, three, c, contents, claims);
            }
            assert forall|c: int, d: int, u: int| #![trigger region(lists, bumps, c, u), region(lists, bumps, d, u)]
                0 <= c < d < SLAB_CLASSES implies !(region(lists, bumps, c, u) && region(lists, bumps, d, u)) by {
                if region(lists, bumps, c, u) && region(lists, bumps, d, u) {
                    reveal(in_extents);
                    lemma_region_at(free, lists, carved, bumps, id, one, two, three, c, u, (16 * u) as nat);
                    lemma_region_at(free, lists, carved, bumps, id, one, two, three, d, u, (16 * u) as nat);
                    lemma_in_class_apart(free, lists, carved, one, two, three, c, d, (16 * u) as nat);
                }
            }
            assert forall|a: nat| #[trigger] one.dom().contains(a) implies a < contents.len() && contents[a as int] == one[a] by {
                assert(two.dom().contains(a));
                assert(three.dom().contains(a));
            }
            assert(agrees(one, contents));
            assert(fronts::left(fl, header, contents, claims));
            assert forall|c: int, d: int, u: int| #![trigger region(lists, bumps, c, u), fronts::covered(fl[d], d, u)]
                0 <= c < SLAB_CLASSES && 0 <= d < SLAB_CLASSES implies !(region(lists, bumps, c, u) && fronts::covered(fl[d], d, u)) by {
                if region(lists, bumps, c, u) && fronts::covered(fl[d], d, u) {
                    reveal(in_extents);
                    lemma_region_at(free, lists, carved, bumps, id, one, two, three, c, u, (16 * u) as nat);
                }
            }
        }
    }
}

} // verus!
