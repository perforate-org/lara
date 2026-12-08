//! What an index's counts mean, for the proofs: a run of postings in key order, the units of count
//! before a key, and the posting that holds a given unit. Leaves and the tree are both read
//! against these; only the key comparison runs.

#[cfg(verus_keep_ghost)]
use super::Posting;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Whether key `a` is at or below key `b`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == !precedes(b, a),
))]
#[inline]
pub(super) const fn at_or_below(a: (u32, u32), b: (u32, u32)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 <= b.1)
}

#[cfg(verus_keep_ghost)]
verus! {

/// A posting's key: its target, then its block.
pub(crate) open spec fn key(p: Posting) -> (u32, u32) {
    (p.target, p.block)
}

/// Whether key `a` comes before key `b`: by target, then block.
pub(crate) open spec fn precedes(a: (u32, u32), b: (u32, u32)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
}

/// The units of count in `s`.
pub(crate) open spec fn units(s: Seq<Posting>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        units(s.drop_last()) + s.last().count as nat
    }
}

/// The units of count in the postings of `s` whose keys come before `k`.
pub(crate) open spec fn before(s: Seq<Posting>, k: (u32, u32)) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        before(s.drop_last(), k) + if precedes(key(s.last()), k) {
            s.last().count as nat
        } else {
            0nat
        }
    }
}

/// `p` holds unit `rank` of `s`'s count (0-based), as its unit `within`.
pub(crate) open spec fn picks(s: Seq<Posting>, rank: nat, p: Posting, within: nat) -> bool {
    exists|i: int|
        0 <= i < s.len() && #[trigger] s[i] == p && units(s.take(i)) + within == rank && within
            < p.count
}

/// Every key in `s` comes before `k`.
pub(crate) open spec fn all_before(s: Seq<Posting>, k: (u32, u32)) -> bool {
    forall|i: int| 0 <= i < s.len() ==> precedes(key(#[trigger] s[i]), k)
}

/// No key in `s` comes before `k`.
pub(crate) open spec fn none_before(s: Seq<Posting>, k: (u32, u32)) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !precedes(key(#[trigger] s[i]), k)
}

/// The keys of `s` increase.
pub(crate) open spec fn sorted(s: Seq<Posting>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> precedes(key(#[trigger] s[i]), key(#[trigger] s[j]))
}

/// Every key of `a` comes before every key of `b`.
pub(crate) open spec fn below(a: Seq<Posting>, b: Seq<Posting>) -> bool {
    forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() ==> precedes(key(#[trigger] a[i]), key(#[trigger] b[j]))
}

/// Keys order strictly: a key before a key at or before a third comes before it too.
pub(crate) proof fn lemma_precedes_trans(a: (u32, u32), b: (u32, u32), c: (u32, u32))
    ensures
        precedes(a, b) && !precedes(c, b) ==> precedes(a, c),
        !precedes(a, b) && precedes(c, b) ==> !precedes(a, c),
        !precedes(a, b) && !precedes(b, c) ==> !precedes(a, c),
{
}

/// Two sorted runs, the first below the second, make a sorted run.
pub(crate) proof fn lemma_sorted_add(a: Seq<Posting>, b: Seq<Posting>)
    requires
        sorted(a),
        sorted(b),
        below(a, b),
    ensures
        sorted(a + b),
{
    assert forall|i: int, j: int| 0 <= i < j < (a + b).len() implies precedes(key(#[trigger] (a + b)[i]), key(#[trigger] (a + b)[j])) by {
        if j < a.len() {
        } else if i < a.len() {
            assert(precedes(key(a[i]), key(b[j - a.len()])));
        } else {
            assert(precedes(key(b[i - a.len()]), key(b[j - a.len()])));
        }
    }
}

/// Units add up over runs.
pub(crate) proof fn lemma_units_add(a: Seq<Posting>, b: Seq<Posting>)
    ensures
        units(a + b) == units(a) + units(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_units_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// Counts before a key add up over runs.
pub(crate) proof fn lemma_before_add(a: Seq<Posting>, b: Seq<Posting>, k: (u32, u32))
    ensures
        before(a + b, k) == before(a, k) + before(b, k),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_before_add(a, b.drop_last(), k);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// A run whose keys all come before `k` counts whole before it.
pub(crate) proof fn lemma_all_before(s: Seq<Posting>, k: (u32, u32))
    requires
        all_before(s, k),
    ensures
        before(s, k) == units(s),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(precedes(key(s[s.len() - 1]), k));
        lemma_all_before(s.drop_last(), k);
    }
}

/// A run with no key before `k` counts nothing before it.
pub(crate) proof fn lemma_none_before(s: Seq<Posting>, k: (u32, u32))
    requires
        none_before(s, k),
    ensures
        before(s, k) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(!precedes(key(s[s.len() - 1]), k));
        lemma_none_before(s.drop_last(), k);
    }
}

/// What comes before a key is part of the whole.
pub(crate) proof fn lemma_before_bound(s: Seq<Posting>, k: (u32, u32))
    ensures
        before(s, k) <= units(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_before_bound(s.drop_last(), k);
    }
}

/// A unit of a run's first part is picked in the whole as it is in the part.
pub(crate) proof fn lemma_picks_front(a: Seq<Posting>, b: Seq<Posting>, rank: nat, p: Posting, within: nat)
    requires
        picks(a, rank, p, within),
    ensures
        picks(a + b, rank, p, within),
{
    let i = choose|i: int|
        0 <= i < a.len() && #[trigger] a[i] == p && units(a.take(i)) + within == rank && within
            < p.count;
    assert((a + b).take(i) =~= a.take(i));
    assert((a + b)[i] == p);
}

/// A unit past a run's first part is picked in the whole where it is in the rest, counted on from
/// the first part's total.
pub(crate) proof fn lemma_picks_back(a: Seq<Posting>, b: Seq<Posting>, rank: nat, p: Posting, within: nat)
    requires
        picks(b, rank, p, within),
    ensures
        picks(a + b, units(a) + rank, p, within),
{
    let i = choose|i: int|
        0 <= i < b.len() && #[trigger] b[i] == p && units(b.take(i)) + within == rank && within
            < p.count;
    assert((a + b).take(a.len() + i) =~= a + b.take(i));
    lemma_units_add(a, b.take(i));
    assert((a + b)[a.len() + i] == p);
}

/// A unit is picked only below the units.
pub(crate) proof fn lemma_picks_bound(s: Seq<Posting>, rank: nat, p: Posting, within: nat)
    requires
        picks(s, rank, p, within),
    ensures
        rank < units(s),
{
    let i = choose|i: int|
        0 <= i < s.len() && #[trigger] s[i] == p && units(s.take(i)) + within == rank && within
            < p.count;
    assert(s =~= s.take(i) + s.subrange(i, s.len() as int));
    lemma_units_add(s.take(i), s.subrange(i, s.len() as int));
    let rest = s.subrange(i, s.len() as int);
    assert(rest =~= seq![p] + rest.subrange(1, rest.len() as int));
    lemma_units_add(seq![p], rest.subrange(1, rest.len() as int));
    assert(seq![p].drop_last() =~= Seq::<Posting>::empty());
}

/// What comes before a key also comes before a later one.
pub(crate) proof fn lemma_before_mono(s: Seq<Posting>, k: (u32, u32), l: (u32, u32))
    requires
        !precedes(l, k),
    ensures
        before(s, k) <= before(s, l),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_before_mono(s.drop_last(), k, l);
    }
}

/// A run that counts less before `k` than in all holds a key not before `k`, among postings
/// with a count.
pub(crate) proof fn lemma_some_after(s: Seq<Posting>, k: (u32, u32)) -> (i: int)
    requires
        before(s, k) < units(s),
    ensures
        0 <= i < s.len(),
        !precedes(key(s[i]), k),
    decreases s.len(),
{
    let n = s.len() - 1;
    if before(s.drop_last(), k) < units(s.drop_last()) {
        let i = lemma_some_after(s.drop_last(), k);
        assert(s.drop_last()[i] == s[i]);
        i
    } else {
        lemma_before_bound(s.drop_last(), k);
        n
    }
}

/// In a sorted run, the posting holding a unit at or past the count before `k` has a key not
/// before `k`, and one whose key is not before `k` holds a unit at or past it.
pub(crate) proof fn lemma_picks_order(s: Seq<Posting>, rank: nat, p: Posting, within: nat, k: (u32, u32))
    requires
        sorted(s),
        picks(s, rank, p, within),
    ensures
        !precedes(key(p), k) ==> before(s, k) <= rank,
        precedes(key(p), k) ==> rank < before(s, k),
{
    let i = choose|i: int|
        0 <= i < s.len() && #[trigger] s[i] == p && units(s.take(i)) + within == rank && within
            < p.count;
    let head = s.take(i);
    let tail = s.skip(i);
    assert(s =~= head + tail);
    lemma_before_add(head, tail, k);
    lemma_before_bound(head, k);
    if !precedes(key(p), k) {
        assert(none_before(tail, k)) by {
            assert forall|j: int| 0 <= j < tail.len() implies !precedes(key(#[trigger] tail[j]), k) by {
                if j > 0 {
                    assert(precedes(key(s[i]), key(s[i + j])));
                }
                lemma_precedes_trans(key(s[i + j]), key(p), k);
            }
        }
        lemma_none_before(tail, k);
    } else {
        let upto = s.take(i + 1);
        let rest = s.skip(i + 1);
        assert(s =~= upto + rest);
        lemma_before_add(upto, rest, k);
        assert(all_before(upto, k)) by {
            assert forall|j: int| 0 <= j < upto.len() implies precedes(key(#[trigger] upto[j]), k) by {
                if j < i {
                    assert(precedes(key(s[j]), key(s[i])));
                }
            }
        }
        lemma_all_before(upto, k);
        assert(upto.drop_last() =~= head);
    }
}

/// In a sorted run, nothing from the first key not before `k` on counts before it.
pub(crate) proof fn lemma_before_stop(s: Seq<Posting>, i: int, k: (u32, u32))
    requires
        sorted(s),
        0 <= i < s.len(),
        !precedes(key(s[i]), k),
    ensures
        before(s, k) == before(s.take(i), k),
{
    let head = s.take(i);
    let tail = s.skip(i);
    assert(s =~= head + tail);
    assert forall|j: int| 0 <= j < tail.len() implies !precedes(key(#[trigger] tail[j]), k) by {
        if j > 0 {
            assert(precedes(key(s[i]), key(s[i + j])));
        }
        lemma_precedes_trans(key(s[i + j]), key(s[i]), k);
    }
    lemma_none_before(tail, k);
    lemma_before_add(head, tail, k);
}

/// Counting on over a run's next posting, a key before `k`: the count before `k` so far grows by
/// its count, and stays within the run's units.
pub(crate) proof fn lemma_before_step(s: Seq<Posting>, i: int, k: (u32, u32))
    requires
        0 <= i < s.len(),
        all_before(s.take(i), k),
        precedes(key(s[i]), k),
    ensures
        all_before(s.take(i + 1), k),
        before(s.take(i + 1), k) == before(s.take(i), k) + s[i].count,
        before(s.take(i + 1), k) <= units(s),
{
    let next = s.take(i + 1);
    assert(next.drop_last() =~= s.take(i));
    lemma_all_before(next, k);
    lemma_units_add(next, s.skip(i + 1));
    assert(next + s.skip(i + 1) =~= s);
}

/// Counting on over a run's next posting: its units so far grow by its count.
pub(crate) proof fn lemma_units_step(s: Seq<Posting>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        units(s.take(i + 1)) == units(s.take(i)) + s[i].count,
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

} // verus!
