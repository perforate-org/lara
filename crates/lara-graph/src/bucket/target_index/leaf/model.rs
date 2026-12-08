//! A leaf as the proofs see it: the postings of each segment its table lists, in table order.
//! The table's reads are trusted to give each segment's first key and total; nothing here runs.

#[cfg(verus_keep_ghost)]
use super::Leaf;
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::Posting;
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::counted::{
    all_before, before, below, key, lemma_all_before, lemma_before_add, lemma_none_before,
    lemma_picks_back, lemma_picks_front, lemma_precedes_trans, lemma_units_add, none_before, picks,
    precedes, sorted, units,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The segments `l`'s table lists.
pub(super) uninterp spec fn seg_len(l: Leaf<'_>) -> nat;

/// The postings of segment `i` of `l`.
pub(super) uninterp spec fn segment(l: Leaf<'_>, i: int) -> Seq<Posting>;

/// The postings of segments `i..j`, in order.
pub(super) open spec fn from(l: Leaf<'_>, i: int, j: int) -> Seq<Posting>
    decreases j - i,
{
    if j <= i {
        Seq::empty()
    } else {
        from(l, i, j - 1) + segment(l, j - 1)
    }
}

/// Every posting of `l`.
pub(super) open spec fn postings(l: Leaf<'_>) -> Seq<Posting> {
    from(l, 0, seg_len(l) as int)
}

/// The units of count in segments `i..j`.
pub(super) open spec fn units_in(l: Leaf<'_>, i: int, j: int) -> nat {
    units(from(l, i, j))
}

/// `l` holds sorted, non-empty segments, each below the next, with a total that fits.
pub(super) open spec fn formed(l: Leaf<'_>) -> bool {
    &&& seg_len(l) < 0x1_0000
    &&& forall|i: int| 0 <= i < seg_len(l) ==> #[trigger] segment(l, i).len() >= 1 && sorted(segment(l, i))
    &&& forall|i: int, j: int| 0 <= i < j < seg_len(l) ==> below(#[trigger] segment(l, i), #[trigger] segment(l, j))
    &&& units(postings(l)) <= u32::MAX
}

/// Segments `i..k` are segments `i..j` then `j..k`.
pub(super) proof fn lemma_from_split(l: Leaf<'_>, i: int, j: int, k: int)
    requires
        i <= j <= k,
    ensures
        from(l, i, k) == from(l, i, j) + from(l, j, k),
        units_in(l, i, k) == units_in(l, i, j) + units_in(l, j, k),
    decreases k - j,
{
    if j == k {
        assert(from(l, i, j) + from(l, j, k) =~= from(l, i, j));
    } else {
        lemma_from_split(l, i, j, k - 1);
        assert(from(l, i, k) =~= from(l, i, j) + from(l, j, k));
    }
    lemma_units_add(from(l, i, j), from(l, j, k));
}

/// Segments `i..i + 1` are segment `i`.
pub(super) proof fn lemma_from_one(l: Leaf<'_>, i: int)
    ensures
        from(l, i, i + 1) == segment(l, i),
{
    assert(from(l, i, i) == Seq::<Posting>::empty());
    assert(from(l, i, i + 1) == from(l, i, i) + segment(l, i));
    assert(Seq::<Posting>::empty() + segment(l, i) =~= segment(l, i));
}

/// Units of one segment, and units of segments within the leaf fit.
pub(super) proof fn lemma_units_one(l: Leaf<'_>, i: int, j: int)
    requires
        formed(l),
        0 <= i <= j <= seg_len(l),
    ensures
        units_in(l, i, j) <= units(postings(l)),
        i < j ==> units_in(l, i, i + 1) == units(segment(l, i)),
{
    lemma_from_split(l, 0, i, seg_len(l) as int);
    lemma_from_split(l, i, j, seg_len(l) as int);
    if i < j {
        lemma_from_one(l, i);
    }
}

/// Every posting of segments `i..j` satisfies what every posting of each of them does.
pub(super) proof fn lemma_from_all(l: Leaf<'_>, i: int, j: int, f: spec_fn(Posting) -> bool)
    requires
        forall|m: int, x: int| i <= m < j && 0 <= x < segment(l, m).len() ==> f(#[trigger] segment(l, m)[x]),
    ensures
        forall|x: int| 0 <= x < from(l, i, j).len() ==> f(#[trigger] from(l, i, j)[x]),
    decreases j - i,
{
    if i < j {
        lemma_from_all(l, i, j - 1, f);
        assert forall|x: int| 0 <= x < from(l, i, j).len() implies f(#[trigger] from(l, i, j)[x]) by {
            let head = from(l, i, j - 1);
            if x >= head.len() {
                assert(from(l, i, j)[x] == segment(l, j - 1)[x - head.len()]);
            } else {
                assert(from(l, i, j)[x] == head[x]);
            }
        }
    }
}

/// In a formed leaf, the count before `k` is the units of the segments before `s`, then what
/// segment `s` counts: when segment `s` starts at or below `k` (or is the first) and the next
/// starts above it.
pub(super) proof fn lemma_before_at(l: Leaf<'_>, s: int, k: (u32, u32))
    requires
        formed(l),
        0 <= s < seg_len(l),
        s > 0 ==> !precedes(k, key(segment(l, s)[0])),
        s + 1 < seg_len(l) ==> precedes(k, key(segment(l, s + 1)[0])),
    ensures
        before(postings(l), k) == units_in(l, 0, s) + before(segment(l, s), k),
{
    let n = seg_len(l) as int;
    lemma_from_split(l, 0, s, n);
    lemma_from_split(l, s, s + 1, n);
    lemma_from_one(l, s);
    let head = from(l, 0, s);
    let rest = from(l, s + 1, n);
    lemma_before_add(head, from(l, s, n), k);
    lemma_before_add(segment(l, s), rest, k);
    if s > 0 {
        let first = key(segment(l, s)[0]);
        assert forall|m: int, x: int| 0 <= m < s && 0 <= x < segment(l, m).len() implies (|p: Posting| precedes(key(p), k))(#[trigger] segment(l, m)[x]) by {
            assert(below(segment(l, m), segment(l, s)));
            assert(precedes(key(segment(l, m)[x]), first));
            lemma_precedes_trans(key(segment(l, m)[x]), first, k);
        }
        lemma_from_all(l, 0, s, |p: Posting| precedes(key(p), k));
        lemma_all_before(head, k);
    } else {
        assert(head =~= Seq::<Posting>::empty());
    }
    if s + 1 < n {
        let next = key(segment(l, s + 1)[0]);
        assert forall|m: int, x: int| s + 1 <= m < n && 0 <= x < segment(l, m).len() implies (|p: Posting| !precedes(key(p), k))(#[trigger] segment(l, m)[x]) by {
            let here = key(segment(l, m)[x]);
            if m > s + 1 {
                assert(below(segment(l, s + 1), segment(l, m)));
                assert(precedes(key(segment(l, s + 1)[0]), here));
            } else if x > 0 {
                assert(sorted(segment(l, m)));
                assert(precedes(key(segment(l, m)[0]), here));
            }
        }
        lemma_from_all(l, s + 1, n, |p: Posting| !precedes(key(p), k));
        lemma_none_before(rest, k);
    } else {
        assert(rest =~= Seq::<Posting>::empty());
    }
}

/// A unit of segment `s` is picked in the leaf counted on from the segments before it.
pub(super) proof fn lemma_picks_at(l: Leaf<'_>, s: int, rank: nat, p: Posting, within: nat)
    requires
        0 <= s < seg_len(l),
        picks(segment(l, s), rank, p, within),
    ensures
        picks(postings(l), units_in(l, 0, s) + rank, p, within),
{
    let n = seg_len(l) as int;
    lemma_from_split(l, 0, s, n);
    lemma_from_split(l, s, s + 1, n);
    lemma_from_one(l, s);
    lemma_picks_back(from(l, 0, s), segment(l, s), rank, p, within);
    lemma_from_split(l, 0, s, s + 1);
    lemma_picks_front(from(l, 0, s + 1), from(l, s + 1, n), units_in(l, 0, s) + rank, p, within);
    assert(from(l, 0, s + 1) + from(l, s + 1, n) == postings(l));
}

} // verus!
