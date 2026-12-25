//! Sorting a few halves by insertion: counting them by their digits, as the passes do, costs
//! the same however few there are.

#[cfg(verus_keep_ghost)]
use super::super::sorts_before;
#[cfg(verus_keep_ghost)]
use super::numbers::ascending;
#[cfg(verus_keep_ghost)]
use super::spread::{lemma_lex, sorted_by};
use super::{Half, in_turn};
#[cfg(verus_keep_ghost)]
use super::{full, lemma_rank_fits, lemma_rest, rest, two32, two64};
#[cfg(verus_keep_ghost)]
use crate::record::rank_of;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The order the halves are compared in is that of what orders them.
proof fn lemma_turn(a: Half, b: Half)
    ensures
        sorts_before(a.seen(), b.seen()) ==> full(a) <= full(b),
        !sorts_before(a.seen(), b.seen()) ==> full(b) <= full(a),
{
    lemma_rest(a);
    lemma_rest(b);
    lemma_rank_fits(a.key);
    lemma_rank_fits(b.key);
    lemma_lex(a.node as int, rest(a), b.node as int, rest(b), two64());
    lemma_lex(b.node as int, rest(b), a.node as int, rest(a), two64());
    lemma_lex(rank_of(a.key) as int, a.other as int, rank_of(b.key) as int, b.other as int, two32());
    lemma_lex(rank_of(b.key) as int, b.other as int, rank_of(a.key) as int, a.other as int, two32());
}

/// Two items changing places keeps the items there are.
pub(super) proof fn lemma_swapped<T>(s: Seq<T>, j: int)
    requires
        0 < j < s.len(),
    ensures
        s.update(j - 1, s[j]).update(j, s[j - 1]).to_multiset() == s.to_multiset(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let t = s.update(j - 1, s[j]);
    vstd::seq_lib::to_multiset_update(s, j - 1, s[j]);
    vstd::seq_lib::to_multiset_update(t, j, s[j - 1]);
    assert(s.to_multiset().count(s[j]) > 0) by {
        s.to_multiset_ensures();
        assert(s.contains(s[j]));
    }
    assert(s.to_multiset().count(s[j - 1]) > 0) by {
        s.to_multiset_ensures();
        assert(s.contains(s[j - 1]));
    }
    assert(t.update(j, s[j - 1]).to_multiset() =~= s.to_multiset());
}

} // verus!

/// `a` in order: by node, the rank of the key, then the other end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(a)@.to_multiset() == old(a)@.to_multiset(),
        sorted_by(final(a)@, |h: Half| full(h)),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
pub(super) fn sort_few(a: &mut [Half]) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = a@;
    }
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            a@.len() == was.len(),
            a@.to_multiset() == was.to_multiset(),
            forall|p: int, q: int| #![trigger a@[p], a@[q]] 0 <= p <= q < i && q < a@.len() ==> full(a@[p]) <= full(a@[q]),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        let mut j = i;
        // Bound: slice: `j` counts down an index into `a`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < a@.len(),
                a@.len() == was.len(),
                a@.to_multiset() == was.to_multiset(),
                forall|p: int, q: int| #![trigger a@[p], a@[q]] 0 <= p <= q <= i && p != j && q != j ==> full(a@[p]) <= full(a@[q]),
                forall|q: int| j < q <= i ==> full(a@[j as int]) <= full(#[trigger] a@[q]),
            decreases j,
        ))]
        while j > 0 && !in_turn(&a[j - 1], &a[j]) {
            let (left, right) = (a[j - 1], a[j]);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_turn(left, right);
                lemma_swapped(a@, j as int);
            }
            a[j - 1] = right;
            a[j] = left;
            j -= 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if j > 0 {
                lemma_turn(a@[j - 1], a@[j as int]);
            }
        }
        i += 1;
    }
}

/// `a` in ascending order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(a)@.to_multiset() == old(a)@.to_multiset(),
        ascending(final(a)@),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
pub(super) fn sort_few_numbers(a: &mut [u64]) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = a@;
    }
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            a@.len() == was.len(),
            a@.to_multiset() == was.to_multiset(),
            forall|p: int, q: int| #![trigger a@[p], a@[q]] 0 <= p <= q < i && q < a@.len() ==> a@[p] <= a@[q],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        let mut j = i;
        // Bound: slice: `j` counts down an index into `a`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < a@.len(),
                a@.len() == was.len(),
                a@.to_multiset() == was.to_multiset(),
                forall|p: int, q: int| #![trigger a@[p], a@[q]] 0 <= p <= q <= i && p != j && q != j ==> a@[p] <= a@[q],
                forall|q: int| j < q <= i ==> a@[j as int] <= #[trigger] a@[q],
            decreases j,
        ))]
        while j > 0 && a[j - 1] > a[j] {
            let (left, right) = (a[j - 1], a[j]);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_swapped(a@, j as int);
            }
            a[j - 1] = right;
            a[j] = left;
            j -= 1;
        }
        i += 1;
    }
}
