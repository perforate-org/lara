//! Sums of what each item of a sequence adds to a multiset of edges, which any order of the
//! same items adds up to alike.

use super::super::model::Edge;
use vstd::multiset::Multiset;
use vstd::prelude::*;

verus! {

/// What the items of `s` add up to, each adding `f` of it.
pub(super) open spec fn total<A>(s: Seq<A>, f: spec_fn(A) -> Multiset<Edge>) -> Multiset<Edge>
    decreases s.len(),
{
    if s.len() == 0 {
        Multiset::empty()
    } else {
        total(s.drop_last(), f).add(f(s.last()))
    }
}

/// Two sequences add up to what each adds up to.
pub(super) proof fn lemma_total_append<A>(a: Seq<A>, b: Seq<A>, f: spec_fn(A) -> Multiset<Edge>)
    ensures
        total(a + b, f) == total(a, f).add(total(b, f)),
    decreases b.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(total(a, f).add(Multiset::empty()) =~= total(a, f));
    } else {
        lemma_total_append(a, b.drop_last(), f);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(total(a + b, f) =~= total(a, f).add(total(b, f)));
    }
}

/// A sequence adds up to what it does without its item `j`, and that item.
pub(super) proof fn lemma_total_remove<A>(s: Seq<A>, j: int, f: spec_fn(A) -> Multiset<Edge>)
    requires
        0 <= j < s.len(),
    ensures
        total(s, f) == total(s.remove(j), f).add(f(s[j])),
    decreases s.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if j == s.len() - 1 {
        assert(s.remove(j) =~= s.drop_last());
    } else {
        lemma_total_remove(s.drop_last(), j, f);
        assert(s.remove(j).drop_last() =~= s.drop_last().remove(j));
        assert(s.remove(j).last() == s.last());
        assert(total(s, f) =~= total(s.remove(j), f).add(f(s[j])));
    }
}

/// Sequences of the same items add up alike.
pub(super) proof fn lemma_total_perm<A>(a: Seq<A>, b: Seq<A>, f: spec_fn(A) -> Multiset<Edge>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        total(a, f) == total(b, f),
    decreases a.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    if a.len() == 0 {
        assert(a.to_multiset().len() == 0);
        assert(b.to_multiset().len() == b.len());
        assert(b.len() == 0);
    } else {
        let x = a.last();
        assert(a[a.len() - 1] == x);
        assert(a.contains(x));
        assert(a.to_multiset().count(x) > 0);
        assert(b.to_multiset().count(x) > 0);
        assert(b.contains(x));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
        assert(a.drop_last() =~= a.remove(a.len() - 1));
        vstd::seq_lib::to_multiset_remove(a, a.len() - 1);
        vstd::seq_lib::to_multiset_remove(b, j);
        lemma_total_perm(a.drop_last(), b.remove(j), f);
        lemma_total_remove(b, j, f);
    }
}

/// Sequences whose items add, one by one, alike add up alike.
pub(super) proof fn lemma_total_same<A, B>(a: Seq<A>, f: spec_fn(A) -> Multiset<Edge>, b: Seq<B>, g: spec_fn(B) -> Multiset<Edge>)
    requires
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] f(a[k]) == g(b[k]),
    ensures
        total(a, f) == total(b, g),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_total_same(a.drop_last(), f, b.drop_last(), g);
        assert(f(a.last()) == g(b.last()));
    }
}

/// An edge the items add up to is one some item adds.
pub(super) proof fn lemma_total_has<A>(s: Seq<A>, f: spec_fn(A) -> Multiset<Edge>, x: Edge)
    requires
        total(s, f).count(x) > 0,
    ensures
        exists|k: int| 0 <= k < s.len() && #[trigger] f(s[k]).count(x) > 0,
    decreases s.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if s.len() > 0 {
        if f(s.last()).count(x) == 0 {
            lemma_total_has(s.drop_last(), f, x);
            let k = choose|k: int| 0 <= k < s.len() - 1 && #[trigger] f(s.drop_last()[k]).count(x) > 0;
            assert(s.drop_last()[k] == s[k]);
        } else {
            assert(f(s[s.len() - 1]).count(x) > 0);
        }
    }
}

} // verus!
