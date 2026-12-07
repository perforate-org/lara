//! What a batch allocation adds: the extents it hands out, each new and once.

use vstd::prelude::*;

use super::model::*;
use crate::store::page_store::{ByteClass, Extent};

verus! {

/// The keys of `out`.
pub(in crate::store::page_store) open spec fn keys(out: Seq<Extent>) -> ISet<Key> {
    ISet::new(|k: Key| exists|i: int| 0 <= i < out.len() && key(out[i]) == k)
}

/// `b` is `a` with the extents of `out`, each of `class`, not in `a` and named once.
pub(in crate::store::page_store) open spec fn added(a: ISet<Key>, b: ISet<Key>, out: Seq<Extent>, class: ByteClass) -> bool {
    &&& forall|i: int| 0 <= i < out.len() ==> (#[trigger] out[i]).spec_class() == class && !a.contains(key(out[i]))
    &&& forall|i: int, j: int| 0 <= i < j < out.len() ==> key(#[trigger] out[i]) != key(#[trigger] out[j])
    &&& b == a.union(keys(out))
}

/// Nothing added yet.
pub(super) proof fn lemma_added_none(a: ISet<Key>, class: ByteClass)
    ensures
        added(a, a, Seq::empty(), class),
{
    assert(a.union(keys(Seq::empty())) =~= a);
}

/// One more extent, new to `b`.
pub(super) proof fn lemma_added_push(a: ISet<Key>, b: ISet<Key>, out: Seq<Extent>, class: ByteClass, e: Extent)
    requires
        added(a, b, out, class),
        !b.contains(key(e)),
        e.spec_class() == class,
    ensures
        added(a, b.insert(key(e)), out.push(e), class),
{
    let out2 = out.push(e);
    assert forall|i: int| 0 <= i < out.len() implies key(#[trigger] out[i]) != key(e) by {
        assert(keys(out).contains(key(out[i])));
    }
    assert forall|i: int| 0 <= i < out2.len() implies (#[trigger] out2[i]).spec_class() == class && !a.contains(key(out2[i])) by {
        if i < out.len() {
            assert(out2[i] == out[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < out2.len() implies key(#[trigger] out2[i]) != key(#[trigger] out2[j]) by {
        assert(out2[i] == out[i]);
        if j < out.len() {
            assert(out2[j] == out[j]);
        }
    }
    assert forall|k: Key| #[trigger] keys(out2).contains(k) == (keys(out).contains(k) || k == key(e)) by {
        if keys(out).contains(k) {
            let i = choose|i: int| 0 <= i < out.len() && key(out[i]) == k;
            assert(out2[i] == out[i]);
        }
        if k == key(e) {
            assert(out2[out.len() as int] == e);
        }
        if keys(out2).contains(k) {
            let i = choose|i: int| 0 <= i < out2.len() && key(out2[i]) == k;
            if i < out.len() {
                assert(out2[i] == out[i]);
            }
        }
    }
    assert(b.insert(key(e)) =~= a.union(keys(out2)));
}

/// The last extent given back: what remains is `a` with the extents before it.
pub(super) proof fn lemma_added_pop(a: ISet<Key>, b: ISet<Key>, out: Seq<Extent>, class: ByteClass)
    requires
        added(a, b, out, class),
        out.len() > 0,
    ensures
        b.contains(key(out.last())),
        added(a, b.remove(key(out.last())), out.drop_last(), class),
{
    let n = out.len() - 1;
    let e = out[n];
    let rest = out.drop_last();
    assert(keys(out).contains(key(e)));
    assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).spec_class() == class && !a.contains(key(rest[i])) by {
        assert(rest[i] == out[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < rest.len() implies key(#[trigger] rest[i]) != key(#[trigger] rest[j]) by {
        assert(rest[i] == out[i]);
        assert(rest[j] == out[j]);
    }
    assert forall|k: Key| #[trigger] b.remove(key(e)).contains(k) == a.union(keys(rest)).contains(k) by {
        if keys(rest).contains(k) {
            let i = choose|i: int| 0 <= i < rest.len() && key(rest[i]) == k;
            assert(rest[i] == out[i]);
            assert(key(out[i]) != key(out[n]));
            assert(keys(out).contains(k));
        }
        if b.remove(key(e)).contains(k) && !a.contains(k) {
            let i = choose|i: int| 0 <= i < out.len() && key(out[i]) == k;
            assert(i != n);
            assert(rest[i] == out[i]);
            assert(keys(rest).contains(k));
        }
    }
    assert(b.remove(key(e)) =~= a.union(keys(rest)));
}

/// Nothing left to give back: `b` is `a`.
pub(super) proof fn lemma_added_empty(a: ISet<Key>, b: ISet<Key>, out: Seq<Extent>, class: ByteClass)
    requires
        added(a, b, out, class),
        out.len() == 0,
    ensures
        b == a,
{
    assert(keys(out) =~= ISet::<Key>::empty());
    assert(b =~= a);
}

} // verus!
