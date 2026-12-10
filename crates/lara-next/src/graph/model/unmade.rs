//! A node that dropped the head of an empty bucket holds the graph without it.

use super::*;
use crate::record::{unmade, unmade_as};

verus! {

/// Where node `at.0`'s bucket `at.1` of the heads left was among the heads before node `n`
/// dropped its bucket `p`.
pub(in crate::graph) open spec fn skip_at(at: (int, int), drop: (int, int)) -> int {
    if at.0 == drop.0 && at.1 >= drop.1 { at.1 + 1 } else { at.1 }
}

/// A store where node `n` dropped its bucket `p`, which held no edges, its heads now `later`,
/// holds the graph without that bucket, every other carried as it was, and the same edges.
pub(in crate::graph) proof fn lemma_unmade<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, p: int, later: Seq<Head>)
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        unmade(after, before, labels, n, heads[n], p),
        unmade_as(after, before, labels, n, heads[n], (p, later)),
        bucket_at(before, heads, n, p).edges_in(before, width_at(labels, heads, n, p)) == Seq::<(u32, Seq<u8>)>::empty(),
    ensures
        sound(after, labels, heads.update(n, later)),
        forall|d: Direction| #[trigger] half(after, labels, heads.update(n, later), d) == half(before, labels, heads, d),
        marks_kept(after, before),
        labeled(labels, heads) ==> labeled(labels, heads.update(n, later)),
        forall|m: int| 0 <= m < heads.len() && m != n ==> #[trigger] places(after, m) == places(before, m)
            && after.record_bytes(m) == before.record_bytes(m),
        forall|i: int| 0 <= i < later.len()
            ==> #[trigger] later[i].spec_key() == heads[n][skip_at((n, i), (n, p))].spec_key(),
{
    let hs = heads.update(n, later);
    assert(hs[n] == later);
    assert forall|m: int| 0 <= m < before.nodes() implies #[trigger] mark_of(after, m) == mark_of(before, m) && tail_of(after, m) == tail_of(before, m) by {
        if m == n {
            assert(node_ok(before, labels, heads, n));
            assert(after.record_bytes(n).subrange(RECORD as int, NODE_RECORD as int)[0] == mark_of(after, n));
        }
    }
    let ca = contents(after, labels, n, later);
    let cb = contents(before, labels, n, heads[n]);
    assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] places(after, m) == places(before, m)
        && after.record_bytes(m) == before.record_bytes(m)
        && forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
        lemma_list_apart(after, before, labels, heads, n, m);
    }
    // Every bucket left is one of `heads`, carried.
    assert forall|m: int, i: int| is_at(hs, m, i) implies {
        &&& is_at(heads, m, skip_at((m, i), (n, p)))
        &&& #[trigger] carried(after, before, labels, hs, heads, m, skip_at((m, i), (n, p)), i)
    } by {
        let j = skip_at((m, i), (n, p));
        if m == n {
            assert(ca[i] == cb[j]);
            lemma_made_moved(after, before, labels, heads, n, later, (j, i));
        } else {
            assert(hs[m] == heads[m]);
            lemma_made_other(after, before, labels, heads, n, (m, j));
        }
    }
    assert forall|i: int| 0 <= i < later.len()
        implies #[trigger] later[i].spec_key() == heads[n][skip_at((n, i), (n, p))].spec_key() by {
        assert(is_at(hs, n, i));
        assert(carried(after, before, labels, hs, heads, n, skip_at((n, i), (n, p)), i));
    }
    // Each node is right.
    assert forall|m: int| 0 <= m < hs.len() implies #[trigger] node_ok(after, labels, hs, m) by {
        if m == n {
            assert forall|i: int| 0 <= i < hs[m].len() implies
                #[trigger] bucket_at(after, hs, m, i).ok(after, m, width_at(labels, hs, m, i)) by {
                assert(is_at(hs, m, i));
                assert(carried(after, before, labels, hs, heads, m, skip_at((m, i), (n, p)), i));
            }
        } else {
            assert forall|j: int| 0 <= j < heads[m].len() implies #[trigger] carried(after, before, labels, hs, heads, m, j, j) by {
                assert(is_at(hs, m, j));
                assert(skip_at((m, j), (n, p)) == j);
            }
            lemma_made_node(after, before, labels, heads, n, later, m);
        }
    }
    // And apart.
    assert forall|n1: int, i1: int, n2: int, i2: int, x: nat|
        is_at(hs, n1, i1) && is_at(hs, n2, i2) && (n1 != n2 || i1 != i2)
            && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] set_at(after, hs, n2, i2).contains(x) by {
        let (j1, j2) = (skip_at((n1, i1), (n, p)), skip_at((n2, i2), (n, p)));
        assert(carried(after, before, labels, hs, heads, n1, j1, i1));
        assert(carried(after, before, labels, hs, heads, n2, j2, i2));
        assert(n1 != n2 || j1 != j2);
    }
    assert forall|n1: int, i1: int, n2: int, x: nat|
        is_at(hs, n1, i1) && 0 <= n2 < hs.len() && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] listed_at(after, n2, x as int) by {
        let j1 = skip_at((n1, i1), (n, p));
        assert(carried(after, before, labels, hs, heads, n1, j1, i1));
        assert(set_at(before, heads, n1, j1).contains(x));
        lemma_set_owned(before, labels, heads, n1, j1);
        assert(before.owned().contains_key(x));
        if n2 == n {
            assert(!listed_at(before, n, x as int));
            if listed_at(after, n, x as int) {
                assert(in_list(after.owned(), after.record_bytes(n), x as int));
                assert(in_list(before.owned(), before.record_bytes(n), x as int) || !before.owned().contains_key((x as int) as nat));
            }
        } else {
            assert(places(after, n2) == places(before, n2));
            assert(listed_at(after, n2, x as int) == listed_at(before, n2, x as int));
        }
    }
    assert forall|n1: int, n2: int, x: int|
        0 <= n1 < hs.len() && 0 <= n2 < hs.len() && n1 != n2 && #[trigger] listed_at(after, n1, x)
            implies !#[trigger] listed_at(after, n2, x) by {
        if n1 == n {
            assert(places(after, n2) == places(before, n2));
            assert(in_list(after.owned(), after.record_bytes(n), x));
            assert(in_list(before.owned(), before.record_bytes(n), x) || !before.owned().contains_key(x as nat));
            if listed_at(after, n2, x) {
                assert(listed_at(before, n2, x));
                lemma_listed_owned(before, labels, heads, n2, x);
                if in_list(before.owned(), before.record_bytes(n), x) {
                    assert(listed_at(before, n, x));
                }
            }
        } else if n2 == n {
            assert(places(after, n1) == places(before, n1));
            assert(listed_at(before, n1, x));
            lemma_listed_owned(before, labels, heads, n1, x);
            if listed_at(after, n2, x) {
                assert(in_list(after.owned(), after.record_bytes(n), x));
                assert(in_list(before.owned(), before.record_bytes(n), x) || !before.owned().contains_key(x as nat));
                if in_list(before.owned(), before.record_bytes(n), x) {
                    assert(listed_at(before, n, x));
                }
            }
        } else {
            assert(places(after, n1) == places(before, n1));
            assert(places(after, n2) == places(before, n2));
            assert(listed_at(before, n1, x));
        }
    }
    // The edges are as they were.
    assert forall|d: Direction| #[trigger] half(after, labels, hs, d) == half(before, labels, heads, d) by {
        lemma_unmade_halves(after, before, labels, heads, n, (p, later), d);
    }
    if labeled(labels, heads) {
        assert forall|m: int, i: int| is_at(hs, m, i) implies #[trigger] labels.used(hs[m][i].spec_key().label_of()) by {
            assert(carried(after, before, labels, hs, heads, m, skip_at((m, i), (n, p)), i));
            assert(is_at(heads, m, skip_at((m, i), (n, p))));
        }
    }
}

/// The halves are as they were once a node dropped a bucket that held no edges, every other
/// carried.
proof fn lemma_unmade_halves<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, drop: (int, Seq<Head>), d: Direction)
    requires
        0 <= n < heads.len(),
        drop.1.len() + 1 == heads[n].len(),
        0 <= drop.0 < heads[n].len(),
        bucket_at(before, heads, n, drop.0).edges_in(before, width_at(labels, heads, n, drop.0)) == Seq::<(u32, Seq<u8>)>::empty(),
        forall|m: int, i: int| is_at(heads.update(n, drop.1), m, i)
            ==> #[trigger] carried(after, before, labels, heads.update(n, drop.1), heads, m, skip_at((m, i), (n, drop.0)), i),
    ensures
        half(after, labels, heads.update(n, drop.1), d) == half(before, labels, heads, d),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (p, later) = drop;
    let hs = heads.update(n, later);
    let f = |m: int, i: int| half_at(after, labels, hs, d, m, i);
    let g = |m: int, j: int| half_at(before, labels, heads, d, m, j);
    let lens = |m: int| hs[m].len() as int;
    let lens2 = |m: int| heads[m].len() as int;
    assert forall|m: int, i: int| 0 <= m < heads.len() && m != n && 0 <= i < lens(m) implies #[trigger] f(m, i) == g(m, i) by {
        assert(is_at(hs, m, i));
        assert(skip_at((m, i), (n, p)) == i);
        assert(carried(after, before, labels, hs, heads, m, skip_at((m, i), (n, p)), i));
    }
    assert forall|i: int| 0 <= i < lens(n) implies #[trigger] f(n, i) == g(n, if i >= p { i + 1 } else { i }) by {
        assert(is_at(hs, n, i));
        assert(carried(after, before, labels, hs, heads, n, skip_at((n, i), (n, p)), i));
    }
    assert forall|m: int| 0 <= m < heads.len() implies #[trigger] lens2(m) == lens(m) + if m == n { 1int } else { 0 } by {}
    lemma_rows_grow(f, g, (lens, lens2), heads.len() as int, (n, p));
    let key = heads[n][p].spec_key();
    assert(edges_from(n, key, Seq::<(u32, Seq<u8>)>::empty()) == Multiset::<Edge>::empty());
    assert(g(n, p) == Multiset::<Edge>::empty());
    assert(half(before, labels, heads, d) == half(after, labels, hs, d).add(Multiset::empty()));
    assert(half(after, labels, hs, d).add(Multiset::empty()) =~= half(after, labels, hs, d));
}

} // verus!
