//! A node that dropped the head of an empty bucket holds the graph without it.

use super::*;
use crate::record::{unmade, unmade_as};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;

verus! {

/// Where node `at.0`'s bucket `at.1` of the heads left was among the heads before node `n`
/// dropped its bucket `p`.
pub(in crate::graph) open spec fn skip_at(at: (int, int), drop: (int, int)) -> int {
    if at.0 == drop.0 && at.1 >= drop.1 { at.1 + 1 } else { at.1 }
}

/// A store where node `n` dropped its bucket `p`, its heads now `later`, holds the graph without
/// that bucket and the edges it held, every other carried as it was.
pub(in crate::graph) proof fn lemma_unmade<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, p: int, later: Seq<Head>)
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        unmade(after, before, labels, n, heads[n], p),
        unmade_as(after, before, labels, n, heads[n], (p, later)),
    ensures
        sound(after, labels, heads.update(n, later)),
        forall|d: Direction| half(before, labels, heads, d)
            == #[trigger] half(after, labels, heads.update(n, later), d).add(half_at(before, labels, heads, d, n, p)),
        bucket_at(before, heads, n, p).edges_in(before, width_at(labels, heads, n, p)) == Seq::<(u32, Seq<u8>)>::empty()
            ==> forall|d: Direction| #[trigger] half(after, labels, heads.update(n, later), d) == half(before, labels, heads, d),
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
    relisted::lemma_lists_apart(after, before, labels, heads, n);
    // The edges are those the buckets left hold.
    assert forall|d: Direction| half(before, labels, heads, d)
        == #[trigger] half(after, labels, hs, d).add(half_at(before, labels, heads, d, n, p)) by {
        lemma_unmade_halves(after, before, labels, heads, n, (p, later), d);
    }
    if bucket_at(before, heads, n, p).edges_in(before, width_at(labels, heads, n, p)) == Seq::<(u32, Seq<u8>)>::empty() {
        assert forall|d: Direction| #[trigger] half(after, labels, hs, d) == half(before, labels, heads, d) by {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert(edges_from(n, heads[n][p].spec_key(), Seq::<(u32, Seq<u8>)>::empty()) == Multiset::<Edge>::empty());
            assert(half_at(before, labels, heads, d, n, p) == Multiset::<Edge>::empty());
            assert(half(before, labels, heads, d) == half(after, labels, hs, d).add(half_at(before, labels, heads, d, n, p)));
            assert(half(after, labels, hs, d).add(Multiset::empty()) =~= half(after, labels, hs, d));
        }
    }
    if labeled(labels, heads) {
        assert forall|m: int, i: int| is_at(hs, m, i) implies #[trigger] labels.used(hs[m][i].spec_key().label_of()) by {
            assert(carried(after, before, labels, hs, heads, m, skip_at((m, i), (n, p)), i));
            assert(is_at(heads, m, skip_at((m, i), (n, p))));
        }
    }
}

/// The halves are as they were but for those of the bucket a node dropped, every other carried.
proof fn lemma_unmade_halves<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, drop: (int, Seq<Head>), d: Direction)
    requires
        0 <= n < heads.len(),
        drop.1.len() + 1 == heads[n].len(),
        0 <= drop.0 < heads[n].len(),
        forall|m: int, i: int| is_at(heads.update(n, drop.1), m, i)
            ==> #[trigger] carried(after, before, labels, heads.update(n, drop.1), heads, m, skip_at((m, i), (n, drop.0)), i),
    ensures
        half(before, labels, heads, d)
            == half(after, labels, heads.update(n, drop.1), d).add(half_at(before, labels, heads, d, n, drop.0)),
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
}

/// A node that dropped its only bucket keeps every spot in another node's ([`kept_spot`]).
pub(in crate::graph) proof fn lemma_unmade_spot<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, keep: (int, Key, Spot))
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        heads[n].len() == 1,
        unmade(after, before, labels, n, heads[n], 0),
        sound(after, labels, heads.update(n, Seq::empty())),
    ensures
        kept_spot(after, before, labels, (heads.update(n, Seq::empty()), heads), (n, heads[n][0].spec_key()), keep),
{
    let hs = heads.update(n, Seq::empty());
    let (m, k) = (keep.0, keep.1);
    if has_key(heads, m, k) && !(m == n && k == heads[n][0].spec_key()) {
        let j = key_at(heads, m, k);
        assert(is_at(heads, m, j) && heads[m][j].spec_key() == k);
        assert(m != n);
        assert(hs[m] == heads[m]);
        assert(is_at(hs, m, j));
        lemma_key_at(after, labels, hs, m, j);
        assert(node_ok(before, labels, heads, m));
        assert(entry_ok(before, labels, m, heads[m], j));
        assert(width_at(labels, heads, m, j) == labels.width_of(k.label_of()));
        assert(after.spec_record_at(m) == before.spec_record_at(m));
        assert(after.record_bytes(m) == before.record_bytes(m));
        lemma_made_other(after, before, labels, heads, n, (m, j));
        assert(bucket_at(after, hs, m, j) == bucket_at(after, heads, m, j));
    }
}

} // verus!
