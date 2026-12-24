//! A node with no buckets that laid a list of empty ones, or one of empty buckets that gave its
//! list up, holds the graph as it was.

use super::relisted::lemma_lists_apart;
use super::*;
use crate::record::{laid_blank, wiped};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;

verus! {

/// A row of empty terms is empty.
proof fn lemma_row_none(g: spec_fn(int, int) -> Multiset<Edge>, n: int, k: int)
    requires
        forall|j: int| 0 <= j < k ==> #[trigger] g(n, j) == Multiset::<Edge>::empty(),
    ensures
        row(g, n, k) == Multiset::<Edge>::empty(),
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if k > 0 {
        lemma_row_none(g, n, k - 1);
        assert(g(n, k - 1) == Multiset::<Edge>::empty());
        assert(row(g, n, k) =~= Multiset::<Edge>::empty());
    }
}

/// Rows the same but for row `n`, empty before and of empty terms after, sum the same.
proof fn lemma_rows_blank(f: spec_fn(int, int) -> Multiset<Edge>, g: spec_fn(int, int) -> Multiset<Edge>, lens: (spec_fn(int) -> int, spec_fn(int) -> int), k: int, n: int)
    requires
        forall|m: int, j: int| 0 <= m < k && m != n && 0 <= j < lens.0(m) ==> #[trigger] f(m, j) == g(m, j),
        forall|m: int| 0 <= m < k && m != n ==> #[trigger] lens.1(m) == lens.0(m),
        lens.0(n) == 0,
        forall|j: int| 0 <= j < lens.1(n) ==> #[trigger] g(n, j) == Multiset::<Edge>::empty(),
    ensures
        rows(g, lens.1, k) == rows(f, lens.0, k),
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if k > 0 {
        let m = k - 1;
        lemma_rows_blank(f, g, lens, m, n);
        if m == n {
            lemma_row_none(g, n, lens.1(n));
            assert(row(f, n, lens.0(n)) == Multiset::<Edge>::empty());
        } else {
            assert(lens.1(m) == lens.0(m));
            assert forall|j: int| 0 <= j < lens.0(m) implies #[trigger] f(m, j) == g(m, j) by {}
            lemma_row_same(f, g, m, lens.0(m));
        }
        assert(rows(g, lens.1, k) =~= rows(f, lens.0, k));
    }
}

/// A store where node `n`, which had no buckets, laid a list of empty ones of `keys`, its heads
/// now `later`, holds the same graph: every other bucket carried as it was, and the same edges.
pub(in crate::graph) proof fn lemma_laid_blank<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, keys: Seq<(Key, (u8, Ids))>, later: Seq<Head>, at: (u64, Seq<(usize, u8)>))
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        heads[n].len() == 0,
        laid_blank(after, before, labels, n, keys, later, at),
        forall|i: int| 0 <= i < keys.len() ==> labels.width_of((#[trigger] keys[i]).0.label_of()).size() <= MAX_WIDTH,
    ensures
        sound(after, labels, heads.update(n, later)),
        forall|d: Direction| #[trigger] half(after, labels, heads.update(n, later), d) == half(before, labels, heads, d),
        marks_kept(after, before),
        labeled(labels, heads) && (forall|i: int| 0 <= i < keys.len() ==> labels.used((#[trigger] keys[i]).0.label_of()))
            ==> labeled(labels, heads.update(n, later)),
        forall|m: int| 0 <= m < heads.len() && m != n ==> #[trigger] places(after, m) == places(before, m)
            && after.record_bytes(m) == before.record_bytes(m),
        forall|m: int, j: int| is_at(heads, m, j) ==> #[trigger] carried(after, before, labels, heads.update(n, later), heads, m, j, j),
        forall|i: int| 0 <= i < later.len() ==> (#[trigger] bucket_at(after, heads.update(n, later), n, i)).roomy_in(after),
{
    let hs = heads.update(n, later);
    assert(hs[n] == later);
    assert forall|m: int| 0 <= m < before.nodes() implies #[trigger] mark_of(after, m) == mark_of(before, m) && tail_of(after, m) == tail_of(before, m) by {
        if m == n {
            assert(node_ok(before, labels, heads, n));
            assert(after.record_bytes(n).subrange(RECORD as int, NODE_RECORD as int)[0] == mark_of(after, n));
        }
    }
    assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] places(after, m) == places(before, m)
        && after.record_bytes(m) == before.record_bytes(m)
        && forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
        lemma_list_apart(after, before, labels, heads, n, m);
    }
    // Every bucket of `heads` is another node's, carried where it was.
    assert forall|m: int, i: int| is_at(heads, m, i) implies #[trigger] carried(after, before, labels, hs, heads, m, i, i) by {
        assert(m != n);
        assert(hs[m] == heads[m]);
        lemma_made_other(after, before, labels, heads, n, (m, i));
    }
    // The node's new buckets are right, empty.
    assert forall|i: int| 0 <= i < later.len() implies {
        let b = #[trigger] bucket_at(after, hs, n, i);
        &&& b.ok(after, n, width_at(labels, hs, n, i))
        &&& b.set_in(after) == Set::<nat>::empty()
        &&& b.edges_in(after, width_at(labels, hs, n, i)) == Seq::<(u32, Seq<u8>)>::empty()
        &&& b.roomy_in(after)
    } by {
        let b = Bucket::of(places(after, n)[i], later[i]);
        let w = width_for(labels, later[i]);
        assert(later[i].spec_key() == keys[i].0);
        lemma_sits(after, labels, later, n, i);
        assert(entry_ok(after, labels, n, later, i));
        crate::bucket::lemma_fitted(later[i], b.place_of().slot_of());
        later[i].lemma_blank(b.place_of().slot_of(), w);
        assert(b.edges_of(w) =~= Seq::<(u32, Seq<u8>)>::empty());
        lemma_made_new(after, before, labels, heads, n, b, (later, i));
    }
    // Each node is right.
    assert forall|m: int| 0 <= m < hs.len() implies #[trigger] node_ok(after, labels, hs, m) by {
        if m != n {
            assert forall|j: int| 0 <= j < heads[m].len() implies #[trigger] carried(after, before, labels, hs, heads, m, j, j) by {
                assert(is_at(heads, m, j));
            }
            lemma_made_node(after, before, labels, heads, n, later, m);
        }
    }
    // And apart.
    assert forall|n1: int, i1: int, n2: int, i2: int, x: nat|
        is_at(hs, n1, i1) && is_at(hs, n2, i2) && (n1 != n2 || i1 != i2)
            && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] set_at(after, hs, n2, i2).contains(x) by {
        assert(n1 != n);
        if n2 != n {
            assert(is_at(heads, n1, i1));
            assert(is_at(heads, n2, i2));
            assert(carried(after, before, labels, hs, heads, n1, i1, i1));
            assert(carried(after, before, labels, hs, heads, n2, i2, i2));
        }
    }
    assert forall|n1: int, i1: int, n2: int, x: nat|
        is_at(hs, n1, i1) && 0 <= n2 < hs.len() && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] listed_at(after, n2, x as int) by {
        assert(n1 != n);
        assert(is_at(heads, n1, i1));
        assert(carried(after, before, labels, hs, heads, n1, i1, i1));
        assert(set_at(before, heads, n1, i1).contains(x));
        lemma_set_owned(before, labels, heads, n1, i1);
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
    lemma_lists_apart(after, before, labels, heads, n);
    // The edges are as they were.
    assert forall|d: Direction| #[trigger] half(after, labels, hs, d) == half(before, labels, heads, d) by {
        let f = |m: int, j: int| half_at(before, labels, heads, d, m, j);
        let g = |m: int, i: int| half_at(after, labels, hs, d, m, i);
        let lens = |m: int| heads[m].len() as int;
        let lens2 = |m: int| hs[m].len() as int;
        assert forall|m: int, j: int| 0 <= m < heads.len() && m != n && 0 <= j < lens(m) implies #[trigger] f(m, j) == g(m, j) by {
            assert(is_at(heads, m, j));
            assert(carried(after, before, labels, hs, heads, m, j, j));
        }
        assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] lens2(m) == lens(m) by {}
        assert forall|j: int| 0 <= j < lens2(n) implies #[trigger] g(n, j) == Multiset::<Edge>::empty() by {
            let b = bucket_at(after, hs, n, j);
            assert(b.edges_in(after, width_at(labels, hs, n, j)) == Seq::<(u32, Seq<u8>)>::empty());
            assert(edges_from(n, hs[n][j].spec_key(), Seq::<(u32, Seq<u8>)>::empty()) == Multiset::<Edge>::empty());
        }
        lemma_rows_blank(f, g, (lens, lens2), heads.len() as int, n);
    }
    if labeled(labels, heads) && (forall|i: int| 0 <= i < keys.len() ==> labels.used((#[trigger] keys[i]).0.label_of())) {
        assert forall|m: int, i: int| is_at(hs, m, i) implies #[trigger] labels.used(hs[m][i].spec_key().label_of()) by {
            if m != n {
                assert(is_at(heads, m, i));
            } else {
                assert(places(after, n)[i] is Packed);
                assert(later[i].spec_key() == keys[i].0);
            }
        }
    }
}

/// A store where node `n`, whose buckets are all empty, gave them up with its list holds the same
/// graph: every other node's buckets carried as they were, and the same edges.
pub(in crate::graph) proof fn lemma_wiped<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int)
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        wiped(after, before, labels, n),
        forall|j: int| 0 <= j < heads[n].len()
            ==> #[trigger] bucket_at(before, heads, n, j).edges_in(before, width_at(labels, heads, n, j)).len() == 0,
    ensures
        sound(after, labels, heads.update(n, Seq::empty())),
        forall|d: Direction| #[trigger] half(after, labels, heads.update(n, Seq::empty()), d) == half(before, labels, heads, d),
        marks_kept(after, before),
        labeled(labels, heads) ==> labeled(labels, heads.update(n, Seq::empty())),
{
    let hs = heads.update(n, Seq::empty());
    assert forall|m: int| 0 <= m < before.nodes() implies #[trigger] mark_of(after, m) == mark_of(before, m) && tail_of(after, m) == tail_of(before, m) by {
        if m == n {
            assert(node_ok(before, labels, heads, n));
            assert(after.record_bytes(n).subrange(RECORD as int, NODE_RECORD as int)[0] == mark_of(after, n));
        }
    }
    assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] places(after, m) == places(before, m)
        && after.record_bytes(m) == before.record_bytes(m)
        && forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
        lemma_list_apart(after, before, labels, heads, n, m);
    }
    // Every bucket left is another node's, carried where it was.
    assert forall|m: int, i: int| is_at(hs, m, i) implies m != n && is_at(heads, m, i)
        && #[trigger] carried(after, before, labels, hs, heads, m, i, i) by {
        assert(m != n);
        assert(hs[m] == heads[m]);
        lemma_made_other(after, before, labels, heads, n, (m, i));
    }
    // Each node is right.
    assert forall|m: int| 0 <= m < hs.len() implies #[trigger] node_ok(after, labels, hs, m) by {
        if m != n {
            assert forall|j: int| 0 <= j < heads[m].len() implies #[trigger] carried(after, before, labels, hs, heads, m, j, j) by {
                assert(is_at(hs, m, j));
            }
            lemma_made_node(after, before, labels, heads, n, Seq::empty(), m);
        }
    }
    // And apart.
    assert forall|n1: int, i1: int, n2: int, i2: int, x: nat|
        is_at(hs, n1, i1) && is_at(hs, n2, i2) && (n1 != n2 || i1 != i2)
            && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] set_at(after, hs, n2, i2).contains(x) by {
        assert(carried(after, before, labels, hs, heads, n1, i1, i1));
        assert(carried(after, before, labels, hs, heads, n2, i2, i2));
    }
    assert forall|n1: int, i1: int, n2: int, x: nat|
        is_at(hs, n1, i1) && 0 <= n2 < hs.len() && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] listed_at(after, n2, x as int) by {
        assert(carried(after, before, labels, hs, heads, n1, i1, i1));
        assert(set_at(before, heads, n1, i1).contains(x));
        lemma_set_owned(before, labels, heads, n1, i1);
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
    lemma_lists_apart(after, before, labels, heads, n);
    // The edges are as they were.
    assert forall|d: Direction| #[trigger] half(after, labels, hs, d) == half(before, labels, heads, d) by {
        let f = |m: int, i: int| half_at(after, labels, hs, d, m, i);
        let g = |m: int, j: int| half_at(before, labels, heads, d, m, j);
        let lens = |m: int| hs[m].len() as int;
        let lens2 = |m: int| heads[m].len() as int;
        assert forall|m: int, j: int| 0 <= m < heads.len() && m != n && 0 <= j < lens(m) implies #[trigger] f(m, j) == g(m, j) by {
            assert(is_at(hs, m, j));
            assert(carried(after, before, labels, hs, heads, m, j, j));
        }
        assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] lens2(m) == lens(m) by {}
        assert forall|j: int| 0 <= j < lens2(n) implies #[trigger] g(n, j) == Multiset::<Edge>::empty() by {
            let b = bucket_at(before, heads, n, j);
            assert(b.edges_in(before, width_at(labels, heads, n, j)) =~= Seq::<(u32, Seq<u8>)>::empty());
            assert(edges_from(n, heads[n][j].spec_key(), Seq::<(u32, Seq<u8>)>::empty()) == Multiset::<Edge>::empty());
        }
        lemma_rows_blank(f, g, (lens, lens2), heads.len() as int, n);
    }
    if labeled(labels, heads) {
        assert forall|m: int, i: int| is_at(hs, m, i) implies #[trigger] labels.used(hs[m][i].spec_key().label_of()) by {
            assert(is_at(heads, m, i));
        }
    }
}

} // verus!
