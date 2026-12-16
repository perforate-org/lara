//! The counts of a graph's edges, as a walk over its buckets finds them.

use super::*;
use crate::bucket::targets;
use crate::graph::count::{lemma_loops_add, lemma_loops_insert, lemma_no_loops, looped, loops};
use crate::neighbors::at_node;

verus! {

/// The terms a half sums: node `n`'s bucket `i`'s edges if its direction is `d`.
pub(in crate::graph) open spec fn terms<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, d: Direction) -> spec_fn(int, int) -> Multiset<Edge> {
    |n: int, i: int| half_at(store, labels, heads, d, n, i)
}

/// How many terms row `n` of `heads` has: node `n`'s buckets.
pub(in crate::graph) open spec fn widths(heads: Seq<Seq<Head>>) -> spec_fn(int) -> int {
    |n: int| heads[n].len() as int
}

/// A half is the rows of its terms.
pub(in crate::graph) proof fn lemma_half_rows<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, d: Direction)
    ensures
        half(store, labels, heads, d) == rows(terms(store, labels, heads, d), widths(heads), heads.len() as int),
{
    assert(terms(store, labels, heads, d) =~= |n: int, i: int| half_at(store, labels, heads, d, n, i));
    assert(widths(heads) =~= |n: int| heads[n].len() as int);
}

/// The edges node `n`'s bucket of `key` holds, `es`, are as many as it holds, and its self-loops
/// those with `n` at the other end.
pub(in crate::graph) proof fn lemma_edges_from_counts(n: int, key: Key, es: Seq<(u32, Seq<u8>)>)
    requires
        0 <= n <= u32::MAX,
    ensures
        edges_from(n, key, es).len() == es.len(),
        loops(edges_from(n, key, es)) == at_node(targets(es), n),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(edges_from(n, key, es) =~= Multiset::empty());
        lemma_no_loops(edges_from(n, key, es));
        assert(targets(es) =~= Seq::<u32>::empty());
    } else {
        lemma_edges_from_counts(n, key, es.drop_last());
        lemma_loops_insert(edges_from(n, key, es.drop_last()), edge_of(n, key, es.last()));
        assert(targets(es).drop_last() =~= targets(es.drop_last()));
        assert(looped(edge_of(n, key, es.last())) <==> es.last().0 == n);
    }
}

/// The rows below `k + 1` are those below `k` and row `k`; its terms below `i + 1` those below
/// `i` and term `i`: their edges and self-loops add up.
pub(in crate::graph) proof fn lemma_rows_step(f: spec_fn(int, int) -> Multiset<Edge>, lens: spec_fn(int) -> int, k: int)
    requires
        k >= 0,
    ensures
        rows(f, lens, k + 1).len() == rows(f, lens, k).len() + row(f, k, lens(k)).len(),
        loops(rows(f, lens, k + 1)) == loops(rows(f, lens, k)) + loops(row(f, k, lens(k))),
{
    lemma_loops_add(rows(f, lens, k), row(f, k, lens(k)));
}

/// Term `i` of row `n` adds its edges and self-loops to the row.
pub(in crate::graph) proof fn lemma_row_step(f: spec_fn(int, int) -> Multiset<Edge>, n: int, i: int)
    requires
        i >= 0,
    ensures
        row(f, n, i + 1).len() == row(f, n, i).len() + f(n, i).len(),
        loops(row(f, n, i + 1)) == loops(row(f, n, i)) + loops(f(n, i)),
{
    lemma_loops_add(row(f, n, i), f(n, i));
}

/// No rows and no terms hold no edges.
pub(in crate::graph) proof fn lemma_rows_none(f: spec_fn(int, int) -> Multiset<Edge>, lens: spec_fn(int) -> int, n: int)
    ensures
        rows(f, lens, 0).len() == 0,
        loops(rows(f, lens, 0)) == 0,
        row(f, n, 0).len() == 0,
        loops(row(f, n, 0)) == 0,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_no_loops(rows(f, lens, 0));
    lemma_no_loops(row(f, n, 0));
}

/// A row holds an edge only as often as its term `i` does, when no other term holds it.
proof fn lemma_row_only(f: spec_fn(int, int) -> Multiset<Edge>, n: int, k: int, i: int, x: Edge)
    requires
        forall|j: int| 0 <= j < k && j != i ==> #[trigger] f(n, j).count(x) == 0,
    ensures
        row(f, n, k).count(x) == if 0 <= i < k { f(n, i).count(x) } else { 0 },
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if k > 0 {
        lemma_row_only(f, n, k - 1, i, x);
    }
}

/// The rows hold an edge only as often as term `i` of row `n` does, when no other term holds
/// it.
proof fn lemma_rows_only(f: spec_fn(int, int) -> Multiset<Edge>, lens: spec_fn(int) -> int, k: int, n: int, i: int, x: Edge)
    requires
        forall|m: int, j: int| 0 <= m < k && 0 <= j < lens(m) && !(m == n && j == i) ==> #[trigger] f(m, j).count(x) == 0,
    ensures
        rows(f, lens, k).count(x) == if 0 <= n < k && 0 <= i < lens(n) { f(n, i).count(x) } else { 0 },
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if k > 0 {
        lemma_rows_only(f, lens, k - 1, n, i, x);
        let at = if k - 1 == n { i } else { -1 };
        assert forall|j: int| 0 <= j < lens(k - 1) && j != at implies #[trigger] f(k - 1, j).count(x) == 0 by {
            assert(!(k - 1 == n && j == i));
        }
        lemma_row_only(f, k - 1, lens(k - 1), at, x);
    }
}

/// The half of a key's direction holds the edge a bucket of that key at node `n` would hold
/// as `e` as often as the bucket does: not at all without one.
pub(in crate::graph) proof fn lemma_half_count<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, key: Key, e: (u32, Seq<u8>))
    requires
        sound(store, labels, heads),
        0 <= n <= u32::MAX,
    ensures
        half(store, labels, heads, key.direction_of()).count(edge_of(n, key, e)) == if has_key(heads, n, key) {
            bucket_at(store, heads, n, key_at(heads, n, key))
                .edges_in(store, width_at(labels, heads, n, key_at(heads, n, key))).to_multiset().count(e)
        } else {
            0
        },
{
    let d = key.direction_of();
    let f = terms(store, labels, heads, d);
    let lens = widths(heads);
    let x = edge_of(n, key, e);
    assert(back(key, x) == e);
    let i = if has_key(heads, n, key) { key_at(heads, n, key) } else { -1 };
    assert forall|m: int, j: int| 0 <= m < heads.len() && 0 <= j < lens(m) && !(m == n && j == i)
        implies #[trigger] f(m, j).count(x) == 0 by {
        if f(m, j).count(x) > 0 {
            let k = heads[m][j].spec_key();
            let es = bucket_at(store, heads, m, j).edges_in(store, width_at(labels, heads, m, j));
            assert(k.direction_of() == d);
            lemma_edges_from(m, k, es, x);
            assert(edge_of(m, k, back(k, x)) == x);
            assert(m as u32 == n as u32);
            assert(m == n);
            Key::lemma_named(k, key);
            assert(k == key);
            lemma_key_at(store, labels, heads, n, j);
        }
    }
    lemma_rows_only(f, lens, heads.len() as int, n, i, x);
    lemma_half_rows(store, labels, heads, d);
    if has_key(heads, n, key) {
        let es = bucket_at(store, heads, n, i).edges_in(store, width_at(labels, heads, n, i));
        assert(is_at(heads, n, i) && heads[n][i].spec_key() == key);
        lemma_edges_from(n, key, es, x);
    }
}

/// An edge of direction `d` (`Out` or `Undirected`) is in its half as often as the bucket of its
/// label in `d` at its first end would hold it, and as the one the other way at its other end
/// would.
pub(in crate::graph) proof fn lemma_key_count<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, x: Edge, d: Direction)
    requires
        whole(store, labels, heads),
        d != Direction::Incoming,
    ensures
        half(store, labels, heads, d).count(x)
            == half(store, labels, heads, Key::of(x.1, d).direction_of()).count(edge_of(x.0 as int, Key::of(x.1, d), (x.2, x.3))),
        half(store, labels, heads, d).count(x)
            == half(store, labels, heads, Key::of(x.1, d.opposite_of()).direction_of())
                .count(edge_of(x.2 as int, Key::of(x.1, d.opposite_of()), (x.0, x.3))),
{
    Key::lemma_of(x.1, d);
    Key::lemma_of(x.1, d.opposite_of());
    assert(edge_of(x.0 as int, Key::of(x.1, d), (x.2, x.3)) == x);
    if d == Direction::Undirected {
        assert(edge_of(x.2 as int, Key::of(x.1, d), (x.0, x.3)) == mirror(x));
        assert(half(store, labels, heads, d).count(x) == half(store, labels, heads, d).count(mirror(x)));
    } else {
        assert(edge_of(x.2 as int, Key::of(x.1, Direction::Incoming), (x.0, x.3)) == x);
    }
}

} // verus!
