//! The counts of a graph's edges, as a walk over its buckets finds them.

use super::*;
use crate::bucket::targets;
use crate::graph::count::{lemma_loops_add, lemma_loops_insert, lemma_no_loops, looped, loops};
use crate::neighbors::at_node;

verus! {

/// The terms a half sums: node `n`'s bucket `i`'s edges if its direction is `d`.
pub(in crate::graph) open spec fn terms<M>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, d: Direction) -> spec_fn(int, int) -> Multiset<Edge> {
    |n: int, i: int| half_at(store, labels, heads, d, n, i)
}

/// How many terms row `n` of `heads` has: node `n`'s buckets.
pub(in crate::graph) open spec fn widths(heads: Seq<Seq<Head>>) -> spec_fn(int) -> int {
    |n: int| heads[n].len() as int
}

/// A half is the rows of its terms.
pub(in crate::graph) proof fn lemma_half_rows<M>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, d: Direction)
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

} // verus!
