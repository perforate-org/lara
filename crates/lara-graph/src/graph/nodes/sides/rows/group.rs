//! Rows grouped by the node they start at: a stable counting sort, in time linear in the rows and
//! the nodes. The rows of one side come grouped by the node that holds them, which is where
//! they start for the out-buckets but where they end for the in-buckets; grouping the second
//! side by where its rows start leaves the merge sort little to do.

use super::Row;
#[cfg(verus_keep_ghost)]
use super::{edge, edges, lemma_edges_concat, lemma_edges_in, lemma_edges_push, row_ok, rows_ok};
#[cfg(verus_keep_ghost)]
use crate::graph::model::Edge;
use crate::store::spell::Keep;
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// How many of `s` start at node `v`.
spec fn count<N: Keep>(s: Seq<Row<N>>, v: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count(s.drop_last(), v) + if s.last().from == v { 1int } else { 0int }
    }
}

/// How many of `s` start at a node below `v`.
spec fn below<N: Keep>(s: Seq<Row<N>>, v: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        below(s.drop_last(), v) + if (s.last().from as int) < v { 1int } else { 0int }
    }
}

/// The edges of the rows of `to` in the runs `0..m`: run `k` from `start[k]` up to `pos[k]`.
spec fn runs<N: Keep>(to: Seq<Row<N>>, start: Seq<usize>, pos: Seq<usize>, m: int) -> Multiset<Edge>
    decreases m,
{
    if m <= 0 {
        Multiset::empty()
    } else {
        runs(to, start, pos, m - 1).add(edges(to.subrange(start[m - 1] as int, pos[m - 1] as int)))
    }
}

/// Counts are never negative, nor more than the rows.
proof fn lemma_count_len<N: Keep>(s: Seq<Row<N>>, v: int)
    ensures
        0 <= count(s, v) <= s.len(),
        0 <= below(s, v) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_len(s.drop_last(), v);
    }
}

/// The counts of a prefix are no more than those of the whole.
proof fn lemma_count_prefix<N: Keep>(s: Seq<Row<N>>, v: int, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        0 <= count(s.take(i), v) <= count(s, v),
    decreases s.len() - i,
{
    lemma_count_len(s.take(i), v);
    if i < s.len() {
        lemma_count_prefix(s, v, i + 1);
        assert(s.take(i + 1).drop_last() =~= s.take(i));
    } else {
        assert(s.take(i) =~= s);
    }
}

/// Those below `v + 1` are those below `v` and those at `v`.
proof fn lemma_below_step<N: Keep>(s: Seq<Row<N>>, v: int)
    ensures
        below(s, v + 1) == below(s, v) + count(s, v),
        count(s, v) >= 0,
    decreases s.len(),
{
    lemma_count_len(s, v);
    if s.len() > 0 {
        lemma_below_step(s.drop_last(), v);
    }
}

/// None is below node 0, and all are below a node past all of theirs.
proof fn lemma_below_ends<N: Keep>(s: Seq<Row<N>>, top: int)
    requires
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k].from < top,
    ensures
        below(s, 0) == 0,
        below(s, top) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k].from < top by {
            assert(t[k] == s[k]);
        }
        lemma_below_ends(t, top);
        assert(s[s.len() - 1].from < top);
    }
}

/// Runs below `m` that miss position `pos[w]` keep their rows when it is written, and the run `w`
/// gains the row written there as it grows over it.
proof fn lemma_runs_write<N: Keep>(to: Seq<Row<N>>, start: Seq<usize>, pos: Seq<usize>, w: int, r: Row<N>, m: int)
    requires
        0 <= m <= start.len(),
        m <= pos.len(),
        0 <= w < start.len(),
        w < pos.len(),
        start[w] <= pos[w] < to.len(),
        pos[w] < usize::MAX,
        forall|k: int| 0 <= k < m ==> #[trigger] start[k] <= pos[k] <= to.len(),
        forall|k: int| 0 <= k < m && k != w ==> #[trigger] pos[k] <= pos[w] as int || start[k] > pos[w] as int,
    ensures
        runs(to.update(pos[w] as int, r), start, pos.update(w, (pos[w] + 1) as usize), m)
            == if w < m { runs(to, start, pos, m).insert(edge(r)) } else { runs(to, start, pos, m) },
    decreases m,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if m > 0 {
        lemma_runs_write(to, start, pos, w, r, m - 1);
        let k = m - 1;
        let q = pos[w] as int;
        let to2 = to.update(q, r);
        let pos2 = pos.update(w, (pos[w] + 1) as usize);
        let run = to.subrange(start[k] as int, pos[k] as int);
        if k == w {
            assert(to2.subrange(start[k] as int, pos2[k] as int) =~= run.push(r));
            lemma_edges_push(run, r);
        } else {
            assert(pos2[k] == pos[k]);
            assert(to2.subrange(start[k] as int, pos2[k] as int) =~= run);
        }
    }
}

/// Runs below `m` that each end where the next starts, the first at 0, hold the rows of `to` up
/// to where the last ends.
proof fn lemma_runs_full<N: Keep>(to: Seq<Row<N>>, start: Seq<usize>, pos: Seq<usize>, m: int)
    requires
        0 <= m < start.len(),
        m <= pos.len(),
        start[0] == 0,
        forall|k: int| 0 <= k < m ==> #[trigger] pos[k] == start[k + 1],
        forall|a: int, b: int| 0 <= a <= b <= m ==> #[trigger] start[a] <= #[trigger] start[b],
        start[m] <= to.len(),
    ensures
        runs(to, start, pos, m) == edges(to.subrange(0, start[m] as int)),
    decreases m,
{
    if m == 0 {
        assert(to.subrange(0, 0) =~= Seq::<Row<N>>::empty());
    } else {
        assert(start[m - 1] <= start[m]);
        lemma_runs_full(to, start, pos, m - 1);
        let (a, b) = (start[m - 1] as int, start[m] as int);
        assert(pos[m - 1] == start[m]);
        assert(to.subrange(0, a) + to.subrange(a, b) =~= to.subrange(0, b));
        lemma_edges_concat(to.subrange(0, a), to.subrange(a, b));
    }
}

/// Runs below `m` that start where they end are empty.
proof fn lemma_runs_empty<N: Keep>(to: Seq<Row<N>>, start: Seq<usize>, pos: Seq<usize>, m: int)
    requires
        0 <= m <= start.len(),
        m <= pos.len(),
        forall|k: int| 0 <= k < m ==> #[trigger] start[k] == pos[k] && pos[k] <= to.len(),
    ensures
        runs(to, start, pos, m) == Multiset::<Edge>::empty(),
    decreases m,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if m > 0 {
        lemma_runs_empty(to, start, pos, m - 1);
        assert(to.subrange(start[m - 1] as int, pos[m - 1] as int) =~= Seq::<Row<N>>::empty());
    }
}

/// Starts that rise between neighbours rise between any two.
proof fn lemma_starts_rise(start: Seq<usize>, top: int, a: int, b: int)
    requires
        start.len() == top + 1,
        0 <= a <= b <= top,
        forall|u: int| 0 <= u < top ==> #[trigger] start[u + 1] >= start[u],
    ensures
        start[a] <= start[b],
    decreases b - a,
{
    if a < b {
        lemma_starts_rise(start, top, a + 1, b);
        assert(start[a + 1] >= start[a]);
    }
}

} // verus!

/// `rows` grouped by the node each starts at, each group in the order its rows come in; none when
/// one starts at node `nodes` or past it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(s) ==> edges(s@) == edges(rows@) && (rows_ok(rows@) ==> rows_ok(s@)),
        nodes < usize::MAX && (forall|x: Edge| #[trigger] edges(rows@).count(x) > 0 ==> x.0 < nodes)
            ==> r is Some,
))]
pub(in crate::graph::nodes) fn grouped<N: Keep>(
    rows: Vec<Row<N>>,
    nodes: usize,
) -> Option<Vec<Row<N>>> {
    let Some(&first) = rows.first() else {
        return Some(rows);
    };
    if nodes == usize::MAX {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if forall|x: Edge| #[trigger] edges(rows@).count(x) > 0 ==> x.0 < nodes {
            assert forall|k: int| 0 <= k < rows@.len() implies #[trigger] rows@[k].from < nodes by {
                lemma_edges_in(rows@, k);
            }
        }
    }
    let mut start = starts(&rows, nodes)?;
    let mut to: Vec<Row<N>> = Vec::new();
    to.resize(rows.len(), first);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rows@[0] == first);
        assert(rows_ok(rows@) ==> rows_ok(to@)) by {
            if rows_ok(rows@) {
                assert(row_ok(first));
            }
        }
    }
    scatter(&rows, &mut start, &mut to);
    Some(to)
}

/// Where the group of each node below `nodes` starts among `rows` grouped, and the end of the
/// last; none when a row starts at node `nodes` or past it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        nodes < usize::MAX,
    ensures
        r matches Some(start) ==> {
            &&& start@.len() == nodes + 1
            &&& forall|k: int| 0 <= k < rows@.len() ==> #[trigger] rows@[k].from < nodes
            &&& forall|u: int| 0 <= u <= nodes ==> #[trigger] start@[u] == below(rows@, u)
        },
        (forall|k: int| 0 <= k < rows@.len() ==> #[trigger] rows@[k].from < nodes) ==> r is Some,
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `usize::try_from(u32)`; usize has at least 32 bits"
)]
fn starts<N: Keep>(rows: &[Row<N>], nodes: usize) -> Option<Vec<usize>> {
    let n = rows.len();
    let mut start: Vec<usize> = vec![0; nodes + 1];
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rows@.take(0) =~= Seq::<Row<N>>::empty());
    }
    // How many rows start at each node, one place on.
    // Bound: slice: `n` is the rows' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n == rows@.len(),
            start@.len() == nodes + 1,
            nodes < usize::MAX,
            forall|k: int| 0 <= k < i ==> #[trigger] rows@[k].from < nodes,
            start@[0] == 0,
            forall|u: int| 1 <= u <= nodes ==> #[trigger] start@[u] == count(rows@.take(i as int), u - 1),
        decreases n - i,
    ))]
    while i < n {
        let v = rows[i].from as usize;
        if v >= nodes {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.take(i + 1).drop_last() =~= rows@.take(i as int));
            assert(rows@[i as int] == rows@.take(i + 1).last());
            lemma_count_len(rows@.take(i + 1), v as int);
            assert(start@[v + 1] == count(rows@.take(i as int), v as int));
        }
        start[v + 1] += 1;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rows@.take(n as int) =~= rows@);
        lemma_below_ends(rows@, nodes as int);
    }
    // Then how many start at a node below.
    let mut v = 0;
    // Bound: nodes: `nodes` is the node count.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            v <= nodes,
            start@.len() == nodes + 1,
            n == rows@.len(),
            nodes < usize::MAX,
            forall|k: int| 0 <= k < n ==> #[trigger] rows@[k].from < nodes,
            forall|u: int| 0 <= u <= v ==> #[trigger] start@[u] == below(rows@, u),
            forall|u: int| v < u <= nodes ==> #[trigger] start@[u] == count(rows@, u - 1),
        decreases nodes - v,
    ))]
    while v < nodes {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_below_step(rows@, v as int);
            lemma_count_len(rows@, v as int + 1);
            assert(start@[v + 1] == count(rows@, v as int));
        }
        start[v + 1] += start[v];
        v += 1;
    }
    Some(start)
}

/// Writes each row of `from` into `to` at the end of the group of the node it starts at, the
/// groups starting at `start`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(start)@.len() >= 1,
        old(start)@.len() - 1 < usize::MAX,
        old(to)@.len() == from@.len(),
        forall|k: int| 0 <= k < from@.len() ==> #[trigger] from@[k].from < old(start)@.len() - 1,
        forall|u: int| 0 <= u < old(start)@.len() ==> #[trigger] old(start)@[u] == below(from@, u),
        rows_ok(from@) ==> rows_ok(old(to)@),
    ensures
        edges(final(to)@) == edges(from@),
        final(to)@.len() == from@.len(),
        rows_ok(from@) ==> rows_ok(final(to)@),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `usize::try_from(u32)`; usize has at least 32 bits"
)]
fn scatter<N: Keep>(from: &[Row<N>], start: &mut [usize], to: &mut [Row<N>]) {
    let n = from.len();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost top = start@.len() - 1;
        let ghost begin = start@;
        lemma_below_ends(from@, top);
        assert forall|u: int| 0 <= u < top implies #[trigger] begin[u + 1] == begin[u] + count(from@, u)
            && begin[u + 1] >= begin[u] by {
            lemma_below_step(from@, u);
        }
        assert forall|a: int, b: int| 0 <= a <= b <= top implies #[trigger] begin[a] <= #[trigger] begin[b] by {
            lemma_starts_rise(begin, top, a, b);
        }
        assert(from@.take(0) =~= Seq::<Row<N>>::empty());
        assert forall|u: int| 0 <= u < top implies #[trigger] start@[u] == begin[u] + count(from@.take(0), u) && start@[u] <= to@.len() by {
            assert(begin[u] <= begin[top]);
        }
        lemma_runs_empty(to@, begin, start@, top);
    }
    // Bound: slice: `n` is the rows' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n == from@.len(),
            to@.len() == n,
            start@.len() == top + 1 && begin.len() == top + 1,
            top < usize::MAX,
            forall|k: int| 0 <= k < from@.len() ==> #[trigger] from@[k].from < top,
            begin[0] == 0 && begin[top] == n,
            start@[top] == n,
            forall|a: int, b: int| 0 <= a <= b <= top ==> #[trigger] begin[a] <= #[trigger] begin[b],
            forall|u: int| 0 <= u < top ==> #[trigger] begin[u + 1] == begin[u] + count(from@, u),
            forall|u: int| 0 <= u < top ==> #[trigger] start@[u] == begin[u] + count(from@.take(i as int), u),
            runs(to@, begin, start@, top) == edges(from@.take(i as int)),
            rows_ok(from@) ==> rows_ok(to@),
        decreases n - i,
    ))]
    while i < n {
        let r = from[i];
        let w = r.from as usize;
        let at = start[w];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = to@;
            let ghost was = start@;
            assert(from@.take(i + 1).drop_last() =~= from@.take(i as int));
            assert(from@.take(i + 1).last() == r);
            lemma_count_prefix(from@, w as int, i + 1);
            assert(at < begin[w + 1]);
            assert(begin[w + 1] <= begin[top]);
            assert forall|k: int| 0 <= k < top implies #[trigger] begin[k] <= was[k] <= before.len() by {
                lemma_count_prefix(from@, k, i as int);
                assert(begin[k + 1] <= begin[top]);
            }
            assert forall|k: int| 0 <= k < top && k != w implies #[trigger] was[k] <= was[w as int] as int || begin[k] > was[w as int] as int by {
                lemma_count_prefix(from@, k, i as int);
                if k < w {
                    assert(begin[k + 1] <= begin[w as int]);
                } else {
                    assert(begin[w + 1] <= begin[k]);
                }
            }
            lemma_runs_write(before, begin, was, w as int, r, top);
        }
        to[at] = r;
        start[w] = at + 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(start@ =~= was.update(w as int, (was[w as int] + 1) as usize));
            assert(to@ =~= before.update(at as int, r));
            assert(from@.take(i + 1) =~= from@.take(i as int).push(r));
            lemma_edges_push(from@.take(i as int), r);
            if rows_ok(from@) {
                assert(row_ok(from@[i as int]));
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(from@.take(n as int) =~= from@);
        assert forall|k: int| 0 <= k < top implies #[trigger] start@[k] == begin[k + 1] by {}
        lemma_runs_full(to@, begin, start@, top);
        assert(to@.subrange(0, n as int) =~= to@);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::edge::Label;
    use crate::store::spell::Short;
    use proptest::prelude::*;

    /// Rows from the drawn `(from, to, value)`, of one label and one-byte values.
    fn rows(drawn: &[(u32, u32, u8)]) -> Vec<Row<Short>> {
        drawn
            .iter()
            .map(|&(from, to, value)| Row::new(from, to, Label::new(1), 1, Short::keep(&[value])))
            .collect()
    }

    /// The rows as tuples, to compare.
    fn seen(rows: &[Row<Short>]) -> Vec<(u32, u32, Short)> {
        rows.iter().map(|r| (r.from, r.to, r.value)).collect()
    }

    proptest! {
        /// Grouping keeps every row, groups them by where they start, rising, and keeps the
        /// order they came in within a group: a stable sort by where they start.
        #[test]
        fn groups_stably_by_where_rows_start(
            drawn in proptest::collection::vec((0_u32..12, 0_u32..12, any::<u8>()), 0..80),
            nodes in 12_usize..20,
        ) {
            let given = rows(&drawn);
            let mut want = seen(&given);
            want.sort_by_key(|&(from, _, _)| from);
            let grouped = grouped(given, nodes).unwrap();
            prop_assert_eq!(seen(&grouped), want);
        }

        /// A row that starts at a node past the last is refused, wherever it comes.
        #[test]
        fn a_row_past_the_nodes_is_refused(
            drawn in proptest::collection::vec((0_u32..12, 0_u32..12, any::<u8>()), 0..40),
            at in any::<prop::sample::Index>(),
            past in 0_u32..3,
        ) {
            let mut given = rows(&drawn);
            let row = Row::new(12 + past, 0, Label::new(1), 1, Short::keep(&[0]));
            given.insert(at.index(given.len() + 1), row);
            prop_assert!(grouped(given, 12).is_none());
        }
    }

    #[test]
    fn no_rows_group_as_none_with_no_nodes() {
        assert!(grouped(rows(&[]), 0).unwrap().is_empty());
        assert!(grouped(rows(&[(0, 0, 0)]), 0).is_none());
        assert!(grouped(rows(&[(0, 0, 0)]), usize::MAX).is_none());
    }
}
