//! How many edges a node's buckets hold, and what that bounds: draining a node takes away no
//! more halves of edges than twice what its buckets hold, and they hold no more than a quarter
//! of the memory's bytes, five for each of its heads besides.

use super::counted::{
    lemma_edges_from_counts, lemma_half_count, lemma_row_step, lemma_rows_none, terms,
};
use super::*;

verus! {

/// The edges node `n`'s first `k` buckets hold.
pub(in crate::graph) open spec fn stake<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        stake(store, labels, heads, n, k - 1)
            + bucket_at(store, heads, n, k - 1).edges_in(store, width_at(labels, heads, n, k - 1)).len()
    }
}

/// The graph's bytes node `n`'s first `k` buckets take beyond their heads.
pub(in crate::graph) open spec fn taken_by<M: Memory>(store: &Store<M>, heads: Seq<Seq<Head>>, n: int, k: int) -> Set<nat>
    decreases k,
{
    if k <= 0 {
        Set::empty()
    } else {
        taken_by(store, heads, n, k - 1) + set_at(store, heads, n, k - 1)
    }
}

/// Node `n`'s first `k` buckets hold at most a quarter as many edges as they take bytes, five
/// for each besides; the bytes are the graph's, each one of a bucket's.
proof fn lemma_stake_bytes<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, k: int)
    requires
        sound(store, labels, heads),
        0 <= n < heads.len(),
        0 <= k <= heads[n].len(),
    ensures
        4 * stake(store, labels, heads, n, k) <= taken_by(store, heads, n, k).len() + 20 * k,
        forall|x: nat| #[trigger] taken_by(store, heads, n, k).contains(x) ==> store.owned().contains_key(x)
            && exists|i: int| 0 <= i < k && #[trigger] set_at(store, heads, n, i).contains(x),
    decreases k,
{
    broadcast use vstd::set_lib::lemma_set_disjoint_lens;
    if k > 0 {
        let j = k - 1;
        lemma_stake_bytes(store, labels, heads, n, j);
        assert(node_ok(store, labels, heads, n));
        let b = bucket_at(store, heads, n, j);
        let w = width_at(labels, heads, n, j);
        assert(b.ok(store, n, w));
        b.lemma_few(store, n, w);
        b.lemma_ok(store, n, w);
        let before = taken_by(store, heads, n, j);
        let here = set_at(store, heads, n, j);
        assert forall|x: nat| before.contains(x) implies !here.contains(x) by {
            let i = choose|i: int| 0 <= i < j && #[trigger] set_at(store, heads, n, i).contains(x);
            assert(is_at(heads, n, i) && is_at(heads, n, j));
        }
        assert(before.disjoint(here));
        assert(taken_by(store, heads, n, k) == before + here);
        assert forall|x: nat| #[trigger] taken_by(store, heads, n, k).contains(x) implies store.owned().contains_key(x)
            && exists|i: int| 0 <= i < k && #[trigger] set_at(store, heads, n, i).contains(x) by {
            if here.contains(x) {
                assert(set_at(store, heads, n, j).contains(x));
            }
        }
    }
}

/// Node `n`'s buckets hold at most a quarter as many edges as the memory has bytes, five for
/// each of its heads besides.
pub(in crate::graph) proof fn lemma_stake_most<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int)
    requires
        sound(store, labels, heads),
        0 <= n < heads.len(),
        forall|a: nat| #[trigger] store.owned().dom().contains(a) ==> a < store.backed(),
    ensures
        4 * stake(store, labels, heads, n, heads[n].len() as int) <= store.backed() + 20 * heads[n].len(),
{
    broadcast use vstd::set_lib::range_set_properties;
    let k = heads[n].len() as int;
    lemma_stake_bytes(store, labels, heads, n, k);
    let all = Set::<nat>::range(0, store.backed());
    let mine = taken_by(store, heads, n, k);
    assert forall|x: nat| mine.contains(x) implies all.contains(x) by {
        assert(store.owned().dom().contains(x));
    }
    vstd::set_lib::lemma_len_subset(mine, all);
}

/// Node `n`'s first `k` buckets hold, in its rows of the three directions together, as many
/// edges as its stake.
proof fn lemma_stake_rows<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, k: int)
    requires
        sound(store, labels, heads),
        0 <= n < heads.len(),
        0 <= k <= heads[n].len(),
    ensures
        row(terms(store, labels, heads, Direction::Outgoing), n, k).len()
            + row(terms(store, labels, heads, Direction::Incoming), n, k).len()
            + row(terms(store, labels, heads, Direction::Undirected), n, k).len()
            == stake(store, labels, heads, n, k),
    decreases k,
{
    let (o, i, u) = (
        terms(store, labels, heads, Direction::Outgoing),
        terms(store, labels, heads, Direction::Incoming),
        terms(store, labels, heads, Direction::Undirected),
    );
    if k == 0 {
        lemma_rows_none(o, |m: int| 0, n);
        lemma_rows_none(i, |m: int| 0, n);
        lemma_rows_none(u, |m: int| 0, n);
    } else {
        let j = k - 1;
        lemma_stake_rows(store, labels, heads, n, j);
        lemma_row_step(o, n, j);
        lemma_row_step(i, n, j);
        lemma_row_step(u, n, j);
        let key = heads[n][j].spec_key();
        let es = bucket_at(store, heads, n, j).edges_in(store, width_at(labels, heads, n, j));
        lemma_edges_from_counts(n, key, es);
        assert(o(n, j) == half_at(store, labels, heads, Direction::Outgoing, n, j));
        assert(i(n, j) == half_at(store, labels, heads, Direction::Incoming, n, j));
        assert(u(n, j) == half_at(store, labels, heads, Direction::Undirected, n, j));
        match key.direction_of() {
            Direction::Outgoing => {},
            Direction::Incoming => {},
            Direction::Undirected => {},
        }
    }
}

/// An edge a bucket of direction `d` at node `n` would hold is in its half no more often than in
/// node `n`'s row of that direction.
proof fn lemma_half_row<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, d: Direction, n: int, x: Edge)
    requires
        sound(store, labels, heads),
        0 <= n < heads.len(),
        edge_of(n, Key::of(x.1, d), back(Key::of(x.1, d), x)) == x,
    ensures
        half(store, labels, heads, d).count(x) <= row(terms(store, labels, heads, d), n, heads[n].len() as int).count(x),
{
    let key = Key::of(x.1, d);
    Key::lemma_of(x.1, d);
    let e = back(key, x);
    lemma_half_count(store, labels, heads, n, key, e);
    if has_key(heads, n, key) {
        let j = key_at(heads, n, key);
        let es = bucket_at(store, heads, n, j).edges_in(store, width_at(labels, heads, n, j));
        assert(is_at(heads, n, j) && heads[n][j].spec_key() == key);
        lemma_edges_from(n, key, es, x);
        assert(terms(store, labels, heads, d)(n, j) == half_at(store, labels, heads, d, n, j));
        lemma_row_has(terms(store, labels, heads, d), n, heads[n].len() as int, j, x);
    }
}

/// A multiset no fuller than another anywhere is no longer.
proof fn lemma_le_len(b: Multiset<Edge>, a: Multiset<Edge>)
    requires
        forall|x: Edge| #[trigger] b.count(x) <= a.count(x),
    ensures
        b.len() <= a.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(b.subset_of(a));
    assert(a.sub(b).len() == a.len() - b.len());
}

/// A multiset no fuller anywhere than `a` and the mirror of `c` together is no longer than they
/// are.
proof fn lemma_mirrored_len(b: Multiset<Edge>, a: Multiset<Edge>, c: Multiset<Edge>)
    requires
        forall|x: Edge| #[trigger] b.count(x) <= a.count(x) + c.count(mirror(x)),
    ensures
        b.len() <= a.len() + c.len(),
    decreases b.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if b.len() > 0 {
        vstd::multiset::lemma_multiset_empty_len(b);
        let y = choose|y: Edge| b.count(y) > 0;
        crate::bucket::lemma_remove_len(b, y);
        let b2 = b.remove(y);
        if a.count(y) > 0 {
            crate::bucket::lemma_remove_len(a, y);
            let a2 = a.remove(y);
            assert forall|x: Edge| #[trigger] b2.count(x) <= a2.count(x) + c.count(mirror(x)) by {}
            lemma_mirrored_len(b2, a2, c);
        } else {
            let m = mirror(y);
            assert(c.count(m) > 0);
            crate::bucket::lemma_remove_len(c, m);
            let c2 = c.remove(m);
            assert forall|x: Edge| #[trigger] b2.count(x) <= a.count(x) + c2.count(mirror(x)) by {
                assert(mirror(mirror(x)) == x);
                assert(mirror(mirror(y)) == y);
            }
            lemma_mirrored_len(b2, a, c2);
        }
    }
}

/// A whole graph's edges, directed `now.0` and undirected `now.1` once some with node `v` at an
/// end are gone, lose no more halves than twice what `v`'s buckets hold.
pub(in crate::graph) proof fn lemma_drain_most<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, v: int, now: (Multiset<Edge>, Multiset<Edge>))
    requires
        whole(store, labels, heads),
        0 <= v < heads.len(),
        forall|x: Edge| #[trigger] now.0.count(x) <= half(store, labels, heads, Direction::Outgoing).count(x)
            && (now.0.count(x) < half(store, labels, heads, Direction::Outgoing).count(x) ==> x.0 == v || x.2 == v),
        forall|x: Edge| #[trigger] now.1.count(x) <= half(store, labels, heads, Direction::Undirected).count(x)
            && (now.1.count(x) < half(store, labels, heads, Direction::Undirected).count(x) ==> x.0 == v || x.2 == v),
    ensures
        half(store, labels, heads, Direction::Outgoing).len() + half(store, labels, heads, Direction::Undirected).len()
            <= now.0.len() + now.1.len() + 2 * stake(store, labels, heads, v, heads[v].len() as int),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let k = heads[v].len() as int;
    let (e, u) = (half(store, labels, heads, Direction::Outgoing), half(store, labels, heads, Direction::Undirected));
    let out = row(terms(store, labels, heads, Direction::Outgoing), v, k);
    let inn = row(terms(store, labels, heads, Direction::Incoming), v, k);
    let und = row(terms(store, labels, heads, Direction::Undirected), v, k);
    let (r, ru) = (e.sub(now.0), u.sub(now.1));
    assert(now.0.subset_of(e));
    assert(now.1.subset_of(u));
    assert forall|x: Edge| #[trigger] r.count(x) <= out.add(inn).count(x) by {
        if r.count(x) > 0 {
            if x.0 == v {
                Key::lemma_of(x.1, Direction::Outgoing);
                lemma_half_row(store, labels, heads, Direction::Outgoing, v, x);
            } else {
                Key::lemma_of(x.1, Direction::Incoming);
                lemma_half_row(store, labels, heads, Direction::Incoming, v, x);
            }
        }
    }
    lemma_le_len(r, out.add(inn));
    assert forall|x: Edge| #[trigger] ru.count(x) <= und.count(x) + und.count(mirror(x)) by {
        if ru.count(x) > 0 {
            Key::lemma_of(x.1, Direction::Undirected);
            if x.0 == v {
                lemma_half_row(store, labels, heads, Direction::Undirected, v, x);
            } else {
                let m = mirror(x);
                assert(u.count(x) == u.count(m));
                lemma_half_row(store, labels, heads, Direction::Undirected, v, m);
            }
        }
    }
    lemma_mirrored_len(ru, und, und);
    lemma_stake_rows(store, labels, heads, v, k);
}

} // verus!
