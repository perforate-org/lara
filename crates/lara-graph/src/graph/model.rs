//! The graph's model: every node's heads, each bucket right and apart from the others, and the
//! edges the out-buckets hold the same as those the in-buckets hold.

use super::nodes::{class_of, listed, spilled_at, spilled_count};
use super::nodes::{count_of, is_inline, unpacked};
use crate::bucket::{
    Bucket, FULL, Head, Held, Place, Spot, changed, in_place, sits, sorted, stored,
};
use crate::edge::{Direction, Key, Label, MAX_WIDTH, Width};
use crate::labels::{Labels, area_grown};
use crate::node::NodeState;
use crate::node::label::rising;
use crate::node::postings::Postings;
use crate::record::lemma_submap;
use crate::record::{
    MARK, RECORD, Record, base_of, bytes_at, contents, dir_of, entry_ok, fresh_list, front_kept,
    hint_in, in_list, is_packed, is_tree, kept_apart, lemma_dir_held, lemma_list_held,
    lemma_list_owned, lemma_offsets, lemma_place, lemma_places_apart, lemma_places_kept,
    lemma_same_front, lemma_tidy, lemma_widened, len_of, list_base, list_ext, list_ok, made,
    made_as, packed_ok, places, prefix_of, room_of, same_front, tidy, width_for,
};
use crate::store::ids::Ids;
use crate::store::le::u64_of;
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{NODE_RECORD, PAGE, SLAB_CLASSES, Span, Store, bytes_of, size_of};
use indexed::{has_label, indexed, lemma_index_same};
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::resource::Loc;

pub(super) mod blanked;
pub(super) mod counted;
pub(super) mod indexed;
pub(super) mod relisted;
pub(super) mod stake;
pub(super) mod unmade;

verus! {

broadcast use crate::bucket::lemma_fitted;

/// An edge: its source, label, target and value.
pub(crate) type Edge = (u32, Label, u32, Seq<u8>);

/// The sum of `f(n, j)` for `j < k`.
pub(super) open spec fn row(f: spec_fn(int, int) -> Multiset<Edge>, n: int, k: int) -> Multiset<Edge>
    decreases k,
{
    if k <= 0 {
        Multiset::empty()
    } else {
        row(f, n, k - 1).add(f(n, k - 1))
    }
}

/// The sum of the rows `n < k` of `f`, row `n` of `lens(n)`.
pub(super) open spec fn rows(f: spec_fn(int, int) -> Multiset<Edge>, lens: spec_fn(int) -> int, k: int) -> Multiset<Edge>
    decreases k,
{
    if k <= 0 {
        Multiset::empty()
    } else {
        rows(f, lens, k - 1).add(row(f, k - 1, lens(k - 1)))
    }
}

/// Changing one term of a row changes the row by as much.
proof fn lemma_row_swap(f: spec_fn(int, int) -> Multiset<Edge>, g: spec_fn(int, int) -> Multiset<Edge>, n: int, k: int, i: int)
    requires
        0 <= i < k,
        forall|j: int| 0 <= j < k && j != i ==> #[trigger] f(n, j) == g(n, j),
    ensures
        row(g, n, k).add(f(n, i)) == row(f, n, k).add(g(n, i)),
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if i < k - 1 {
        lemma_row_swap(f, g, n, k - 1, i);
        assert(f(n, k - 1) == g(n, k - 1));
    } else {
        lemma_row_same(f, g, n, k - 1);
    }
    assert(row(g, n, k) == row(g, n, k - 1).add(g(n, k - 1)));
    assert(row(f, n, k) == row(f, n, k - 1).add(f(n, k - 1)));
    assert forall|x: Edge| #[trigger] row(g, n, k).add(f(n, i)).count(x) == row(f, n, k).add(g(n, i)).count(x) by {
        if i < k - 1 {
            assert(row(g, n, k - 1).add(f(n, i)).count(x) == row(f, n, k - 1).add(g(n, i)).count(x));
        }
    }
    assert(row(g, n, k).add(f(n, i)) =~= row(f, n, k).add(g(n, i)));
}

/// Rows of equal terms are equal.
pub(super) proof fn lemma_row_same(f: spec_fn(int, int) -> Multiset<Edge>, g: spec_fn(int, int) -> Multiset<Edge>, n: int, k: int)
    requires
        forall|j: int| 0 <= j < k ==> #[trigger] f(n, j) == g(n, j),
    ensures
        row(f, n, k) == row(g, n, k),
    decreases k,
{
    if k > 0 {
        lemma_row_same(f, g, n, k - 1);
        assert(f(n, k - 1) == g(n, k - 1));
    }
}

/// Changing one term of the rows changes their sum by as much.
pub(super) proof fn lemma_rows_swap(
    f: spec_fn(int, int) -> Multiset<Edge>,
    g: spec_fn(int, int) -> Multiset<Edge>,
    lens: spec_fn(int) -> int,
    k: int,
    n: int,
    i: int,
)
    requires
        0 <= n < k,
        0 <= i < lens(n),
        forall|m: int, j: int| 0 <= m < k && 0 <= j < lens(m) && !(m == n && j == i) ==> #[trigger] f(m, j) == g(m, j),
    ensures
        rows(g, lens, k).add(f(n, i)) == rows(f, lens, k).add(g(n, i)),
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let m = k - 1;
    assert forall|j: int| 0 <= j < lens(m) && !(m == n && j == i) implies #[trigger] f(m, j) == g(m, j) by {}
    if n < m {
        lemma_rows_swap(f, g, lens, m, n, i);
        lemma_row_same(f, g, m, lens(m));
    } else {
        lemma_rows_same(f, g, lens, m);
        lemma_row_swap(f, g, m, lens(m), i);
    }
    assert(rows(g, lens, k) == rows(g, lens, m).add(row(g, m, lens(m))));
    assert(rows(f, lens, k) == rows(f, lens, m).add(row(f, m, lens(m))));
    assert forall|x: Edge| #[trigger] rows(g, lens, k).add(f(n, i)).count(x) == rows(f, lens, k).add(g(n, i)).count(x) by {
        if n < m {
            assert(rows(g, lens, m).add(f(n, i)).count(x) == rows(f, lens, m).add(g(n, i)).count(x));
        } else {
            assert(row(g, m, lens(m)).add(f(n, i)).count(x) == row(f, m, lens(m)).add(g(n, i)).count(x));
        }
    }
    assert(rows(g, lens, k).add(f(n, i)) =~= rows(f, lens, k).add(g(n, i)));
}

/// Rows of equal terms sum the same.
pub(super) proof fn lemma_rows_same(f: spec_fn(int, int) -> Multiset<Edge>, g: spec_fn(int, int) -> Multiset<Edge>, lens: spec_fn(int) -> int, k: int)
    requires
        forall|m: int, j: int| 0 <= m < k && 0 <= j < lens(m) ==> #[trigger] f(m, j) == g(m, j),
    ensures
        rows(f, lens, k) == rows(g, lens, k),
    decreases k,
{
    if k > 0 {
        lemma_rows_same(f, g, lens, k - 1);
        assert forall|j: int| 0 <= j < lens(k - 1) implies #[trigger] f(k - 1, j) == g(k - 1, j) by {}
        lemma_row_same(f, g, k - 1, lens(k - 1));
    }
}

/// An edge of a term is in its row as often, at least.
proof fn lemma_row_has(f: spec_fn(int, int) -> Multiset<Edge>, n: int, k: int, i: int, x: Edge)
    requires
        0 <= i < k,
    ensures
        row(f, n, k).count(x) >= f(n, i).count(x),
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if i < k - 1 {
        lemma_row_has(f, n, k - 1, i, x);
    }
}

/// An edge of a term is in the rows as often, at least.
pub(super) proof fn lemma_rows_has(f: spec_fn(int, int) -> Multiset<Edge>, lens: spec_fn(int) -> int, k: int, n: int, i: int, x: Edge)
    requires
        0 <= n < k,
        0 <= i < lens(n),
    ensures
        rows(f, lens, k).count(x) >= f(n, i).count(x),
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if n < k - 1 {
        lemma_rows_has(f, lens, k - 1, n, i, x);
    } else {
        lemma_row_has(f, n, lens(n), i, x);
    }
}

/// An edge in a row is in one of its terms.
proof fn lemma_row_found(f: spec_fn(int, int) -> Multiset<Edge>, n: int, k: int, x: Edge)
    requires
        row(f, n, k).count(x) > 0,
    ensures
        exists|j: int| 0 <= j < k && #[trigger] f(n, j).count(x) > 0,
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if k > 0 && f(n, k - 1).count(x) == 0 {
        lemma_row_found(f, n, k - 1, x);
    }
}

/// An edge in the rows is in one of their terms.
pub(super) proof fn lemma_rows_found(f: spec_fn(int, int) -> Multiset<Edge>, lens: spec_fn(int) -> int, k: int, x: Edge)
    requires
        rows(f, lens, k).count(x) > 0,
    ensures
        exists|m: int, j: int| 0 <= m < k && 0 <= j < lens(m) && #[trigger] f(m, j).count(x) > 0,
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if k > 0 {
        if row(f, k - 1, lens(k - 1)).count(x) > 0 {
            lemma_row_found(f, k - 1, lens(k - 1), x);
            let j = choose|j: int| 0 <= j < lens(k - 1) && #[trigger] f(k - 1, j).count(x) > 0;
            assert(f(k - 1, j).count(x) > 0);
        } else {
            lemma_rows_found(f, lens, k - 1, x);
        }
    }
}

/// The edge a bucket of `key` at node `n` holds as `e`.
pub(super) open spec fn edge_of(n: int, key: Key, e: (u32, Seq<u8>)) -> Edge {
    match key.direction_of() {
        Direction::Outgoing | Direction::Undirected => (n as u32, key.label_of(), e.0, e.1),
        Direction::Incoming => (e.0, key.label_of(), n as u32, e.1),
    }
}

/// What a bucket of `key` holds of edge `x`: its other end and value.
pub(super) open spec fn back(key: Key, x: Edge) -> (u32, Seq<u8>) {
    match key.direction_of() {
        Direction::Outgoing | Direction::Undirected => (x.2, x.3),
        Direction::Incoming => (x.0, x.3),
    }
}

/// The edges a bucket of `key` at node `n` holding `es` holds.
pub(super) open spec fn edges_from(n: int, key: Key, es: Seq<(u32, Seq<u8>)>) -> Multiset<Edge>
    decreases es.len(),
{
    if es.len() == 0 {
        Multiset::empty()
    } else {
        edges_from(n, key, es.drop_last()).insert(edge_of(n, key, es.last()))
    }
}

/// A bucket of one edge gives that edge alone.
pub(super) proof fn lemma_one_edge(n: int, key: Key, es: Seq<(u32, Seq<u8>)>, e: (u32, Seq<u8>))
    requires
        es.len() == 1,
        es.contains(e),
    ensures
        es =~= seq![e],
        edges_from(n, key, es) == Multiset::<Edge>::empty().insert(edge_of(n, key, e)),
{
    let k = choose|k: int| 0 <= k < es.len() && es[k] == e;
    assert(k == 0);
    assert(es =~= seq![e]);
    assert(es.drop_last() =~= Seq::<(u32, Seq<u8>)>::empty());
    reveal_with_fuel(edges_from, 2);
}

/// How often the edges from `es` hold `x`: as often as `es` holds what a bucket holds of it,
/// if it is of the bucket's node and key.
pub(super) proof fn lemma_edges_from(n: int, key: Key, es: Seq<(u32, Seq<u8>)>, x: Edge)
    ensures
        edges_from(n, key, es).count(x) == if edge_of(n, key, back(key, x)) == x {
            es.to_multiset().count(back(key, x))
        } else {
            0
        },
    decreases es.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    if es.len() == 0 {
        assert(es.to_multiset() =~= Multiset::empty());
    } else {
        let rest = es.drop_last();
        lemma_edges_from(n, key, rest, x);
        assert(rest.push(es.last()) =~= es);
        assert(es.to_multiset() == rest.to_multiset().insert(es.last()));
        let e = es.last();
        assert(back(key, edge_of(n, key, e)) == e);
    }
}

/// Edges from sequences that hold the same are the same.
pub(super) proof fn lemma_edges_same(n: int, key: Key, a: Seq<(u32, Seq<u8>)>, b: Seq<(u32, Seq<u8>)>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        edges_from(n, key, a) == edges_from(n, key, b),
{
    assert forall|x: Edge| edges_from(n, key, a).count(x) == edges_from(n, key, b).count(x) by {
        lemma_edges_from(n, key, a, x);
        lemma_edges_from(n, key, b, x);
    }
    assert(edges_from(n, key, a) =~= edges_from(n, key, b));
}

/// Taking `e` out of what a bucket holds takes its edge out of the bucket's edges, and putting
/// `f` in puts its edge in.
pub(super) proof fn lemma_edges_swap(
    n: int,
    key: Key,
    a: Seq<(u32, Seq<u8>)>,
    b: Seq<(u32, Seq<u8>)>,
    e: (u32, Seq<u8>),
    f: Option<(u32, Seq<u8>)>,
)
    requires
        b.to_multiset().count(e) > 0,
        a.to_multiset() == match f {
            Some(f) => b.to_multiset().remove(e).insert(f),
            None => b.to_multiset().remove(e),
        },
    ensures
        edges_from(n, key, b).count(edge_of(n, key, e)) > 0,
        edges_from(n, key, a) == match f {
            Some(f) => edges_from(n, key, b).remove(edge_of(n, key, e)).insert(edge_of(n, key, f)),
            None => edges_from(n, key, b).remove(edge_of(n, key, e)),
        },
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let x0 = edge_of(n, key, e);
    assert(back(key, x0) == e);
    lemma_edges_from(n, key, b, x0);
    let want = match f {
        Some(f) => edges_from(n, key, b).remove(x0).insert(edge_of(n, key, f)),
        None => edges_from(n, key, b).remove(x0),
    };
    assert forall|x: Edge| edges_from(n, key, a).count(x) == want.count(x) by {
        lemma_edges_from(n, key, a, x);
        lemma_edges_from(n, key, b, x);
        if let Some(f) = f {
            assert(back(key, edge_of(n, key, f)) == f);
        }
    }
    assert(edges_from(n, key, a) =~= want);
}

/// Whether `heads` has a head `i` for node `n`.
pub(super) open spec fn is_at(heads: Seq<Seq<Head>>, n: int, i: int) -> bool {
    0 <= n < heads.len() && 0 <= i < heads[n].len()
}

/// Node `n`'s bucket `i`.
pub(super) open spec fn bucket_at<M: Memory>(store: &Store<M>, heads: Seq<Seq<Head>>, n: int, i: int) -> Bucket {
    Bucket::of(places(store, n)[i], heads[n][i])
}

/// The width of the values of node `n`'s bucket `i`.
pub(super) open spec fn width_at(labels: &Labels, heads: Seq<Seq<Head>>, n: int, i: int) -> Width {
    width_for(labels, heads[n][i])
}

/// The graph's bytes node `n`'s bucket `i` takes beyond its head.
pub(super) open spec fn set_at<M: Memory>(store: &Store<M>, heads: Seq<Seq<Head>>, n: int, i: int) -> Set<nat> {
    bucket_at(store, heads, n, i).set_in(store)
}

/// Whether the graph's byte at `x` is in node `n`'s list of heads.
pub(super) open spec fn listed_at<M: Memory>(store: &Store<M>, n: int, x: int) -> bool {
    in_list(store.owned(), store.record_bytes(n), x)
}

/// Node `n`'s heads are tidy and its buckets right.
pub(super) open spec fn node_ok<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int) -> bool {
    &&& tidy(store, labels, n, heads[n])
    &&& forall|i: int| 0 <= i < heads[n].len()
        ==> #[trigger] bucket_at(store, heads, n, i).ok(store, n, width_at(labels, heads, n, i))
}

/// No two buckets take a byte, no bucket takes a byte of a list of heads, and no two lists
/// share one.
pub(super) open spec fn apart<M: Memory>(store: &Store<M>, heads: Seq<Seq<Head>>) -> bool {
    &&& forall|n1: int, i1: int, n2: int, i2: int, x: nat|
        is_at(heads, n1, i1) && is_at(heads, n2, i2) && (n1 != n2 || i1 != i2)
            && #[trigger] set_at(store, heads, n1, i1).contains(x)
            ==> !#[trigger] set_at(store, heads, n2, i2).contains(x)
    &&& forall|n1: int, i1: int, n2: int, x: nat|
        is_at(heads, n1, i1) && 0 <= n2 < heads.len() && #[trigger] set_at(store, heads, n1, i1).contains(x)
            ==> !#[trigger] listed_at(store, n2, x as int)
    &&& forall|n1: int, n2: int, x: int|
        0 <= n1 < heads.len() && 0 <= n2 < heads.len() && n1 != n2 && #[trigger] listed_at(store, n1, x)
            ==> !#[trigger] listed_at(store, n2, x)
}

/// Every bucket's label is one the table marks used.
pub(super) open spec fn labeled(labels: &Labels, heads: Seq<Seq<Head>>) -> bool {
    forall|n: int, i: int| is_at(heads, n, i) ==> #[trigger] labels.used(heads[n][i].spec_key().label_of())
}

/// The store holds the graph whose nodes have `heads`, the out-buckets hold the edges the
/// in-buckets do, and the undirected buckets hold each edge from both ends.
pub(super) open spec fn whole<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>) -> bool {
    &&& sound(store, labels, heads)
    &&& half(store, labels, heads, Direction::Outgoing) == half(store, labels, heads, Direction::Incoming)
    &&& labels.wf()
    &&& labeled(labels, heads)
    &&& alive(store, half(store, labels, heads, Direction::Outgoing))
    &&& undirected_ok(store, half(store, labels, heads, Direction::Undirected))
}

/// Edge `x` seen from its other end.
pub(super) open spec fn mirror(x: Edge) -> Edge {
    (x.2, x.1, x.0, x.3)
}

/// Each edge of `m` is in it as often as its mirror, and none has a deleted end: what the
/// undirected buckets hold, an edge from each of its ends (a self-loop once).
pub(super) open spec fn undirected_ok<M: Memory>(store: &Store<M>, m: Multiset<Edge>) -> bool {
    &&& forall|x: Edge| #[trigger] m.count(x) == m.count(mirror(x))
    &&& forall|x: Edge| #[trigger] m.count(x) > 0 ==> x.0 < store.nodes() && x.2 < store.nodes()
    &&& alive(store, m)
}

/// The undirected edges are right after two changes that each kept them, and every node and
/// its mark; they are the same as before.
pub(super) proof fn lemma_undirected_through<M: Memory>(after: (&Store<M>, Seq<Seq<Head>>), mid: (&Store<M>, Seq<Seq<Head>>), before: (&Store<M>, Seq<Seq<Head>>), labels: &Labels)
    requires
        undirected_ok(before.0, half(before.0, labels, before.1, Direction::Undirected)),
        half(after.0, labels, after.1, Direction::Undirected) == half(mid.0, labels, mid.1, Direction::Undirected),
        half(mid.0, labels, mid.1, Direction::Undirected) == half(before.0, labels, before.1, Direction::Undirected),
        marks_kept(after.0, before.0),
        after.0.nodes() >= before.0.nodes(),
    ensures
        undirected_ok(after.0, half(after.0, labels, after.1, Direction::Undirected)),
        half(after.0, labels, after.1, Direction::Undirected) == half(before.0, labels, before.1, Direction::Undirected),
{
    lemma_undirected_kept(after.0, before.0, half(before.0, labels, before.1, Direction::Undirected));
}

/// The undirected edges are right after a change that kept them, every node and its mark.
pub(super) proof fn lemma_undirected_kept<M: Memory>(after: &Store<M>, before: &Store<M>, m: Multiset<Edge>)
    requires
        undirected_ok(before, m),
        marks_kept(after, before),
        after.nodes() >= before.nodes(),
    ensures
        undirected_ok(after, m),
{
    assert forall|x: Edge| #[trigger] m.count(x) > 0 implies !gone(after, x.0 as int) && !gone(after, x.2 as int) by {
        assert(mark_of(after, x.0 as int) == mark_of(before, x.0 as int));
        assert(mark_of(after, x.2 as int) == mark_of(before, x.2 as int));
    }
}

/// A node `n`'s word of labels is right in a store of id `id`: its labels are in it, or in the
/// extent held aside under `spills[n]`, and they rise.
pub(super) open spec fn word_ok(id: Loc, spills: Map<int, Span>, n: int, word: u64) -> bool {
    &&& !is_inline(word) ==> {
        let c = class_of(word);
        &&& spills.contains_key(n)
        &&& spills[n].id() == id
        &&& spills[n].start() == spilled_at(word)
        &&& 0 <= c <= SLAB_CLASSES
        &&& spills[n].bytes().len() == size_of(c)
        &&& 2 * spilled_count(word) <= size_of(c)
        &&& spilled_at(word) % 16 == 0
        &&& c == SLAB_CLASSES ==> spilled_at(word) % (PAGE as int) == 0
    }
    &&& rising(labels_in(spills, n, word))
}

/// The labels a node `n`'s word names: in it, or in the extent held aside under `spills[n]`.
pub(super) open spec fn labels_in(spills: Map<int, Span>, n: int, word: u64) -> Seq<u16> {
    if is_inline(word) { unpacked(word) } else { listed(spills[n].bytes(), spilled_count(word)) }
}

/// Node `n`'s labels are where its word says, and rise.
pub(super) open spec fn labels_at<M: Memory>(store: &Store<M>, spills: Map<int, Span>, n: int) -> bool {
    word_ok(store.id(), spills, n, word_of(store, n))
}

/// Every node's labels are where its word says, and rise.
pub(super) open spec fn labels_rise<M: Memory>(store: &Store<M>, spills: Map<int, Span>) -> bool {
    forall|n: int| 0 <= n < store.nodes() ==> #[trigger] labels_at(store, spills, n)
}

/// Labels rise over a store whose nodes keep their labels' words and whose new nodes have none,
/// and the postings say as much of it.
pub(super) proof fn lemma_rise_kept<M: Memory>(after: &Store<M>, before: &Store<M>, spills: Map<int, Span>, postings: &Postings)
    requires
        labels_rise(before, spills),
        after.id() == before.id(),
        before.nodes() <= after.nodes(),
        forall|n: int| 0 <= n < before.nodes() ==> #[trigger] word_of(after, n) == word_of(before, n),
        forall|n: int| before.nodes() <= n < after.nodes() ==> #[trigger] word_of(after, n) == 0,
    ensures
        labels_rise(after, spills),
        indexed(before, spills, postings) ==> indexed(after, spills, postings),
{
    assert forall|n: int| 0 <= n < after.nodes() implies #[trigger] labels_at(after, spills, n)
        && (n >= before.nodes() ==> node_labels(after, spills, n) == Seq::<u16>::empty()) by {
        if n < before.nodes() {
            assert(labels_at(before, spills, n));
            assert(word_of(before, n) == word_of(after, n));
        } else {
            assert(word_of(after, n) == 0);
            assert(count_of(0) == 0);
            assert(labels_in(spills, n, 0) =~= Seq::<u16>::empty());
        }
    }
    if indexed(before, spills, postings) {
        postings.lemma_wf_moved(after, before);
        assert forall|n: int, l: int| 0 <= n < before.nodes() && 0 <= l < 65536 implies
            #[trigger] has_label(after, spills)(n, l) == has_label(before, spills)(n, l) by {
            assert(word_of(before, n) == word_of(after, n));
        }
        assert forall|n: int, l: int| before.nodes() <= n < after.nodes() && 0 <= l < 65536 implies
            !#[trigger] has_label(after, spills)(n, l) by {
            assert(node_labels(after, spills, n) == Seq::<u16>::empty());
        }
        lemma_index_same(postings, before.nodes(), has_label(before, spills), after.nodes(), has_label(after, spills));
    }
}

/// Labels rise over a store whose nodes keep their marks and labels, and the postings say as
/// much of it.
pub(super) proof fn lemma_rise_same<M: Memory>(after: &Store<M>, before: &Store<M>, spills: Map<int, Span>, postings: &Postings)
    requires
        labels_rise(before, spills),
        after.id() == before.id(),
        before.nodes() == after.nodes(),
        marks_kept(after, before),
    ensures
        labels_rise(after, spills),
        indexed(before, spills, postings) ==> indexed(after, spills, postings),
{
    assert forall|n: int| 0 <= n < before.nodes() implies #[trigger] word_of(after, n) == word_of(before, n) by {
        assert(tail_of(after, n) == tail_of(before, n));
    }
    lemma_rise_kept(after, before, spills, postings);
}

/// A store with the same id, nodes, owned bytes and records holds the same graph, every node's
/// labels where they were.
pub(super) proof fn lemma_room<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, spills: Map<int, Span>)
    requires
        whole(before, labels, heads),
        after.wf(),
        after.id() == before.id(),
        after.owned() == before.owned(),
        after.nodes() == before.nodes(),
        forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i),
        forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i),
    ensures
        whole(after, labels, heads),
        half(after, labels, heads, Direction::Outgoing) == half(before, labels, heads, Direction::Outgoing),
        half(after, labels, heads, Direction::Undirected) == half(before, labels, heads, Direction::Undirected),
        forall|m: int| 0 <= m < before.nodes() ==> #[trigger] mark_of(after, m) == mark_of(before, m)
            && word_of(after, m) == word_of(before, m),
        forall|m: int| #[trigger] labels_at(after, spills, m) == labels_at(before, spills, m),
        forall|m: int| #[trigger] node_labels(after, spills, m) == node_labels(before, spills, m),
{
    assert forall|i: int| 0 <= i < before.nodes() implies same_front(#[trigger] after.record_bytes(i), before.record_bytes(i)) by {
        assert(after.record_bytes(i) == before.record_bytes(i));
    }
    lemma_store_kept(after, before, labels, heads);
    assert forall|m: int| 0 <= m < before.nodes() implies #[trigger] mark_of(after, m) == mark_of(before, m)
        && tail_of(after, m) == tail_of(before, m) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
    }
    lemma_alive_same((after, labels, heads), (before, labels, heads));
    assert forall|m: int| #[trigger] labels_at(after, spills, m) == labels_at(before, spills, m) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
    }
    assert forall|m: int| #[trigger] node_labels(after, spills, m) == node_labels(before, spills, m) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
    }
}

/// Node `n`'s own bytes past its edge part: its mark, then its labels.
pub(super) open spec fn tail_of<M: Memory>(store: &Store<M>, n: int) -> Seq<u8> {
    store.record_bytes(n).subrange(MARK as int, NODE_RECORD as int)
}

/// The word of node `n`'s labels: the seven bytes past its mark.
pub(super) open spec fn word_of<M: Memory>(store: &Store<M>, n: int) -> u64 {
    u64_of(tail_of(store, n).subrange(1, 8).push(0))
}

/// Node `n`'s labels: in its word, or in the extent held aside under `spills[n]`.
pub(super) open spec fn node_labels<M: Memory>(store: &Store<M>, spills: Map<int, Span>, n: int) -> Seq<u16> {
    labels_in(spills, n, word_of(store, n))
}

/// Node `n`'s mark.
pub(super) open spec fn mark_of<M: Memory>(store: &Store<M>, n: int) -> u8 {
    store.record_bytes(n)[MARK as int]
}

/// Whether node `n` is deleted.
pub(super) open spec fn gone<M: Memory>(store: &Store<M>, n: int) -> bool {
    NodeState::of_mark(mark_of(store, n)) == NodeState::Deleted
}

/// No edge of `edges` has a deleted end.
pub(super) open spec fn alive<M: Memory>(store: &Store<M>, edges: Multiset<Edge>) -> bool {
    forall|x: Edge| #[trigger] edges.count(x) > 0 ==> !gone(store, x.0 as int) && !gone(store, x.2 as int)
}

/// Every node of `before` keeps its mark and labels.
pub(super) open spec fn marks_kept<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    forall|n: int|
        #![trigger mark_of(after, n)]
        #![trigger tail_of(after, n)]
        0 <= n < before.nodes() ==> mark_of(after, n) == mark_of(before, n) && tail_of(after, n) == tail_of(before, n)
}

/// Every edge of `now` joins the ends, by the label, of one of `was`.
pub(super) open spec fn ends_from(now: Multiset<Edge>, was: Multiset<Edge>) -> bool {
    forall|x: Edge| #[trigger] now.count(x) > 0 ==> exists|v: Seq<u8>| #[trigger] was.count((x.0, x.1, x.2, v)) > 0
}

/// An edge's ends are nodes.
pub(super) proof fn lemma_ends<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, x: Edge)
    requires
        sound(store, labels, heads),
        half(store, labels, heads, Direction::Outgoing) == half(store, labels, heads, Direction::Incoming),
        half(store, labels, heads, Direction::Outgoing).count(x) > 0,
    ensures
        x.0 < heads.len(),
        x.2 < heads.len(),
{
    lemma_edge(store, labels, heads, x);
    let j = key_at(heads, x.0 as int, Key::of(x.1, Direction::Outgoing));
    let k = key_at(heads, x.2 as int, Key::of(x.1, Direction::Incoming));
    assert(is_at(heads, x.0 as int, j));
    assert(is_at(heads, x.2 as int, k));
}

/// Edges joining the ends of a graph's, whose nodes keep their marks, have no deleted end.
pub(super) proof fn lemma_alive<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, now: Multiset<Edge>)
    requires
        whole(before, labels, heads),
        marks_kept(after, before),
        ends_from(now, half(before, labels, heads, Direction::Outgoing)),
    ensures
        alive(after, now),
{
    let was = half(before, labels, heads, Direction::Outgoing);
    assert forall|x: Edge| #[trigger] now.count(x) > 0 implies !gone(after, x.0 as int) && !gone(after, x.2 as int) by {
        let v = choose|v: Seq<u8>| #[trigger] was.count((x.0, x.1, x.2, v)) > 0;
        lemma_ends(before, labels, heads, (x.0, x.1, x.2, v));
        assert(mark_of(after, x.0 as int) == mark_of(before, x.0 as int));
        assert(mark_of(after, x.2 as int) == mark_of(before, x.2 as int));
    }
}

/// A bucket of node `n` changed where it was keeps every node's mark: the mark is past the
/// heads of the record.
pub(super) proof fn lemma_marks_changed<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket, r: Set<nat>)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        changed(after, before, at.0, b, r),
        b.place_of() == places(before, at.0)[at.1],
    ensures
        marks_kept(after, before),
{
    let n = at.0;
    assert(node_ok(before, labels, heads, n));
    lemma_place(before, labels, n, heads[n], at.1);
    assert forall|m: int| 0 <= m < before.nodes() implies #[trigger] mark_of(after, m) == mark_of(before, m) && tail_of(after, m) == tail_of(before, m) by {
        if m != n {
            assert(after.record_bytes(m) == before.record_bytes(m));
        } else {
            assert(before.record_bytes(n).len() == NODE_RECORD);
        }
    }
}

/// A graph holding the edges another whole one did, whose nodes keep their marks, has no edge
/// with a deleted end.
pub(super) proof fn lemma_alive_same<M: Memory>(after: (&Store<M>, &Labels, Seq<Seq<Head>>), before: (&Store<M>, &Labels, Seq<Seq<Head>>))
    requires
        whole(before.0, before.1, before.2),
        marks_kept(after.0, before.0),
        half(after.0, after.1, after.2, Direction::Outgoing) == half(before.0, before.1, before.2, Direction::Outgoing),
        half(after.0, after.1, after.2, Direction::Undirected) == half(before.0, before.1, before.2, Direction::Undirected),
        after.0.nodes() >= before.0.nodes(),
    ensures
        alive(after.0, half(after.0, after.1, after.2, Direction::Outgoing)),
        undirected_ok(after.0, half(after.0, after.1, after.2, Direction::Undirected)),
{
    lemma_ends_same(half(before.0, before.1, before.2, Direction::Outgoing));
    lemma_alive(after.0, before.0, before.1, before.2, half(after.0, after.1, after.2, Direction::Outgoing));
    lemma_undirected_kept(after.0, before.0, half(before.0, before.1, before.2, Direction::Undirected));
}

/// The undirected edges with `x` added, from both of its ends (once for a self-loop).
pub(super) open spec fn paired(m: Multiset<Edge>, x: Edge) -> Multiset<Edge> {
    if x.0 == x.2 {
        m.insert(x)
    } else {
        m.insert(x).insert(mirror(x))
    }
}

/// A whole graph with edge `x` between live nodes added, in direction `d` (`Out` for a directed
/// one), whose nodes keep their marks, is alive in both kinds of half.
pub(super) proof fn lemma_link_added<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, x: Edge, d: Direction)
    requires
        whole(before, labels, heads),
        marks_kept(after, before),
        after.nodes() == before.nodes(),
        x.0 < before.nodes(),
        x.2 < before.nodes(),
        !gone(before, x.0 as int),
        !gone(before, x.2 as int),
    ensures
        d != Direction::Undirected ==> alive(after, half(before, labels, heads, Direction::Outgoing).insert(x))
            && undirected_ok(after, half(before, labels, heads, Direction::Undirected)),
        d == Direction::Undirected ==> alive(after, half(before, labels, heads, Direction::Outgoing))
            && undirected_ok(after, paired(half(before, labels, heads, Direction::Undirected), x)),
{
    let u = half(before, labels, heads, Direction::Undirected);
    lemma_undirected_kept(after, before, u);
    if d == Direction::Undirected {
        lemma_ends_same(half(before, labels, heads, Direction::Outgoing));
        lemma_alive(after, before, labels, heads, half(before, labels, heads, Direction::Outgoing));
        let now = paired(u, x);
        assert(mark_of(after, x.0 as int) == mark_of(before, x.0 as int));
        assert(mark_of(after, x.2 as int) == mark_of(before, x.2 as int));
        assert forall|z: Edge| #[trigger] now.count(z) == now.count(mirror(z)) by {
            assert(mirror(mirror(z)) == z);
            assert(u.count(z) == u.count(mirror(z)));
            if x.0 == x.2 {
                assert(mirror(x) == x);
            }
        }
        assert forall|z: Edge| #[trigger] now.count(z) > 0 implies z.0 < after.nodes() && z.2 < after.nodes()
            && !gone(after, z.0 as int) && !gone(after, z.2 as int) by {
            if z != x && z != mirror(x) {
                assert(u.count(z) > 0);
            }
        }
    } else {
        lemma_alive_added(after, before, labels, heads, x);
    }
}

/// A whole graph's edges with one more between live nodes, whose nodes keep their marks, have
/// no deleted end.
pub(super) proof fn lemma_alive_added<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, x: Edge)
    requires
        whole(before, labels, heads),
        marks_kept(after, before),
        x.0 < before.nodes(),
        x.2 < before.nodes(),
        !gone(before, x.0 as int),
        !gone(before, x.2 as int),
    ensures
        alive(after, half(before, labels, heads, Direction::Outgoing).insert(x)),
{
    let was = half(before, labels, heads, Direction::Outgoing);
    let now = was.insert(x);
    assert forall|z: Edge| #[trigger] now.count(z) > 0 implies !gone(after, z.0 as int) && !gone(after, z.2 as int) by {
        if z != x {
            assert(was.count(z) > 0);
            lemma_ends(before, labels, heads, z);
        }
        assert(mark_of(after, z.0 as int) == mark_of(before, z.0 as int));
        assert(mark_of(after, z.2 as int) == mark_of(before, z.2 as int));
    }
}

/// A bucket held at node `n`'s place `i` is its bucket `i`.
pub(super) proof fn lemma_held_at<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, i: int, b: Bucket)
    requires
        sound(store, labels, heads),
        is_at(heads, n, i),
        b.place_of() == places(store, n)[i],
        crate::record::held(store, n, b),
    ensures
        b == bucket_at(store, heads, n, i),
{
    assert(node_ok(store, labels, heads, n));
    assert(entry_ok(store, labels, n, heads[n], i));
    lemma_place(store, labels, n, heads[n], i);
    let place = places(store, n)[i];
    Head::lemma_unique(b.head_of(), heads[n][i], place.slot_of(), bytes_at(store, n, place));
    b.lemma_parts();
}

/// A node whose buckets are all empty is no end of an edge.
pub(super) proof fn lemma_bare<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, x: Edge)
    requires
        sound(store, labels, heads),
        half(store, labels, heads, Direction::Outgoing) == half(store, labels, heads, Direction::Incoming),
        0 <= n < heads.len(),
        forall|j: int| 0 <= j < heads[n].len()
            ==> #[trigger] bucket_at(store, heads, n, j).edges_in(store, width_at(labels, heads, n, j)).len() == 0,
        half(store, labels, heads, Direction::Outgoing).count(x) > 0,
    ensures
        x.0 != n,
        x.2 != n,
{
    lemma_edge(store, labels, heads, x);
    if x.0 == n {
        let j = key_at(heads, n, Key::of(x.1, Direction::Outgoing));
        assert(is_at(heads, n, j));
        assert(bucket_at(store, heads, n, j).edges_in(store, width_at(labels, heads, n, j)).contains((x.2, x.3)));
    }
    if x.2 == n {
        let j = key_at(heads, n, Key::of(x.1, Direction::Incoming));
        assert(is_at(heads, n, j));
        assert(bucket_at(store, heads, n, j).edges_in(store, width_at(labels, heads, n, j)).contains((x.0, x.3)));
    }
}

/// A node whose buckets are all empty is no end of an undirected edge.
pub(super) proof fn lemma_bare_undirected<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, x: Edge)
    requires
        sound(store, labels, heads),
        undirected_ok(store, half(store, labels, heads, Direction::Undirected)),
        0 <= n < heads.len(),
        forall|j: int| 0 <= j < heads[n].len()
            ==> #[trigger] bucket_at(store, heads, n, j).edges_in(store, width_at(labels, heads, n, j)).len() == 0,
        half(store, labels, heads, Direction::Undirected).count(x) > 0,
    ensures
        x.0 != n,
        x.2 != n,
{
    let key = Key::of(x.1, Direction::Undirected);
    Key::lemma_of(x.1, Direction::Undirected);
    let m = half(store, labels, heads, Direction::Undirected);
    assert(m.count(mirror(x)) > 0);
    assert(edge_of(x.0 as int, key, (x.2, x.3)) == x);
    assert(edge_of(x.2 as int, key, (x.0, x.3)) == mirror(x));
    lemma_half_has(store, labels, heads, x.0 as int, key, (x.2, x.3));
    lemma_half_has(store, labels, heads, x.2 as int, key, (x.0, x.3));
    if x.0 == n {
        let j = key_at(heads, n, key);
        assert(is_at(heads, n, j));
        assert(bucket_at(store, heads, n, j).edges_in(store, width_at(labels, heads, n, j)).contains((x.2, x.3)));
    }
    if x.2 == n {
        let j = key_at(heads, n, key);
        assert(is_at(heads, n, j));
        assert(bucket_at(store, heads, n, j).edges_in(store, width_at(labels, heads, n, j)).contains((x.0, x.3)));
    }
}

/// A whole graph whose node `v` alone changed its mark, to one deleted only if it is no end of
/// an edge, has no edge with a deleted end.
pub(super) proof fn lemma_alive_marked<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, v: int)
    requires
        whole(before, labels, heads),
        half(after, labels, heads, Direction::Outgoing) == half(before, labels, heads, Direction::Outgoing),
        forall|n: int| 0 <= n < before.nodes() && n != v ==> #[trigger] mark_of(after, n) == mark_of(before, n),
        gone(after, v) ==> forall|x: Edge| #[trigger] half(before, labels, heads, Direction::Outgoing).count(x) > 0
            ==> x.0 != v && x.2 != v,
        half(after, labels, heads, Direction::Undirected) == half(before, labels, heads, Direction::Undirected),
        after.nodes() == before.nodes(),
        gone(after, v) ==> forall|x: Edge| #[trigger] half(before, labels, heads, Direction::Undirected).count(x) > 0
            ==> x.0 != v && x.2 != v,
    ensures
        alive(after, half(after, labels, heads, Direction::Outgoing)),
        undirected_ok(after, half(after, labels, heads, Direction::Undirected)),
{
    let und = half(before, labels, heads, Direction::Undirected);
    assert forall|x: Edge| #[trigger] und.count(x) > 0 implies !gone(after, x.0 as int) && !gone(after, x.2 as int) by {
        if x.0 != v {
            assert(mark_of(after, x.0 as int) == mark_of(before, x.0 as int));
        }
        if x.2 != v {
            assert(mark_of(after, x.2 as int) == mark_of(before, x.2 as int));
        }
    }
    let was = half(before, labels, heads, Direction::Outgoing);
    assert forall|x: Edge| #[trigger] was.count(x) > 0 implies !gone(after, x.0 as int) && !gone(after, x.2 as int) by {
        lemma_ends(before, labels, heads, x);
        if x.0 != v {
            assert(mark_of(after, x.0 as int) == mark_of(before, x.0 as int));
        }
        if x.2 != v {
            assert(mark_of(after, x.2 as int) == mark_of(before, x.2 as int));
        }
    }
}

/// Taking one `y` out takes out no other edge and adds none.
pub(super) proof fn lemma_removed(m: Multiset<Edge>, y: Edge)
    ensures
        forall|x: Edge| #[trigger] m.remove(y).count(x) <= m.count(x)
            && (m.remove(y).count(x) < m.count(x) ==> x == y),
{
    assert forall|x: Edge| #[trigger] m.remove(y).count(x) <= m.count(x)
        && (m.remove(y).count(x) < m.count(x) ==> x == y) by {
        lemma_swapped(m, y, None, x);
    }
}

/// Edges are joined as ever when none is added.
pub(super) proof fn lemma_ends_same(m: Multiset<Edge>)
    ensures
        ends_from(m, m),
{
    assert forall|x: Edge| #[trigger] m.count(x) > 0 implies exists|v: Seq<u8>| #[trigger] m.count((x.0, x.1, x.2, v)) > 0 by {
        assert(x == (x.0, x.1, x.2, x.3));
    }
}

/// The store holds the graph whose nodes have `heads`: each node's buckets right, and apart.
pub(super) open spec fn sound<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>) -> bool {
    &&& store.wf()
    &&& heads.len() == store.nodes()
    &&& store.nodes() <= u32::MAX + 1
    &&& forall|n: int| 0 <= n < heads.len() ==> #[trigger] node_ok(store, labels, heads, n)
    &&& apart(store, heads)
}

/// The edges node `n`'s bucket `i` holds, if its direction is `d`.
pub(super) open spec fn half_at<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, d: Direction, n: int, i: int) -> Multiset<Edge> {
    if heads[n][i].spec_key().direction_of() == d {
        edges_from(n, heads[n][i].spec_key(), bucket_at(store, heads, n, i).edges_in(store, width_at(labels, heads, n, i)))
    } else {
        Multiset::empty()
    }
}

/// The edges the buckets of direction `d` hold.
pub(super) open spec fn half<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, d: Direction) -> Multiset<Edge> {
    rows(
        |n: int, i: int| half_at(store, labels, heads, d, n, i),
        |n: int| heads[n].len() as int,
        heads.len() as int,
    )
}

/// `heads` with node `n`'s head `i` changed to `h`.
pub(super) open spec fn edit(heads: Seq<Seq<Head>>, n: int, i: int, h: Head) -> Seq<Seq<Head>> {
    heads.update(n, heads[n].update(i, h))
}

/// What an edit of node `n`'s bucket `i` where it was keeps of the store: the nodes, where
/// their records are, each node's places and lists.
pub(super) open spec fn edit_kept<M: Memory>(after: &Store<M>, before: &Store<M>, heads: Seq<Seq<Head>>) -> bool {
    &&& after.nodes() == before.nodes()
    &&& forall|m: int| #[trigger] after.spec_record_at(m) == before.spec_record_at(m)
    &&& forall|m: int| 0 <= m < heads.len() ==> {
        &&& #[trigger] places(after, m) == places(before, m)
        &&& after.record_bytes(m).len() == before.record_bytes(m).len()
        &&& forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x)
    }
}

/// Node `m`'s bucket `j` is as it was through an edit that gave node `e.0`'s bucket `e.1` the
/// head `e.2`: the same bucket and head, right, stored, the same bytes and edges.
pub(super) open spec fn kept_at<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, e: (int, int, Head), m: int, j: int) -> bool {
    &&& bucket_at(after, edit(heads, e.0, e.1, e.2), m, j) == bucket_at(before, heads, m, j)
    &&& edit(heads, e.0, e.1, e.2)[m][j] == heads[m][j]
    &&& bucket_at(before, heads, m, j).ok(after, m, width_at(labels, heads, m, j))
    &&& bucket_at(before, heads, m, j).stored_in(after, m)
    &&& set_at(after, edit(heads, e.0, e.1, e.2), m, j) == set_at(before, heads, m, j)
    &&& forall|d: Direction| #[trigger] half_at(after, labels, edit(heads, e.0, e.1, e.2), d, m, j) == half_at(before, labels, heads, d, m, j)
}

/// Every spot of bucket `b`, with values of `width` bytes, is one in `after` too, at the same
/// edge.
pub(super) open spec fn spots_kept<M: Memory>(after: &Store<M>, before: &Store<M>, b: Bucket, width: Width) -> bool {
    forall|s: Spot| #[trigger] b.spot_in(before, s, width)
        ==> b.spot_in(after, s, width) && b.edge_in(after, s, width) == b.edge_in(before, s, width)
            && b.run_at(after, s, width) == b.run_at(before, s, width)
}

/// When the edited bucket, node `edited.0`'s of key `edited.1`, is not node `keep.0`'s of key
/// `keep.1`, the edit keeps that bucket, and spot `keep.2` in it, at the same edge with the same
/// run before it.
pub(super) open spec fn kept_spot<M: Memory>(
    after: &Store<M>,
    before: &Store<M>,
    labels: &Labels,
    heads: (Seq<Seq<Head>>, Seq<Seq<Head>>),
    edited: (int, Key),
    keep: (int, Key, Spot),
) -> bool {
    let (m, k, s) = (keep.0, keep.1, keep.2);
    let b = bucket_at(before, heads.1, m, key_at(heads.1, m, k));
    let w = labels.width_of(k.label_of());
    has_key(heads.1, m, k) && !(m == edited.0 && k == edited.1) && b.spot_in(before, s, w) ==> {
        &&& has_key(heads.0, m, k)
        &&& key_at(heads.0, m, k) == key_at(heads.1, m, k)
        &&& bucket_at(after, heads.0, m, key_at(heads.0, m, k)) == b
        &&& b.spot_in(after, s, w)
        &&& b.edge_in(after, s, w) == b.edge_in(before, s, w)
        &&& b.run_at(after, s, w) == b.run_at(before, s, w)
    }
}

/// An edit of node `n`'s bucket `i` where it was keeps every node's places and lists.
proof fn lemma_edit_kept<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, i: int, b: Bucket, r: Set<nat>)
    requires
        sound(before, labels, heads),
        is_at(heads, n, i),
        b.place_of() == places(before, n)[i],
        changed(after, before, n, b, r),
        grown_from(before, heads, n, i, r),
    ensures
        edit_kept(after, before, heads),
{
    assert forall|m: int| 0 <= m < heads.len() implies {
        &&& #[trigger] places(after, m) == places(before, m)
        &&& after.record_bytes(m).len() == before.record_bytes(m).len()
        &&& forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x)
    } by {
        lemma_node_listed(after, before, labels, heads, (n, i), b, r, m);
    }
    assert(after.nodes() == before.nodes());
    assert(forall|m: int| #[trigger] after.spec_record_at(m) == before.spec_record_at(m));
    assert(forall|m: int| 0 <= m < heads.len() ==> #[trigger] places(after, m) == places(before, m));
    assert(forall|m: int| 0 <= m < heads.len() ==> #[trigger] after.record_bytes(m).len() == before.record_bytes(m).len());
    assert forall|m: int, x: int| 0 <= m < heads.len() implies #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
        lemma_node_listed(after, before, labels, heads, (n, i), b, r, m);
    }
}

/// An edit of node `at.0`'s bucket `at.1` where it was keeps node `m`'s places and list.
proof fn lemma_node_listed<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket, r: Set<nat>, m: int)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.place_of() == places(before, at.0)[at.1],
        changed(after, before, at.0, b, r),
        grown_from(before, heads, at.0, at.1, r),
        0 <= m < heads.len(),
    ensures
        places(after, m) == places(before, m),
        after.record_bytes(m).len() == before.record_bytes(m).len(),
        forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x),
{
    let n = at.0;
    assert(node_ok(before, labels, heads, n));
    lemma_place(before, labels, n, heads[n], at.1);
    if m == n && b.place_of() is Record {
        lemma_places_kept(after, before, n);
        assert forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
            assert(!in_list(after.owned(), after.record_bytes(n), x));
            assert(!in_list(before.owned(), before.record_bytes(n), x));
        }
    } else {
        lemma_list_frame(after, before, labels, heads, at, b, r, m);
    }
}

/// An edit of node `at.0`'s bucket `at.1` where it was, within bytes it took or the graph did
/// not own, keeps node `m`'s list, but for a listed head's own bytes, and so its places.
proof fn lemma_list_frame<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket, r: Set<nat>, m: int)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.place_of() == places(before, at.0)[at.1],
        changed(after, before, at.0, b, r),
        grown_from(before, heads, at.0, at.1, r),
        0 <= m < heads.len(),
        !(m == at.0 && b.place_of() is Record),
    ensures
        places(after, m) == places(before, m),
        after.record_bytes(m) == before.record_bytes(m),
        forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x),
        is_tree(before.record_bytes(m)) ==> dir_of(after.owned(), before.record_bytes(m)) == dir_of(before.owned(), before.record_bytes(m)),
        is_packed(before.record_bytes(m)) ==> front_kept(after.owned(), before.owned(), before.record_bytes(m)),
        is_packed(before.record_bytes(m)) ==> forall|j: int| 0 <= j < len_of(before.record_bytes(m))
            ==> #[trigger] hint_in(before.record_bytes(m), list_ext(after.owned(), before.record_bytes(m)), len_of(before.record_bytes(m)), j)
                == hint_in(before.record_bytes(m), list_ext(before.owned(), before.record_bytes(m)), len_of(before.record_bytes(m)), j),
{
    let n = at.0;
    let rb = before.record_bytes(m);
    assert(node_ok(before, labels, heads, n));
    assert(node_ok(before, labels, heads, m));
    lemma_place(before, labels, n, heads[n], at.1);
    assert(after.record_bytes(m) == rb);
    if is_tree(rb) {
        let dir = base_of(rb);
        assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            assert(listed_at(before, m, a as int));
            if r.contains(a) {
                assert(set_at(before, heads, n, at.1).contains(a));
            }
            if in_place(b.place_of(), a as int) {
                assert(listed_at(before, n, a as int));
            }
        }
    }
    if is_packed(rb) {
        lemma_offsets(list_ext(before.owned(), rb), len_of(rb), 0, len_of(rb));
        assert forall|a: nat| list_base(rb) <= a < list_base(rb) + prefix_of(len_of(rb))
            implies #[trigger] after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
            assert(listed_at(before, m, a as int)) by {
                assert(in_list(before.owned(), rb, a as int));
            }
            assert(before.owned().dom().contains(a));
            assert(listed_at(before, m, a as int));
            if r.contains(a) {
                assert(set_at(before, heads, n, at.1).contains(a));
            }
            if in_place(b.place_of(), a as int) {
                assert(listed_at(before, n, a as int));
            }
        }
        crate::record::lemma_front_is_kept(after.owned(), before.owned(), rb);
    }
    lemma_dir_held(after, before, m);
}

/// An edit of node `n`'s bucket `i` where it was keeps every other bucket: right, stored, the
/// same bytes and edges.
proof fn lemma_other_kept<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int, int, int), b: Bucket, r: Set<nat>)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        is_at(heads, at.2, at.3),
        !(at.2 == at.0 && at.3 == at.1),
        b.place_of() == places(before, at.0)[at.1],
        changed(after, before, at.0, b, r),
        grown_from(before, heads, at.0, at.1, r),
        edit_kept(after, before, heads),
    ensures
        bucket_at(before, heads, at.2, at.3).ok(after, at.2, width_at(labels, heads, at.2, at.3)),
        bucket_at(before, heads, at.2, at.3).stored_in(after, at.2),
        bucket_at(before, heads, at.2, at.3).set_in(after) == set_at(before, heads, at.2, at.3),
        bucket_at(before, heads, at.2, at.3).edges_in(after, width_at(labels, heads, at.2, at.3))
            == bucket_at(before, heads, at.2, at.3).edges_in(before, width_at(labels, heads, at.2, at.3)),
        bucket_at(before, heads, at.2, at.3).roomy_in(after) == bucket_at(before, heads, at.2, at.3).roomy_in(before),
        spots_kept(after, before, bucket_at(before, heads, at.2, at.3), width_at(labels, heads, at.2, at.3)),
{
    let (n, i, m, j) = (at.0, at.1, at.2, at.3);
    let bm = bucket_at(before, heads, m, j);
    let w = width_at(labels, heads, m, j);
    let place = places(before, m)[j];
    let here = places(before, n)[i];
    Bucket::lemma_of(place, heads[m][j]);
    assert(node_ok(before, labels, heads, m));
    assert(node_ok(before, labels, heads, n));
    assert(bm.ok(before, m, w));
    assert(entry_ok(before, labels, m, heads[m], j));
    lemma_place(before, labels, m, heads[m], j);
    lemma_place(before, labels, n, heads[n], i);
    if m == n {
        lemma_places_apart(before, labels, n, heads[n], i, j);
    }
    bm.lemma_stored(before, m);
    bm.lemma_ok(before, m, w);
    assert forall|x: nat| #[trigger] bm.set_in(before).contains(x)
        implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
        assert(set_at(before, heads, m, j).contains(x));
        assert(!set_at(before, heads, n, i).contains(x));
        if r.contains(x) {
            assert(set_at(before, heads, n, i).contains(x) || !before.owned().contains_key(x));
        }
        if in_place(here, x as int) {
            assert(listed_at(before, n, x as int));
        }
    }
    assert forall|x: nat| #[trigger] in_place(place, x as int)
        implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
        assert(listed_at(before, m, x as int));
        if r.contains(x) {
            assert(set_at(before, heads, n, i).contains(x) || !before.owned().contains_key(x));
            if set_at(before, heads, n, i).contains(x) {
                assert(!listed_at(before, m, x as int));
            }
        }
        if in_place(here, x as int) {
            assert(listed_at(before, n, x as int));
        }
    }
    bm.lemma_frame(after, before, m, w);
}

/// An edit of node `at.0`'s bucket `at.1` keeps any other bucket's spot ([`kept_spot`]).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_kept_spot<M: Memory>(
    after: &Store<M>,
    before: &Store<M>,
    labels: &Labels,
    heads: Seq<Seq<Head>>,
    at: (int, int),
    b: Bucket,
    keep: (int, Key, Spot),
)
    requires
        sound(before, labels, heads),
        sound(after, labels, edit(heads, at.0, at.1, b.head_of())),
        is_at(heads, at.0, at.1),
        edit(heads, at.0, at.1, b.head_of())[at.0][at.1].spec_key() == heads[at.0][at.1].spec_key(),
        forall|m: int, j: int| is_at(heads, m, j) && !(m == at.0 && j == at.1) ==> {
            &&& #[trigger] bucket_at(after, edit(heads, at.0, at.1, b.head_of()), m, j) == bucket_at(before, heads, m, j)
            &&& edit(heads, at.0, at.1, b.head_of())[m][j] == heads[m][j]
            &&& spots_kept(after, before, bucket_at(before, heads, m, j), width_at(labels, heads, m, j))
        },
    ensures
        kept_spot(after, before, labels, (edit(heads, at.0, at.1, b.head_of()), heads), (at.0, heads[at.0][at.1].spec_key()), keep),
{
    let hs = edit(heads, at.0, at.1, b.head_of());
    let (m, k, s) = (keep.0, keep.1, keep.2);
    if has_key(heads, m, k) && !(m == at.0 && k == heads[at.0][at.1].spec_key()) {
        let j = key_at(heads, m, k);
        assert(is_at(heads, m, j) && heads[m][j].spec_key() == k);
        assert(!(m == at.0 && j == at.1));
        assert(hs[m][j] == heads[m][j]);
        assert(hs.len() == heads.len() && hs[m].len() == heads[m].len());
        assert(is_at(hs, m, j));
        lemma_key_at(after, labels, hs, m, j);
        assert(node_ok(before, labels, heads, m));
        assert(entry_ok(before, labels, m, heads[m], j));
        assert(width_at(labels, heads, m, j) == labels.width_of(k.label_of()));
        let (kept, w) = (bucket_at(before, heads, m, j), width_at(labels, heads, m, j));
        assert(bucket_at(after, hs, m, j) == kept);
        assert(spots_kept(after, before, kept, w));
    }
}

/// Editing node `n`'s bucket `i` where it was, within the bytes it takes, keeps the graph sound
/// with the bucket's new head, and every other bucket as it was.
pub(super) proof fn lemma_edit<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, i: int, b: Bucket)
    requires
        sound(before, labels, heads),
        is_at(heads, n, i),
        b.edited_from(after, before, n, bucket_at(before, heads, n, i), width_at(labels, heads, n, i)),
    ensures
        sound(after, labels, edit(heads, n, i, b.head_of())),
        bucket_at(after, edit(heads, n, i, b.head_of()), n, i) == b,
        width_at(labels, edit(heads, n, i, b.head_of()), n, i) == width_at(labels, heads, n, i),
        edit(heads, n, i, b.head_of())[n][i].spec_key() == heads[n][i].spec_key(),
        forall|m: int, j: int| is_at(heads, m, j) && !(m == n && j == i) ==> {
            &&& #[trigger] bucket_at(after, edit(heads, n, i, b.head_of()), m, j) == bucket_at(before, heads, m, j)
            &&& edit(heads, n, i, b.head_of())[m][j] == heads[m][j]
            &&& spots_kept(after, before, bucket_at(before, heads, m, j), width_at(labels, heads, m, j))
        },
        forall|d: Direction| #[trigger] half(after, labels, edit(heads, n, i, b.head_of()), d).add(half_at(before, labels, heads, d, n, i))
            == half(before, labels, heads, d).add(half_at(after, labels, edit(heads, n, i, b.head_of()), d, n, i)),
        marks_kept(after, before),
{
    let was = bucket_at(before, heads, n, i);
    let w = width_at(labels, heads, n, i);
    Bucket::lemma_of(places(before, n)[i], heads[n][i]);
    b.lemma_edited_parts(after, before, n, was, w);
    lemma_marks_changed(after, before, labels, heads, (n, i), b, was.set_in(before));
    lemma_grow(after, before, labels, heads, (n, i), b, set_at(before, heads, n, i));
}

/// Every byte of `r` is one node `n`'s bucket `i` took, or one the graph did not own.
pub(super) open spec fn grown_from<M: Memory>(before: &Store<M>, heads: Seq<Seq<Head>>, n: int, i: int, r: Set<nat>) -> bool {
    forall|x: nat| #[trigger] r.contains(x) ==> set_at(before, heads, n, i).contains(x) || !before.owned().contains_key(x)
}

/// Changing node `n`'s bucket `i` where it was, within the bytes `r` that it took or the graph
/// did not own, keeps the graph sound with the bucket's new head, and every other bucket as it
/// was.
pub(super) proof fn lemma_grow<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket, r: Set<nat>)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.place_of() == places(before, at.0)[at.1],
        b.head_of().spec_key() == heads[at.0][at.1].spec_key(),
        b.ok(after, at.0, width_at(labels, heads, at.0, at.1)),
        b.stored_in(after, at.0),
        changed(after, before, at.0, b, r),
        grown_from(before, heads, at.0, at.1, r),
        forall|x: nat| #[trigger] b.set_in(after).contains(x) ==> r.contains(x),
    ensures
        sound(after, labels, edit(heads, at.0, at.1, b.head_of())),
        bucket_at(after, edit(heads, at.0, at.1, b.head_of()), at.0, at.1) == b,
        width_at(labels, edit(heads, at.0, at.1, b.head_of()), at.0, at.1) == width_at(labels, heads, at.0, at.1),
        edit(heads, at.0, at.1, b.head_of())[at.0][at.1].spec_key() == heads[at.0][at.1].spec_key(),
        forall|m: int, j: int| is_at(heads, m, j) && !(m == at.0 && j == at.1) ==> {
            &&& #[trigger] bucket_at(after, edit(heads, at.0, at.1, b.head_of()), m, j) == bucket_at(before, heads, m, j)
            &&& edit(heads, at.0, at.1, b.head_of())[m][j] == heads[m][j]
            &&& bucket_at(before, heads, m, j).roomy_in(after) == bucket_at(before, heads, m, j).roomy_in(before)
            &&& spots_kept(after, before, bucket_at(before, heads, m, j), width_at(labels, heads, m, j))
        },
        forall|m: int| 0 <= m < heads.len() && m != at.0 ==> #[trigger] places(after, m) == places(before, m)
            && after.record_bytes(m) == before.record_bytes(m),
        forall|d: Direction| #[trigger] half(after, labels, edit(heads, at.0, at.1, b.head_of()), d).add(half_at(before, labels, heads, d, at.0, at.1))
            == half(before, labels, heads, d).add(half_at(after, labels, edit(heads, at.0, at.1, b.head_of()), d, at.0, at.1)),
{
    let (n, i) = (at.0, at.1);
    let hs = edit(heads, n, i, b.head_of());
    b.lemma_parts();
    lemma_edit_kept(after, before, labels, heads, n, i, b, r);
    assert(hs.len() == heads.len());
    assert forall|m: int| 0 <= m < hs.len() implies #[trigger] hs[m].len() == heads[m].len() by {}
    // Every bucket is the one it was, but the edited one, which is `b`.
    assert forall|m: int, j: int| is_at(heads, m, j) && !(m == n && j == i)
        implies #[trigger] kept_at(after, before, labels, heads, (n, i, b.head_of()), m, j) by {
        assert(places(after, m) == places(before, m));
        lemma_other_kept(after, before, labels, heads, (n, i, m, j), b, r);
    }
    assert forall|m: int, j: int| is_at(heads, m, j) && !(m == n && j == i) implies
        #[trigger] bucket_at(before, heads, m, j).roomy_in(after) == bucket_at(before, heads, m, j).roomy_in(before)
            && spots_kept(after, before, bucket_at(before, heads, m, j), width_at(labels, heads, m, j)) by {
        lemma_other_kept(after, before, labels, heads, (n, i, m, j), b, r);
    }
    assert forall|m: int, j: int| is_at(heads, m, j) && !(m == n && j == i) implies {
        &&& #[trigger] bucket_at(after, hs, m, j) == bucket_at(before, heads, m, j)
        &&& hs[m][j] == heads[m][j]
    } by {
        assert(kept_at(after, before, labels, heads, (n, i, b.head_of()), m, j));
    }
    assert forall|d: Direction, m: int, j: int| is_at(heads, m, j) && !(m == n && j == i) implies
        #[trigger] half_at(after, labels, hs, d, m, j) == half_at(before, labels, heads, d, m, j) by {
        assert(kept_at(after, before, labels, heads, (n, i, b.head_of()), m, j));
    }
    assert(bucket_at(after, hs, n, i) == b) by {
        assert(places(after, n) == places(before, n));
    }
    lemma_edit_sound(after, before, labels, heads, (n, i), b, r);
    assert forall|d: Direction| #[trigger] half(after, labels, hs, d).add(half_at(before, labels, heads, d, n, i))
        == half(before, labels, heads, d).add(half_at(after, labels, hs, d, n, i)) by {
        lemma_edit_half(after, before, labels, heads, n, i, b, d);
    }
}

/// The halves after an edit of node `n`'s bucket `i`, the rest of the graph kept.
proof fn lemma_edit_half<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, i: int, b: Bucket, d: Direction)
    requires
        is_at(heads, n, i),
        forall|m: int| 0 <= m < heads.len() ==> #[trigger] edit(heads, n, i, b.head_of())[m].len() == heads[m].len(),
        forall|m: int, j: int| is_at(heads, m, j) && !(m == n && j == i)
            ==> #[trigger] half_at(after, labels, edit(heads, n, i, b.head_of()), d, m, j) == half_at(before, labels, heads, d, m, j),
    ensures
        half(after, labels, edit(heads, n, i, b.head_of()), d).add(half_at(before, labels, heads, d, n, i))
            == half(before, labels, heads, d).add(half_at(after, labels, edit(heads, n, i, b.head_of()), d, n, i)),
{
    let hs = edit(heads, n, i, b.head_of());
    let f = |m: int, j: int| half_at(before, labels, heads, d, m, j);
    let g = |m: int, j: int| half_at(after, labels, hs, d, m, j);
    let lens = |m: int| heads[m].len() as int;
    let lens2 = |m: int| hs[m].len() as int;
    assert(lens2 =~= lens) by {
        assert(hs.len() == heads.len());
        assert forall|m: int| #[trigger] lens2(m) == lens(m) by {
            if 0 <= m < heads.len() {
                assert(hs[m].len() == heads[m].len());
            }
        }
    }
    assert forall|m: int, j: int| 0 <= m < heads.len() && 0 <= j < lens(m) && !(m == n && j == i)
        implies #[trigger] f(m, j) == g(m, j) by {
        assert(is_at(heads, m, j));
    }
    lemma_rows_swap(f, g, lens, heads.len() as int, n, i);
    assert(hs.len() == heads.len());
}

/// An edit of node `n`'s bucket `i`, the rest of the graph kept, leaves it sound.
proof fn lemma_edit_sound<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket, r: Set<nat>)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.place_of() == places(before, at.0)[at.1],
        b.head_of().spec_key() == heads[at.0][at.1].spec_key(),
        b.ok(after, at.0, width_at(labels, heads, at.0, at.1)),
        b.stored_in(after, at.0),
        changed(after, before, at.0, b, r),
        grown_from(before, heads, at.0, at.1, r),
        forall|x: nat| #[trigger] b.set_in(after).contains(x) ==> r.contains(x),
        edit_kept(after, before, heads),
        bucket_at(after, edit(heads, at.0, at.1, b.head_of()), at.0, at.1) == b,
        forall|m: int| 0 <= m < heads.len() ==> #[trigger] edit(heads, at.0, at.1, b.head_of())[m].len() == heads[m].len(),
        forall|m: int, j: int| is_at(heads, m, j) && !(m == at.0 && j == at.1)
            ==> #[trigger] kept_at(after, before, labels, heads, (at.0, at.1, b.head_of()), m, j),
    ensures
        sound(after, labels, edit(heads, at.0, at.1, b.head_of())),
{
    let (n, i) = (at.0, at.1);
    let hs = edit(heads, n, i, b.head_of());
    assert(hs.len() == heads.len());
    // A byte the edited bucket takes now it took before, or the graph did not own.
    assert forall|x: nat| #[trigger] set_at(after, hs, n, i).contains(x)
        implies set_at(before, heads, n, i).contains(x) || !before.owned().contains_key(x) by {
        assert(b.set_in(after).contains(x));
        assert(r.contains(x));
    }
    assert forall|m: int, j: int| is_at(hs, m, j) && !(m == n && j == i) implies
        #[trigger] set_at(after, hs, m, j) == set_at(before, heads, m, j) && is_at(heads, m, j) by {
        assert(hs[m].len() == heads[m].len());
        assert(kept_at(after, before, labels, heads, (n, i, b.head_of()), m, j));
    }
    // Each node is right.
    assert forall|m: int| 0 <= m < hs.len() implies #[trigger] node_ok(after, labels, hs, m) by {
        assert(node_ok(before, labels, heads, m));
        assert(hs[m].len() == heads[m].len());
        lemma_node_kept(after, before, labels, heads, (n, i, m), b, r);
    }
    // And apart.
    assert forall|n1: int, i1: int, n2: int, i2: int, x: nat|
        is_at(hs, n1, i1) && is_at(hs, n2, i2) && (n1 != n2 || i1 != i2)
            && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] set_at(after, hs, n2, i2).contains(x) by {
        assert(hs[n1].len() == heads[n1].len() && hs[n2].len() == heads[n2].len());
        if set_at(after, hs, n2, i2).contains(x) {
            if n1 == n && i1 == i {
                lemma_set_owned(before, labels, heads, n2, i2);
            } else if n2 == n && i2 == i {
                lemma_set_owned(before, labels, heads, n1, i1);
            }
        }
    }
    assert forall|n1: int, i1: int, n2: int, x: nat|
        is_at(hs, n1, i1) && 0 <= n2 < hs.len() && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] listed_at(after, n2, x as int) by {
        assert(hs[n1].len() == heads[n1].len());
        assert(places(after, n2) == places(before, n2));
        assert(listed_at(after, n2, x as int) == listed_at(before, n2, x as int));
        if listed_at(before, n2, x as int) {
            lemma_listed_owned(before, labels, heads, n2, x as int);
        }
    }
    assert forall|n1: int, n2: int, x: int|
        0 <= n1 < hs.len() && 0 <= n2 < hs.len() && n1 != n2 && #[trigger] listed_at(after, n1, x)
            implies !#[trigger] listed_at(after, n2, x) by {
        assert(places(after, n1) == places(before, n1));
        assert(listed_at(after, n1, x) == listed_at(before, n1, x));
        assert(places(after, n2) == places(before, n2));
        assert(listed_at(after, n2, x) == listed_at(before, n2, x));
    }
}

/// The bytes a right bucket takes are the graph's.
pub(super) proof fn lemma_set_owned<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, m: int, j: int)
    requires
        sound(store, labels, heads),
        is_at(heads, m, j),
    ensures
        forall|x: nat| #[trigger] set_at(store, heads, m, j).contains(x) ==> store.owned().contains_key(x),
{
    assert(node_ok(store, labels, heads, m));
    bucket_at(store, heads, m, j).lemma_ok(store, m, width_at(labels, heads, m, j));
}

/// The bytes of a node's list are the graph's.
pub(super) proof fn lemma_listed_owned<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, m: int, x: int)
    requires
        sound(store, labels, heads),
        0 <= m < heads.len(),
        listed_at(store, m, x),
    ensures
        store.owned().contains_key(x as nat),
{
    assert(node_ok(store, labels, heads, m));
    lemma_list_owned(store, store.record_bytes(m));
}

/// Node `m` is right after an edit of node `n`'s bucket `i`, the rest of the graph kept.
proof fn lemma_node_kept<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int, int), b: Bucket, r: Set<nat>)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        0 <= at.2 < heads.len(),
        b.place_of() == places(before, at.0)[at.1],
        b.head_of().spec_key() == heads[at.0][at.1].spec_key(),
        b.ok(after, at.0, width_at(labels, heads, at.0, at.1)),
        b.stored_in(after, at.0),
        changed(after, before, at.0, b, r),
        grown_from(before, heads, at.0, at.1, r),
        edit_kept(after, before, heads),
        bucket_at(after, edit(heads, at.0, at.1, b.head_of()), at.0, at.1) == b,
        forall|k: int| 0 <= k < heads.len() ==> #[trigger] edit(heads, at.0, at.1, b.head_of())[k].len() == heads[k].len(),
        forall|k: int, j: int| is_at(heads, k, j) && !(k == at.0 && j == at.1)
            ==> #[trigger] kept_at(after, before, labels, heads, (at.0, at.1, b.head_of()), k, j),
    ensures
        node_ok(after, labels, edit(heads, at.0, at.1, b.head_of()), at.2),
{
    let (n, i, m) = (at.0, at.1, at.2);
    let hs = edit(heads, n, i, b.head_of());
    let rb = before.record_bytes(m);
    assert(node_ok(before, labels, heads, m));
    assert(places(after, m) == places(before, m));
    assert(hs[m].len() == heads[m].len());
    // The list, if any, is still the graph's.
    if m == n && b.place_of() is Record {
        lemma_place(before, labels, n, heads[n], i);
        assert(after.record_bytes(m)[0] == rb[0]);
        assert(crate::record::shape_of(after.record_bytes(m)) != crate::record::LIST);
    } else {
        lemma_list_frame(after, before, labels, heads, (n, i), b, r, m);
        lemma_list_owned(before, rb);
        assert forall|x: nat| #[trigger] in_list(before.owned(), rb, x as int) && before.owned().contains_key(x)
            implies after.owned().contains_key(x) by {
            assert(listed_at(before, m, x as int));
            if r.contains(x) {
                assert(set_at(before, heads, n, i).contains(x) || !before.owned().contains_key(x));
                if set_at(before, heads, n, i).contains(x) {
                    assert(!listed_at(before, m, x as int));
                }
            }
            if in_place(b.place_of(), x as int) {
                if !(b.place_of() is Record) {
                    let (at, len) = crate::bucket::span_of(b.place_of());
                    assert(after.owns(at, len));
                }
            }
        }
        lemma_list_held(after, before, rb);
    }
    assert forall|j: int| 0 <= j < hs[m].len() implies #[trigger] entry_ok(after, labels, m, hs[m], j) by {
        let bm = bucket_at(after, hs, m, j);
        Bucket::lemma_of(places(after, m)[j], hs[m][j]);
        assert(width_at(labels, hs, m, j) == width_at(labels, heads, m, j));
        if m == n && j == i {
            b.lemma_ok(after, n, width_at(labels, heads, n, i));
            b.lemma_stored(after, n);
        } else {
            assert(is_at(heads, m, j));
            assert(kept_at(after, before, labels, heads, (n, i, b.head_of()), m, j));
            assert(entry_ok(before, labels, m, heads[m], j));
            bm.lemma_stored(after, m);
        }
    }
    assert forall|j: int| 0 <= j < hs[m].len() implies
        #[trigger] bucket_at(after, hs, m, j).ok(after, m, width_at(labels, hs, m, j)) by {
        if !(m == n && j == i) {
            assert(is_at(heads, m, j));
            assert(kept_at(after, before, labels, heads, (n, i, b.head_of()), m, j));
        }
    }
    assert forall|a: int, c: int| 0 <= a < c < hs[m].len() implies #[trigger] hs[m][a].spec_key() != #[trigger] hs[m][c].spec_key() by {
        assert(heads[m][a].spec_key() != heads[m][c].spec_key());
        assert(hs[m][a].spec_key() == heads[m][a].spec_key());
        assert(hs[m][c].spec_key() == heads[m][c].spec_key());
    }
    if is_packed(rb) && !(m == n && b.place_of() is Record) {
        assert forall|j: int| 0 <= j < len_of(rb)
            implies #[trigger] hint_in(rb, list_ext(after.owned(), rb), len_of(rb), j) == crate::record::hint_of(hs[m][j].spec_key()) by {
            assert(hint_in(rb, list_ext(before.owned(), rb), len_of(rb), j) == crate::record::hint_of(heads[m][j].spec_key()));
            assert(hs[m][j].spec_key() == heads[m][j].spec_key());
        }
    }
    lemma_tidy(after, labels, m, hs[m]);
}

/// Node `n` has a bucket of `key`.
pub(super) open spec fn has_key(heads: Seq<Seq<Head>>, n: int, key: Key) -> bool {
    exists|j: int| is_at(heads, n, j) && #[trigger] heads[n][j].spec_key() == key
}

/// Which of node `n`'s buckets is of `key`.
pub(super) open spec fn key_at(heads: Seq<Seq<Head>>, n: int, key: Key) -> int {
    choose|j: int| is_at(heads, n, j) && #[trigger] heads[n][j].spec_key() == key
}

/// The bucket of `key` at node `n` holds `e`.
pub(super) open spec fn holds_at<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, key: Key, e: (u32, Seq<u8>)) -> bool {
    &&& has_key(heads, n, key)
    &&& bucket_at(store, heads, n, key_at(heads, n, key)).edges_in(store, width_at(labels, heads, n, key_at(heads, n, key))).contains(e)
}

/// A node's bucket of a key is the one of that key.
pub(super) proof fn lemma_key_at<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, j: int)
    requires
        sound(store, labels, heads),
        is_at(heads, n, j),
    ensures
        has_key(heads, n, heads[n][j].spec_key()),
        key_at(heads, n, heads[n][j].spec_key()) == j,
{
    let key = heads[n][j].spec_key();
    assert(has_key(heads, n, key));
    let k = key_at(heads, n, key);
    assert(node_ok(store, labels, heads, n));
    if k != j {
        if k < j {
            assert(heads[n][k].spec_key() != heads[n][j].spec_key());
        } else {
            assert(heads[n][j].spec_key() != heads[n][k].spec_key());
        }
    }
}

/// An edge is in the half of a direction when the bucket of its key at its end of that direction
/// holds it.
pub(super) proof fn lemma_half_has<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, key: Key, e: (u32, Seq<u8>))
    requires
        sound(store, labels, heads),
        0 <= n <= u32::MAX,
    ensures
        half(store, labels, heads, key.direction_of()).count(edge_of(n, key, e)) > 0
            <==> holds_at(store, labels, heads, n, key, e),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let d = key.direction_of();
    let f = |m: int, j: int| half_at(store, labels, heads, d, m, j);
    let lens = |m: int| heads[m].len() as int;
    let x = edge_of(n, key, e);
    assert(back(key, x) == e);
    if holds_at(store, labels, heads, n, key, e) {
        let j = key_at(heads, n, key);
        let es = bucket_at(store, heads, n, j).edges_in(store, width_at(labels, heads, n, j));
        lemma_edges_from(n, key, es, x);
        lemma_rows_has(f, lens, heads.len() as int, n, j, x);
    }
    if half(store, labels, heads, d).count(x) > 0 {
        lemma_rows_found(f, lens, heads.len() as int, x);
        let (m, j) = choose|m: int, j: int| 0 <= m < heads.len() && 0 <= j < lens(m) && #[trigger] f(m, j).count(x) > 0;
        let k = heads[m][j].spec_key();
        let es = bucket_at(store, heads, m, j).edges_in(store, width_at(labels, heads, m, j));
        assert(f(m, j).count(x) > 0);
        assert(k.direction_of() == d);
        lemma_edges_from(m, k, es, x);
        assert(edge_of(m, k, back(k, x)) == x);
        assert(m as u32 == n as u32);
        assert(m == n);
        Key::lemma_named(k, key);
        assert(k == key);
        lemma_key_at(store, labels, heads, n, j);
        assert(es.contains(e));
    }
}

/// An edge of a whole graph's half of direction `d` (`Out` or `Undirected`) is in the bucket
/// of its label in `d` at its first end, and in the one the other way at its other end.
pub(super) proof fn lemma_edge_in<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, x: Edge, d: Direction)
    requires
        whole(store, labels, heads),
        d != Direction::Incoming,
    ensures
        half(store, labels, heads, d).count(x) > 0
            <==> holds_at(store, labels, heads, x.0 as int, Key::of(x.1, d), (x.2, x.3)),
        half(store, labels, heads, d).count(x) > 0
            <==> holds_at(store, labels, heads, x.2 as int, Key::of(x.1, d.opposite_of()), (x.0, x.3)),
{
    if d == Direction::Undirected {
        let u = Key::of(x.1, d);
        Key::lemma_of(x.1, d);
        assert(edge_of(x.0 as int, u, (x.2, x.3)) == x);
        assert(edge_of(x.2 as int, u, (x.0, x.3)) == mirror(x));
        assert(half(store, labels, heads, d).count(x) == half(store, labels, heads, d).count(mirror(x)));
        lemma_half_has(store, labels, heads, x.0 as int, u, (x.2, x.3));
        lemma_half_has(store, labels, heads, x.2 as int, u, (x.0, x.3));
    } else {
        lemma_edge(store, labels, heads, x);
    }
}

/// The out-bucket of an edge's label at its source holds it if and only if the in-bucket at its
/// target does, in a sound graph whose halves hold the same edges: when it is one of its edges.
pub(super) proof fn lemma_edge<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, x: Edge)
    requires
        sound(store, labels, heads),
        half(store, labels, heads, Direction::Outgoing) == half(store, labels, heads, Direction::Incoming),
    ensures
        half(store, labels, heads, Direction::Outgoing).count(x) > 0
            <==> holds_at(store, labels, heads, x.0 as int, Key::of(x.1, Direction::Outgoing), (x.2, x.3)),
        half(store, labels, heads, Direction::Outgoing).count(x) > 0
            <==> holds_at(store, labels, heads, x.2 as int, Key::of(x.1, Direction::Incoming), (x.0, x.3)),
{
    Key::lemma_of(x.1, Direction::Outgoing);
    Key::lemma_of(x.1, Direction::Incoming);
    assert(edge_of(x.0 as int, Key::of(x.1, Direction::Outgoing), (x.2, x.3)) == x);
    assert(edge_of(x.2 as int, Key::of(x.1, Direction::Incoming), (x.0, x.3)) == x);
    lemma_half_has(store, labels, heads, x.0 as int, Key::of(x.1, Direction::Outgoing), (x.2, x.3));
    lemma_half_has(store, labels, heads, x.2 as int, Key::of(x.1, Direction::Incoming), (x.0, x.3));
}

/// `b` is the bucket where an edge from `s` to `t` of a label would be, and `other` the node to
/// look for there: the out-bucket of key `out` at `s` and `t`, or the in-bucket of key `into`
/// at `t` and `s`.
pub(super) open spec fn on_side<M: Memory>(store: &Store<M>, heads: Seq<Seq<Head>>, ends: (int, int), keys: (Key, Key), b: Bucket, other: int) -> bool {
    ||| has_key(heads, ends.0, keys.0) && b == bucket_at(store, heads, ends.0, key_at(heads, ends.0, keys.0)) && other == ends.1
    ||| has_key(heads, ends.1, keys.1) && b == bucket_at(store, heads, ends.1, key_at(heads, ends.1, keys.1)) && other == ends.0
}

/// Every half but that of direction `d` is the same after as before.
pub(super) open spec fn rest_kept<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, ha: Seq<Seq<Head>>, hb: Seq<Seq<Head>>, d: Direction) -> bool {
    forall|o: Direction| o != d ==> #[trigger] half(after, labels, ha, o) == half(before, labels, hb, o)
}

/// The other direction.
pub(super) open spec fn flip(d: Direction) -> Direction {
    match d {
        Direction::Outgoing => Direction::Incoming,
        Direction::Incoming => Direction::Outgoing,
        Direction::Undirected => Direction::Undirected,
    }
}

/// `m` with one `x` taken out and `y`, if any, put in.
pub(super) open spec fn swapped(m: Multiset<Edge>, x: Edge, y: Option<Edge>) -> Multiset<Edge> {
    match y {
        Some(y) => m.remove(x).insert(y),
        None => m.remove(x),
    }
}

/// `y` seen from the other end, if any.
pub(super) open spec fn mirror_opt(y: Option<Edge>) -> Option<Edge> {
    match y {
        Some(e) => Some(mirror(e)),
        None => None,
    }
}

/// The undirected edges with edge `x` changed to `y`, if any, from both of its ends (once for a
/// self-loop).
pub(super) open spec fn reswapped(m: Multiset<Edge>, x: Edge, y: Option<Edge>) -> Multiset<Edge> {
    if x.0 == x.2 {
        swapped(m, x, y)
    } else {
        swapped(swapped(m, x, y), mirror(x), mirror_opt(y))
    }
}

/// Changing an undirected edge at both of its ends, to one of the same ends or to none, keeps
/// the undirected edges right.
pub(super) proof fn lemma_reswapped<M: Memory>(after: &Store<M>, before: &Store<M>, m: Multiset<Edge>, x: Edge, y: Option<Edge>)
    requires
        undirected_ok(before, m),
        m.count(x) > 0,
        y matches Some(e) ==> e.0 == x.0 && e.1 == x.1 && e.2 == x.2,
        marks_kept(after, before),
        after.nodes() >= before.nodes(),
    ensures
        undirected_ok(after, reswapped(m, x, y)),
{
    lemma_undirected_kept(after, before, m);
    let now = reswapped(m, x, y);
    let mid = swapped(m, x, y);
    assert(m.count(mirror(x)) == m.count(x));
    assert forall|z: Edge| #[trigger] now.count(z) == now.count(mirror(z)) by {
        assert(mirror(mirror(z)) == z);
        assert(m.count(z) == m.count(mirror(z)));
        lemma_swapped(m, x, y, z);
        lemma_swapped(m, x, y, mirror(z));
        if x.0 != x.2 {
            lemma_swapped(mid, mirror(x), mirror_opt(y), z);
            lemma_swapped(mid, mirror(x), mirror_opt(y), mirror(z));
            assert(mid.count(mirror(x)) > 0);
        }
    }
    assert forall|z: Edge| #[trigger] now.count(z) > 0 implies z.0 < after.nodes() && z.2 < after.nodes()
        && !gone(after, z.0 as int) && !gone(after, z.2 as int) by {
        lemma_swapped(m, x, y, z);
        if x.0 != x.2 {
            lemma_swapped(mid, mirror(x), mirror_opt(y), z);
        }
        assert(m.count(x) > 0);
    }
}

/// What a bucket of `key` at node `n` holds as `f`, if any.
pub(super) open spec fn edge_opt(n: int, key: Key, f: Option<(u32, Seq<u8>)>) -> Option<Edge> {
    match f {
        Some(f) => Some(edge_of(n, key, f)),
        None => None,
    }
}

/// How often `z` is in `m` with one `x` taken out and `y`, if any, put in.
proof fn lemma_swapped(m: Multiset<Edge>, x: Edge, y: Option<Edge>, z: Edge)
    ensures
        swapped(m, x, y).count(z) == (if z == x && m.count(x) > 0 { m.count(z) - 1 } else { m.count(z) as int })
            + (if y == Some(z) { 1int } else { 0 }),
{
    use vstd::multiset::{axiom_multiset_add, axiom_multiset_singleton, axiom_multiset_singleton_different, axiom_multiset_sub};
    axiom_multiset_singleton(x);
    axiom_multiset_singleton_different(x, z);
    axiom_multiset_sub(m, Multiset::singleton(x), z);
    if let Some(y) = y {
        axiom_multiset_singleton(y);
        axiom_multiset_singleton_different(y, z);
        axiom_multiset_add(m.remove(x), Multiset::singleton(y), z);
    }
}

/// An edge swapped for one between the same ends, or for none, joins ends the edges did.
pub(super) proof fn lemma_ends_swapped(m: Multiset<Edge>, x: Edge, y: Option<Edge>)
    requires
        m.count(x) > 0,
        y matches Some(y) ==> y.0 == x.0 && y.1 == x.1 && y.2 == x.2,
    ensures
        ends_from(swapped(m, x, y), m),
{
    assert forall|z: Edge| #[trigger] swapped(m, x, y).count(z) > 0
        implies exists|v: Seq<u8>| #[trigger] m.count((z.0, z.1, z.2, v)) > 0 by {
        lemma_swapped(m, x, y, z);
        if y == Some(z) {
            assert(m.count((x.0, x.1, x.2, x.3)) > 0);
        } else {
            assert(m.count((z.0, z.1, z.2, z.3)) > 0);
        }
    }
}

/// Sums that differ by a swap in one term differ by it.
proof fn lemma_add_cancel(a: Multiset<Edge>, b: Multiset<Edge>, c: Multiset<Edge>, x: Edge, y: Option<Edge>)
    requires
        c.count(x) > 0,
        b.count(x) > 0,
        a.add(c) == b.add(swapped(c, x, y)),
    ensures
        a == swapped(b, x, y),
{
    use vstd::multiset::axiom_multiset_add;
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|z: Edge| #[trigger] a.count(z) == swapped(b, x, y).count(z) by {
        axiom_multiset_add(a, c, z);
        axiom_multiset_add(b, swapped(c, x, y), z);
        axiom_multiset_add(a, c, x);
        axiom_multiset_add(b, swapped(c, x, y), x);
        assert(a.add(c).count(z) == b.add(swapped(c, x, y)).count(z));
        assert(a.add(c).count(x) == b.add(swapped(c, x, y)).count(x));
        lemma_swapped(c, x, y, z);
        lemma_swapped(c, x, y, x);
        lemma_swapped(b, x, y, z);
    }
    assert(a =~= swapped(b, x, y));
}

/// Sums that differ in no term are the same.
proof fn lemma_add_same(a: Multiset<Edge>, b: Multiset<Edge>, c: Multiset<Edge>)
    requires
        a.add(c) == b.add(c),
    ensures
        a == b,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|z: Edge| #[trigger] a.count(z) == b.count(z) by {
        vstd::multiset::axiom_multiset_add(a, c, z);
        vstd::multiset::axiom_multiset_add(b, c, z);
        assert(a.add(c).count(z) == b.add(c).count(z));
    }
    assert(a =~= b);
}

/// An edit of node `n`'s bucket `i` that took one `e` out of its edges and put `f`, if any, in
/// keeps the graph sound and changes the half of its direction by as much, the other not.
pub(super) proof fn lemma_edit_edges<M: Memory>(
    after: &Store<M>,
    before: &Store<M>,
    labels: &Labels,
    heads: Seq<Seq<Head>>,
    at: (int, int),
    b: Bucket,
    e: (u32, Seq<u8>),
    f: Option<(u32, Seq<u8>)>,
)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.edited_from(after, before, at.0, bucket_at(before, heads, at.0, at.1), width_at(labels, heads, at.0, at.1)),
        bucket_at(before, heads, at.0, at.1).edges_in(before, width_at(labels, heads, at.0, at.1)).to_multiset().count(e) > 0,
        b.edges_in(after, width_at(labels, heads, at.0, at.1)).to_multiset() == match f {
            Some(f) => bucket_at(before, heads, at.0, at.1).edges_in(before, width_at(labels, heads, at.0, at.1)).to_multiset().remove(e).insert(f),
            None => bucket_at(before, heads, at.0, at.1).edges_in(before, width_at(labels, heads, at.0, at.1)).to_multiset().remove(e),
        },
    ensures
        sound(after, labels, edit(heads, at.0, at.1, b.head_of())),
        bucket_at(after, edit(heads, at.0, at.1, b.head_of()), at.0, at.1) == b,
        edit(heads, at.0, at.1, b.head_of())[at.0][at.1].spec_key() == heads[at.0][at.1].spec_key(),
        width_at(labels, edit(heads, at.0, at.1, b.head_of()), at.0, at.1) == width_at(labels, heads, at.0, at.1),
        half(before, labels, heads, heads[at.0][at.1].spec_key().direction_of())
            .count(edge_of(at.0, heads[at.0][at.1].spec_key(), e)) > 0,
        half(after, labels, edit(heads, at.0, at.1, b.head_of()), heads[at.0][at.1].spec_key().direction_of())
            == swapped(half(before, labels, heads, heads[at.0][at.1].spec_key().direction_of()),
                edge_of(at.0, heads[at.0][at.1].spec_key(), e), edge_opt(at.0, heads[at.0][at.1].spec_key(), f)),
        rest_kept(after, before, labels, edit(heads, at.0, at.1, b.head_of()), heads, heads[at.0][at.1].spec_key().direction_of()),
        marks_kept(after, before),
{
    let (n, i) = (at.0, at.1);
    let hs = edit(heads, n, i, b.head_of());
    let key = heads[n][i].spec_key();
    let d = key.direction_of();
    let w = width_at(labels, heads, n, i);
    lemma_edit(after, before, labels, heads, n, i, b);
    let old_es = bucket_at(before, heads, n, i).edges_in(before, w);
    let new_es = b.edges_in(after, w);
    lemma_edges_swap(n, key, new_es, old_es, e, f);
    assert(half_at(before, labels, heads, d, n, i) == edges_from(n, key, old_es));
    assert(half_at(after, labels, hs, d, n, i) == edges_from(n, key, new_es));
    assert(half_at(after, labels, hs, d, n, i)
        == swapped(half_at(before, labels, heads, d, n, i), edge_of(n, key, e), edge_opt(n, key, f)));
    assert(half(after, labels, hs, d).add(half_at(before, labels, heads, d, n, i))
        == half(before, labels, heads, d).add(half_at(after, labels, hs, d, n, i)));
    lemma_rows_has(|m: int, j: int| half_at(before, labels, heads, d, m, j), |m: int| heads[m].len() as int,
        heads.len() as int, n, i, edge_of(n, key, e));
    lemma_add_cancel(half(after, labels, hs, d), half(before, labels, heads, d), half_at(before, labels, heads, d, n, i),
        edge_of(n, key, e), edge_opt(n, key, f));
    assert forall|o: Direction| o != d implies #[trigger] half(after, labels, hs, o) == half(before, labels, heads, o) by {
        assert(half_at(before, labels, heads, o, n, i) == Multiset::<Edge>::empty());
        assert(half_at(after, labels, hs, o, n, i) == Multiset::<Edge>::empty());
        assert(half(after, labels, hs, o).add(half_at(before, labels, heads, o, n, i))
            == half(before, labels, heads, o).add(half_at(after, labels, hs, o, n, i)));
        lemma_add_same(half(after, labels, hs, o), half(before, labels, heads, o), Multiset::empty());
    }
}

/// Node `m`'s bucket `j` has room in `after`, as `hs`'s, exactly when it had in `before`.
pub(super) open spec fn roomy_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hs: Seq<Seq<Head>>, heads: Seq<Seq<Head>>, m: int, j: int) -> bool {
    bucket_at(after, hs, m, j).roomy_in(after) == bucket_at(before, heads, m, j).roomy_in(before)
}

/// Which bucket of a node's old heads its bucket `i` is, once one was put at `p`.
pub(super) open spec fn back_from(i: int, p: int) -> int {
    if i > p { i - 1 } else { i }
}

/// Which bucket of node `at.0`'s old heads its bucket `at.1` is, once one was put at node
/// `put.0`'s place `put.1`.
pub(super) open spec fn back_from_at(at: (int, int), put: (int, int)) -> int {
    if at.0 == put.0 { back_from(at.1, put.1) } else { at.1 }
}

/// Where node `at.0`'s bucket `at.1` of `heads` is among `hs`, which put one more at node
/// `put.0`'s place `put.1` when that node has one more: those from there on moved one on.
pub(super) open spec fn moved_to(hs: Seq<Seq<Head>>, heads: Seq<Seq<Head>>, at: (int, int), put: (int, int)) -> int {
    if at.0 == put.0 && hs[at.0].len() > heads[at.0].len() && at.1 >= put.1 {
        at.1 + 1
    } else {
        at.1
    }
}

/// Node `at.0`'s bucket `at.1` of `heads`, at `before`, as bucket `i` of `hs`, at `after`, has
/// room as it had.
pub(super) open spec fn roomy_moved<M: Memory>(after: &Store<M>, before: &Store<M>, hs: Seq<Seq<Head>>, heads: Seq<Seq<Head>>, at: (int, int), i: int) -> bool {
    bucket_at(after, hs, at.0, i).roomy_in(after) == bucket_at(before, heads, at.0, at.1).roomy_in(before)
}

/// The heads `hs` after an insert of `key` at node `n` are `heads`: the same but for node `n`,
/// whose buckets keep their keys, with one more of `key` at most, and every bucket but `n`'s of
/// `key` has room as it had.
pub(super) open spec fn stays<M: Memory>(after: &Store<M>, before: &Store<M>, hs: Seq<Seq<Head>>, heads: Seq<Seq<Head>>, n: int, key: Key) -> bool {
    exists|p: int| #[trigger] stays_at(after, before, hs, heads, n, key, p)
}

/// [`stays`], with the bucket of `key`, if one was put, at node `n`'s place `p`.
pub(super) open spec fn stays_at<M: Memory>(after: &Store<M>, before: &Store<M>, hs: Seq<Seq<Head>>, heads: Seq<Seq<Head>>, n: int, key: Key, p: int) -> bool {
    &&& hs.len() == heads.len()
    &&& 0 <= n < heads.len()
    &&& forall|m: int| 0 <= m < heads.len() && m != n ==> #[trigger] hs[m] == heads[m]
    &&& heads[n].len() <= hs[n].len() <= heads[n].len() + 1
    &&& 0 <= p <= heads[n].len()
    &&& hs[n].len() > heads[n].len() ==> hs[n][p].spec_key() == key
    &&& forall|j: int| 0 <= j < heads[n].len()
        ==> hs[n][#[trigger] moved_to(hs, heads, (n, j), (n, p))].spec_key() == heads[n][j].spec_key()
    &&& forall|m: int, j: int| is_at(heads, m, j) && !(m == n && heads[m][j].spec_key() == key)
        ==> roomy_moved(after, before, hs, heads, (m, j), #[trigger] moved_to(hs, heads, (m, j), (n, p)))
}

/// After an insert of `keys.0` at node `n`, node `m` has a bucket of `keys.1` when it had, with
/// room as it had, the same one when `m` is another node.
pub(super) proof fn lemma_next_half<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, hs: (Seq<Seq<Head>>, Seq<Seq<Head>>), n: int, keys: (Key, Key), m: int)
    requires
        sound(before, labels, hs.1),
        sound(after, labels, hs.0),
        0 <= n < hs.1.len(),
        0 <= m < hs.1.len(),
        keys.0 != keys.1 || m != n,
        stays(after, before, hs.0, hs.1, n, keys.0),
        m != n ==> places(after, m) == places(before, m),
    ensures
        has_key(hs.0, m, keys.1) == has_key(hs.1, m, keys.1),
        has_key(hs.1, m, keys.1) ==> bucket_at(after, hs.0, m, key_at(hs.0, m, keys.1)).roomy_in(after)
            == bucket_at(before, hs.1, m, key_at(hs.1, m, keys.1)).roomy_in(before),
        has_key(hs.1, m, keys.1) && m != n ==> key_at(hs.0, m, keys.1) == key_at(hs.1, m, keys.1)
            && bucket_at(after, hs.0, m, key_at(hs.0, m, keys.1)) == bucket_at(before, hs.1, m, key_at(hs.1, m, keys.1)),
{
    let (h, h0) = (hs.0, hs.1);
    let key = keys.1;
    let p = choose|p: int| #[trigger] stays_at(after, before, h, h0, n, keys.0, p);
    if has_key(h0, m, key) {
        let j = key_at(h0, m, key);
        assert(is_at(h0, m, j) && h0[m][j].spec_key() == key);
        let i = moved_to(h, h0, (m, j), (n, p));
        if m != n {
            assert(h[m] == h0[m]);
        } else {
            assert(h[n][i].spec_key() == h0[n][j].spec_key());
        }
        assert(is_at(h, m, i) && h[m][i].spec_key() == key);
        lemma_key_at(after, labels, h, m, i);
        assert(roomy_moved(after, before, h, h0, (m, j), i));
    } else if has_key(h, m, key) {
        let i = key_at(h, m, key);
        assert(is_at(h, m, i) && h[m][i].spec_key() == key);
        if m != n {
            assert(h[m] == h0[m]);
            assert(is_at(h0, m, i));
        } else if h[n].len() > h0[n].len() && i == p {
            assert(h[n][i].spec_key() == keys.0);
        } else {
            let j = if h[n].len() > h0[n].len() && i > p { i - 1 } else { i };
            assert(moved_to(h, h0, (n, j), (n, p)) == i);
            assert(h[n][i].spec_key() == h0[n][j].spec_key());
            assert(is_at(h0, m, j));
        }
    }
}

/// An insert of `key` at node `n`, then a step that leaves the graph as it was and adds no
/// bucket, is the insert: every bucket stays, the other directions' edges are as they were and
/// so are the marks.
pub(super) proof fn lemma_put_then_kept<M: Memory>(
    stores: (&Store<M>, &Store<M>, &Store<M>),
    hs: (Seq<Seq<Head>>, Seq<Seq<Head>>, Seq<Seq<Head>>),
    labels: &Labels,
    n: int,
    key: Key,
)
    requires
        0 <= n < hs.0.len(),
        stays(stores.1, stores.0, hs.1, hs.0, n, key),
        stays(stores.2, stores.1, hs.2, hs.1, n, key),
        hs.2[n].len() == hs.1[n].len(),
        rest_kept(stores.1, stores.0, labels, hs.1, hs.0, key.direction_of()),
        forall|d: Direction| #[trigger] half(stores.2, labels, hs.2, d) == half(stores.1, labels, hs.1, d),
        marks_kept(stores.1, stores.0),
        marks_kept(stores.2, stores.1),
        stores.1.nodes() == stores.0.nodes(),
    ensures
        stays(stores.2, stores.0, hs.2, hs.0, n, key),
        rest_kept(stores.2, stores.0, labels, hs.2, hs.0, key.direction_of()),
        marks_kept(stores.2, stores.0),
        half(stores.2, labels, hs.2, key.direction_of()) == half(stores.1, labels, hs.1, key.direction_of()),
{
    lemma_stays_then(stores, hs, n, key);
    assert forall|o: Direction| o != key.direction_of()
        implies #[trigger] half(stores.2, labels, hs.2, o) == half(stores.0, labels, hs.0, o) by {
        assert(half(stores.1, labels, hs.1, o) == half(stores.0, labels, hs.0, o));
    }
    assert forall|m: int| 0 <= m < stores.0.nodes()
        implies #[trigger] mark_of(stores.2, m) == mark_of(stores.0, m) && tail_of(stores.2, m) == tail_of(stores.0, m) by {
        assert(mark_of(stores.1, m) == mark_of(stores.0, m) && tail_of(stores.1, m) == tail_of(stores.0, m));
        assert(mark_of(stores.2, m) == mark_of(stores.1, m) && tail_of(stores.2, m) == tail_of(stores.1, m));
    }
}

/// Two steps that each leave the records of the nodes other than `n` as they were do so together.
pub(super) proof fn lemma_same_then<M: Memory>(stores: (&Store<M>, &Store<M>, &Store<M>), nodes: nat, n: int)
    requires
        forall|m: int| 0 <= m < nodes && m != n ==> #[trigger] places(stores.1, m) == places(stores.0, m)
            && stores.1.record_bytes(m) == stores.0.record_bytes(m),
        forall|m: int| 0 <= m < nodes && m != n ==> #[trigger] places(stores.2, m) == places(stores.1, m)
            && stores.2.record_bytes(m) == stores.1.record_bytes(m),
    ensures
        forall|m: int| 0 <= m < nodes && m != n ==> #[trigger] places(stores.2, m) == places(stores.0, m)
            && stores.2.record_bytes(m) == stores.0.record_bytes(m),
{
    assert forall|m: int| 0 <= m < nodes && m != n implies #[trigger] places(stores.2, m) == places(stores.0, m)
        && stores.2.record_bytes(m) == stores.0.record_bytes(m) by {
        assert(places(stores.1, m) == places(stores.0, m));
    }
}

/// Two steps that each [`stays`], the second adding no bucket, [`stays`].
pub(super) proof fn lemma_stays_then<M: Memory>(
    stores: (&Store<M>, &Store<M>, &Store<M>),
    hs: (Seq<Seq<Head>>, Seq<Seq<Head>>, Seq<Seq<Head>>),
    n: int,
    key: Key,
)
    requires
        0 <= n < hs.0.len(),
        stays(stores.1, stores.0, hs.1, hs.0, n, key),
        stays(stores.2, stores.1, hs.2, hs.1, n, key),
        hs.2[n].len() == hs.1[n].len(),
    ensures
        stays(stores.2, stores.0, hs.2, hs.0, n, key),
{
    let p = choose|p: int| #[trigger] stays_at(stores.1, stores.0, hs.1, hs.0, n, key, p);
    let q = choose|q: int| #[trigger] stays_at(stores.2, stores.1, hs.2, hs.1, n, key, q);
    assert forall|m: int| 0 <= m < hs.0.len() && m != n implies #[trigger] hs.2[m] == hs.0[m] by {
        assert(hs.1[m] == hs.0[m]);
    }
    if hs.2[n].len() > hs.0[n].len() {
        assert(moved_to(hs.2, hs.1, (n, p), (n, q)) == p);
    }
    assert forall|j: int| 0 <= j < hs.0[n].len()
        implies hs.2[n][#[trigger] moved_to(hs.2, hs.0, (n, j), (n, p))].spec_key() == hs.0[n][j].spec_key() by {
        let i = moved_to(hs.1, hs.0, (n, j), (n, p));
        assert(hs.1[n][i].spec_key() == hs.0[n][j].spec_key());
        assert(moved_to(hs.2, hs.1, (n, i), (n, q)) == i);
        assert(hs.2[n][i].spec_key() == hs.1[n][i].spec_key());
    }
    assert forall|m: int, j: int| is_at(hs.0, m, j) && !(m == n && hs.0[m][j].spec_key() == key)
        implies roomy_moved(stores.2, stores.0, hs.2, hs.0, (m, j), #[trigger] moved_to(hs.2, hs.0, (m, j), (n, p))) by {
        let i = moved_to(hs.1, hs.0, (m, j), (n, p));
        assert(roomy_moved(stores.1, stores.0, hs.1, hs.0, (m, j), i));
        if m != n {
            assert(hs.1[m] == hs.0[m]);
        } else {
            assert(hs.1[n][i].spec_key() == hs.0[n][j].spec_key());
        }
        assert(is_at(hs.1, m, i));
        assert(moved_to(hs.2, hs.1, (m, i), (n, q)) == i);
        assert(roomy_moved(stores.2, stores.1, hs.2, hs.1, (m, i), i));
    }
    assert(stays_at(stores.2, stores.0, hs.2, hs.0, n, key, p));
}

/// What regrowing node `n`'s bucket `i` keeps, as [`stays`] says.
proof fn lemma_took_stays<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.regrew(after, before, at.0, bucket_at(before, heads, at.0, at.1), width_at(labels, heads, at.0, at.1)),
        forall|m: int, j: int| is_at(heads, m, j) && !(m == at.0 && j == at.1) ==> {
            &&& #[trigger] bucket_at(after, edit(heads, at.0, at.1, b.head_of()), m, j) == bucket_at(before, heads, m, j)
            &&& edit(heads, at.0, at.1, b.head_of())[m][j] == heads[m][j]
            &&& bucket_at(before, heads, m, j).roomy_in(after) == bucket_at(before, heads, m, j).roomy_in(before)
            &&& spots_kept(after, before, bucket_at(before, heads, m, j), width_at(labels, heads, m, j))
        },
        edit(heads, at.0, at.1, b.head_of())[at.0][at.1].spec_key() == heads[at.0][at.1].spec_key(),
    ensures
        stays(after, before, edit(heads, at.0, at.1, b.head_of()), heads, at.0, heads[at.0][at.1].spec_key()),
{
    let (n, i) = (at.0, at.1);
    let hs = edit(heads, n, i, b.head_of());
    let p = heads[n].len() as int;
    assert forall|j: int| 0 <= j < heads[n].len()
        implies hs[n][#[trigger] moved_to(hs, heads, (n, j), (n, p))].spec_key() == heads[n][j].spec_key() by {
        if j != i {
            assert(is_at(heads, n, j));
        }
    }
    assert forall|m: int, j: int| is_at(heads, m, j) && !(m == n && heads[m][j].spec_key() == heads[n][i].spec_key())
        implies roomy_moved(after, before, hs, heads, (m, j), #[trigger] moved_to(hs, heads, (m, j), (n, p))) by {
        assert(!(m == n && j == i));
    }
    assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] hs[m] == heads[m] by {}
    assert(stays_at(after, before, hs, heads, n, heads[n][i].spec_key(), p));
}

/// Putting `more` into what a bucket holds puts their edges into the bucket's edges.
pub(super) proof fn lemma_edges_add(n: int, key: Key, a: Seq<(u32, Seq<u8>)>, b: Seq<(u32, Seq<u8>)>, more: Seq<(u32, Seq<u8>)>)
    requires
        a.to_multiset() == b.to_multiset().add(more.to_multiset()),
    ensures
        edges_from(n, key, a) == edges_from(n, key, b).add(edges_from(n, key, more)),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|x: Edge| edges_from(n, key, a).count(x) == edges_from(n, key, b).add(edges_from(n, key, more)).count(x) by {
        lemma_edges_from(n, key, a, x);
        lemma_edges_from(n, key, b, x);
        lemma_edges_from(n, key, more, x);
    }
    assert(edges_from(n, key, a) =~= edges_from(n, key, b).add(edges_from(n, key, more)));
}

/// Sums that differ by `d` put into one term differ by it.
proof fn lemma_add_add(a: Multiset<Edge>, b: Multiset<Edge>, c: Multiset<Edge>, d: Multiset<Edge>)
    requires
        a.add(c) == b.add(c.add(d)),
    ensures
        a == b.add(d),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|z: Edge| #[trigger] a.count(z) == b.add(d).count(z) by {
        vstd::multiset::axiom_multiset_add(a, c, z);
        vstd::multiset::axiom_multiset_add(b, c.add(d), z);
        vstd::multiset::axiom_multiset_add(c, d, z);
        vstd::multiset::axiom_multiset_add(b, d, z);
        assert(a.add(c).count(z) == b.add(c.add(d)).count(z));
    }
    assert(a =~= b.add(d));
}

/// Changing node `n`'s head `i` to one of the same key keeps the heads labeled and their keys.
pub(super) proof fn lemma_edit_keys(labels: &Labels, heads: Seq<Seq<Head>>, n: int, i: int, h: Head)
    requires
        labeled(labels, heads),
        is_at(heads, n, i),
        h.spec_key() == heads[n][i].spec_key(),
    ensures
        labeled(labels, edit(heads, n, i, h)),
        forall|m: int, k: Key| #[trigger] has_key(edit(heads, n, i, h), m, k) ==> has_key(heads, m, k),
{
    let hs = edit(heads, n, i, h);
    assert forall|m: int, j: int| is_at(hs, m, j) implies #[trigger] labels.used(hs[m][j].spec_key().label_of()) by {
        assert(is_at(heads, m, j));
        assert(hs[m][j].spec_key() == heads[m][j].spec_key());
    }
    assert forall|m: int, k: Key| #[trigger] has_key(hs, m, k) implies has_key(heads, m, k) by {
        let j = choose|j: int| is_at(hs, m, j) && #[trigger] hs[m][j].spec_key() == k;
        assert(is_at(heads, m, j) && heads[m][j].spec_key() == k);
    }
}

/// What regrowing node `n`'s bucket `i` into `b` keeps: the graph sound, `b` there with its key,
/// the other buckets as they were, the records and the other nodes' places and marks.
pub(super) open spec fn regrown_at<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket) -> bool {
    &&& sound(after, labels, edit(heads, at.0, at.1, b.head_of()))
    &&& bucket_at(after, edit(heads, at.0, at.1, b.head_of()), at.0, at.1) == b
    &&& edit(heads, at.0, at.1, b.head_of())[at.0][at.1].spec_key() == heads[at.0][at.1].spec_key()
    &&& forall|m: int, j: int| is_at(heads, m, j) && !(m == at.0 && j == at.1) ==> {
        &&& #[trigger] bucket_at(after, edit(heads, at.0, at.1, b.head_of()), m, j) == bucket_at(before, heads, m, j)
        &&& edit(heads, at.0, at.1, b.head_of())[m][j] == heads[m][j]
        &&& bucket_at(before, heads, m, j).roomy_in(after) == bucket_at(before, heads, m, j).roomy_in(before)
        &&& spots_kept(after, before, bucket_at(before, heads, m, j), width_at(labels, heads, m, j))
    }
    &&& forall|m: int| 0 <= m < heads.len() && m != at.0 ==> #[trigger] places(after, m) == places(before, m)
        && after.record_bytes(m) == before.record_bytes(m)
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& forall|m: int| #[trigger] after.spec_record_at(m) == before.spec_record_at(m)
    &&& rest_kept(after, before, labels, edit(heads, at.0, at.1, b.head_of()), heads, heads[at.0][at.1].spec_key().direction_of())
    &&& stays(after, before, edit(heads, at.0, at.1, b.head_of()), heads, at.0, heads[at.0][at.1].spec_key())
    &&& marks_kept(after, before)
    &&& room_of(after.record_bytes(at.0)) == room_of(before.record_bytes(at.0))
}

/// Inserting `e` into node `n`'s bucket `i` keeps the graph sound and puts its edge into the
/// half of the bucket's direction, the other half kept.
pub(super) proof fn lemma_took<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket, e: (u32, Seq<u8>))
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.took(after, before, at.0, bucket_at(before, heads, at.0, at.1), width_at(labels, heads, at.0, at.1), e),
    ensures
        regrown_at(after, before, labels, heads, at, b),
        half(after, labels, edit(heads, at.0, at.1, b.head_of()), heads[at.0][at.1].spec_key().direction_of())
            == half(before, labels, heads, heads[at.0][at.1].spec_key().direction_of())
                .insert(edge_of(at.0, heads[at.0][at.1].spec_key(), e)),
{
    let was = bucket_at(before, heads, at.0, at.1);
    let w = width_at(labels, heads, at.0, at.1);
    b.lemma_took_parts(after, before, at.0, was, w, e);
    let key = heads[at.0][at.1].spec_key();
    assert(seq![e].drop_last() =~= Seq::<(u32, Seq<u8>)>::empty());
    assert(seq![e].to_multiset() =~= Multiset::empty().insert(e)) by {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(Seq::<(u32, Seq<u8>)>::empty().to_multiset() =~= Multiset::empty());
    }
    assert(b.edges_in(after, w).to_multiset() =~= was.edges_in(before, w).to_multiset().add(seq![e].to_multiset()));
    assert(edges_from(at.0, key, Seq::empty()) == Multiset::<Edge>::empty());
    assert(seq![e].last() == e);
    assert(edges_from(at.0, key, seq![e]) == Multiset::<Edge>::empty().insert(edge_of(at.0, key, e)));
    assert(half(before, labels, heads, key.direction_of()).add(edges_from(at.0, key, seq![e]))
        =~= half(before, labels, heads, key.direction_of()).insert(edge_of(at.0, key, e))) by {
        broadcast use vstd::multiset::group_multiset_axioms;
    }
    lemma_grown_by(after, before, labels, heads, at, b, seq![e]);
}

/// A bucket regrown where it was keeps every head's label used and the half of the other
/// direction.
pub(super) proof fn lemma_regrown_kept<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket)
    requires
        regrown_at(after, before, labels, heads, at, b),
        is_at(heads, at.0, at.1),
        labeled(labels, heads),
    ensures
        labeled(labels, edit(heads, at.0, at.1, b.head_of())),
        forall|o: Direction| o != heads[at.0][at.1].spec_key().direction_of()
            ==> #[trigger] half(after, labels, edit(heads, at.0, at.1, b.head_of()), o) == half(before, labels, heads, o),
{
    let hs = edit(heads, at.0, at.1, b.head_of());
    assert forall|m: int, j: int| is_at(hs, m, j) implies #[trigger] labels.used(hs[m][j].spec_key().label_of()) by {
        assert(is_at(heads, m, j));
        assert(hs[m][j].spec_key() == heads[m][j].spec_key());
    }
}

/// Filling node `n`'s bucket `i` with `run` keeps the graph sound and puts their edges into the
/// half of the bucket's direction, the other half kept.
pub(super) proof fn lemma_took_all<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket, run: Seq<(u32, Seq<u8>)>)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.took_all(after, before, at.0, bucket_at(before, heads, at.0, at.1), width_at(labels, heads, at.0, at.1), run),
    ensures
        regrown_at(after, before, labels, heads, at, b),
        half(after, labels, edit(heads, at.0, at.1, b.head_of()), heads[at.0][at.1].spec_key().direction_of())
            == half(before, labels, heads, heads[at.0][at.1].spec_key().direction_of())
                .add(edges_from(at.0, heads[at.0][at.1].spec_key(), run)),
        forall|o: Direction| o != heads[at.0][at.1].spec_key().direction_of()
            ==> #[trigger] half(after, labels, edit(heads, at.0, at.1, b.head_of()), o) == half(before, labels, heads, o),
{
    let was = bucket_at(before, heads, at.0, at.1);
    let w = width_at(labels, heads, at.0, at.1);
    b.lemma_took_all_parts(after, before, at.0, was, w, run);
    lemma_grown_by(after, before, labels, heads, at, b, run);
}

/// Editing node `at.0`'s bucket `at.1` to `b`, which holds what it did but for `gone`, takes
/// their edges out of its half and keeps the others.
pub(super) proof fn lemma_cut_edges<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket, gone: Seq<(u32, Seq<u8>)>)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.edited_from(after, before, at.0, bucket_at(before, heads, at.0, at.1), width_at(labels, heads, at.0, at.1)),
        b.edges_in(after, width_at(labels, heads, at.0, at.1)).to_multiset().add(gone.to_multiset())
            == bucket_at(before, heads, at.0, at.1).edges_in(before, width_at(labels, heads, at.0, at.1)).to_multiset(),
    ensures
        sound(after, labels, edit(heads, at.0, at.1, b.head_of())),
        half(after, labels, edit(heads, at.0, at.1, b.head_of()), heads[at.0][at.1].spec_key().direction_of())
            .add(edges_from(at.0, heads[at.0][at.1].spec_key(), gone))
            == half(before, labels, heads, heads[at.0][at.1].spec_key().direction_of()),
        rest_kept(after, before, labels, edit(heads, at.0, at.1, b.head_of()), heads, heads[at.0][at.1].spec_key().direction_of()),
        marks_kept(after, before),
{
    let (n, i) = (at.0, at.1);
    let hs = edit(heads, n, i, b.head_of());
    let key = heads[n][i].spec_key();
    let d = key.direction_of();
    let w = width_at(labels, heads, n, i);
    lemma_edit(after, before, labels, heads, n, i, b);
    let (old_es, new_es) = (bucket_at(before, heads, n, i).edges_in(before, w), b.edges_in(after, w));
    lemma_edges_add(n, key, old_es, new_es, gone);
    assert(half_at(before, labels, heads, d, n, i) == edges_from(n, key, old_es));
    assert(half_at(after, labels, hs, d, n, i) == edges_from(n, key, new_es));
    assert(half(after, labels, hs, d).add(half_at(before, labels, heads, d, n, i))
        == half(before, labels, heads, d).add(half_at(after, labels, hs, d, n, i)));
    lemma_add_add(half(before, labels, heads, d), half(after, labels, hs, d), edges_from(n, key, new_es),
        edges_from(n, key, gone));
    assert forall|o: Direction| o != d implies #[trigger] half(after, labels, hs, o) == half(before, labels, heads, o) by {
        assert(half_at(before, labels, heads, o, n, i) == Multiset::<Edge>::empty());
        assert(half_at(after, labels, hs, o, n, i) == Multiset::<Edge>::empty());
        assert(half(after, labels, hs, o).add(half_at(before, labels, heads, o, n, i))
            == half(before, labels, heads, o).add(half_at(after, labels, hs, o, n, i)));
        lemma_add_same(half(after, labels, hs, o), half(before, labels, heads, o), Multiset::empty());
    }
}

/// Regrowing node `n`'s bucket `i` by `more` keeps the graph sound and puts their edges into
/// the half of the bucket's direction, the other half kept.
#[verifier::spinoff_prover]
proof fn lemma_grown_by<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), b: Bucket, more: Seq<(u32, Seq<u8>)>)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        b.regrew(after, before, at.0, bucket_at(before, heads, at.0, at.1), width_at(labels, heads, at.0, at.1)),
        b.edges_in(after, width_at(labels, heads, at.0, at.1)).to_multiset()
            == bucket_at(before, heads, at.0, at.1).edges_in(before, width_at(labels, heads, at.0, at.1)).to_multiset().add(more.to_multiset()),
    ensures
        regrown_at(after, before, labels, heads, at, b),
        half(after, labels, edit(heads, at.0, at.1, b.head_of()), heads[at.0][at.1].spec_key().direction_of())
            == half(before, labels, heads, heads[at.0][at.1].spec_key().direction_of())
                .add(edges_from(at.0, heads[at.0][at.1].spec_key(), more)),
        forall|o: Direction| o != heads[at.0][at.1].spec_key().direction_of()
            ==> #[trigger] half(after, labels, edit(heads, at.0, at.1, b.head_of()), o) == half(before, labels, heads, o),
{
    let (n, i) = (at.0, at.1);
    let hs = edit(heads, n, i, b.head_of());
    let key = heads[n][i].spec_key();
    let d = key.direction_of();
    let w = width_at(labels, heads, n, i);
    let was = bucket_at(before, heads, n, i);
    Bucket::lemma_of(places(before, n)[i], heads[n][i]);
    b.lemma_regrown_parts(after, before, n, was, w);
    let r = was.set_in(before) + b.set_in(after);
    assert(node_ok(before, labels, heads, n));
    lemma_place(before, labels, n, heads[n], i);
    if places(before, n)[i] is Record {
        assert(after.record_bytes(n)[0] == before.record_bytes(n)[0]);
    }
    lemma_marks_changed(after, before, labels, heads, (n, i), b, r);
    assert forall|x: nat| #[trigger] r.contains(x) implies set_at(before, heads, n, i).contains(x) || !before.owned().contains_key(x) by {
        if b.set_in(after).contains(x) {
            assert(was.set_in(before).contains(x) || !before.owned().contains_key(x));
        }
    }
    lemma_grow(after, before, labels, heads, (n, i), b, r);
    lemma_took_stays(after, before, labels, heads, at, b);
    let old_es = was.edges_in(before, w);
    let new_es = b.edges_in(after, w);
    lemma_edges_add(n, key, new_es, old_es, more);
    assert(half_at(before, labels, heads, d, n, i) == edges_from(n, key, old_es));
    assert(half_at(after, labels, hs, d, n, i) == edges_from(n, key, new_es));
    assert(half(after, labels, hs, d).add(half_at(before, labels, heads, d, n, i))
        == half(before, labels, heads, d).add(half_at(after, labels, hs, d, n, i)));
    lemma_add_add(half(after, labels, hs, d), half(before, labels, heads, d), half_at(before, labels, heads, d, n, i),
        edges_from(n, key, more));
    assert forall|o: Direction| o != d implies #[trigger] half(after, labels, hs, o) == half(before, labels, heads, o) by {
        assert(half_at(before, labels, heads, o, n, i) == Multiset::<Edge>::empty());
        assert(half_at(after, labels, hs, o, n, i) == Multiset::<Edge>::empty());
        assert(half(after, labels, hs, o).add(half_at(before, labels, heads, o, n, i))
            == half(before, labels, heads, o).add(half_at(after, labels, hs, o, n, i)));
        lemma_add_same(half(after, labels, hs, o), half(before, labels, heads, o), Multiset::empty());
    }
}

/// Node `m`'s record, the same in front in a store that owns what `before` did and more, names
/// the same places and list there.
proof fn lemma_kept_record<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, m: int)
    requires
        sound(before, labels, heads),
        before.owned() <= after.owned(),
        0 <= m < heads.len(),
        after.spec_record_at(m) == before.spec_record_at(m),
        same_front(after.record_bytes(m), before.record_bytes(m)),
    ensures
        places(after, m) == places(before, m),
        list_ok(after, after.record_bytes(m)),
        forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x),
        is_tree(after.record_bytes(m)) == is_tree(before.record_bytes(m)),
        is_packed(after.record_bytes(m)) == is_packed(before.record_bytes(m)),
        len_of(after.record_bytes(m)) == len_of(before.record_bytes(m)),
        is_packed(before.record_bytes(m))
            ==> list_ext(after.owned(), after.record_bytes(m)) == list_ext(before.owned(), before.record_bytes(m)),
        is_tree(after.record_bytes(m)) ==> dir_of(after.owned(), after.record_bytes(m)) == dir_of(before.owned(), before.record_bytes(m)),
{
    let ra = after.record_bytes(m);
    let rb = before.record_bytes(m);
    let at = before.spec_record_at(m) as u64;
    assert(node_ok(before, labels, heads, m));
    assert(list_ok(before, rb));
    lemma_same_front(ra, rb, at, before.owned());
    lemma_same_front(ra, rb, at, after.owned());
    lemma_widened(after, before, rb);
    assert(is_tree(ra) == is_tree(rb));
    assert(list_ext(after.owned(), ra) == list_ext(after.owned(), rb));
    assert(dir_of(after.owned(), ra) == dir_of(after.owned(), rb));
    assert(crate::store::le::window(ra, 4, 4) =~= crate::store::le::window(rb, 4, 4));
    assert(crate::record::total_of(ra) == crate::record::total_of(rb));
    assert(crate::record::used_of(ra) == crate::record::used_of(rb));
    assert(forall|j: int| 0 <= j < 8 ==> #[trigger] crate::record::record_size(ra, j) == crate::record::record_size(rb, j));
    assert(list_ok(after, rb));
    if is_tree(rb) {
        assert(list_ok(after, ra));
    } else if crate::record::shape_of(rb) == crate::record::LIST {
        assert(list_ext(after.owned(), rb) == list_ext(before.owned(), rb));
        assert(packed_ok(ra, list_ext(after.owned(), ra)));
        assert(list_ok(after, ra));
    } else {
        assert(list_ok(after, ra));
    }
    assert forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
        assert(in_list(after.owned(), ra, x) == in_list(after.owned(), rb, x));
        assert(in_list(after.owned(), rb, x) == in_list(before.owned(), rb, x));
    }
}

/// A store that keeps the graph's bytes and the node records holds the same graph.
pub(super) proof fn lemma_store_kept<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>)
    requires
        sound(before, labels, heads),
        after.wf(),
        before.owned() <= after.owned(),
        after.nodes() == before.nodes(),
        forall|i: int| 0 <= i < before.nodes() ==> #[trigger] after.spec_record_at(i) == before.spec_record_at(i),
        forall|i: int| 0 <= i < before.nodes() ==> same_front(#[trigger] after.record_bytes(i), before.record_bytes(i)),
    ensures
        sound(after, labels, heads),
        forall|d: Direction| #[trigger] half(after, labels, heads, d) == half(before, labels, heads, d),
        forall|m: int, j: int| is_at(heads, m, j) ==> #[trigger] roomy_kept(after, before, heads, heads, m, j)
            && bucket_at(after, heads, m, j) == bucket_at(before, heads, m, j),
        forall|m: int, j: int| is_at(heads, m, j) ==> #[trigger] set_at(after, heads, m, j) == set_at(before, heads, m, j),
        forall|m: int, x: int| 0 <= m < heads.len() ==> #[trigger] listed_at(after, m, x) == listed_at(before, m, x),
{
    assert forall|m: int, x: int| 0 <= m < heads.len() implies #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
        assert(after.spec_record_at(m) == before.spec_record_at(m));
        assert(same_front(after.record_bytes(m), before.record_bytes(m)));
        lemma_kept_record(after, before, labels, heads, m);
    }
    assert forall|m: int| 0 <= m < heads.len() implies #[trigger] places(after, m) == places(before, m)
        && same_front(after.record_bytes(m), before.record_bytes(m)) by {
        assert(same_front(after.record_bytes(m), before.record_bytes(m)));
        assert(after.spec_record_at(m) == before.spec_record_at(m));
        assert(node_ok(before, labels, heads, m));
        lemma_kept_record(after, before, labels, heads, m);
    }
    assert forall|m: int, j: int| is_at(heads, m, j) implies {
        &&& #[trigger] bucket_at(after, heads, m, j) == bucket_at(before, heads, m, j)
        &&& bucket_at(before, heads, m, j).ok(after, m, width_at(labels, heads, m, j))
        &&& bucket_at(before, heads, m, j).set_in(after) == bucket_at(before, heads, m, j).set_in(before)
        &&& bucket_at(before, heads, m, j).edges_in(after, width_at(labels, heads, m, j))
            == bucket_at(before, heads, m, j).edges_in(before, width_at(labels, heads, m, j))
    } by {
        let b = bucket_at(before, heads, m, j);
        assert(places(after, m) == places(before, m));
        assert(node_ok(before, labels, heads, m));
        assert(entry_ok(before, labels, m, heads[m], j));
        lemma_place(before, labels, m, heads[m], j);
        Bucket::lemma_of(places(before, m)[j], heads[m][j]);
        b.lemma_stored(before, m);
        b.lemma_ok(before, m, width_at(labels, heads, m, j));
        b.lemma_frame(after, before, m, width_at(labels, heads, m, j));
    }
    assert forall|m: int| 0 <= m < heads.len() implies #[trigger] node_ok(after, labels, heads, m) by {
        assert(node_ok(before, labels, heads, m));
        assert(places(after, m) == places(before, m));
        lemma_kept_record(after, before, labels, heads, m);
        assert forall|j: int| 0 <= j < heads[m].len() implies #[trigger] entry_ok(after, labels, m, heads[m], j) by {
            assert(entry_ok(before, labels, m, heads[m], j));
            assert(is_at(heads, m, j));
            lemma_place(before, labels, m, heads[m], j);
            let place = places(before, m)[j];
            if let Place::Record { from, slot, .. } = place {
                assert(bytes_at(after, m, places(after, m)[j]) == bytes_at(before, m, places(before, m)[j]));
            } else {
                lemma_submap(after.owned(), before.owned());
                let (at, size) = match place {
                    Place::Listed { at } => (at as nat, FULL as nat),
                    Place::Packed { at, size, .. } => (at as nat, size as nat),
                    _ => (0nat, 0nat),
                };
                assert forall|i: int| 0 <= i < size implies #[trigger] bytes_of(after.owned(), at, size)[i]
                    == bytes_of(before.owned(), at, size)[i] by {
                    assert(in_place(place, at + i));
                }
                assert(bytes_of(after.owned(), at, size) =~= bytes_of(before.owned(), at, size));
                assert(bytes_at(after, m, places(after, m)[j]) == bytes_at(before, m, places(before, m)[j]));
            }
        }
        assert forall|j: int| 0 <= j < heads[m].len()
            implies #[trigger] bucket_at(after, heads, m, j).ok(after, m, width_at(labels, heads, m, j)) by {
            assert(is_at(heads, m, j));
        }
        let (ra, rb) = (after.record_bytes(m), before.record_bytes(m));
        assert(list_ok(before, rb));
        assert(is_tree(ra) == is_tree(rb));
        assert(crate::record::shape_of(ra) == crate::record::shape_of(rb));
        assert(list_ok(after, ra));
        if is_packed(rb) {
            lemma_same_front(ra, rb, before.spec_record_at(m) as u64, after.owned());
            assert(list_ext(after.owned(), ra) == list_ext(before.owned(), rb));
            assert forall|j: int| 0 <= j < len_of(ra)
                implies #[trigger] hint_in(ra, list_ext(after.owned(), ra), len_of(ra), j) == crate::record::hint_of(heads[m][j].spec_key()) by {
                assert(hint_in(rb, list_ext(before.owned(), rb), len_of(rb), j) == crate::record::hint_of(heads[m][j].spec_key()));
            }
        }
        lemma_tidy(after, labels, m, heads[m]);
    }
    assert forall|m: int, x: int| 0 <= m < heads.len() implies #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
        assert(node_ok(before, labels, heads, m));
        lemma_kept_record(after, before, labels, heads, m);
    }
    assert forall|m: int, j: int| is_at(heads, m, j) implies #[trigger] set_at(after, heads, m, j) == set_at(before, heads, m, j) by {}
    assert forall|m: int, j: int| is_at(heads, m, j) implies #[trigger] roomy_kept(after, before, heads, heads, m, j)
        && bucket_at(after, heads, m, j) == bucket_at(before, heads, m, j) by {
        let b = bucket_at(before, heads, m, j);
        assert(bucket_at(after, heads, m, j) == b);
        assert(node_ok(before, labels, heads, m));
        assert(entry_ok(before, labels, m, heads[m], j));
        lemma_place(before, labels, m, heads[m], j);
        Bucket::lemma_of(places(before, m)[j], heads[m][j]);
        b.lemma_stored(before, m);
        assert(b.ok(before, m, width_at(labels, heads, m, j)));
        b.lemma_ok(before, m, width_at(labels, heads, m, j));
        b.lemma_frame(after, before, m, width_at(labels, heads, m, j));
    }
    assert(apart(after, heads));
    assert forall|d: Direction| #[trigger] half(after, labels, heads, d) == half(before, labels, heads, d) by {
        let f = |m: int, j: int| half_at(before, labels, heads, d, m, j);
        let g = |m: int, j: int| half_at(after, labels, heads, d, m, j);
        let lens = |m: int| heads[m].len() as int;
        assert forall|m: int, j: int| 0 <= m < heads.len() && 0 <= j < lens(m) implies #[trigger] f(m, j) == g(m, j) by {
            assert(is_at(heads, m, j));
        }
        lemma_rows_same(f, g, lens, heads.len() as int);
    }
    assert(half(after, labels, heads, Direction::Outgoing) == half(before, labels, heads, Direction::Outgoing));
    assert(half(after, labels, heads, Direction::Incoming) == half(before, labels, heads, Direction::Incoming));
}

/// After a label is marked used, the buckets are as they were and their labels still used.
pub(super) proof fn lemma_label_used<M: Memory>(store: &Store<M>, after: &Labels, before: &Labels, heads: Seq<Seq<Head>>, label: Label)
    requires
        sound(store, before, heads),
        labeled(before, heads),
        forall|l: Label| #[trigger] after.width_of(l) == before.width_of(l),
        forall|l: Label| l != label ==> #[trigger] after.used(l) == before.used(l),
        after.used(label),
    ensures
        sound(store, after, heads),
        forall|d: Direction| #[trigger] half(store, after, heads, d) == half(store, before, heads, d),
        forall|n: int, i: int| is_at(heads, n, i) ==> #[trigger] after.used(heads[n][i].spec_key().label_of()),
{
    assert forall|m: int, j: int| is_at(heads, m, j)
        implies #[trigger] width_at(after, heads, m, j) == width_at(before, heads, m, j) by {}
    lemma_labels_kept(store, after, before, heads);
    assert forall|n: int, i: int| is_at(heads, n, i) implies #[trigger] after.used(heads[n][i].spec_key().label_of()) by {
        assert(before.used(heads[n][i].spec_key().label_of()));
    }
}

/// A label table that gives every label the width it did holds the same graph.
pub(super) proof fn lemma_labels_kept<M: Memory>(store: &Store<M>, after: &Labels, before: &Labels, heads: Seq<Seq<Head>>)
    requires
        sound(store, before, heads),
        forall|m: int, j: int| is_at(heads, m, j) ==> #[trigger] width_at(after, heads, m, j) == width_at(before, heads, m, j),
    ensures
        sound(store, after, heads),
        forall|d: Direction| #[trigger] half(store, after, heads, d) == half(store, before, heads, d),
{
    assert forall|m: int, j: int| is_at(heads, m, j) implies #[trigger] width_for(after, heads[m][j]) == width_for(before, heads[m][j]) by {
        assert(width_at(after, heads, m, j) == width_at(before, heads, m, j));
    }
    assert forall|m: int| 0 <= m < heads.len() implies #[trigger] node_ok(store, after, heads, m) by {
        assert(node_ok(store, before, heads, m));
        assert forall|j: int| 0 <= j < heads[m].len() implies #[trigger] entry_ok(store, after, m, heads[m], j) by {
            assert(entry_ok(store, before, m, heads[m], j));
            assert(is_at(heads, m, j));
        }
        assert forall|j: int| 0 <= j < heads[m].len()
            implies #[trigger] bucket_at(store, heads, m, j).ok(store, m, width_at(after, heads, m, j)) by {
            assert(is_at(heads, m, j));
            assert(bucket_at(store, heads, m, j).ok(store, m, width_at(before, heads, m, j)));
        }
        lemma_tidy(store, after, m, heads[m]);
    }
    assert forall|d: Direction| #[trigger] half(store, after, heads, d) == half(store, before, heads, d) by {
        let f = |m: int, j: int| half_at(store, before, heads, d, m, j);
        let g = |m: int, j: int| half_at(store, after, heads, d, m, j);
        let lens = |m: int| heads[m].len() as int;
        assert forall|m: int, j: int| 0 <= m < heads.len() && 0 <= j < lens(m) implies #[trigger] f(m, j) == g(m, j) by {
            assert(is_at(heads, m, j));
        }
        lemma_rows_same(f, g, lens, heads.len() as int);
    }
    assert(half(store, after, heads, Direction::Outgoing) == half(store, before, heads, Direction::Outgoing));
    assert(half(store, after, heads, Direction::Incoming) == half(store, before, heads, Direction::Incoming));
}

/// A whole graph stays whole, with the same edges, over a store with only its label area written
/// and pages held aside taken, and a label table giving every label the width and use it gave.
pub(super) proof fn lemma_relabeled<M: Memory>(after: (&Store<M>, &Labels), before: (&Store<M>, &Labels), heads: Seq<Seq<Head>>)
    requires
        whole(before.0, before.1, heads),
        area_grown(after.0, before.0),
        after.1.wf(),
        forall|l: Label| #[trigger] after.1.width_of(l) == before.1.width_of(l),
        forall|l: Label| #[trigger] after.1.used(l) == before.1.used(l),
    ensures
        whole(after.0, after.1, heads),
        marks_kept(after.0, before.0),
        forall|d: Direction| #[trigger] half(after.0, after.1, heads, d) == half(before.0, before.1, heads, d),
{
    let (store, labels) = (after.0, after.1);
    assert forall|i: int| 0 <= i < before.0.nodes() implies same_front(#[trigger] store.record_bytes(i), before.0.record_bytes(i)) by {
        assert(store.record_bytes(i) == before.0.record_bytes(i));
    }
    lemma_store_kept(store, before.0, before.1, heads);
    assert forall|m: int, j: int| is_at(heads, m, j)
        implies #[trigger] width_at(labels, heads, m, j) == width_at(before.1, heads, m, j) by {}
    lemma_labels_kept(store, labels, before.1, heads);
    assert forall|n: int, i: int| is_at(heads, n, i) implies #[trigger] labels.used(heads[n][i].spec_key().label_of()) by {
        assert(before.1.used(heads[n][i].spec_key().label_of()));
    }
    assert forall|m: int| 0 <= m < before.0.nodes() implies #[trigger] mark_of(store, m) == mark_of(before.0, m) && tail_of(store, m) == tail_of(before.0, m) by {}
    lemma_alive_same((store, labels, heads), (before.0, before.1, heads));
}

/// A store whose nodes and records are as they were holds the same graph, labels and index.
pub(super) proof fn lemma_store_unchanged<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, spills: Map<int, Span>, postings: &Postings)
    requires
        whole(before, labels, heads),
        labels_rise(before, spills),
        after.wf(),
        after.id() == before.id(),
        after.owned() == before.owned(),
        after.nodes() == before.nodes(),
        forall|i: int| 0 <= i < before.nodes() ==> #[trigger] after.spec_record_at(i) == before.spec_record_at(i),
        forall|i: int| 0 <= i < before.nodes() ==> #[trigger] after.record_bytes(i) == before.record_bytes(i),
    ensures
        sound(after, labels, heads),
        forall|d: Direction| #[trigger] half(after, labels, heads, d) == half(before, labels, heads, d),
        alive(after, half(after, labels, heads, Direction::Outgoing)),
        undirected_ok(after, half(after, labels, heads, Direction::Undirected)),
        labels_rise(after, spills),
        indexed(before, spills, postings) ==> indexed(after, spills, postings),
{
    assert forall|i: int| 0 <= i < before.nodes() implies same_front(#[trigger] after.record_bytes(i), before.record_bytes(i)) by {
        assert(after.record_bytes(i) == before.record_bytes(i));
    }
    lemma_store_kept(after, before, labels, heads);
    assert forall|n: int| 0 <= n < before.nodes() implies #[trigger] mark_of(after, n) == mark_of(before, n)
        && tail_of(after, n) == tail_of(before, n) by {
        assert(after.record_bytes(n) == before.record_bytes(n));
    }
    lemma_alive_same((after, labels, heads), (before, labels, heads));
    lemma_rise_same(after, before, spills, postings);
}

/// A store with a node more, whose record names no heads, and the rest kept, holds the graph
/// with that node, without edges.
pub(super) proof fn lemma_node_added<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>)
    requires
        sound(before, labels, heads),
        after.wf(),
        after.owned() == before.owned(),
        after.nodes() == before.nodes() + 1,
        after.nodes() <= u32::MAX + 1,
        forall|i: int| 0 <= i < before.nodes() ==> #[trigger] after.spec_record_at(i) == before.spec_record_at(i),
        forall|i: int| 0 <= i < before.nodes() ==> #[trigger] after.record_bytes(i) == before.record_bytes(i),
        after.record_bytes(before.nodes() as int).len() == NODE_RECORD,
        crate::record::shape_of(after.record_bytes(before.nodes() as int)) == 0,
    ensures
        sound(after, labels, heads.push(Seq::empty())),
        forall|d: Direction| #[trigger] half(after, labels, heads.push(Seq::empty()), d) == half(before, labels, heads, d),
{
    lemma_nodes_added(after, before, labels, heads, 1);
    assert(grown(heads, 1) =~= heads.push(Seq::<Head>::empty()));
}

/// `heads` with `n` nodes more, which have none.
pub(super) open spec fn grown(heads: Seq<Seq<Head>>, n: nat) -> Seq<Seq<Head>> {
    heads + Seq::new(n, |_i: int| Seq::<Head>::empty())
}

/// Rows past `k` of no terms add nothing.
proof fn lemma_rows_empty(f: spec_fn(int, int) -> Multiset<Edge>, lens: spec_fn(int) -> int, k: int, t: int)
    requires
        k <= t,
        forall|m: int| k <= m < t ==> #[trigger] lens(m) == 0,
    ensures
        rows(f, lens, t) == rows(f, lens, k),
    decreases t - k,
{
    if k < t {
        lemma_rows_empty(f, lens, k, t - 1);
        assert(lens(t - 1) == 0);
        assert(row(f, t - 1, 0) == Multiset::<Edge>::empty());
        assert(rows(f, lens, t - 1).add(Multiset::empty()) =~= rows(f, lens, t - 1));
    }
}

/// A store with `n` nodes more, whose records name no heads, and the rest kept, holds the graph
/// with those nodes, without edges.
pub(super) proof fn lemma_nodes_added<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: nat)
    requires
        sound(before, labels, heads),
        after.wf(),
        after.owned() == before.owned(),
        after.nodes() == before.nodes() + n,
        after.nodes() <= u32::MAX + 1,
        forall|i: int| 0 <= i < before.nodes() ==> #[trigger] after.spec_record_at(i) == before.spec_record_at(i),
        forall|i: int| 0 <= i < before.nodes() ==> #[trigger] after.record_bytes(i) == before.record_bytes(i),
        forall|i: int| #![trigger after.record_bytes(i)] before.nodes() <= i < after.nodes() ==> after.record_bytes(i).len() == NODE_RECORD
            && crate::record::shape_of(after.record_bytes(i)) == 0,
    ensures
        sound(after, labels, grown(heads, n)),
        forall|d: Direction| #[trigger] half(after, labels, grown(heads, n), d) == half(before, labels, heads, d),
{
    let hs = grown(heads, n);
    let k = heads.len() as int;
    assert(hs.len() == k + n);
    assert forall|m: int| 0 <= m < k implies #[trigger] hs[m] == heads[m] by {}
    assert forall|m: int| k <= m < k + n implies #[trigger] hs[m] == Seq::<Head>::empty() by {}
    assert forall|m: int| 0 <= m < k implies places(after, m) == places(before, m) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
        assert(after.spec_record_at(m) == before.spec_record_at(m));
    }
    assert forall|m: int| k <= m < k + n implies #[trigger] places(after, m) =~= Seq::<Place>::empty() by {
        assert(crate::record::shape_of(after.record_bytes(m)) == 0);
    }
    assert forall|m: int, j: int| is_at(heads, m, j) implies {
        &&& #[trigger] bucket_at(after, hs, m, j) == bucket_at(before, heads, m, j)
        &&& bucket_at(before, heads, m, j).ok(after, m, width_at(labels, heads, m, j))
        &&& bucket_at(before, heads, m, j).set_in(after) == bucket_at(before, heads, m, j).set_in(before)
        &&& bucket_at(before, heads, m, j).edges_in(after, width_at(labels, heads, m, j))
            == bucket_at(before, heads, m, j).edges_in(before, width_at(labels, heads, m, j))
    } by {
        let b = bucket_at(before, heads, m, j);
        assert(hs[m] == heads[m]);
        assert(places(after, m) == places(before, m));
        assert(node_ok(before, labels, heads, m));
        assert(entry_ok(before, labels, m, heads[m], j));
        lemma_place(before, labels, m, heads[m], j);
        Bucket::lemma_of(places(before, m)[j], heads[m][j]);
        b.lemma_stored(before, m);
        b.lemma_ok(before, m, width_at(labels, heads, m, j));
        b.lemma_frame(after, before, m, width_at(labels, heads, m, j));
    }
    assert forall|m: int| 0 <= m < hs.len() implies #[trigger] node_ok(after, labels, hs, m) by {
        if m < k {
            assert(hs[m] == heads[m]);
            assert(node_ok(before, labels, heads, m));
            assert(after.record_bytes(m) == before.record_bytes(m));
            assert(places(after, m) == places(before, m));
            assert forall|j: int| 0 <= j < hs[m].len() implies #[trigger] entry_ok(after, labels, m, hs[m], j) by {
                assert(entry_ok(before, labels, m, heads[m], j));
                assert(is_at(heads, m, j));
            }
            assert forall|j: int| 0 <= j < hs[m].len()
                implies #[trigger] bucket_at(after, hs, m, j).ok(after, m, width_at(labels, hs, m, j)) by {
                assert(is_at(heads, m, j));
            }
            lemma_tidy(after, labels, m, hs[m]);
        } else {
            assert(hs[m] == Seq::<Head>::empty());
            assert(places(after, m) =~= Seq::<Place>::empty());
            lemma_tidy(after, labels, m, hs[m]);
        }
    }
    assert forall|m: int, x: int| 0 <= m < hs.len() implies #[trigger] listed_at(after, m, x)
        == (m < k && listed_at(before, m, x)) by {
        if m < k {
            assert(after.record_bytes(m) == before.record_bytes(m));
        } else {
            assert(crate::record::shape_of(after.record_bytes(m)) == 0);
        }
    }
    assert forall|m: int, j: int| is_at(hs, m, j) implies #[trigger] set_at(after, hs, m, j) == set_at(before, heads, m, j)
        && is_at(heads, m, j) by {
        if m >= k {
            assert(hs[m] == Seq::<Head>::empty());
        }
        assert(m < k);
        assert(hs[m] == heads[m]);
    }
    assert(apart(after, hs));
    assert forall|d: Direction| #[trigger] half(after, labels, hs, d) == half(before, labels, heads, d) by {
        let f = |m: int, j: int| half_at(before, labels, heads, d, m, j);
        let g = |m: int, j: int| half_at(after, labels, hs, d, m, j);
        let lens = |m: int| heads[m].len() as int;
        let lens2 = |m: int| hs[m].len() as int;
        assert forall|m: int, j: int| 0 <= m < k && 0 <= j < lens(m) implies #[trigger] f(m, j) == g(m, j) by {
            assert(is_at(heads, m, j));
            assert(hs[m] == heads[m]);
        }
        lemma_rows_same(f, g, lens, k);
        lemma_rows_lens(g, lens, lens2, k);
        assert forall|m: int| k <= m < k + n implies #[trigger] lens2(m) == 0 by {
            assert(hs[m] == Seq::<Head>::empty());
        }
        lemma_rows_empty(g, lens2, k, k + n);
    }
}

/// What node `m`'s bucket `j` of `heads`, at `before`, is as bucket `i` of `hs`, at `after`: of
/// the same key and width, right, taking the same bytes, holding the same edges, with room as it
/// had.
pub(super) open spec fn carried<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, hs: Seq<Seq<Head>>, heads: Seq<Seq<Head>>, m: int, j: int, i: int) -> bool {
    &&& hs[m][i].spec_key() == heads[m][j].spec_key()
    &&& width_at(labels, hs, m, i) == width_at(labels, heads, m, j)
    &&& bucket_at(after, hs, m, i).ok(after, m, width_at(labels, heads, m, j))
    &&& bucket_at(after, hs, m, i).stored_in(after, m)
    &&& set_at(after, hs, m, i) == set_at(before, heads, m, j)
    &&& bucket_at(after, hs, m, i).edges_in(after, width_at(labels, heads, m, j))
        == bucket_at(before, heads, m, j).edges_in(before, width_at(labels, heads, m, j))
    &&& bucket_at(after, hs, m, i).roomy_in(after) == bucket_at(before, heads, m, j).roomy_in(before)
}

/// A tidy node's place `j` is one a head sits at.
pub(super) proof fn lemma_sits<M: Memory>(store: &Store<M>, labels: &Labels, hn: Seq<Head>, n: int, j: int)
    requires
        store.wf(),
        tidy(store, labels, n, hn),
        0 <= j < hn.len(),
        n <= u32::MAX,
    ensures
        sits(store, n, places(store, n)[j]),
        Bucket::of(places(store, n)[j], hn[j]).stored_in(store, n),
        Bucket::of(places(store, n)[j], hn[j]).place_of() == places(store, n)[j],
        Bucket::of(places(store, n)[j], hn[j]).head_of() == hn[j],
{
    lemma_place(store, labels, n, hn, j);
    store.lemma_record_len(n);
    assert(entry_ok(store, labels, n, hn, j));
    let b = Bucket::of(places(store, n)[j], hn[j]);
    Bucket::lemma_of(places(store, n)[j], hn[j]);
    b.lemma_stored(store, n);
    if !(places(store, n)[j] is Record) {
        let (at, len) = crate::bucket::span_of(places(store, n)[j]);
        assert forall|a: nat| at <= a < at + len implies #[trigger] store.owned().dom().contains(a) by {
            assert(in_place(places(store, n)[j], a as int));
        }
    }
}

/// A node other than the one whose list changed, within that list or bytes the graph did not
/// own, keeps its places, its list and the list right.
proof fn lemma_list_apart<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, m: int)
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        0 <= m < heads.len(),
        m != n,
        after.spec_record_at(m) == before.spec_record_at(m),
        after.record_bytes(m) == before.record_bytes(m),
        kept_apart(after.owned(), before.owned(), before.record_bytes(n)),
    ensures
        places(after, m) == places(before, m),
        forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x),
        list_ok(after, before.record_bytes(m)),
        is_tree(before.record_bytes(m)) ==> dir_of(after.owned(), before.record_bytes(m)) == dir_of(before.owned(), before.record_bytes(m)),
        is_packed(before.record_bytes(m)) ==> forall|j: int| 0 <= j < len_of(before.record_bytes(m))
            ==> #[trigger] hint_in(before.record_bytes(m), list_ext(after.owned(), before.record_bytes(m)), len_of(before.record_bytes(m)), j)
                == hint_in(before.record_bytes(m), list_ext(before.owned(), before.record_bytes(m)), len_of(before.record_bytes(m)), j),
{
    let rb = before.record_bytes(m);
    assert(node_ok(before, labels, heads, m));
    lemma_list_owned(before, rb);
    assert forall|a: nat| #[trigger] in_list(before.owned(), rb, a as int) && before.owned().contains_key(a)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(listed_at(before, m, a as int));
        assert(!listed_at(before, n, a as int));
    }
    if is_tree(rb) {
        assert forall|a: nat| base_of(rb) <= a < base_of(rb) + PAGE
            implies #[trigger] after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
            assert(in_list(before.owned(), rb, a as int));
        }
    }
    if is_packed(rb) {
        crate::record::lemma_front_held(after.owned(), before, rb);
    }
    lemma_dir_held(after, before, m);
    lemma_list_held(after, before, rb);
}

/// A bucket of a node other than the one that made a bucket is carried as it was.
proof fn lemma_made_other<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, at: (int, int))
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        after.wf(),
        after.nodes() == before.nodes(),
        after.spec_record_at(at.0) == before.spec_record_at(at.0),
        after.record_bytes(at.0) == before.record_bytes(at.0),
        kept_apart(after.owned(), before.owned(), before.record_bytes(n)),
        is_at(heads, at.0, at.1),
        at.0 != n,
    ensures
        bucket_at(after, heads, at.0, at.1) == bucket_at(before, heads, at.0, at.1),
        carried(after, before, labels, heads, heads, at.0, at.1, at.1),
        spots_kept(after, before, bucket_at(before, heads, at.0, at.1), width_at(labels, heads, at.0, at.1)),
{
    let (m, j) = (at.0, at.1);
    let bm = bucket_at(before, heads, m, j);
    let w = width_at(labels, heads, m, j);
    let place = places(before, m)[j];
    assert(after.record_bytes(m) == before.record_bytes(m));
    lemma_list_apart(after, before, labels, heads, n, m);
    Bucket::lemma_of(place, heads[m][j]);
    assert(node_ok(before, labels, heads, m));
    assert(bm.ok(before, m, w));
    assert(entry_ok(before, labels, m, heads[m], j));
    lemma_place(before, labels, m, heads[m], j);
    bm.lemma_stored(before, m);
    bm.lemma_ok(before, m, w);
    let rb = before.record_bytes(n);
    assert forall|x: nat| #[trigger] bm.set_in(before).contains(x)
        implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
        assert(set_at(before, heads, m, j).contains(x));
        assert(!listed_at(before, n, x as int));
    }
    assert forall|x: nat| #[trigger] in_place(place, x as int)
        implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
        assert(listed_at(before, m, x as int));
        assert(!listed_at(before, n, x as int));
    }
    bm.lemma_frame(after, before, m, w);
}

/// A bucket of the node that made a bucket, moved to the place it has now, is carried as it was.
proof fn lemma_made_moved<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, later: Seq<Head>, at: (int, int))
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        0 <= at.0 < heads[n].len(),
        0 <= at.1 < later.len(),
        after.wf(),
        kept_apart(after.owned(), before.owned(), before.record_bytes(n)),
        fresh_list(after.owned(), after.record_bytes(n), before.owned(), before.record_bytes(n)),
        tidy(after, labels, n, later),
        contents(after, labels, n, later)[at.1] == contents(before, labels, n, heads[n])[at.0],
    ensures
        carried(after, before, labels, heads.update(n, later), heads, n, at.0, at.1),
{
    let (j, i) = (at.0, at.1);
    let hs = heads.update(n, later);
    let was = bucket_at(before, heads, n, j);
    let pa = places(after, n)[i];
    let nb = Bucket::of(pa, later[i]);
    later[i].lemma_held_key(heads[n][j], (pa.slot_of(), places(before, n)[j].slot_of()),
        (width_for(labels, later[i]), width_for(labels, heads[n][j])));
    let w = width_at(labels, heads, n, j);
    assert(hs[n] == later);
    assert(width_at(labels, hs, n, i) == w);
    assert(node_ok(before, labels, heads, n));
    assert(was.ok(before, n, w));
    Bucket::lemma_of(places(before, n)[j], heads[n][j]);
    was.lemma_ok(before, n, w);
    lemma_sits(after, labels, later, n, i);
    assert(entry_ok(after, labels, n, later, i));
    assert forall|x: nat| #[trigger] was.set_in(before).contains(x)
        implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] && !in_place(pa, x as int) by {
        assert(set_at(before, heads, n, j).contains(x));
        assert(!listed_at(before, n, x as int));
        lemma_place(after, labels, n, later, i);
        lemma_set_owned(before, labels, heads, n, j);
        assert(before.owned().contains_key(x));
        if in_place(pa, x as int) {
            assert(in_list(after.owned(), after.record_bytes(n), x as int));
            assert(in_list(before.owned(), before.record_bytes(n), x as int) || !before.owned().contains_key(x));
            assert(false);
        }
    }
    after.lemma_record_len(n);
    nb.lemma_moved(after, before, n, was, w);
}

/// The bucket a node made, inline, is right, holds its head's edges, takes no bytes and has room.
proof fn lemma_made_new<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, b: Bucket, put: (Seq<Head>, int))
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        after.wf(),
        after.nodes() == before.nodes(),
        tidy(after, labels, n, put.0),
        0 <= put.1 < put.0.len(),
        put.0[put.1] == b.head_of(),
        places(after, n)[put.1] == b.place_of(),
        width_for(labels, b.head_of()).size() <= MAX_WIDTH,
        b.head_of().is_inline(),
        sorted(b.edges_of(width_for(labels, b.head_of()))),
    ensures
        bucket_at(after, heads.update(n, put.0), n, put.1) == b,
        b.ok(after, n, width_at(labels, heads.update(n, put.0), n, put.1)),
        b.stored_in(after, n),
        b.set_in(after) == Set::<nat>::empty(),
        b.edges_in(after, width_at(labels, heads.update(n, put.0), n, put.1)) == b.edges_of(width_for(labels, b.head_of())),
        b.roomy_in(after),
{
    let (later, p) = (put.0, put.1);
    let hs = heads.update(n, later);
    assert(hs[n] == later);
    b.lemma_parts();
    assert(bucket_at(after, hs, n, p) == b);
    lemma_sits(after, labels, later, n, p);
    assert(entry_ok(after, labels, n, later, p));
    after.lemma_record_len(n);
    b.lemma_inline_ok(after, n, width_for(labels, b.head_of()));
}

/// A store where node `n` made the empty bucket `b`, its heads now `put.0` with `b`'s at
/// `put.1`, holds the graph with that bucket, every other carried as it was, and the same edges.
pub(super) proof fn lemma_made<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, b: Bucket, put: (Seq<Head>, int))
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        made(after, before, labels, n, heads[n], b),
        made_as(after, before, labels, n, heads[n], b, put),
        width_for(labels, b.head_of()).size() <= MAX_WIDTH,
        b.head_of().blank() || b.head_of().is_inline() && sorted(b.edges_of(width_for(labels, b.head_of()))),
    ensures
        sound(after, labels, heads.update(n, put.0)),
        put.0.len() == heads[n].len() + 1,
        0 <= put.1 <= heads[n].len(),
        bucket_at(after, heads.update(n, put.0), n, put.1) == b,
        b.roomy_in(after),
        forall|m: int| 0 <= m < heads.len() && m != n ==> #[trigger] places(after, m) == places(before, m)
            && after.record_bytes(m) == before.record_bytes(m),
        forall|d: Direction| #[trigger] half(after, labels, heads.update(n, put.0), d) == half(before, labels, heads, d)
            .add(if d == b.head_of().spec_key().direction_of() {
                edges_from(n, b.head_of().spec_key(), b.edges_of(width_for(labels, b.head_of())))
            } else {
                Multiset::empty()
            }),
        b.head_of().blank() ==> forall|d: Direction| #[trigger] half(after, labels, heads.update(n, put.0), d)
            == half(before, labels, heads, d),
        stays(after, before, heads.update(n, put.0), heads, n, b.head_of().spec_key()),
        put.0[put.1].spec_key() == b.head_of().spec_key(),
        forall|i: int| 0 <= i < put.0.len() && i != put.1
            ==> is_at(heads, n, #[trigger] back_from(i, put.1)) && put.0[i].spec_key() == heads[n][back_from(i, put.1)].spec_key(),
        marks_kept(after, before),
        labeled(labels, heads) && labels.used(b.head_of().spec_key().label_of()) ==> labeled(labels, heads.update(n, put.0)),
{
    let (later, p) = (put.0, put.1);
    assert forall|m: int| 0 <= m < before.nodes() implies #[trigger] mark_of(after, m) == mark_of(before, m) && tail_of(after, m) == tail_of(before, m) by {
        if m == n {
            assert(node_ok(before, labels, heads, n));
            assert(after.record_bytes(n).subrange(RECORD as int, NODE_RECORD as int)[0] == mark_of(after, n));
        }
    }
    let hs = heads.update(n, later);
    let k = heads[n].len() as int;
    let ca = contents(after, labels, n, later);
    let cb = contents(before, labels, n, heads[n]);
    let w = width_for(labels, b.head_of());
    cb.insert_ensures(p, b.head_of().held(b.place_of().slot_of(), w));
    assert(ca.len() == later.len());
    assert(later.len() == k + 1);
    assert(hs[n] == later);
    if b.head_of().blank() {
        assert(entry_ok(after, labels, n, later, p));
        crate::bucket::lemma_fitted(b.head_of(), b.place_of().slot_of());
        b.head_of().lemma_blank(b.place_of().slot_of(), w);
        assert(b.edges_of(w) =~= Seq::<(u32, Seq<u8>)>::empty());
    }
    assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] places(after, m) == places(before, m)
        && after.record_bytes(m) == before.record_bytes(m)
        && forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
        lemma_list_apart(after, before, labels, heads, n, m);
    }
    assert forall|m: int, j: int| is_at(heads, m, j)
        implies #[trigger] carried(after, before, labels, hs, heads, m, j, moved_to(hs, heads, (m, j), (n, p))) by {
        if m == n {
            let i = moved_to(hs, heads, (m, j), (n, p));
            if j >= p {
                assert(ca[j + 1] == cb[j]);
            } else {
                assert(ca[j] == cb[j]);
            }
            lemma_made_moved(after, before, labels, heads, n, later, (j, i));
        } else {
            assert(hs[m] == heads[m]);
            lemma_made_other(after, before, labels, heads, n, (m, j));
        }
    }
    lemma_made_new(after, before, labels, heads, n, b, (later, p));
    // Every bucket of `hs` but the new one was one of `heads`, carried.
    assert forall|m: int, i: int| is_at(hs, m, i) && !(m == n && i == p) implies {
        &&& is_at(heads, m, back_from_at((m, i), (n, p)))
        &&& moved_to(hs, heads, (m, back_from_at((m, i), (n, p))), (n, p)) == i
        &&& carried(after, before, labels, hs, heads, m, back_from_at((m, i), (n, p)), i)
    } by {
        if m != n {
            assert(hs[m] == heads[m]);
        }
        let j = back_from_at((m, i), (n, p));
        assert(is_at(heads, m, j));
        assert(carried(after, before, labels, hs, heads, m, j, moved_to(hs, heads, (m, j), (n, p))));
    }
    // Each node is right.
    assert forall|m: int| 0 <= m < hs.len() implies #[trigger] node_ok(after, labels, hs, m) by {
        if m == n {
            assert forall|j: int| 0 <= j < hs[m].len() implies
                #[trigger] bucket_at(after, hs, m, j).ok(after, m, width_at(labels, hs, m, j)) by {
                if j != p {
                    assert(is_at(hs, m, j));
                }
            }
        } else {
            assert forall|j: int| 0 <= j < heads[m].len() implies #[trigger] carried(after, before, labels, hs, heads, m, j, j) by {
                assert(is_at(heads, m, j));
                assert(moved_to(hs, heads, (m, j), (n, p)) == j);
            }
            lemma_made_node(after, before, labels, heads, n, later, m);
        }
    }
    // And apart.
    assert forall|n1: int, i1: int, n2: int, i2: int, x: nat|
        is_at(hs, n1, i1) && is_at(hs, n2, i2) && (n1 != n2 || i1 != i2)
            && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] set_at(after, hs, n2, i2).contains(x) by {
        if !(n1 == n && i1 == p) && !(n2 == n && i2 == p) {
            let (j1, j2) = (back_from_at((n1, i1), (n, p)), back_from_at((n2, i2), (n, p)));
            assert(carried(after, before, labels, hs, heads, n1, j1, i1));
            assert(carried(after, before, labels, hs, heads, n2, j2, i2));
            assert(n1 != n2 || j1 != j2);
        }
    }
    assert forall|n1: int, i1: int, n2: int, x: nat|
        is_at(hs, n1, i1) && 0 <= n2 < hs.len() && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] listed_at(after, n2, x as int) by {
        assert(!(n1 == n && i1 == p));
        let j1 = back_from_at((n1, i1), (n, p));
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
            assert(after.record_bytes(n2) == before.record_bytes(n2));
            assert(places(after, n2) == places(before, n2));
            assert(listed_at(after, n2, x as int) == listed_at(before, n2, x as int));
        }
    }
    assert forall|n1: int, n2: int, x: int|
        0 <= n1 < hs.len() && 0 <= n2 < hs.len() && n1 != n2 && #[trigger] listed_at(after, n1, x)
            implies !#[trigger] listed_at(after, n2, x) by {
        if n1 == n {
            assert(after.record_bytes(n2) == before.record_bytes(n2));
            assert(places(after, n2) == places(before, n2));
            assert(in_list(after.owned(), after.record_bytes(n), x));
            assert(in_list(before.owned(), before.record_bytes(n), x) || !before.owned().contains_key(x as nat));
            if listed_at(after, n2, x) {
                assert(listed_at(before, n2, x));
                lemma_listed_owned(before, labels, heads, n2, x);
                if in_list(before.owned(), before.record_bytes(n), x) {
                    assert(listed_at(before, n, x));
                    assert(!listed_at(before, n2, x));
                }
            }
            assert(!listed_at(after, n2, x));
        } else if n2 == n {
            assert(after.record_bytes(n1) == before.record_bytes(n1));
            assert(places(after, n1) == places(before, n1));
            assert(listed_at(before, n1, x));
            lemma_listed_owned(before, labels, heads, n1, x);
            if listed_at(after, n2, x) {
                assert(in_list(after.owned(), after.record_bytes(n), x));
                assert(in_list(before.owned(), before.record_bytes(n), x) || !before.owned().contains_key(x as nat));
                if in_list(before.owned(), before.record_bytes(n), x) {
                    assert(listed_at(before, n, x));
                    assert(!listed_at(before, n, x));
                }
            }
            assert(!listed_at(after, n2, x));
        } else {
            assert(after.record_bytes(n1) == before.record_bytes(n1));
            assert(places(after, n1) == places(before, n1));
            assert(after.record_bytes(n2) == before.record_bytes(n2));
            assert(listed_at(before, n1, x));
            assert(places(after, n2) == places(before, n2));
            assert(listed_at(after, n2, x) == listed_at(before, n2, x));
            assert(!listed_at(before, n2, x));
        }
    }
    let key = b.head_of().spec_key();
    assert(width_at(labels, hs, n, p) == w);
    assert forall|d: Direction| #[trigger] half(after, labels, heads.update(n, later), d) == half(before, labels, heads, d)
        .add(if d == key.direction_of() { edges_from(n, key, b.edges_of(w)) } else { Multiset::empty() }) by {
        lemma_made_halves(after, before, labels, heads, n, (later, p), d);
        assert(half_at(after, labels, hs, d, n, p)
            == if d == key.direction_of() { edges_from(n, key, b.edges_of(w)) } else { Multiset::empty() });
    }
    if b.head_of().blank() {
        assert forall|d: Direction| #[trigger] half(after, labels, heads.update(n, later), d) == half(before, labels, heads, d) by {
            broadcast use vstd::multiset::group_multiset_axioms;
            b.head_of().lemma_blank(b.place_of().slot_of(), w);
            assert(b.edges_of(w) =~= Seq::<(u32, Seq<u8>)>::empty());
            assert(edges_from(n, key, b.edges_of(w)) == Multiset::<Edge>::empty());
            assert(half(before, labels, heads, d).add(Multiset::empty()) =~= half(before, labels, heads, d));
        }
    }
    assert forall|j: int| 0 <= j < heads[n].len()
        implies hs[n][#[trigger] moved_to(hs, heads, (n, j), (n, p))].spec_key() == heads[n][j].spec_key() by {
        assert(is_at(heads, n, j));
        assert(carried(after, before, labels, hs, heads, n, j, moved_to(hs, heads, (n, j), (n, p))));
    }
    assert forall|m: int, j: int| is_at(heads, m, j) && !(m == n && heads[m][j].spec_key() == b.head_of().spec_key())
        implies roomy_moved(after, before, hs, heads, (m, j), #[trigger] moved_to(hs, heads, (m, j), (n, p))) by {
        assert(carried(after, before, labels, hs, heads, m, j, moved_to(hs, heads, (m, j), (n, p))));
    }
    assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] hs[m] == heads[m] by {}
    assert(stays_at(after, before, hs, heads, n, b.head_of().spec_key(), p));
    assert forall|i: int| 0 <= i < later.len() && i != p
        implies is_at(heads, n, #[trigger] back_from(i, p)) && later[i].spec_key() == heads[n][back_from(i, p)].spec_key() by {
        assert(is_at(hs, n, i));
        assert(back_from(i, p) == back_from_at((n, i), (n, p)));
    }
    if labeled(labels, heads) && labels.used(b.head_of().spec_key().label_of()) {
        assert forall|m: int, i: int| is_at(hs, m, i) implies #[trigger] labels.used(hs[m][i].spec_key().label_of()) by {
            if m != n {
                assert(is_at(heads, m, i));
            } else if i != p {
                assert(is_at(heads, m, back_from(i, p)));
            }
        }
    }
}

/// A node other than the one that made a bucket is right as it was.
proof fn lemma_made_node<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, later: Seq<Head>, m: int)
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        0 <= m < heads.len(),
        m != n,
        after.wf(),
        after.nodes() == before.nodes(),
        after.spec_record_at(m) == before.spec_record_at(m),
        after.record_bytes(m) == before.record_bytes(m),
        kept_apart(after.owned(), before.owned(), before.record_bytes(n)),
        forall|j: int| 0 <= j < heads[m].len() ==> #[trigger] carried(after, before, labels, heads.update(n, later), heads, m, j, j),
    ensures
        node_ok(after, labels, heads.update(n, later), m),
{
    let hs = heads.update(n, later);
    let rb = before.record_bytes(m);
    assert(hs[m] == heads[m]);
    assert(node_ok(before, labels, heads, m));
    assert(after.record_bytes(m) == rb);
    lemma_list_apart(after, before, labels, heads, n, m);
    assert forall|j: int| 0 <= j < hs[m].len() implies #[trigger] entry_ok(after, labels, m, hs[m], j) by {
        assert(carried(after, before, labels, hs, heads, m, j, j));
        assert(entry_ok(before, labels, m, heads[m], j));
        Bucket::lemma_of(places(after, m)[j], hs[m][j]);
        bucket_at(after, hs, m, j).lemma_stored(after, m);
    }
    assert forall|j: int| 0 <= j < hs[m].len() implies
        #[trigger] bucket_at(after, hs, m, j).ok(after, m, width_at(labels, hs, m, j)) by {
        assert(carried(after, before, labels, hs, heads, m, j, j));
    }
    assert(crate::record::ranks_named(before, m, heads[m]));
    if is_packed(rb) {
        assert forall|j: int| 0 <= j < len_of(rb)
            implies #[trigger] hint_in(rb, list_ext(after.owned(), rb), len_of(rb), j) == crate::record::hint_of(hs[m][j].spec_key()) by {
            assert(hint_in(rb, list_ext(before.owned(), rb), len_of(rb), j) == crate::record::hint_of(heads[m][j].spec_key()));
        }
    }
    lemma_tidy(after, labels, m, hs[m]);
}

/// The halves are as they were once a node made an empty bucket, every other carried.
proof fn lemma_made_halves<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, put: (Seq<Head>, int), d: Direction)
    requires
        0 <= n < heads.len(),
        put.0.len() == heads[n].len() + 1,
        0 <= put.1 <= heads[n].len(),
        forall|m: int, j: int| is_at(heads, m, j)
            ==> #[trigger] carried(after, before, labels, heads.update(n, put.0), heads, m, j, moved_to(heads.update(n, put.0), heads, (m, j), (n, put.1))),
    ensures
        half(after, labels, heads.update(n, put.0), d) == half(before, labels, heads, d)
            .add(half_at(after, labels, heads.update(n, put.0), d, n, put.1)),
{
    let (later, p) = (put.0, put.1);
    let hs = heads.update(n, later);
    let f = |m: int, j: int| half_at(before, labels, heads, d, m, j);
    let g = |m: int, j: int| half_at(after, labels, hs, d, m, j);
    let lens = |m: int| heads[m].len() as int;
    let lens2 = |m: int| hs[m].len() as int;
    assert forall|m: int, j: int| 0 <= m < heads.len() && m != n && 0 <= j < lens(m) implies #[trigger] f(m, j) == g(m, j) by {
        assert(is_at(heads, m, j));
        assert(moved_to(hs, heads, (m, j), (n, p)) == j);
        assert(carried(after, before, labels, hs, heads, m, j, j));
    }
    assert forall|j: int| 0 <= j < lens(n) implies #[trigger] f(n, j) == g(n, if j >= p { j + 1 } else { j }) by {
        assert(is_at(heads, n, j));
        let i = moved_to(hs, heads, (n, j), (n, p));
        assert(i == if j >= p { j + 1 } else { j });
        assert(carried(after, before, labels, hs, heads, n, j, i));
    }
    assert forall|m: int| 0 <= m < heads.len() implies #[trigger] lens2(m) == lens(m) + if m == n { 1int } else { 0 } by {}
    lemma_rows_grow(f, g, (lens, lens2), heads.len() as int, (n, p));
}

/// Rows the same but for one more term at `at.1` of row `at.0` sum that more.
pub(super) proof fn lemma_rows_grow(f: spec_fn(int, int) -> Multiset<Edge>, g: spec_fn(int, int) -> Multiset<Edge>, lens: (spec_fn(int) -> int, spec_fn(int) -> int), k: int, at: (int, int))
    requires
        forall|m: int, j: int| 0 <= m < k && m != at.0 && 0 <= j < lens.0(m) ==> #[trigger] f(m, j) == g(m, j),
        forall|m: int| 0 <= m < k ==> #[trigger] lens.1(m) == lens.0(m) + if m == at.0 { 1int } else { 0 },
        0 <= at.0 < k ==> {
            &&& 0 <= at.1 <= lens.0(at.0)
            &&& forall|j: int| 0 <= j < lens.0(at.0) ==> #[trigger] f(at.0, j) == g(at.0, if j >= at.1 { j + 1 } else { j })
        },
        forall|m: int| 0 <= m < k ==> 0 <= #[trigger] lens.0(m),
    ensures
        rows(g, lens.1, k) == rows(f, lens.0, k).add(if 0 <= at.0 < k { g(at.0, at.1) } else { Multiset::empty() }),
    decreases k,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if k > 0 {
        let m = k - 1;
        lemma_rows_grow(f, g, lens, m, at);
        assert(lens.1(m) == lens.0(m) + if m == at.0 { 1int } else { 0 });
        if m == at.0 {
            lemma_row_put(f, g, m, at.1, lens.0(m));
        } else {
            assert forall|j: int| 0 <= j < lens.0(m) implies #[trigger] f(m, j) == g(m, j) by {}
            lemma_row_same(f, g, m, lens.0(m));
        }
        assert(rows(g, lens.1, k) =~= rows(f, lens.0, k).add(if 0 <= at.0 < k { g(at.0, at.1) } else { Multiset::empty() }));
    } else {
        assert(rows(g, lens.1, k) =~= rows(f, lens.0, k).add(Multiset::empty()));
    }
}

/// A row with one more term at `p`, the rest moved on from there, sums that more.
proof fn lemma_row_put(f: spec_fn(int, int) -> Multiset<Edge>, g: spec_fn(int, int) -> Multiset<Edge>, n: int, p: int, len: int)
    requires
        0 <= p <= len,
        forall|j: int| 0 <= j < len ==> #[trigger] f(n, j) == g(n, if j >= p { j + 1 } else { j }),
    ensures
        row(g, n, len + 1) == row(f, n, len).add(g(n, p)),
    decreases len - p,
{
    if len == p {
        assert forall|j: int| 0 <= j < p implies #[trigger] f(n, j) == g(n, j) by {
            assert(f(n, j) == g(n, if j >= p { j + 1 } else { j }));
        }
        lemma_row_same(f, g, n, p);
        assert(row(g, n, p + 1) == row(g, n, p).add(g(n, p)));
    } else {
        broadcast use vstd::multiset::group_multiset_axioms;
        lemma_row_put(f, g, n, p, len - 1);
        assert(f(n, len - 1) == g(n, len));
        assert(row(g, n, len + 1) == row(g, n, len).add(g(n, len)));
        assert(row(f, n, len) == row(f, n, len - 1).add(f(n, len - 1)));
        assert(row(g, n, len + 1) =~= row(f, n, len).add(g(n, p)));
    }
}

/// Rows of the same lengths sum the same.
pub(super) proof fn lemma_rows_lens(f: spec_fn(int, int) -> Multiset<Edge>, a: spec_fn(int) -> int, b: spec_fn(int) -> int, k: int)
    requires
        forall|m: int| 0 <= m < k ==> #[trigger] a(m) == b(m),
    ensures
        rows(f, a, k) == rows(f, b, k),
    decreases k,
{
    if k > 0 {
        lemma_rows_lens(f, a, b, k - 1);
        assert(a(k - 1) == b(k - 1));
    }
}

/// A store that keeps every node's record keeps the graph, the records `ends` read, and the
/// buckets of `keys` with their room.
pub(super) proof fn lemma_ends_kept<M: Memory>(
    stores: (&Store<M>, &Store<M>),
    labels: &Labels,
    heads: Seq<Seq<Head>>,
    ends: (&Record, &Record),
    keys: ((int, Key), (int, Key)),
)
    requires
        sound(stores.1, labels, heads),
        stores.0.wf(),
        stores.0.owned() == stores.1.owned(),
        stores.0.nodes() == stores.1.nodes(),
        forall|i: int| #[trigger] stores.0.spec_record_at(i) == stores.1.spec_record_at(i),
        forall|i: int| 0 <= i < stores.1.nodes() ==> #[trigger] stores.0.record_bytes(i) == stores.1.record_bytes(i),
        ends.0.read_from(stores.1),
        ends.1.read_from(stores.1),
    ensures
        sound(stores.0, labels, heads),
        forall|d: Direction| #[trigger] half(stores.0, labels, heads, d) == half(stores.1, labels, heads, d),
        ends.0.read_from(stores.0),
        ends.1.read_from(stores.0),
        has_key(heads, keys.0.0, keys.0.1) ==> roomy_kept(stores.0, stores.1, heads, heads, keys.0.0, key_at(heads, keys.0.0, keys.0.1))
            && bucket_at(stores.0, heads, keys.0.0, key_at(heads, keys.0.0, keys.0.1))
                == bucket_at(stores.1, heads, keys.0.0, key_at(heads, keys.0.0, keys.0.1)),
        has_key(heads, keys.1.0, keys.1.1) ==> roomy_kept(stores.0, stores.1, heads, heads, keys.1.0, key_at(heads, keys.1.0, keys.1.1))
            && bucket_at(stores.0, heads, keys.1.0, key_at(heads, keys.1.0, keys.1.1))
                == bucket_at(stores.1, heads, keys.1.0, key_at(heads, keys.1.0, keys.1.1)),
        marks_kept(stores.0, stores.1),
{
    let (after, before) = stores;
    assert forall|i: int| 0 <= i < before.nodes() implies same_front(#[trigger] after.record_bytes(i), before.record_bytes(i)) by {
        assert(after.record_bytes(i) == before.record_bytes(i));
    }
    assert forall|m: int| 0 <= m < before.nodes() implies #[trigger] mark_of(after, m) == mark_of(before, m)
        && tail_of(after, m) == tail_of(before, m) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
    }
    lemma_store_kept(after, before, labels, heads);
    ends.0.lemma_node(before);
    ends.1.lemma_node(before);
    ends.0.lemma_read_kept(after, before);
    ends.1.lemma_read_kept(after, before);
    if has_key(heads, keys.0.0, keys.0.1) {
        assert(is_at(heads, keys.0.0, key_at(heads, keys.0.0, keys.0.1)));
    }
    if has_key(heads, keys.1.0, keys.1.1) {
        assert(is_at(heads, keys.1.0, key_at(heads, keys.1.0, keys.1.1)));
    }
}


impl<M: Memory> super::Graph<M> {
    /// The graph, `was` with edge `x` added in direction `d` between the nodes of records `ends`,
    /// whose marks are 0, keeps them live and its labels right.
    pub(super) proof fn lemma_link_up(&self, was: (&Store<M>, &Labels, Seq<Seq<Head>>), mids: (&Store<M>, &Store<M>), ends: (&Record, &Record), x: (u32, Label, u32, Seq<u8>), d: Direction)
        requires
            whole(was.0, was.1, was.2),
            labels_rise(was.0, self.spills@),
            self.store.id() == was.0.id(),
            self.store.nodes() == was.0.nodes(),
            marks_kept(&self.store, mids.0),
            marks_kept(mids.0, mids.1),
            marks_kept(mids.1, was.0),
            mids.0.nodes() == was.0.nodes(),
            mids.1.nodes() == was.0.nodes(),
            ends.0.read_from(was.0),
            ends.1.read_from(was.0),
            ends.0.mark_spec() == 0,
            ends.1.mark_spec() == 0,
            ends.0.node_of() == x.0,
            ends.1.node_of() == x.2,
            x.0 < was.0.nodes(),
            x.2 < was.0.nodes(),
        ensures
            d != Direction::Undirected ==> alive(&self.store, half(was.0, was.1, was.2, Direction::Outgoing).insert(x))
                && undirected_ok(&self.store, half(was.0, was.1, was.2, Direction::Undirected)),
            d == Direction::Undirected ==> alive(&self.store, half(was.0, was.1, was.2, Direction::Outgoing))
                && undirected_ok(&self.store, paired(half(was.0, was.1, was.2, Direction::Undirected), x)),
            labels_rise(&self.store, self.spills@),
            indexed(was.0, self.spills@, &self.postings) ==> indexed(&self.store, self.spills@, &self.postings),
            mark_of(was.0, x.0 as int) == 0,
            mark_of(was.0, x.2 as int) == 0,
    {
        assert forall|m: int| 0 <= m < was.0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(was.0, m) && tail_of(&self.store, m) == tail_of(was.0, m) by {
            assert(mark_of(mids.1, m) == mark_of(was.0, m) && tail_of(mids.1, m) == tail_of(was.0, m));
            assert(mark_of(mids.0, m) == mark_of(mids.1, m) && tail_of(mids.0, m) == tail_of(mids.1, m));
        }
        ends.0.lemma_mark(was.0);
        ends.1.lemma_mark(was.0);
        lemma_link_added(&self.store, was.0, was.1, was.2, x, d);
        lemma_rise_same(&self.store, was.0, self.spills@, &self.postings);
    }
}

} // verus!
