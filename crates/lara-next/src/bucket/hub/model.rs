//! The model of a hub that its code is checked against: its directories' entries, flattened
//! into its leaves, each leaf's edges, the pages it takes, and what keeps it right
//! ([`hub_ok`]); and lemmas on how rewriting a leaf and its entry changes them.

use super::{Entry, Path};
use crate::bucket::fence::{
    fence_of, fenced, fences_ascend, leaf_for, lemma_fewer_keeps, lemma_insert_keeps,
    lemma_walk_finds,
};
use crate::bucket::merge::{
    ascending, by_target, copied, holds, in_order, indices, key_of, lemma_key, lemma_map_multiset,
    named,
};
use crate::bucket::run::{
    arrays_wf, kept_outside, lemma_read_key, lemma_same_edges, lemma_zip, run_edges, run_of,
    vals_of, zip,
};
use crate::bucket::search::{run_ascending, word_of};
use crate::bucket::{DIRECTORY_HEADER, DIRECTORY_MAX, ENTRY, TAIL, Want, page_spec};
use crate::edge::MAX_WIDTH;
use crate::store::le;
use crate::store::le::{lemma_u32, u16_bytes, u16_of, u32_bytes, u32_of, window};
use crate::store::{PAGE, Store, bytes_of, lemma_inside, lemma_outside, owned, placed_map};
use vstd::prelude::*;

verus! {

/// How many entries a directory whose header word is `word` lists.
pub(in crate::bucket) open spec fn count_of(word: u32) -> u32 {
    word & 0xFFFF
}

/// The level of a directory whose header word is `word`.
pub(in crate::bucket) open spec fn level_of(word: u32) -> u8 {
    ((word >> 16) & 0xFF) as u8
}

/// Where entry `i` of the directory at `directory` is.
pub(in crate::bucket) open spec fn entry_spec(directory: int, i: int) -> int {
    directory + DIRECTORY_HEADER + ENTRY * i
}

/// The entry `bytes` spell.
pub(in crate::bucket) open spec fn entry_of(bytes: Seq<u8>) -> Entry {
    Entry {
        fence: u32_of(bytes.subrange(0, 4)),
        leaf: (u32_of(bytes.subrange(4, 8)) * PAGE) as u64,
        sorted: u16_of(bytes.subrange(8, 10)) as u32,
        tail: u16_of(bytes.subrange(10, 12)) as u32,
    }
}

/// The bytes of entry `e`.
pub(in crate::bucket) open spec fn entry_bytes(e: Entry) -> Seq<u8> {
    u32_bytes(e.fence) + u32_bytes(page_spec(e.leaf)) + u16_bytes(e.sorted as u16) + u16_bytes(e.tail as u16)
}

/// Entry `i` of the directory at `directory`, as the store holds it.
pub(in crate::bucket) open spec fn entry_in<M>(store: &Store<M>, directory: int, i: int) -> Entry {
    entry_of(bytes_of(store.owned(), entry_spec(directory, i) as nat, ENTRY as nat))
}


/// How many edges a leaf holds with values of `width` bytes.
pub(in crate::bucket) open spec fn leaf_cap_of(width: int) -> int {
    PAGE as int / (4 + width)
}

/// The arrays of the leaf at `leaf` with values of `width` bytes: its targets, then its values.
pub(in crate::bucket) open spec fn leaf_arrays(leaf: u64, width: int) -> (u64, u64) {
    (leaf, (leaf + 4 * leaf_cap_of(width)) as u64)
}

/// The edges the leaf of `e` holds, with values of `width` bytes: its sorted part, then its tail.
pub(in crate::bucket) open spec fn leaf_edges<M>(store: &Store<M>, e: Entry, width: int) -> Seq<(u32, Seq<u8>)> {
    run_edges(store, leaf_arrays(e.leaf, width), e.sorted + e.tail, width)
}

/// The leaf of `e` is the graph's page, holds at most a leaf of edges and a tail of at most
/// [`TAIL`], and its sorted part ascends.
pub(in crate::bucket) open spec fn leaf_ok<M>(store: &Store<M>, e: Entry, width: int) -> bool {
    &&& 0 <= width <= MAX_WIDTH
    &&& e.leaf % PAGE == 0
    &&& store.owns(e.leaf as int, PAGE as int)
    &&& e.leaf + PAGE <= u64::MAX
    &&& e.sorted + e.tail <= leaf_cap_of(width)
    &&& e.tail <= TAIL
    &&& run_ascending(store, e.leaf as int, e.sorted as int)
}

/// The target of edge `k` of a leaf is the word at its place in the targets.
pub(in crate::bucket) proof fn lemma_leaf_word<M>(store: &Store<M>, e: Entry, width: int)
    ensures
        forall|k: int| 0 <= k < e.sorted + e.tail
            ==> #[trigger] leaf_edges(store, e, width)[k].0 == word_of(store, e.leaf + 4 * k),
{
}

/// The entries of the directory at `d`.
pub(in crate::bucket) open spec fn table<M>(store: &Store<M>, d: int) -> Seq<Entry> {
    Seq::new(count_of(word_of(store, d)) as nat, |i: int| entry_in(store, d, i))
}

/// The leaf entries of the hub under `top`, by directory.
pub(in crate::bucket) open spec fn tables<M>(store: &Store<M>, top: int) -> Seq<Seq<Entry>> {
    if level_of(word_of(store, top)) == 0 {
        seq![table(store, top)]
    } else {
        table(store, top).map_values(|e: Entry| table(store, e.leaf as int))
    }
}

/// The leaf entries of the hub under `top`, in order.
pub(in crate::bucket) open spec fn hub_leaves<M>(store: &Store<M>, top: int) -> Seq<Entry> {
    tables(store, top).flatten()
}

/// The fences of the hub's leaves, in order.
pub(in crate::bucket) open spec fn hub_fences<M>(store: &Store<M>, top: int) -> Seq<u32> {
    hub_leaves(store, top).map_values(|e: Entry| e.fence)
}

/// The targets of each of the hub's leaves, in order.
pub(in crate::bucket) open spec fn hub_targets<M>(store: &Store<M>, top: int, width: int) -> Seq<Seq<u32>> {
    hub_leaves(store, top).map_values(|e: Entry| leaf_edges(store, e, width).map_values(|x: (u32, Seq<u8>)| x.0))
}

/// The edges of the hub under `top`, with values of `width` bytes: each leaf's in order.
pub(in crate::bucket) open spec fn hub_edges<M>(store: &Store<M>, top: int, width: int) -> Seq<(u32, Seq<u8>)> {
    hub_leaves(store, top).map_values(|e: Entry| leaf_edges(store, e, width)).flatten()
}

/// The page at `p` is the graph's.
pub(in crate::bucket) open spec fn page_ok<M>(store: &Store<M>, p: int) -> bool {
    &&& 0 <= p
    &&& p % PAGE as int == 0
    &&& store.owns(p, PAGE as int)
    &&& p + PAGE <= u64::MAX
}

/// The directory at `d` is a page of the graph's listing between one and [`DIRECTORY_MAX`]
/// entries.
pub(in crate::bucket) open spec fn directory_ok<M>(store: &Store<M>, d: int) -> bool {
    &&& page_ok(store, d)
    &&& 1 <= count_of(word_of(store, d)) <= DIRECTORY_MAX
}

/// The pages of the hub under `top`: its top, the directories under a root, then its leaves.
pub(in crate::bucket) open spec fn hub_pages<M>(store: &Store<M>, top: int) -> Seq<int> {
    let below = if level_of(word_of(store, top)) == 0 {
        Seq::empty()
    } else {
        table(store, top).map_values(|e: Entry| e.leaf as int)
    };
    seq![top] + below + hub_leaves(store, top).map_values(|e: Entry| e.leaf as int)
}

/// A root at `top`, if it is one, lists directories of leaves that are the graph's, with fences
/// that ascend: each directory's first leaf's, but the first, 0.
#[verifier::opaque]
pub(in crate::bucket) open spec fn root_ok<M>(store: &Store<M>, top: int) -> bool {
    level_of(word_of(store, top)) == 1 ==> {
        &&& forall|r: int| 0 <= r < count_of(word_of(store, top)) ==> {
            let d = #[trigger] table(store, top)[r].leaf as int;
            &&& directory_ok(store, d)
            &&& level_of(word_of(store, d)) == 0
            &&& r > 0 ==> table(store, top)[r].fence == table(store, d)[0].fence
        }
        &&& fences_ascend(store, top, count_of(word_of(store, top)) as int)
        &&& table(store, top)[0].fence == 0
    }
}

/// The hub under `top` holds `count` edges with values of `width` bytes: its pages are the
/// graph's and apart, its directories list one or more entries, a root's fences are its
/// directories' first (but the first, 0), every leaf is right, and the fences are right for the
/// leaves.
pub(in crate::bucket) open spec fn hub_ok<M>(store: &Store<M>, top: int, count: int, width: int) -> bool {
    &&& 0 <= width <= MAX_WIDTH
    &&& directory_ok(store, top)
    &&& level_of(word_of(store, top)) <= 1
    &&& root_ok(store, top)
    &&& forall|i: int| 0 <= i < hub_leaves(store, top).len() ==> leaf_ok(store, #[trigger] hub_leaves(store, top)[i], width)
    &&& forall|i: int, j: int| 0 <= i < j < hub_pages(store, top).len() ==> #[trigger] hub_pages(store, top)[i] != #[trigger] hub_pages(store, top)[j]
    &&& fenced(hub_fences(store, top), hub_targets(store, top, width))
    &&& count == hub_edges(store, top, width).len()
}

/// Leaf `l` of directory `r` is leaf `flat_at(tables, r) + l` of them all.
pub(in crate::bucket) open spec fn flat_at(tables: Seq<Seq<Entry>>, r: int) -> int {
    tables.take(r).flatten().len() as int
}

/// Leaf `l` of directory `r` is at `flat_at(tables, r) + l` of them all, and the directories
/// before and after it hold the leaves before and after.
pub(in crate::bucket) proof fn lemma_flat(tables: Seq<Seq<Entry>>, r: int, l: int)
    requires
        0 <= r < tables.len(),
        0 <= l < tables[r].len(),
    ensures
        flat_at(tables, r) + tables[r].len() <= tables.flatten().len(),
        flat_at(tables, r + 1) == flat_at(tables, r) + tables[r].len(),
        tables.flatten()[flat_at(tables, r) + l] == tables[r][l],
{
    lemma_flat_push(tables, r);
    lemma_flat_prefix(tables, r + 1);
    assert(tables.flatten()[flat_at(tables, r) + l] == tables.take(r + 1).flatten()[flat_at(tables, r) + l]);
}

/// The first `r + 1` directories' leaves are the first `r`'s, then directory `r`'s.
pub(in crate::bucket) proof fn lemma_flat_push<A>(tables: Seq<Seq<A>>, r: int)
    requires
        0 <= r < tables.len(),
    ensures
        tables.take(r + 1).flatten() == tables.take(r).flatten() + tables[r],
    decreases r,
{
    if r == 0 {
        assert(tables.take(1).drop_first() =~= Seq::<Seq<A>>::empty());
        assert(tables.take(0) =~= Seq::<Seq<A>>::empty());
        assert(tables.take(1).flatten() =~= tables[0]);
    } else {
        let rest = tables.drop_first();
        lemma_flat_push(rest, r - 1);
        assert(tables.take(r + 1).drop_first() =~= rest.take(r));
        assert(tables.take(r).drop_first() =~= rest.take(r - 1));
        assert(rest[r - 1] == tables[r]);
        assert(tables.take(r + 1).flatten() =~= tables.take(r).flatten() + tables[r]);
    }
}

/// The first `r` directories' leaves start the leaves of them all.
pub(in crate::bucket) proof fn lemma_flat_prefix<A>(tables: Seq<Seq<A>>, r: int)
    requires
        0 <= r <= tables.len(),
    ensures
        tables.take(r).flatten().len() <= tables.flatten().len(),
        forall|i: int| 0 <= i < tables.take(r).flatten().len()
            ==> #[trigger] tables.flatten()[i] == tables.take(r).flatten()[i],
    decreases r,
{
    if r == 0 {
        assert(tables.take(0) =~= Seq::<Seq<A>>::empty());
    } else {
        let rest = tables.drop_first();
        lemma_flat_prefix(rest, r - 1);
        assert(tables.take(r).drop_first() =~= rest.take(r - 1));
    }
}

/// The directory holding the hub's leaves of index `r` in [`tables`]: the top, or the root's
/// entry `r`.
pub(in crate::bucket) open spec fn directory_of<M>(store: &Store<M>, top: int, r: int) -> int {
    if level_of(word_of(store, top)) == 0 { top } else { table(store, top)[r].leaf as int }
}

/// What a right hub's directory `r` holds: its entries are the leaves from [`flat_at`] on, the
/// graph's, with fences that ascend.
pub(in crate::bucket) proof fn lemma_directory<M>(store: &Store<M>, top: int, count: int, width: int, r: int)
    requires
        hub_ok(store, top, count, width),
        0 <= r < tables(store, top).len(),
    ensures
        ({
            let (d, ts) = (directory_of(store, top, r), tables(store, top));
            let n = count_of(word_of(store, d)) as int;
            &&& ts[r] == table(store, d)
            &&& directory_ok(store, d)
            &&& n == ts[r].len()
            &&& store.owns(d, DIRECTORY_HEADER + ENTRY * n)
            &&& d + DIRECTORY_HEADER + ENTRY * n <= u64::MAX
            &&& flat_at(ts, r) + n <= hub_leaves(store, top).len()
            &&& flat_at(ts, r + 1) == flat_at(ts, r) + n
            &&& fences_ascend(store, d, n)
            &&& forall|l: int| 0 <= l < n ==> {
                &&& #[trigger] hub_leaves(store, top)[flat_at(ts, r) + l] == entry_in(store, d, l)
                &&& hub_fences(store, top)[flat_at(ts, r) + l] == fence_of(store, d, l)
                &&& store.owns(entry_spec(d, l), ENTRY as int)
                &&& entry_spec(d, l) + ENTRY <= u64::MAX
            }
        }),
{
    reveal(root_ok);
    let (d, ts) = (directory_of(store, top, r), tables(store, top));
    let n = count_of(word_of(store, d)) as int;
    if level_of(word_of(store, top)) == 1 {
        assert(directory_ok(store, table(store, top)[r].leaf as int));
    }
    assert(ts[r] =~= table(store, d));
    assert forall|a: nat| d <= a < d + DIRECTORY_HEADER + ENTRY * n implies #[trigger] store.owned().dom().contains(a) by {}
    lemma_flat(ts, r, 0);
    let fa = flat_at(ts, r);
    assert forall|l: int| 0 <= l < n implies {
        &&& #[trigger] hub_leaves(store, top)[fa + l] == entry_in(store, d, l)
        &&& hub_fences(store, top)[fa + l] == fence_of(store, d, l)
        &&& store.owns(entry_spec(d, l), ENTRY as int)
        &&& entry_spec(d, l) + ENTRY <= u64::MAX
    } by {
        lemma_flat(ts, r, l);
        assert forall|a: nat| entry_spec(d, l) <= a < entry_spec(d, l) + ENTRY implies #[trigger] store.owned().dom().contains(a) by {}
        lemma_fence(store, d, l);
    }
    assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] fence_of(store, d, a) <= #[trigger] fence_of(store, d, b) by {
        assert(hub_leaves(store, top)[fa + a] == entry_in(store, d, a));
        assert(hub_leaves(store, top)[fa + b] == entry_in(store, d, b));
        assert(hub_fences(store, top)[fa + a] <= hub_fences(store, top)[fa + b]);
    }
}

/// Later directories' leaves come later.
pub(in crate::bucket) proof fn lemma_flat_mono<A>(tables: Seq<Seq<A>>, a: int, b: int)
    requires
        0 <= a < b <= tables.len(),
        forall|k: int| 0 <= k < tables.len() ==> #[trigger] tables[k].len() >= 1,
    ensures
        tables.take(a).flatten().len() + tables[a].len() <= tables.take(b).flatten().len(),
    decreases b - a,
{
    lemma_flat_push(tables, b - 1);
    if a < b - 1 {
        lemma_flat_mono(tables, a, b - 1);
    }
}

/// What a right hub's root holds: an entry for each directory, whose fence is that of the
/// directory's first leaf, and fences that ascend.
pub(in crate::bucket) proof fn lemma_root<M>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
        level_of(word_of(store, top)) == 1,
    ensures
        ({
            let (n, ts) = (count_of(word_of(store, top)) as int, tables(store, top));
            &&& ts.len() == n
            &&& store.owns(top, DIRECTORY_HEADER + ENTRY * n)
            &&& top + DIRECTORY_HEADER + ENTRY * n <= u64::MAX
            &&& fences_ascend(store, top, n)
            &&& forall|r: int| 0 <= r < n ==> {
                &&& r > 0 ==> #[trigger] fence_of(store, top, r) == hub_fences(store, top)[flat_at(ts, r)]
                &&& table(store, top)[r] == entry_in(store, top, r)
                &&& store.owns(entry_spec(top, r), ENTRY as int)
                &&& entry_spec(top, r) + ENTRY <= u64::MAX
            }
        }),
{
    reveal(root_ok);
    let (n, ts) = (count_of(word_of(store, top)) as int, tables(store, top));
    assert forall|a: nat| top <= a < top + DIRECTORY_HEADER + ENTRY * n implies #[trigger] store.owned().dom().contains(a) by {}
    assert forall|k: int| 0 <= k < ts.len() implies #[trigger] ts[k].len() >= 1 by {
        lemma_directory(store, top, count, width, k);
    }
    assert forall|r: int| 0 <= r < n implies {
        &&& r > 0 ==> #[trigger] fence_of(store, top, r) == hub_fences(store, top)[flat_at(ts, r)]
        &&& table(store, top)[r] == entry_in(store, top, r)
        &&& store.owns(entry_spec(top, r), ENTRY as int)
        &&& entry_spec(top, r) + ENTRY <= u64::MAX
    } by {
        assert forall|a: nat| entry_spec(top, r) <= a < entry_spec(top, r) + ENTRY implies #[trigger] store.owned().dom().contains(a) by {}
        lemma_fence(store, top, r);
        lemma_directory(store, top, count, width, r);
        let d = table(store, top)[r].leaf as int;
        assert(r > 0 ==> table(store, top)[r].fence == table(store, d)[0].fence);
        assert(hub_leaves(store, top)[flat_at(ts, r) + 0] == entry_in(store, d, 0));
        assert(hub_fences(store, top)[flat_at(ts, r)] == hub_leaves(store, top)[flat_at(ts, r)].fence);
    }
}

/// Replacing leaf `l` of directory `r` replaces leaf `flat_at(tables, r) + l` of them all.
pub(in crate::bucket) proof fn lemma_flat_update<A>(tables: Seq<Seq<A>>, r: int, l: int, x: A)
    requires
        0 <= r < tables.len(),
        0 <= l < tables[r].len(),
    ensures
        tables.update(r, tables[r].update(l, x)).flatten()
            == tables.flatten().update(tables.take(r).flatten().len() + l, x),
        tables.update(r, tables[r].update(l, x)).take(r).flatten().len() == tables.take(r).flatten().len(),
    decreases r,
{
    let after = tables.update(r, tables[r].update(l, x));
    if r == 0 {
        assert(after.drop_first() =~= tables.drop_first());
        assert(tables.take(0) =~= Seq::<Seq<A>>::empty());
        assert(after.take(0) =~= Seq::<Seq<A>>::empty());
        assert(after.flatten() =~= tables.flatten().update(l, x));
    } else {
        let rest = tables.drop_first();
        lemma_flat_update(rest, r - 1, l, x);
        assert(after.drop_first() =~= rest.update(r - 1, rest[r - 1].update(l, x)));
        assert(tables.take(r).drop_first() =~= rest.take(r - 1));
        assert(after.take(r).drop_first() =~= rest.update(r - 1, rest[r - 1].update(l, x)).take(r - 1));
        assert(after.flatten() =~= tables.flatten().update(tables.take(r).flatten().len() + l, x));
    }
}

/// The multiset of the edges of sequences of edges with sequence `i` replaced by `x`.
pub(in crate::bucket) proof fn lemma_flat_multiset<A>(seqs: Seq<Seq<A>>, i: int, x: Seq<A>)
    requires
        0 <= i < seqs.len(),
    ensures
        seqs.update(i, x).flatten().to_multiset().add(seqs[i].to_multiset())
            == seqs.flatten().to_multiset().add(x.to_multiset()),
    decreases i,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let after = seqs.update(i, x);
    let (rest, rest_after) = (seqs.drop_first(), after.drop_first());
    assert(seqs.flatten() == seqs[0] + rest.flatten());
    assert(after.flatten() == after[0] + rest_after.flatten());
    vstd::seq_lib::lemma_multiset_commutative(seqs[0], rest.flatten());
    vstd::seq_lib::lemma_multiset_commutative(after[0], rest_after.flatten());
    let (m0, mr) = (seqs[0].to_multiset(), rest.flatten().to_multiset());
    if i == 0 {
        assert(rest_after =~= rest);
        assert(after.flatten().to_multiset() == x.to_multiset().add(mr));
        assert(x.to_multiset().add(mr).add(m0) =~= m0.add(mr).add(x.to_multiset()));
    } else {
        lemma_flat_multiset(rest, i - 1, x);
        assert(rest_after =~= rest.update(i - 1, x));
        let ma = rest_after.flatten().to_multiset();
        assert(ma.add(rest[i - 1].to_multiset()) == mr.add(x.to_multiset()));
        assert(after.flatten().to_multiset() == m0.add(ma));
        assert(rest[i - 1] == seqs[i]);
        let (ms, mx) = (seqs[i].to_multiset(), x.to_multiset());
        assert forall|v: A| #[trigger] m0.add(ma).add(ms).count(v) == m0.add(mr).add(mx).count(v) by {
            assert(ma.add(ms).count(v) == mr.add(mx).count(v));
        }
        assert(m0.add(ma).add(ms) =~= m0.add(mr).add(mx));
    }
}

/// Whether entry `e` can be written: its leaf is a page a `u32` names, and its counts fit a
/// `u16`.
pub(in crate::bucket) open spec fn entry_fits(e: Entry) -> bool {
    &&& e.leaf % PAGE == 0
    &&& e.leaf / PAGE <= u32::MAX
    &&& e.sorted <= u16::MAX
    &&& e.tail <= u16::MAX
}

/// An entry that fits reads back from its bytes as itself.
pub(in crate::bucket) proof fn lemma_entry(e: Entry)
    requires
        entry_fits(e),
    ensures
        entry_bytes(e).len() == ENTRY,
        entry_of(entry_bytes(e)) == e,
{
    lemma_u32();
    le::lemma_u16();
    let b = entry_bytes(e);
    assert(u32_bytes(e.fence).len() == 4 && u32_bytes(page_spec(e.leaf)).len() == 4);
    assert(u16_bytes(e.sorted as u16).len() == 2 && u16_bytes(e.tail as u16).len() == 2);
    assert(b.subrange(0, 4) =~= u32_bytes(e.fence));
    assert(b.subrange(4, 8) =~= u32_bytes(page_spec(e.leaf)));
    assert(b.subrange(8, 10) =~= u16_bytes(e.sorted as u16));
    assert(b.subrange(10, 12) =~= u16_bytes(e.tail as u16));
    assert(page_spec(e.leaf) * PAGE == e.leaf);
}

/// `after` holds the bytes `before` holds in the page at `p`, but those in `skip`.
pub(in crate::bucket) open spec fn page_kept<M>(after: &Store<M>, before: &Store<M>, p: int, skip: Set<nat>) -> bool {
    forall|a: nat| p <= a < p + PAGE && !skip.contains(a)
        ==> after.owned().contains_key(a) && #[trigger] after.owned()[a] == before.owned()[a]
}

/// A page all of whose bytes lie in a set whose bytes are kept is kept.
pub(in crate::bucket) proof fn lemma_set_kept<M>(after: &Store<M>, before: &Store<M>, set: Set<nat>, p: int)
    requires
        forall|x: nat| #[trigger] set.contains(x) ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
        forall|a: nat| p <= a < p + PAGE ==> #[trigger] set.contains(a),
    ensures
        page_kept(after, before, p, Set::empty()),
{
    assert forall|a: nat|
        #![trigger after.owned().dom().contains(a)]
        #![trigger after.owned()[a]]
        p <= a < p + PAGE && !Set::<nat>::empty().contains(a)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(set.contains(a));
        assert(after.owned().contains_key(a));
    }
}

/// The bytes of entry `i` of the directory at `d`.
pub(in crate::bucket) open spec fn entry_set(d: int, i: int) -> Set<nat> {
    Set::<nat>::range(entry_spec(d, i) as nat, (entry_spec(d, i) + ENTRY) as nat)
}

/// A directory whose page is kept but for entry `l` lists the same entries, with entry `l`
/// what its bytes now say.
pub(in crate::bucket) proof fn lemma_table_kept<M>(after: &Store<M>, before: &Store<M>, d: int, skip: Set<nat>, l: int)
    requires
        directory_ok(before, d),
        page_kept(after, before, d, skip),
        skip == entry_set(d, l) || skip == Set::<nat>::empty(),
        0 <= l,
    ensures
        word_of(after, d) == word_of(before, d),
        forall|i: int| 0 <= i < count_of(word_of(before, d)) && (skip == Set::<nat>::empty() || i != l)
            ==> #[trigger] entry_in(after, d, i) == entry_in(before, d, i),
{
    assert(bytes_of(after.owned(), d as nat, 4) =~= bytes_of(before.owned(), d as nat, 4)) by {
        assert forall|k: int| 0 <= k < 4 implies #[trigger] bytes_of(after.owned(), d as nat, 4)[k] == bytes_of(before.owned(), d as nat, 4)[k] by {
            assert(!skip.contains((d + k) as nat));
        }
    }
    assert forall|i: int| 0 <= i < count_of(word_of(before, d)) && (skip == Set::<nat>::empty() || i != l)
        implies #[trigger] entry_in(after, d, i) == entry_in(before, d, i) by {
        let at = entry_spec(d, i);
        assert(bytes_of(after.owned(), at as nat, ENTRY as nat) =~= bytes_of(before.owned(), at as nat, ENTRY as nat)) by {
            assert forall|k: int| 0 <= k < ENTRY implies #[trigger] bytes_of(after.owned(), at as nat, ENTRY as nat)[k]
                == bytes_of(before.owned(), at as nat, ENTRY as nat)[k] by {
                assert(!skip.contains((at + k) as nat));
            }
        }
    }
}

/// Rewriting entry `l` of directory `r` of a right hub, its directory pages otherwise kept,
/// rewrites that leaf's entry and nothing else of the hub's shape.
pub(in crate::bucket) proof fn lemma_hub_entry<M>(after: &Store<M>, before: &Store<M>, top: int, count: int, width: int, at: (int, int), e: Entry)
    requires
        hub_ok(before, top, count, width),
        0 <= at.0 < tables(before, top).len(),
        0 <= at.1 < tables(before, top)[at.0].len(),
        entry_fits(e),
        page_kept(after, before, directory_of(before, top, at.0), entry_set(directory_of(before, top, at.0), at.1)),
        bytes_of(after.owned(), entry_spec(directory_of(before, top, at.0), at.1) as nat, ENTRY as nat) == entry_bytes(e),
        forall|r: int| 0 <= r < tables(before, top).len() && r != at.0
            ==> page_kept(after, before, #[trigger] directory_of(before, top, r), Set::empty()),
        level_of(word_of(before, top)) == 1 ==> page_kept(after, before, top, Set::empty()),
    ensures
        word_of(after, top) == word_of(before, top),
        tables(after, top) == tables(before, top).update(at.0, tables(before, top)[at.0].update(at.1, e)),
        hub_leaves(after, top) == hub_leaves(before, top).update(flat_at(tables(before, top), at.0) + at.1, e),
        flat_at(tables(after, top), at.0) == flat_at(tables(before, top), at.0),
        forall|r: int| 0 <= r < tables(before, top).len() ==> #[trigger] directory_of(after, top, r) == directory_of(before, top, r),
        level_of(word_of(before, top)) == 1 ==> table(after, top) == table(before, top),
{
    let (r, l) = at;
    let ts = tables(before, top);
    let d = directory_of(before, top, r);
    lemma_directory(before, top, count, width, r);
    lemma_table_kept(after, before, d, entry_set(d, l), l);
    lemma_entry(e);
    assert(entry_in(after, d, l) == e);
    assert(table(after, d) =~= table(before, d).update(l, e));
    if level_of(word_of(before, top)) == 0 {
        assert(word_of(after, top) == word_of(before, top));
        assert(tables(after, top) =~= ts.update(r, ts[r].update(l, e)));
    } else {
        lemma_table_kept(after, before, top, Set::empty(), 0);
        assert(table(after, top) =~= table(before, top));
        assert forall|k: int| 0 <= k < ts.len() implies #[trigger] tables(after, top)[k] == ts.update(r, ts[r].update(l, e))[k] by {
            if k != r {
                lemma_directory(before, top, count, width, k);
                lemma_table_kept(after, before, directory_of(before, top, k), Set::empty(), 0);
                assert(table(after, directory_of(before, top, k)) =~= table(before, directory_of(before, top, k)));
            }
        }
        assert(tables(after, top) =~= ts.update(r, ts[r].update(l, e)));
    }
    lemma_flat_update(ts, r, l, e);
}

/// A leaf whose page is kept holds the same edges, and is still right.
pub(in crate::bucket) proof fn lemma_leaf_kept<M>(after: &Store<M>, before: &Store<M>, e: Entry, width: int)
    requires
        leaf_ok(before, e, width),
        page_kept(after, before, e.leaf as int, Set::empty()),
    ensures
        leaf_edges(after, e, width) == leaf_edges(before, e, width),
        leaf_ok(after, e, width),
{
    let n = e.sorted + e.tail;
    lemma_leaf(width, n as int);
    let arrays = leaf_arrays(e.leaf, width);
    assert forall|x: nat| arrays.0 <= x < arrays.0 + 4 * n implies #[trigger] after.owned()[x] == before.owned()[x] by {
        assert(!Set::<nat>::empty().contains(x));
    }
    assert forall|x: nat| arrays.1 <= x < arrays.1 + width * n implies #[trigger] after.owned()[x] == before.owned()[x] by {
        assert(!Set::<nat>::empty().contains(x));
    }
    lemma_same_edges(after, before, arrays, n as int, width);
    assert forall|a: nat| e.leaf <= a < e.leaf + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(!Set::<nat>::empty().contains(a));
        assert(after.owned()[a] == before.owned()[a]);
    }
    assert forall|k: int| 0 <= k < e.sorted implies #[trigger] word_of(after, e.leaf + 4 * k) == word_of(before, e.leaf + 4 * k) by {
        assert(bytes_of(after.owned(), (e.leaf + 4 * k) as nat, 4) =~= bytes_of(before.owned(), (e.leaf + 4 * k) as nat, 4)) by {
            assert forall|j: int| 0 <= j < 4 implies #[trigger] bytes_of(after.owned(), (e.leaf + 4 * k) as nat, 4)[j]
                == bytes_of(before.owned(), (e.leaf + 4 * k) as nat, 4)[j] by {
                assert(!Set::<nat>::empty().contains((e.leaf + 4 * k + j) as nat));
            }
        }
    }
}

/// Where the hub's pages are among [`hub_pages`]: the top first, then a root's directories, then
/// the leaves.
pub(in crate::bucket) proof fn lemma_pages<M>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
    ensures
        ({
            let (pages, ts) = (hub_pages(store, top), tables(store, top));
            let below = if level_of(word_of(store, top)) == 0 { 0 } else { ts.len() as int };
            &&& pages.len() == 1 + below + hub_leaves(store, top).len()
            &&& pages[0] == top
            &&& forall|r: int| 0 <= r < ts.len() ==> #[trigger] directory_of(store, top, r)
                == pages[if level_of(word_of(store, top)) == 0 { 0 } else { 1 + r }]
            &&& forall|i: int| 0 <= i < hub_leaves(store, top).len() ==> #[trigger] hub_leaves(store, top)[i].leaf
                == pages[1 + below + i]
        }),
{
    lemma_tables(store, top, count, width);
}

/// What [`lemma_leaf_rewrite`] asks of `after`: the leaf of `path` and its entry rewritten to
/// `e`, every other page of the hub kept.
pub(super) open spec fn rewrote_leaf<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry) -> bool {
    &&& hub_ok(before, hub.0, hub.1, hub.2)
    &&& path_ok(before, hub.0, path)
    &&& e.leaf == entry_in(before, path.directory as int, path.leaf as int).leaf
    &&& entry_fits(e)
    &&& page_kept(after, before, path.directory as int, entry_set(path.directory as int, path.leaf as int))
    &&& bytes_of(after.owned(), entry_spec(path.directory as int, path.leaf as int) as nat, ENTRY as nat) == entry_bytes(e)
    &&& forall|i: int| 0 <= i < hub_pages(before, hub.0).len() && hub_pages(before, hub.0)[i] != path.directory
        && hub_pages(before, hub.0)[i] != e.leaf ==> page_kept(after, before, #[trigger] hub_pages(before, hub.0)[i], Set::empty())
    &&& after.owned().dom() == before.owned().dom()
}

/// The shape of a hub whose leaf of `path` was rewritten: the same pages and directories, the
/// leaf's entry replaced, and every other leaf kept.
/// The directories of a hub whose leaf of `path` was rewritten ([`rewrote_leaf`]): the same, but
/// the leaf's entry.
pub(super) proof fn lemma_rewrite_tables<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
    requires
        rewrote_leaf(after, before, hub, path, e),
    ensures
        forall|k: int| 0 <= k < tables(before, hub.0).len() ==> {
            &&& #[trigger] directory_of(after, hub.0, k) == directory_of(before, hub.0, k)
            &&& word_of(after, directory_of(before, hub.0, k)) == word_of(before, directory_of(before, hub.0, k))
            &&& tables(after, hub.0)[k] == table(after, directory_of(before, hub.0, k))
        },
        tables(after, hub.0).len() == tables(before, hub.0).len(),
        word_of(after, hub.0) == word_of(before, hub.0),
        level_of(word_of(before, hub.0)) == 1 ==> table(after, hub.0) == table(before, hub.0),
        tables(after, hub.0) == tables(before, hub.0).update(path_r(path), tables(before, hub.0)[path_r(path)].update(path.leaf as int, e)),
        hub_leaves(after, hub.0) == hub_leaves(before, hub.0).update(path_pos(before, hub.0, path), e),
        flat_at(tables(after, hub.0), path_r(path)) == flat_at(tables(before, hub.0), path_r(path)),
{
    let (top, count, width) = hub;
    let (ts, pages) = (tables(before, top), hub_pages(before, top));
    let (r, l, d) = (path_r(path), path.leaf as int, path.directory as int);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, width, path);
    lemma_pages(before, top, count, width);
    lemma_tables(before, top, count, width);
    let dir_index = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + r };
    assert(pages[dir_index] == d);
    assert forall|k: int| 0 <= k < ts.len() && k != r implies page_kept(after, before, #[trigger] directory_of(before, top, k), Set::empty()) by {
        let ki = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + k };
        assert(pages[ki] == directory_of(before, top, k));
    }
    if level_of(word_of(before, top)) == 1 {
        assert(pages[0] == top);
    }
    lemma_hub_entry(after, before, top, count, width, (r, l), e);
    assert forall|k: int| 0 <= k < ts.len() implies {
        &&& #[trigger] directory_of(after, top, k) == directory_of(before, top, k)
        &&& word_of(after, directory_of(before, top, k)) == word_of(before, directory_of(before, top, k))
        &&& tables(after, top)[k] == table(after, directory_of(before, top, k))
    } by {
        lemma_directory(before, top, count, width, k);
        let dk = directory_of(before, top, k);
        if k != r {
            lemma_table_kept(after, before, dk, Set::empty(), 0);
        } else {
            lemma_table_kept(after, before, dk, entry_set(d, l), l);
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_rewrite_shape<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
    requires
        rewrote_leaf(after, before, hub, path, e),
    ensures
        ({
            let (top, count, width) = hub;
            let (pos, leaves) = (path_pos(before, top, path), hub_leaves(before, top));
            &&& 0 <= pos < leaves.len()
            &&& hub_leaves(after, top) == leaves.update(pos, e)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& word_of(after, top) == word_of(before, top)
            &&& path_ok(after, top, path)
            &&& path_pos(after, top, path) == pos
            &&& forall|i: int| 0 <= i < leaves.len() && i != pos ==> {
                &&& #[trigger] leaf_edges(after, leaves[i], width) == leaf_edges(before, leaves[i], width)
                &&& leaf_ok(after, leaves[i], width)
            }
            &&& forall|k: int| 0 <= k < tables(before, top).len() ==> {
                &&& #[trigger] directory_of(after, top, k) == directory_of(before, top, k)
                &&& word_of(after, directory_of(before, top, k)) == word_of(before, directory_of(before, top, k))
                &&& tables(after, top)[k] == table(after, directory_of(before, top, k))
            }
            &&& tables(after, top).len() == tables(before, top).len()
            &&& level_of(word_of(before, top)) == 1 ==> table(after, top) == table(before, top)
            &&& tables(after, top) == tables(before, top).update(path_r(path), tables(before, top)[path_r(path)].update(path.leaf as int, e))
        }),
{
    let (top, count, width) = hub;
    let (ts, pages, leaves) = (tables(before, top), hub_pages(before, top), hub_leaves(before, top));
    let (r, l, d) = (path_r(path), path.leaf as int, path.directory as int);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, width, path);
    lemma_pages(before, top, count, width);
    lemma_tables(before, top, count, width);
    let below = if level_of(word_of(before, top)) == 0 { 0 } else { ts.len() as int };
    let dir_index = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + r };
    assert(pages[dir_index] == d && pages[1 + below + pos] == e.leaf);
    lemma_rewrite_tables(after, before, hub, path, e);
    assert forall|i: int| 0 <= i < leaves.len() && i != pos implies {
        &&& #[trigger] leaf_edges(after, leaves[i], width) == leaf_edges(before, leaves[i], width)
        &&& leaf_ok(after, leaves[i], width)
    } by {
        assert(pages[1 + below + i] == leaves[i].leaf);
        lemma_leaf_kept(after, before, leaves[i], width);
    }
    lemma_directory(before, top, count, width, r);
    assert(hub_pages(after, top) =~= pages);
    assert(directory_of(after, top, r) == d);
    assert(word_of(after, d) == word_of(before, d));
    assert(path_ok(after, top, path));
}

/// The edges, fences and targets of a hub whose leaf `pos` was replaced by `e`, every other
/// leaf's edges kept.
pub(in crate::bucket) proof fn lemma_rewrite_edges<M>(after: &Store<M>, before: &Store<M>, top: int, width: int, pos: int, e: Entry)
    requires
        0 <= pos < hub_leaves(before, top).len(),
        hub_leaves(after, top) == hub_leaves(before, top).update(pos, e),
        forall|i: int| 0 <= i < hub_leaves(before, top).len() && i != pos
            ==> #[trigger] leaf_edges(after, hub_leaves(before, top)[i], width) == leaf_edges(before, hub_leaves(before, top)[i], width),
    ensures
        hub_edges(after, top, width).to_multiset().add(leaf_edges(before, hub_leaves(before, top)[pos], width).to_multiset())
            == hub_edges(before, top, width).to_multiset().add(leaf_edges(after, e, width).to_multiset()),
        hub_edges(after, top, width).len() + leaf_edges(before, hub_leaves(before, top)[pos], width).len()
            == hub_edges(before, top, width).len() + leaf_edges(after, e, width).len(),
        hub_targets(after, top, width) == hub_targets(before, top, width).update(pos, leaf_edges(after, e, width).map_values(|x: (u32, Seq<u8>)| x.0)),
        hub_fences(after, top) == hub_fences(before, top).update(pos, e.fence),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let leaves = hub_leaves(before, top);
    let edges = leaves.map_values(|x: Entry| leaf_edges(before, x, width));
    let edges2 = hub_leaves(after, top).map_values(|x: Entry| leaf_edges(after, x, width));
    assert(edges2 =~= edges.update(pos, leaf_edges(after, e, width)));
    lemma_flat_multiset(edges, pos, leaf_edges(after, e, width));
    let (m2, m0, me, mb) = (
        hub_edges(after, top, width).to_multiset(),
        leaf_edges(before, leaves[pos], width).to_multiset(),
        leaf_edges(after, e, width).to_multiset(),
        hub_edges(before, top, width).to_multiset(),
    );
    assert(m2.add(m0).len() == mb.add(me).len());
    assert(hub_targets(after, top, width) =~= hub_targets(before, top, width).update(pos, leaf_edges(after, e, width).map_values(|x: (u32, Seq<u8>)| x.0)));
    assert(hub_fences(after, top) =~= hub_fences(before, top).update(pos, e.fence));
}

/// Rewriting the leaf of `path` and its entry, every other page of a right hub kept, leaves it
/// right if the new leaf is and the fences are right for it: its edges change only by that
/// leaf's.
pub(super) proof fn lemma_leaf_rewrite<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
    requires
        rewrote_leaf(after, before, hub, path, e),
        leaf_ok(after, e, hub.2),
        fenced(
            hub_fences(before, hub.0).update(path_pos(before, hub.0, path), e.fence),
            hub_targets(before, hub.0, hub.2).update(path_pos(before, hub.0, path), leaf_edges(after, e, hub.2).map_values(|x: (u32, Seq<u8>)| x.0)),
        ),
        path_r(path) > 0 && path.leaf == 0 ==> e.fence == entry_in(before, path.directory as int, 0).fence,
    ensures
        ({
            let (top, count, width) = hub;
            let pos = path_pos(before, top, path);
            let e0 = hub_leaves(before, top)[pos];
            &&& hub_leaves(after, top) == hub_leaves(before, top).update(pos, e)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& path_ok(after, top, path)
            &&& path_pos(after, top, path) == pos
            &&& hub_ok(after, top, count - leaf_edges(before, e0, width).len() + leaf_edges(after, e, width).len(), width)
            &&& hub_edges(after, top, width).to_multiset().add(leaf_edges(before, e0, width).to_multiset())
                == hub_edges(before, top, width).to_multiset().add(leaf_edges(after, e, width).to_multiset())
        }),
{
    reveal(root_ok);
    let (top, count, width) = hub;
    let pos = path_pos(before, top, path);
    lemma_rewrite_shape(after, before, hub, path, e);
    lemma_rewrite_edges(after, before, top, width, pos, e);
    let leaves2 = hub_leaves(after, top);
    assert forall|i: int| 0 <= i < leaves2.len() implies leaf_ok(after, #[trigger] leaves2[i], width) by {
        if i != pos {
            assert(leaves2[i] == hub_leaves(before, top)[i]);
            assert(leaf_edges(after, hub_leaves(before, top)[i], width) == leaf_edges(before, hub_leaves(before, top)[i], width));
        } else {
            assert(leaves2[i] == e);
        }
    }
    let r = path_r(path);
    lemma_directory(before, top, count, width, r);
    if level_of(word_of(before, top)) == 1 {
        assert forall|k: int| 0 <= k < count_of(word_of(after, top)) implies {
            let dk = #[trigger] table(after, top)[k].leaf as int;
            &&& directory_ok(after, dk)
            &&& level_of(word_of(after, dk)) == 0
            &&& k > 0 ==> table(after, top)[k].fence == table(after, dk)[0].fence
        } by {
            lemma_directory(before, top, count, width, k);
            let dk = directory_of(before, top, k);
            assert(directory_of(after, top, k) == dk);
            if k == r && path.leaf == 0 {
                assert(table(after, dk)[0] == e);
            } else if k == r {
                assert(table(after, dk)[0] == table(before, dk)[0]);
            } else {
                assert(tables(after, top)[k] == tables(before, top)[k]);
            }
        }
        assert(fences_ascend(after, top, count_of(word_of(after, top)) as int)) by {
            assert forall|a: int, b: int| 0 <= a <= b < count_of(word_of(after, top)) implies
                #[trigger] fence_of(after, top, a) <= #[trigger] fence_of(after, top, b) by {
                lemma_root(before, top, count, width);
                lemma_fence(after, top, a);
                lemma_fence(after, top, b);
                lemma_fence(before, top, a);
                lemma_fence(before, top, b);
            }
        }
    }
}

/// Whether `a` is in one of the pages at `pages`.
pub(in crate::bucket) open spec fn in_pages(pages: Seq<int>, a: int) -> bool {
    exists|i: int| 0 <= i < pages.len() && #[trigger] pages[i] <= a < pages[i] + PAGE
}

/// `after` holds the graph's bytes `before` holds, as they were outside the hub's pages.
pub(in crate::bucket) open spec fn hub_frame<M>(after: &Store<M>, before: &Store<M>, top: int) -> bool {
    &&& after.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, top), a as int)
        ==> after.owned()[a] == before.owned()[a]
}

/// Two aligned pages that share a byte are the same page.
pub(in crate::bucket) proof fn lemma_page_apart(p: int, q: int, a: int)
    requires
        p % PAGE as int == 0,
        q % PAGE as int == 0,
        p <= a < p + PAGE,
        q <= a < q + PAGE,
    ensures
        p == q,
{
    assert(p == q) by (nonlinear_arith)
        requires p % 4096 == 0, q % 4096 == 0, p <= a < p + 4096, q <= a < q + 4096;
}

/// Every page of a right hub is aligned, the graph's, and below the top of memory.
pub(in crate::bucket) proof fn lemma_page_ok<M>(store: &Store<M>, top: int, count: int, width: int, i: int)
    requires
        hub_ok(store, top, count, width),
        0 <= i < hub_pages(store, top).len(),
    ensures
        page_ok(store, hub_pages(store, top)[i]),
{
    lemma_pages(store, top, count, width);
    let (pages, ts) = (hub_pages(store, top), tables(store, top));
    let below = if level_of(word_of(store, top)) == 0 { 0 } else { ts.len() as int };
    if i >= 1 + below {
        assert(hub_leaves(store, top)[i - 1 - below].leaf == pages[i]);
        assert(leaf_ok(store, hub_leaves(store, top)[i - 1 - below], width));
    } else if i >= 1 {
        lemma_directory(store, top, count, width, i - 1);
        assert(directory_of(store, top, i - 1) == pages[i]);
    }
}

/// What a write to one leaf and its entry leaves of `before`: its bytes changed only in the
/// page at `leaf` and in entry `l` of the directory at `d`, which now spells `e`.
pub(in crate::bucket) open spec fn touched_leaf<M>(after: &Store<M>, before: &Store<M>, at: (int, int, int), e: Entry) -> bool {
    let (leaf, d, l) = at;
    &&& after.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(leaf <= a < leaf + PAGE)
        && !entry_set(d, l).contains(a) ==> after.owned()[a] == before.owned()[a]
    &&& bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) == entry_bytes(e)
}

/// A write to just the leaf of `path` and its entry rewrites the leaf in the sense of
/// [`lemma_leaf_rewrite`] and keeps the graph outside the hub's pages.
pub(super) proof fn lemma_touched_leaf<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        path_ok(before, hub.0, path),
        e.leaf == entry_in(before, path.directory as int, path.leaf as int).leaf,
        entry_fits(e),
        touched_leaf(after, before, (e.leaf as int, path.directory as int, path.leaf as int), e),
    ensures
        rewrote_leaf(after, before, hub, path, e),
        hub_frame(after, before, hub.0),
{
    let (top, count, width) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let (pages, ts) = (hub_pages(before, top), tables(before, top));
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, width, path);
    lemma_pages(before, top, count, width);
    lemma_directory(before, top, count, width, path_r(path));
    let below = if level_of(word_of(before, top)) == 0 { 0 } else { ts.len() as int };
    let di = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + path_r(path) };
    let li = 1 + below + pos;
    assert(pages[di] == d && pages[li] == e.leaf);
    assert(di != li);
    assert(d != e.leaf);
    assert(entry_spec(d, l) + ENTRY <= d + PAGE);
    assert forall|a: nat| d <= a < d + PAGE && !entry_set(d, l).contains(a)
        implies after.owned().contains_key(a) && #[trigger] after.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
        if e.leaf <= a < e.leaf + PAGE {
            lemma_page_apart(d, e.leaf as int, a as int);
        }
    }
    assert forall|i: int| 0 <= i < pages.len() && pages[i] != d && pages[i] != e.leaf
        implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, top, count, width, i);
        assert forall|a: nat| pages[i] <= a < pages[i] + PAGE && !Set::<nat>::empty().contains(a)
            implies after.owned().contains_key(a) && #[trigger] after.owned()[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            if e.leaf <= a < e.leaf + PAGE {
                lemma_page_apart(pages[i], e.leaf as int, a as int);
            }
            if entry_set(d, l).contains(a) {
                lemma_page_apart(pages[i], d, a as int);
            }
        }
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(pages, a as int)
        implies after.owned()[a] == before.owned()[a] by {
        if e.leaf <= a < e.leaf + PAGE {
            assert(pages[li] <= a < pages[li] + PAGE);
        }
        if entry_set(d, l).contains(a) {
            assert(pages[di] <= a < pages[di] + PAGE);
        }
    }
}

/// An entry read from a directory fits its bytes.
pub(in crate::bucket) proof fn lemma_entry_in_fits<M>(store: &Store<M>, d: int, i: int)
    ensures
        entry_fits(entry_in(store, d, i)),
{
    let bytes = bytes_of(store.owned(), entry_spec(d, i) as nat, ENTRY as nat);
    let x = u32_of(bytes.subrange(4, 8)) as int;
    assert((x * 4096) % 4096 == 0 && (x * 4096) / 4096 == x) by (nonlinear_arith)
        requires 0 <= x <= u32::MAX;
}

/// A leaf's page holds none of its entry's bytes.
pub(super) proof fn lemma_leaf_apart<M>(store: &Store<M>, hub: (int, int, int), path: Path)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
    ensures
        forall|a: nat| entry_in(store, path.directory as int, path.leaf as int).leaf <= a
            < entry_in(store, path.directory as int, path.leaf as int).leaf + PAGE
            ==> !#[trigger] entry_set(path.directory as int, path.leaf as int).contains(a),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let leaf = entry_in(store, d, l).leaf;
    let r = path_r(path);
    let pos = path_pos(store, top, path);
    lemma_path(store, top, count, w, path);
    lemma_pages(store, top, count, w);
    let below = if level_of(word_of(store, top)) == 0 { 0 } else { tables(store, top).len() as int };
    let di = if level_of(word_of(store, top)) == 0 { 0 } else { 1 + r };
    if level_of(word_of(store, top)) == 1 {
        lemma_directory(store, top, count, w, r);
    }
    assert(hub_pages(store, top)[di] == d && hub_pages(store, top)[1 + below + pos] == leaf);
    assert(d != leaf);
    lemma_page_ok(store, top, count, w, di);
    assert(leaf_ok(store, entry_in(store, d, l), w));
    assert(entry_spec(d, l) + ENTRY <= d + PAGE);
    assert forall|a: nat| leaf <= a < leaf + PAGE implies !#[trigger] entry_set(d, l).contains(a) by {
        if entry_set(d, l).contains(a) {
            lemma_page_apart(d, leaf as int, a as int);
        }
    }
}

/// The fence of entry `i` of a directory is the word that starts it.
pub(in crate::bucket) proof fn lemma_fence<M>(store: &Store<M>, d: int, i: int)
    requires
        store.owns(entry_spec(d, i), ENTRY as int),
        entry_spec(d, i) >= 0,
    ensures
        entry_in(store, d, i).fence == fence_of(store, d, i),
{
    let bytes = bytes_of(store.owned(), entry_spec(d, i) as nat, ENTRY as nat);
    assert(bytes.subrange(0, 4) =~= bytes_of(store.owned(), entry_spec(d, i) as nat, 4));
}

/// A leaf's arrays fit its page: edge `i` below its capacity has its target and value in it.
pub(in crate::bucket) proof fn lemma_leaf(width: int, i: int)
    requires
        0 <= width <= MAX_WIDTH,
        0 <= i <= leaf_cap_of(width),
    ensures
        1 <= leaf_cap_of(width) <= 1024,
        4 * leaf_cap_of(width) + width * i <= PAGE,
        4 * i <= 4 * leaf_cap_of(width),
{
    let cap = leaf_cap_of(width);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(PAGE as int, 4 + width);
    assert(4 * cap + width * i <= PAGE && 1 <= cap <= 1024) by (nonlinear_arith)
        requires PAGE == (4 + width) * cap + PAGE as int % (4 + width), 0 <= PAGE as int % (4 + width) < 4 + width,
            0 <= width <= 16, 0 <= i <= cap, PAGE == 4096;
}


/// No edge of the leaf of `e` is one `want` admits for `target`.
pub(in crate::bucket) open spec fn lacks_wanted<M>(store: &Store<M>, e: Entry, width: int, want: Want<'_>, target: u32) -> bool {
    forall|i: int| 0 <= i < e.sorted + e.tail ==> !want.admits(#[trigger] leaf_edges(store, e, width)[i], target)
}

/// A leaf holding an edge `want` admits for `target` holds `target`.
pub(in crate::bucket) proof fn lemma_wanted_targets<M>(store: &Store<M>, top: int, width: int, want: Want<'_>, target: u32, m: int)
    requires
        0 <= m < hub_leaves(store, top).len(),
        !lacks_wanted(store, hub_leaves(store, top)[m], width, want, target),
    ensures
        hub_targets(store, top, width)[m].contains(target),
{
    let e = hub_leaves(store, top)[m];
    let i = choose|i: int| 0 <= i < e.sorted + e.tail && want.admits(#[trigger] leaf_edges(store, e, width)[i], target);
    let ts = hub_targets(store, top, width)[m];
    assert(ts[i] == leaf_edges(store, e, width)[i].0);
}

/// The leaf of `e` holds a run of its edges.
pub(in crate::bucket) proof fn lemma_leaf_arrays<M>(store: &Store<M>, e: Entry, width: int)
    requires
        leaf_ok(store, e, width),
    ensures
        arrays_wf(store, leaf_arrays(e.leaf, width), e.sorted + e.tail, width),
{
    lemma_leaf(width, e.sorted + e.tail);
}

/// The index of the path's directory in [`tables`].
pub(super) open spec fn path_r(p: Path) -> int {
    match p.root {
        None => 0,
        Some(x) => x.1 as int,
    }
}

/// The index of the path's leaf among the hub's leaves.
pub(super) open spec fn path_pos<M>(store: &Store<M>, top: int, p: Path) -> int {
    flat_at(tables(store, top), path_r(p)) + p.leaf
}

/// The path names a leaf of the hub under `top`.
pub(super) open spec fn path_ok<M>(store: &Store<M>, top: int, p: Path) -> bool {
    &&& 0 <= path_r(p) < tables(store, top).len()
    &&& p.directory == directory_of(store, top, path_r(p))
    &&& p.leaves == count_of(word_of(store, p.directory as int))
    &&& p.leaf < p.leaves
    &&& match p.root {
        None => level_of(word_of(store, top)) == 0,
        Some(x) => level_of(word_of(store, top)) == 1 && x.0 == top && x.2 == count_of(word_of(store, top)),
    }
}

/// A right hub has a directory per [`tables`] entry, and its leaves are theirs.
pub(in crate::bucket) proof fn lemma_tables<M>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
    ensures
        tables(store, top).len() == if level_of(word_of(store, top)) == 0 { 1 } else { count_of(word_of(store, top)) as int },
        flat_at(tables(store, top), tables(store, top).len() as int) == hub_leaves(store, top).len(),
        flat_at(tables(store, top), 0) == 0,
{
    let ts = tables(store, top);
    assert(ts.take(ts.len() as int) =~= ts);
    assert(ts.take(0) =~= Seq::<Seq<Entry>>::empty());
}

/// The path names leaf [`path_pos`] of the hub, whose entry is in its directory.
pub(super) proof fn lemma_path<M>(store: &Store<M>, top: int, count: int, width: int, p: Path)
    requires
        hub_ok(store, top, count, width),
        path_ok(store, top, p),
    ensures
        0 <= path_pos(store, top, p) < hub_leaves(store, top).len(),
        hub_leaves(store, top)[path_pos(store, top, p)] == entry_in(store, p.directory as int, p.leaf as int),
        store.owns(entry_spec(p.directory as int, p.leaf as int), ENTRY as int),
        entry_spec(p.directory as int, p.leaf as int) + ENTRY <= u64::MAX,
{
    lemma_directory(store, top, count, width, path_r(p));
}

/// A path whose directory entries are the last with fences not above `target` leads where
/// `target` belongs.
pub(super) proof fn lemma_path_to<M>(store: &Store<M>, hub: (int, int, int), path: Path, target: u32)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
        path.leaf == 0 || fence_of(store, path.directory as int, path.leaf as int) <= target,
        forall|j: int| path.leaf < j < path.leaves ==> #[trigger] fence_of(store, path.directory as int, j) > target,
        path.root matches Some(x) ==> {
            &&& (x.1 == 0 || fence_of(store, hub.0, x.1 as int) <= target)
            &&& forall|j: int| x.1 < j < x.2 ==> #[trigger] fence_of(store, hub.0, j) > target
        },
    ensures
        leaf_for(hub_fences(store, hub.0), target, path_pos(store, hub.0, path)),
{
    let (t, count, width) = hub;
    let (ts, fences) = (tables(store, t), hub_fences(store, t));
    let r = path_r(path);
    let (directory, leaf, leaves) = (path.directory, path.leaf, path.leaves);
    lemma_tables(store, t, count, width);
    lemma_directory(store, t, count, width, r);
    if level_of(word_of(store, t)) == 1 {
        lemma_root(store, t, count, width);
    }
    let pos = path_pos(store, t, path);
    let fa = flat_at(ts, r);
    assert(hub_leaves(store, t)[fa + leaf] == entry_in(store, directory as int, leaf as int));
    if leaf == 0 && r > 0 {
        assert(hub_leaves(store, t)[fa + 0] == entry_in(store, directory as int, 0));
    }
    assert forall|j: int| pos < j < fences.len() implies #[trigger] fences[j] > target by {
        if j < fa + leaves {
            assert(hub_leaves(store, t)[fa + (j - fa)] == entry_in(store, directory as int, j - fa));
        } else {
            lemma_directory(store, t, count, width, r + 1);
            let fb = flat_at(ts, r + 1);
            assert(hub_leaves(store, t)[fb + 0] == entry_in(store, directory_of(store, t, r + 1), 0));
            assert(fences[fb] <= fences[j]);
            assert(fence_of(store, t, r + 1) == fences[fb]);
        }
    }
}

/// Some path of the hub under `top` names entry `entry` of the directory at `directory`.
pub(in crate::bucket) closed spec fn leads_to<M>(store: &Store<M>, top: int, directory: u64, entry: u32) -> bool {
    exists|p: Path| #[trigger] path_ok(store, top, p) && p.directory == directory && p.leaf == entry
}

/// A path leads to its entry.
pub(super) proof fn lemma_leads_to<M>(store: &Store<M>, top: int, p: Path)
    requires
        path_ok(store, top, p),
    ensures
        leads_to(store, top, p.directory, p.leaf),
{
}

/// The path to an entry some path leads to.
pub(super) proof fn lemma_path_of<M>(store: &Store<M>, top: int, directory: u64, entry: u32) -> (p: Path)
    requires
        leads_to(store, top, directory, entry),
    ensures
        path_ok(store, top, p),
        p.directory == directory,
        p.leaf == entry,
{
    choose|p: Path| #[trigger] path_ok(store, top, p) && p.directory == directory && p.leaf == entry
}

/// An element of one of `seqs` is in their flattening, and only those are.
pub(in crate::bucket) proof fn lemma_flat_has<A>(seqs: Seq<Seq<A>>, x: A)
    ensures
        seqs.flatten().contains(x) <==> exists|i: int| 0 <= i < seqs.len() && #[trigger] seqs[i].contains(x),
    decreases seqs.len(),
{
    if seqs.len() > 0 {
        let rest = seqs.drop_first();
        lemma_flat_has(rest, x);
        assert(seqs.flatten() == seqs[0] + rest.flatten());
        if seqs.flatten().contains(x) {
            let k = choose|k: int| 0 <= k < seqs.flatten().len() && seqs.flatten()[k] == x;
            if k < seqs[0].len() {
                assert(seqs[0][k] == x);
                assert(seqs[0].contains(x));
            } else {
                assert(rest.flatten()[k - seqs[0].len()] == x);
                assert(rest.flatten().contains(x));
                let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest[i].contains(x);
                assert(seqs[i + 1] == rest[i]);
            }
        }
        if exists|i: int| 0 <= i < seqs.len() && #[trigger] seqs[i].contains(x) {
            let i = choose|i: int| 0 <= i < seqs.len() && #[trigger] seqs[i].contains(x);
            let j = choose|j: int| 0 <= j < seqs[i].len() && seqs[i][j] == x;
            if i == 0 {
                assert(seqs.flatten()[j] == x);
            } else {
                assert(rest[i - 1] == seqs[i]);
                assert(rest.flatten().contains(x));
                let k = choose|k: int| 0 <= k < rest.flatten().len() && rest.flatten()[k] == x;
                assert(seqs.flatten()[seqs[0].len() + k] == x);
            }
        }
    }
}

} // verus!
