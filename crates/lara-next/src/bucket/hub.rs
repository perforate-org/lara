//! Hub buckets: 4 KiB leaves under a directory page of fences.
//!
//! A leaf is `[targets; L][values; L]` with `L = 4096 / (4 + width)`: a sorted part, then an
//! unsorted tail of up to [`TAIL`] edges, merged into the sorted part when it fills. The
//! directory lists the leaves in order, each with its fence (no target of the leaf is below it,
//! and none of a later leaf is below the later fence), its page, and its sorted and tail counts.
//! A leaf that fills splits in half, or, when it is the last and the new target is past all of
//! it, gets a new leaf after it. Copies of a target equal to a fence can stay in the leaf before
//! it.
//!
//! A directory lists up to [`DIRECTORY_MAX`] leaves. When one fills, it splits in half under a
//! root page, which lists directories the same way (each with the fence of its first leaf); a
//! directory page's third byte is its level, 0 for leaves and 1 for directories.

use super::fence::entry_for;
#[cfg(verus_keep_ghost)]
use super::fence::{
    fence_of, fenced, fences_ascend, leaf_for, lemma_fewer_keeps, lemma_insert_keeps,
    lemma_permute_keeps, lemma_walk_finds,
};
#[cfg(verus_keep_ghost)]
use super::merge::{
    ascending, by_target, copied, holds, in_order, indices, key_of, lemma_key, lemma_map_multiset,
    named,
};
use super::run::{append_at, remove_at};
#[cfg(verus_keep_ghost)]
use super::run::{
    kept_outside, lemma_read_key, lemma_same_edges, lemma_zip, run_edges, run_of, vals_of, zip,
};
use super::search::{lower_bound, word};
#[cfg(verus_keep_ghost)]
use super::search::{run_ascending, word_of};
use super::{
    Bucket, DIRECTORY_HEADER, DIRECTORY_MAX, ENTRY, Scratch, Spot, TAIL, TAIL_ROOM, Tier, index,
    merge, page_of, shift,
};
#[cfg(verus_keep_ghost)]
use super::{page_spec, records_kept};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::Width;
use crate::le;
#[cfg(verus_keep_ghost)]
use crate::le::{lemma_u32, u16_bytes, u16_of, u32_bytes, u32_of, window};
use crate::store::{Class, PAGE, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, lemma_inside, lemma_outside, owned, placed_map};
use alloc::vec::Vec;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// How many entries a directory whose header word is `word` lists.
pub(super) open spec fn count_of(word: u32) -> u32 {
    word & 0xFFFF
}

/// The level of a directory whose header word is `word`.
pub(super) open spec fn level_of(word: u32) -> u8 {
    ((word >> 16) & 0xFF) as u8
}

/// Where entry `i` of the directory at `directory` is.
pub(super) open spec fn entry_spec(directory: int, i: int) -> int {
    directory + DIRECTORY_HEADER + ENTRY * i
}

/// The entry `bytes` spell.
pub(super) open spec fn entry_of(bytes: Seq<u8>) -> Entry {
    Entry {
        fence: u32_of(bytes.subrange(0, 4)),
        leaf: (u32_of(bytes.subrange(4, 8)) * PAGE) as u64,
        sorted: u16_of(bytes.subrange(8, 10)) as u32,
        tail: u16_of(bytes.subrange(10, 12)) as u32,
    }
}

/// The bytes of entry `e`.
pub(super) open spec fn entry_bytes(e: Entry) -> Seq<u8> {
    u32_bytes(e.fence) + u32_bytes(page_spec(e.leaf)) + u16_bytes(e.sorted as u16) + u16_bytes(e.tail as u16)
}

/// Entry `i` of the directory at `directory`, as the store holds it.
pub(super) open spec fn entry_in<M>(store: &Store<M>, directory: int, i: int) -> Entry {
    entry_of(bytes_of(store.owned(), entry_spec(directory, i) as nat, ENTRY as nat))
}


/// How many edges a leaf holds with values of `width` bytes.
pub(super) open spec fn leaf_cap_of(width: int) -> int {
    PAGE as int / (4 + width)
}

/// The arrays of the leaf at `leaf` with values of `width` bytes: its targets, then its values.
pub(super) open spec fn leaf_arrays(leaf: u64, width: int) -> (u64, u64) {
    (leaf, (leaf + 4 * leaf_cap_of(width)) as u64)
}

/// The edges the leaf of `e` holds, with values of `width` bytes: its sorted part, then its tail.
pub(super) open spec fn leaf_edges<M>(store: &Store<M>, e: Entry, width: int) -> Seq<(u32, Seq<u8>)> {
    run_edges(store, leaf_arrays(e.leaf, width), e.sorted + e.tail, width)
}

/// The leaf of `e` is the graph's page, holds at most a leaf of edges and a tail of at most
/// [`TAIL`], and its sorted part ascends.
pub(super) open spec fn leaf_ok<M>(store: &Store<M>, e: Entry, width: int) -> bool {
    &&& 0 <= width <= MAX_WIDTH
    &&& e.leaf % PAGE == 0
    &&& store.owns(e.leaf as int, PAGE as int)
    &&& e.leaf + PAGE <= u64::MAX
    &&& e.sorted + e.tail <= leaf_cap_of(width)
    &&& e.tail <= TAIL
    &&& run_ascending(store, e.leaf as int, e.sorted as int)
}

/// The target of edge `k` of a leaf is the word at its place in the targets.
pub(super) proof fn lemma_leaf_word<M>(store: &Store<M>, e: Entry, width: int)
    ensures
        forall|k: int| 0 <= k < e.sorted + e.tail
            ==> #[trigger] leaf_edges(store, e, width)[k].0 == word_of(store, e.leaf + 4 * k),
{
}

/// The entries of the directory at `d`.
pub(super) open spec fn table<M>(store: &Store<M>, d: int) -> Seq<Entry> {
    Seq::new(count_of(word_of(store, d)) as nat, |i: int| entry_in(store, d, i))
}

/// The leaf entries of the hub under `top`, by directory.
pub(super) open spec fn tables<M>(store: &Store<M>, top: int) -> Seq<Seq<Entry>> {
    if level_of(word_of(store, top)) == 0 {
        seq![table(store, top)]
    } else {
        table(store, top).map_values(|e: Entry| table(store, e.leaf as int))
    }
}

/// The leaf entries of the hub under `top`, in order.
pub(super) open spec fn hub_leaves<M>(store: &Store<M>, top: int) -> Seq<Entry> {
    tables(store, top).flatten()
}

/// The fences of the hub's leaves, in order.
pub(super) open spec fn hub_fences<M>(store: &Store<M>, top: int) -> Seq<u32> {
    hub_leaves(store, top).map_values(|e: Entry| e.fence)
}

/// The targets of each of the hub's leaves, in order.
pub(super) open spec fn hub_targets<M>(store: &Store<M>, top: int, width: int) -> Seq<Seq<u32>> {
    hub_leaves(store, top).map_values(|e: Entry| leaf_edges(store, e, width).map_values(|x: (u32, Seq<u8>)| x.0))
}

/// The edges of the hub under `top`, with values of `width` bytes: each leaf's in order.
pub(super) open spec fn hub_edges<M>(store: &Store<M>, top: int, width: int) -> Seq<(u32, Seq<u8>)> {
    hub_leaves(store, top).map_values(|e: Entry| leaf_edges(store, e, width)).flatten()
}

/// The page at `p` is the graph's.
pub(super) open spec fn page_ok<M>(store: &Store<M>, p: int) -> bool {
    &&& 0 <= p
    &&& p % PAGE as int == 0
    &&& store.owns(p, PAGE as int)
    &&& p + PAGE <= u64::MAX
}

/// The directory at `d` is a page of the graph's listing between one and [`DIRECTORY_MAX`]
/// entries.
pub(super) open spec fn directory_ok<M>(store: &Store<M>, d: int) -> bool {
    &&& page_ok(store, d)
    &&& 1 <= count_of(word_of(store, d)) <= DIRECTORY_MAX
}

/// The pages of the hub under `top`: its top, the directories under a root, then its leaves.
pub(super) open spec fn hub_pages<M>(store: &Store<M>, top: int) -> Seq<int> {
    let below = if level_of(word_of(store, top)) == 0 {
        Seq::empty()
    } else {
        table(store, top).map_values(|e: Entry| e.leaf as int)
    };
    seq![top] + below + hub_leaves(store, top).map_values(|e: Entry| e.leaf as int)
}

/// The hub under `top` holds `count` edges with values of `width` bytes: its pages are the
/// graph's and apart, its directories list one or more entries, a root's fences are its
/// directories' first, every leaf is right, and the fences are right for the leaves.
pub(super) open spec fn hub_ok<M>(store: &Store<M>, top: int, count: int, width: int) -> bool {
    &&& 0 <= width <= MAX_WIDTH
    &&& directory_ok(store, top)
    &&& level_of(word_of(store, top)) <= 1
    &&& level_of(word_of(store, top)) == 1 ==> forall|r: int| 0 <= r < count_of(word_of(store, top)) ==> {
        let d = #[trigger] table(store, top)[r].leaf as int;
        &&& directory_ok(store, d)
        &&& level_of(word_of(store, d)) == 0
        &&& r > 0 ==> table(store, top)[r].fence == table(store, d)[0].fence
    }
    &&& level_of(word_of(store, top)) == 1 ==> fences_ascend(store, top, count_of(word_of(store, top)) as int)
    &&& forall|i: int| 0 <= i < hub_leaves(store, top).len() ==> leaf_ok(store, #[trigger] hub_leaves(store, top)[i], width)
    &&& forall|i: int, j: int| 0 <= i < j < hub_pages(store, top).len() ==> #[trigger] hub_pages(store, top)[i] != #[trigger] hub_pages(store, top)[j]
    &&& fenced(hub_fences(store, top), hub_targets(store, top, width))
    &&& count == hub_edges(store, top, width).len()
}

/// Leaf `l` of directory `r` is leaf `flat_at(tables, r) + l` of them all.
pub(super) open spec fn flat_at(tables: Seq<Seq<Entry>>, r: int) -> int {
    tables.take(r).flatten().len() as int
}

/// Leaf `l` of directory `r` is at `flat_at(tables, r) + l` of them all, and the directories
/// before and after it hold the leaves before and after.
pub(super) proof fn lemma_flat(tables: Seq<Seq<Entry>>, r: int, l: int)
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
proof fn lemma_flat_push<A>(tables: Seq<Seq<A>>, r: int)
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
proof fn lemma_flat_prefix<A>(tables: Seq<Seq<A>>, r: int)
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
pub(super) open spec fn directory_of<M>(store: &Store<M>, top: int, r: int) -> int {
    if level_of(word_of(store, top)) == 0 { top } else { table(store, top)[r].leaf as int }
}

/// What a right hub's directory `r` holds: its entries are the leaves from [`flat_at`] on, the
/// graph's, with fences that ascend.
pub(super) proof fn lemma_directory<M>(store: &Store<M>, top: int, count: int, width: int, r: int)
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
pub(super) proof fn lemma_flat_mono<A>(tables: Seq<Seq<A>>, a: int, b: int)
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
pub(super) proof fn lemma_root<M>(store: &Store<M>, top: int, count: int, width: int)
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
pub(super) proof fn lemma_flat_update<A>(tables: Seq<Seq<A>>, r: int, l: int, x: A)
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
pub(super) proof fn lemma_flat_multiset<A>(seqs: Seq<Seq<A>>, i: int, x: Seq<A>)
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
pub(super) open spec fn entry_fits(e: Entry) -> bool {
    &&& e.leaf % PAGE == 0
    &&& e.leaf / PAGE <= u32::MAX
    &&& e.sorted <= u16::MAX
    &&& e.tail <= u16::MAX
}

/// An entry that fits reads back from its bytes as itself.
pub(super) proof fn lemma_entry(e: Entry)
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
pub(super) open spec fn page_kept<M>(after: &Store<M>, before: &Store<M>, p: int, skip: Set<nat>) -> bool {
    forall|a: nat| p <= a < p + PAGE && !skip.contains(a)
        ==> after.owned().contains_key(a) && #[trigger] after.owned()[a] == before.owned()[a]
}

/// The bytes of entry `i` of the directory at `d`.
pub(super) open spec fn entry_set(d: int, i: int) -> Set<nat> {
    Set::<nat>::range(entry_spec(d, i) as nat, (entry_spec(d, i) + ENTRY) as nat)
}

/// A directory whose page is kept but for entry `l` lists the same entries, with entry `l`
/// what its bytes now say.
proof fn lemma_table_kept<M>(after: &Store<M>, before: &Store<M>, d: int, skip: Set<nat>, l: int)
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
pub(super) proof fn lemma_hub_entry<M>(after: &Store<M>, before: &Store<M>, top: int, count: int, width: int, at: (int, int), e: Entry)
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
pub(super) proof fn lemma_leaf_kept<M>(after: &Store<M>, before: &Store<M>, e: Entry, width: int)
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
pub(super) proof fn lemma_pages<M>(store: &Store<M>, top: int, count: int, width: int)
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
spec fn rewrote_leaf<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry) -> bool {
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
proof fn lemma_rewrite_shape<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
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
    assert forall|k: int| 0 <= k < ts.len() && k != r implies page_kept(after, before, #[trigger] directory_of(before, top, k), Set::empty()) by {
        let ki = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + k };
        assert(pages[ki] == directory_of(before, top, k));
    }
    if level_of(word_of(before, top)) == 1 {
        assert(pages[0] == top);
    }
    lemma_hub_entry(after, before, top, count, width, (r, l), e);
    assert forall|i: int| 0 <= i < leaves.len() && i != pos implies {
        &&& #[trigger] leaf_edges(after, leaves[i], width) == leaf_edges(before, leaves[i], width)
        &&& leaf_ok(after, leaves[i], width)
    } by {
        assert(pages[1 + below + i] == leaves[i].leaf);
        lemma_leaf_kept(after, before, leaves[i], width);
    }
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
    assert(hub_pages(after, top) =~= pages);
    assert(directory_of(after, top, r) == d);
    assert(word_of(after, d) == word_of(before, d));
    assert(path_ok(after, top, path));
}

/// The edges, fences and targets of a hub whose leaf `pos` was replaced by `e`, every other
/// leaf's edges kept.
proof fn lemma_rewrite_edges<M>(after: &Store<M>, before: &Store<M>, top: int, width: int, pos: int, e: Entry)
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
proof fn lemma_leaf_rewrite<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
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
pub(super) open spec fn in_pages(pages: Seq<int>, a: int) -> bool {
    exists|i: int| 0 <= i < pages.len() && #[trigger] pages[i] <= a < pages[i] + PAGE
}

/// `after` holds the graph's bytes `before` holds, as they were outside the hub's pages.
pub(super) open spec fn hub_frame<M>(after: &Store<M>, before: &Store<M>, top: int) -> bool {
    &&& after.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, top), a as int)
        ==> after.owned()[a] == before.owned()[a]
}

/// Two aligned pages that share a byte are the same page.
pub(super) proof fn lemma_page_apart(p: int, q: int, a: int)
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
proof fn lemma_page_ok<M>(store: &Store<M>, top: int, count: int, width: int, i: int)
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
spec fn touched_leaf<M>(after: &Store<M>, before: &Store<M>, at: (int, int, int), e: Entry) -> bool {
    let (leaf, d, l) = at;
    &&& after.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(leaf <= a < leaf + PAGE)
        && !entry_set(d, l).contains(a) ==> after.owned()[a] == before.owned()[a]
    &&& bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) == entry_bytes(e)
}

/// A write to just the leaf of `path` and its entry rewrites the leaf in the sense of
/// [`lemma_leaf_rewrite`] and keeps the graph outside the hub's pages.
proof fn lemma_touched_leaf<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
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
proof fn lemma_entry_in_fits<M>(store: &Store<M>, d: int, i: int)
    ensures
        entry_fits(entry_in(store, d, i)),
{
    let bytes = bytes_of(store.owned(), entry_spec(d, i) as nat, ENTRY as nat);
    let x = u32_of(bytes.subrange(4, 8)) as int;
    assert((x * 4096) % 4096 == 0 && (x * 4096) / 4096 == x) by (nonlinear_arith)
        requires 0 <= x <= u32::MAX;
}

/// The entry of a leaf after an edge to `t` joins its tail: one more in the tail, and the fence
/// lowered to `t` for a directory's first leaf.
spec fn tail_grown(e: Entry, t: u32, first: bool) -> Entry {
    Entry {
        tail: (e.tail + 1) as u32,
        fence: if first && t < e.fence { t } else { e.fence },
        ..e
    }
}

/// What [`lemma_tail_put`] asks: the leaf of `path` with `edge` written after its `n` edges, then
/// its entry rewritten to [`tail_grown`].
spec fn tail_put<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, edge: (u32, Seq<u8>)) -> bool {
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let n = e0.sorted + e0.tail;
    let arrays = leaf_arrays(e0.leaf, w);
    &&& hub_ok(before, top, count, w)
    &&& path_ok(before, top, path)
    &&& edge.1.len() == w
    &&& n < leaf_cap_of(w)
    &&& e0.tail < TAIL
    &&& leaf_for(hub_fences(before, top), edge.0, path_pos(before, top, path))
    &&& run_of(mid, arrays.0 as int, n + 1) == run_of(before, arrays.0 as int, n).insert(n, edge.0)
    &&& vals_of(mid, arrays.1 as int, n + 1, w) == vals_of(before, arrays.1 as int, n, w).insert(n, edge.1)
    &&& kept_outside(mid.owned(), before.owned(), arrays, n + 1, w)
    &&& after.owned() == placed_map(mid.owned(), entry_spec(d, l), entry_bytes(tail_grown(e0, edge.0, l == 0)))
}

/// The leaf of a [`tail_put`]: right, holding its edges and then `edge`, and the only page
/// written but for its entry.
proof fn lemma_tail_leaf<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, edge: (u32, Seq<u8>))
    requires
        tail_put(after, mid, before, hub, path, edge),
    ensures
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            let e = tail_grown(e0, edge.0, l == 0);
            &&& entry_fits(e)
            &&& leaf_ok(after, e, hub.2)
            &&& leaf_edges(after, e, hub.2) == leaf_edges(before, e0, hub.2).push(edge)
            &&& touched_leaf(after, before, (e.leaf as int, d, l), e)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = tail_grown(e0, edge.0, l == 0);
    let n = e0.sorted + e0.tail;
    let arrays = leaf_arrays(e0.leaf, w);
    let pos = path_pos(before, top, path);
    let r = path_r(path);
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    lemma_entry(e);
    lemma_leaf(w, n + 1);
    assert(leaf_ok(before, e0, w));
    lemma_pages(before, top, count, w);
    let below = if level_of(word_of(before, top)) == 0 { 0 } else { tables(before, top).len() as int };
    let di = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + r };
    if level_of(word_of(before, top)) == 1 {
        lemma_directory(before, top, count, w, r);
    }
    assert(hub_pages(before, top)[di] == d && hub_pages(before, top)[1 + below + pos] == e0.leaf);
    assert(d != e0.leaf);
    lemma_page_ok(before, top, count, w, di);
    assert(entry_spec(d, l) + ENTRY <= d + PAGE);
    assert forall|a: nat| e0.leaf <= a < e0.leaf + PAGE implies !entry_set(d, l).contains(a) by {
        if entry_set(d, l).contains(a) {
            lemma_page_apart(d, e0.leaf as int, a as int);
        }
    }
    assert forall|x: nat| arrays.0 <= x < arrays.0 + 4 * (n + 1) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + PAGE);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    assert forall|x: nat| arrays.1 <= x < arrays.1 + w * (n + 1) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + PAGE);
        assert(before.owned().dom().contains(x));
        assert(!entry_set(d, l).contains(x));
    }
    lemma_same_edges(after, mid, arrays, n + 1, w);
    lemma_zip(run_of(before, arrays.0 as int, n), vals_of(before, arrays.1 as int, n, w), n, edge);
    assert(leaf_edges(after, e, w) =~= leaf_edges(before, e0, w).push(edge));
    assert(run_of(after, arrays.0 as int, n + 1) =~= run_of(mid, arrays.0 as int, n + 1)) by {
        assert forall|k: int| 0 <= k < n + 1 implies #[trigger] run_of(after, arrays.0 as int, n + 1)[k] == run_of(mid, arrays.0 as int, n + 1)[k] by {
            assert(run_edges(after, arrays, n + 1, w)[k] == run_edges(mid, arrays, n + 1, w)[k]);
        }
    }
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] word_of(after, e.leaf + 4 * a) <= #[trigger] word_of(after, e.leaf + 4 * b) by {
        assert(run_of(after, arrays.0 as int, n + 1)[a] == run_of(before, arrays.0 as int, n)[a]);
        assert(run_of(after, arrays.0 as int, n + 1)[b] == run_of(before, arrays.0 as int, n)[b]);
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(e.leaf <= a < e.leaf + PAGE)
        && !entry_set(d, l).contains(a) implies after.owned()[a] == before.owned()[a] by {
        assert(!(arrays.0 <= a < arrays.0 + 4 * (n + 1)));
        assert(!(arrays.1 <= a < arrays.1 + w * (n + 1)));
    }
    lemma_entry(e);
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(mid.owned(), entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
}

/// The fences stay right when `t` joins leaf `k`, where it belongs, whose fence `t` lowers only
/// when `k` is a directory's first leaf, and so (when `t` is below it) the hub's first.
proof fn lemma_tail_fences(fences: Seq<u32>, targets: Seq<Seq<u32>>, t: u32, k: int, first: bool)
    requires
        fenced(fences, targets),
        leaf_for(fences, t, k),
        k == 0 ==> first,
    ensures
        ({
            let f = if first && t < fences[k] { t } else { fences[k] };
            &&& fenced(fences.update(k, f), targets.update(k, targets[k].push(t)))
            &&& k > 0 ==> f == fences[k]
        }),
{
    lemma_insert_keeps(fences, targets, t, k);
    if k == 0 && t < fences[0] {
        assert(fences.update(0, t) == fences.update(k, t));
    } else {
        assert(fences =~= fences.update(k, fences[k]));
    }
}

/// After a [`tail_put`] the hub is right and holds one more edge, `edge`.
proof fn lemma_tail_put<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, edge: (u32, Seq<u8>))
    requires
        tail_put(after, mid, before, hub, path, edge),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            &&& hub_ok(after, top, count + 1, w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset().insert(edge)
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& path_ok(after, top, path)
            &&& entry_in(after, d, l) == tail_grown(entry_in(before, d, l), edge.0, l == 0)
        }),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = tail_grown(e0, edge.0, l == 0);
    let pos = path_pos(before, top, path);
    let r = path_r(path);
    lemma_tail_leaf(after, mid, before, hub, path, edge);
    lemma_path(before, top, count, w, path);
    lemma_directory(before, top, count, w, r);
    if r > 0 {
        lemma_directory(before, top, count, w, r - 1);
    }
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    let old_edges = leaf_edges(before, e0, w);
    assert(fences[pos] == e0.fence);
    lemma_tail_fences(fences, targets, edge.0, pos, l == 0);
    assert(targets[pos] == old_edges.map_values(|x: (u32, Seq<u8>)| x.0));
    assert(leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0) =~= targets[pos].push(edge.0));
    lemma_touched_leaf(after, before, hub, path, e);
    lemma_leaf_rewrite(after, before, hub, path, e);
    lemma_entry(e);
    let (m2, m0, mo) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), old_edges.to_multiset());
    assert(leaf_edges(after, e, w).to_multiset() == mo.insert(edge));
    assert(m2 =~= m0.insert(edge)) by {
        assert forall|x: (u32, Seq<u8>)| #[trigger] m2.count(x) == m0.insert(edge).count(x) by {
            assert(m2.add(mo).count(x) == m0.add(mo.insert(edge)).count(x));
        }
    }
}

/// The entry of a leaf whose tail merged into its sorted part.
spec fn merged_entry(e: Entry) -> Entry {
    Entry { sorted: (e.sorted + e.tail) as u32, tail: 0, ..e }
}

/// Index `k` of a leaf whose tail merged from `start` on, in `order`: the edge it held before.
spec fn merged_index(order: Seq<usize>, start: int, k: int) -> int {
    if k < start { k } else { order[k - start] as int }
}

/// The tail of a leaf whose targets `bytes` were read, its `n - s` entries from `s` on sorted:
/// each holds the target at the index it names, and they name `s..n` once each.
proof fn lemma_tail_named(bytes: Seq<u8>, run: (int, int), tail0: Seq<(u32, usize)>, tail: Seq<(u32, usize)>)
    requires
        0 <= run.0 <= run.1 <= usize::MAX,
        tail0 == Seq::new((run.1 - run.0) as nat, |j: int| (key_of(bytes, run.0 + j), (run.0 + j) as usize)),
        tail.to_multiset() == tail0.to_multiset(),
    ensures
        tail.len() == run.1 - run.0,
        forall|k: int| 0 <= k < tail.len() ==> run.0 <= #[trigger] tail[k].1 < run.1 && tail[k].0 == key_of(bytes, tail[k].1 as int),
        named(tail, run.1 - run.0).to_multiset() == indices(run.0, run.1).to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let (s, n) = run;
    assert(tail.to_multiset().len() == tail0.len());
    assert forall|k: int| 0 <= k < tail.len() implies run.0 <= #[trigger] tail[k].1 < run.1 && tail[k].0 == key_of(bytes, tail[k].1 as int) by {
        assert(tail.contains(tail[k]));
        assert(tail0.to_multiset().count(tail[k]) > 0);
        assert(tail0.contains(tail[k]));
    }
    lemma_map_multiset(tail, tail0, |e: (u32, usize)| e.1);
    assert(named(tail, n - s) =~= tail.map_values(|e: (u32, usize)| e.1));
    assert(tail0.map_values(|e: (u32, usize)| e.1) =~= indices(s, n));
}

/// The indices a merge copies are the leaf's.
proof fn lemma_order_below(order: Seq<usize>, run: (int, int, int), tail: Seq<(u32, usize)>)
    requires
        0 <= run.0 <= run.1 <= run.2,
        tail.len() == run.2 - run.1,
        forall|k: int| 0 <= k < tail.len() ==> #[trigger] tail[k].1 < run.2,
        order.to_multiset() == indices(run.0, run.1).to_multiset().add(named(tail, run.2 - run.1).to_multiset()),
    ensures
        forall|p: int| 0 <= p < order.len() ==> #[trigger] order[p] < run.2,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (start, s, n) = run;
    let names = named(tail, n - s);
    assert forall|p: int| 0 <= p < order.len() implies #[trigger] order[p] < n by {
        let x = order[p];
        assert(order.contains(x));
        assert(order.to_multiset().count(x) > 0);
        if indices(start, s).to_multiset().count(x) > 0 {
            assert(indices(start, s).contains(x));
            let i = choose|i: int| 0 <= i < indices(start, s).len() && #[trigger] indices(start, s)[i] == x;
        } else {
            assert(names.to_multiset().count(x) > 0);
            assert(names.contains(x));
            let j = choose|j: int| 0 <= j < names.len() && #[trigger] names[j] == x;
            assert(tail[j].1 == x);
        }
    }
}

/// What reading a leaf with a tail and sorting the tail give a merge: the tail's entries name
/// the tail's indices and targets, the targets read are the leaf's, and the values read hold
/// every edge's.
proof fn lemma_tail_read<M>(before: &Store<M>, e0: Entry, w: int, read: (Seq<u8>, Seq<u8>), tails: (Seq<(u32, usize)>, Seq<(u32, usize)>))
    requires
        leaf_ok(before, e0, w),
        ({
            let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
            let (t, v) = leaf_arrays(e0.leaf, w);
            &&& n <= leaf_cap_of(w)
            &&& read.0 == bytes_of(before.owned(), t as nat, (n * 4) as nat)
            &&& read.1.len() == n * w
            &&& w > 0 ==> read.1 == bytes_of(before.owned(), v as nat, (n * w) as nat)
            &&& tails.0 == Seq::new((n - s) as nat, |j: int| (key_of(read.0, s + j), (s + j) as usize))
            &&& tails.1.to_multiset() == tails.0.to_multiset()
        }),
    ensures
        ({
            let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
            let (t, v) = leaf_arrays(e0.leaf, w);
            let tail = tails.1;
            &&& tail.len() == n - s
            &&& forall|k: int| 0 <= k < tail.len() ==> s <= #[trigger] tail[k].1 < n && tail[k].0 == key_of(read.0, tail[k].1 as int)
            &&& named(tail, n - s).to_multiset() == indices(s, n).to_multiset()
            &&& forall|i: int| 0 <= i < n ==> #[trigger] key_of(read.0, i) == word_of(before, e0.leaf + 4 * i)
            &&& read.1 == bytes_of(before.owned(), v as nat, (w * n) as nat)
            &&& forall|k: int| 0 <= k < tail.len() ==> holds(read.1, w, #[trigger] tail[k].1 as int)
            &&& w * s <= w * n
            &&& ascending(read.0, 0, s)
        }),
{
    let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
    let (targets, values) = read;
    lemma_leaf(w, n);
    lemma_tail_named(targets, (s, n), tails.0, tails.1);
    assert(targets.subrange(0, 4 * n) =~= targets);
    assert(w * s <= w * n) by (nonlinear_arith) requires s <= n, 0 <= w;
    assert forall|i: int| 0 <= i < n implies #[trigger] key_of(targets, i) == word_of(before, e0.leaf + 4 * i) by {
        lemma_read_key(targets, before.owned(), e0.leaf as int, 4 * n, i);
    }
    assert forall|a: int, b: int| 0 <= a <= b < s implies #[trigger] key_of(targets, a) <= #[trigger] key_of(targets, b) by {
        assert(key_of(targets, a) == word_of(before, e0.leaf + 4 * a));
        assert(key_of(targets, b) == word_of(before, e0.leaf + 4 * b));
    }
    assert(n * w == w * n && (w == 0 ==> w * n == 0)) by (nonlinear_arith);
    assert(values =~= bytes_of(before.owned(), leaf_arrays(e0.leaf, w).1 as nat, (w * n) as nat));
    assert forall|k: int| 0 <= k < tails.1.len() implies holds(values, w, #[trigger] tails.1[k].1 as int) by {
        let i = tails.1[k].1 as int;
        assert(w * i + w <= w * n) by (nonlinear_arith) requires 0 <= i < n, 0 <= w;
    }
}

/// What a merge's writes are: `out`'s targets written from target `start` of the `n` at
/// `at.0`, and (for `at.2 > 0` bytes a value) its values from value `start` of those at `at.1`.
spec fn merge_wrote(after: Map<nat, u8>, before: Map<nat, u8>, at: (int, int, int), run: (int, int), out: (Seq<u8>, Seq<u8>)) -> bool {
    let (t, v, w) = at;
    let (start, n) = run;
    let wrote = placed_map(before, t + 4 * start, window(out.0, 0, 4 * (n - start)));
    &&& 4 * (n - start) <= out.0.len()
    &&& w * (n - start) <= out.1.len()
    &&& after == if w > 0 { placed_map(wrote, v + w * start, window(out.1, 0, w * (n - start))) } else { wrote }
}

/// The leaf's arrays at `at` after a merge's writes in `order`: each target is the one at its
/// [`merged_index`] before, and the bytes outside the arrays are as they were.
proof fn lemma_merge_targets(after: Map<nat, u8>, before: Map<nat, u8>, at: (int, int, int), run: (int, int), m: (Seq<usize>, Seq<u8>, Seq<u8>))
    requires
        0 <= run.0 <= run.1,
        0 <= at.0,
        0 <= at.2,
        at.0 + 4 * run.1 <= at.1,
        owned(before, at.0, 4 * run.1),
        at.2 > 0 ==> owned(before, at.1, at.2 * run.1),
        m.0.len() == run.1 - run.0,
        forall|p: int| 0 <= p < m.0.len() ==> #[trigger] m.0[p] < run.1,
        copied((m.1, m.2), (bytes_of(before, at.0 as nat, (4 * run.1) as nat), bytes_of(before, at.1 as nat, (at.2 * run.1) as nat)), at.2, m.0),
        merge_wrote(after, before, at, run, (m.1, m.2)),
    ensures
        forall|k: int| 0 <= k < run.1 ==> #[trigger] bytes_of(after, (at.0 + 4 * k) as nat, 4)
            == bytes_of(before, (at.0 + 4 * merged_index(m.0, run.0, k)) as nat, 4),
{
    let (t, v, w) = at;
    let (start, n) = run;
    let (order, out_t, out_v) = m;
    let dt = window(out_t, 0, 4 * (n - start));
    let wrote = placed_map(before, t + 4 * start, dt);
    let tb = bytes_of(before, t as nat, (4 * n) as nat);
    assert(dt.len() == 4 * (n - start));
    assert forall|k: int| 0 <= k < n implies #[trigger] bytes_of(after, (t + 4 * k) as nat, 4)
        == bytes_of(before, (t + 4 * merged_index(order, start, k)) as nat, 4) by {
        if k < start {
            lemma_outside(before, t + 4 * start, dt, t + 4 * k, 4);
        } else {
            let p = k - start;
            let o = order[p] as int;
            lemma_inside(before, t + 4 * start, dt, 4 * p, 4);
            assert(dt.subrange(4 * p, 4 * p + 4) =~= window(out_t, 4 * p, 4));
            assert(window(tb, 4 * o, 4) =~= bytes_of(before, (t + 4 * o) as nat, 4));
            assert(t + 4 * start + 4 * p == t + 4 * k);
        }
        if w > 0 {
            assert(owned(wrote, t + 4 * k, 4));
            lemma_outside(wrote, v + w * start, window(out_v, 0, w * (n - start)), t + 4 * k, 4);
        }
    }
}

/// The values after a merge's writes in `order`: each is the one at its [`merged_index`]
/// before; and the bytes outside the arrays are as they were.
proof fn lemma_merge_values(after: Map<nat, u8>, before: Map<nat, u8>, at: (int, int, int), run: (int, int), m: (Seq<usize>, Seq<u8>, Seq<u8>))
    requires
        0 <= run.0 <= run.1,
        0 <= at.0,
        0 <= at.2,
        at.0 + 4 * run.1 <= at.1,
        owned(before, at.0, 4 * run.1),
        at.2 > 0 ==> owned(before, at.1, at.2 * run.1),
        m.0.len() == run.1 - run.0,
        forall|p: int| 0 <= p < m.0.len() ==> #[trigger] m.0[p] < run.1,
        copied((m.1, m.2), (bytes_of(before, at.0 as nat, (4 * run.1) as nat), bytes_of(before, at.1 as nat, (at.2 * run.1) as nat)), at.2, m.0),
        merge_wrote(after, before, at, run, (m.1, m.2)),
    ensures
        forall|k: int| 0 <= k < run.1 ==> #[trigger] bytes_of(after, (at.1 + at.2 * k) as nat, at.2 as nat)
            == bytes_of(before, (at.1 + at.2 * merged_index(m.0, run.0, k)) as nat, at.2 as nat),
        after.dom() == before.dom(),
        forall|a: nat| #[trigger] before.contains_key(a) && !(at.0 <= a < at.0 + 4 * run.1) && !(at.1 <= a < at.1 + at.2 * run.1)
            ==> after[a] == before[a],
{
    let (t, v, w) = at;
    let (start, n) = run;
    let (order, out_t, out_v) = m;
    let dt = window(out_t, 0, 4 * (n - start));
    let dv = window(out_v, 0, w * (n - start));
    let wrote = placed_map(before, t + 4 * start, dt);
    let vb = bytes_of(before, v as nat, (w * n) as nat);
    assert(dt.len() == 4 * (n - start));
    assert(dv.len() == w * (n - start));
    assert forall|k: int| 0 <= k < n implies #[trigger] bytes_of(after, (v + w * k) as nat, w as nat)
        == bytes_of(before, (v + w * merged_index(order, start, k)) as nat, w as nat) by {
        if w > 0 {
            assert(w * k + w <= w * n && 0 <= w * k) by (nonlinear_arith) requires 0 <= k < n, 0 < w;
            assert(0 <= w * start && w * start + w * (n - start) == w * n) by (nonlinear_arith) requires 0 <= start <= n, 0 < w;
            assert(owned(before, v + w * k, w));
            assert(owned(wrote, v + w * start, w * (n - start)));
            lemma_outside(before, t + 4 * start, dt, v + w * k, w);
            if k < start {
                assert(w * k + w <= w * start) by (nonlinear_arith) requires 0 <= k < start, 0 < w;
                lemma_outside(wrote, v + w * start, dv, v + w * k, w);
            } else {
                let p = k - start;
                let o = order[p] as int;
                assert(w * start + w * p == w * k && w * p + w <= w * (n - start) && 0 <= w * p
                    && w * o + w <= w * n && 0 <= w * o) by (nonlinear_arith)
                    requires p == k - start, start <= k < n, 0 <= o < n, 0 < w;
                lemma_inside(wrote, v + w * start, dv, w * p, w);
                assert(window(out_t, 4 * p, 4) == window(bytes_of(before, t as nat, (4 * n) as nat), 4 * o, 4));
                assert(dv.subrange(w * p, w * p + w) =~= window(out_v, w * p, w));
                assert(window(vb, w * o, w) =~= bytes_of(before, (v + w * o) as nat, w as nat));
            }
        } else {
            assert(bytes_of(after, (v + w * k) as nat, w as nat) =~= bytes_of(before, (v + w * merged_index(order, start, k)) as nat, w as nat));
        }
    }
    assert forall|a: nat| #[trigger] before.contains_key(a) && !(t <= a < t + 4 * n) && !(v <= a < v + w * n)
        implies after[a] == before[a] by {
        if w > 0 {
            assert(w * start + w * (n - start) == w * n) by (nonlinear_arith);
            assert(0 <= w * start) by (nonlinear_arith) requires 0 <= start, 0 < w;
        }
    }
}

/// A leaf whose tail merged: its targets ascend, and it holds the same edges.
proof fn lemma_merged_leaf<M>(after: &Store<M>, before: &Store<M>, e0: Entry, w: int, m: (int, Seq<usize>, Seq<(u32, usize)>))
    requires
        leaf_ok(before, e0, w),
        e0.tail > 0,
        ({
            let (start, order, tail) = m;
            let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
            let (t, v) = leaf_arrays(e0.leaf, w);
            let tb = bytes_of(before.owned(), t as nat, (4 * n) as nat);
            &&& n <= leaf_cap_of(w)
            &&& tail.len() == n - s
            &&& forall|k: int| 0 <= k < tail.len() ==> s <= #[trigger] tail[k].1 < n && tail[k].0 == key_of(tb, tail[k].1 as int)
            &&& named(tail, n - s).to_multiset() == indices(s, n).to_multiset()
            &&& by_target(tail, 0, n - s)
            &&& 0 <= start <= s
            &&& forall|a: int| 0 <= a < start ==> #[trigger] key_of(tb, a) <= tail[0].0
            &&& order.len() == n - start
            &&& in_order(tb, order)
            &&& order.to_multiset() == indices(start, s).to_multiset().add(named(tail, n - s).to_multiset())
            &&& forall|k: int| 0 <= k < n ==> #[trigger] bytes_of(after.owned(), (t + 4 * k) as nat, 4)
                == bytes_of(before.owned(), (t + 4 * merged_index(order, start, k)) as nat, 4)
            &&& forall|k: int| 0 <= k < n ==> #[trigger] bytes_of(after.owned(), (v + w * k) as nat, w as nat)
                == bytes_of(before.owned(), (v + w * merged_index(order, start, k)) as nat, w as nat)
        }),
    ensures
        ({
            let e = merged_entry(e0);
            &&& run_ascending(after, e0.leaf as int, e.sorted as int)
            &&& leaf_edges(after, e, w).to_multiset() == leaf_edges(before, e0, w).to_multiset()
            &&& leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0).to_multiset()
                == leaf_edges(before, e0, w).map_values(|x: (u32, Seq<u8>)| x.0).to_multiset()
        }),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    let (start, order, tail) = m;
    let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
    let (t, v) = leaf_arrays(e0.leaf, w);
    let arrays = leaf_arrays(e0.leaf, w);
    let tb = bytes_of(before.owned(), t as nat, (4 * n) as nat);
    let e = merged_entry(e0);
    lemma_leaf(w, n);
    assert(tb.subrange(0, 4 * n) =~= tb);
    // Every index the merge copied is the sorted part's from `start` or the tail's.
    assert forall|p: int| 0 <= p < order.len() implies {
        ||| start <= #[trigger] order[p] < s
        ||| exists|j: int| 0 <= j < tail.len() && tail[j].1 == order[p]
    } by {
        assert(order.contains(order[p]));
        let x = order[p];
        if !(start <= x < s) {
            assert(indices(start, s).to_multiset().count(x) == 0) by {
                if indices(start, s).contains(x) {
                    let i = choose|i: int| 0 <= i < indices(start, s).len() && #[trigger] indices(start, s)[i] == x;
                }
            }
            assert(order.to_multiset().count(x) > 0);
            assert(named(tail, n - s).to_multiset().count(x) > 0);
            assert(named(tail, n - s).contains(x));
            let j = choose|j: int| 0 <= j < named(tail, n - s).len() && #[trigger] named(tail, n - s)[j] == x;
            assert(tail[j].1 == x);
        }
    }
    let perm = indices(0, start) + order;
    assert forall|k: int| 0 <= k < n implies #[trigger] perm[k] == merged_index(order, start, k) && 0 <= perm[k] < n by {
        if k >= start {
            let p = k - start;
            if !(start <= order[p] < s) {
                let j = choose|j: int| 0 <= j < tail.len() && #[trigger] tail[j].1 == order[p];
            }
        }
    }
    // The words at the leaf's indices are the targets read.
    assert forall|i: int| 0 <= i < n implies #[trigger] key_of(tb, i) == word_of(before, t + 4 * i) by {
        lemma_read_key(tb, before.owned(), t as int, 4 * n, i);
    }
    let old_edges = leaf_edges(before, e0, w);
    let new_edges = leaf_edges(after, e, w);
    let f = |i: usize| old_edges[i as int];
    let g = |i: usize| old_edges[i as int].0;
    assert(new_edges =~= perm.map_values(f)) by {
        assert forall|k: int| 0 <= k < n implies #[trigger] new_edges[k] == perm.map_values(f)[k] by {
            let i = merged_index(order, start, k);
            assert(word_of(after, t + 4 * k) == word_of(before, t + 4 * i));
        }
    }
    assert(indices(0, start) + indices(start, s) + indices(s, n) =~= indices(0, n));
    assert(perm.to_multiset() =~= indices(0, n).to_multiset());
    lemma_map_multiset(perm, indices(0, n), f);
    lemma_map_multiset(perm, indices(0, n), g);
    assert(indices(0, n).map_values(f) =~= old_edges);
    assert(indices(0, n).map_values(g) =~= old_edges.map_values(|x: (u32, Seq<u8>)| x.0));
    assert(new_edges.map_values(|x: (u32, Seq<u8>)| x.0) =~= perm.map_values(g));
    // The merged targets ascend.
    assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] word_of(after, t + 4 * a) <= #[trigger] word_of(after, t + 4 * b) by {
        let (ia, ib) = (merged_index(order, start, a), merged_index(order, start, b));
        assert(word_of(after, t + 4 * a) == key_of(tb, ia));
        assert(word_of(after, t + 4 * b) == key_of(tb, ib));
        if b < start {
            assert(word_of(before, t + 4 * a) <= word_of(before, t + 4 * b));
        } else if a >= start {
            assert(key_of(tb, order[a - start] as int) <= key_of(tb, order[b - start] as int));
        } else if start <= ib < s {
            assert(word_of(before, t + 4 * a) <= word_of(before, t + 4 * ib));
        } else {
            let j = choose|j: int| 0 <= j < tail.len() && #[trigger] tail[j].1 == order[b - start];
            assert(tail[0].0 <= tail[j].0);
        }
    }
}

/// A leaf's page holds none of its entry's bytes.
proof fn lemma_leaf_apart<M>(store: &Store<M>, hub: (int, int, int), path: Path)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
    ensures
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let leaf = entry_in(store, d, l).leaf;
            forall|a: nat| leaf <= a < leaf + PAGE ==> !#[trigger] entry_set(d, l).contains(a)
        }),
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

/// What [`lemma_merge_done`] asks: a merge of the tail of the leaf of `path` wrote `m.3`, its
/// sorted tail `m.2` and order `m.1` from `m.0` on, and the leaf's entry was then rewritten.
spec fn merge_done<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: (int, Seq<usize>, Seq<(u32, usize)>, Map<nat, u8>)) -> bool {
    let (top, count, w) = hub;
    let (start, order, tail, mid) = m;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
    let (t, v) = leaf_arrays(e0.leaf, w);
    let tb = bytes_of(before.owned(), t as nat, (4 * n) as nat);
    &&& hub_ok(before, top, count, w)
    &&& path_ok(before, top, path)
    &&& e0.tail > 0
    &&& tail.len() == n - s
    &&& forall|k: int| 0 <= k < tail.len() ==> s <= #[trigger] tail[k].1 < n && tail[k].0 == key_of(tb, tail[k].1 as int)
    &&& named(tail, n - s).to_multiset() == indices(s, n).to_multiset()
    &&& by_target(tail, 0, n - s)
    &&& 0 <= start <= s
    &&& forall|a: int| 0 <= a < start ==> #[trigger] key_of(tb, a) <= tail[0].0
    &&& order.len() == n - start
    &&& in_order(tb, order)
    &&& order.to_multiset() == indices(start, s).to_multiset().add(named(tail, n - s).to_multiset())
    &&& forall|k: int| 0 <= k < n ==> #[trigger] bytes_of(mid, (t + 4 * k) as nat, 4)
        == bytes_of(before.owned(), (t + 4 * merged_index(order, start, k)) as nat, 4)
    &&& forall|k: int| 0 <= k < n ==> #[trigger] bytes_of(mid, (v + w * k) as nat, w as nat)
        == bytes_of(before.owned(), (v + w * merged_index(order, start, k)) as nat, w as nat)
    &&& mid.dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(t <= a < t + 4 * n) && !(v <= a < v + w * n)
        ==> mid[a] == before.owned()[a]
    &&& after.owned() == placed_map(mid, entry_spec(d, l), entry_bytes(merged_entry(e0)))
}

/// After a merge of a leaf's tail the hub is right, with the same edges and fences.
proof fn lemma_merge_done<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, m: (int, Seq<usize>, Seq<(u32, usize)>, Map<nat, u8>))
    requires
        merge_done(after, before, hub, path, m),
    ensures
        ({
            let (top, count, w) = hub;
            let (d, l) = (path.directory as int, path.leaf as int);
            &&& hub_ok(after, top, count, w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset()
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& hub_fences(after, top) == hub_fences(before, top)
            &&& path_ok(after, top, path)
            &&& entry_in(after, d, l) == merged_entry(entry_in(before, d, l))
        }),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (start, order, tail, mid) = m;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = merged_entry(e0);
    let n = e0.sorted + e0.tail;
    let (t, v) = leaf_arrays(e0.leaf, w);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    lemma_entry(e);
    assert(leaf_ok(before, e0, w));
    lemma_leaf(w, n);
    lemma_leaf_apart(before, hub, path);
    assert(0 <= w * n && t + 4 * n <= v && v + w * n <= e0.leaf + PAGE);
    // The leaf's bytes are the merge's.
    assert forall|k: int| 0 <= k < n implies #[trigger] bytes_of(after.owned(), (t + 4 * k) as nat, 4)
        == bytes_of(before.owned(), (t + 4 * merged_index(order, start, k)) as nat, 4) by {
        assert(bytes_of(after.owned(), (t + 4 * k) as nat, 4) =~= bytes_of(mid, (t + 4 * k) as nat, 4)) by {
            assert forall|i: int| 0 <= i < 4 implies #[trigger] bytes_of(after.owned(), (t + 4 * k) as nat, 4)[i]
                == bytes_of(mid, (t + 4 * k) as nat, 4)[i] by {
                let a = (t + 4 * k + i) as nat;
                assert(!entry_set(d, l).contains(a));
                assert(before.owned().dom().contains(a));
            }
        }
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] bytes_of(after.owned(), (v + w * k) as nat, w as nat)
        == bytes_of(before.owned(), (v + w * merged_index(order, start, k)) as nat, w as nat) by {
        assert(0 <= w * k && w * k + w <= w * n) by (nonlinear_arith) requires 0 <= k < n, 0 <= w;
        assert(bytes_of(after.owned(), (v + w * k) as nat, w as nat) =~= bytes_of(mid, (v + w * k) as nat, w as nat)) by {
            assert forall|i: int| 0 <= i < w implies #[trigger] bytes_of(after.owned(), (v + w * k) as nat, w as nat)[i]
                == bytes_of(mid, (v + w * k) as nat, w as nat)[i] by {
                let a = (v + w * k + i) as nat;
                assert(!entry_set(d, l).contains(a));
                assert(before.owned().dom().contains(a));
            }
        }
    }
    lemma_merged_leaf(after, before, e0, w, (start, order, tail));
    assert(leaf_ok(after, e, w));
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(mid, entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
    assert(touched_leaf(after, before, (e.leaf as int, d, l), e));
    lemma_touched_leaf(after, before, hub, path, e);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    assert(fences[pos] == e0.fence);
    assert(targets[pos] == leaf_edges(before, e0, w).map_values(|x: (u32, Seq<u8>)| x.0));
    lemma_permute_keeps(fences, targets, pos, leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0));
    assert(fences =~= fences.update(pos, e.fence));
    lemma_leaf_rewrite(after, before, hub, path, e);
    assert(hub_fences(after, top) =~= fences);
    let (m2, m0, mo) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), leaf_edges(before, e0, w).to_multiset());
    assert(m2 =~= m0) by {
        assert forall|x: (u32, Seq<u8>)| #[trigger] m2.count(x) == m0.count(x) by {
            assert(m2.add(mo).count(x) == m0.add(mo).count(x));
        }
    }
}

/// `s` without item `i`: a sorted one (below `sorted`) or the last closes the gap, any other
/// takes the last's place.
pub(super) open spec fn removed<A>(s: Seq<A>, i: int, sorted: int) -> Seq<A> {
    if i < sorted || i == s.len() - 1 { s.remove(i) } else { s.update(i, s.last()).drop_last() }
}

/// [`removed`] takes item `i` out of the multiset.
proof fn lemma_removed<A>(s: Seq<A>, i: int, sorted: int)
    requires
        0 <= i < s.len(),
    ensures
        removed(s, i, sorted).to_multiset() == s.to_multiset().remove(s[i]),
        removed(s, i, sorted).len() == s.len() - 1,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    if !(i < sorted || i == s.len() - 1) {
        let u = s.update(i, s.last());
        assert(u.drop_last() =~= u.remove(u.len() - 1));
        assert(u.to_multiset() == s.to_multiset().insert(s.last()).remove(s[i]));
        assert(u.drop_last().to_multiset() == u.to_multiset().remove(s.last()));
        assert(s.to_multiset().count(s[i]) > 0) by {
            assert(s.contains(s[i]));
        }
        assert(u.drop_last().to_multiset() =~= s.to_multiset().remove(s[i]));
    }
}

/// The entry of a leaf without edge `i`.
spec fn removed_entry(e: Entry, i: int) -> Entry {
    if i < e.sorted { Entry { sorted: (e.sorted - 1) as u32, ..e } } else { Entry { tail: (e.tail - 1) as u32, ..e } }
}

/// The leaf's arrays after its last edge took the place of edge `run.1` of its `run.0`.
proof fn lemma_swap_last<M>(after: &Store<M>, before: &Store<M>, arrays: (u64, u64), run: (int, int), w: int)
    requires
        0 <= run.1 < run.0 - 1,
        0 <= w,
        arrays.0 + 4 * run.0 <= arrays.1,
        owned(before.owned(), arrays.0 as int, 4 * run.0),
        w > 0 ==> owned(before.owned(), arrays.1 as int, w * run.0),
        ({
            let (t, v) = (arrays.0 as int, arrays.1 as int);
            let (n, i) = run;
            let o1 = placed_map(before.owned(), t + 4 * i, bytes_of(before.owned(), (t + 4 * (n - 1)) as nat, 4));
            after.owned() == placed_map(o1, v + w * i, bytes_of(o1, (v + w * (n - 1)) as nat, w as nat))
        }),
    ensures
        run_of(after, arrays.0 as int, run.0 - 1)
            == run_of(before, arrays.0 as int, run.0).update(run.1, run_of(before, arrays.0 as int, run.0).last()).drop_last(),
        vals_of(after, arrays.1 as int, run.0 - 1, w)
            == vals_of(before, arrays.1 as int, run.0, w).update(run.1, vals_of(before, arrays.1 as int, run.0, w).last()).drop_last(),
        kept_outside(after.owned(), before.owned(), arrays, run.0, w),
{
    let (t, v) = (arrays.0 as int, arrays.1 as int);
    let (n, i) = run;
    let o0 = before.owned();
    let moved = bytes_of(o0, (t + 4 * (n - 1)) as nat, 4);
    let o1 = placed_map(o0, t + 4 * i, moved);
    let mv = bytes_of(o1, (v + w * (n - 1)) as nat, w as nat);
    assert(0 <= w * i && w * i + w <= w * (n - 1) && w * (n - 1) + w == w * n) by (nonlinear_arith)
        requires 0 <= i < n - 1, 0 <= w;
    assert forall|k: int| 0 <= k < n - 1 implies #[trigger] bytes_of(after.owned(), (t + 4 * k) as nat, 4)
        == bytes_of(o0, (t + 4 * (if k == i { n - 1 } else { k })) as nat, 4) by {
        if w > 0 {
            lemma_outside(o1, v + w * i, mv, t + 4 * k, 4);
        } else {
            assert(mv.len() == 0);
            assert(after.owned() =~= o1);
        }
        if k == i {
            lemma_inside(o0, t + 4 * i, moved, 0, 4);
            assert(moved.subrange(0, 4) =~= moved);
        } else {
            lemma_outside(o0, t + 4 * i, moved, t + 4 * k, 4);
        }
    }
    let (ra, rb) = (run_of(after, t, n - 1), run_of(before, t, n));
    assert(ra =~= rb.update(i, rb.last()).drop_last()) by {
        assert forall|k: int| 0 <= k < n - 1 implies #[trigger] ra[k] == rb.update(i, rb.last()).drop_last()[k] by {
            assert(bytes_of(after.owned(), (t + 4 * k) as nat, 4) == bytes_of(o0, (t + 4 * (if k == i { n - 1 } else { k })) as nat, 4));
        }
    }
    let (va, vb) = (vals_of(after, v, n - 1, w), vals_of(before, v, n, w));
    assert(va =~= vb.update(i, vb.last()).drop_last()) by {
        assert forall|k: int| 0 <= k < n - 1 implies #[trigger] va[k] == vb.update(i, vb.last()).drop_last()[k] by {
            assert(0 <= w * k && w * k + w <= w * (n - 1)) by (nonlinear_arith) requires 0 <= k < n - 1, 0 <= w;
            if w > 0 {
                lemma_outside(o0, t + 4 * i, moved, v + w * k, w);
                if k == i {
                    lemma_outside(o0, t + 4 * i, moved, v + w * (n - 1), w);
                    lemma_inside(o1, v + w * i, mv, 0, w);
                    assert(mv.subrange(0, w) =~= mv);
                } else {
                    assert(w * k + w <= w * i || w * i + w <= w * k) by (nonlinear_arith) requires k != i, 0 <= k, 0 <= i, 0 < w;
                    lemma_outside(o1, v + w * i, mv, v + w * k, w);
                }
            } else {
                assert(va[k] =~= vb.update(i, vb.last()).drop_last()[k]);
            }
        }
    }
    assert forall|a: nat| #[trigger] o0.contains_key(a) && !(t <= a < t + 4 * n) && !(v <= a < v + w * n)
        implies after.owned()[a] == o0[a] by {
        if w == 0 {
            assert(after.owned() =~= o1);
        }
    }
}

/// What [`lemma_leaf_removed`] asks: the arrays of the leaf of `at.0` without edge `at.1`, then
/// its entry rewritten.
spec fn leaf_removed<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int)) -> bool {
    let (top, count, w) = hub;
    let (path, i) = at;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let n = e0.sorted + e0.tail;
    let (t, v) = leaf_arrays(e0.leaf, w);
    &&& hub_ok(before, top, count, w)
    &&& path_ok(before, top, path)
    &&& 0 <= i < n
    &&& run_of(mid, t as int, n - 1) == removed(run_of(before, t as int, n), i, e0.sorted as int)
    &&& vals_of(mid, v as int, n - 1, w) == removed(vals_of(before, v as int, n, w), i, e0.sorted as int)
    &&& kept_outside(mid.owned(), before.owned(), leaf_arrays(e0.leaf, w), n, w)
    &&& after.owned() == placed_map(mid.owned(), entry_spec(d, l), entry_bytes(removed_entry(e0, i)))
}

/// The leaf after [`leaf_removed`]: right, holding its edges but the one removed, and the only
/// page written but for its entry.
proof fn lemma_removed_leaf<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int))
    requires
        leaf_removed(after, mid, before, hub, at),
    ensures
        ({
            let (path, i) = at;
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            let e = removed_entry(e0, i);
            &&& entry_fits(e)
            &&& leaf_ok(after, e, hub.2)
            &&& leaf_edges(after, e, hub.2) == removed(leaf_edges(before, e0, hub.2), i, e0.sorted as int)
            &&& touched_leaf(after, before, (e.leaf as int, d, l), e)
        }),
{
    let (top, count, w) = hub;
    let (path, i) = at;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = removed_entry(e0, i);
    let (s, n) = (e0.sorted as int, e0.sorted + e0.tail);
    let arrays = leaf_arrays(e0.leaf, w);
    let (t, v) = arrays;
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    lemma_entry(e);
    assert(leaf_ok(before, e0, w));
    lemma_leaf(w, n);
    lemma_leaf_apart(before, hub, path);
    assert(w * (n - 1) <= w * n && 0 <= w * n) by (nonlinear_arith) requires 0 <= w, 1 <= n;
    assert forall|x: nat| t <= x < t + 4 * (n - 1) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + PAGE);
        assert(!entry_set(d, l).contains(x));
        assert(before.owned().dom().contains(x));
    }
    assert forall|x: nat| v <= x < v + w * (n - 1) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
        assert(e0.leaf <= x < e0.leaf + PAGE);
        assert(!entry_set(d, l).contains(x));
        assert(before.owned().dom().contains(x));
    }
    lemma_same_edges(after, mid, arrays, n - 1, w);
    let (ro, vo) = (run_of(before, t as int, n), vals_of(before, v as int, n, w));
    assert(leaf_edges(after, e, w) =~= removed(leaf_edges(before, e0, w), i, s)) by {
        assert(zip(ro, vo) == leaf_edges(before, e0, w));
        assert(leaf_edges(after, e, w) == zip(removed(ro, i, s), removed(vo, i, s)));
    }
    let ra = run_of(after, t as int, n - 1);
    assert(ra =~= run_of(mid, t as int, n - 1)) by {
        assert forall|k: int| 0 <= k < n - 1 implies #[trigger] ra[k] == run_of(mid, t as int, n - 1)[k] by {
            assert(run_edges(after, arrays, n - 1, w)[k] == run_edges(mid, arrays, n - 1, w)[k]);
        }
    }
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] word_of(after, e.leaf + 4 * a) <= #[trigger] word_of(after, e.leaf + 4 * b) by {
        assert(word_of(after, t + 4 * a) == ra[a] && word_of(after, t + 4 * b) == ra[b]);
        if i < s {
            let (a2, b2) = (if a < i { a } else { a + 1 }, if b < i { b } else { b + 1 });
            assert(ra[a] == ro[a2] && ra[b] == ro[b2]);
            assert(word_of(before, t + 4 * a2) <= word_of(before, t + 4 * b2));
        } else {
            assert(ra[a] == ro[a] && ra[b] == ro[b]);
            assert(word_of(before, t + 4 * a) <= word_of(before, t + 4 * b));
        }
    }
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(mid.owned(), entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(e.leaf <= a < e.leaf + PAGE)
        && !entry_set(d, l).contains(a) implies after.owned()[a] == before.owned()[a] by {
        assert(!(t <= a < t + 4 * n));
        assert(!(v <= a < v + w * n));
    }
}

/// After [`leaf_removed`] the hub is right and holds one edge fewer, the one removed.
proof fn lemma_leaf_removed<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), at: (Path, int))
    requires
        leaf_removed(after, mid, before, hub, at),
    ensures
        ({
            let (top, count, w) = hub;
            let (path, i) = at;
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            &&& hub_ok(after, top, count - 1, w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset().remove(leaf_edges(before, e0, w)[i])
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
            &&& path_ok(after, top, path)
            &&& entry_in(after, d, l) == removed_entry(e0, i)
        }),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (path, i) = at;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = removed_entry(e0, i);
    let s = e0.sorted as int;
    let pos = path_pos(before, top, path);
    lemma_removed_leaf(after, mid, before, hub, at);
    lemma_path(before, top, count, w, path);
    lemma_entry(e);
    let old_edges = leaf_edges(before, e0, w);
    let news = leaf_edges(after, e, w).map_values(|x: (u32, Seq<u8>)| x.0);
    let olds = old_edges.map_values(|x: (u32, Seq<u8>)| x.0);
    lemma_removed(old_edges, i, s);
    lemma_removed(olds, i, s);
    assert(news =~= removed(olds, i, s));
    lemma_touched_leaf(after, before, hub, path, e);
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    assert(fences[pos] == e0.fence);
    assert(targets[pos] == olds);
    lemma_fewer_keeps(fences, targets, pos, news);
    assert(fences =~= fences.update(pos, e.fence));
    lemma_leaf_rewrite(after, before, hub, path, e);
    let (m2, m0, mo) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), old_edges.to_multiset());
    let x = old_edges[i];
    assert(mo.count(x) > 0) by {
        assert(old_edges.contains(x));
    }
    assert(m2 =~= m0.remove(x)) by {
        assert forall|y: (u32, Seq<u8>)| #[trigger] m2.count(y) == m0.remove(x).count(y) by {
            assert(m2.add(mo).count(y) == m0.add(mo.remove(x)).count(y));
        }
    }
}

/// The fence of entry `i` of a directory is the word that starts it.
pub(super) proof fn lemma_fence<M>(store: &Store<M>, d: int, i: int)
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
pub(super) proof fn lemma_leaf(width: int, i: int)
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
} // verus!

/// How many edges a leaf holds with values of `width` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
    ensures
        r == leaf_cap_of(width as int),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no `u64::from(usize)` or `u32::try_from(u64)`; both are below 4097"
)]
pub(super) fn leaf_cap(width: usize) -> u32 {
    (PAGE / (4 + width as u64)) as u32
}

/// Where the value of edge `i` of the leaf at `leaf` is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
        leaf + PAGE <= u64::MAX,
        i < leaf_cap_of(width as int),
    ensures
        r == leaf_arrays(leaf, width as int).1 + width * i,
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn value_at(leaf: u64, i: u32, width: usize) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width as int, i as int);
        assert(i * width == width * i) by (nonlinear_arith);
    }
    values_of(leaf, width) + u64::from(i) * width as u64
}

/// Where the values of the leaf at `leaf` start.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
        leaf + PAGE <= u64::MAX,
    ensures
        r == leaf_arrays(leaf, width as int).1,
))]
fn values_of(leaf: u64, width: usize) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width as int, 0);
    }
    leaf + u64::from(leaf_cap(width)) * 4
}

/// How many entries the directory at `directory` lists, and its level.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(directory as int, 4),
    ensures
        r == (count_of(word_of(store, directory as int)), level_of(word_of(store, directory as int))),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u8::try_from(u32)`; the level is masked to 8 bits"
)]
fn header<M: Memory>(store: &Store<M>, directory: u64) -> (u32, u8) {
    let word = word(store, directory);
    (word & 0xFFFF, (word >> 16 & 0xFF) as u8)
}

/// Writes the directory's header: `count` entries of `level`.
fn set_header<M: Memory>(store: &mut Store<M>, directory: u64, count: u32, level: u8) {
    store.write(directory, &(count | u32::from(level) << 16).to_le_bytes());
}

/// Where a leaf's entry is: its directory, the root above that, if any, and its index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
struct Path {
    /// The root, the directory's index in it, and how many it lists.
    root: Option<(u64, u32, u32)>,
    /// The directory listing the leaf.
    directory: u64,
    /// How many leaves the directory lists.
    leaves: u32,
    /// The leaf's index in it.
    leaf: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The index of the path's directory in [`tables`].
spec fn path_r(p: Path) -> int {
    match p.root {
        None => 0,
        Some(x) => x.1 as int,
    }
}

/// The index of the path's leaf among the hub's leaves.
spec fn path_pos<M>(store: &Store<M>, top: int, p: Path) -> int {
    flat_at(tables(store, top), path_r(p)) + p.leaf
}

/// The path names a leaf of the hub under `top`.
spec fn path_ok<M>(store: &Store<M>, top: int, p: Path) -> bool {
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
proof fn lemma_tables<M>(store: &Store<M>, top: int, count: int, width: int)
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
proof fn lemma_path<M>(store: &Store<M>, top: int, count: int, width: int, p: Path)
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
proof fn lemma_path_to<M>(store: &Store<M>, hub: (int, int, int), path: Path, target: u32)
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

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Path {
    /// The path to the leaf where `target` belongs in the hub under `top`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
        requires
            store.wf(),
            hub_ok(store, top as int, count, width),
        ensures
            path_ok(store, top as int, r),
            leaf_for(hub_fences(store, top as int), target, path_pos(store, top as int, r)),
    ))]
    fn to<M: Memory>(store: &Store<M>, top: u64, target: u32) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_tables(store, top as int, count, width);
        }
        let (count_top, level) = header(store, top);
        let (root, directory) = if level == 0 {
            (None, top)
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_root(store, top as int, count, width);
            }
            let r = entry_for(store, top, count_top, target);
            (Some((top, r, count_top)), Entry::read(store, top, r).leaf)
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost r: int = match root {
                None => 0,
                Some(x) => x.1 as int,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_directory(store, top as int, count, width, r);
        }
        let leaves = header(store, directory).0;
        let leaf = entry_for(store, directory, leaves, target);
        let path = Self {
            root,
            directory,
            leaves,
            leaf,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_path_to(store, (top as int, count, width), path, target);
        }
        path
    }

    /// The path to the leaf before, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
        requires
            store.wf(),
            hub_ok(store, top, count, width),
            path_ok(store, top, self),
        ensures
            match r {
                Some(p) => path_ok(store, top, p) && path_pos(store, top, p) == path_pos(store, top, self) - 1,
                None => path_pos(store, top, self) == 0,
            },
    ))]
    fn back<M: Memory>(self, store: &Store<M>) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_tables(store, top, count, width);
        }
        if self.leaf > 0 {
            return Some(Self {
                leaf: self.leaf - 1,
                ..self
            });
        }
        let (root, r, count_top) = self.root?;
        if r == 0 {
            return None;
        }
        let r = r - 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_root(store, top, count, width);
            lemma_directory(store, top, count, width, r as int);
        }
        let directory = Entry::read(store, root, r).leaf;
        let leaves = header(store, directory).0;
        Some(Self {
            root: Some((root, r, count_top)),
            directory,
            leaves,
            leaf: leaves - 1,
        })
    }
}

/// Where directory entry `i` is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        entry_spec(directory as int, i as int) + ENTRY <= u64::MAX,
    ensures
        r == entry_spec(directory as int, i as int),
))]
fn entry_at(directory: u64, i: u32) -> u64 {
    directory + DIRECTORY_HEADER + u64::from(i) * ENTRY
}

/// A directory entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(super) struct Entry {
    /// No target of the leaf is below this.
    pub(in crate::bucket) fence: u32,
    /// The leaf page's offset.
    pub(in crate::bucket) leaf: u64,
    /// Edges in the sorted part.
    pub(in crate::bucket) sorted: u32,
    /// Edges in the tail after it.
    pub(in crate::bucket) tail: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Entry {
    /// Entry `i` of the directory at `directory`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            store.owns(entry_spec(directory as int, i as int), ENTRY as int),
            entry_spec(directory as int, i as int) + ENTRY <= u64::MAX,
        ensures
            r == entry_in(store, directory as int, i as int),
    ))]
    pub(super) fn read<M: Memory>(store: &Store<M>, directory: u64, i: u32) -> Self {
        let mut bytes = [0; 12];
        store.read(entry_at(directory, i), &mut bytes);
        Self::decode(&bytes)
    }

    /// The entry in `bytes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            bytes@.len() == ENTRY,
        ensures
            r == entry_of(bytes@),
    ))]
    pub(super) fn decode(bytes: &[u8]) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(bytes@, 0, 4) == bytes@.subrange(0, 4));
            assert(window(bytes@, 4, 4) == bytes@.subrange(4, 8));
            assert(window(bytes@, 8, 2) == bytes@.subrange(8, 10));
            assert(window(bytes@, 10, 2) == bytes@.subrange(10, 12));
            lemma_u32();
        }
        Self {
            fence: le::u32_at(bytes, 0),
            leaf: u64::from(le::u32_at(bytes, 4)) * PAGE,
            sorted: u32::from(le::u16_at(bytes, 8)),
            tail: u32::from(le::u16_at(bytes, 10)),
        }
    }

    /// The entry's bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.sorted <= u16::MAX,
            self.tail <= u16::MAX,
        ensures
            r@ == entry_bytes(*self),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus has no specification of `u16::try_from(u32)`; both counts fit, as required"
    )]
    fn encode(&self) -> [u8; 12] {
        let mut bytes = [0; 12];
        le::put_u32(&mut bytes, 0, self.fence);
        le::put_u32(&mut bytes, 4, page_of(self.leaf));
        le::put_u16(&mut bytes, 8, self.sorted as u16);
        le::put_u16(&mut bytes, 10, self.tail as u16);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_u32();
            assert(u32_bytes(self.fence).len() == 4 && u32_bytes(page_spec(self.leaf)).len() == 4);
            assert(bytes@ =~= entry_bytes(*self));
        }
        bytes
    }

    /// Writes the entry as entry `i`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(store).owns(entry_spec(directory as int, i as int), ENTRY as int),
            entry_spec(directory as int, i as int) + ENTRY <= u64::MAX,
            self.sorted <= u16::MAX,
            self.tail <= u16::MAX,
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() == old(store).spare(),
            records_kept(final(store), old(store)),
            final(store).owned() == placed_map(old(store).owned(), entry_spec(directory as int, i as int), entry_bytes(*self)),
    ))]
    fn write<M: Memory>(&self, store: &mut Store<M>, directory: u64, i: u32) {
        store.write(entry_at(directory, i), &self.encode());
    }

    /// The leaf page's offset.
    pub(super) const fn leaf(&self) -> u64 {
        self.leaf
    }

    /// How many edges the leaf holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.sorted + self.tail <= u32::MAX,
        ensures
            r == self.sorted + self.tail,
    ))]
    pub(super) const fn len(&self) -> u32 {
        self.sorted + self.tail
    }

    /// How many edges the leaf's sorted part holds.
    pub(super) const fn sorted(&self) -> u32 {
        self.sorted
    }
}

/// Whether the hub under `top` can take a leaf more: its root has room for a directory more.
pub(super) fn has_room<M: Memory>(store: &Store<M>, top: u64) -> bool {
    let (count, level) = header(store, top);
    level == 0 || count < DIRECTORY_MAX
}

/// Where an edge to `target` is in the hub under `top`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_ok(store, top as int, count, width),
    ensures
        match r {
            Some(Spot::Leaf { directory, entry, leaf, index }) => {
                let e = entry_in(store, directory as int, entry as int);
                &&& e.leaf == leaf
                &&& index < e.sorted + e.tail
                &&& leaf_edges(store, e, width)[index as int].0 == target
                &&& exists|i: int| 0 <= i < hub_leaves(store, top as int).len() && #[trigger] hub_leaves(store, top as int)[i] == e
            },
            Some(Spot::Index(_)) => false,
            None => forall|i: int| 0 <= i < hub_leaves(store, top as int).len()
                ==> !(#[trigger] hub_targets(store, top as int, width)[i]).contains(target),
        },
))]
pub(super) fn find<M: Memory>(store: &Store<M>, top: u64, target: u32) -> Option<Spot> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(width));
    let mut path = Path::to(store, top, target);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t = top as int;
        let ghost k = path_pos(store, t, path);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            hub_ok(store, t, count, width),
            t == top,
            path_ok(store, t, path),
            leaf_for(hub_fences(store, t), target, k),
            path_pos(store, t, path) <= k,
            forall|j: int| path_pos(store, t, path) < j <= k ==> {
                &&& hub_fences(store, t)[j] == target
                &&& !(#[trigger] hub_targets(store, t, width)[j]).contains(target)
            },
        decreases path_pos(store, t, path),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_path(store, t, count, width, path);
        }
        let entry = Entry::read(store, path.directory, path.leaf);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pos = path_pos(store, t, path);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width));
        let found = find_in_leaf(store, &entry, target);
        if let Some(index) = found {
            return Some(Spot::Leaf {
                directory: path.directory,
                entry: path.leaf,
                leaf: entry.leaf,
                index,
            });
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let targets = hub_targets(store, t, width);
            assert(targets[pos] =~= leaf_edges(store, entry, width).map_values(|x: (u32, Seq<u8>)| x.0));
            if targets[pos].contains(target) {
                let k2 = choose|k2: int| 0 <= k2 < targets[pos].len() && targets[pos][k2] == target;
                assert(leaf_edges(store, entry, width)[k2].0 == target);
            }
            assert(hub_fences(store, t)[pos] == entry.fence);
        }
        if entry.fence != target {
            #[cfg(verus_keep_ghost)]
            proof! {
                let (fences, targets) = (hub_fences(store, t), hub_targets(store, t, width));
                assert forall|m: int| 0 <= m < hub_leaves(store, t).len() implies !(#[trigger] targets[m]).contains(target) by {
                    if targets[m].contains(target) {
                        lemma_walk_finds(fences, targets, target, k, m);
                        if m < pos {
                            assert(fences[pos] == target);
                        }
                    }
                }
            }
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(count), Ghost(width));
        let back = path.back(store);
        let Some(earlier) = back else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let (fences, targets) = (hub_fences(store, t), hub_targets(store, t, width));
                assert forall|m: int| 0 <= m < hub_leaves(store, t).len() implies !(#[trigger] targets[m]).contains(target) by {
                    if targets[m].contains(target) {
                        lemma_walk_finds(fences, targets, target, k, m);
                    }
                }
            }
            return None;
        };
        path = earlier;
    }
}

/// Calls `f` with the entry of each leaf of the hub under `top`, in order, and a buffer of two
/// pages.
pub(super) fn each_leaf<M: Memory>(
    store: &Store<M>,
    top: u64,
    buffer: &mut Vec<u8>,
    mut f: impl FnMut(&Entry, &mut [u8]),
) {
    let page = 4096;
    if buffer.len() < 3 * page {
        buffer.resize(3 * page, 0);
    }
    let (table, rest) = buffer.split_at_mut(page);
    let (count, level) = header(store, top);
    let mut each = |directory: u64| {
        let leaves = header(store, directory).0;
        let table = table.get_mut(..index(leaves) * 12).unwrap_or_default();
        store.read(directory + DIRECTORY_HEADER, table);
        for bytes in table.as_chunks::<12>().0 {
            f(&Entry::decode(bytes), rest);
        }
    };
    if level == 0 {
        each(top);
    } else {
        for r in 0..count {
            each(Entry::read(store, top, r).leaf);
        }
    }
}

/// The index of an edge to `target` in the leaf of `entry`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no specification of `u32::try_from(usize)`; a tail holds at most 64 edges"
)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<int>
    requires
        store.wf(),
        leaf_ok(store, *entry, width),
    ensures
        match r {
            Some(i) => i < entry.sorted + entry.tail && leaf_edges(store, *entry, width)[i as int].0 == target,
            None => forall|k: int| 0 <= k < entry.sorted + entry.tail
                ==> #[trigger] leaf_edges(store, *entry, width)[k].0 != target,
        },
))]
fn find_in_leaf<M: Memory>(store: &Store<M>, entry: &Entry, target: u32) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width, (entry.sorted + entry.tail) as int);
        assert forall|a: nat| entry.leaf <= a < entry.leaf + 4 * (entry.sorted + entry.tail)
            implies #[trigger] store.owned().dom().contains(a) by {}
    }
    let i = lower_bound(store, entry.leaf, entry.sorted, target);
    if i < entry.sorted && word(store, entry.leaf + u64::from(i) * 4) == target {
        return Some(i);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_word(store, *entry, width);
        assert forall|k: int| 0 <= k < entry.sorted implies #[trigger] word_of(store, entry.leaf + 4 * k) != target by {
            if k > i {
                assert(word_of(store, entry.leaf + 4 * i) <= word_of(store, entry.leaf + 4 * k));
            }
        }
    }
    if entry.tail == 0 {
        return None;
    }
    let mut bytes = [0; TAIL_BYTES];
    let len = index(entry.tail) * 4;
    let from = entry.leaf + u64::from(entry.sorted) * 4;
    if let Some(part) = bytes.get_mut(..len) {
        store.read(from, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, len as int) == part@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < entry.tail implies #[trigger] key_of(bytes@, k) == word_of(store, from + 4 * k) by {
            lemma_read_key(bytes@, store.owned(), from as int, len as int, k);
        }
    }
    let Some(found) = tail_position(&bytes, index(entry.tail), target) else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| entry.sorted <= k < entry.sorted + entry.tail
                implies #[trigger] word_of(store, entry.leaf + 4 * k) != target by {
                assert(key_of(bytes@, k - entry.sorted) == word_of(store, from + 4 * (k - entry.sorted)));
            }
        }
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(key_of(bytes@, found as int) == word_of(store, from + 4 * found));
    }
    Some(entry.sorted + found as u32)
}

/// The first of the `n` targets in `bytes` equal to `target`, if one is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        4 * n <= TAIL_BYTES,
    ensures
        match r {
            Some(k) => k < n && key_of(bytes@, k as int) == target,
            None => forall|k: int| 0 <= k < n ==> #[trigger] key_of(bytes@, k) != target,
        },
))]
fn tail_position(bytes: &[u8; TAIL_BYTES], n: usize, target: u32) -> Option<usize> {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            4 * n <= TAIL_BYTES,
            forall|j: int| 0 <= j < k ==> #[trigger] key_of(bytes@, j) != target,
        decreases n - k,
    ))]
    while k < n {
        if tail_word(bytes, k) == target {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// Target `k` of a tail read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        4 * k + 4 <= TAIL_BYTES,
    ensures
        r == key_of(bytes@, k as int),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline]
fn tail_word(bytes: &[u8; TAIL_BYTES], k: usize) -> u32 {
    let at = k * 4;
    let word = [bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_key(bytes@, k as int, word@);
    }
    le::u32_from(word)
}

/// Bytes of a leaf's tail read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TAIL_BYTES: usize = 256;

/// What making room in a full leaf did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Room {
    /// Made room: the insert starts again.
    Made,
    /// Inserted the edge in a new leaf.
    Inserted,
}

impl Bucket {
    /// Copies the `n` edges of the array whose targets are at `at` and values at `values` into a
    /// hub of one leaf.
    pub(super) fn make_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        (at, array_values, n): (u64, u64, u32),
        width: usize,
    ) {
        let leaf = store.take(Class::PAGE);
        let directory = store.take(Class::PAGE);
        let len = index(n);
        if let Some(bytes) = scratch.one.get_mut(..len * 4) {
            store.read(at, bytes);
            store.write(leaf, bytes);
        }
        if width > 0
            && let Some(bytes) = scratch.one.get_mut(..len * width)
        {
            store.read(array_values, bytes);
            store.write(values_of(leaf, width), bytes);
        }
        let fence = word(store, leaf);
        set_header(store, directory, 1, 0);
        Entry {
            fence,
            leaf,
            sorted: n,
            tail: 0,
        }
        .write(store, directory, 0);
        self.head.tier = Tier::Hub {
            count: n,
            directory,
        };
    }

    /// Inserts into the tail of the leaf where `target` belongs, making room first when the
    /// leaf is full.
    pub(super) fn insert_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        target: u32,
        value: &[u8],
    ) {
        let Tier::Hub { directory: top, .. } = self.head.tier else {
            return;
        };
        let path = Path::to(store, top, target);
        let mut entry = Entry::read(store, path.directory, path.leaf);
        if entry.len() < leaf_cap(value.len()) {
            put_in_tail(store, scratch, path, &mut entry, (target, value));
        } else if self.make_room(store, scratch, path, &mut entry, (target, value)) == Room::Made {
            self.insert_hub(store, scratch, target, value);
            return;
        }
        if let Tier::Hub { count, directory } = self.head.tier {
            self.head.tier = Tier::Hub {
                count: count + 1,
                directory,
            };
            self.save(store);
        }
    }

    /// Makes room in the full leaf of `path` (whose entry is `entry`) for `target`: merges its
    /// tail, then splits its directory if that is full, appends a leaf of just the edge when it
    /// is past the last, or splits the leaf.
    fn make_room<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        path: Path,
        entry: &mut Entry,
        (target, value): (u32, &[u8]),
    ) -> Room {
        let width = value.len();
        merge_tail(store, scratch, path, entry, width);
        if path.leaves == DIRECTORY_MAX {
            self.split_directory(store, scratch, path);
            return Room::Made;
        }
        let last = word(store, entry.leaf + u64::from(entry.sorted - 1) * 4);
        if path.leaf + 1 == path.leaves && target > last {
            append_leaf(store, path, target, value);
            Room::Inserted
        } else {
            split_leaf(store, scratch, path, entry, width);
            Room::Made
        }
    }

    /// Splits the full directory of `path` in half, the upper half moving to a new directory
    /// listed after it in the root, which is made when there is none.
    fn split_directory<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        path: Path,
    ) {
        let moved_to = store.take(Class::PAGE);
        let half = path.leaves / 2;
        let moved = path.leaves - half;
        shift(
            store,
            &mut scratch.one,
            entry_at(path.directory, half),
            entry_at(moved_to, 0),
            index(moved) * 12,
        );
        set_header(store, moved_to, moved, 0);
        set_header(store, path.directory, half, 0);
        let fence = word(store, entry_at(moved_to, 0));
        let listed = |page: u64, fence: u32| Entry {
            fence,
            leaf: page,
            sorted: 0,
            tail: 0,
        };
        match path.root {
            None => {
                let root = store.take(Class::PAGE);
                listed(path.directory, word(store, entry_at(path.directory, 0)))
                    .write(store, root, 0);
                listed(moved_to, fence).write(store, root, 1);
                set_header(store, root, 2, 1);
                if let Tier::Hub { count, .. } = self.head.tier {
                    self.head.tier = Tier::Hub {
                        count,
                        directory: root,
                    };
                    self.save(store);
                }
            }
            Some((root, r, count)) => {
                let after = entry_at(root, r + 1);
                shift(
                    store,
                    &mut scratch.one,
                    after,
                    after + ENTRY,
                    index(count - r - 1) * 12,
                );
                listed(moved_to, fence).write(store, root, r + 1);
                set_header(store, root, count + 1, 1);
            }
        }
    }

    /// Removes the edge at `spot`: a tail edge is replaced by the tail's last, a sorted one closes
    /// the gap.
    pub(super) fn remove_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        spot: Spot,
        width: Width,
    ) {
        let (
            Tier::Hub {
                count,
                directory: top,
            },
            Spot::Leaf {
                directory,
                entry: i,
                leaf,
                index,
            },
        ) = (self.head.tier, spot)
        else {
            return;
        };
        let mut entry = Entry::read(store, directory, i);
        remove_in_leaf(
            store,
            scratch,
            &mut entry,
            (directory, i, index),
            width.len(),
        );
        self.head.tier = Tier::Hub {
            count: count - 1,
            directory: top,
        };
        self.save(store);
    }
}

/// Writes `target` and `value` at the end of the tail of the leaf of `path` (whose entry is
/// `entry`), merging the tail first when it is full.
fn put_in_tail<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: &mut Entry,
    (target, value): (u32, &[u8]),
) {
    if entry.tail == TAIL {
        merge_tail(store, scratch, path, entry, value.len());
    }
    append_tail(store, path, entry, (target, value));
}

/// Writes `edge` at the end of the tail of the leaf of `path` (whose entry is `entry`), which has
/// room for it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        hub_ok(old(store), top, count, edge.1@.len() as int),
        path_ok(old(store), top, path),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
        old(entry).sorted + old(entry).tail < leaf_cap_of(edge.1@.len() as int),
        old(entry).tail < TAIL,
        leaf_for(hub_fences(old(store), top), edge.0, path_pos(old(store), top, path)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        hub_ok(final(store), top, count + 1, edge.1@.len() as int),
        hub_edges(final(store), top, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_frame(final(store), old(store), top),
        hub_pages(final(store), top) == hub_pages(old(store), top),
        path_ok(final(store), top, path),
        *final(entry) == entry_in(final(store), path.directory as int, path.leaf as int),
))]
fn append_tail<M: Memory>(store: &mut Store<M>, path: Path, entry: &mut Entry, edge: (u32, &[u8])) {
    let width = edge.1.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
        let ghost n = entry.sorted + entry.tail;
        let ghost hub = (top, count, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, path);
        lemma_leaf(w, n + 1);
        assert(leaf_ok(store, *entry, w));
        assert(store.owns(entry.leaf as int, 4 * (n + 1)));
        assert(w > 0 ==> store.owns(leaf_arrays(entry.leaf, w).1 as int, w * (n + 1)));
    }
    let slot = entry.len();
    let arrays = (entry.leaf, values_of(entry.leaf, width));
    append_at(store, arrays, slot, edge);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    entry.tail += 1;
    if path.leaf == 0 && edge.0 < entry.fence {
        entry.fence = edge.0;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&before, path.directory as int, path.leaf as int);
    }
    entry.write(store, path.directory, path.leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(*entry == tail_grown(entry_in(&before, path.directory as int, path.leaf as int), edge.0, path.leaf == 0));
        lemma_tail_put(store, &mid, &before, hub, path, (edge.0, edge.1@));
    }
}

/// Removes edge `at.2` of the leaf listed as entry `at.1` of the directory at `at.0` (whose
/// entry is `entry`), then rewrites the entry: a tail edge is replaced by the tail's last, a sorted
/// one closes the gap.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(path): Ghost<Path>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, width as int),
        path_ok(old(store), top, path),
        path.directory == at.0,
        path.leaf == at.1,
        *old(entry) == entry_in(old(store), at.0 as int, at.1 as int),
        at.2 < old(entry).sorted + old(entry).tail,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count - 1, width as int),
        hub_edges(final(store), top, width as int).to_multiset()
            == hub_edges(old(store), top, width as int).to_multiset().remove(leaf_edges(old(store), *old(entry), width as int)[at.2 as int]),
        hub_frame(final(store), old(store), top),
        hub_pages(final(store), top) == hub_pages(old(store), top),
        path_ok(final(store), top, path),
        *final(entry) == entry_in(final(store), at.0 as int, at.1 as int),
))]
fn remove_in_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    entry: &mut Entry,
    at: (u64, u32, u32),
    width: usize,
) {
    let (directory, i, index) = at;
    let leaf = entry.leaf;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost e0 = *entry;
        let ghost w = width as int;
        let ghost n = e0.sorted + e0.tail;
        let ghost arrays = leaf_arrays(leaf, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, path);
        lemma_leaf(w, n);
        assert(leaf_ok(store, e0, w));
        assert(0 <= w * n);
        assert(store.owns(leaf as int, 4 * n));
        assert(w > 0 ==> store.owns(arrays.1 as int, w * n));
    }
    if index < entry.sorted {
        remove_at(
            store,
            scratch,
            (leaf, values_of(leaf, width)),
            (entry.len(), index),
            width,
        );
        entry.sorted -= 1;
    } else {
        let last = entry.len() - 1;
        if index != last {
            let (from, to) = (u64::from(last), u64::from(index));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(w * last + w <= w * n && 0 <= w * index && w * index + w <= w * n) by (nonlinear_arith)
                    requires last == n - 1, index < n, 0 <= w;
            }
            shift(
                store,
                scratch.one.as_mut_slice(),
                leaf + from * 4,
                leaf + to * 4,
                4,
            );
            shift(
                store,
                scratch.one.as_mut_slice(),
                value_at(leaf, last, width),
                value_at(leaf, index, width),
                width,
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_swap_last(store, &before, arrays, (n as int, index as int), w);
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(run_of(store, leaf as int, n - 1) =~= run_of(store, leaf as int, n as int).remove(index as int));
                assert(vals_of(store, arrays.1 as int, n - 1, w) =~= vals_of(store, arrays.1 as int, n as int, w).remove(index as int));
            }
        }
        entry.tail -= 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&before, directory as int, i as int);
        assert(*entry == removed_entry(e0, index as int));
    }
    entry.write(store, directory, i);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_removed(store, &mid, &before, (top, count, w), (path, index as int));
    }
}

/// Sorts the tail of the leaf of `path` (whose entry is `entry`) into its sorted part.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, width as int),
        path_ok(old(store), top, path),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count, width as int),
        hub_edges(final(store), top, width as int).to_multiset() == hub_edges(old(store), top, width as int).to_multiset(),
        hub_frame(final(store), old(store), top),
        hub_pages(final(store), top) == hub_pages(old(store), top),
        hub_fences(final(store), top) == hub_fences(old(store), top),
        path_ok(final(store), top, path),
        *final(entry) == entry_in(final(store), path.directory as int, path.leaf as int),
        *final(entry) == merged_entry(*old(entry)),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn merge_tail<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: &mut Entry,
    width: usize,
) {
    if entry.tail == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(*entry =~= merged_entry(*entry));
        }
        return;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost e0 = *entry;
        let ghost w = width as int;
        let ghost n = e0.sorted + e0.tail;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, path);
        lemma_leaf(w, n);
        assert(leaf_ok(store, *entry, w));
        assert(n * w == w * n) by (nonlinear_arith);
    }
    let (sorted, len) = (index(entry.sorted), index(entry.len()));
    let (one_targets, one_values) = scratch.one.split_at_mut(4096);
    let (Some(targets), Some(values)) = (
        one_targets.get_mut(..len * 4),
        one_values.get_mut(..len * width),
    ) else {
        return;
    };
    store.read(entry.leaf, targets);
    if width > 0 {
        store.read(values_of(entry.leaf, width), values);
    }
    let mut room = [(0_u32, 0_usize); TAIL_ROOM];
    let Some(tail) = room.get_mut(..len - sorted) else {
        return;
    };
    merge::gather_tail(targets, (sorted, len), tail);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost tail0 = tail@;
    }
    let mut spare = [(0_u32, 0_usize); TAIL_ROOM];
    merge::sort_tail(tail, &mut spare);
    let first = tail[0].0;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_tail_read(&before, e0, w, (targets@, values@), (tail0, tail@));
    }
    let start = merge::first_above(targets, sorted, first);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(w * (n - start) <= 4096 && 0 <= w * start && w * start + w * (n - start) == w * n) by (nonlinear_arith)
            requires w * n <= 4096, 0 <= start <= n, 0 <= w;
    }
    let (out_targets, out_values) = scratch.two.split_at_mut(4096);
    #[cfg_attr(verus_keep_ghost, verus_spec(with => Ghost(order)))]
    let written = merge::merge_order(
        merge::Leaf::new(targets, values, width),
        (start, sorted),
        tail,
        out_targets,
        out_values,
    );
    put_merged(
        store,
        (entry.leaf, width),
        (start, written),
        (out_targets, out_values),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    entry.sorted += entry.tail;
    entry.tail = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&before, path.directory as int, path.leaf as int);
        let at = (e0.leaf as int, leaf_arrays(e0.leaf, w).1 as int, w);
        let run = (start as int, n as int);
        let m = (order, out_targets@, out_values@);
        lemma_order_below(order, (start as int, sorted as int, n as int), tail@);
        assert(merge_wrote(mid.owned(), before.owned(), at, run, (out_targets@, out_values@)));
        lemma_merge_targets(mid.owned(), before.owned(), at, run, m);
        lemma_merge_values(mid.owned(), before.owned(), at, run, m);
    }
    entry.write(store, path.directory, path.leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(*entry == merged_entry(e0));
        lemma_merge_done(store, &before, (top, count, w), path, (start as int, order, tail@, mid.owned()));
    }
}

/// Writes the `run.1` edges of `out` over the leaf at `leaf.0`, from edge `run.0` on, values
/// `leaf.1` bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        leaf.1 <= MAX_WIDTH,
        leaf.0 + PAGE <= u64::MAX,
        old(store).owns(leaf.0 as int, PAGE as int),
        run.0 + run.1 <= leaf_cap_of(leaf.1 as int),
        4 * run.1 <= out.0@.len(),
        leaf.1 * run.1 <= out.1@.len(),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        merge_wrote(final(store).owned(), old(store).owned(), (leaf.0 as int, leaf_arrays(leaf.0, leaf.1 as int).1 as int, leaf.1 as int),
            (run.0 as int, run.0 + run.1), (out.0@, out.1@)),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
fn put_merged<M: Memory>(
    store: &mut Store<M>,
    leaf: (u64, usize),
    run: (usize, usize),
    out: (&[u8], &[u8]),
) {
    let ((at, width), (start, written)) = (leaf, run);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
        let ghost n = start + written;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(w, n as int);
        assert(written * width == w * written && start * width == w * start && 0 <= w * start
            && w * start + w * written == w * n) by (nonlinear_arith)
            requires n == start + written, w == width;
    }
    store.write(at + start as u64 * 4, le::slice(out.0, 0, written * 4));
    if width > 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = leaf_arrays(at, w).1 as int;
            assert(store.owned().dom() == before.owned().dom());
            assert forall|a: nat| v + w * start <= a < v + w * start + w * written implies #[trigger] store.owned().dom().contains(a) by {
                assert(before.owned().dom().contains(a));
            }
        }
        store.write(
            values_of(at, width) + start as u64 * width as u64,
            le::slice(out.1, 0, written * width),
        );
    }
}

/// Adds a leaf holding just `target` after the last of the directory of `path`.
fn append_leaf<M: Memory>(store: &mut Store<M>, path: Path, target: u32, value: &[u8]) {
    let (directory, leaves) = (path.directory, path.leaves);
    let leaf = store.take(Class::PAGE);
    store.write(leaf, &target.to_le_bytes());
    if !value.is_empty() {
        store.write(values_of(leaf, value.len()), value);
    }
    Entry {
        fence: target,
        leaf,
        sorted: 1,
        tail: 0,
    }
    .write(store, directory, leaves);
    set_header(store, directory, leaves + 1, 0);
}

/// Splits the full, merged leaf of `path` in half, the upper half moving to a new leaf
/// listed after it.
fn split_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: &mut Entry,
    width: usize,
) {
    let (directory, i, leaves) = (path.directory, path.leaf, path.leaves);
    let leaf = store.take(Class::PAGE);
    let half = entry.sorted / 2;
    let moved = entry.sorted - half;
    let (from, len) = (u64::from(half), index(moved));
    shift(
        store,
        &mut scratch.one,
        entry.leaf + from * 4,
        leaf,
        len * 4,
    );
    if width > 0 {
        shift(
            store,
            &mut scratch.one,
            value_at(entry.leaf, half, width),
            values_of(leaf, width),
            len * width,
        );
    }
    entry.sorted = half;
    entry.write(store, directory, i);
    let after = entry_at(directory, i + 1);
    shift(
        store,
        &mut scratch.one,
        after,
        after + ENTRY,
        index(leaves - i - 1) * 12,
    );
    Entry {
        fence: word(store, leaf),
        leaf,
        sorted: moved,
        tail: 0,
    }
    .write(store, directory, i + 1);
    set_header(store, directory, leaves + 1, 0);
}
