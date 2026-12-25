//! The model of a hub that its code is checked against: its directories' entries, flattened
//! into its leaves, each leaf's edges, the pages it takes, and what keeps it right
//! ([`hub_ok`]); and lemmas on how rewriting a leaf and its entry changes them.

use super::spine::{lemma_kept_but, lemma_path_kept, lemma_spine};
use super::{Entry, Path};
use crate::bucket::hub::fence::{
    fence_of, fenced, fences_ascend, leaf_for, lemma_fewer_keeps, lemma_insert_keeps,
    lemma_walk_finds,
};
use crate::bucket::merge::{
    ascending, by_target, copied, holds, in_order, indices, key_of, lemma_map_multiset, named,
};
use crate::bucket::run::{
    arrays_wf, kept_outside, lemma_same_edges, lemma_zip, run_edges, run_of, vals_of, zip,
};
use crate::bucket::search::{nth_of, run_ascending, word_of};
pub(in crate::bucket) use crate::bucket::seat::{extent_len, in_extent, lemma_not_extent};
use crate::bucket::{
    BODY, DIRECTORY_HEADER, DIRECTORY_MAX, ENTRY, MAX_TAIL, NOOK_MAX, Want, page_spec,
};
use crate::edge::MAX_WIDTH;
use crate::store::ids::Ids;
use crate::store::le;
use crate::store::le::{lemma_u32, u16_bytes, u16_of, u32_bytes, u32_of, window};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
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

/// The width of a leaf's targets that the word of its entry's tail names, in the highest bit.
pub(in crate::bucket) open spec fn ids_in(word: u16) -> Ids {
    if word & 0x8000 == 0 { Ids::Short } else { Ids::Long }
}

/// The word that spells the tail count of `e` and how wide its leaf's targets are.
pub(in crate::bucket) open spec fn tail_bits(e: Entry) -> u16 {
    (e.tail as u16) | (if e.ids is Short { 0u16 } else { 0x8000u16 })
}

/// The entry `bytes` spell.
pub(in crate::bucket) open spec fn entry_of(bytes: Seq<u8>) -> Entry {
    Entry {
        fence: u32_of(bytes.subrange(0, 4)),
        leaf: (u32_of(bytes.subrange(4, 8)) * PAGE) as u64,
        sorted: u16_of(bytes.subrange(8, 10)) as u32,
        tail: (u16_of(bytes.subrange(10, 12)) & 0x7FFF) as u32,
        ids: ids_in(u16_of(bytes.subrange(10, 12))),
    }
}

/// The bytes of entry `e`.
pub(in crate::bucket) open spec fn entry_bytes(e: Entry) -> Seq<u8> {
    u32_bytes(e.fence) + u32_bytes(page_spec(e.leaf)) + u16_bytes(e.sorted as u16) + u16_bytes(tail_bits(e))
}

/// Entry `i` of the directory at `directory`, as the store holds it.
pub(in crate::bucket) open spec fn entry_in<M: Memory>(store: &Store<M>, directory: int, i: int) -> Entry {
    entry_of(bytes_of(store.owned(), entry_spec(directory, i) as nat, ENTRY as nat))
}


/// How many edges a leaf holds with values of `width` bytes and targets `ids` wide.
pub(in crate::bucket) open spec fn leaf_cap_of(width: int, ids: Ids) -> int {
    BODY as int / (ids.size() + width)
}

/// The arrays of the leaf at `leaf` with values of `width` bytes: its targets, `ids` wide, then its
/// values.
pub(in crate::bucket) open spec fn leaf_arrays(leaf: u64, width: int, ids: Ids) -> (u64, u64) {
    (leaf, (leaf + ids.off(leaf_cap_of(width, ids))) as u64)
}

/// The edges the leaf of `e` holds, with values of `width` bytes: its sorted part, then its tail.
pub(in crate::bucket) open spec fn leaf_edges<M: Memory>(store: &Store<M>, e: Entry, width: int) -> Seq<(u32, Seq<u8>)> {
    run_edges(store, leaf_arrays(e.leaf, width, e.ids), e.sorted + e.tail, width, e.ids)
}

/// The leaf of `e` is the graph's page, holds at most a leaf of edges and a tail of at most
/// [`MAX_TAIL`], and its sorted part ascends.
pub(in crate::bucket) open spec fn leaf_ok<M: Memory>(store: &Store<M>, e: Entry, width: int) -> bool {
    &&& 0 <= width <= MAX_WIDTH
    &&& e.leaf % PAGE == 0
    &&& store.owns(e.leaf as int, PAGE as int)
    &&& e.leaf + PAGE <= u64::MAX
    &&& e.sorted + e.tail <= leaf_cap_of(width, e.ids)
    &&& e.tail <= MAX_TAIL
    &&& run_ascending(store, e.leaf as int, e.sorted as int, e.ids)
}

/// The target of edge `k` of a leaf is the one at its place in the targets.
pub(in crate::bucket) proof fn lemma_leaf_word<M: Memory>(store: &Store<M>, e: Entry, width: int)
    ensures
        forall|k: int| 0 <= k < e.sorted + e.tail
            ==> #[trigger] leaf_edges(store, e, width)[k].0 == nth_of(store, e.leaf as int, k, e.ids),
{
}

/// The entries of the directory at `d`.
pub(in crate::bucket) open spec fn table<M: Memory>(store: &Store<M>, d: int) -> Seq<Entry> {
    Seq::new(count_of(word_of(store, d)) as nat, |i: int| entry_in(store, d, i))
}

/// The directories the page at `p` lists, in order.
pub(in crate::bucket) open spec fn listed<M: Memory>(store: &Store<M>, p: int) -> Seq<int> {
    table(store, p).map_values(|e: Entry| e.leaf as int)
}

/// The roots of the hub under `top`: none under a lone directory, the top at level 1, and the
/// pages the top lists at level 2.
pub(in crate::bucket) open spec fn roots<M: Memory>(store: &Store<M>, top: int) -> Seq<int> {
    if level_of(word_of(store, top)) == 1 {
        seq![top]
    } else if level_of(word_of(store, top)) == 2 {
        listed(store, top)
    } else {
        Seq::empty()
    }
}

/// The directories of the hub under `top`, root by root.
pub(in crate::bucket) open spec fn groups<M: Memory>(store: &Store<M>, top: int) -> Seq<Seq<int>> {
    roots(store, top).map_values(|p: int| listed(store, p))
}

/// The directories of the hub under `top`, in order: the top, the root's, or its roots'.
pub(in crate::bucket) open spec fn dirs<M: Memory>(store: &Store<M>, top: int) -> Seq<int> {
    if level_of(word_of(store, top)) == 0 {
        seq![top]
    } else if level_of(word_of(store, top)) == 1 {
        listed(store, top)
    } else if level_of(word_of(store, top)) == 2 {
        groups(store, top).flatten()
    } else {
        Seq::empty()
    }
}

/// The pages of the hub under `top` above its directories: none, the root, or the top and its
/// roots.
pub(in crate::bucket) open spec fn heads<M: Memory>(store: &Store<M>, top: int) -> Seq<int> {
    if level_of(word_of(store, top)) == 2 {
        seq![top] + roots(store, top)
    } else {
        roots(store, top)
    }
}

/// The leaf entries of the hub under `top`, by directory.
pub(in crate::bucket) open spec fn tables<M: Memory>(store: &Store<M>, top: int) -> Seq<Seq<Entry>> {
    dirs(store, top).map_values(|d: int| table(store, d))
}

/// The leaf entries of the hub under `top`, in order.
pub(in crate::bucket) open spec fn hub_leaves<M: Memory>(store: &Store<M>, top: int) -> Seq<Entry> {
    tables(store, top).flatten()
}

/// The fences of the hub's leaves, in order.
pub(in crate::bucket) open spec fn hub_fences<M: Memory>(store: &Store<M>, top: int) -> Seq<u32> {
    hub_leaves(store, top).map_values(|e: Entry| e.fence)
}

/// The targets of each of the hub's leaves, in order.
pub(in crate::bucket) open spec fn hub_targets<M: Memory>(store: &Store<M>, top: int, width: int) -> Seq<Seq<u32>> {
    hub_leaves(store, top).map_values(|e: Entry| leaf_edges(store, e, width).map_values(|x: (u32, Seq<u8>)| x.0))
}

/// The edges of the hub under `top`, with values of `width` bytes: each leaf's in order.
pub(in crate::bucket) open spec fn hub_edges<M: Memory>(store: &Store<M>, top: int, width: int) -> Seq<(u32, Seq<u8>)> {
    hub_leaves(store, top).map_values(|e: Entry| leaf_edges(store, e, width)).flatten()
}

/// The page at `p` is the graph's.
pub(in crate::bucket) open spec fn page_ok<M: Memory>(store: &Store<M>, p: int) -> bool {
    &&& 0 <= p
    &&& p % PAGE as int == 0
    &&& store.owns(p, PAGE as int)
    &&& p + PAGE <= u64::MAX
}

/// The graph's last [`BODY`]-to-page bytes of a page, at `d`: where a small hub keeps its
/// directory, at the end of its first leaf's page.
pub(in crate::bucket) open spec fn nook_ok<M: Memory>(store: &Store<M>, d: int) -> bool {
    &&& 0 <= d
    &&& d % PAGE as int == BODY
    &&& store.owns(d, PAGE - BODY)
    &&& d - BODY + PAGE <= u64::MAX
}

/// The graph's slab extent that holds the directory at `d`, from the extent's start.
pub(in crate::bucket) open spec fn extent_ok<M: Memory>(store: &Store<M>, d: int) -> bool {
    &&& 0 <= d
    &&& in_extent(d)
    &&& store.owns(d - d % 16, extent_len(d % 16))
    &&& d - d % 16 + extent_len(d % 16) <= u64::MAX
}

/// The most entries the directory at `d` lists: a page's worth, as many as fit its extent, or
/// [`NOOK_MAX`] in a nook.
pub(in crate::bucket) open spec fn dir_max(d: int) -> int {
    if d % PAGE as int == 0 {
        DIRECTORY_MAX as int
    } else if in_extent(d) {
        (extent_len(d % 16) - d % 16 - DIRECTORY_HEADER) / ENTRY as int
    } else {
        NOOK_MAX as int
    }
}

/// The directory at `d` is a page, an extent or a nook of the graph's listing between one and
/// [`dir_max`] entries.
pub(in crate::bucket) open spec fn directory_ok<M: Memory>(store: &Store<M>, d: int) -> bool {
    &&& page_ok(store, d) || nook_ok(store, d) || extent_ok(store, d)
    &&& 1 <= count_of(word_of(store, d)) <= dir_max(d)
}

/// The bytes at `lo` up to `hi` share none with those of the page at `leaf`.
pub(in crate::bucket) open spec fn off_page(lo: int, hi: int, leaf: int) -> bool {
    hi <= leaf || leaf + PAGE <= lo
}

/// The pages of the hub under `top`: those above its directories, its directories, then its
/// leaves.
pub(in crate::bucket) open spec fn hub_pages<M: Memory>(store: &Store<M>, top: int) -> Seq<int> {
    heads(store, top) + dirs(store, top) + hub_leaves(store, top).map_values(|e: Entry| e.leaf as int)
}

/// The root at `p` sends each target to the right directory: its fences ascend, and each is its
/// directory's first leaf's, but the hub's first root's first, 0.
pub(in crate::bucket) open spec fn root_fine<M: Memory>(store: &Store<M>, p: int, first: bool) -> bool {
    &&& forall|r: int| 0 <= r < count_of(word_of(store, p)) && (r > 0 || !first)
        ==> #[trigger] table(store, p)[r].fence == table(store, table(store, p)[r].leaf as int)[0].fence
    &&& fences_ascend(store, p, count_of(word_of(store, p)) as int)
    &&& first ==> table(store, p)[0].fence == 0
}

/// The hub under `top` has right directories, and right roots above them: at level 1 the top,
/// at level 2 the roots the top lists, with fences that ascend, each its root's first, but the
/// first, 0.
#[verifier::opaque]
pub(in crate::bucket) open spec fn root_ok<M: Memory>(store: &Store<M>, top: int) -> bool {
    &&& forall|k: int| 0 <= k < dirs(store, top).len() ==> {
        &&& directory_ok(store, #[trigger] dirs(store, top)[k])
        &&& level_of(word_of(store, dirs(store, top)[k])) == 0
        &&& level_of(word_of(store, top)) >= 1 ==> dirs(store, top)[k] % PAGE as int == 0
    }
    &&& level_of(word_of(store, top)) == 1 ==> root_fine(store, top, true)
    &&& level_of(word_of(store, top)) == 2 ==> {
        &&& forall|u: int| 0 <= u < count_of(word_of(store, top)) ==> {
            let p = #[trigger] table(store, top)[u].leaf as int;
            &&& directory_ok(store, p)
            &&& p % PAGE as int == 0
            &&& level_of(word_of(store, p)) == 1
            &&& root_fine(store, p, u == 0)
            &&& u > 0 ==> table(store, top)[u].fence == table(store, p)[0].fence
        }
        &&& fences_ascend(store, top, count_of(word_of(store, top)) as int)
        &&& table(store, top)[0].fence == 0
    }
}

/// The hub under `top` holds `count` edges with values of `width` bytes: its pages are the
/// graph's and apart, its directories list one or more entries, a root's fences are its
/// directories' first (but the first, 0), every leaf is right, and the fences are right for the
/// leaves.
pub(in crate::bucket) open spec fn hub_ok<M: Memory>(store: &Store<M>, top: int, count: int, width: int) -> bool {
    &&& 0 <= width <= MAX_WIDTH
    &&& directory_ok(store, top)
    &&& level_of(word_of(store, top)) <= 2
    &&& root_ok(store, top)
    &&& forall|i: int| 0 <= i < hub_leaves(store, top).len() ==> leaf_ok(store, #[trigger] hub_leaves(store, top)[i], width)
    &&& forall|i: int, j: int| 0 <= i < j < hub_pages(store, top).len() ==> #[trigger] hub_pages(store, top)[i] != #[trigger] hub_pages(store, top)[j]
    &&& fenced(hub_fences(store, top), hub_targets(store, top, width))
    &&& count == hub_edges(store, top, width).len()
    &&& top % PAGE as int == BODY ==> level_of(word_of(store, top)) == 0 && hub_leaves(store, top)[0].leaf == top - BODY
    &&& in_extent(top) ==> dir_max(top) < DIRECTORY_MAX && level_of(word_of(store, top)) == 0 && forall|i: int| 0 <= i < hub_leaves(store, top).len()
        ==> off_page(top - top % 16, page_end(top), #[trigger] hub_leaves(store, top)[i].leaf as int)
}

/// Leaf `l` of directory `r` is leaf `flat_at(tables, r) + l` of them all.
pub(in crate::bucket) open spec fn flat_at<A>(tables: Seq<Seq<A>>, r: int) -> int {
    tables.take(r).flatten().len() as int
}

/// Leaf `l` of directory `r` is at `flat_at(tables, r) + l` of them all, and the directories
/// before and after it hold the leaves before and after.
pub(in crate::bucket) proof fn lemma_flat<A>(tables: Seq<Seq<A>>, r: int, l: int)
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

/// Flattening one sequence gives it back.
pub(in crate::bucket) proof fn lemma_flat_one<A>(s: Seq<A>)
    ensures
        seq![s].flatten() == s,
{
    let one = seq![s];
    assert(one.drop_first() =~= Seq::<Seq<A>>::empty());
    assert(one.drop_first().flatten() =~= Seq::<A>::empty());
    assert(one.flatten() == one[0] + one.drop_first().flatten());
    assert(one.flatten() =~= s);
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
pub(in crate::bucket) open spec fn directory_of<M: Memory>(store: &Store<M>, top: int, r: int) -> int {
    dirs(store, top)[r]
}

/// What a right hub's directory `r` holds: its entries are the leaves from [`flat_at`] on, the
/// graph's, with fences that ascend.
pub(in crate::bucket) proof fn lemma_directory<M: Memory>(store: &Store<M>, top: int, count: int, width: int, r: int)
    requires
        hub_ok(store, top, count, width),
        0 <= r < tables(store, top).len(),
    ensures
        ({
            let (d, ts) = (directory_of(store, top, r), tables(store, top));
            let n = count_of(word_of(store, d)) as int;
            &&& ts[r] == table(store, d)
            &&& directory_ok(store, d)
            &&& level_of(word_of(store, top)) >= 1 ==> page_ok(store, d)
            &&& level_of(word_of(store, d)) == 0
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
    assert(directory_ok(store, dirs(store, top)[r]));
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

/// The first directory of root `u` of the hub under `top` is directory `root_base(..)` of them
/// all.
pub(in crate::bucket) open spec fn root_base<M: Memory>(store: &Store<M>, top: int, u: int) -> int {
    flat_at(groups(store, top), u)
}

/// What a right hub's root `u` holds: an entry for each of its directories, whose fence is that
/// of the directory's first leaf (but the hub's first's), and fences that ascend.
pub(in crate::bucket) proof fn lemma_root<M: Memory>(store: &Store<M>, top: int, count: int, width: int, u: int)
    requires
        hub_ok(store, top, count, width),
        0 <= u < roots(store, top).len(),
    ensures
        ({
            let p = roots(store, top)[u];
            let (n, ts, b) = (count_of(word_of(store, p)) as int, tables(store, top), root_base(store, top, u));
            &&& directory_ok(store, p)
            &&& page_ok(store, p)
            &&& level_of(word_of(store, p)) == 1
            &&& n == groups(store, top)[u].len()
            &&& 0 <= b
            &&& b + n <= ts.len()
            &&& root_base(store, top, u + 1) == b + n
            &&& store.owns(p, DIRECTORY_HEADER + ENTRY * n)
            &&& p + DIRECTORY_HEADER + ENTRY * n <= u64::MAX
            &&& fences_ascend(store, p, n)
            &&& u == 0 ==> fence_of(store, p, 0) == 0
            &&& forall|r: int| #![trigger fence_of(store, p, r)] #![trigger entry_in(store, p, r)] 0 <= r < n ==> {
                &&& (r > 0 || u > 0) ==> fence_of(store, p, r) == hub_fences(store, top)[flat_at(ts, b + r)]
                &&& table(store, p)[r] == entry_in(store, p, r)
                &&& dirs(store, top)[b + r] == entry_in(store, p, r).leaf
                &&& store.owns(entry_spec(p, r), ENTRY as int)
                &&& entry_spec(p, r) + ENTRY <= u64::MAX
            }
        }),
{
    reveal(root_ok);
    let p = roots(store, top)[u];
    let (n, ts, b) = (count_of(word_of(store, p)) as int, tables(store, top), root_base(store, top, u));
    let gs = groups(store, top);
    lemma_tables(store, top, count, width);
    if level_of(word_of(store, top)) == 2 {
        assert(table(store, top)[u].leaf == p);
    }
    assert(gs[u] == listed(store, p));
    lemma_flat_bounds(gs, u);
    assert(dirs(store, top) == gs.flatten()) by {
        if level_of(word_of(store, top)) == 1 {
            lemma_flat_one(listed(store, top));
            assert(gs =~= seq![listed(store, top)]);
        }
    }
    assert forall|a: nat| p <= a < p + DIRECTORY_HEADER + ENTRY * n implies #[trigger] store.owned().dom().contains(a) by {}
    assert forall|r: int| #![trigger fence_of(store, p, r)] #![trigger entry_in(store, p, r)] 0 <= r < n implies {
        &&& (r > 0 || u > 0) ==> fence_of(store, p, r) == hub_fences(store, top)[flat_at(ts, b + r)]
        &&& table(store, p)[r] == entry_in(store, p, r)
        &&& dirs(store, top)[b + r] == entry_in(store, p, r).leaf
        &&& store.owns(entry_spec(p, r), ENTRY as int)
        &&& entry_spec(p, r) + ENTRY <= u64::MAX
    } by {
        assert forall|a: nat| entry_spec(p, r) <= a < entry_spec(p, r) + ENTRY implies #[trigger] store.owned().dom().contains(a) by {}
        lemma_fence(store, p, r);
        lemma_flat(gs, u, r);
        let d = dirs(store, top)[b + r];
        assert(d == table(store, p)[r].leaf);
        lemma_directory(store, top, count, width, b + r);
        assert(table(store, p)[r].fence == table(store, d)[0].fence || (r == 0 && u == 0));
        assert(hub_leaves(store, top)[flat_at(ts, b + r) + 0] == entry_in(store, d, 0));
        assert(hub_fences(store, top)[flat_at(ts, b + r)] == hub_leaves(store, top)[flat_at(ts, b + r)].fence);
    }
    if u == 0 {
        lemma_fence(store, p, 0);
    }
}

/// What a right hub's top holds at level 2: an entry for each root, whose fence is that of the
/// root's first leaf (but the first's, 0), and fences that ascend.
pub(in crate::bucket) proof fn lemma_upper<M: Memory>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
        level_of(word_of(store, top)) == 2,
    ensures
        ({
            let (n, ts) = (count_of(word_of(store, top)) as int, tables(store, top));
            &&& roots(store, top).len() == n
            &&& root_base(store, top, n) == ts.len()
            &&& store.owns(top, DIRECTORY_HEADER + ENTRY * n)
            &&& top + DIRECTORY_HEADER + ENTRY * n <= u64::MAX
            &&& fences_ascend(store, top, n)
            &&& forall|u: int| #![trigger fence_of(store, top, u)] #![trigger entry_in(store, top, u)] 0 <= u < n ==> {
                &&& u > 0 ==> fence_of(store, top, u) == hub_fences(store, top)[flat_at(ts, root_base(store, top, u))]
                &&& entry_in(store, top, u).leaf == roots(store, top)[u]
                &&& store.owns(entry_spec(top, u), ENTRY as int)
                &&& entry_spec(top, u) + ENTRY <= u64::MAX
            }
        }),
{
    reveal(root_ok);
    let (n, ts) = (count_of(word_of(store, top)) as int, tables(store, top));
    let gs = groups(store, top);
    lemma_tables(store, top, count, width);
    assert(gs.take(n) =~= gs);
    assert forall|a: nat| top <= a < top + DIRECTORY_HEADER + ENTRY * n implies #[trigger] store.owned().dom().contains(a) by {}
    assert forall|u: int| #![trigger fence_of(store, top, u)] #![trigger entry_in(store, top, u)] 0 <= u < n implies {
        &&& u > 0 ==> fence_of(store, top, u) == hub_fences(store, top)[flat_at(ts, root_base(store, top, u))]
        &&& entry_in(store, top, u).leaf == roots(store, top)[u]
        &&& store.owns(entry_spec(top, u), ENTRY as int)
        &&& entry_spec(top, u) + ENTRY <= u64::MAX
    } by {
        assert forall|a: nat| entry_spec(top, u) <= a < entry_spec(top, u) + ENTRY implies #[trigger] store.owned().dom().contains(a) by {}
        lemma_fence(store, top, u);
        let p = table(store, top)[u].leaf as int;
        if u > 0 {
            lemma_root(store, top, count, width, u);
            lemma_fence(store, p, 0);
            assert(table(store, top)[u].fence == table(store, p)[0].fence);
        }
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

/// Whether entry `e` can be written: its leaf is a page a `u32` names, and its counts fit
/// their bits.
pub(in crate::bucket) open spec fn entry_fits(e: Entry) -> bool {
    &&& e.leaf % PAGE == 0
    &&& e.leaf / PAGE <= u32::MAX
    &&& e.sorted <= u16::MAX
    &&& e.tail < 0x8000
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
    let t = e.tail as u16;
    assert(t < 0x8000 ==> (t | 0u16) & 0x7FFF == t && (t | 0u16) & 0x8000 == 0 && (t | 0x8000u16) & 0x7FFF == t
        && (t | 0x8000u16) & 0x8000 != 0) by (bit_vector);
    le::lemma_u16();
    let b = entry_bytes(e);
    assert(u32_bytes(e.fence).len() == 4 && u32_bytes(page_spec(e.leaf)).len() == 4);
    assert(u16_bytes(e.sorted as u16).len() == 2 && u16_bytes(tail_bits(e)).len() == 2);
    assert(b.subrange(0, 4) =~= u32_bytes(e.fence));
    assert(b.subrange(4, 8) =~= u32_bytes(page_spec(e.leaf)));
    assert(b.subrange(8, 10) =~= u16_bytes(e.sorted as u16));
    assert(b.subrange(10, 12) =~= u16_bytes(tail_bits(e)));
    assert(page_spec(e.leaf) * PAGE == e.leaf);
}

/// `after` holds the bytes `before` holds in the body of the page at `p`, but those in `skip`,
/// and still has the rest of the page's.
pub(in crate::bucket) open spec fn page_kept<M: Memory>(after: &Store<M>, before: &Store<M>, p: int, skip: Set<nat>) -> bool {
    &&& forall|a: nat| page_start(p) <= a < page_end(p) && before.owned().contains_key(a) ==> #[trigger] after.owned().contains_key(a)
    &&& forall|a: nat| p <= a < body_end(p) && !skip.contains(a) ==> #[trigger] after.owned()[a] == before.owned()[a]
}

/// A page all of whose bytes lie in a set whose bytes are kept is kept.
pub(in crate::bucket) proof fn lemma_set_kept<M: Memory>(after: &Store<M>, before: &Store<M>, set: Set<nat>, p: int)
    requires
        forall|x: nat| #[trigger] set.contains(x) ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
        forall|a: nat| page_start(p) <= a < page_end(p) ==> #[trigger] set.contains(a),
        page_start(p) <= p,
    ensures
        page_kept(after, before, p, Set::empty()),
{
    assert forall|a: nat| page_start(p) <= a < page_end(p) && before.owned().contains_key(a) implies #[trigger] after.owned().contains_key(a) by {
        assert(set.contains(a));
    }
    assert forall|a: nat|
        #![trigger after.owned().dom().contains(a)]
        #![trigger after.owned()[a]]
        p <= a < body_end(p) && !Set::<nat>::empty().contains(a)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        lemma_body_within(p);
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
pub(in crate::bucket) proof fn lemma_table_kept<M: Memory>(after: &Store<M>, before: &Store<M>, d: int, skip: Set<nat>, l: int)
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

/// A leaf whose page is kept holds the same edges, and is still right.
pub(in crate::bucket) proof fn lemma_leaf_kept<M: Memory>(after: &Store<M>, before: &Store<M>, e: Entry, width: int)
    requires
        leaf_ok(before, e, width),
        page_kept(after, before, e.leaf as int, Set::empty()),
    ensures
        leaf_edges(after, e, width) == leaf_edges(before, e, width),
        leaf_ok(after, e, width),
{
    let n = e.sorted + e.tail;
    lemma_leaf(width, n as int, e.ids);
    let arrays = leaf_arrays(e.leaf, width, e.ids);
    assert forall|x: nat| arrays.0 <= x < arrays.0 + e.ids.off(n as int) implies #[trigger] after.owned()[x] == before.owned()[x] by {
        assert(!Set::<nat>::empty().contains(x));
    }
    assert forall|x: nat| arrays.1 <= x < arrays.1 + width * n implies #[trigger] after.owned()[x] == before.owned()[x] by {
        assert(!Set::<nat>::empty().contains(x));
    }
    lemma_same_edges(after, before, arrays, n as int, width, e.ids);
    assert forall|a: nat| e.leaf <= a < e.leaf + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(before.owned().dom().contains(a));
    }
    lemma_leaf_word(after, e, width);
    lemma_leaf_word(before, e, width);
    assert forall|k: int| 0 <= k < e.sorted implies #[trigger] nth_of(after, e.leaf as int, k, e.ids) == nth_of(before, e.leaf as int, k, e.ids) by {
        assert(leaf_edges(after, e, width)[k].0 == leaf_edges(before, e, width)[k].0);
    }
}

/// Where directory `r` of the hub under `top` is among [`hub_pages`].
pub(in crate::bucket) open spec fn dir_at<M: Memory>(store: &Store<M>, top: int, r: int) -> int {
    heads(store, top).len() + r
}

/// Where leaf `i` of the hub under `top` is among [`hub_pages`].
pub(in crate::bucket) open spec fn leaf_at<M: Memory>(store: &Store<M>, top: int, i: int) -> int {
    heads(store, top).len() + dirs(store, top).len() + i
}

/// Where the hub's pages are among [`hub_pages`]: the top first, then those above the
/// directories, the directories, then the leaves.
pub(in crate::bucket) proof fn lemma_pages<M: Memory>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
    ensures
        ({
            let (pages, ts) = (hub_pages(store, top), tables(store, top));
            &&& pages.len() == leaf_at(store, top, hub_leaves(store, top).len() as int)
            &&& pages[0] == top
            &&& heads(store, top).len() == if level_of(word_of(store, top)) == 0 { 0 }
                else if level_of(word_of(store, top)) == 1 { 1 } else { 1 + count_of(word_of(store, top)) }
            &&& forall|h: int| 0 <= h < heads(store, top).len() ==> #[trigger] pages[h] == heads(store, top)[h]
            &&& forall|r: int| 0 <= r < ts.len() ==> #[trigger] directory_of(store, top, r) == pages[dir_at(store, top, r)]
            &&& forall|i: int| 0 <= i < hub_leaves(store, top).len() ==> #[trigger] hub_leaves(store, top)[i].leaf
                == pages[leaf_at(store, top, i)]
        }),
{
    lemma_tables(store, top, count, width);
    if level_of(word_of(store, top)) == 2 {
        lemma_upper(store, top, count, width);
    }
}

/// Where the pages of a hub without a level-2 top are among [`hub_pages`]: the top first, then a
/// root's directories, then the leaves.
pub(in crate::bucket) proof fn lemma_pages_low<M: Memory>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
        level_of(word_of(store, top)) <= 1,
    ensures
        ({
            let (pages, ts) = (hub_pages(store, top), tables(store, top));
            let below = if level_of(word_of(store, top)) == 0 { 0 } else { ts.len() as int };
            &&& pages.len() == 1 + below + hub_leaves(store, top).len()
            &&& pages[0] == top
            &&& level_of(word_of(store, top)) == 0 ==> dirs(store, top)[0] == top && ts.len() == 1
            &&& forall|r: int| 0 <= r < ts.len() ==> #[trigger] directory_of(store, top, r)
                == pages[if level_of(word_of(store, top)) == 0 { 0 } else { 1 + r }]
            &&& forall|i: int| 0 <= i < hub_leaves(store, top).len() ==> #[trigger] hub_leaves(store, top)[i].leaf
                == pages[1 + below + i]
        }),
{
    lemma_pages(store, top, count, width);
    lemma_tables(store, top, count, width);
    let (pages, ts) = (hub_pages(store, top), tables(store, top));
    assert forall|r: int| 0 <= r < ts.len() implies #[trigger] directory_of(store, top, r)
        == pages[if level_of(word_of(store, top)) == 0 { 0 } else { 1 + r }] by {
        assert(directory_of(store, top, r) == pages[dir_at(store, top, r)]);
    }
    assert forall|i: int| 0 <= i < hub_leaves(store, top).len() implies #[trigger] hub_leaves(store, top)[i].leaf
        == pages[1 + (if level_of(word_of(store, top)) == 0 { 0 } else { ts.len() as int }) + i] by {
        assert(hub_leaves(store, top)[i].leaf == pages[leaf_at(store, top, i)]);
    }
}

/// What [`lemma_leaf_rewrite`] asks of `after`: the leaf of `path` and its entry rewritten to
/// `e`, every other page of the hub kept.
pub(super) open spec fn rewrote_leaf<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry) -> bool {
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

/// The directories of a hub whose leaf of `path` was rewritten ([`rewrote_leaf`]): the same, but
/// the leaf's entry; its roots are as they were, and right if a directory's first leaf but the
/// hub's first keeps its fence.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_rewrite_tables<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
    requires
        rewrote_leaf(after, before, hub, path, e),
    ensures
        ({
            let top = hub.0;
            let ts = tables(before, top);
            let r = path_r(before, top, path);
            &&& forall|k: int| 0 <= k < ts.len() ==> {
                &&& #[trigger] directory_of(after, top, k) == directory_of(before, top, k)
                &&& word_of(after, directory_of(before, top, k)) == word_of(before, directory_of(before, top, k))
                &&& tables(after, top)[k] == table(after, directory_of(before, top, k))
            }
            &&& tables(after, top).len() == ts.len()
            &&& level_of(word_of(after, top)) == level_of(word_of(before, top))
            &&& word_of(after, top) == word_of(before, top)
            &&& heads(after, top) == heads(before, top)
            &&& roots(after, top) == roots(before, top)
            &&& groups(after, top) == groups(before, top)
            &&& dirs(after, top) == dirs(before, top)
            &&& forall|u: int| 0 <= u < roots(before, top).len()
                ==> word_of(after, #[trigger] roots(before, top)[u]) == word_of(before, roots(before, top)[u])
            &&& tables(after, top) == ts.update(r, ts[r].update(path.leaf as int, e))
            &&& hub_leaves(after, top) == hub_leaves(before, top).update(path_pos(before, top, path), e)
            &&& flat_at(tables(after, top), r) == flat_at(ts, r)
            &&& (r > 0 && path.leaf == 0 ==> e.fence == ts[r][0].fence) ==> root_ok(after, top) && directory_ok(after, top)
        }),
{
    let (top, count, width) = hub;
    let ts = tables(before, top);
    let (r, l, d) = (path_r(before, top, path), path.leaf as int, path.directory as int);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, width, path);
    lemma_tables(before, top, count, width);
    lemma_directory(before, top, count, width, r);
    lemma_kept_but(after, before, hub, r, pos);
    lemma_table_kept(after, before, d, entry_set(d, l), l);
    lemma_entry(e);
    assert(entry_in(after, d, l) == e);
    let t = ts[r].update(l, e);
    assert(table(after, d) =~= t);
    assert(directory_ok(after, d)) by {
        lemma_hub_page_owns(before, d);
        assert forall|a: nat| page_start(d) <= a < page_end(d) implies #[trigger] after.owned().dom().contains(a) by {
            assert(before.owned().dom().contains(a));
        }
    }
    lemma_spine(after, before, hub, r, t);
    assert forall|k: int| 0 <= k < ts.len() implies {
        &&& #[trigger] directory_of(after, top, k) == directory_of(before, top, k)
        &&& word_of(after, directory_of(before, top, k)) == word_of(before, directory_of(before, top, k))
        &&& tables(after, top)[k] == table(after, directory_of(before, top, k))
    } by {}
    if level_of(word_of(before, top)) == 0 {
        assert(dirs(before, top)[0] == top);
    }
    lemma_flat_update(ts, r, l, e);
}

/// The shape of a hub whose leaf of `path` was rewritten: the same pages and directories, the
/// leaf's entry replaced, and every other leaf kept.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rewrite_shape<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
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
            &&& dirs(after, top) == dirs(before, top)
            &&& tables(after, top) == tables(before, top).update(path_r(before, top, path), tables(before, top)[path_r(before, top, path)].update(path.leaf as int, e))
            &&& (path_r(before, top, path) > 0 && path.leaf == 0 ==> e.fence == tables(before, top)[path_r(before, top, path)][0].fence)
                ==> root_ok(after, top) && directory_ok(after, top)
        }),
{
    let (top, count, width) = hub;
    let (pages, leaves) = (hub_pages(before, top), hub_leaves(before, top));
    let r = path_r(before, top, path);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, width, path);
    lemma_rewrite_tables(after, before, hub, path, e);
    lemma_kept_but(after, before, hub, r, pos);
    assert forall|i: int| 0 <= i < leaves.len() && i != pos implies {
        &&& #[trigger] leaf_edges(after, leaves[i], width) == leaf_edges(before, leaves[i], width)
        &&& leaf_ok(after, leaves[i], width)
    } by {
        lemma_leaf_kept(after, before, leaves[i], width);
    }
    lemma_directory(before, top, count, width, r);
    assert(hub_pages(after, top) =~= pages);
    assert(directory_of(after, top, r) == directory_of(before, top, r));
    assert(word_of(after, path.directory as int) == word_of(before, path.directory as int));
    lemma_path_kept(after, before, top, path);
}

/// The edges, fences and targets of a hub whose leaf `pos` was replaced by `e`, every other
/// leaf's edges kept.
pub(in crate::bucket) proof fn lemma_rewrite_edges<M: Memory>(after: &Store<M>, before: &Store<M>, top: int, width: int, pos: int, e: Entry)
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
pub(super) proof fn lemma_leaf_rewrite<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
    requires
        rewrote_leaf(after, before, hub, path, e),
        leaf_ok(after, e, hub.2),
        fenced(
            hub_fences(before, hub.0).update(path_pos(before, hub.0, path), e.fence),
            hub_targets(before, hub.0, hub.2).update(path_pos(before, hub.0, path), leaf_edges(after, e, hub.2).map_values(|x: (u32, Seq<u8>)| x.0)),
        ),
        path_r(before, hub.0, path) > 0 && path.leaf == 0 ==> e.fence == entry_in(before, path.directory as int, 0).fence,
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
    let r = path_r(before, top, path);
    lemma_directory(before, top, count, width, r);
    lemma_path(before, top, count, width, path);
    assert(tables(before, top)[r][0] == entry_in(before, path.directory as int, 0));
}

/// Where the page holding `p` ends: a hub page's own end, for a small hub's directory at the
/// end of a leaf's page, that page's, and for a directory in an extent, the extent's. Any other
/// address holds just its own byte.
pub(in crate::bucket) open spec fn page_end(p: int) -> int {
    if p % PAGE as int == 0 || p % PAGE as int == BODY {
        p - p % (PAGE as int) + PAGE
    } else if in_extent(p) {
        p - p % 16 + extent_len(p % 16)
    } else {
        p + 1
    }
}

/// Where the bytes the graph holds for the hub page at `p` start: at `p`, but for a directory
/// in an extent, at the extent's start, a few bytes before.
pub(in crate::bucket) open spec fn page_start(p: int) -> int {
    if in_extent(p) && !(p % PAGE as int == 0 || p % PAGE as int == BODY) { p - p % 16 } else { p }
}

/// Where the bytes a write to the hub page at `p` may change end: past its body when it is
/// aligned, else at the end of its page.
pub(in crate::bucket) open spec fn body_end(p: int) -> int {
    if p % PAGE as int == 0 { p + BODY } else { page_end(p) }
}

/// An aligned page ends a page past its start, and its body [`BODY`] past it.
pub(in crate::bucket) broadcast proof fn lemma_aligned_end(p: int)
    requires
        p % PAGE as int == 0,
    ensures
        #[trigger] page_end(p) == p + PAGE,
        #[trigger] body_end(p) == p + BODY,
{
}

/// A hub page's body ends no later than its page.
pub(in crate::bucket) broadcast proof fn lemma_body_within(p: int)
    ensures
        #[trigger] body_end(p) <= page_end(p),
{
}

/// Whether `a` is in one of the pages at `pages`, from each to the end of its page.
pub(in crate::bucket) open spec fn in_pages(pages: Seq<int>, a: int) -> bool {
    exists|i: int| 0 <= i < pages.len() && page_start(#[trigger] pages[i]) <= a < page_end(pages[i])
}

/// The hub page at `p` is one of `pages`, or a nook whose page is.
pub(in crate::bucket) open spec fn page_in(pages: Seq<int>, p: int) -> bool {
    pages.contains(p) || (p % PAGE as int == BODY && pages.contains(p - BODY))
}

/// A byte of the hub page at `p`, which [`page_in`] `pages`, lies in one of them.
pub(in crate::bucket) proof fn lemma_page_in(pages: Seq<int>, p: int, a: int)
    requires
        page_in(pages, p),
        page_start(p) <= a < page_end(p),
    ensures
        in_pages(pages, a),
{
    if pages.contains(p) {
        let k = choose|k: int| 0 <= k < pages.len() && pages[k] == p;
        assert(page_start(pages[k]) <= a < page_end(pages[k]));
    } else {
        let k = choose|k: int| 0 <= k < pages.len() && pages[k] == p - BODY;
        lemma_not_extent(p);
        assert(pages[k] % PAGE as int == 0);
        lemma_not_extent(pages[k]);
        assert(page_start(pages[k]) <= a < page_end(pages[k]));
    }
}

/// `after` holds the graph's bytes `before` holds, as they were outside the hub's pages.
pub(in crate::bucket) open spec fn hub_frame<M: Memory>(after: &Store<M>, before: &Store<M>, top: int) -> bool {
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

/// A hub's page at `p`: an aligned page, the nook at the end of one, or a directory's extent.
pub(in crate::bucket) open spec fn hub_page_ok<M: Memory>(store: &Store<M>, p: int) -> bool {
    page_ok(store, p) || nook_ok(store, p) || extent_ok(store, p)
}

/// A directory in an extent is neither an aligned page nor a nook.
pub(in crate::bucket) proof fn lemma_extent_apart(p: int)
    requires
        in_extent(p),
    ensures
        p % PAGE as int != 0,
        p % PAGE as int != BODY,
{
    if p % PAGE as int == 0 || p % PAGE as int == BODY {
        lemma_not_extent(p);
    }
}

/// The graph holds every byte of a hub's page or nook to the end of its page, or of a
/// directory's extent to the end of the extent, and the page is below the top of memory.
pub(in crate::bucket) proof fn lemma_hub_page_owns<M: Memory>(store: &Store<M>, p: int)
    requires
        hub_page_ok(store, p),
    ensures
        0 <= p,
        p % PAGE as int == 0 || p % PAGE as int == BODY || in_extent(p),
        forall|a: nat| page_start(p) <= a < page_end(p) ==> #[trigger] store.owned().dom().contains(a),
        page_start(p) <= p,
        body_end(p) <= page_end(p) <= u64::MAX,
        p % PAGE as int == 0 ==> page_end(p) == p + PAGE && body_end(p) == p + BODY,
        p % PAGE as int == BODY ==> page_end(p) == p + (PAGE - BODY) && body_end(p) == page_end(p),
        in_extent(p) ==> page_end(p) == p - p % 16 + extent_len(p % 16) && body_end(p) == page_end(p),
        in_extent(p) ==> p % PAGE as int != 0 && p % PAGE as int != BODY,
{
    if in_extent(p) {
        lemma_extent_apart(p);
        assert forall|a: nat| page_start(p) <= a < page_end(p) implies #[trigger] store.owned().dom().contains(a) by {
            assert(p - p % 16 <= a < p - p % 16 + extent_len(p % 16));
        }
    } else {
        lemma_not_extent_ok(store, p);
    }
}

/// A hub page not in an extent is an aligned page or a nook.
proof fn lemma_not_extent_ok<M: Memory>(store: &Store<M>, p: int)
    requires
        hub_page_ok(store, p),
        !in_extent(p),
    ensures
        page_ok(store, p) || nook_ok(store, p),
        p % PAGE as int == 0 ==> page_end(p) == p + PAGE,
        p % PAGE as int == BODY ==> page_end(p) == p + (PAGE - BODY),
{
}

/// Two hub pages or nooks whose bodies share a byte are the same.
pub(in crate::bucket) proof fn lemma_body_apart(p: int, q: int, a: int)
    requires
        p % PAGE as int == 0 || p % PAGE as int == BODY,
        q % PAGE as int == 0 || q % PAGE as int == BODY,
        p <= a < body_end(p),
        q <= a < body_end(q),
    ensures
        p == q,
{
    assert(p == q) by (nonlinear_arith)
        requires p % 4096 == 0 || p % 4096 == 4032, q % 4096 == 0 || q % 4096 == 4032,
            p <= a, q <= a,
            p % 4096 == 0 ==> a < p + 4032, p % 4096 == 4032 ==> a < p - p % 4096 + 4096,
            q % 4096 == 0 ==> a < q + 4032, q % 4096 == 4032 ==> a < q - q % 4096 + 4096;
}

/// The aligned page at `q` that shares a byte with the page holding the hub page or nook at `p`
/// is that page.
pub(in crate::bucket) proof fn lemma_page_host(p: int, q: int, a: int)
    requires
        p % PAGE as int == 0 || p % PAGE as int == BODY,
        q % PAGE as int == 0,
        p <= a < page_end(p),
        q <= a < q + PAGE,
    ensures
        q == p - p % PAGE as int,
{
    let h = p - p % PAGE as int;
    assert(h % 4096 == 0) by (nonlinear_arith)
        requires p % 4096 == 0 || p % 4096 == 4032, h == p - p % 4096;
    assert(h <= a < h + 4096);
    lemma_page_apart(h, q, a);
}

/// An extent lies within one page, and starts past that page's start.
pub(in crate::bucket) proof fn lemma_extent_in_page(p: int)
    requires
        in_extent(p),
    ensures
        p - p % 16 - (p - p % 16) % PAGE as int == p - p % PAGE as int,
        (p - p % 16) % PAGE as int + extent_len(p % 16) <= PAGE,
        p % PAGE as int == p % 16 + (p - p % 16) % PAGE as int,
{
    let s = p - p % 16;
    let t = p % 16;
    assert(s % 4096 == p % 4096 - t && s - s % 4096 == p - p % 4096) by (nonlinear_arith)
        requires s == p - p % 16, t == p % 16, 1 <= t <= 5;
    if t == 1 {
        assert(s % 4096 + 2048 <= 4096) by (nonlinear_arith)
            requires s % 2048 == 0;
    } else if t == 2 {
        assert(s % 4096 + 1024 <= 4096) by (nonlinear_arith)
            requires s % 1024 == 0;
    } else if t == 3 {
        assert(s % 4096 + 512 <= 4096) by (nonlinear_arith)
            requires s % 512 == 0;
    } else if t == 4 {
        assert(s % 4096 + 256 <= 4096) by (nonlinear_arith)
            requires s % 256 == 0;
    } else if t == 5 {
        assert(s % 4096 + 128 <= 4096) by (nonlinear_arith)
            requires s % 128 == 0;
    }
}

/// Anything that starts within the page holding `q` ends no later.
pub(in crate::bucket) proof fn lemma_same_page(q: int, p: int)
    requires
        q <= p < page_end(q),
    ensures
        page_end(p) <= page_end(q),
{
    if q % PAGE as int == 0 || q % PAGE as int == BODY {
        assert(p - p % 4096 == q - q % 4096) by (nonlinear_arith)
            requires q <= p, p < q - q % 4096 + 4096;
        if in_extent(p) && !(p % PAGE as int == 0 || p % PAGE as int == BODY) {
            lemma_extent_in_page(p);
        }
    } else if in_extent(q) {
        lemma_extent_in_page(q);
        lemma_extents_nest(q, p);
    }
}

/// Anything that starts within the extent holding `q` ends no later: an aligned page cannot,
/// a nook ends with the extent at the end of its page, and an extent nests in it.
#[verifier::spinoff_prover]
proof fn lemma_extents_nest(q: int, p: int)
    requires
        in_extent(q),
        !(q % PAGE as int == 0 || q % PAGE as int == BODY),
        q <= p < q - q % 16 + extent_len(q % 16),
    ensures
        page_end(p) <= page_end(q),
{
    let (s, t) = (q - q % 16, q % 16);
    lemma_extent_in_page(q);
    assert(p - p % 4096 == s - s % 4096) by (nonlinear_arith)
        requires s <= p, p < s - s % 4096 + 4096;
    if p % PAGE as int == 0 || p % PAGE as int == BODY {
        assert(p % 4096 == 4032);
        lemma_nook_in_extent(s, t, p);
    } else if in_extent(p) {
        let (s2, t2) = (p - p % 16, p % 16);
        assert(s <= s2) by (nonlinear_arith)
            requires s == q - q % 16, s2 == p - p % 16, q <= p;
        lemma_extent_nests(s, t, s2, t2, p, q);
    }
}

/// An extent aligned to its size that holds the nook at offset [`BODY`] of a page ends with
/// that page.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_nook_in_extent(s: int, t: int, p: int)
    requires
        1 <= t <= 5,
        s % extent_len(t) == 0,
        s <= p < s + extent_len(t),
        p % 4096 == 4032,
    ensures
        s + extent_len(t) == p - p % 4096 + 4096,
{
    if t == 1 {
        assert(s + 2048 == p + 64);
    } else if t == 2 {
        assert(s + 1024 == p + 64);
    } else if t == 3 {
        assert(s + 512 == p + 64);
    } else if t == 4 {
        assert(s + 256 == p + 64);
    } else {
        assert(s + 128 == p + 64);
    }
}

/// Two extents aligned to their sizes, the second starting within the first and its directory
/// no earlier, nest.
proof fn lemma_extent_nests(s: int, t: int, s2: int, t2: int, p: int, q: int)
    requires
        1 <= t <= 5,
        1 <= t2 <= 5,
        s % 16 == 0,
        s2 % 16 == 0,
        s % extent_len(t) == 0,
        s2 % extent_len(t2) == 0,
        q == s + t,
        p == s2 + t2,
        q <= p,
        s <= s2 < s + extent_len(t),
    ensures
        s2 + extent_len(t2) <= s + extent_len(t),
{
    let (l, l2) = (extent_len(t), extent_len(t2));
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s, l);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s2, l2);
    let (k, k2) = (s / l, s2 / l2);
    assert(s == l * k && s2 == l2 * k2);
    assert(l2 > l ==> s2 > s);
    if t == 1 {
        lemma_extent_nests_in(s, s2, k, k2, 2048, l2, t2);
    } else if t == 2 {
        lemma_extent_nests_in(s, s2, k, k2, 1024, l2, t2);
    } else if t == 3 {
        lemma_extent_nests_in(s, s2, k, k2, 512, l2, t2);
    } else if t == 4 {
        lemma_extent_nests_in(s, s2, k, k2, 256, l2, t2);
    } else {
        lemma_extent_nests_in(s, s2, k, k2, 128, l2, t2);
    }
}

/// [`lemma_extent_nests`] for an outer extent of `l` bytes, `k` of them in.
proof fn lemma_extent_nests_in(s: int, s2: int, k: int, k2: int, l: int, l2: int, t2: int)
    requires
        l == 2048 || l == 1024 || l == 512 || l == 256 || l == 128,
        1 <= t2 <= 5,
        l2 == extent_len(t2),
        s == l * k,
        s2 == l2 * k2,
        s <= s2 < s + l,
        l2 > l ==> s2 > s,
    ensures
        s2 + l2 <= s + l,
{
    if l == 2048 {
        if t2 == 1 {
            assert(s2 + 2048 <= s + 2048) by (nonlinear_arith)
                requires s == 2048 * k, s2 == 2048 * k2, s <= s2, s2 < s + 2048;
        } else if t2 == 2 {
            assert(s2 + 1024 <= s + 2048) by (nonlinear_arith)
                requires s == 2048 * k, s2 == 1024 * k2, s <= s2, s2 < s + 2048;
        } else if t2 == 3 {
            assert(s2 + 512 <= s + 2048) by (nonlinear_arith)
                requires s == 2048 * k, s2 == 512 * k2, s <= s2, s2 < s + 2048;
        } else if t2 == 4 {
            assert(s2 + 256 <= s + 2048) by (nonlinear_arith)
                requires s == 2048 * k, s2 == 256 * k2, s <= s2, s2 < s + 2048;
        } else if t2 == 5 {
            assert(s2 + 128 <= s + 2048) by (nonlinear_arith)
                requires s == 2048 * k, s2 == 128 * k2, s <= s2, s2 < s + 2048;
        }
    } else if l == 1024 {
        if t2 == 1 {
            assert(s2 + 2048 <= s + 1024) by (nonlinear_arith)
                requires s == 1024 * k, s2 == 2048 * k2, s2 > s, s <= s2, s2 < s + 1024;
        } else if t2 == 2 {
            assert(s2 + 1024 <= s + 1024) by (nonlinear_arith)
                requires s == 1024 * k, s2 == 1024 * k2, s <= s2, s2 < s + 1024;
        } else if t2 == 3 {
            assert(s2 + 512 <= s + 1024) by (nonlinear_arith)
                requires s == 1024 * k, s2 == 512 * k2, s <= s2, s2 < s + 1024;
        } else if t2 == 4 {
            assert(s2 + 256 <= s + 1024) by (nonlinear_arith)
                requires s == 1024 * k, s2 == 256 * k2, s <= s2, s2 < s + 1024;
        } else if t2 == 5 {
            assert(s2 + 128 <= s + 1024) by (nonlinear_arith)
                requires s == 1024 * k, s2 == 128 * k2, s <= s2, s2 < s + 1024;
        }
    } else if l == 512 {
        if t2 == 1 {
            assert(s2 + 2048 <= s + 512) by (nonlinear_arith)
                requires s == 512 * k, s2 == 2048 * k2, s2 > s, s <= s2, s2 < s + 512;
        } else if t2 == 2 {
            assert(s2 + 1024 <= s + 512) by (nonlinear_arith)
                requires s == 512 * k, s2 == 1024 * k2, s2 > s, s <= s2, s2 < s + 512;
        } else if t2 == 3 {
            assert(s2 + 512 <= s + 512) by (nonlinear_arith)
                requires s == 512 * k, s2 == 512 * k2, s <= s2, s2 < s + 512;
        } else if t2 == 4 {
            assert(s2 + 256 <= s + 512) by (nonlinear_arith)
                requires s == 512 * k, s2 == 256 * k2, s <= s2, s2 < s + 512;
        } else if t2 == 5 {
            assert(s2 + 128 <= s + 512) by (nonlinear_arith)
                requires s == 512 * k, s2 == 128 * k2, s <= s2, s2 < s + 512;
        }
    } else if l == 256 {
        if t2 == 1 {
            assert(s2 + 2048 <= s + 256) by (nonlinear_arith)
                requires s == 256 * k, s2 == 2048 * k2, s2 > s, s <= s2, s2 < s + 256;
        } else if t2 == 2 {
            assert(s2 + 1024 <= s + 256) by (nonlinear_arith)
                requires s == 256 * k, s2 == 1024 * k2, s2 > s, s <= s2, s2 < s + 256;
        } else if t2 == 3 {
            assert(s2 + 512 <= s + 256) by (nonlinear_arith)
                requires s == 256 * k, s2 == 512 * k2, s2 > s, s <= s2, s2 < s + 256;
        } else if t2 == 4 {
            assert(s2 + 256 <= s + 256) by (nonlinear_arith)
                requires s == 256 * k, s2 == 256 * k2, s <= s2, s2 < s + 256;
        } else if t2 == 5 {
            assert(s2 + 128 <= s + 256) by (nonlinear_arith)
                requires s == 256 * k, s2 == 128 * k2, s <= s2, s2 < s + 256;
        }
    } else if l == 128 {
        if t2 == 1 {
            assert(s2 + 2048 <= s + 128) by (nonlinear_arith)
                requires s == 128 * k, s2 == 2048 * k2, s2 > s, s <= s2, s2 < s + 128;
        } else if t2 == 2 {
            assert(s2 + 1024 <= s + 128) by (nonlinear_arith)
                requires s == 128 * k, s2 == 1024 * k2, s2 > s, s <= s2, s2 < s + 128;
        } else if t2 == 3 {
            assert(s2 + 512 <= s + 128) by (nonlinear_arith)
                requires s == 128 * k, s2 == 512 * k2, s2 > s, s <= s2, s2 < s + 128;
        } else if t2 == 4 {
            assert(s2 + 256 <= s + 128) by (nonlinear_arith)
                requires s == 128 * k, s2 == 256 * k2, s2 > s, s <= s2, s2 < s + 128;
        } else if t2 == 5 {
            assert(s2 + 128 <= s + 128) by (nonlinear_arith)
                requires s == 128 * k, s2 == 128 * k2, s <= s2, s2 < s + 128;
        }
    }
}

/// Entry `l` of the directory at `d` that lists more than `l` lies in its body.
pub(in crate::bucket) proof fn lemma_entry_in_body(d: int, l: int)
    requires
        d % PAGE as int == 0 || d % PAGE as int == BODY || in_extent(d),
        0 <= l < dir_max(d),
    ensures
        d <= entry_spec(d, l),
        entry_spec(d, l) + ENTRY <= body_end(d),
{
    if in_extent(d) && !(d % PAGE as int == 0 || d % PAGE as int == BODY) {
        let x = extent_len(d % 16) - d % 16 - DIRECTORY_HEADER;
        assert(l < x / 12);
        assert(12 * l + 12 <= x);
    }
}

/// No byte is in both the body of the hub page at `p` and that at `q`.
pub(in crate::bucket) open spec fn bodies_apart(p: int, q: int) -> bool {
    forall|a: int| #[trigger] in_body(p, a) ==> !in_body(q, a)
}

/// Whether `a` is in the body of the hub page at `p`.
pub(in crate::bucket) open spec fn in_body(p: int, a: int) -> bool {
    p <= a < body_end(p)
}

/// Two pages of a right hub have no body byte in common.
pub(in crate::bucket) proof fn lemma_hub_bodies_apart<M: Memory>(store: &Store<M>, top: int, count: int, width: int, i: int, j: int)
    requires
        hub_ok(store, top, count, width),
        0 <= i < hub_pages(store, top).len(),
        0 <= j < hub_pages(store, top).len(),
        i != j,
    ensures
        bodies_apart(hub_pages(store, top)[i], hub_pages(store, top)[j]),
{
    let pages = hub_pages(store, top);
    assert forall|a: int| #[trigger] in_body(pages[i], a) implies !in_body(pages[j], a) by {
        if in_body(pages[j], a) {
            lemma_bodies_apart(store, top, count, width, (i, j), a);
            if i < j {
                assert(pages[i] != pages[j]);
            } else {
                assert(pages[j] != pages[i]);
            }
        }
    }
}

/// The directory at `top`, in one of the graph's extents, shares no byte with a page none of
/// whose bytes the graph holds.
pub(in crate::bucket) proof fn lemma_off_fresh<M: Memory>(store: &Store<M>, top: int, p: int)
    requires
        directory_ok(store, top),
        in_extent(top),
        forall|a: nat| p <= a < p + PAGE ==> !#[trigger] store.owned().contains_key(a),
    ensures
        off_page(top - top % 16, page_end(top), p),
{
    lemma_hub_page_owns(store, top);
    let s = top - top % 16;
    if !off_page(s, page_end(top), p) {
        let a = if s < p { p } else { s };
        assert(store.owned().dom().contains(a as nat));
        assert(!store.owned().contains_key(a as nat));
    }
}

/// A page none of whose bytes the graph holds shares no body byte with a hub page it holds.
pub(in crate::bucket) proof fn lemma_fresh_body_apart<M: Memory>(store: &Store<M>, d: int, p: int)
    requires
        hub_page_ok(store, d),
        p % PAGE as int == 0,
        forall|a: nat| p <= a < p + PAGE ==> !#[trigger] store.owned().contains_key(a),
    ensures
        bodies_apart(p, d),
{
    lemma_hub_page_owns(store, d);
    assert forall|a: int| #[trigger] in_body(p, a) implies !in_body(d, a) by {
        if in_body(d, a) {
            assert(store.owned().dom().contains(a as nat));
        }
    }
}

/// A right hub whose top is in an extent, and whose leaves were rewritten in place and one
/// listed that the graph did not hold, keeps its leaves off the extent.
pub(in crate::bucket) proof fn lemma_off_inserted<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), pos: int, es: (Entry, Entry))
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        in_extent(hub.0),
        0 <= pos < hub_leaves(before, hub.0).len(),
        es.0.leaf == hub_leaves(before, hub.0)[pos].leaf,
        hub_leaves(after, hub.0) == hub_leaves(before, hub.0).update(pos, es.0).insert(pos + 1, es.1),
        forall|a: nat| es.1.leaf <= a < es.1.leaf + PAGE ==> !#[trigger] before.owned().contains_key(a),
    ensures
        forall|i: int| 0 <= i < hub_leaves(after, hub.0).len()
            ==> off_page(hub.0 - hub.0 % 16, page_end(hub.0), #[trigger] hub_leaves(after, hub.0)[i].leaf as int),
{
    let top = hub.0;
    let (old, new) = (hub_leaves(before, top), hub_leaves(after, top));
    assert forall|i: int| 0 <= i < new.len() implies off_page(top - top % 16, page_end(top), #[trigger] new[i].leaf as int) by {
        if i < pos {
            assert(new[i] == old[i]);
        } else if i == pos {
            assert(new[i] == es.0);
            assert(off_page(top - top % 16, page_end(top), old[pos].leaf as int));
        } else if i == pos + 1 {
            assert(new[i] == es.1);
            lemma_off_fresh(before, top, es.1.leaf as int);
        } else {
            assert(new[i] == old[i - 1]);
        }
    }
}

/// A right hub of one directory has as many leaves as its top lists.
pub(in crate::bucket) proof fn lemma_lone_count<M: Memory>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
        level_of(word_of(store, top)) == 0,
    ensures
        hub_leaves(store, top).len() == count_of(word_of(store, top)),
{
    lemma_tables(store, top, count, width);
    let ts = tables(store, top);
    assert(ts =~= seq![table(store, top)]);
    lemma_flat_one(table(store, top));
}

/// A right hub whose top, when in an extent, is not full has fewer leaves than the extent
/// lists.
pub(super) proof fn lemma_extent_roomy<M: Memory>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
        in_extent(top) ==> count_of(word_of(store, top)) < dir_max(top),
    ensures
        in_extent(top) ==> hub_leaves(store, top).len() < dir_max(top),
{
    if in_extent(top) {
        lemma_pages(store, top, count, width);
        lemma_extent_apart(top);
        lemma_extent_top(store, top, count, width, 0);
        lemma_lone_count(store, top, count, width);
    }
}

/// A full directory of a right hub whose top, when in an extent, is not full is not in an
/// extent.
pub(super) proof fn lemma_full_not_extent<M: Memory>(store: &Store<M>, top: int, count: int, width: int, path: Path)
    requires
        hub_ok(store, top, count, width),
        path_ok(store, top, path),
        in_extent(top) ==> hub_leaves(store, top).len() < dir_max(top),
    ensures
        path.leaves == dir_max(path.directory as int) ==> !in_extent(path.directory as int),
{
    if path.leaves == dir_max(path.directory as int) && in_extent(path.directory as int) {
        lemma_path(store, top, count, width, path);
        lemma_pages(store, top, count, width);
        let r = path_r(store, top, path);
        lemma_directory(store, top, count, width, r);
        lemma_extent_apart(path.directory as int);
        lemma_extent_top(store, top, count, width, dir_at(store, top, r));
        lemma_lone_count(store, top, count, width);
    }
}

/// Only the top of a right hub may be in an extent, and then it is its only directory.
pub(in crate::bucket) proof fn lemma_extent_top<M: Memory>(store: &Store<M>, top: int, count: int, width: int, i: int)
    requires
        hub_ok(store, top, count, width),
        0 <= i < hub_pages(store, top).len(),
        !(hub_pages(store, top)[i] % PAGE as int == 0 || hub_pages(store, top)[i] % PAGE as int == BODY),
    ensures
        i == 0,
        hub_pages(store, top)[i] == top,
        in_extent(top),
        level_of(word_of(store, top)) == 0,
        heads(store, top).len() == 0,
        dirs(store, top).len() == 1,
        forall|j: int| 0 <= j < hub_leaves(store, top).len() ==> #[trigger] leaf_at(store, top, j) == 1 + j,
{
    lemma_page_ok(store, top, count, width, i);
    lemma_pages(store, top, count, width);
    lemma_hub_page_owns(store, hub_pages(store, top)[i]);
}

/// Two pages of a right hub whose bodies share a byte are the same.
pub(in crate::bucket) proof fn lemma_bodies_apart<M: Memory>(store: &Store<M>, top: int, count: int, width: int, ij: (int, int), a: int)
    requires
        hub_ok(store, top, count, width),
        0 <= ij.0 < hub_pages(store, top).len(),
        0 <= ij.1 < hub_pages(store, top).len(),
        hub_pages(store, top)[ij.0] <= a < body_end(hub_pages(store, top)[ij.0]),
        hub_pages(store, top)[ij.1] <= a < body_end(hub_pages(store, top)[ij.1]),
    ensures
        hub_pages(store, top)[ij.0] == hub_pages(store, top)[ij.1],
{
    let (i, j) = ij;
    let pages = hub_pages(store, top);
    lemma_page_ok(store, top, count, width, i);
    lemma_page_ok(store, top, count, width, j);
    lemma_hub_page_owns(store, pages[i]);
    lemma_hub_page_owns(store, pages[j]);
    let placed_i = pages[i] % PAGE as int == 0 || pages[i] % PAGE as int == BODY;
    let placed_j = pages[j] % PAGE as int == 0 || pages[j] % PAGE as int == BODY;
    if placed_i && placed_j {
        lemma_body_apart(pages[i], pages[j], a);
    } else if !placed_i {
        lemma_extent_top(store, top, count, width, i);
        lemma_extent_leaf(store, top, count, width, j, a);
    } else {
        lemma_extent_top(store, top, count, width, j);
        lemma_extent_leaf(store, top, count, width, i, a);
    }
}

/// A right hub whose top is in an extent has every other page off the extent.
pub(in crate::bucket) proof fn lemma_extent_off<M: Memory>(store: &Store<M>, top: int, count: int, width: int, j: int)
    requires
        hub_ok(store, top, count, width),
        in_extent(top),
        0 < j < hub_pages(store, top).len(),
    ensures
        off_page(top - top % 16, page_end(top), hub_pages(store, top)[j]),
        hub_pages(store, top)[j] % PAGE as int == 0,
{
    lemma_pages(store, top, count, width);
    lemma_extent_apart(top);
    lemma_extent_top(store, top, count, width, 0);
    assert(leaf_at(store, top, j - 1) == j);
    assert(off_page(top - top % 16, page_end(top), hub_leaves(store, top)[j - 1].leaf as int));
    lemma_page_ok(store, top, count, width, j);
}

/// No byte of a leaf's body is in its hub's extent.
proof fn lemma_extent_leaf<M: Memory>(store: &Store<M>, top: int, count: int, width: int, j: int, a: int)
    requires
        hub_ok(store, top, count, width),
        in_extent(top),
        level_of(word_of(store, top)) == 0,
        0 <= j < hub_pages(store, top).len(),
        top <= a < body_end(top),
        hub_pages(store, top)[j] <= a < body_end(hub_pages(store, top)[j]),
    ensures
        hub_pages(store, top)[j] == top,
{
    lemma_pages(store, top, count, width);
    if j > 0 {
        let pages = hub_pages(store, top);
        let leaf = hub_leaves(store, top)[j - 1];
        assert(leaf_at(store, top, j - 1) == j);
        assert(off_page(top - top % 16, page_end(top), leaf.leaf as int));
        lemma_page_ok(store, top, count, width, j);
        lemma_hub_page_owns(store, pages[j]);
        assert(false);
    }
}

/// Every page of a right hub is aligned, the graph's, and below the top of memory; its top may
/// instead be a nook.
pub(in crate::bucket) proof fn lemma_page_ok<M: Memory>(store: &Store<M>, top: int, count: int, width: int, i: int)
    requires
        hub_ok(store, top, count, width),
        0 <= i < hub_pages(store, top).len(),
    ensures
        hub_page_ok(store, hub_pages(store, top)[i]),
        hub_pages(store, top)[i] % PAGE as int == 0 ==> page_ok(store, hub_pages(store, top)[i]),
        i > 0 || level_of(word_of(store, top)) >= 1 ==> page_ok(store, hub_pages(store, top)[i]),
{
    lemma_pages(store, top, count, width);
    lemma_tables(store, top, count, width);
    let (pages, ts) = (hub_pages(store, top), tables(store, top));
    let hs = heads(store, top).len() as int;
    if i >= hs + ts.len() {
        assert(hub_leaves(store, top)[i - hs - ts.len()].leaf == pages[i]);
        assert(leaf_ok(store, hub_leaves(store, top)[i - hs - ts.len()], width));
    } else if i >= hs {
        lemma_directory(store, top, count, width, i - hs);
        assert(directory_of(store, top, i - hs) == pages[i]);
    } else if i >= 1 {
        lemma_upper(store, top, count, width);
        lemma_root(store, top, count, width, i - 1);
    }
}

/// What a write to one leaf and its entry leaves of `before`: its bytes changed only in the
/// body of the page at `leaf` and in entry `l` of the directory at `d`, which now spells `e`.
pub(in crate::bucket) open spec fn touched_leaf<M: Memory>(after: &Store<M>, before: &Store<M>, at: (int, int, int), e: Entry) -> bool {
    let (leaf, d, l) = at;
    &&& after.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(leaf <= a < leaf + BODY)
        && !entry_set(d, l).contains(a) ==> after.owned()[a] == before.owned()[a]
    &&& bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) == entry_bytes(e)
}

/// A write to just the leaf of `path` and its entry rewrites the leaf in the sense of
/// [`lemma_leaf_rewrite`] and keeps the graph outside the hub's pages.
pub(super) proof fn lemma_touched_leaf<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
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
    lemma_directory(before, top, count, width, path_r(before, hub.0, path));
        let di = dir_at(before, top, path_r(before, hub.0, path));
    let li = leaf_at(before, top, pos);
    assert(pages[di] == d && pages[li] == e.leaf);
    assert(di != li);
    assert(d != e.leaf);
    lemma_page_ok(before, top, count, width, di);
    lemma_hub_page_owns(before, d);
    lemma_page_ok(before, top, count, width, li);
    lemma_hub_page_owns(before, e.leaf as int);
    assert(leaf_ok(before, entry_in(before, d, l), width));
    lemma_entry_in_body(d, l);
    assert forall|a: nat| d <= a < body_end(d) && !entry_set(d, l).contains(a)
        implies #[trigger] after.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
        if e.leaf <= a < e.leaf + BODY {
            lemma_bodies_apart(before, top, count, width, (di, li), a as int);
        }
    }
    assert forall|i: int| 0 <= i < pages.len() && pages[i] != d && pages[i] != e.leaf
        implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, top, count, width, i);
        lemma_hub_page_owns(before, pages[i]);
        assert forall|a: nat| pages[i] <= a < body_end(pages[i]) && !Set::<nat>::empty().contains(a)
            implies #[trigger] after.owned()[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            if e.leaf <= a < e.leaf + BODY {
                lemma_bodies_apart(before, top, count, width, (i, li), a as int);
            }
            if entry_set(d, l).contains(a) {
                lemma_bodies_apart(before, top, count, width, (i, di), a as int);
            }
        }
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(pages, a as int)
        implies after.owned()[a] == before.owned()[a] by {
        if e.leaf <= a < e.leaf + BODY {
            assert(page_start(pages[li]) <= a < page_end(pages[li]));
        }
        if entry_set(d, l).contains(a) {
            assert(page_start(pages[di]) <= a < page_end(pages[di]));
        }
    }
}

/// An entry read from a directory fits its bytes.
pub(in crate::bucket) proof fn lemma_entry_in_fits<M: Memory>(store: &Store<M>, d: int, i: int)
    ensures
        entry_fits(entry_in(store, d, i)),
{
    let bytes = bytes_of(store.owned(), entry_spec(d, i) as nat, ENTRY as nat);
    let t = u16_of(bytes.subrange(10, 12));
    assert(t & 0x7FFF < 0x8000) by (bit_vector);
    let x = u32_of(bytes.subrange(4, 8)) as int;
    assert((x * 4096) % 4096 == 0 && (x * 4096) / 4096 == x) by (nonlinear_arith)
        requires 0 <= x <= u32::MAX;
}

/// A leaf's page holds none of its entry's bytes.
pub(super) proof fn lemma_leaf_apart<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
    ensures
        forall|a: nat| entry_in(store, path.directory as int, path.leaf as int).leaf <= a
            < entry_in(store, path.directory as int, path.leaf as int).leaf + BODY
            ==> !#[trigger] entry_set(path.directory as int, path.leaf as int).contains(a),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let leaf = entry_in(store, d, l).leaf;
    let r = path_r(store, hub.0, path);
    let pos = path_pos(store, top, path);
    lemma_path(store, top, count, w, path);
    lemma_pages(store, top, count, w);
    let di = dir_at(store, top, r);
    let li = leaf_at(store, top, pos);
    lemma_directory(store, top, count, w, r);
    lemma_tables(store, top, count, w);
    assert(hub_pages(store, top)[di] == d && hub_pages(store, top)[leaf_at(store, top, pos)] == leaf);
    assert(d != leaf);
    lemma_page_ok(store, top, count, w, di);
    assert(leaf_ok(store, entry_in(store, d, l), w));
    lemma_hub_page_owns(store, d);
    lemma_page_ok(store, top, count, w, li);
    lemma_hub_page_owns(store, leaf as int);
    lemma_entry_in_body(d, l);
    assert forall|a: nat| leaf <= a < leaf + BODY implies !#[trigger] entry_set(d, l).contains(a) by {
        if entry_set(d, l).contains(a) {
            lemma_bodies_apart(store, top, count, w, (di, li), a as int);
        }
    }
}

/// The fence of entry `i` of a directory is the word that starts it.
pub(in crate::bucket) proof fn lemma_fence<M: Memory>(store: &Store<M>, d: int, i: int)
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
pub(in crate::bucket) proof fn lemma_leaf(width: int, i: int, ids: Ids)
    requires
        0 <= width <= MAX_WIDTH,
        0 <= i <= leaf_cap_of(width, ids),
    ensures
        1 <= leaf_cap_of(width, ids) <= 2016,
        ids.off(leaf_cap_of(width, ids)) + width * i <= BODY,
        ids.off(leaf_cap_of(width, ids)) + width * i <= PAGE,
        ids.off(i) <= ids.off(leaf_cap_of(width, ids)),
        0 <= ids.off(i),
        0 <= width * i,
{
    let z = ids.size();
    let cap = leaf_cap_of(width, ids);
    ids.lemma_off(cap);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(BODY as int, z + width);
    assert(z * cap + width * i <= BODY && 1 <= cap <= 2016 && 0 <= width * i) by (nonlinear_arith)
        requires BODY == (z + width) * cap + BODY as int % (z + width), 0 <= BODY as int % (z + width) < z + width,
            2 <= z <= 4, 0 <= width <= 32, 0 <= i <= cap, BODY == 4032;
}

/// An edge more fits a leaf's arrays beside those before it.
pub(in crate::bucket) proof fn lemma_leaf_next(width: int, i: int, ids: Ids)
    requires
        0 <= width <= MAX_WIDTH,
        0 <= i < leaf_cap_of(width, ids),
    ensures
        ids.off(i) + ids.size() <= ids.off(leaf_cap_of(width, ids)),
        width * i + width <= BODY,
        ids.off(leaf_cap_of(width, ids)) + width * i + width <= BODY,
{
    lemma_leaf(width, i + 1, ids);
    ids.lemma_off(i);
    assert(width * (i + 1) == width * i + width) by (nonlinear_arith);
}

/// No edge of the leaf of `e` is one `want` admits for `target`.
pub(in crate::bucket) open spec fn lacks_wanted<M: Memory>(store: &Store<M>, e: Entry, width: int, want: Want<'_>, target: u32) -> bool {
    forall|i: int| 0 <= i < e.sorted + e.tail ==> !want.admits(#[trigger] leaf_edges(store, e, width)[i], target)
}

/// A leaf holding an edge `want` admits for `target` holds `target`.
pub(in crate::bucket) proof fn lemma_wanted_targets<M: Memory>(store: &Store<M>, top: int, width: int, want: Want<'_>, target: u32, m: int)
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
pub(in crate::bucket) proof fn lemma_leaf_arrays<M: Memory>(store: &Store<M>, e: Entry, width: int)
    requires
        leaf_ok(store, e, width),
    ensures
        arrays_wf(store, leaf_arrays(e.leaf, width, e.ids), e.sorted + e.tail, width, e.ids),
{
    lemma_leaf(width, e.sorted + e.tail, e.ids);
}

/// The index of the path's root among the hub's.
pub(super) open spec fn path_u(p: Path) -> int {
    match p.upper {
        None => 0,
        Some(x) => x.1 as int,
    }
}

/// The index of the path's directory in [`tables`].
pub(super) open spec fn path_r<M: Memory>(store: &Store<M>, top: int, p: Path) -> int {
    match p.root {
        None => 0,
        Some(x) => root_base(store, top, path_u(p)) + x.1,
    }
}

/// The index of the path's leaf among the hub's leaves.
pub(super) open spec fn path_pos<M: Memory>(store: &Store<M>, top: int, p: Path) -> int {
    flat_at(tables(store, top), path_r(store, top, p)) + p.leaf
}

/// The path names a leaf of the hub under `top`.
pub(super) open spec fn path_ok<M: Memory>(store: &Store<M>, top: int, p: Path) -> bool {
    &&& 0 <= path_r(store, top, p) < tables(store, top).len()
    &&& p.directory == directory_of(store, top, path_r(store, top, p))
    &&& p.leaves == count_of(word_of(store, p.directory as int))
    &&& p.leaf < p.leaves
    &&& match p.root {
        None => level_of(word_of(store, top)) == 0 && p.upper is None,
        Some(x) => {
            &&& 0 <= path_u(p) < roots(store, top).len()
            &&& x.0 == roots(store, top)[path_u(p)]
            &&& x.2 == count_of(word_of(store, x.0 as int))
            &&& x.1 < x.2
            &&& match p.upper {
                None => level_of(word_of(store, top)) == 1,
                Some(y) => level_of(word_of(store, top)) == 2 && y.0 == top && y.2 == count_of(word_of(store, top)),
            }
        },
    }
}

/// How many roots the top over the path's root lists, 1 when there is no such top.
pub(super) open spec fn path_tops(p: Path) -> int {
    match p.upper {
        Some(y) => y.2 as int,
        None => 1,
    }
}

/// How many directories the path's root lists, 1 when there is no root.
pub(super) open spec fn path_listed(p: Path) -> int {
    match p.root {
        Some(x) => x.2 as int,
        None => 1,
    }
}

/// The path leads to the last leaf of its directory, the last directory of its root, and the
/// last root of its top.
pub(super) open spec fn path_last(p: Path) -> bool {
    &&& p.leaf + 1 == p.leaves
    &&& match p.root {
        Some(x) => x.1 + 1 == x.2,
        None => true,
    }
    &&& match p.upper {
        Some(y) => y.1 + 1 == y.2,
        None => true,
    }
}

/// A measure of how full the hub is along a path to its last leaf: making room keeps it, and
/// appending a leaf raises it by one, so it bounds how many roots the top lists.
pub(super) open spec fn path_load(p: Path) -> int {
    let h = (DIRECTORY_MAX / 2) as int;
    h * h * path_tops(p) + h * path_listed(p) + p.leaves
}

/// A right hub has a directory per [`tables`] entry, and its leaves are theirs.
pub(in crate::bucket) proof fn lemma_tables<M: Memory>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
    ensures
        tables(store, top).len() == dirs(store, top).len(),
        level_of(word_of(store, top)) <= 1 ==> tables(store, top).len()
            == if level_of(word_of(store, top)) == 0 { 1 } else { count_of(word_of(store, top)) as int },
        level_of(word_of(store, top)) >= 1 ==> roots(store, top).len()
            == if level_of(word_of(store, top)) == 1 { 1 } else { count_of(word_of(store, top)) as int },
        flat_at(tables(store, top), tables(store, top).len() as int) == hub_leaves(store, top).len(),
        flat_at(tables(store, top), 0) == 0,
        root_base(store, top, 0) == 0,
        level_of(word_of(store, top)) >= 1 ==> root_base(store, top, roots(store, top).len() as int) == tables(store, top).len(),
{
    let ts = tables(store, top);
    let gs = groups(store, top);
    assert(ts.take(ts.len() as int) =~= ts);
    assert(ts.take(0) =~= Seq::<Seq<Entry>>::empty());
    assert(gs.take(0) =~= Seq::<Seq<int>>::empty());
    assert(gs.take(gs.len() as int) =~= gs);
    if level_of(word_of(store, top)) == 1 {
        lemma_flat_one(listed(store, top));
        assert(gs =~= seq![listed(store, top)]);
    }
}

/// The flattening of sequences up to `u`, and up to `u + 1`, lie within it.
pub(in crate::bucket) proof fn lemma_flat_bounds<A>(seqs: Seq<Seq<A>>, u: int)
    requires
        0 <= u < seqs.len(),
    ensures
        0 <= flat_at(seqs, u),
        flat_at(seqs, u + 1) == flat_at(seqs, u) + seqs[u].len(),
        flat_at(seqs, u + 1) <= seqs.flatten().len(),
{
    lemma_flat_push(seqs, u);
    lemma_flat_prefix(seqs, u + 1);
}

/// The path names leaf [`path_pos`] of the hub, whose entry is in its directory.
pub(super) proof fn lemma_path<M: Memory>(store: &Store<M>, top: int, count: int, width: int, p: Path)
    requires
        hub_ok(store, top, count, width),
        path_ok(store, top, p),
    ensures
        0 <= path_pos(store, top, p) < hub_leaves(store, top).len(),
        hub_leaves(store, top)[path_pos(store, top, p)] == entry_in(store, p.directory as int, p.leaf as int),
        store.owns(entry_spec(p.directory as int, p.leaf as int), ENTRY as int),
        entry_spec(p.directory as int, p.leaf as int) + ENTRY <= u64::MAX,
{
    lemma_directory(store, top, count, width, path_r(store, top, p));
}

/// A path whose entries are the last with fences not above `target`, in its directory, its root
/// and the top above that, leads where `target` belongs.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub(super) proof fn lemma_path_to<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path, target: u32)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
        path.leaf == 0 || fence_of(store, path.directory as int, path.leaf as int) <= target,
        forall|j: int| path.leaf < j < path.leaves ==> #[trigger] fence_of(store, path.directory as int, j) > target,
        path.root matches Some(x) ==> {
            &&& (x.1 == 0 || fence_of(store, x.0 as int, x.1 as int) <= target)
            &&& forall|j: int| x.1 < j < x.2 ==> #[trigger] fence_of(store, x.0 as int, j) > target
        },
        path.upper matches Some(y) ==> {
            &&& (y.1 == 0 || fence_of(store, hub.0, y.1 as int) <= target)
            &&& forall|j: int| y.1 < j < y.2 ==> #[trigger] fence_of(store, hub.0, j) > target
        },
    ensures
        leaf_for(hub_fences(store, hub.0), target, path_pos(store, hub.0, path)),
{
    let (t, count, width) = hub;
    let (ts, fences) = (tables(store, t), hub_fences(store, t));
    let r = path_r(store, t, path);
    let (directory, leaf, leaves) = (path.directory, path.leaf, path.leaves);
    let u = path_u(path);
    lemma_tables(store, t, count, width);
    lemma_directory(store, t, count, width, r);
    let pos = path_pos(store, t, path);
    let fa = flat_at(ts, r);
    assert(hub_leaves(store, t)[fa + leaf] == entry_in(store, directory as int, leaf as int));
    if let Some(x) = path.root {
        lemma_root(store, t, count, width, u);
        let b = root_base(store, t, u);
        if path.upper is Some {
            lemma_upper(store, t, count, width);
        }
        if leaf == 0 {
            assert(hub_leaves(store, t)[fa + 0] == entry_in(store, directory as int, 0));
            if x.1 == 0 && u > 0 {
                assert(fence_of(store, t, u) == fences[flat_at(ts, b)]);
            }
        }
        assert forall|j: int| pos < j < fences.len() implies #[trigger] fences[j] > target by {
            if j < fa + leaves {
                assert(hub_leaves(store, t)[fa + (j - fa)] == entry_in(store, directory as int, j - fa));
            } else {
                lemma_directory(store, t, count, width, r + 1);
                let fb = flat_at(ts, r + 1);
                assert(hub_leaves(store, t)[fb + 0].fence == entry_in(store, directory_of(store, t, r + 1), 0).fence);
                assert(fences[fb] <= fences[j]);
                if x.1 + 1 < x.2 {
                    assert(fence_of(store, x.0 as int, x.1 + 1) == fences[flat_at(ts, b + x.1 + 1)]);
                } else {
                    let y = path.upper.unwrap();
                    lemma_upper(store, t, count, width);
                    assert(root_base(store, t, u + 1) == r + 1);
                    assert(fence_of(store, t, u + 1) == fences[flat_at(ts, root_base(store, t, u + 1))]);
                }
            }
        }
    } else {
        assert forall|j: int| pos < j < fences.len() implies #[trigger] fences[j] > target by {
            assert(hub_leaves(store, t)[fa + (j - fa)] == entry_in(store, directory as int, j - fa));
        }
    }
}

/// The path to the last leaf of the directory before that of `path`, at its first leaf: by
/// `root`, the entry before in its root, or the last of the root before.
pub(super) proof fn lemma_back<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path, upper: Option<(u64, u32, u32)>, root: (u64, u32, u32))
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
        path.leaf == 0,
        path.root is Some,
        ({
            let x = path.root.unwrap();
            ||| x.1 > 0 && upper == path.upper && root == (x.0, (x.1 - 1) as u32, x.2)
            ||| x.1 == 0 && path.upper is Some && path.upper.unwrap().1 > 0
                && upper == Some((path.upper.unwrap().0, (path.upper.unwrap().1 - 1) as u32, path.upper.unwrap().2))
                && root.0 == entry_in(store, hub.0, path.upper.unwrap().1 - 1).leaf
                && root.2 == count_of(word_of(store, root.0 as int)) && root.1 == root.2 - 1
        }),
    ensures
        store.owns(entry_spec(root.0 as int, root.1 as int), ENTRY as int),
        entry_spec(root.0 as int, root.1 as int) + ENTRY <= u64::MAX,
        ({
            let d = entry_in(store, root.0 as int, root.1 as int).leaf;
            let n = count_of(word_of(store, d as int));
            let p = Path { upper, root: Some(root), directory: d, leaves: n, leaf: (n - 1) as u32 };
            &&& store.owns(d as int, 4)
            &&& n >= 1
            &&& path_ok(store, hub.0, p)
            &&& path_pos(store, hub.0, p) == path_pos(store, hub.0, path) - 1
        }),
{
    let (top, count, width) = hub;
    let ts = tables(store, top);
    let r = path_r(store, top, path);
    let x = path.root.unwrap();
    let u = path_u(path);
    lemma_tables(store, top, count, width);
    lemma_root(store, top, count, width, u);
    let u2 = match upper { None => 0, Some(y) => y.1 as int };
    if x.1 == 0 {
        lemma_upper(store, top, count, width);
        lemma_root(store, top, count, width, u - 1);
    }
    lemma_root(store, top, count, width, u2);
    let p0 = Path { upper, root: Some(root), directory: 0, leaves: 0, leaf: 0 };
    assert(path_r(store, top, p0) == r - 1);
    lemma_directory(store, top, count, width, r - 1);
    let d = entry_in(store, root.0 as int, root.1 as int).leaf;
    if x.1 == 0 {
        assert(entry_in(store, top, u - 1).leaf == roots(store, top)[u - 1]);
    }
    assert(root_base(store, top, u2) + root.1 == r - 1);
    assert(d == directory_of(store, top, r - 1));
    assert forall|a: nat| d <= a < d + 4 implies #[trigger] store.owned().dom().contains(a) by {}
}

/// Some path of the hub under `top` names entry `entry` of the directory at `directory`.
pub(in crate::bucket) closed spec fn leads_to<M: Memory>(store: &Store<M>, top: int, directory: u64, entry: u32) -> bool {
    exists|p: Path| #[trigger] path_ok(store, top, p) && p.directory == directory && p.leaf == entry
}

/// A path leads to its entry.
pub(super) proof fn lemma_leads_to<M: Memory>(store: &Store<M>, top: int, p: Path)
    requires
        path_ok(store, top, p),
    ensures
        leads_to(store, top, p.directory, p.leaf),
{
}

/// Paths lead to every entry of directory `at.1` of root `at.0` of a right hub.
pub(in crate::bucket) proof fn lemma_leads_in<M: Memory>(store: &Store<M>, top: u64, hub: (int, int), at: (int, int), directory: u64, entry: u32)
    requires
        hub_ok(store, top as int, hub.0, hub.1),
        level_of(word_of(store, top as int)) == 0 ==> at.0 == 0 && at.1 == 0,
        level_of(word_of(store, top as int)) != 0 ==> {
            &&& 0 <= at.0 < roots(store, top as int).len()
            &&& 0 <= at.1 < count_of(word_of(store, roots(store, top as int)[at.0]))
        },
        0 <= root_base(store, top as int, at.0) + at.1 < tables(store, top as int).len(),
        directory == directory_of(store, top as int, root_base(store, top as int, at.0) + at.1),
        entry < count_of(word_of(store, directory as int)),
    ensures
        leads_to(store, top as int, directory, entry),
{
    let (t, u, r) = (top as int, at.0, at.1);
    let leaves = count_of(word_of(store, directory as int));
    let level = level_of(word_of(store, t));
    let path = if level == 0 {
        Path { upper: None, root: None, directory, leaves, leaf: entry }
    } else {
        lemma_root(store, t, hub.0, hub.1, u);
        let page = roots(store, t)[u];
        let root = Some((page as u64, r as u32, count_of(word_of(store, page))));
        if level == 1 {
            Path { upper: None, root, directory, leaves, leaf: entry }
        } else {
            lemma_upper(store, t, hub.0, hub.1);
            Path { upper: Some((top, u as u32, count_of(word_of(store, t)))), root, directory, leaves, leaf: entry }
        }
    };
    assert(path_ok(store, t, path));
}

/// The path to an entry some path leads to.
pub(super) proof fn lemma_path_of<M: Memory>(store: &Store<M>, top: int, directory: u64, entry: u32) -> (p: Path)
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
