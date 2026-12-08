//! Lemmas for the edits that change a hub's shape: a leaf inserted after another (a split leaf's
//! upper half, or a new last leaf), and a directory split in two, under a root made for them
//! when there was none. Each says what the hub's leaves, pages and edges become.

use super::model::*;
use super::{Entry, Path};
use crate::bucket::fence::{
    fence_of, fenced, fences_ascend, leaf_for, lemma_append_keeps, lemma_split_keeps,
};
use crate::bucket::run::{run_edges, run_of, vals_of, zip};
use crate::bucket::search::{run_ascending, word_of};
use crate::bucket::{DIRECTORY_HEADER, DIRECTORY_MAX, ENTRY};
use crate::edge::MAX_WIDTH;
use crate::le::{lemma_u32, u32_bytes, u32_of};
use crate::store::{PAGE, Store, bytes_of, lemma_inside, lemma_outside, owned, placed_map};
use vstd::multiset::Multiset;
use vstd::prelude::*;

verus! {

/// The flattening of sequences after another's: the first's, then the second's.
pub(in crate::bucket) proof fn lemma_flat_concat<A>(a: Seq<Seq<A>>, b: Seq<Seq<A>>)
    ensures
        (a + b).flatten() == a.flatten() + b.flatten(),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(a.flatten() + b.flatten() =~= b.flatten());
    } else {
        lemma_flat_concat(a.drop_first(), b);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        assert((a + b).flatten() =~= a.flatten() + b.flatten());
    }
}

/// Inserting `x` at `l` into sequence `r` inserts it into the flattening at `r`'s start plus `l`.
pub(in crate::bucket) proof fn lemma_flat_insert<A>(ts: Seq<Seq<A>>, r: int, l: int, x: A)
    requires
        0 <= r < ts.len(),
        0 <= l <= ts[r].len(),
    ensures
        ts.update(r, ts[r].insert(l, x)).flatten() == ts.flatten().insert(ts.take(r).flatten().len() + l, x),
        ts.update(r, ts[r].insert(l, x)).take(r) == ts.take(r),
{
    let after = ts.update(r, ts[r].insert(l, x));
    assert(ts =~= ts.take(r) + seq![ts[r]] + ts.skip(r + 1));
    assert(after =~= ts.take(r) + seq![ts[r].insert(l, x)] + ts.skip(r + 1));
    lemma_flat_concat(ts.take(r) + seq![ts[r]], ts.skip(r + 1));
    lemma_flat_concat(ts.take(r), seq![ts[r]]);
    lemma_flat_concat(ts.take(r) + seq![ts[r].insert(l, x)], ts.skip(r + 1));
    lemma_flat_concat(ts.take(r), seq![ts[r].insert(l, x)]);
    lemma_flat_one(ts[r]);
    lemma_flat_one(ts[r].insert(l, x));
    assert(after.take(r) =~= ts.take(r));
    assert(after.flatten() =~= ts.flatten().insert(ts.take(r).flatten().len() + l, x));
}

/// One sequence flattens to itself.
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

/// Cutting sequence `r` at `h` into two keeps the flattening.
pub(in crate::bucket) proof fn lemma_flat_cut<A>(ts: Seq<Seq<A>>, r: int, h: int)
    requires
        0 <= r < ts.len(),
        0 <= h <= ts[r].len(),
    ensures
        ts.update(r, ts[r].take(h)).insert(r + 1, ts[r].skip(h)).flatten() == ts.flatten(),
{
    let after = ts.update(r, ts[r].take(h)).insert(r + 1, ts[r].skip(h));
    assert(ts =~= ts.take(r) + seq![ts[r]] + ts.skip(r + 1));
    assert(after =~= ts.take(r) + seq![ts[r].take(h), ts[r].skip(h)] + ts.skip(r + 1));
    lemma_flat_concat(ts.take(r) + seq![ts[r]], ts.skip(r + 1));
    lemma_flat_concat(ts.take(r), seq![ts[r]]);
    lemma_flat_concat(ts.take(r) + seq![ts[r].take(h), ts[r].skip(h)], ts.skip(r + 1));
    lemma_flat_concat(ts.take(r), seq![ts[r].take(h), ts[r].skip(h)]);
    lemma_flat_one(ts[r]);
    lemma_flat_two(ts[r].take(h), ts[r].skip(h));
    assert(ts[r].take(h) + ts[r].skip(h) =~= ts[r]);
}

/// Two sequences flatten to the first, then the second.
pub(in crate::bucket) proof fn lemma_flat_two<A>(a: Seq<A>, b: Seq<A>)
    ensures
        seq![a, b].flatten() == a + b,
{
    lemma_flat_concat(seq![a], seq![b]);
    assert(seq![a] + seq![b] =~= seq![a, b]);
    lemma_flat_one(a);
    lemma_flat_one(b);
}

/// Inserting sequence `x` at `p` adds its elements to the flattening's multiset.
pub(in crate::bucket) proof fn lemma_flat_insert_multiset<A>(s: Seq<Seq<A>>, p: int, x: Seq<A>)
    requires
        0 <= p <= s.len(),
    ensures
        s.insert(p, x).flatten().to_multiset() == s.flatten().to_multiset().add(x.to_multiset()),
        s.insert(p, x).flatten().len() == s.flatten().len() + x.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(s =~= s.take(p) + s.skip(p));
    assert(s.insert(p, x) =~= s.take(p) + seq![x] + s.skip(p));
    lemma_flat_concat(s.take(p), s.skip(p));
    lemma_flat_concat(s.take(p) + seq![x], s.skip(p));
    lemma_flat_concat(s.take(p), seq![x]);
    lemma_flat_one(x);
    let (a, b) = (s.take(p).flatten(), s.skip(p).flatten());
    vstd::seq_lib::lemma_multiset_commutative(a, b);
    vstd::seq_lib::lemma_multiset_commutative(a + x, b);
    vstd::seq_lib::lemma_multiset_commutative(a, x);
    assert(a.to_multiset().add(x.to_multiset()).add(b.to_multiset())
        =~= a.to_multiset().add(b.to_multiset()).add(x.to_multiset()));
}

/// `after` holds the graph's bytes `before` holds, changed only in the page at `p`.
pub(in crate::bucket) open spec fn only_page<M>(after: &Store<M>, before: &Store<M>, p: int) -> bool {
    &&& after.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(p <= a < p + PAGE)
        ==> after.owned()[a] == before.owned()[a]
}

/// The header word of a directory listing `count` entries of `level`.
pub(in crate::bucket) open spec fn header_word(count: u32, level: u8) -> u32 {
    count | (level as u32) << 16
}

/// A header word names its count and level.
pub(in crate::bucket) proof fn lemma_header_word(count: u32, level: u8)
    requires
        count <= 0xFFFF,
    ensures
        count_of(header_word(count, level)) == count,
        level_of(header_word(count, level)) == level,
{
    let l = level as u32;
    assert((count | l << 16) & 0xFFFF == count) by (bit_vector)
        requires count <= 0xFFFF;
    assert(((count | l << 16) >> 16) & 0xFF == l) by (bit_vector)
        requires count <= 0xFFFF, l <= 0xFF;
}

/// The directory at `d` with its header rewritten to `word` reads `word`.
pub(in crate::bucket) proof fn lemma_header_written<M>(after: &Store<M>, before: Map<nat, u8>, d: int, word: u32)
    requires
        0 <= d,
        owned(before, d, 4),
        after.owned() == placed_map(before, d, u32_bytes(word)),
    ensures
        word_of(after, d) == word,
{
    lemma_u32();
    lemma_inside(before, d, u32_bytes(word), 0, 4);
    assert(u32_bytes(word).subrange(0, 4) =~= u32_bytes(word));
}

/// The bytes of entry `i` of the directory at `d` lie in its page past its header.
pub(in crate::bucket) proof fn lemma_entry_place(d: int, i: int)
    requires
        0 <= i < DIRECTORY_MAX,
    ensures
        d + DIRECTORY_HEADER <= entry_spec(d, i),
        entry_spec(d, i) + ENTRY <= d + PAGE,
{
}

/// Entries `k` to `n` of the directory at `d` moved one up (`m1`), `e` written as entry `k`
/// (`m2`) and the header rewritten to count `n + 1`: the directory lists `e` at `k`, and only its
/// page changed.
pub(in crate::bucket) proof fn lemma_entry_inserted<M>(after: &Store<M>, before: &Store<M>, d: int, at: (int, int), e: Entry, maps: (Map<nat, u8>, Map<nat, u8>), word: u32)
    requires
        page_ok(before, d),
        0 <= at.0 <= at.1 < DIRECTORY_MAX,
        count_of(word_of(before, d)) == at.1,
        entry_fits(e),
        maps.0 == placed_map(before.owned(), entry_spec(d, at.0) + ENTRY,
            bytes_of(before.owned(), entry_spec(d, at.0) as nat, (ENTRY * (at.1 - at.0)) as nat)),
        maps.1 == placed_map(maps.0, entry_spec(d, at.0), entry_bytes(e)),
        after.owned() == placed_map(maps.1, d, u32_bytes(word)),
        count_of(word) == at.1 + 1,
    ensures
        table(after, d) == table(before, d).insert(at.0, e),
        only_page(after, before, d),
{
    let (k, n) = at;
    let (m0, m1, m2) = (before.owned(), maps.0, maps.1);
    let a = entry_spec(d, k);
    let data = bytes_of(m0, a as nat, (ENTRY * (n - k)) as nat);
    lemma_header_written(after, m2, d, word);
    lemma_entry(e);
    lemma_u32();
    assert(u32_bytes(word).len() == 4);
    lemma_entry_place(d, n);
    assert(after.owned().dom() =~= m0.dom());
    assert forall|x: nat| #[trigger] m0.contains_key(x) && !(d <= x < d + PAGE) implies after.owned()[x] == m0[x] by {
        assert(m2[x] == m1[x] && m1[x] == m0[x]);
    }
    assert forall|i: int| 0 <= i < n + 1 implies #[trigger] entry_in(after, d, i) == table(before, d).insert(k, e)[i] by {
        let x = entry_spec(d, i);
        lemma_entry_place(d, i);
        lemma_outside(m2, d, u32_bytes(word), x, ENTRY as int);
        if i < k {
            lemma_outside(m1, a, entry_bytes(e), x, ENTRY as int);
            lemma_outside(m0, a + ENTRY, data, x, ENTRY as int);
        } else if i == k {
            lemma_inside(m1, a, entry_bytes(e), 0, ENTRY as int);
            assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
        } else {
            lemma_outside(m1, a, entry_bytes(e), x, ENTRY as int);
            lemma_inside(m0, a + ENTRY, data, ENTRY * (i - k - 1), ENTRY as int);
            assert(data.subrange(ENTRY * (i - k - 1), ENTRY * (i - k - 1) + ENTRY)
                =~= bytes_of(m0, entry_spec(d, i - 1) as nat, ENTRY as nat));
        }
    }
    assert(table(after, d) =~= table(before, d).insert(k, e));
}

/// A directory page kept as it was lists the same entries at the same level, and is still the
/// graph's.
pub(in crate::bucket) proof fn lemma_directory_kept<M>(after: &Store<M>, before: &Store<M>, d: int)
    requires
        directory_ok(before, d),
        page_kept(after, before, d, Set::empty()),
    ensures
        directory_ok(after, d),
        word_of(after, d) == word_of(before, d),
        table(after, d) == table(before, d),
        forall|k: int| 0 <= k < count_of(word_of(before, d)) ==> #[trigger] fence_of(after, d, k) == fence_of(before, d, k),
{
    lemma_table_kept(after, before, d, Set::empty(), 0);
    assert(table(after, d) =~= table(before, d));
    assert forall|a: nat| d <= a < d + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(!Set::<nat>::empty().contains(a));
        assert(after.owned()[a] == before.owned()[a]);
    }
    assert forall|k: int| 0 <= k < count_of(word_of(before, d)) implies #[trigger] fence_of(after, d, k) == fence_of(before, d, k) by {
        lemma_entry_place(d, k);
        lemma_fence(after, d, k);
        lemma_fence(before, d, k);
    }
}

/// What [`lemma_leaf_inserted`] asks of `after`: the leaf of `path` rewritten to `es.0` and a
/// new leaf `es.1` listed after it in its directory, which has room for it, every other page of
/// the hub kept.
pub(super) open spec fn leaf_inserted<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry)) -> bool {
    let top = hub.0;
    let w = hub.2;
    let d = path.directory as int;
    let l = path.leaf as int;
    let e0 = entry_in(before, d, l);
    let pages = hub_pages(before, top);
    &&& hub_ok(before, top, hub.1, w)
    &&& path_ok(before, top, path)
    &&& path.leaves < DIRECTORY_MAX
    &&& table(after, d) == table(before, d).update(l, es.0).insert(l + 1, es.1)
    &&& level_of(word_of(after, d)) == 0
    &&& page_ok(after, d)
    &&& forall|i: int| 0 <= i < pages.len() && pages[i] != d && pages[i] != e0.leaf
        ==> page_kept(after, before, #[trigger] pages[i], Set::empty())
    &&& es.0.leaf == e0.leaf
    &&& forall|a: nat| es.1.leaf <= a < es.1.leaf + PAGE ==> !#[trigger] before.owned().contains_key(a)
    &&& leaf_ok(after, es.0, w)
    &&& leaf_ok(after, es.1, w)
    &&& path_r(path) > 0 && l == 0 ==> es.0.fence == e0.fence
}

/// The shape of a hub after [`leaf_inserted`]: its directory lists the new leaf after the
/// rewritten one, among the leaves and pages, and the paths to both are right.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_inserted_shape<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
    requires
        leaf_inserted(after, before, hub, path, es),
    ensures
        ({
            let top = hub.0;
            let count = hub.1;
            let w = hub.2;
            let ts = tables(before, top);
            let r = path_r(path);
            let l = path.leaf as int;
            let pos = path_pos(before, top, path);
            let below = if level_of(word_of(before, top)) == 0 { 0 } else { ts.len() as int };
            &&& level_of(word_of(after, top)) == level_of(word_of(before, top))
            &&& tables(after, top) == ts.update(r, ts[r].update(l, es.0).insert(l + 1, es.1))
            &&& hub_leaves(after, top) == hub_leaves(before, top).update(pos, es.0).insert(pos + 1, es.1)
            &&& hub_pages(after, top) == hub_pages(before, top).insert(1 + below + pos + 1, es.1.leaf as int)
            &&& forall|k: int| 0 <= k < ts.len() ==> #[trigger] directory_of(after, top, k) == directory_of(before, top, k)
            &&& level_of(word_of(before, top)) == 1 ==> table(after, top) == table(before, top)
                && word_of(after, top) == word_of(before, top)
                && forall|k: int| 0 <= k < ts.len() && k != r ==> page_kept(after, before, #[trigger] directory_of(before, top, k), Set::empty())
                && page_kept(after, before, top, Set::empty())
            &&& flat_at(tables(after, top), r) == flat_at(ts, r)
        }),
{
    let (top, count, w) = hub;
    let (ts, pages, leaves) = (tables(before, top), hub_pages(before, top), hub_leaves(before, top));
    let (r, l, d) = (path_r(path), path.leaf as int, path.directory as int);
    let pos = path_pos(before, top, path);
    let t2 = ts[r].update(l, es.0).insert(l + 1, es.1);
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    let below = if level_of(word_of(before, top)) == 0 { 0 } else { ts.len() as int };
    let di = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + r };
    assert(pages[di] == d && pages[1 + below + pos] == es.0.leaf);
    assert forall|k: int| 0 <= k < ts.len() && k != r implies page_kept(after, before, #[trigger] directory_of(before, top, k), Set::empty()) by {
        assert(pages[1 + k] == directory_of(before, top, k));
    }
    if level_of(word_of(before, top)) == 1 {
        assert(pages[0] == top);
    }
    lemma_hub_table(after, before, hub, r, t2);
    let ts1 = ts.update(r, ts[r].update(l, es.0));
    lemma_flat_update(ts, r, l, es.0);
    lemma_flat_insert(ts1, r, l + 1, es.1);
    assert(ts1.update(r, ts1[r].insert(l + 1, es.1)) =~= ts.update(r, t2));
    assert(ts1.take(r) =~= ts.take(r));
    assert(hub_leaves(after, top) =~= leaves.update(pos, es.0).insert(pos + 1, es.1));
    assert(hub_pages(after, top) =~= pages.insert(1 + below + pos + 1, es.1.leaf as int));
    assert(tables(after, top).take(r) =~= ts.take(r));
}

/// After [`leaf_inserted`], the path to the rewritten leaf, and the one to the new leaf, are
/// right.
pub(super) proof fn lemma_inserted_paths<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
    requires
        leaf_inserted(after, before, hub, path, es),
    ensures
        ({
            let top = hub.0;
            let pos = path_pos(before, top, path);
            let grown = Path { leaves: (path.leaves + 1) as u32, ..path };
            let next = Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path };
            &&& path_ok(after, top, grown) && path_pos(after, top, grown) == pos
            &&& path_ok(after, top, next) && path_pos(after, top, next) == pos + 1
        }),
{
    let (top, count, w) = hub;
    lemma_inserted_shape(after, before, hub, path, es);
    lemma_path(before, top, count, w, path);
    lemma_directory(before, top, count, w, path_r(path));
    let (r, d) = (path_r(path), path.directory as int);
    assert(directory_of(after, top, r) == d);
    assert(table(after, d).len() == path.leaves + 1);
    assert(count_of(word_of(after, d)) == path.leaves + 1);
    assert(tables(after, top).len() == tables(before, top).len());
}

/// Rewriting directory `r` of a right hub to list `t`, at level 0, every other directory page
/// (and a root) kept: the hub's directories are `t` in its place.
pub(in crate::bucket) proof fn lemma_hub_table<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), r: int, t: Seq<Entry>)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        0 <= r < tables(before, hub.0).len(),
        table(after, directory_of(before, hub.0, r)) == t,
        level_of(word_of(after, directory_of(before, hub.0, r))) == 0,
        forall|k: int| 0 <= k < tables(before, hub.0).len() && k != r
            ==> page_kept(after, before, #[trigger] directory_of(before, hub.0, k), Set::empty()),
        level_of(word_of(before, hub.0)) == 1 ==> page_kept(after, before, hub.0, Set::empty()),
    ensures
        ({
            let top = hub.0;
            let ts = tables(before, hub.0);
            &&& level_of(word_of(after, top)) == level_of(word_of(before, top))
            &&& tables(after, top) == ts.update(r, t)
            &&& forall|k: int| 0 <= k < ts.len() ==> #[trigger] directory_of(after, top, k) == directory_of(before, top, k)
            &&& level_of(word_of(before, top)) == 1 ==> table(after, top) == table(before, top)
                && word_of(after, top) == word_of(before, top)
                && fences_ascend(after, top, ts.len() as int)
            &&& forall|k: int| 0 <= k < ts.len() && k != r ==> {
                &&& directory_ok(after, #[trigger] directory_of(before, top, k))
                &&& word_of(after, directory_of(before, top, k)) == word_of(before, directory_of(before, top, k))
            }
        }),
{
    let (top, count, w) = hub;
    let ts = tables(before, top);
    lemma_tables(before, top, count, w);
    if level_of(word_of(before, top)) == 0 {
        assert(tables(after, top) =~= ts.update(r, t));
    } else {
        lemma_root(before, top, count, w);
        lemma_directory_kept(after, before, top);
        assert forall|k: int| 0 <= k < ts.len() implies #[trigger] tables(after, top)[k] == ts.update(r, t)[k] by {
            lemma_directory(before, top, count, w, k);
            if k != r {
                lemma_directory_kept(after, before, directory_of(before, top, k));
            }
        }
        assert(tables(after, top) =~= ts.update(r, t));
        assert forall|a: int, b: int| 0 <= a <= b < ts.len() implies #[trigger] fence_of(after, top, a) <= #[trigger] fence_of(after, top, b) by {
            assert(fence_of(before, top, a) <= fence_of(before, top, b));
        }
    }
    assert forall|k: int| 0 <= k < ts.len() && k != r implies {
        &&& directory_ok(after, #[trigger] directory_of(before, top, k))
        &&& word_of(after, directory_of(before, top, k)) == word_of(before, directory_of(before, top, k))
    } by {
        lemma_directory(before, top, count, w, k);
        lemma_directory_kept(after, before, directory_of(before, top, k));
    }
}

/// Replacing sequence `p` by `x1` and inserting `x2` after it changes the flattening's multiset
/// by those, and its length.
pub(in crate::bucket) proof fn lemma_insert_after_multiset<A>(m: Seq<Seq<A>>, p: int, x1: Seq<A>, x2: Seq<A>)
    requires
        0 <= p < m.len(),
    ensures
        m.update(p, x1).insert(p + 1, x2).flatten().to_multiset().add(m[p].to_multiset())
            == m.flatten().to_multiset().add(x1.to_multiset()).add(x2.to_multiset()),
        m.update(p, x1).insert(p + 1, x2).flatten().len() + m[p].len() == m.flatten().len() + x1.len() + x2.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let m1 = m.update(p, x1);
    lemma_flat_multiset(m, p, x1);
    lemma_flat_insert_multiset(m1, p + 1, x2);
    let (ma, m0, mb) = (m1.flatten().to_multiset(), m[p].to_multiset(), m.flatten().to_multiset());
    let (mx1, mx2) = (x1.to_multiset(), x2.to_multiset());
    assert(ma.add(m0) == mb.add(mx1));
    assert forall|v| #[trigger] ma.add(mx2).add(m0).count(v) == mb.add(mx1).add(mx2).count(v) by {
        assert(ma.add(m0).count(v) == mb.add(mx1).count(v));
    }
    assert(ma.add(mx2).add(m0) =~= mb.add(mx1).add(mx2));
    assert(ma.add(m0).len() == mb.add(mx1).len());
}

/// Inserting a value none of distinct values equals keeps them distinct.
pub(in crate::bucket) proof fn lemma_insert_distinct(s: Seq<int>, j: int, x: int)
    requires
        0 <= j <= s.len(),
        forall|a: int, b: int| 0 <= a < b < s.len() ==> #[trigger] s[a] != #[trigger] s[b],
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != x,
    ensures
        forall|a: int, b: int| 0 <= a < b < s.insert(j, x).len() ==> #[trigger] s.insert(j, x)[a] != #[trigger] s.insert(j, x)[b],
{
    let t = s.insert(j, x);
    assert forall|a: int, b: int| 0 <= a < b < t.len() implies #[trigger] t[a] != #[trigger] t[b] by {
        let (u, v) = (if a < j { a } else { a - 1 }, if b < j { b } else { b - 1 });
        if a != j && b != j {
            assert(t[a] == s[u] && t[b] == s[v]);
        } else if a == j {
            assert(t[b] == s[v]);
        } else {
            assert(t[a] == s[u]);
        }
    }
}

/// After [`leaf_inserted`], the leaves other than the rewritten one keep their edges and stay
/// right.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_inserted_kept<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
    requires
        leaf_inserted(after, before, hub, path, es),
    ensures
        forall|i: int| 0 <= i < hub_leaves(before, hub.0).len() && i != path_pos(before, hub.0, path) ==> {
            &&& #[trigger] leaf_edges(after, hub_leaves(before, hub.0)[i], hub.2) == leaf_edges(before, hub_leaves(before, hub.0)[i], hub.2)
            &&& leaf_ok(after, hub_leaves(before, hub.0)[i], hub.2)
        },
{
    let (top, count, w) = hub;
    let pos = path_pos(before, top, path);
    let (leaves, pages, ts) = (hub_leaves(before, top), hub_pages(before, top), tables(before, top));
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    lemma_directory(before, top, count, w, path_r(path));
    let below = if level_of(word_of(before, top)) == 0 { 0 } else { ts.len() as int };
    let di = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + path_r(path) };
    assert(pages[di] == path.directory);
    assert(pages[1 + below + pos] == leaves[pos].leaf);
    assert forall|i: int| 0 <= i < leaves.len() && i != pos implies {
        &&& #[trigger] leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w)
        &&& leaf_ok(after, leaves[i], w)
    } by {
        assert(pages[1 + below + i] == leaves[i].leaf);
        lemma_leaf_kept(after, before, leaves[i], w);
    }
}

/// The edges after [`leaf_inserted`]: the hub's are its own with the rewritten leaf's replaced
/// and the new leaf's added, and every leaf is right.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_inserted_edges<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
    requires
        leaf_inserted(after, before, hub, path, es),
    ensures
        ({
            let top = hub.0;
            let count = hub.1;
            let w = hub.2;
            let pos = path_pos(before, top, path);
            let leaves = hub_leaves(before, top);
            let x0 = leaf_edges(before, leaves[pos], w);
            let x1 = leaf_edges(after, es.0, w);
            let x2 = leaf_edges(after, es.1, w);
            &&& forall|i: int| 0 <= i < hub_leaves(after, top).len() ==> leaf_ok(after, #[trigger] hub_leaves(after, top)[i], w)
            &&& hub_leaves(after, top).map_values(|e: Entry| leaf_edges(after, e, w))
                == leaves.map_values(|e: Entry| leaf_edges(before, e, w)).update(pos, x1).insert(pos + 1, x2)
            &&& hub_targets(after, top, w) == hub_targets(before, top, w)
                .update(pos, x1.map_values(|x: (u32, Seq<u8>)| x.0)).insert(pos + 1, x2.map_values(|x: (u32, Seq<u8>)| x.0))
            &&& hub_fences(after, top) == hub_fences(before, top).update(pos, es.0.fence).insert(pos + 1, es.1.fence)
        }),
{
    let (top, count, w) = hub;
    let pos = path_pos(before, top, path);
    let leaves = hub_leaves(before, top);
    lemma_inserted_shape(after, before, hub, path, es);
    lemma_inserted_kept(after, before, hub, path, es);
    lemma_path(before, top, count, w, path);
    let leaves2 = hub_leaves(after, top);
    assert(leaves2 == leaves.update(pos, es.0).insert(pos + 1, es.1));
    let (x1, x2) = (leaf_edges(after, es.0, w), leaf_edges(after, es.1, w));
    let m2 = leaves.map_values(|e: Entry| leaf_edges(before, e, w)).update(pos, x1).insert(pos + 1, x2);
    assert forall|i: int| 0 <= i < leaves2.len() implies {
        &&& leaf_ok(after, #[trigger] leaves2[i], w)
        &&& leaves2.map_values(|e: Entry| leaf_edges(after, e, w))[i] == m2[i]
    } by {
        if i < pos {
            assert(leaves2[i] == leaves[i]);
            assert(leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w));
        } else if i > pos + 1 {
            assert(leaves2[i] == leaves[i - 1]);
            assert(leaf_edges(after, leaves[i - 1], w) == leaf_edges(before, leaves[i - 1], w));
        }
    }
    assert(leaves2.map_values(|e: Entry| leaf_edges(after, e, w)) =~= m2);
    assert(hub_targets(after, top, w) =~= hub_targets(before, top, w)
        .update(pos, x1.map_values(|x: (u32, Seq<u8>)| x.0)).insert(pos + 1, x2.map_values(|x: (u32, Seq<u8>)| x.0)));
    assert(hub_fences(after, top) =~= hub_fences(before, top).update(pos, es.0.fence).insert(pos + 1, es.1.fence));
}

/// After [`leaf_inserted`], the hub's pages are apart, and a root's directories are right.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_inserted_pages<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
    requires
        leaf_inserted(after, before, hub, path, es),
    ensures
        ({
            let top = hub.0;
            &&& forall|i: int, j: int| 0 <= i < j < hub_pages(after, top).len() ==> #[trigger] hub_pages(after, top)[i] != #[trigger] hub_pages(after, top)[j]
            &&& directory_ok(after, top)
            &&& level_of(word_of(after, top)) == 1 ==> forall|r: int| 0 <= r < count_of(word_of(after, top)) ==> {
                let d = #[trigger] table(after, top)[r].leaf as int;
                &&& directory_ok(after, d)
                &&& level_of(word_of(after, d)) == 0
                &&& r > 0 ==> table(after, top)[r].fence == table(after, d)[0].fence
            }
            &&& level_of(word_of(after, top)) == 1 ==> fences_ascend(after, top, count_of(word_of(after, top)) as int)
        }),
{
    let (top, count, w) = hub;
    let (ts, pages) = (tables(before, top), hub_pages(before, top));
    let (r, l, d) = (path_r(path), path.leaf as int, path.directory as int);
    let pos = path_pos(before, top, path);
    lemma_inserted_shape(after, before, hub, path, es);
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    let below = if level_of(word_of(before, top)) == 0 { 0 } else { ts.len() as int };
    let di = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + r };
    assert(pages[di] == d && pages[1 + below + pos] == hub_leaves(before, top)[pos].leaf);
    assert forall|k: int| 0 <= k < ts.len() && k != r implies page_kept(after, before, #[trigger] directory_of(before, top, k), Set::empty()) by {
        assert(pages[1 + k] == directory_of(before, top, k));
    }
    if level_of(word_of(before, top)) == 1 {
        assert(pages[0] == top);
    }
    lemma_hub_table(after, before, hub, r, ts[r].update(l, es.0).insert(l + 1, es.1));
    let fresh = es.1.leaf as int;
    assert(es.1.leaf <= fresh < es.1.leaf + PAGE);
    assert(!before.owned().contains_key(fresh as nat));
    assert forall|i: int| 0 <= i < pages.len() implies #[trigger] pages[i] != fresh by {
        lemma_page_ok(before, top, count, w, i);
        assert(before.owned().contains_key(pages[i] as nat));
    }
    lemma_insert_distinct(pages, 1 + below + pos + 1, fresh);
    lemma_directory(before, top, count, w, r);
    if level_of(word_of(before, top)) == 1 {
        lemma_directory_kept(after, before, top);
        assert forall|k: int| 0 <= k < count_of(word_of(after, top)) implies {
            let dk = #[trigger] table(after, top)[k].leaf as int;
            &&& directory_ok(after, dk)
            &&& level_of(word_of(after, dk)) == 0
            &&& k > 0 ==> table(after, top)[k].fence == table(after, dk)[0].fence
        } by {
            lemma_directory(before, top, count, w, k);
            let dk = directory_of(before, top, k);
            assert(directory_of(after, top, k) == dk);
            assert(table(after, top)[k] == table(before, top)[k]);
            assert(table(after, top)[k].leaf == dk);
            if k == r {
                assert(table(after, dk).len() == path.leaves + 1);
                assert(directory_ok(after, dk));
                assert(table(after, dk)[0] == (if l == 0 { es.0 } else { table(before, dk)[0] }));
            } else {
                assert(tables(after, top)[k] == tables(before, top)[k]);
                assert(directory_ok(after, dk));
                assert(table(after, dk) == table(before, dk));
            }
        }
    } else {
        assert(d == top);
        assert(table(after, d).len() == path.leaves + 1);
        assert(directory_ok(after, top));
    }
    assert(hub_pages(after, top) == pages.insert(1 + below + pos + 1, fresh));
    assert(directory_ok(after, top));
}

/// Rewriting the leaf of `path` and listing a new leaf after it ([`leaf_inserted`]) leaves the
/// hub right if the fences are right for them: its edges change only by those leaves'.
pub(super) proof fn lemma_leaf_inserted<M>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
    requires
        leaf_inserted(after, before, hub, path, es),
        fenced(
            hub_fences(before, hub.0).update(path_pos(before, hub.0, path), es.0.fence)
                .insert(path_pos(before, hub.0, path) + 1, es.1.fence),
            hub_targets(before, hub.0, hub.2)
                .update(path_pos(before, hub.0, path), leaf_edges(after, es.0, hub.2).map_values(|x: (u32, Seq<u8>)| x.0))
                .insert(path_pos(before, hub.0, path) + 1, leaf_edges(after, es.1, hub.2).map_values(|x: (u32, Seq<u8>)| x.0)),
        ),
    ensures
        ({
            let top = hub.0;
            let count = hub.1;
            let w = hub.2;
            let pos = path_pos(before, top, path);
            let x0 = leaf_edges(before, hub_leaves(before, top)[pos], w);
            let x1 = leaf_edges(after, es.0, w);
            let x2 = leaf_edges(after, es.1, w);
            &&& hub_ok(after, top, count - x0.len() + x1.len() + x2.len(), w)
            &&& hub_edges(after, top, w).to_multiset().add(x0.to_multiset())
                == hub_edges(before, top, w).to_multiset().add(x1.to_multiset()).add(x2.to_multiset())
        }),
{
    let (top, count, w) = hub;
    let pos = path_pos(before, top, path);
    let leaves = hub_leaves(before, top);
    lemma_inserted_shape(after, before, hub, path, es);
    lemma_inserted_edges(after, before, hub, path, es);
    lemma_inserted_pages(after, before, hub, path, es);
    lemma_path(before, top, count, w, path);
    let m = leaves.map_values(|e: Entry| leaf_edges(before, e, w));
    lemma_insert_after_multiset(m, pos, leaf_edges(after, es.0, w), leaf_edges(after, es.1, w));
}

/// `mid` is `before` with the page at `p`, which `before` did not hold, taken for the graph and
/// written: every byte `before` holds is as it was.
pub(in crate::bucket) open spec fn fresh_page<M>(mid: &Store<M>, before: &Store<M>, p: int) -> bool {
    &&& page_ok(mid, p)
    &&& forall|a: nat| #[trigger] mid.owned().contains_key(a) ==> before.owned().contains_key(a) || p <= a < p + PAGE
    &&& forall|a: nat| p <= a < p + PAGE ==> !#[trigger] before.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> mid.owned().contains_key(a) && mid.owned()[a] == before.owned()[a]
}

/// `after` holds the graph's bytes `before` holds outside the pages of the hub under `tops.1` as
/// they were; any it has that `before` did not are in a page of the hub under `tops.0`, which has
/// every page the other had.
pub(in crate::bucket) open spec fn hub_grown<M>(after: &Store<M>, before: &Store<M>, tops: (int, int)) -> bool {
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, tops.1), a as int)
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        ==> in_pages(hub_pages(after, tops.0), a as int)
    &&& forall|i: int| 0 <= i < hub_pages(before, tops.1).len() ==> hub_pages(after, tops.0).contains(#[trigger] hub_pages(before, tops.1)[i])
}

/// A page `before` held is kept in `mid` by [`fresh_page`].
pub(in crate::bucket) proof fn lemma_fresh_kept<M>(mid: &Store<M>, before: &Store<M>, fresh: int, p: int)
    requires
        fresh_page(mid, before, fresh),
        page_ok(before, p),
    ensures
        page_kept(mid, before, p, Set::empty()),
        page_ok(mid, p),
{
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] mid.owned().contains_key(a) by {
        assert(before.owned().dom().contains(a));
        assert(before.owned().contains_key(a));
    }
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] mid.owned().dom().contains(a) by {
        assert(mid.owned().contains_key(a));
    }
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] mid.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
        assert(before.owned().contains_key(a));
    }
}

/// A page kept from `before` to `mid` and from `mid` to `after` is kept from `before` to `after`.
pub(in crate::bucket) proof fn lemma_kept_twice<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, p: int)
    requires
        page_kept(mid, before, p, Set::empty()),
        page_kept(after, mid, p, Set::empty()),
    ensures
        page_kept(after, before, p, Set::empty()),
{
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] after.owned().contains_key(a) by {
        assert(!Set::<nat>::empty().contains(a));
        assert(after.owned()[a] == mid.owned()[a]);
    }
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] after.owned()[a] == before.owned()[a] by {
        assert(!Set::<nat>::empty().contains(a));
        assert(mid.owned()[a] == before.owned()[a]);
    }
}

/// A page apart from the one [`only_page`] changed is kept.
pub(in crate::bucket) proof fn lemma_other_page<M>(after: &Store<M>, mid: &Store<M>, d: int, p: int)
    requires
        only_page(after, mid, d),
        page_ok(mid, p),
        page_ok(mid, d),
        p != d,
    ensures
        page_kept(after, mid, p, Set::empty()),
{
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] after.owned()[a] == mid.owned()[a] by {
        assert(mid.owned().dom().contains(a));
        if d <= a < d + PAGE {
            lemma_page_apart(p, d, a as int);
        }
    }
    assert forall|a: nat| p <= a < p + PAGE implies #[trigger] after.owned().contains_key(a) by {
        assert(mid.owned().dom().contains(a));
    }
}

/// What [`lemma_leaf_appended`] asks: a fresh page at `leaf` holding just `edge` (`mid`), then
/// listed after the last leaf of the directory of `path` with `edge.0` as its fence (`after`).
pub(super) open spec fn leaf_appended<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, edge: (u32, Seq<u8>), leaf: u64) -> bool {
    let top = hub.0;
    let w = hub.2;
    let d = path.directory as int;
    let pos = path_pos(before, top, path);
    let e2 = Entry { fence: edge.0, leaf, sorted: 1, tail: 0 };
    &&& hub_ok(before, top, hub.1, w)
    &&& path_ok(before, top, path)
    &&& path.leaf + 1 == path.leaves < DIRECTORY_MAX
    &&& edge.1.len() == w
    &&& leaf % PAGE == 0
    &&& fresh_page(mid, before, leaf as int)
    &&& word_of(mid, leaf as int) == edge.0
    &&& bytes_of(mid.owned(), leaf_arrays(leaf, w).1 as nat, w as nat) == edge.1
    &&& only_page(after, mid, d)
    &&& table(after, d) == table(mid, d).insert(path.leaves as int, e2)
    &&& level_of(word_of(after, d)) == 0
    &&& leaf_for(hub_fences(before, top), edge.0, pos)
    &&& hub_fences(before, top)[pos] <= edge.0
    &&& forall|x: u32| #[trigger] hub_targets(before, top, w)[pos].contains(x) ==> x < edge.0
}

/// After [`leaf_appended`], every page of the hub but the directory is kept, and the new leaf
/// holds just the edge, apart from the directory.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_appended_pages<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, edge: (u32, Seq<u8>), leaf: u64)
    requires
        leaf_appended(after, mid, before, hub, path, edge, leaf),
    ensures
        forall|i: int| 0 <= i < hub_pages(before, hub.0).len() && hub_pages(before, hub.0)[i] != path.directory
            ==> page_kept(after, before, #[trigger] hub_pages(before, hub.0)[i], Set::empty()),
        leaf as int != path.directory,
        page_ok(after, path.directory as int),
        table(after, path.directory as int) == table(before, path.directory as int).insert(path.leaves as int, Entry { fence: edge.0, leaf, sorted: 1, tail: 0 }),
        leaf_edges(after, Entry { fence: edge.0, leaf, sorted: 1, tail: 0 }, hub.2) == seq![edge],
        leaf_ok(after, Entry { fence: edge.0, leaf, sorted: 1, tail: 0 }, hub.2),
{
    let (top, count, w) = hub;
    let d = path.directory as int;
    let pages = hub_pages(before, top);
    let e2 = Entry { fence: edge.0, leaf, sorted: 1, tail: 0 };
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    lemma_directory(before, top, count, w, path_r(path));
    let ts = tables(before, top);
    let di = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + path_r(path) };
    assert(pages[di] == d);
    lemma_page_ok(before, top, count, w, di);
    lemma_fresh_kept(mid, before, leaf as int, d);
    lemma_directory_kept(mid, before, d);
    assert(page_ok(mid, d));
    assert forall|i: int| 0 <= i < pages.len() && pages[i] != d implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, top, count, w, i);
        lemma_fresh_kept(mid, before, leaf as int, pages[i]);
        lemma_other_page(after, mid, d, pages[i]);
        lemma_kept_twice(after, mid, before, pages[i]);
    }
    lemma_leaf(w, 0);
    lemma_leaf(w, 1);
    assert(leaf as int != d) by {
        assert(before.owned().dom().contains(d as nat));
    }
    lemma_other_page(after, mid, d, leaf as int);
    let arrays = leaf_arrays(leaf, w);
    assert forall|a: nat| leaf <= a < leaf + PAGE implies #[trigger] after.owned()[a] == mid.owned()[a] by {
        assert(!Set::<nat>::empty().contains(a));
    }
    assert(bytes_of(after.owned(), leaf as nat, 4) =~= bytes_of(mid.owned(), leaf as nat, 4));
    assert(bytes_of(after.owned(), arrays.1 as nat, w as nat) =~= bytes_of(mid.owned(), arrays.1 as nat, w as nat));
    assert(leaf_edges(after, e2, w) =~= seq![edge]);
    assert(leaf_ok(after, e2, w));
}

/// A leaf of just `edge` listed after the last of a directory with room ([`leaf_appended`]) keeps
/// the hub right and adds `edge` to it.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_leaf_appended<M>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, edge: (u32, Seq<u8>), leaf: u64)
    requires
        leaf_appended(after, mid, before, hub, path, edge, leaf),
    ensures
        hub_ok(after, hub.0, hub.1 + 1, hub.2),
        hub_edges(after, hub.0, hub.2).to_multiset() == hub_edges(before, hub.0, hub.2).to_multiset().insert(edge),
        hub_grown(after, before, (hub.0, hub.0)),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let pos = path_pos(before, top, path);
    let pages = hub_pages(before, top);
    let e0 = entry_in(before, d, l);
    let e2 = Entry { fence: edge.0, leaf, sorted: 1, tail: 0 };
    lemma_appended_pages(after, mid, before, hub, path, edge, leaf);
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    let ts = tables(before, top);
    let below = if level_of(word_of(before, top)) == 0 { 0 } else { ts.len() as int };
    let di = if level_of(word_of(before, top)) == 0 { 0 } else { 1 + path_r(path) };
    assert(pages[1 + below + pos] == e0.leaf);
    assert(pages[di] == d);
    lemma_leaf_kept(after, before, e0, w);
    assert(table(before, d).update(l, e0) =~= table(before, d));
    let es = (e0, e2);
    assert(leaf_inserted(after, before, hub, path, es));
    let (f, t) = (hub_fences(before, top), hub_targets(before, top, w));
    lemma_append_keeps(f, t, pos, edge.0);
    assert(f.update(pos, e0.fence) =~= f);
    assert(leaf_edges(after, e2, w).map_values(|x: (u32, Seq<u8>)| x.0) =~= seq![edge.0]);
    assert(t.update(pos, leaf_edges(after, e0, w).map_values(|x: (u32, Seq<u8>)| x.0)) =~= t);
    lemma_leaf_inserted(after, before, hub, path, es);
    lemma_inserted_shape(after, before, hub, path, es);
    let (ma, mb, m0) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), leaf_edges(before, e0, w).to_multiset());
    assert(seq![edge].to_multiset() =~= Multiset::singleton(edge)) by {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(seq![edge].drop_last() =~= Seq::<(u32, Seq<u8>)>::empty());
    }
    assert forall|v| #[trigger] ma.count(v) == mb.insert(edge).count(v) by {
        assert(ma.add(m0).count(v) == mb.add(m0).add(Multiset::singleton(edge)).count(v));
    }
    assert(ma =~= mb.insert(edge));
    let pages2 = hub_pages(after, top);
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(pages, a as int)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        if d <= a < d + PAGE {
            assert(pages[di] <= a < pages[di] + PAGE);
        }
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies in_pages(pages2, a as int) by {
        assert(pages2[1 + below + pos + 1] == leaf);
    }
    assert forall|i: int| 0 <= i < pages.len() implies pages2.contains(#[trigger] pages[i]) by {
        let j = if i < 1 + below + pos + 1 { i } else { i + 1 };
        assert(pages2[j] == pages[i]);
    }
}

} // verus!
