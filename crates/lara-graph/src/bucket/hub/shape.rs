//! Lemmas for the edits that change a hub's shape: a leaf inserted after another (a split leaf's
//! upper half, or a new last leaf), and a directory split in two, under a root made for them
//! when there was none. Each says what the hub's leaves, pages and edges become.

use super::model::*;
use super::regroup::lemma_kept_page;
use super::spine::{lemma_kept_but, lemma_spine};
use super::{Entry, Path};
use crate::bucket::hub::fence::{
    fence_of, fenced, fences_ascend, leaf_for, lemma_append_keeps, lemma_split_keeps,
};
use crate::bucket::run::{lemma_same_edges, lemma_sorted_run, run_edges, run_of, vals_of, zip};
use crate::bucket::search::{
    lemma_nth_on, lemma_run_bytes, nth_in, nth_of, run_ascending, word_of,
};
use crate::bucket::{BODY, DIRECTORY_HEADER, DIRECTORY_MAX, ENTRY, NOOK_MAX, sorted};
use crate::edge::MAX_WIDTH;
use crate::store::ids::Ids;
use crate::store::le::{lemma_u32, u32_bytes, u32_of};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of, lemma_inside, lemma_outside, owned, placed_map};
use vstd::multiset::Multiset;
use vstd::prelude::*;

verus! {

broadcast use lemma_aligned_end;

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
pub(in crate::bucket) open spec fn only_page<M: Memory>(after: &Store<M>, before: &Store<M>, p: int) -> bool {
    &&& after.owned().dom() == before.owned().dom()
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(p <= a < body_end(p))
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
pub(in crate::bucket) proof fn lemma_header_written<M: Memory>(after: &Store<M>, before: Map<nat, u8>, d: int, word: u32)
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
pub(in crate::bucket) proof fn lemma_entry_inserted<M: Memory>(after: &Store<M>, before: &Store<M>, d: int, at: (int, int), e: Entry, maps: (Map<nat, u8>, Map<nat, u8>), word: u32)
    requires
        hub_page_ok(before, d),
        0 <= at.0 <= at.1 < dir_max(d),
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
    lemma_hub_page_owns(before, d);
    lemma_entry_in_body(d, n);
    assert(after.owned().dom() =~= m0.dom());
    assert forall|x: nat| #[trigger] m0.contains_key(x) && !(d <= x < body_end(d)) implies after.owned()[x] == m0[x] by {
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
pub(in crate::bucket) proof fn lemma_directory_kept<M: Memory>(after: &Store<M>, before: &Store<M>, d: int)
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
    lemma_hub_page_owns(before, d);
    assert forall|a: nat| page_start(d) <= a < page_end(d) implies #[trigger] after.owned().dom().contains(a) by {
        assert(before.owned().dom().contains(a));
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
pub(super) open spec fn leaf_inserted<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry)) -> bool {
    let top = hub.0;
    let w = hub.2;
    let d = path.directory as int;
    let l = path.leaf as int;
    let e0 = entry_in(before, d, l);
    let pages = hub_pages(before, top);
    &&& hub_ok(before, top, hub.1, w)
    &&& path_ok(before, top, path)
    &&& path.leaves < dir_max(d)
    &&& table(after, d) == table(before, d).update(l, es.0).insert(l + 1, es.1)
    &&& level_of(word_of(after, d)) == 0
    &&& hub_page_ok(after, d)
    &&& forall|i: int| 0 <= i < pages.len() && pages[i] != d && pages[i] != e0.leaf
        ==> page_kept(after, before, #[trigger] pages[i], Set::empty())
    &&& es.0.leaf == e0.leaf
    &&& forall|a: nat| es.1.leaf <= a < es.1.leaf + PAGE ==> !#[trigger] before.owned().contains_key(a)
    &&& leaf_ok(after, es.0, w)
    &&& leaf_ok(after, es.1, w)
    &&& path_r(before, hub.0, path) > 0 && l == 0 ==> es.0.fence == e0.fence
}

/// Entry `l` of directory `r` rewritten and another listed after it are among all of them at
/// the same place, after those of the directories before, whose number did not change.
pub(in crate::bucket) proof fn lemma_flat_split<A>(ts: Seq<Seq<A>>, r: int, l: int, es: (A, A))
    requires
        0 <= r < ts.len(),
        0 <= l < ts[r].len(),
    ensures
        ts.update(r, ts[r].update(l, es.0).insert(l + 1, es.1)).flatten()
            == ts.flatten().update(ts.take(r).flatten().len() + l, es.0).insert(ts.take(r).flatten().len() + l + 1, es.1),
        ts.update(r, ts[r].update(l, es.0).insert(l + 1, es.1)).take(r) == ts.take(r),
{
    let ts1 = ts.update(r, ts[r].update(l, es.0));
    lemma_flat_update(ts, r, l, es.0);
    lemma_flat_insert(ts1, r, l + 1, es.1);
    assert(ts1.update(r, ts1[r].insert(l + 1, es.1)) =~= ts.update(r, ts[r].update(l, es.0).insert(l + 1, es.1)));
    assert(ts1.take(r) =~= ts.take(r));
}

/// The spine of a hub after [`leaf_inserted`]: its directory lists the new leaf after the
/// rewritten one, and its roots are as they were and right.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_inserted_spine<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
    requires
        leaf_inserted(after, before, hub, path, es),
    ensures
        ({
            let top = hub.0;
            let ts = tables(before, top);
            let r = path_r(before, top, path);
            let l = path.leaf as int;
            &&& level_of(word_of(after, top)) == level_of(word_of(before, top))
            &&& level_of(word_of(before, top)) >= 1 ==> word_of(after, top) == word_of(before, top)
            &&& tables(after, top) == ts.update(r, ts[r].update(l, es.0).insert(l + 1, es.1))
            &&& heads(after, top) == heads(before, top)
            &&& roots(after, top) == roots(before, top)
            &&& groups(after, top) == groups(before, top)
            &&& dirs(after, top) == dirs(before, top)
            &&& forall|u: int| 0 <= u < roots(before, top).len()
                ==> word_of(after, #[trigger] roots(before, top)[u]) == word_of(before, roots(before, top)[u])
            &&& forall|k: int| 0 <= k < ts.len() ==> #[trigger] directory_of(after, top, k) == directory_of(before, top, k)
            &&& root_ok(after, top)
            &&& directory_ok(after, top)
        }),
{
    let (top, count, w) = hub;
    let ts = tables(before, top);
    let (r, l, d) = (path_r(before, top, path), path.leaf as int, path.directory as int);
    let pos = path_pos(before, top, path);
    let t2 = ts[r].update(l, es.0).insert(l + 1, es.1);
    lemma_path(before, top, count, w, path);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, r);
    lemma_kept_but(after, before, hub, r, pos);
    assert(table(after, d).len() == path.leaves + 1);
    assert(count_of(word_of(after, d)) == path.leaves + 1);
    lemma_spine(after, before, hub, r, t2);
    assert(directory_ok(after, d));
    assert(r > 0 ==> t2[0].fence == ts[r][0].fence);
}

/// The shape of a hub after [`leaf_inserted`]: its directory lists the new leaf after the
/// rewritten one, among the leaves and pages, its roots are as they were and right.
#[verifier::rlimit(80)]
#[verifier::spinoff_prover]
pub(super) proof fn lemma_inserted_shape<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
    requires
        leaf_inserted(after, before, hub, path, es),
    ensures
        ({
            let top = hub.0;
            let ts = tables(before, top);
            let r = path_r(before, top, path);
            let l = path.leaf as int;
            let pos = path_pos(before, top, path);
            &&& level_of(word_of(after, top)) == level_of(word_of(before, top))
            &&& level_of(word_of(before, top)) >= 1 ==> word_of(after, top) == word_of(before, top)
            &&& tables(after, top) == ts.update(r, ts[r].update(l, es.0).insert(l + 1, es.1))
            &&& hub_leaves(after, top) == hub_leaves(before, top).update(pos, es.0).insert(pos + 1, es.1)
            &&& hub_pages(after, top) == hub_pages(before, top).insert(leaf_at(before, top, pos) + 1, es.1.leaf as int)
            &&& heads(after, top) == heads(before, top)
            &&& roots(after, top) == roots(before, top)
            &&& groups(after, top) == groups(before, top)
            &&& dirs(after, top) == dirs(before, top)
            &&& forall|u: int| 0 <= u < roots(before, top).len()
                ==> word_of(after, #[trigger] roots(before, top)[u]) == word_of(before, roots(before, top)[u])
            &&& forall|k: int| 0 <= k < ts.len() ==> #[trigger] directory_of(after, top, k) == directory_of(before, top, k)
            &&& flat_at(tables(after, top), r) == flat_at(ts, r)
            &&& root_ok(after, top)
            &&& directory_ok(after, top)
        }),
{
    let (top, count, w) = hub;
    let (ts, pages, leaves) = (tables(before, top), hub_pages(before, top), hub_leaves(before, top));
    let (r, l) = (path_r(before, top, path), path.leaf as int);
    let pos = path_pos(before, top, path);
    lemma_path(before, top, count, w, path);
    lemma_inserted_spine(after, before, hub, path, es);
    lemma_flat_split(ts, r, l, es);
    assert(hub_leaves(after, top) =~= leaves.update(pos, es.0).insert(pos + 1, es.1));
    assert(hub_pages(after, top) =~= pages.insert(leaf_at(before, top, pos) + 1, es.1.leaf as int));
    assert(tables(after, top).take(r) =~= ts.take(r));
}

/// After [`leaf_inserted`], the path to the rewritten leaf, and the one to the new leaf, are
/// right.
pub(super) proof fn lemma_inserted_paths<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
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
    lemma_directory(before, top, count, w, path_r(before, top, path));
    let (r, d) = (path_r(before, top, path), path.directory as int);
    assert(directory_of(after, top, r) == d);
    assert(table(after, d).len() == path.leaves + 1);
    assert(count_of(word_of(after, d)) == path.leaves + 1);
    assert(tables(after, top).len() == tables(before, top).len());
    if path.root is Some {
        assert(word_of(after, roots(before, top)[path_u(path)]) == word_of(before, roots(before, top)[path_u(path)]));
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
pub(super) proof fn lemma_inserted_kept<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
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
    let leaves = hub_leaves(before, top);
    lemma_path(before, top, count, w, path);
    lemma_kept_but(after, before, hub, path_r(before, top, path), pos);
    assert forall|i: int| 0 <= i < leaves.len() && i != pos implies {
        &&& #[trigger] leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w)
        &&& leaf_ok(after, leaves[i], w)
    } by {
        lemma_leaf_kept(after, before, leaves[i], w);
    }
}

/// The edges after [`leaf_inserted`]: the hub's are its own with the rewritten leaf's replaced
/// and the new leaf's added, and every leaf is right.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_inserted_edges<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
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

/// After [`leaf_inserted`], the hub's pages are apart.
pub(super) proof fn lemma_inserted_pages<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
    requires
        leaf_inserted(after, before, hub, path, es),
    ensures
        forall|i: int, j: int| 0 <= i < j < hub_pages(after, hub.0).len() ==> #[trigger] hub_pages(after, hub.0)[i] != #[trigger] hub_pages(after, hub.0)[j],
{
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    let pos = path_pos(before, top, path);
    lemma_inserted_shape(after, before, hub, path, es);
    lemma_path(before, top, count, w, path);
    let fresh = es.1.leaf as int;
    assert(es.1.leaf <= fresh < es.1.leaf + PAGE);
    assert(!before.owned().contains_key(fresh as nat));
    assert forall|i: int| 0 <= i < pages.len() implies #[trigger] pages[i] != fresh by {
        lemma_page_ok(before, top, count, w, i);
        assert(before.owned().contains_key(pages[i] as nat));
    }
    lemma_insert_distinct(pages, leaf_at(before, top, pos) + 1, fresh);
}

/// Rewriting the leaf of `path` and listing a new leaf after it ([`leaf_inserted`]) leaves the
/// hub right if the fences are right for them: its edges change only by those leaves'.
pub(super) proof fn lemma_leaf_inserted<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, es: (Entry, Entry))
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
    if in_extent(top) {
        lemma_off_inserted(after, before, hub, pos, es);
    }
    let m = leaves.map_values(|e: Entry| leaf_edges(before, e, w));
    lemma_insert_after_multiset(m, pos, leaf_edges(after, es.0, w), leaf_edges(after, es.1, w));
}

/// `mid` is `before` with the page at `p`, which `before` did not hold, taken for the graph and
/// written: every byte `before` holds is as it was.
pub(in crate::bucket) open spec fn fresh_page<M: Memory>(mid: &Store<M>, before: &Store<M>, p: int) -> bool {
    &&& page_ok(mid, p)
    &&& forall|a: nat| #[trigger] mid.owned().contains_key(a) ==> before.owned().contains_key(a) || p <= a < p + PAGE
    &&& forall|a: nat| p <= a < p + PAGE ==> !#[trigger] before.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> mid.owned().contains_key(a) && mid.owned()[a] == before.owned()[a]
}

/// `after` holds the graph's bytes `before` holds outside the pages of the hub under `tops.1` as
/// they were; any it has that `before` did not are in a page of the hub under `tops.0`, which has
/// every page the other had, and others only where `before` held nothing.
#[verifier::opaque]
pub(in crate::bucket) open spec fn hub_grown<M: Memory>(after: &Store<M>, before: &Store<M>, tops: (int, int)) -> bool {
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, tops.1), a as int)
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        ==> in_pages(hub_pages(after, tops.0), a as int)
    &&& forall|i: int| 0 <= i < hub_pages(before, tops.1).len() ==> page_in(hub_pages(after, tops.0), #[trigger] hub_pages(before, tops.1)[i])
    &&& forall|i: int| 0 <= i < hub_pages(after, tops.0).len() ==> hub_pages(before, tops.1).contains(#[trigger] hub_pages(after, tops.0)[i])
        || fresh_off(before, hub_pages(after, tops.0)[i])
}

/// None of the graph's bytes `before` holds are in the page at `p`.
pub(in crate::bucket) open spec fn fresh_off<M: Memory>(before: &Store<M>, p: int) -> bool {
    &&& p % PAGE as int == 0
    &&& forall|a: nat| p <= a < p + PAGE ==> !#[trigger] before.owned().contains_key(a)
}

/// A byte of a page that is one of `old` or was free `before` is in `old` or was free.
pub(in crate::bucket) proof fn lemma_old_or_fresh<M: Memory>(before: &Store<M>, old: Seq<int>, p: int, x: nat)
    requires
        page_start(p) <= x < page_end(p),
        old.contains(p) || fresh_off(before, p),
    ensures
        in_pages(old, x as int) || !before.owned().contains_key(x),
{
    if old.contains(p) {
        let j = choose|j: int| 0 <= j < old.len() && old[j] == p;
        assert(page_start(old[j]) <= x < page_end(old[j]));
    } else {
        lemma_not_extent(p);
    }
}

/// A page `before` held is kept in `mid` by [`fresh_page`].
pub(in crate::bucket) proof fn lemma_fresh_kept<M: Memory>(mid: &Store<M>, before: &Store<M>, fresh: int, p: int)
    requires
        fresh_page(mid, before, fresh),
        hub_page_ok(before, p),
    ensures
        page_kept(mid, before, p, Set::empty()),
        hub_page_ok(mid, p),
        page_ok(before, p) ==> page_ok(mid, p),
{
    lemma_hub_page_owns(before, p);
    assert forall|a: nat| page_start(p) <= a < page_end(p) implies #[trigger] mid.owned().contains_key(a) by {
        assert(before.owned().dom().contains(a));
        assert(before.owned().contains_key(a));
    }
    assert forall|a: nat| page_start(p) <= a < page_end(p) implies #[trigger] mid.owned().dom().contains(a) by {
        assert(mid.owned().contains_key(a));
    }
    assert forall|a: nat| page_start(p) <= a < page_end(p) implies #[trigger] mid.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
        assert(before.owned().contains_key(a));
    }
}

/// A page kept from `before` to `mid` and from `mid` to `after` is kept from `before` to `after`.
pub(in crate::bucket) proof fn lemma_kept_twice<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, p: int)
    requires
        page_kept(mid, before, p, Set::empty()),
        page_kept(after, mid, p, Set::empty()),
    ensures
        page_kept(after, before, p, Set::empty()),
{
    assert forall|a: nat| page_start(p) <= a < page_end(p) && before.owned().contains_key(a) implies #[trigger] after.owned().contains_key(a) by {
        assert(mid.owned().contains_key(a));
    }
    assert forall|a: nat| p <= a < body_end(p) && !Set::<nat>::empty().contains(a)
        implies #[trigger] after.owned()[a] == before.owned()[a] by {
        assert(mid.owned()[a] == before.owned()[a]);
    }
    assert(page_kept(after, before, p, Set::empty()));
}

/// A page apart from the one [`only_page`] changed is kept.
pub(in crate::bucket) proof fn lemma_other_page<M: Memory>(after: &Store<M>, mid: &Store<M>, d: int, p: int)
    requires
        only_page(after, mid, d),
        hub_page_ok(mid, p),
        hub_page_ok(mid, d),
        p != d,
        bodies_apart(p, d) || ((p % PAGE as int == 0 || p % PAGE as int == BODY) && (d % PAGE as int == 0 || d % PAGE as int == BODY)),
    ensures
        page_kept(after, mid, p, Set::empty()),
{
    lemma_hub_page_owns(mid, p);
    lemma_hub_page_owns(mid, d);
    assert forall|a: nat| p <= a < body_end(p) implies #[trigger] after.owned()[a] == mid.owned()[a] by {
        assert(mid.owned().dom().contains(a));
        if d <= a < body_end(d) {
            if bodies_apart(p, d) {
                assert(in_body(p, a as int));
            } else {
                lemma_body_apart(p, d, a as int);
            }
        }
    }
    assert forall|a: nat| page_start(p) <= a < page_end(p) implies #[trigger] after.owned().contains_key(a) by {
        assert(mid.owned().dom().contains(a));
    }
}

/// `after` holds the bytes `before` holds outside the page at `d` as they were, and any it has
/// that `before` did not are in the page at `fresh`.
pub(in crate::bucket) open spec fn kept_off<M: Memory>(after: &Store<M>, before: &Store<M>, d: int, fresh: int) -> bool {
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(d <= a < page_end(d))
        ==> after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) ==> fresh <= a < fresh + PAGE
}

/// A hub whose bytes changed only in its page at `pages[k]` and a fresh page added to its pages
/// at `j` grew by that page.
pub(in crate::bucket) proof fn lemma_grown_by<M: Memory>(after: &Store<M>, before: &Store<M>, tops: (int, int), at: (int, int), fresh: int)
    requires
        0 <= at.0 < hub_pages(before, tops.1).len(),
        0 <= at.1 <= hub_pages(before, tops.1).len(),
        hub_pages(after, tops.0) == hub_pages(before, tops.1).insert(at.1, fresh),
        kept_off(after, before, hub_pages(before, tops.1)[at.0], fresh),
        fresh_off(before, fresh),
    ensures
        hub_grown(after, before, tops),
{
    reveal(hub_grown);    let (pages, pages2) = (hub_pages(before, tops.1), hub_pages(after, tops.0));
    let (k, j) = at;
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(pages, a as int)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        if page_start(pages[k]) <= a < page_end(pages[k]) {
            assert(page_start(pages[k]) <= a < page_end(pages[k]));
        }
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies in_pages(pages2, a as int) by {
        assert(pages2[j] == fresh);
        lemma_not_extent(fresh);
        assert(page_start(pages2[j]) <= a < page_end(pages2[j]));
    }
    assert forall|i: int| 0 <= i < pages.len() implies pages2.contains(#[trigger] pages[i]) by {
        let x = if i < j { i } else { i + 1 };
        assert(pages2[x] == pages[i]);
    }
    assert forall|i: int| 0 <= i < pages2.len() implies pages.contains(#[trigger] pages2[i]) || fresh_off(before, pages2[i]) by {
        if i < j {
            assert(pages2[i] == pages[i]);
        } else if i > j {
            assert(pages2[i] == pages[i - 1]);
        }
    }
}

/// A page of a hub that grew was the hub's before, or held nothing.
pub(in crate::bucket) proof fn lemma_grown_page<M: Memory>(after: &Store<M>, before: &Store<M>, tops: (int, int), i: int)
    requires
        hub_grown(after, before, tops),
        0 <= i < hub_pages(after, tops.0).len(),
    ensures
        hub_pages(before, tops.1).contains(hub_pages(after, tops.0)[i]) || fresh_off(before, hub_pages(after, tops.0)[i]),
{
    reveal(hub_grown);
}

/// A hub that grew twice grew.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(in crate::bucket) proof fn lemma_grown_twice<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, tops: (int, int, int))
    requires
        hub_grown(mid, before, (tops.1, tops.2)),
        hub_grown(after, mid, (tops.0, tops.1)),
    ensures
        hub_grown(after, before, (tops.0, tops.2)),
{
    reveal(hub_grown);
    let (p0, p1, p2) = (hub_pages(before, tops.2), hub_pages(mid, tops.1), hub_pages(after, tops.0));
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(p0, a as int)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        lemma_grown_twice_at(after, mid, before, tops, a);
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies after.owned().contains_key(a) by {
        assert(mid.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies in_pages(p2, a as int) by {
        lemma_grown_twice_new(after, mid, before, tops, a);
    }
    assert forall|i: int| 0 <= i < p0.len() implies page_in(p2, #[trigger] p0[i]) by {
        lemma_grown_twice_in(after, mid, before, tops, i);
    }
    assert forall|i: int| 0 <= i < p2.len() implies p0.contains(#[trigger] p2[i]) || fresh_off(before, p2[i]) by {
        lemma_grown_twice_page(after, mid, before, tops, i);
    }
}

/// A page a hub that grew twice had is in its pages.
#[verifier::spinoff_prover]
proof fn lemma_grown_twice_in<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, tops: (int, int, int), i: int)
    requires
        hub_grown(mid, before, (tops.1, tops.2)),
        hub_grown(after, mid, (tops.0, tops.1)),
        0 <= i < hub_pages(before, tops.2).len(),
    ensures
        page_in(hub_pages(after, tops.0), hub_pages(before, tops.2)[i]),
{
    reveal(hub_grown);
    let (p0, p1, p2) = (hub_pages(before, tops.2), hub_pages(mid, tops.1), hub_pages(after, tops.0));
    assert((tops.1, tops.2).1 == tops.2 && (tops.1, tops.2).0 == tops.1);
    assert((tops.0, tops.1).1 == tops.1 && (tops.0, tops.1).0 == tops.0);
    assert(page_in(p1, p0[i]));
    assert forall|j: int| 0 <= j < p1.len() implies page_in(p2, #[trigger] p1[j]) by {}
    lemma_page_in_twice(p1, p2, p0[i]);
}

/// A byte a hub that grew twice holds that it did not lies in its pages.
#[verifier::spinoff_prover]
proof fn lemma_grown_twice_new<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, tops: (int, int, int), a: nat)
    requires
        hub_grown(mid, before, (tops.1, tops.2)),
        hub_grown(after, mid, (tops.0, tops.1)),
        after.owned().contains_key(a),
        !before.owned().contains_key(a),
    ensures
        in_pages(hub_pages(after, tops.0), a as int),
{
    reveal(hub_grown);
    let (p1, p2) = (hub_pages(mid, tops.1), hub_pages(after, tops.0));
    if mid.owned().contains_key(a) {
        let i = choose|i: int| 0 <= i < p1.len() && page_start(#[trigger] p1[i]) <= a < page_end(p1[i]);
        lemma_page_in(p2, p1[i], a as int);
    }
}

/// A page of a hub that grew twice was the hub's or held nothing.
#[verifier::spinoff_prover]
proof fn lemma_grown_twice_page<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, tops: (int, int, int), i: int)
    requires
        hub_grown(mid, before, (tops.1, tops.2)),
        hub_grown(after, mid, (tops.0, tops.1)),
        0 <= i < hub_pages(after, tops.0).len(),
    ensures
        hub_pages(before, tops.2).contains(hub_pages(after, tops.0)[i]) || fresh_off(before, hub_pages(after, tops.0)[i]),
{
    reveal(hub_grown);
    let (p0, p1, p2) = (hub_pages(before, tops.2), hub_pages(mid, tops.1), hub_pages(after, tops.0));
    if p1.contains(p2[i]) {
        let k = choose|k: int| 0 <= k < p1.len() && p1[k] == p2[i];
        assert(p0.contains(p1[k]) || fresh_off(before, p1[k]));
    } else {
        assert forall|a: nat| p2[i] <= a < p2[i] + PAGE implies !#[trigger] before.owned().contains_key(a) by {
            if before.owned().contains_key(a) {
                assert(mid.owned().contains_key(a));
            }
        }
    }
}

/// A byte outside the pages of a hub that grew twice is kept.
#[verifier::spinoff_prover]
proof fn lemma_grown_twice_at<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, tops: (int, int, int), a: nat)
    requires
        hub_grown(mid, before, (tops.1, tops.2)),
        hub_grown(after, mid, (tops.0, tops.1)),
        before.owned().contains_key(a),
        !in_pages(hub_pages(before, tops.2), a as int),
    ensures
        after.owned().contains_key(a) && after.owned()[a] == before.owned()[a],
{
    reveal(hub_grown);
    let (p0, p1) = (hub_pages(before, tops.2), hub_pages(mid, tops.1));
    assert(mid.owned().contains_key(a));
    if in_pages(p1, a as int) {
        let i = choose|i: int| 0 <= i < p1.len() && page_start(#[trigger] p1[i]) <= a < page_end(p1[i]);
        assert((tops.1, tops.2).0 == tops.1 && (tops.1, tops.2).1 == tops.2);
        lemma_old_or_fresh(before, p0, p1[i], a);
    }
}

/// A page in `p1`, all of whose pages are in `p2`, is in `p2`.
proof fn lemma_page_in_twice(p1: Seq<int>, p2: Seq<int>, p: int)
    requires
        page_in(p1, p),
        forall|j: int| 0 <= j < p1.len() ==> page_in(p2, #[trigger] p1[j]),
    ensures
        page_in(p2, p),
{
    if p1.contains(p) {
        let j = choose|j: int| 0 <= j < p1.len() && p1[j] == p;
        assert(page_in(p2, p1[j]));
    } else {
        let j = choose|j: int| 0 <= j < p1.len() && p1[j] == p - BODY;
        assert(page_in(p2, p1[j]));
        assert(p1[j] % PAGE as int == 0);
    }
}

/// A hub whose bytes changed only in its pages, which stayed the same, grew.
pub(in crate::bucket) proof fn lemma_frame_grown<M: Memory>(after: &Store<M>, before: &Store<M>, top: int)
    requires
        hub_frame(after, before, top),
        hub_pages(after, top) == hub_pages(before, top),
    ensures
        hub_grown(after, before, (top, top)),
{
    reveal(hub_grown);    let p = hub_pages(before, top);
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies after.owned().contains_key(a) by {
        assert(before.owned().dom().contains(a));
    }
    assert forall|i: int| 0 <= i < p.len() implies page_in(p, #[trigger] p[i]) by {
        assert(p.contains(p[i]));
    }
}

/// The pages `pages` has, `pages2` has: each lies in one of them.
pub(in crate::bucket) proof fn lemma_contained(pages: Seq<int>, pages2: Seq<int>)
    requires
        forall|i: int| 0 <= i < pages.len() ==> pages2.contains(#[trigger] pages[i]),
    ensures
        forall|i: int| 0 <= i < pages.len() ==> in_pages(pages2, #[trigger] pages[i]),
{
    assert forall|i: int| 0 <= i < pages.len() implies in_pages(pages2, #[trigger] pages[i]) by {
        assert(pages2.contains(pages[i]));
        let j = choose|j: int| 0 <= j < pages2.len() && pages2[j] == pages[i];
        assert(page_start(pages2[j]) <= pages[i] < page_end(pages2[j]));
    }
}

/// What [`lemma_leaf_appended`] asks: a fresh `page` holding just `run`, sorted
/// (`mid`), then listed after the last leaf of the directory of `path` with the run's least
/// target as its fence (`after`).
pub(super) open spec fn leaf_appended<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, run: Seq<(u32, Seq<u8>)>, page: (u64, Ids)) -> bool {
    let (leaf, ids) = page;
    let top = hub.0;
    let w = hub.2;
    let d = path.directory as int;
    let pos = path_pos(before, top, path);
    let e2 = Entry { fence: run[0].0, leaf, sorted: run.len() as u32, tail: 0, ids };
    &&& hub_ok(before, top, hub.1, w)
    &&& path_ok(before, top, path)
    &&& path.leaf + 1 == path.leaves < dir_max(d)
    &&& 1 <= run.len() <= leaf_cap_of(w, ids)
    &&& sorted(run)
    &&& leaf % PAGE == 0
    &&& fresh_page(mid, before, leaf as int)
    &&& run_edges(mid, leaf_arrays(leaf, w, ids), run.len() as int, w, ids) == run
    &&& only_page(after, mid, d)
    &&& table(after, d) == table(mid, d).insert(path.leaves as int, e2)
    &&& level_of(word_of(after, d)) == 0
    &&& leaf_for(hub_fences(before, top), run[0].0, pos)
    &&& hub_fences(before, top)[pos] <= run[0].0
    &&& forall|x: u32| #[trigger] hub_targets(before, top, w)[pos].contains(x) ==> x <= run[0].0
    &&& pos + 1 < hub_fences(before, top).len() ==> run.last().0 <= hub_fences(before, top)[pos + 1]
}

/// After [`leaf_appended`], every page of the hub but the directory is kept, and the new leaf
/// holds just the run, apart from the directory.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_appended_pages<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, run: Seq<(u32, Seq<u8>)>, page: (u64, Ids))
    requires
        leaf_appended(after, mid, before, hub, path, run, page),
    ensures
        forall|i: int| 0 <= i < hub_pages(before, hub.0).len() && hub_pages(before, hub.0)[i] != path.directory
            ==> page_kept(after, before, #[trigger] hub_pages(before, hub.0)[i], Set::empty()),
        page.0 as int != path.directory,
        hub_page_ok(after, path.directory as int),
        table(after, path.directory as int) == table(before, path.directory as int)
            .insert(path.leaves as int, Entry { fence: run[0].0, leaf: page.0, sorted: run.len() as u32, tail: 0, ids: page.1 }),
        leaf_edges(after, Entry { fence: run[0].0, leaf: page.0, sorted: run.len() as u32, tail: 0, ids: page.1 }, hub.2) == run,
        leaf_ok(after, Entry { fence: run[0].0, leaf: page.0, sorted: run.len() as u32, tail: 0, ids: page.1 }, hub.2),
{
    let (top, count, w) = hub;
    let (leaf, ids) = page;
    let d = path.directory as int;
    let pages = hub_pages(before, top);
    let n = run.len() as int;
    let e2 = Entry { fence: run[0].0, leaf: page.0, sorted: run.len() as u32, tail: 0, ids: page.1 };
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    lemma_directory(before, top, count, w, path_r(before, hub.0, path));
    let ts = tables(before, top);
    let di = dir_at(before, top, path_r(before, hub.0, path));
    assert(pages[di] == d);
    lemma_page_ok(before, top, count, w, di);
    lemma_fresh_kept(mid, before, leaf as int, d);
    lemma_directory_kept(mid, before, d);
    assert(hub_page_ok(mid, d));
    assert forall|i: int| 0 <= i < pages.len() && pages[i] != d implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, top, count, w, i);
        lemma_fresh_kept(mid, before, leaf as int, pages[i]);
        lemma_hub_bodies_apart(before, top, count, w, i, di);
        lemma_other_page(after, mid, d, pages[i]);
        lemma_kept_twice(after, mid, before, pages[i]);
    }
    lemma_leaf(w, n, ids);
    assert(leaf as int != d) by {
        assert(before.owned().dom().contains(d as nat));
    }
    lemma_fresh_body_apart(before, d, leaf as int);
    lemma_other_page(after, mid, d, leaf as int);
    let arrays = leaf_arrays(leaf, w, ids);
    assert forall|a: nat| leaf <= a < leaf + BODY implies #[trigger] after.owned()[a] == mid.owned()[a] by {
        assert(!Set::<nat>::empty().contains(a));
    }
    lemma_same_edges(after, mid, arrays, n, w, ids);
    assert(leaf_edges(after, e2, w) == run);
    lemma_sorted_run(after, arrays, n, w, ids);
    assert(leaf_ok(after, e2, w));
}

/// A leaf of just `run` listed after the last of a directory with room ([`leaf_appended`])
/// keeps the hub right and adds the run to it.
#[verifier::rlimit(80)]
pub(super) proof fn lemma_leaf_appended<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, run: Seq<(u32, Seq<u8>)>, page: (u64, Ids))
    requires
        leaf_appended(after, mid, before, hub, path, run, page),
    ensures
        hub_ok(after, hub.0, hub.1 + run.len(), hub.2),
        hub_edges(after, hub.0, hub.2).to_multiset() == hub_edges(before, hub.0, hub.2).to_multiset().add(run.to_multiset()),
        hub_grown(after, before, (hub.0, hub.0)),
        hub_leaves(after, hub.0) == hub_leaves(before, hub.0)
            .insert(path_pos(before, hub.0, path) + 1, Entry { fence: run[0].0, leaf: page.0, sorted: run.len() as u32, tail: 0, ids: page.1 }),
        leaf_edges(after, Entry { fence: run[0].0, leaf: page.0, sorted: run.len() as u32, tail: 0, ids: page.1 }, hub.2) == run,
        path_ok(after, hub.0, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path }),
        path_pos(after, hub.0, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path })
            == path_pos(before, hub.0, path) + 1,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (leaf, ids) = page;
    let (d, l) = (path.directory as int, path.leaf as int);
    let pos = path_pos(before, top, path);
    let pages = hub_pages(before, top);
    let e0 = entry_in(before, d, l);
    let e2 = Entry { fence: run[0].0, leaf: page.0, sorted: run.len() as u32, tail: 0, ids: page.1 };
    lemma_appended_pages(after, mid, before, hub, path, run, page);
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    let ts = tables(before, top);
    let di = dir_at(before, top, path_r(before, hub.0, path));
    assert(pages[leaf_at(before, top, pos)] == e0.leaf);
    assert(pages[di] == d);
    lemma_leaf_kept(after, before, e0, w);
    assert(table(before, d).update(l, e0) =~= table(before, d));
    let es = (e0, e2);
    assert(leaf_inserted(after, before, hub, path, es));
    let (f, t) = (hub_fences(before, top), hub_targets(before, top, w));
    let targets = run.map_values(|x: (u32, Seq<u8>)| x.0);
    assert forall|x: u32| #[trigger] targets.contains(x) implies run[0].0 <= x
        && (pos + 1 < f.len() ==> x <= f[pos + 1]) by {
        let k = choose|k: int| 0 <= k < targets.len() && targets[k] == x;
        assert(run[0].0 <= run[k].0 && run[k].0 <= run.last().0);
    }
    lemma_append_keeps(f, t, pos, run[0].0, targets);
    assert(f.update(pos, e0.fence) =~= f);
    assert(leaf_edges(after, e2, w).map_values(|x: (u32, Seq<u8>)| x.0) =~= targets);
    assert(t.update(pos, leaf_edges(after, e0, w).map_values(|x: (u32, Seq<u8>)| x.0)) =~= t);
    lemma_leaf_inserted(after, before, hub, path, es);
    lemma_inserted_shape(after, before, hub, path, es);
    let (ma, mb, m0) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), leaf_edges(before, e0, w).to_multiset());
    assert forall|v| #[trigger] ma.count(v) == mb.add(run.to_multiset()).count(v) by {
        assert(ma.add(m0).count(v) == mb.add(m0).add(run.to_multiset()).count(v));
    }
    assert(ma =~= mb.add(run.to_multiset()));
    assert(kept_off(after, before, d, leaf as int));
    lemma_grown_by(after, before, (top, top), (di, leaf_at(before, top, pos) + 1), leaf as int);
    assert(hub_leaves(before, top).update(pos, e0) =~= hub_leaves(before, top));
    lemma_inserted_paths(after, before, hub, path, es);
}

/// A path in a hub of one leaf under a lone directory leads to that leaf, the last, with the
/// least [`path_load`].
pub(super) proof fn lemma_lone_path<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        level_of(word_of(store, hub.0)) == 0,
        hub_leaves(store, hub.0).len() == 1,
        path_ok(store, hub.0, path),
    ensures
        path_last(path),
        path_pos(store, hub.0, path) == 0,
        path_load(path) == (DIRECTORY_MAX / 2) * (DIRECTORY_MAX / 2) + DIRECTORY_MAX / 2 + 1,
{
    let (top, count, w) = hub;
    lemma_tables(store, top, count, w);
    lemma_path(store, top, count, w, path);
    let t = table(store, top);
    assert(dirs(store, top) =~= seq![top]);
    assert(tables(store, top) =~= seq![t]);
    lemma_flat_one(t);
    assert(path.directory == top);
    assert(t.len() == 1);
}

/// The last leaf of a hub, not empty, is the last of its directory, and a run whose least
/// target is past every edge of the hub goes after it.
pub(super) proof fn lemma_last_room<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path, t: u32)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
        path_pos(store, hub.0, path) == hub_leaves(store, hub.0).len() - 1,
        leaf_edges(store, hub_leaves(store, hub.0).last(), hub.2).len() >= 1,
        forall|e: (u32, Seq<u8>)| #[trigger] hub_edges(store, hub.0, hub.2).to_multiset().count(e) > 0 ==> e.0 <= t,
    ensures
        path.leaf + 1 == path.leaves,
        leaf_for(hub_fences(store, hub.0), t, path_pos(store, hub.0, path)),
        hub_fences(store, hub.0)[path_pos(store, hub.0, path)] <= t,
        forall|x: u32| #[trigger] hub_targets(store, hub.0, hub.2)[path_pos(store, hub.0, path)].contains(x) ==> x <= t,
        !(path_pos(store, hub.0, path) + 1 < hub_fences(store, hub.0).len()),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let (top, count, w) = hub;
    let pos = path_pos(store, top, path);
    lemma_path(store, top, count, w, path);
    lemma_directory(store, top, count, w, path_r(store, top, path));
    let leaves = hub_leaves(store, top);
    let es = leaf_edges(store, leaves[pos], w);
    let m = leaves.map_values(|e: Entry| leaf_edges(store, e, w));
    assert(m[pos] == es);
    assert forall|i: int| 0 <= i < es.len() implies #[trigger] es[i].0 <= t by {
        assert(m[pos].contains(es[i]));
        lemma_flat_has(m, es[i]);
        assert(hub_edges(store, top, w).contains(es[i]));
        assert(hub_edges(store, top, w).to_multiset().count(es[i]) > 0);
    }
    let ts = hub_targets(store, top, w);
    assert(ts[pos] == es.map_values(|x: (u32, Seq<u8>)| x.0));
    assert forall|x: u32| #[trigger] ts[pos].contains(x) implies x <= t by {
        let i = choose|i: int| 0 <= i < ts[pos].len() && ts[pos][i] == x;
        assert(es[i].0 == x);
    }
    assert(ts[pos][0] == es[0].0);
    assert(ts[pos].contains(es[0].0));
}

/// Bytes copied spell the run they spelled.
pub(in crate::bucket) proof fn lemma_run_copied(after: Map<nat, u8>, before: Map<nat, u8>, from: int, to: int, m: int, ids: Ids)
    requires
        0 <= from,
        0 <= to,
        0 <= m,
        bytes_of(after, to as nat, ids.off(m) as nat) == bytes_of(before, from as nat, ids.off(m) as nat),
    ensures
        forall|k: int| 0 <= k < m ==> #[trigger] nth_in(after, to, k, ids) == nth_in(before, from, k, ids),
{
    lemma_run_bytes(after, to, m, ids);
    lemma_run_bytes(before, from, m, ids);
    assert forall|k: int| 0 <= k < m implies #[trigger] nth_in(after, to, k, ids) == nth_in(before, from, k, ids) by {
        assert(ids.all(bytes_of(after, to as nat, ids.off(m) as nat))[k] == nth_in(after, to, k, ids));
    }
}

/// A run whose `m` targets are another run's from its edge `h` on, each run's as wide as its
/// `ids`, and whose values are copies of that run's from there, holds its edges from `h` on.
pub(in crate::bucket) proof fn lemma_moved_run<M: Memory>(after: &Store<M>, before: &Store<M>, arrays: ((u64, u64), (u64, u64)), at: (int, int), w: int, ids: (Ids, Ids))
    requires
        0 <= at.0,
        0 <= at.1,
        0 <= w,
        run_of(after, arrays.1.0 as int, at.1, ids.1) == run_of(before, arrays.0.0 as int, at.0 + at.1, ids.0).skip(at.0),
        bytes_of(after.owned(), arrays.1.1 as nat, (w * at.1) as nat)
            == bytes_of(before.owned(), (arrays.0.1 + w * at.0) as nat, (w * at.1) as nat),
    ensures
        run_edges(after, arrays.1, at.1, w, ids.1) == run_edges(before, arrays.0, at.0 + at.1, w, ids.0).skip(at.0),
{
    let (from, to) = arrays;
    let (h, m) = at;
    let (ta, tb) = (run_of(after, to.0 as int, m, ids.1), run_of(before, from.0 as int, h + m, ids.0));
    let (va, vb) = (bytes_of(after.owned(), to.1 as nat, (w * m) as nat), bytes_of(before.owned(), (from.1 + w * h) as nat, (w * m) as nat));
    assert forall|k: int| 0 <= k < m implies #[trigger] run_edges(after, to, m, w, ids.1)[k] == run_edges(before, from, h + m, w, ids.0).skip(h)[k] by {
        assert(ta[k] == tb.skip(h)[k]);
        assert(w * (h + k) == w * h + w * k && 0 <= w * k && w * k + w <= w * m) by (nonlinear_arith)
            requires 0 <= k < m, 0 <= w, 0 <= h;
        assert(bytes_of(after.owned(), (to.1 + w * k) as nat, w as nat) =~= va.subrange(w * k, w * k + w));
        assert(bytes_of(before.owned(), (from.1 + w * (h + k)) as nat, w as nat) =~= vb.subrange(w * k, w * k + w));
    }
    assert(run_edges(after, to, m, w, ids.1) =~= run_edges(before, from, h + m, w, ids.0).skip(h));
}

/// A run whose `m` targets and values are copied bytes of another run's as wide, from its edge
/// `h` on, holds that run's edges from `h` on.
pub(in crate::bucket) proof fn lemma_moved_bytes<M: Memory>(after: &Store<M>, before: &Store<M>, arrays: ((u64, u64), (u64, u64)), at: (int, int), w: int, ids: Ids)
    requires
        0 <= at.0,
        0 <= at.1,
        0 <= w,
        bytes_of(after.owned(), arrays.1.0 as nat, ids.off(at.1) as nat)
            == bytes_of(before.owned(), (arrays.0.0 + ids.off(at.0)) as nat, ids.off(at.1) as nat),
        bytes_of(after.owned(), arrays.1.1 as nat, (w * at.1) as nat)
            == bytes_of(before.owned(), (arrays.0.1 + w * at.0) as nat, (w * at.1) as nat),
    ensures
        run_edges(after, arrays.1, at.1, w, ids) == run_edges(before, arrays.0, at.0 + at.1, w, ids).skip(at.0),
{
    let (from, to) = arrays;
    let (h, m) = at;
    lemma_run_copied(after.owned(), before.owned(), from.0 + ids.off(h), to.0 as int, m, ids);
    let (l, r) = (run_of(after, to.0 as int, m, ids), run_of(before, from.0 as int, h + m, ids).skip(h));
    assert forall|k: int| 0 <= k < m implies l[k] == r[k] by {
        lemma_nth_on(before.owned(), from.0 as int, h, k, ids);
        assert(nth_in(after.owned(), to.0 as int, k, ids) == nth_in(before.owned(), from.0 + ids.off(h), k, ids));
    }
    assert(l =~= r);
    lemma_moved_run(after, before, arrays, at, w, (ids, ids));
}

/// The bytes `after` holds from `at` on are those `before` holds when no write since touched
/// them.
pub(in crate::bucket) proof fn lemma_same_bytes(after: Map<nat, u8>, before: Map<nat, u8>, at: int, len: int)
    requires
        0 <= at,
        0 <= len,
        forall|a: nat| at <= a < at + len ==> #[trigger] after[a] == before[a],
    ensures
        bytes_of(after, at as nat, len as nat) == bytes_of(before, at as nat, len as nat),
{
    assert forall|k: int| 0 <= k < len implies #[trigger] bytes_of(after, at as nat, len as nat)[k] == bytes_of(before, at as nat, len as nat)[k] by {
        assert(after[(at + k) as nat] == before[(at + k) as nat]);
    }
    assert(bytes_of(after, at as nat, len as nat) =~= bytes_of(before, at as nat, len as nat));
}

/// A write of an entry of the directory at `d` changes only its page.
pub(in crate::bucket) proof fn lemma_entry_written<M: Memory>(after: &Store<M>, before: &Store<M>, d: int, l: int, e: Entry)
    requires
        hub_page_ok(before, d),
        0 <= l < dir_max(d),
        entry_fits(e),
        after.owned() == placed_map(before.owned(), entry_spec(d, l), entry_bytes(e)),
    ensures
        only_page(after, before, d),
        page_kept(after, before, d, entry_set(d, l)),
        entry_in(after, d, l) == e,
        hub_page_ok(after, d),
        page_ok(before, d) ==> page_ok(after, d),
{
    lemma_entry(e);
    lemma_hub_page_owns(before, d);
    lemma_entry_in_body(d, l);
    lemma_inside(before.owned(), entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
    assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    assert(after.owned().dom() =~= before.owned().dom());
    assert forall|a: nat| d <= a < body_end(d) && !entry_set(d, l).contains(a)
        implies #[trigger] after.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
    }
    assert forall|a: nat| page_start(d) <= a < page_end(d) implies #[trigger] after.owned().dom().contains(a) by {
        assert(before.owned().dom().contains(a));
    }
}

/// What [`lemma_leaf_split`] asks: the upper part, from `h` on, of the merged leaf of `path`
/// copied to a fresh page at `leaf` (`mid`), its entry rewritten to keep the lower part
/// (`rewritten`), and the new leaf listed after it with its least target as fence (`after`).
pub(super) open spec fn leaf_split<M: Memory>(after: &Store<M>, rewritten: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, cut: (int, (u64, Ids))) -> bool {
    let top = hub.0;
    let w = hub.2;
    let d = path.directory as int;
    let l = path.leaf as int;
    let e0 = entry_in(before, d, l);
    let (h, (leaf, ids)) = cut;
    let m = e0.sorted - h;
    let (a0, a2) = (leaf_arrays(e0.leaf, w, e0.ids), leaf_arrays(leaf, w, ids));
    &&& hub_ok(before, top, hub.1, w)
    &&& path_ok(before, top, path)
    &&& path.leaves < dir_max(d)
    &&& e0.tail == 0
    &&& 0 < h < e0.sorted
    &&& leaf % PAGE == 0
    &&& fresh_page(mid, before, leaf as int)
    &&& m <= leaf_cap_of(w, ids)
    &&& run_of(mid, a2.0 as int, m, ids) == run_of(before, a0.0 as int, e0.sorted as int, e0.ids).skip(h)
    &&& bytes_of(mid.owned(), a2.1 as nat, (w * m) as nat) == bytes_of(before.owned(), (a0.1 + w * h) as nat, (w * m) as nat)
    &&& rewritten.owned() == placed_map(mid.owned(), entry_spec(d, l), entry_bytes(Entry { sorted: h as u32, ..e0 }))
    &&& only_page(after, rewritten, d)
    &&& table(after, d) == table(rewritten, d).insert(l + 1, Entry { fence: nth_of(mid, leaf as int, 0, ids), leaf, sorted: m as u32, tail: 0, ids })
    &&& level_of(word_of(after, d)) == 0
}

/// A run of `m` edges, targets `ids.0` wide at `from.0` and values at `from.1`, copied to the
/// fresh page at `leaf`: `words`, which spell its targets `ids.1` wide (`m1`), then its values
/// (`mid`); the bytes `before` held are as they were.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_copied<M: Memory>(mid: &Store<M>, m1: &Store<M>, m0: &Store<M>, before: &Store<M>, from: (int, int), leaf: u64, mw: (int, int), ids: (Ids, Ids), words: Seq<u8>)
    requires
        0 <= mw.1 <= MAX_WIDTH,
        0 <= mw.0 <= leaf_cap_of(mw.1, ids.1),
        0 <= from.0,
        0 <= from.1,
        before.owns(from.1, mw.1 * mw.0),
        leaf % PAGE == 0,
        leaf + PAGE <= u64::MAX,
        before.owned() <= m0.owned(),
        m0.owns(leaf as int, PAGE as int),
        forall|a: nat| #[trigger] m0.owned().contains_key(a) ==> before.owned().contains_key(a) || leaf <= a < leaf + PAGE,
        forall|a: nat| leaf <= a < leaf + PAGE ==> !#[trigger] before.owned().contains_key(a),
        words.len() == ids.1.off(mw.0),
        ids.1.all(words) == run_of(before, from.0, mw.0, ids.0),
        m1.owned() == placed_map(m0.owned(), leaf as int, words),
        mw.1 > 0 ==> mid.owned() == placed_map(m1.owned(), leaf_arrays(leaf, mw.1, ids.1).1 as int, bytes_of(m1.owned(), from.1 as nat, (mw.1 * mw.0) as nat)),
        mw.1 == 0 ==> mid.owned() == m1.owned(),
    ensures
        fresh_page(mid, before, leaf as int),
        run_of(mid, leaf as int, mw.0, ids.1) == run_of(before, from.0, mw.0, ids.0),
        bytes_of(mid.owned(), leaf_arrays(leaf, mw.1, ids.1).1 as nat, (mw.1 * mw.0) as nat) == bytes_of(before.owned(), from.1 as nat, (mw.1 * mw.0) as nat),
{
    let m = mw.0;
    let w = mw.1;
    let z = ids.1.off(m);
    let a2 = leaf_arrays(leaf, w, ids.1);
    lemma_leaf(w, m, ids.1);
    lemma_inside(m0.owned(), leaf as int, words, 0, z);
    assert(words.subrange(0, z) =~= words);
    if w > 0 {
        let v = bytes_of(m1.owned(), from.1 as nat, (w * m) as nat);
        assert forall|a: nat| from.1 <= a < from.1 + w * m implies #[trigger] m1.owned()[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            assert(before.owned().submap_of(m0.owned()));
            assert(m0.owned().dom().contains(a));
            assert(!(leaf <= a < leaf + PAGE));
        }
        lemma_same_bytes(m1.owned(), before.owned(), from.1, w * m);
        assert(a2.1 == leaf + ids.1.off(leaf_cap_of(w, ids.1)) && a2.1 + w * m <= leaf + PAGE);
        assert(leaf + z <= a2.1);
        lemma_outside(m1.owned(), a2.1 as int, v, leaf as int, z);
        lemma_inside(m1.owned(), a2.1 as int, v, 0, w * m);
        assert(v.subrange(0, w * m) =~= v);
        assert(v.len() == w * m);
        assert(bytes_of(mid.owned(), a2.1 as nat, (w * m) as nat) =~= v);
        assert(v == bytes_of(before.owned(), from.1 as nat, (w * m) as nat));
    } else {
        assert(w * m == 0) by (nonlinear_arith) requires w == 0;
        assert(bytes_of(mid.owned(), a2.1 as nat, 0) =~= bytes_of(before.owned(), from.1 as nat, 0));
    }
    assert(bytes_of(mid.owned(), a2.1 as nat, (w * m) as nat) == bytes_of(before.owned(), from.1 as nat, (w * m) as nat));
    assert(bytes_of(mid.owned(), leaf as nat, z as nat) =~= words);
    lemma_run_bytes(mid.owned(), leaf as int, m, ids.1);
    assert(run_of(mid, leaf as int, m, ids.1) =~= ids.1.all(words));
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies mid.owned().contains_key(a) && mid.owned()[a] == before.owned()[a] by {
        assert(before.owned().submap_of(m0.owned()));
        assert(m0.owned().dom().contains(a));
        assert(m0.owned()[a] == before.owned()[a]);
    }
}

/// Bytes owned before the graph took more are owned after, as they were.
pub(in crate::bucket) proof fn lemma_owns_grown<M: Memory>(after: &Store<M>, before: &Store<M>, at: int, len: int)
    requires
        before.owned() <= after.owned(),
        before.owns(at, len),
    ensures
        after.owns(at, len),
        forall|a: nat| at <= a < at + len ==> #[trigger] after.owned()[a] == before.owned()[a],
{
    assert forall|a: nat| at <= a < at + len implies #[trigger] after.owned().dom().contains(a) by {
        assert(before.owned().dom().contains(a));
        assert(before.owned().contains_key(a));
        assert(before.owned().submap_of(after.owned()));
    }
    assert forall|a: nat| at <= a < at + len implies #[trigger] after.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
        assert(before.owned().submap_of(after.owned()));
        assert(after.owned().dom().contains(a));
    }
}

/// The directory of `path` still lists as many leaves, in its page, after the fresh page of
/// [`fresh_page`] and a rewrite of the leaf's entry.
pub(super) proof fn lemma_entry_rewritten<M: Memory>(rewritten: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: (Entry, int))
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        path_ok(before, hub.0, path),
        fresh_page(mid, before, e.1),
        entry_fits(e.0),
        rewritten.owned() == placed_map(mid.owned(), entry_spec(path.directory as int, path.leaf as int), entry_bytes(e.0)),
    ensures
        hub_page_ok(rewritten, path.directory as int),
        count_of(word_of(rewritten, path.directory as int)) == path.leaves,
        only_page(rewritten, mid, path.directory as int),
        entry_in(rewritten, path.directory as int, path.leaf as int) == e.0,
{
    let d = path.directory as int;
    lemma_path(before, hub.0, hub.1, hub.2, path);
    lemma_directory(before, hub.0, hub.1, hub.2, path_r(before, hub.0, path));
    lemma_fresh_kept(mid, before, e.1, d);
    lemma_directory_kept(mid, before, d);
    lemma_entry_written(rewritten, mid, d, path.leaf as int, e.0);
    lemma_table_kept(rewritten, mid, d, entry_set(d, path.leaf as int), path.leaf as int);
}

/// The entries of the halves of a split leaf.
pub(super) open spec fn halves<M: Memory>(mid: &Store<M>, e0: Entry, cut: (int, (u64, Ids))) -> (Entry, Entry) {
    (Entry { sorted: cut.0 as u32, ..e0 }, Entry { fence: nth_of(mid, cut.1.0 as int, 0, cut.1.1), leaf: cut.1.0, sorted: (e0.sorted - cut.0) as u32, tail: 0, ids: cut.1.1 })
}

/// After [`leaf_split`], every page of the hub but the directory is kept, the new leaf is kept
/// from `mid`, and the directory lists the halves.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_split_pages<M: Memory>(after: &Store<M>, rewritten: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, cut: (int, (u64, Ids)))
    requires
        leaf_split(after, rewritten, mid, before, hub, path, cut),
    ensures
        forall|i: int| 0 <= i < hub_pages(before, hub.0).len() && hub_pages(before, hub.0)[i] != path.directory
            ==> page_kept(after, before, #[trigger] hub_pages(before, hub.0)[i], Set::empty()),
        cut.1.0 as int != path.directory,
        hub_page_ok(after, path.directory as int),
        page_kept(after, mid, cut.1.0 as int, Set::empty()),
        table(after, path.directory as int) == table(before, path.directory as int)
            .update(path.leaf as int, halves(mid, entry_in(before, path.directory as int, path.leaf as int), cut).0)
            .insert(path.leaf + 1, halves(mid, entry_in(before, path.directory as int, path.leaf as int), cut).1),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let pages = hub_pages(before, top);
    let leaf = cut.1.0;
    let e0 = entry_in(before, d, l);
    let (e1, e2) = halves(mid, e0, cut);
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    lemma_directory(before, top, count, w, path_r(before, hub.0, path));
    let di = dir_at(before, top, path_r(before, hub.0, path));
    assert(pages[di] == d);
    lemma_page_ok(before, top, count, w, di);
    lemma_fresh_kept(mid, before, leaf as int, d);
    lemma_entry_in_fits(before, d, l);
    lemma_entry_written(rewritten, mid, d, l, e1);
    assert forall|i: int| 0 <= i < pages.len() && pages[i] != d implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, top, count, w, i);
        lemma_fresh_kept(mid, before, leaf as int, pages[i]);
        lemma_hub_bodies_apart(before, top, count, w, i, di);
        lemma_other_page(rewritten, mid, d, pages[i]);
        lemma_kept_twice(rewritten, mid, before, pages[i]);
        assert(hub_page_ok(rewritten, pages[i])) by {
            lemma_hub_page_owns(before, pages[i]);
            assert forall|a: nat| page_start(pages[i]) <= a < page_end(pages[i]) implies #[trigger] rewritten.owned().dom().contains(a) by {
                assert(before.owned().dom().contains(a));
            }
        }
        lemma_other_page(after, rewritten, d, pages[i]);
        lemma_kept_twice(after, rewritten, before, pages[i]);
    }
    assert(leaf as int != d) by {
        assert(before.owned().dom().contains(d as nat));
    }
    lemma_fresh_body_apart(before, d, leaf as int);
    lemma_other_page(rewritten, mid, d, leaf as int);
    assert(page_ok(rewritten, leaf as int));
    lemma_other_page(after, rewritten, d, leaf as int);
    lemma_kept_twice(after, rewritten, mid, leaf as int);
    // The directory: entry `l` rewritten from `mid` on, the rest as `before` had it.
    lemma_directory_kept(mid, before, d);
    lemma_table_kept(rewritten, mid, d, entry_set(d, l), l);
    assert(table(rewritten, d) =~= table(before, d).update(l, e1));
}

/// After [`leaf_split`], the halves hold the merged leaf's edges below and from the cut, are
/// right, and the upper half's fence is its least target.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_split_edges<M: Memory>(after: &Store<M>, rewritten: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, cut: (int, (u64, Ids)))
    requires
        leaf_split(after, rewritten, mid, before, hub, path, cut),
    ensures
        ({
            let e0 = entry_in(before, path.directory as int, path.leaf as int);
            let (e1, e2) = halves(mid, e0, cut);
            let x0 = leaf_edges(before, e0, hub.2);
            &&& leaf_edges(after, e1, hub.2) == x0.take(cut.0)
            &&& leaf_edges(after, e2, hub.2) == x0.skip(cut.0)
            &&& leaf_ok(after, e1, hub.2)
            &&& leaf_ok(after, e2, hub.2)
            &&& e2.fence == x0[cut.0].0
            &&& forall|a: int, b: int| 0 <= a <= b < x0.len() ==> #[trigger] x0[a].0 <= #[trigger] x0[b].0
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let (h, (leaf, ids)) = cut;
    let e0 = entry_in(before, d, l);
    let (e1, e2) = halves(mid, e0, cut);
    let n = e0.sorted as int;
    let m = n - h;
    let x0 = leaf_edges(before, e0, w);
    lemma_split_pages(after, rewritten, mid, before, hub, path, cut);
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    let ts = tables(before, top);
    let pos = path_pos(before, top, path);
        assert(hub_pages(before, top)[leaf_at(before, top, pos)] == e0.leaf);
    assert(leaf_ok(before, e0, w));
    lemma_leaf_kept(after, before, e0, w);
    assert(leaf_edges(after, e1, w) =~= leaf_edges(after, e0, w).take(h));
    assert(leaf_ok(after, e1, w));
    lemma_leaf(w, n, e0.ids);
    lemma_leaf(w, m, ids);
    let (a0, a2) = (leaf_arrays(e0.leaf, w, e0.ids), leaf_arrays(leaf, w, ids));
    assert(0 <= w * m && w * m + ids.off(leaf_cap_of(w, ids)) <= PAGE);
    lemma_same_bytes(after.owned(), mid.owned(), a2.0 as int, ids.off(m));
    lemma_run_copied(after.owned(), mid.owned(), a2.0 as int, a2.0 as int, m, ids);
    assert(run_of(after, a2.0 as int, m, ids) =~= run_of(mid, a2.0 as int, m, ids));
    lemma_same_bytes(after.owned(), mid.owned(), a2.1 as int, w * m);
    lemma_moved_run(after, before, (a0, a2), (h, m), w, (e0.ids, ids));
    assert(leaf_edges(after, e2, w) =~= x0.skip(h));
    lemma_leaf_word(before, e0, w);
    assert forall|a: int, b: int| 0 <= a <= b < x0.len() implies #[trigger] x0[a].0 <= #[trigger] x0[b].0 by {
        assert(nth_of(before, e0.leaf as int, a, e0.ids) <= nth_of(before, e0.leaf as int, b, e0.ids));
    }
    // The upper half's fence is its first target.
    assert(run_of(mid, a2.0 as int, m, ids)[0] == run_of(before, a0.0 as int, n, e0.ids).skip(h)[0]);
    assert(e2.fence == x0[h].0);
    // The upper half ascends.
    lemma_leaf_word(after, e2, w);
    assert forall|a: int, b: int| 0 <= a <= b < m implies #[trigger] nth_of(after, leaf as int, a, ids) <= #[trigger] nth_of(after, leaf as int, b, ids) by {
        assert(leaf_edges(after, e2, w)[a] == x0[h + a]);
        assert(leaf_edges(after, e2, w)[b] == x0[h + b]);
    }
    assert forall|a: nat| leaf <= a < leaf + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(mid.owned().dom().contains(a));
    }
}

/// After [`leaf_split`], only the directory's bytes changed, and new ones are the new leaf's.
pub(super) proof fn lemma_split_kept_off<M: Memory>(after: &Store<M>, rewritten: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, cut: (int, (u64, Ids)))
    requires
        leaf_split(after, rewritten, mid, before, hub, path, cut),
    ensures
        kept_off(after, before, path.directory as int, cut.1.0 as int),
{
    let (d, l) = (path.directory as int, path.leaf as int);
    let e1 = halves(mid, entry_in(before, d, l), cut).0;
    lemma_path(before, hub.0, hub.1, hub.2, path);
    lemma_entry_place(d, l);
    lemma_entry_in_fits(before, d, l);
    lemma_entry(e1);
    lemma_directory(before, hub.0, hub.1, hub.2, path_r(before, hub.0, path));
    lemma_hub_page_owns(before, d);
    lemma_entry_in_body(d, l);
    assert(rewritten.owned().dom() =~= mid.owned().dom());
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(d <= a < page_end(d))
        implies after.owned()[a] == before.owned()[a] by {
        assert(rewritten.owned()[a] == mid.owned()[a]);
    }
}

/// Splitting the merged leaf of `path` at `cut.0` into a new leaf at `cut.1` listed after it
/// ([`leaf_split`]) keeps the hub right and its edges.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_leaf_split<M: Memory>(after: &Store<M>, rewritten: &Store<M>, mid: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, cut: (int, (u64, Ids)))
    requires
        leaf_split(after, rewritten, mid, before, hub, path, cut),
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_edges(after, hub.0, hub.2).to_multiset() == hub_edges(before, hub.0, hub.2).to_multiset(),
        hub_grown(after, before, (hub.0, hub.0)),
        hub_fences(after, hub.0) == hub_fences(before, hub.0)
            .insert(path_pos(before, hub.0, path) + 1, halves(mid, entry_in(before, path.directory as int, path.leaf as int), cut).1.fence),
        leaf_inserted(after, before, hub, path, halves(mid, entry_in(before, path.directory as int, path.leaf as int), cut)),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let (h, (leaf, ids)) = cut;
    let pos = path_pos(before, top, path);
    let pages = hub_pages(before, top);
    let e0 = entry_in(before, d, l);
    let es = halves(mid, e0, cut);
    let x0 = leaf_edges(before, e0, w);
    lemma_split_pages(after, rewritten, mid, before, hub, path, cut);
    lemma_split_edges(after, rewritten, mid, before, hub, path, cut);
    lemma_path(before, top, count, w, path);
    lemma_pages(before, top, count, w);
    let ts = tables(before, top);
        let di = dir_at(before, top, path_r(before, hub.0, path));
    lemma_directory(before, top, count, w, path_r(before, hub.0, path));
    assert(pages[leaf_at(before, top, pos)] == e0.leaf && pages[di] == d);
    assert(leaf_inserted(after, before, hub, path, es));
    // The fences.
    let (f, t) = (hub_fences(before, top), hub_targets(before, top, w));
    let s = t[pos];
    assert(s =~= x0.map_values(|x: (u32, Seq<u8>)| x.0));
    lemma_split_keeps(f, t, pos, h);
    assert(f.update(pos, es.0.fence) =~= f);
    assert(leaf_edges(after, es.0, w).map_values(|x: (u32, Seq<u8>)| x.0) =~= s.take(h));
    assert(leaf_edges(after, es.1, w).map_values(|x: (u32, Seq<u8>)| x.0) =~= s.skip(h));
    lemma_leaf_inserted(after, before, hub, path, es);
    lemma_inserted_edges(after, before, hub, path, es);
    // The edges.
    assert(x0.take(h) + x0.skip(h) =~= x0);
    vstd::seq_lib::lemma_multiset_commutative(x0.take(h), x0.skip(h));
    let (ma, mb, m0) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), x0.to_multiset());
    assert forall|v| #[trigger] ma.count(v) == mb.count(v) by {
        assert(ma.add(m0).count(v) == mb.add(x0.take(h).to_multiset()).add(x0.skip(h).to_multiset()).count(v));
    }
    assert(ma =~= mb);
    assert(x0.len() == x0.take(h).len() + x0.skip(h).len());
    // What changed.
    lemma_inserted_shape(after, before, hub, path, es);
    lemma_split_kept_off(after, rewritten, mid, before, hub, path, cut);
    lemma_grown_by(after, before, (top, top), (di, leaf_at(before, top, pos) + 1), leaf as int);
}

/// What [`lemma_hub_made`] asks: `n` sorted edges `es` laid at the start of the fresh
/// `page` (`copied`), then the nook at the end of that page made a directory listing just that
/// leaf (`after`).
pub(super) open spec fn hub_made<M: Memory>(after: &Store<M>, copied: &Store<M>, before: &Store<M>, es: Seq<(u32, Seq<u8>)>, nw: (int, int), page: (u64, Ids)) -> bool {
    let (leaf, ids) = page;
    let n = nw.0;
    let w = nw.1;
    let dir = leaf + BODY;
    &&& 0 <= w <= MAX_WIDTH
    &&& 0 <= n <= leaf_cap_of(w, ids)
    &&& sorted(es)
    &&& leaf % PAGE == 0
    &&& leaf + PAGE < 0x1000_0000_0000
    &&& fresh_page(copied, before, leaf as int)
    &&& run_edges(copied, leaf_arrays(leaf, w, ids), n, w, ids) == es
    &&& only_page(after, copied, dir)
    &&& table(after, dir) == seq![Entry { fence: nth_of(copied, leaf as int, 0, ids), leaf, sorted: n as u32, tail: 0, ids }]
    &&& level_of(word_of(after, dir)) == 0
}

/// A hub [`hub_made`] is right, holds the run's edges, and only its leaf's page is new.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub(super) proof fn lemma_hub_made<M: Memory>(after: &Store<M>, copied: &Store<M>, before: &Store<M>, es: Seq<(u32, Seq<u8>)>, nw: (int, int), page: (u64, Ids))
    requires
        hub_made(after, copied, before, es, nw, page),
    ensures
        hub_ok(after, page.0 + BODY, nw.0, nw.1),
        hub_edges(after, page.0 + BODY, nw.1) == es,
        hub_pages(after, page.0 + BODY) == seq![page.0 + BODY, page.0 as int],
        hub_leaves(after, page.0 + BODY) == seq![Entry { fence: nth_of(copied, page.0 as int, 0, page.1), leaf: page.0, sorted: nw.0 as u32, tail: 0, ids: page.1 }],
        level_of(word_of(after, page.0 + BODY)) == 0,
        forall|a: nat| in_pages(hub_pages(after, page.0 + BODY), a as int) ==> !#[trigger] before.owned().contains_key(a),
        forall|a: nat| #[trigger] before.owned().contains_key(a) ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a],
        forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
            ==> in_pages(hub_pages(after, page.0 + BODY), a as int),
{
    reveal(root_ok);
    let n = nw.0;
    let w = nw.1;
    let (leaf, ids) = page;
    let l = leaf as int;
    let dir = l + BODY;
    let e = Entry { fence: nth_of(copied, l, 0, ids), leaf, sorted: n as u32, tail: 0, ids };
    let arrays = leaf_arrays(leaf, w, ids);
    lemma_leaf(w, n, ids);
    assert(dir % PAGE as int == BODY && page_end(dir) == l + PAGE && body_end(dir) == l + PAGE) by (nonlinear_arith)
        requires l % 4096 == 0, dir == l + 4032, page_end(dir) == dir - dir % 4096 + 4096,
            body_end(dir) == if dir % 4096 == 0 { dir + 4032 } else { page_end(dir) };
    // The leaf's body, before the nook, is kept from `copied` on, and holds the run.
    assert(0 <= w * n) by (nonlinear_arith) requires 0 <= n, 0 <= w;
    assert forall|x: nat| arrays.0 <= x < arrays.0 + ids.off(n) implies #[trigger] after.owned()[x] == copied.owned()[x] by {
        assert(copied.owned().dom().contains(x));
    }
    assert forall|x: nat| arrays.1 <= x < arrays.1 + w * n implies #[trigger] after.owned()[x] == copied.owned()[x] by {
        assert(copied.owned().dom().contains(x));
    }
    lemma_same_edges(after, copied, arrays, n, w, ids);
    assert(leaf_edges(after, e, w) == es);
    lemma_sorted_run(after, arrays, n, w, ids);
    assert forall|a: nat| l <= a < l + PAGE implies #[trigger] after.owned().dom().contains(a) by {
        assert(copied.owned().dom().contains(a));
    }
    assert(leaf_ok(after, e, w));
    // The nook lists just the leaf.
    assert(nook_ok(after, dir));
    assert(table(after, dir).len() == 1);
    assert(dir_max(dir) == NOOK_MAX);
    assert(directory_ok(after, dir));
    assert(tables(after, dir) == seq![seq![e]]);
    lemma_flat_one(seq![e]);
    assert(hub_leaves(after, dir) == seq![e]);
    assert(hub_pages(after, dir) =~= seq![dir, l]);
    let ls = hub_leaves(after, dir).map_values(|x: Entry| leaf_edges(after, x, w));
    assert(ls =~= seq![es]);
    lemma_flat_one(es);
    assert(hub_edges(after, dir, w) == es);
    // Its fence is the least target.
    let fs = hub_fences(after, dir);
    let ts = hub_targets(after, dir, w);
    assert(fs =~= seq![e.fence]);
    lemma_leaf_word(after, e, w);
    if n > 0 {
        assert(run_edges(copied, arrays, n, w, ids)[0].0 == nth_of(copied, l, 0, ids));
    }
    assert forall|k: int, x: u32| 0 <= k < ts.len() && #[trigger] ts[k].contains(x) implies {
        &&& fs[k] <= x
        &&& (k + 1 < fs.len() ==> x <= fs[k + 1])
    } by {
        let p = choose|p: int| 0 <= p < ts[k].len() && ts[k][p] == x;
        assert(k == 0);
        assert(ts[0] == es.map_values(|y: (u32, Seq<u8>)| y.0));
        assert(es[0].0 <= es[p].0);
        assert(es[0].0 == nth_of(copied, l, 0, ids));
    }
    assert(fenced(fs, ts));
    // Only the leaf's page is new.
    let hp = hub_pages(after, dir);
    assert forall|a: nat| in_pages(hp, a as int) implies !#[trigger] before.owned().contains_key(a) by {
        let i = choose|i: int| 0 <= i < hp.len() && page_start(#[trigger] hp[i]) <= a < page_end(hp[i]);
        assert(l <= a < l + PAGE);
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(copied.owned().contains_key(a));
        assert(!(l <= a < l + PAGE));
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies in_pages(hp, a as int) by {
        assert(after.owned().dom().contains(a));
        assert(copied.owned().contains_key(a));
        assert(page_start(hp[1]) <= a < page_end(hp[1]));
    }
}

/// Entries `k + 1` to `n` of the directory at `d` moved one down (`moved`), and the header
/// rewritten to count `n - 1` (`after`): the directory no longer lists entry `k`, and only its
/// page changed.
pub(in crate::bucket) proof fn lemma_entry_removed<M: Memory>(after: &Store<M>, before: &Store<M>, d: int, at: (int, int), moved: Map<nat, u8>, word: u32)
    requires
        hub_page_ok(before, d),
        0 <= at.0 < at.1 <= dir_max(d),
        count_of(word_of(before, d)) == at.1,
        moved == placed_map(before.owned(), entry_spec(d, at.0),
            bytes_of(before.owned(), entry_spec(d, at.0 + 1) as nat, (ENTRY * (at.1 - at.0 - 1)) as nat)),
        after.owned() == placed_map(moved, d, u32_bytes(word)),
        count_of(word) == at.1 - 1,
    ensures
        table(after, d) == table(before, d).remove(at.0),
        only_page(after, before, d),
{
    let (k, n) = at;
    let m0 = before.owned();
    let a = entry_spec(d, k);
    let data = bytes_of(m0, entry_spec(d, k + 1) as nat, (ENTRY * (n - k - 1)) as nat);
    lemma_header_written(after, moved, d, word);
    lemma_u32();
    assert(u32_bytes(word).len() == 4);
    lemma_entry_place(d, n - 1);
    lemma_entry_place(d, k);
    lemma_hub_page_owns(before, d);
    lemma_entry_in_body(d, n - 1);
    assert(after.owned().dom() =~= m0.dom());
    assert forall|x: nat| #[trigger] m0.contains_key(x) && !(d <= x < body_end(d)) implies after.owned()[x] == m0[x] by {
        assert(moved[x] == m0[x]);
    }
    assert forall|i: int| 0 <= i < n - 1 implies #[trigger] entry_in(after, d, i) == table(before, d).remove(k)[i] by {
        let x = entry_spec(d, i);
        lemma_entry_place(d, i);
        lemma_outside(moved, d, u32_bytes(word), x, ENTRY as int);
        if i < k {
            lemma_outside(m0, a, data, x, ENTRY as int);
        } else {
            lemma_entry_place(d, i + 1);
            lemma_inside(m0, a, data, ENTRY * (i - k), ENTRY as int);
            assert(data.subrange(ENTRY * (i - k), ENTRY * (i - k) + ENTRY)
                =~= bytes_of(m0, entry_spec(d, i + 1) as nat, ENTRY as nat));
        }
    }
    assert(table(after, d) =~= table(before, d).remove(k));
}

} // verus!
