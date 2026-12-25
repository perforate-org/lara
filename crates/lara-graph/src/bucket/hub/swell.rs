//! Merging a sorted run of edges into the hub's leaf its first edge belongs in: as many of them
//! as belong there and fit are written at once, in order with the leaf's own.
//!
//! An insert reads the way down from the hub's top, puts one edge in the leaf's tail and writes
//! the leaf's entry; a run with [`MANY`] or more edges for a leaf pays for that once. The caller
//! inserts one at a time what is left: an edge whose leaf is full makes room there, and the run
//! goes on in the room it made.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`Bucket::swell_hub`] keeps the hub right, adds the first
//! edges of the run to its multiset, as many as it returns, and touches only the hub's pages.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Entry, Path, leaf_cap, merge_tail, put_merged, values_of};
#[cfg(verus_keep_ghost)]
use crate::bucket::run::lemma_pairs_read;
use crate::bucket::{Bucket, Scratch, Tier, index, merge};
#[cfg(verus_keep_ghost)]
use crate::bucket::{lemma_pairs_window, pairs, sorted};
use crate::store::Store;
use crate::store::ids::{Ids, Targets};
use crate::store::le;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How many edges of a run a leaf takes at once at least: fewer cost less one at a time, in the
/// leaf's tail, than rewriting the leaf.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MANY: usize = 6;

#[cfg(verus_keep_ghost)]
verus! {

/// The entry of a leaf without a tail after `n` edges, the first to `first`, joined it, its
/// targets now `ids` wide: the fence lowered to `first` for a directory's first leaf.
spec fn swollen(e: Entry, n: int, first: u32, lead: bool, ids: Ids) -> Entry {
    Entry {
        sorted: (e.sorted + n) as u32,
        ids,
        fence: if lead && first < e.fence { first } else { e.fence },
        ..e
    }
}

/// The fences stay right when targets from `lo` to `hi` join leaf `k`, where `lo` belongs, none
/// past the next fence: `lo` lowers leaf `k`'s fence only when `k` is a directory's first leaf, and
/// so (when `lo` is below it) the hub's first.
proof fn lemma_run_fences(fences: Seq<u32>, leaves: Seq<Seq<u32>>, k: int, with: Seq<u32>, run: (u32, u32), lead: bool)
    requires
        fenced(fences, leaves),
        leaf_for(fences, run.0, k),
        k == 0 ==> lead,
        forall|j: int| k < j < fences.len() ==> #[trigger] fences[j] >= run.1,
        forall|x: u32| #[trigger] with.contains(x) ==> leaves[k].contains(x) || run.0 <= x <= run.1,
    ensures
        ({
            let f = if lead && run.0 < fences[k] { run.0 } else { fences[k] };
            &&& fenced(fences.update(k, f), leaves.update(k, with))
            &&& k > 0 ==> f == fences[k]
        }),
{
    let f = if lead && run.0 < fences[k] { run.0 } else { fences[k] };
    let fs = fences.update(k, f);
    let ls = leaves.update(k, with);
    assert forall|a: int, b: int| 0 <= a <= b < fs.len() implies #[trigger] fs[a] <= #[trigger] fs[b] by {
        assert(fences[a] <= fences[b]);
    }
    assert forall|j: int, x: u32| 0 <= j < ls.len() && #[trigger] ls[j].contains(x) implies {
        &&& fs[j] <= x
        &&& (j + 1 < fs.len() ==> x <= fs[j + 1])
    } by {
        if j == k {
            assert(with.contains(x));
            if j + 1 < fs.len() {
                assert(fences[j + 1] >= run.1);
            }
        } else {
            assert(leaves[j].contains(x));
        }
    }
}

/// What writing `out`'s `n` edges over the leaf at `leaf`, from its first on, leaves: `out`'s bytes
/// where the leaf's arrays are, and the bytes outside its body as they were.
proof fn lemma_run_wrote(after: Map<nat, u8>, before: Map<nat, u8>, leaf: u64, nw: (int, int), out: (Seq<u8>, Seq<u8>), ids: Ids)
    requires
        0 <= nw.0 <= leaf_cap_of(nw.1, ids),
        0 <= nw.1 <= MAX_WIDTH,
        leaf + PAGE <= u64::MAX,
        owned(before, leaf as int, PAGE as int),
        out.0.len() == ids.off(nw.0),
        out.1.len() == nw.1 * nw.0,
        merge_wrote(after, before, (leaf as int, leaf_arrays(leaf, nw.1, ids).1 as int, nw.1), (0, nw.0), out, ids),
    ensures
        after.dom() == before.dom(),
        forall|a: nat| #[trigger] before.contains_key(a) && !(leaf <= a < leaf + BODY) ==> after[a] == before[a],
        bytes_of(after, leaf as nat, ids.off(nw.0) as nat) == out.0,
        bytes_of(after, leaf_arrays(leaf, nw.1, ids).1 as nat, (nw.1 * nw.0) as nat) == out.1,
{
    let (n, w) = nw;
    let v = leaf_arrays(leaf, w, ids).1 as int;
    let z = ids.off(n);
    lemma_leaf(w, n, ids);
    assert(ids.off(0) == 0 && w * 0 == 0);
    assert(window(out.0, 0, z) =~= out.0);
    assert(window(out.1, 0, w * n) =~= out.1);
    let wrote = placed_map(before, leaf as int, out.0);
    assert(after.dom() =~= before.dom());
    lemma_inside(before, leaf as int, out.0, 0, z);
    assert(out.0.subrange(0, z) =~= out.0);
    if w > 0 {
        assert(owned(wrote, v, w * n));
        assert(owned(wrote, leaf as int, z));
        lemma_outside(wrote, v, out.1, leaf as int, z);
        lemma_inside(wrote, v, out.1, 0, w * n);
        assert(out.1.subrange(0, w * n) =~= out.1);
    } else {
        assert(w * n == 0) by (nonlinear_arith) requires w == 0;
        assert(bytes_of(after, v as nat, 0) =~= out.1);
    }
}

/// What [`lemma_swollen`] asks: the leaf of `path`, which has no tail, had its edges and those of
/// `run`, in order, written over it as `out`, and its entry then rewritten to [`swollen`].
spec fn swelled<M: Memory>(after: &Store<M>, mid: Map<nat, u8>, before: &Store<M>, hub: (int, int, int), path: Path, run: Seq<(u32, Seq<u8>)>, out: (Seq<u8>, Seq<u8>), ids: Ids) -> bool {
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = swollen(e0, run.len() as int, run[0].0, l == 0, ids);
    let n = e0.sorted + run.len();
    let es = pairs(ids.all(out.0), out.1, w);
    &&& hub_ok(before, top, count, w)
    &&& path_ok(before, top, path)
    &&& e0.tail == 0
    &&& run.len() > 0
    &&& sorted(run)
    &&& leaf_for(hub_fences(before, top), run[0].0, path_pos(before, top, path))
    &&& forall|j: int| path_pos(before, top, path) < j < hub_fences(before, top).len()
        ==> #[trigger] hub_fences(before, top)[j] >= run.last().0
    &&& n <= leaf_cap_of(w, ids)
    &&& out.0.len() == ids.off(n)
    &&& out.1.len() == w * n
    &&& merge_wrote(mid, before.owned(), (e0.leaf as int, leaf_arrays(e0.leaf, w, ids).1 as int, w), (0, n), out, ids)
    &&& sorted(es)
    &&& es.to_multiset() == leaf_edges(before, e0, w).to_multiset().add(run.to_multiset())
    &&& after.owned() == placed_map(mid, entry_spec(d, l), entry_bytes(e))
}

/// The leaf of a [`swelled`]: right, holding its edges and the run's, and the only page written but
/// for its entry.
proof fn lemma_swollen_leaf<M: Memory>(after: &Store<M>, mid: Map<nat, u8>, before: &Store<M>, hub: (int, int, int), path: Path, run: Seq<(u32, Seq<u8>)>, out: (Seq<u8>, Seq<u8>), ids: Ids)
    requires
        swelled(after, mid, before, hub, path, run, out, ids),
    ensures
        ({
            let (d, l) = (path.directory as int, path.leaf as int);
            let e0 = entry_in(before, d, l);
            let e = swollen(e0, run.len() as int, run[0].0, l == 0, ids);
            &&& entry_fits(e)
            &&& leaf_ok(after, e, hub.2)
            &&& leaf_edges(after, e, hub.2) == pairs(ids.all(out.0), out.1, hub.2)
            &&& touched_leaf(after, before, (e.leaf as int, d, l), e)
        }),
{
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = swollen(e0, run.len() as int, run[0].0, l == 0, ids);
    let n = e0.sorted + run.len();
    let (t, v) = leaf_arrays(e0.leaf, w, ids);
    lemma_path(before, top, count, w, path);
    lemma_entry_in_fits(before, d, l);
    assert(leaf_ok(before, e0, w));
    lemma_leaf(w, n, ids);
    lemma_entry(e);
    lemma_leaf_apart(before, hub, path);
    lemma_run_wrote(mid, before.owned(), e0.leaf, (n, w), out, ids);
    assert(bytes_of(after.owned(), t as nat, ids.off(n) as nat) =~= bytes_of(mid, t as nat, ids.off(n) as nat)) by {
        assert forall|i: int| 0 <= i < ids.off(n) implies #[trigger] bytes_of(after.owned(), t as nat, ids.off(n) as nat)[i]
            == bytes_of(mid, t as nat, ids.off(n) as nat)[i] by {
            let a = (t + i) as nat;
            assert(!entry_set(d, l).contains(a));
            assert(before.owned().dom().contains(a));
        }
    }
    assert(bytes_of(after.owned(), v as nat, (w * n) as nat) =~= bytes_of(mid, v as nat, (w * n) as nat)) by {
        assert forall|i: int| 0 <= i < w * n implies #[trigger] bytes_of(after.owned(), v as nat, (w * n) as nat)[i]
            == bytes_of(mid, v as nat, (w * n) as nat)[i] by {
            let a = (v + i) as nat;
            assert(!entry_set(d, l).contains(a));
            assert(before.owned().dom().contains(a));
        }
    }
    lemma_pairs_read(after, (t, v), n, w, ids);
    let es = pairs(ids.all(out.0), out.1, w);
    assert(leaf_edges(after, e, w) == es);
    assert(after.owned().dom() =~= before.owned().dom());
    lemma_leaf_word(after, e, w);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] nth_of(after, e.leaf as int, a, ids) <= #[trigger] nth_of(after, e.leaf as int, b, ids) by {
        assert(leaf_edges(after, e, w)[a].0 <= leaf_edges(after, e, w)[b].0);
    }
    assert(bytes_of(after.owned(), entry_spec(d, l) as nat, ENTRY as nat) =~= entry_bytes(e)) by {
        lemma_inside(mid, entry_spec(d, l), entry_bytes(e), 0, ENTRY as int);
        assert(entry_bytes(e).subrange(0, ENTRY as int) =~= entry_bytes(e));
    }
}

/// After a [`swelled`] the hub is right and holds the run's edges more.
proof fn lemma_swollen<M: Memory>(after: &Store<M>, mid: Map<nat, u8>, before: &Store<M>, hub: (int, int, int), path: Path, run: Seq<(u32, Seq<u8>)>, out: (Seq<u8>, Seq<u8>), ids: Ids)
    requires
        swelled(after, mid, before, hub, path, run, out, ids),
    ensures
        ({
            let (top, count, w) = hub;
            &&& hub_ok(after, top, count + run.len(), w)
            &&& hub_edges(after, top, w).to_multiset() == hub_edges(before, top, w).to_multiset().add(run.to_multiset())
            &&& hub_frame(after, before, top)
            &&& hub_pages(after, top) == hub_pages(before, top)
        }),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (top, count, w) = hub;
    let (d, l) = (path.directory as int, path.leaf as int);
    let e0 = entry_in(before, d, l);
    let e = swollen(e0, run.len() as int, run[0].0, l == 0, ids);
    let pos = path_pos(before, top, path);
    lemma_swollen_leaf(after, mid, before, hub, path, run, out, ids);
    lemma_path(before, top, count, w, path);
    let r = path_r(before, top, path);
    lemma_directory(before, top, count, w, r);
    if r > 0 {
        lemma_directory(before, top, count, w, r - 1);
    }
    let fences = hub_fences(before, top);
    let targets = hub_targets(before, top, w);
    let (old_edges, new_edges) = (leaf_edges(before, e0, w), leaf_edges(after, e, w));
    let with = new_edges.map_values(|x: (u32, Seq<u8>)| x.0);
    assert(fences[pos] == e0.fence);
    assert(targets[pos] == old_edges.map_values(|x: (u32, Seq<u8>)| x.0));
    assert forall|x: u32| #[trigger] with.contains(x) implies targets[pos].contains(x) || run[0].0 <= x <= run.last().0 by {
        let i = choose|i: int| 0 <= i < with.len() && with[i] == x;
        let edge = new_edges[i];
        assert(new_edges.to_multiset().count(edge) > 0);
        if old_edges.to_multiset().count(edge) > 0 {
            let j = choose|j: int| 0 <= j < old_edges.len() && old_edges[j] == edge;
            assert(targets[pos][j] == x);
        } else {
            assert(run.contains(edge));
            let j = choose|j: int| 0 <= j < run.len() && run[j] == edge;
            assert(run[0].0 <= run[j].0 && run[j].0 <= run[run.len() - 1].0);
        }
    }
    lemma_run_fences(fences, targets, pos, with, (run[0].0, run.last().0), l == 0);
    lemma_touched_leaf(after, before, hub, path, e);
    lemma_leaf_rewrite(after, before, hub, path, e);
    let (m2, m0, mo) = (hub_edges(after, top, w).to_multiset(), hub_edges(before, top, w).to_multiset(), old_edges.to_multiset());
    assert(m2 =~= m0.add(run.to_multiset())) by {
        assert forall|x: (u32, Seq<u8>)| #[trigger] m2.count(x) == m0.add(run.to_multiset()).count(x) by {
            assert(m2.add(mo).count(x) == m0.add(mo.add(run.to_multiset())).count(x));
        }
    }
}

/// The targets read from the leaf of `e`, which has no tail, are in order, and `ids`, as wide as
/// they are or wider, holds them.
proof fn lemma_swell_held<M: Memory>(store: &Store<M>, e: Entry, w: int, read: Seq<u8>, ids: Ids)
    requires
        leaf_ok(store, e, w),
        e.tail == 0,
        read == bytes_of(store.owned(), e.leaf as nat, e.ids.off(e.sorted as int) as nat),
        e.ids is Long ==> ids is Long,
    ensures
        ids.holds_all(e.ids.all(read)),
        e.ids.all(read).len() == e.sorted,
        sorted(leaf_edges(store, e, w)),
{
    e.ids.lemma_held(read);
    lemma_run_bytes(store.owned(), e.leaf as int, e.sorted as int, e.ids);
    lemma_leaf_word(store, e, w);
    let es = leaf_edges(store, e, w);
    assert forall|a: int, b: int| 0 <= a <= b < es.len() implies #[trigger] es[a].0 <= #[trigger] es[b].0 by {
        assert(nth_of(store, e.leaf as int, a, e.ids) <= nth_of(store, e.leaf as int, b, e.ids));
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Path {
    /// The greatest target that belongs in the path's leaf, where `target` does: the one before
    /// the next leaf's fence, or any for the hub's last leaf.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(width): Ghost<int>, Ghost(target): Ghost<u32>
        requires
            store.wf(),
            hub_ok(store, top, count, width),
            path_ok(store, top, self),
            leaf_for(hub_fences(store, top), target, path_pos(store, top, self)),
        ensures
            target <= r,
            forall|j: int| path_pos(store, top, self) < j < hub_fences(store, top).len()
                ==> #[trigger] hub_fences(store, top)[j] > r,
    ))]
    fn reach<M: Memory>(self, store: &Store<M>) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pos = path_pos(store, top, self);
            let ghost r = path_r(store, top, self);
            let ghost ts = tables(store, top);
            let ghost u = path_u(self);
            lemma_tables(store, top, count, width);
            lemma_path(store, top, count, width, self);
            lemma_directory(store, top, count, width, r);
            if r + 1 < ts.len() {
                lemma_directory(store, top, count, width, r + 1);
            }
            assert(fenced(hub_fences(store, top), hub_targets(store, top, width)));
        }
        let next = if self.leaf + 1 < self.leaves {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(hub_leaves(store, top)[flat_at(ts, r) + (self.leaf + 1)] == entry_in(store, self.directory as int, self.leaf + 1));
            }
            Entry::read(store, self.directory, self.leaf + 1).fence
        } else {
            let Some((page, i, listed)) = self.root else {
                return u32::MAX;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_root(store, top, count, width, u);
            }
            if i + 1 < listed {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_fence(store, page as int, i + 1);
                }
                Entry::read(store, page, i + 1).fence
            } else {
                let Some((upper, i, roots)) = self.upper else {
                    return u32::MAX;
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_upper(store, top, count, width);
                }
                if i + 1 >= roots {
                    return u32::MAX;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_root(store, top, count, width, u + 1);
                    lemma_fence(store, upper as int, i + 1);
                }
                Entry::read(store, upper, i + 1).fence
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(next == hub_fences(store, top)[pos + 1]);
            assert forall|j: int| pos < j < hub_fences(store, top).len() implies #[trigger] hub_fences(store, top)[j] > next - 1 by {
                assert(hub_fences(store, top)[pos + 1] <= hub_fences(store, top)[j]);
            }
        }
        next - 1
    }
}

/// How many of the first `end` edges of a run to `targets` the leaf of `entry` has room for, with
/// values of `width` bytes, and how wide its targets are then.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
        1 <= end <= targets@.len(),
        ascending(targets@, 0, targets@.len() as int),
        entry.sorted + entry.tail <= leaf_cap_of(width as int, entry.ids),
    ensures
        r.0 <= end,
        r.0 > 0 ==> {
            &&& entry.sorted + entry.tail + r.0 <= leaf_cap_of(width as int, r.1)
            &&& r.1.holds_all(targets@.take(r.0 as int))
            &&& entry.ids is Long ==> r.1 is Long
        },
))]
fn joining(targets: Targets<'_>, end: usize, entry: &Entry, width: usize) -> (usize, Ids) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width as int, 0, Ids::Short);
        lemma_leaf(width as int, 0, Ids::Long);
        lemma_leaf(width as int, 0, entry.ids);
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(BODY as int, 2 + width as int, 4 + width as int);
    }
    let len = index(entry.len());
    let wide = entry.holding(targets.key(0));
    let room = index(leaf_cap(wide, width)).saturating_sub(len);
    let most = if end < room { end } else { room };
    if most == 0 {
        return (0, wide);
    }
    let last = targets.key(most - 1);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost upto = most - 1;
    }
    let ids = entry.holding(last);
    let room = index(leaf_cap(ids, width)).saturating_sub(len);
    let most = if most < room { most } else { room };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < most implies ids.holds(#[trigger] targets@.take(most as int)[k]) by {
            assert(key_of(targets@, k) <= key_of(targets@, upto));
        }
    }
    (most, ids)
}

/// `n`, at most a leaf of edges, as an entry and a head count them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        n <= 2016,
    ensures
        r == n,
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no specification of `u32::try_from(usize)`; a leaf holds at most 2016 edges"
)]
const fn count_of_run(n: usize) -> u32 {
    n as u32
}

/// Writes the edges of `run` in order into the leaf of `at`'s path, whose entry is `at`'s, with
/// its own: the leaf's targets are `ids` wide then.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, run.spec_width()),
        path_ok(old(store), top, at.0),
        at.1 == entry_in(old(store), at.0.directory as int, at.0.leaf as int),
        run.targets().len() > 0,
        run.view().len() == run.spec_width() * run.targets().len(),
        sorted(pairs(run.targets(), run.view(), run.spec_width())),
        leaf_for(hub_fences(old(store), top), run.targets()[0], path_pos(old(store), top, at.0)),
        forall|j: int| path_pos(old(store), top, at.0) < j < hub_fences(old(store), top).len()
            ==> #[trigger] hub_fences(old(store), top)[j] >= run.targets().last(),
        at.1.sorted + at.1.tail + run.targets().len() <= leaf_cap_of(run.spec_width(), ids),
        ids.holds_all(run.targets()),
        at.1.ids is Long ==> ids is Long,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count + run.targets().len(), run.spec_width()),
        hub_edges(final(store), top, run.spec_width()).to_multiset() == hub_edges(old(store), top, run.spec_width()).to_multiset()
            .add(pairs(run.targets(), run.view(), run.spec_width()).to_multiset()),
        hub_frame(final(store), old(store), top),
        hub_pages(final(store), top) == hub_pages(old(store), top),
))]
fn swell_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    at: (Path, Entry),
    run: merge::Leaf<'_>,
    ids: Ids,
) {
    let (path, mut entry) = at;
    let (first, width, more) = (run.key(0), run.width(), run.len());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost es = pairs(run.targets(), run.view(), w);
        let ghost hub = (top, count, w);
        lemma_path(store, top, count, w, path);
        assert(leaf_ok(store, entry, w));
        lemma_leaf(w, 0, ids);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count), Ghost(path));
    merge_tail(
        store,
        scratch,
        (path.directory, path.leaf),
        &mut entry,
        width,
    );
    let held = index(entry.sorted);
    let total = held + more;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost e0 = entry;
        let ghost arrays = leaf_arrays(entry.leaf, w, entry.ids);
        lemma_path(store, top, count, w, path);
        assert(leaf_ok(store, entry, w));
        lemma_leaf(w, held as int, entry.ids);
        lemma_leaf(w, total as int, ids);
        entry.ids.lemma_off(held as int);
        ids.lemma_off(total as int);
        assert(held * width == w * held && total * width == w * total) by (nonlinear_arith) requires w == width;
    }
    let (one_targets, one_values) = scratch.one.split_at_mut(4096);
    let (two_targets, two_values) = scratch.two.split_at_mut(4096);
    let (Some(targets), Some(values), Some(out_targets), Some(out_values)) = (
        one_targets.get_mut(..entry.ids.span(held)),
        one_values.get_mut(..held * width),
        two_targets.get_mut(..ids.span(total)),
        two_values.get_mut(..total * width),
    ) else {
        return;
    };
    store.read(entry.leaf, targets);
    if width > 0 {
        store.read(values_of(entry.run(), width), values);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if w == 0 {
            assert(w * held == 0) by (nonlinear_arith) requires w == 0;
            assert(values@ =~= bytes_of(store.owned(), arrays.1 as nat, 0));
        }
        lemma_pairs_read(store, arrays, held as int, w, entry.ids);
        lemma_swell_held(store, entry, w, targets@, ids);
    }
    let own = merge::Leaf::new(Targets::new(targets, entry.ids), values, width);
    merge::blend(own, run, ids, out_targets, out_values);
    put_merged(
        store,
        ((entry.leaf, ids), width),
        (0, total),
        (out_targets, out_values),
    );
    entry.sorted += count_of_run(more);
    entry.ids = ids;
    if path.leaf == 0 && first < entry.fence {
        entry.fence = first;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
        lemma_entry_in_fits(&before, path.directory as int, path.leaf as int);
        assert(entry == swollen(e0, more as int, first, path.leaf == 0, ids));
        assert(es[0].0 == first && es.last().0 == run.targets().last());
    }
    entry.write(store, path.directory, path.leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_swollen(store, mid.owned(), &before, hub, path, es, (out_targets@, out_values@), ids);
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Merges the first edges of `run`, sorted, into the hub's leaf the first belongs in, as many
    /// as belong there and fit, and returns how many: none, with nothing changed, when they are
    /// fewer than [`MANY`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            sits(old(store), node, old(self).place_of()),
            old(self).place_of() matches Place::Record { .. } ==> old(store).record_bytes(node).len() == NODE_RECORD,
            old(self).head_of().fits(old(self).place_of().slot_of()),
            hub_held(old(store), old(self).head_of(), width as int),
            forall|x: nat| #[trigger] hub_set(old(store), old(self).head_of()).contains(x)
                ==> !in_place(old(self).place_of(), x as int),
            run.1@.len() == width * run.0@.len(),
            sorted(pairs(run.0@, run.1@, width as int)),
        ensures
            r <= run.0@.len(),
            r == 0 ==> *final(store) == *old(store) && *final(self) == *old(self),
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(store).spare() == old(store).spare(),
            final(scratch).ready(),
            r > 0 ==> {
                &&& hub_held(final(store), final(self).head_of(), width as int)
                &&& hub_set(final(store), final(self).head_of()) == hub_set(old(store), old(self).head_of())
                &&& changed(final(store), old(store), node, *final(self), hub_set(old(store), old(self).head_of()))
                &&& hub_edges_of(final(store), final(self).head_of(), width as int).to_multiset()
                    == hub_edges_of(old(store), old(self).head_of(), width as int).to_multiset()
                        .add(pairs(run.0@, run.1@, width as int).take(r as int).to_multiset())
            },
    ))]
    pub(in crate::bucket) fn swell_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        run: (Targets<'_>, &[u8]),
        width: usize,
    ) -> usize {
        let Tier::Hub {
            count,
            directory: top,
        } = self.head.tier
        else {
            return 0;
        };
        let len = run.0.len();
        #[cfg(verus_keep_ghost)]
        let _len = run.1.len();
        if len < MANY {
            return 0;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost w = width as int;
            let ghost es = pairs(run.0@, run.1@, w);
            assert forall|a: int, b: int| 0 <= a <= b < len implies #[trigger] key_of(run.0@, a) <= #[trigger] key_of(run.0@, b) by {
                assert(es[a].0 <= es[b].0);
            }
        }
        let first = run.0.key(0);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count as int), Ghost(w));
        let path = Path::to(store, top, first);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_path(store, top as int, count as int, w, path);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(top as int),
            Ghost(count as int),
            Ghost(w),
            Ghost(first)
        );
        let reach = path.reach(store);
        let entry = Entry::read(store, path.directory, path.leaf);
        let end = merge::gallop_from(run.0, (0, len), reach, 1);
        #[cfg(verus_keep_ghost)]
        proof! {
            if end == 0 {
                assert(key_of(run.0@, 0) > reach);
            }
            assert(leaf_ok(store, entry, w));
        }
        let (k, ids) = joining(run.0, end, &entry, width);
        if k < MANY {
            return 0;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_leaf(w, 0, ids);
        }
        let Some(grown) = count.checked_add(count_of_run(k)) else {
            return 0;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_pairs_window(run.0@, run.1@, w, len as int, 0, k as int);
            assert(k * width == w * k && w * k <= w * len) by (nonlinear_arith)
                requires k <= len, w == width, w >= 0;
            assert(es.subrange(0, k as int) =~= es.take(k as int));
            assert(run.0@.subrange(0, k as int) =~= run.0@.take(k as int));
            assert(key_of(run.0@, k - 1) <= reach);
        }
        let part = merge::Leaf::new(run.0.part(0, k), le::slice(run.1, 0, k * width), width);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top as int), Ghost(count as int));
        swell_leaf(store, scratch, (path, entry), part, ids);
        self.head.tier = Tier::Hub {
            count: grown,
            directory: top,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
            let ghost slot = self.place.slot_of();
            crate::bucket::lemma_fitted(was, slot);
            crate::bucket::head::lemma_least(was);
            was.lemma_hub(slot);
            self.head.lemma_hub(slot);
            Bucket::lemma_of(self.place, was);
            self.lemma_hub_edited(&mid, old(store), node, Bucket::of(self.place, was));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            let region = hub_set(old(store), was);
            assert(hub_set(&mid, self.head) == region);
            lemma_saved_apart(store, &mid, node, *self, region);
            lemma_hub_apart(store, &mid, (top as int, grown as int, w));
            lemma_changed(store, &mid, old(store), node, *self, region);
        }
        k
    }
}
