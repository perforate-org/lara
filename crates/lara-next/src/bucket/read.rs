//! Reading a bucket's edges.
//!
//! # Proof
//!
//! Checked by Verus (`just verus-next`): a [`Cursor`] hands out a right bucket's edges chunk by
//! chunk, in storage order, until it has handed out exactly the bucket's edges; [`visit`]
//! and [`visit_values`] call `f` with each, and [`neighbors`] appends each target in storage
//! order. [`sorted_neighbors`] appends the same targets, as a multiset, in ascending order: each
//! chunk's sorted part ascends, a hub leaf's tail is sorted and merged into it run by run, and
//! every target of a chunk lies between the fences of its leaf and the next, so the chunks
//! follow one another in order.

#[cfg(verus_keep_ghost)]
use super::ENTRY;
#[cfg(verus_keep_ghost)]
use super::array::{arrays_of, lemma_arrays};
#[cfg(verus_keep_ghost)]
use super::hub::lemma_tail_named;
use super::hub::{self, Entry};
#[cfg(verus_keep_ghost)]
use super::hub::{
    directory_of, directory_ok, entry_in, entry_of, entry_spec, flat_at, hub_edges_of, hub_fences,
    hub_held, hub_leaves, hub_ok, hub_targets, leaf_arrays, leaf_edges, leaf_ok, lemma_directory,
    lemma_flat_prefix, lemma_flat_push, lemma_leaf, lemma_leaf_arrays, lemma_leaf_word, lemma_root,
    lemma_tables, lemma_upper, level_of, root_base, roots, tables, count_of,
};
use super::merge;
#[cfg(verus_keep_ghost)]
use super::merge::indices;
#[cfg(verus_keep_ghost)]
use super::model::{bucket_edges, bucket_ok};
#[cfg(verus_keep_ghost)]
use super::run::run_edges;
#[cfg(verus_keep_ghost)]
use super::search::word_of;
#[cfg(verus_keep_ghost)]
use super::sorted;
use super::{Bucket, DIRECTORY_HEADER, TAIL_ROOM, Tier, array, index};
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
#[cfg(verus_keep_ghost)]
use crate::neighbors;
use crate::neighbors::Neighbors;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u32_of, window};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, bytes_of};
use alloc::vec::Vec;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) mod first;

/// Where a chunk's targets start in the read buffer, after a directory's entries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::bucket) const TARGETS: usize = 4096;

/// Where a chunk's values start in the read buffer, after its targets.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::bucket) const VALUES: usize = 8192;

/// Bytes of the read buffer: a directory's entries, then a chunk's targets and values, a page
/// each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const BUFFER: usize = 12288;

/// Whether a read wants the edges' values too, and of what width.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
enum Values {
    /// Only the targets.
    Skip,
    /// The values too, of this many bytes each.
    Read(usize),
}

/// A run of edges a [`Cursor`] has put into the read buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
struct Chunk {
    /// How many edges.
    len: usize,
    /// How many of them, from the first, ascend: all but a hub leaf's tail.
    sorted: usize,
}

/// Where a read of a bucket's edges has got to.
///
/// An inline bucket or an array is one chunk; a hub is one chunk per leaf, directory by
/// directory, and the read buffer holds the entries of the directory it is in.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
struct Cursor {
    bucket: Bucket,
    /// The next leaf of the directory, or for an inline bucket or an array, 1 once read.
    leaf: u32,
    /// How many leaves the directory lists.
    leaves: u32,
    /// The directory.
    directory: u64,
    /// The root listing the directory, for a hub with roots.
    page: u64,
    /// The directory's index in its root.
    root: u32,
    /// How many directories the root lists (1 without roots).
    roots: u32,
    /// The root's index among the hub's.
    upper: u32,
    /// How many roots the hub has (1 without roots).
    uppers: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Target `k` of a chunk in the read buffer `buf`.
spec fn target_at(buf: Seq<u8>, k: int) -> u32 {
    u32_of(buf.subrange(TARGETS + 4 * k, TARGETS + 4 * k + 4))
}

/// The first `n` targets of the chunk in the read buffer `buf` ascend.
spec fn ascends(buf: Seq<u8>, n: int) -> bool {
    forall|a: int, b: int| 0 <= a <= b < n ==> #[trigger] target_at(buf, a) <= #[trigger] target_at(buf, b)
}

/// The `n` targets of the chunk in the read buffer `buf` lie between `low` and `high`.
spec fn between(buf: Seq<u8>, n: int, low: int, high: int) -> bool {
    forall|k: int| 0 <= k < n ==> low <= #[trigger] target_at(buf, k) <= high
}

/// The `n` targets of the chunk in the read buffer `buf`.
spec fn chunk_targets(buf: Seq<u8>, n: int) -> Seq<u32> {
    Seq::new(n as nat, |k: int| target_at(buf, k))
}

/// The value, of `width` bytes, of edge `k` of a chunk in the read buffer `buf`.
spec fn value_at(buf: Seq<u8>, k: int, width: int) -> Seq<u8> {
    buf.subrange(VALUES + width * k, VALUES + width * k + width)
}

/// The read buffer `buf` holds `value` as the value of edge `k` of its chunk, if values are
/// wanted.
spec fn value_read(buf: Seq<u8>, k: int, values: Values, value: Seq<u8>) -> bool {
    match values {
        Values::Read(w) => value_at(buf, k, w as int) == value,
        Values::Skip => true,
    }
}

/// The read buffer `buf` holds `part`'s targets, and its values when they are wanted.
spec fn holds_part(buf: Seq<u8>, part: Seq<(u32, Seq<u8>)>, values: Values) -> bool {
    forall|k: int| 0 <= k < part.len() ==> {
        &&& #[trigger] target_at(buf, k) == part[k].0
        &&& value_read(buf, k, values, part[k].1)
    }
}

/// The edges of each of the hub's leaves, in order.
spec fn leaf_runs<M>(store: &Store<M>, top: int, width: int) -> Seq<Seq<(u32, Seq<u8>)>> {
    hub_leaves(store, top).map_values(|e: Entry| leaf_edges(store, e, width))
}

/// `nodes` ascend.
pub open spec fn ordered(nodes: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < nodes.len() ==> #[trigger] nodes[a] <= #[trigger] nodes[b]
}

/// The targets of `edges`.
pub open spec fn targets(edges: Seq<(u32, Seq<u8>)>) -> Seq<u32> {
    edges.map_values(|e: (u32, Seq<u8>)| e.0)
}

/// The numbers of `nodes`.
pub open spec fn numbers(nodes: Seq<NodeId>) -> Seq<u32> {
    nodes.map_values(|n: NodeId| n.number())
}

impl Values {
    /// Bytes of each value wanted: none when values are not.
    spec fn size(self) -> int {
        match self {
            Values::Read(w) => w as int,
            Values::Skip => 0,
        }
    }

    /// The values wanted, if any, are of `width` bytes.
    spec fn wide(self, width: int) -> bool {
        self matches Values::Read(w) ==> w == width
    }
}

impl Cursor {
    /// The hub's top, for a hub.
    spec fn top(self) -> int {
        match self.bucket.head_of().tier {
            Tier::Hub { directory, .. } => directory as int,
            _ => 0,
        }
    }

    /// For a hub, the index of the cursor's directory among the hub's.
    spec fn at<M>(self, store: &Store<M>) -> int {
        root_base(store, self.top(), self.upper as int) + self.root
    }

    /// For a hub, how many of its leaves the cursor has read.
    spec fn pos<M>(self, store: &Store<M>) -> int {
        flat_at(tables(store, self.top()), self.at(store)) + self.leaf
    }

    /// The cursor reads a right bucket of node `node`, with values of `width`, and the read
    /// buffer `buf` holds what it needs: a hub's directory's entries.
    spec fn wf<M>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>) -> bool {
        &&& store.wf()
        &&& bucket_ok(store, node, self.bucket, width)
        &&& buf.len() == BUFFER
        &&& match self.bucket.head_of().tier {
            Tier::Hub { .. } => {
                let ts = tables(store, self.top());
                &&& self.root < self.roots
                &&& self.upper < self.uppers
                &&& if level_of(word_of(store, self.top())) == 0 {
                    self.roots == 1 && self.uppers == 1
                } else {
                    &&& self.uppers == roots(store, self.top()).len()
                    &&& self.page == roots(store, self.top())[self.upper as int]
                    &&& self.roots == count_of(word_of(store, self.page as int))
                }
                &&& 0 <= self.at(store) < ts.len()
                &&& self.directory == directory_of(store, self.top(), self.at(store))
                &&& self.leaves == ts[self.at(store)].len()
                &&& self.leaf <= self.leaves
                &&& buf.subrange(0, ENTRY * self.leaves) == bytes_of(store.owned(),
                    (self.directory + DIRECTORY_HEADER) as nat, (ENTRY * self.leaves) as nat)
            }
            _ => self.leaf <= 1,
        }
    }

    /// The edges the cursor has handed out.
    spec fn done<M>(self, store: &Store<M>, width: Width) -> Seq<(u32, Seq<u8>)> {
        match self.bucket.head_of().tier {
            Tier::Hub { .. } => leaf_runs(store, self.top(), width.size() as int).take(self.pos(store)).flatten(),
            _ => if self.leaf == 0 { Seq::empty() } else { bucket_edges(store, self.bucket, width) },
        }
    }

    /// No target the cursor has yet to hand out is below this, nor any it has handed out
    /// above it: the fence of a hub's next leaf.
    spec fn floor<M>(self, store: &Store<M>) -> int {
        match self.bucket.head_of().tier {
            Tier::Hub { .. } => {
                let fences = hub_fences(store, self.top());
                if self.pos(store) < fences.len() { fences[self.pos(store)] as int } else { u32::MAX as int }
            },
            _ => if self.leaf == 0 { 0 } else { u32::MAX as int },
        }
    }

    /// How many chunks are left at most.
    spec fn left<M>(self, store: &Store<M>) -> int {
        match self.bucket.head_of().tier {
            Tier::Hub { .. } => hub_leaves(store, self.top()).len() - self.pos(store),
            _ => 1 - self.leaf,
        }
    }
}

impl Cursor {
    /// The edges a hub's head counts.
    spec fn hub_count(self) -> int {
        match self.bucket.head_of().tier {
            Tier::Hub { count, .. } => count as int,
            _ => 0,
        }
    }

    /// A cursor through a hub reads a right hub: its directory is the hub's and lists the
    /// hub's leaves from where the cursor's directory starts, and those before the cursor and
    /// after it are the hub's too.
    proof fn lemma_hub<M>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
        ensures
            hub_ok(store, self.top(), self.hub_count(), width.size() as int),
            ({
                let ts = tables(store, self.top());
                let n = self.leaves as int;
                let d = self.directory as int;
                let k = self.at(store);
                &&& 0 <= k < ts.len()
                &&& flat_at(ts, ts.len() as int) == hub_leaves(store, self.top()).len()
                &&& flat_at(ts, k + 1) == flat_at(ts, k) + n
                &&& flat_at(ts, k) + n <= hub_leaves(store, self.top()).len()
                &&& store.owns(d, DIRECTORY_HEADER + ENTRY * n)
                &&& forall|l: int| 0 <= l < n ==> #[trigger] hub_leaves(store, self.top())[flat_at(ts, k) + l]
                    == entry_in(store, d, l)
            }),
            self.left(store) >= 0,
    {
        assert(hub_held(store, self.bucket.head_of(), width.size() as int));
        lemma_tables(store, self.top(), self.hub_count(), width.size() as int);
        lemma_directory(store, self.top(), self.hub_count(), width.size() as int, self.at(store));
    }

    /// A cursor past a hub's last directory's last leaf has handed out the hub's edges.
    proof fn lemma_hub_done<M>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            self.leaf == self.leaves,
            self.root + 1 >= self.roots,
            self.upper + 1 >= self.uppers,
        ensures
            self.done(store, width) == bucket_edges(store, self.bucket, width),
    {
        self.lemma_hub(store, node, width, buf);
        let (top, w) = (self.top(), width.size() as int);
        lemma_tables(store, top, self.hub_count(), w);
        if level_of(word_of(store, top)) >= 1 {
            lemma_root(store, top, self.hub_count(), w, self.upper as int);
        }
        assert(self.at(store) == tables(store, top).len() - 1);
        let runs = leaf_runs(store, self.top(), w);
        assert(runs.take(runs.len() as int) =~= runs);
        assert(runs =~= hub_leaves(store, self.top()).map_values(|e: Entry| leaf_edges(store, e, w)));
    }

    /// A cursor has handed out no more edges than its bucket holds.
    proof fn lemma_done_bounded<M>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
        ensures
            self.done(store, width).len() <= bucket_edges(store, self.bucket, width).len(),
    {
        if self.bucket.head_of().tier is Hub {
            self.lemma_hub(store, node, width, buf);
            let w = width.size() as int;
            let runs = leaf_runs(store, self.top(), w);
            assert(runs =~= hub_leaves(store, self.top()).map_values(|e: Entry| leaf_edges(store, e, w)));
            lemma_flat_prefix(runs, self.pos(store));
        }
    }

    /// The entry a cursor through a hub reads next from the buffer is the hub's leaf at its
    /// position, a right one.
    proof fn lemma_entry<M>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            self.leaf < self.leaves,
        ensures
            0 <= self.pos(store) < hub_leaves(store, self.top()).len(),
            ENTRY * self.leaf + ENTRY <= ENTRY * self.leaves <= TARGETS,
            entry_of(window(buf, ENTRY * self.leaf, ENTRY as int)) == hub_leaves(store, self.top())[self.pos(store)],
            leaf_ok(store, hub_leaves(store, self.top())[self.pos(store)], width.size() as int),
    {
        self.lemma_hub(store, node, width, buf);
        let ts = tables(store, self.top());
        let d = self.directory as int;
        let l = self.leaf as int;
        lemma_directory(store, self.top(), self.hub_count(), width.size() as int, self.at(store));
        assert(directory_ok(store, d));
        assert(ENTRY * l + ENTRY <= ENTRY * self.leaves <= TARGETS);
        assert(window(buf, ENTRY * l, ENTRY as int)
            =~= bytes_of(store.owned(), entry_spec(d, l) as nat, ENTRY as nat)) by {
            assert(window(buf, ENTRY * l, ENTRY as int)
                =~= buf.subrange(0, ENTRY * self.leaves).subrange(ENTRY * l, ENTRY * l + ENTRY));
        }
        assert(hub_leaves(store, self.top())[flat_at(ts, self.at(store)) + l] == entry_in(store, d, l));
    }

    /// A cursor through a hub past its directory's last leaf but not the hub's has a next
    /// directory: the next entry of its root, or the first of the next root.
    proof fn lemma_next_directory<M>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            self.leaf == self.leaves,
            self.root + 1 < self.roots || self.upper + 1 < self.uppers,
        ensures
            level_of(word_of(store, self.top())) >= 1,
            self.root + 1 < self.roots ==> store.owns(entry_spec(self.page as int, self.root + 1), ENTRY as int)
                && entry_spec(self.page as int, self.root + 1) + ENTRY <= u64::MAX,
            self.root + 1 >= self.roots ==> {
                &&& level_of(word_of(store, self.top())) == 2
                &&& store.owns(entry_spec(self.top(), self.upper + 1), ENTRY as int)
                &&& entry_spec(self.top(), self.upper + 1) + ENTRY <= u64::MAX
                &&& entry_in(store, self.top(), self.upper + 1).leaf == roots(store, self.top())[self.upper + 1]
                &&& store.owns(roots(store, self.top())[self.upper + 1], 4)
            },
    {
        self.lemma_hub(store, node, width, buf);
        let (top, count, w) = (self.top(), self.hub_count(), width.size() as int);
        lemma_tables(store, top, count, w);
        lemma_root(store, top, count, w, self.upper as int);
        if self.root + 1 >= self.roots {
            lemma_upper(store, top, count, w);
            lemma_root(store, top, count, w, self.upper + 1);
            assert forall|a: nat| roots(store, top)[self.upper + 1] <= a < roots(store, top)[self.upper + 1] + 4
                implies #[trigger] store.owned().dom().contains(a) by {}
        }
    }

    /// A cursor moved on to the next directory's root and index (from `prev`, past its
    /// directory's last leaf) stands at the next directory, which its root lists.
    proof fn lemma_moved<M>(prev: Self, next: Self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            prev.wf(store, node, width, buf),
            prev.bucket.head_of().tier is Hub,
            prev.leaf == prev.leaves,
            prev.root + 1 < prev.roots || prev.upper + 1 < prev.uppers,
            next.bucket == prev.bucket,
            if prev.root + 1 < prev.roots {
                next.page == prev.page && next.root == prev.root + 1 && next.roots == prev.roots
                    && next.upper == prev.upper && next.uppers == prev.uppers
            } else {
                &&& next.upper == prev.upper + 1
                &&& next.uppers == prev.uppers
                &&& next.page == entry_in(store, prev.top(), prev.upper + 1).leaf
                &&& next.roots == count_of(word_of(store, next.page as int))
                &&& next.root == 0
            },
        ensures
            next.at(store) == prev.at(store) + 1,
            next.root < next.roots,
            next.upper < next.uppers,
            next.uppers == roots(store, next.top()).len(),
            next.page == roots(store, next.top())[next.upper as int],
            next.roots == count_of(word_of(store, next.page as int)),
            level_of(word_of(store, next.top())) >= 1,
            0 <= next.at(store) < tables(store, next.top()).len(),
            store.owns(entry_spec(next.page as int, next.root as int), ENTRY as int),
            entry_spec(next.page as int, next.root as int) + ENTRY <= u64::MAX,
            entry_in(store, next.page as int, next.root as int).leaf == directory_of(store, next.top(), next.at(store)),
    {
        prev.lemma_next_directory(store, node, width, buf);
        prev.lemma_hub(store, node, width, buf);
        let (top, count, w) = (prev.top(), prev.hub_count(), width.size() as int);
        lemma_tables(store, top, count, w);
        lemma_root(store, top, count, w, prev.upper as int);
        lemma_root(store, top, count, w, next.upper as int);
        if prev.root + 1 >= prev.roots {
            lemma_upper(store, top, count, w);
        }
    }
}

/// The edges after `done`, a chunk of `len` in `buf`, extend it to `after`.
spec fn extended(buf: Seq<u8>, done: Seq<(u32, Seq<u8>)>, after: Seq<(u32, Seq<u8>)>, len: int, values: Values) -> bool {
    &&& after.len() == done.len() + len
    &&& after.take(done.len() as int) == done
    &&& holds_part(buf, after.skip(done.len() as int), values)
}

/// The targets of `done` and then of a chunk of `len` read from `buf` are the targets of the
/// edges it extends `done` to.
proof fn lemma_extended(buf: Seq<u8>, done: Seq<(u32, Seq<u8>)>, after: Seq<(u32, Seq<u8>)>, len: int, values: Values)
    requires
        0 <= len,
        extended(buf, done, after, len, values),
    ensures
        targets(after) == targets(done) + chunk_targets(buf, len),
{
    let part = after.skip(done.len() as int);
    assert forall|k: int| 0 <= k < len implies #[trigger] target_at(buf, k) == after[done.len() + k].0 by {
        assert(part[k] == after[done.len() + k]);
    }
    assert forall|k: int| 0 <= k < done.len() implies #[trigger] after[k] == done[k] by {
        assert(after.take(done.len() as int)[k] == after[k]);
    }
    assert(targets(after) =~= targets(done) + chunk_targets(buf, len));
}

/// Appending a sorted `chunk`, between `bounds`, to `seqs.0`, whose part from `kept.0` on
/// ascends and is at most the lower bound, gives `seqs.1`: it keeps the part before `kept.0`,
/// and its part from there ascends, is at most the upper bound and gains the chunk's targets.
proof fn lemma_sorted_step(seqs: (Seq<u32>, Seq<u32>), kept: (int, Seq<u32>), bounds: (int, int), chunk: Seq<u32>)
    requires
        0 <= kept.0 <= seqs.0.len(),
        seqs.0.take(kept.0) == kept.1,
        seqs.1.len() == seqs.0.len() + chunk.len(),
        seqs.1.take(seqs.0.len() as int) == seqs.0,
        ordered(seqs.0.skip(kept.0)),
        forall|i: int| 0 <= i < seqs.0.len() - kept.0 ==> #[trigger] seqs.0.skip(kept.0)[i] <= bounds.0,
        ordered(seqs.1.skip(seqs.0.len() as int)),
        seqs.1.skip(seqs.0.len() as int).to_multiset() == chunk.to_multiset(),
        bounds.0 <= bounds.1,
        forall|k: int| 0 <= k < chunk.len() ==> bounds.0 <= #[trigger] chunk[k] <= bounds.1,
    ensures
        seqs.1.take(kept.0) == kept.1,
        ordered(seqs.1.skip(kept.0)),
        forall|i: int| 0 <= i < seqs.1.len() - kept.0 ==> #[trigger] seqs.1.skip(kept.0)[i] <= bounds.1,
        seqs.1.skip(kept.0).to_multiset() == seqs.0.skip(kept.0).to_multiset().add(chunk.to_multiset()),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    let (prev, now) = (seqs.0, seqs.1);
    let base = kept.0;
    let (floor, high) = (bounds.0, bounds.1);
    let before = prev.skip(base);
    let all = now.skip(base);
    let part = now.skip(prev.len() as int);
    assert forall|i: int| 0 <= i < base implies #[trigger] now[i] == kept.1[i] by {
        assert(now.take(prev.len() as int)[i] == prev[i]);
        assert(prev.take(base)[i] == prev[i]);
    }
    assert(now.take(base) =~= kept.1);
    assert forall|i: int| 0 <= i < before.len() implies #[trigger] all[i] == before[i] by {
        assert(now.take(prev.len() as int)[base + i] == prev[base + i]);
    }
    assert(all =~= before + part);
    assert forall|j: int| 0 <= j < part.len() implies floor <= #[trigger] part[j] <= high by {
        assert(part.to_multiset().count(part[j]) > 0);
        assert(chunk.contains(part[j]));
        let k = choose|k: int| 0 <= k < chunk.len() && #[trigger] chunk[k] == part[j];
    }
    assert forall|a: int, b: int| 0 <= a <= b < all.len() implies #[trigger] all[a] <= #[trigger] all[b] by {
        if b < before.len() {
            assert(before[a] <= before[b]);
        } else if a >= before.len() {
            assert(part[a - before.len()] <= part[b - before.len()]);
        } else {
            assert(before[a] <= floor);
            assert(floor <= part[b - before.len()]);
        }
    }
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] <= high by {
        if i >= before.len() {
            assert(part[i - before.len()] <= high);
        } else {
            assert(before[i] <= floor);
        }
    }
}

/// A chunk that holds all of a sorted run of edges extends none to them, and ascends.
proof fn lemma_whole_chunk(buf: Seq<u8>, edges: Seq<(u32, Seq<u8>)>, values: Values)
    requires
        sorted(edges),
        holds_part(buf, edges, values),
    ensures
        extended(buf, Seq::empty(), edges, edges.len() as int, values),
        ascends(buf, edges.len() as int),
        between(buf, edges.len() as int, 0, u32::MAX as int),
{
    assert(edges.skip(0) =~= edges);
    assert(edges.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
    lemma_sorted_chunk(buf, edges);
}

/// A chunk that holds a sorted run of edges ascends throughout.
proof fn lemma_sorted_chunk(buf: Seq<u8>, edges: Seq<(u32, Seq<u8>)>)
    requires
        sorted(edges),
        forall|k: int| 0 <= k < edges.len() ==> #[trigger] target_at(buf, k) == edges[k].0,
    ensures
        ascends(buf, edges.len() as int),
        between(buf, edges.len() as int, 0, u32::MAX as int),
{
    assert forall|a: int, b: int| 0 <= a <= b < edges.len() implies #[trigger] target_at(buf, a) <= #[trigger] target_at(buf, b) by {
        assert(target_at(buf, a) == edges[a].0);
        assert(target_at(buf, b) == edges[b].0);
    }
}

/// The targets of a hub's leaf `pos` in the read buffer `buf` ascend in its sorted part and
/// lie between its fence and the next leaf's.
proof fn lemma_leaf_order<M>(store: &Store<M>, hub: (int, int, int), pos: int, buf: Seq<u8>)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        0 <= pos < hub_leaves(store, hub.0).len(),
        forall|k: int| 0 <= k < leaf_edges(store, hub_leaves(store, hub.0)[pos], hub.2).len()
            ==> #[trigger] target_at(buf, k) == leaf_edges(store, hub_leaves(store, hub.0)[pos], hub.2)[k].0,
    ensures
        ({
            let e = hub_leaves(store, hub.0)[pos];
            let fences = hub_fences(store, hub.0);
            let high = if pos + 1 < fences.len() { fences[pos + 1] as int } else { u32::MAX as int };
            &&& ascends(buf, e.sorted as int)
            &&& fences[pos] <= high
            &&& between(buf, e.sorted + e.tail, fences[pos] as int, high)
        }),
{
    let (top, w) = (hub.0, hub.2);
    let e = hub_leaves(store, top)[pos];
    let edges = leaf_edges(store, e, w);
    let fences = hub_fences(store, top);
    let leaves = hub_targets(store, top, w);
    assert(leaf_ok(store, e, w));
    lemma_leaf_word(store, e, w);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] target_at(buf, a) <= #[trigger] target_at(buf, b) by {
        assert(target_at(buf, a) == edges[a].0);
        assert(target_at(buf, b) == edges[b].0);
        assert(word_of(store, e.leaf + 4 * a) <= word_of(store, e.leaf + 4 * b));
    }
    assert(leaves[pos] == edges.map_values(|x: (u32, Seq<u8>)| x.0));
    assert forall|k: int| 0 <= k < e.sorted + e.tail implies {
        let high = if pos + 1 < fences.len() { fences[pos + 1] as int } else { u32::MAX as int };
        fences[pos] <= #[trigger] target_at(buf, k) <= high
    } by {
        assert(target_at(buf, k) == edges[k].0);
        assert(leaves[pos][k] == edges[k].0);
        assert(leaves[pos].contains(edges[k].0));
    }
    if pos + 1 < fences.len() {
        assert(fences[pos] <= fences[pos + 1]);
    }
}

/// The first `pos + 1` leaves' edges are the first `pos`'s, then leaf `pos`'s.
proof fn lemma_runs_push<M>(store: &Store<M>, top: int, width: int, pos: int)
    requires
        0 <= pos < hub_leaves(store, top).len(),
    ensures
        leaf_runs(store, top, width).take(pos + 1).flatten()
            == leaf_runs(store, top, width).take(pos).flatten() + leaf_edges(store, hub_leaves(store, top)[pos], width),
{
    lemma_flat_push(leaf_runs(store, top, width), pos);
}

/// The run of `count` edges at `arrays` that a read from `from` put into `buf` is the run's
/// edges: `from` is where its values are, when they are wanted.
proof fn lemma_run_read<M>(store: &Store<M>, buf: Seq<u8>, arrays: (u64, u64), from: u64, count: int, width: int, values: Values)
    requires
        0 <= count,
        values.wide(width),
        values is Read ==> from == arrays.1,
        forall|k: int| 0 <= k < count ==> {
            &&& #[trigger] target_at(buf, k) == word_of(store, arrays.0 + 4 * k)
            &&& value_read(buf, k, values,
                bytes_of(store.owned(), (from + values.size() * k) as nat, values.size() as nat))
        },
    ensures
        holds_part(buf, run_edges(store, arrays, count, width), values),
{
    let edges = run_edges(store, arrays, count, width);
    assert forall|k: int| 0 <= k < edges.len() implies {
        &&& #[trigger] target_at(buf, k) == edges[k].0
        &&& value_read(buf, k, values, edges[k].1)
    } by {
        assert(target_at(buf, k) == word_of(store, arrays.0 + 4 * k));
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cursor {
    /// A cursor at the start of `bucket`'s edges.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            bucket_ok(store, node, bucket, width),
        ensures
            r.wf(store, node, width, final(buffer)@),
            r.bucket == bucket,
            r.done(store, width) == Seq::<(u32, Seq<u8>)>::empty(),
            r.left(store) >= 0,
    ))]
    fn new<M: Memory>(bucket: Bucket, store: &Store<M>, buffer: &mut Vec<u8>) -> Self {
        if buffer.len() != BUFFER {
            buffer.resize(BUFFER, 0);
        }
        let mut cursor = Self {
            bucket,
            leaf: 0,
            leaves: 0,
            directory: 0,
            page: 0,
            root: 0,
            roots: 1,
            upper: 0,
            uppers: 1,
        };
        if let Tier::Hub { directory: top, .. } = bucket.head.tier {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(hub_held(store, bucket.head_of(), width.size() as int));
                bucket.head_of().lemma_count_tier();
                lemma_tables(store, top as int, bucket.head_of().count_spec() as int, width.size() as int);
            }
            let header = hub::header(store, top);
            let (count, level) = (header.0, header.1);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(cursor.top() == top as int);
                assert(level == level_of(word_of(store, top as int)));
            }
            if level == 0 {
                cursor.directory = top;
            } else {
                let page = if level == 1 {
                    top
                } else {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_upper(store, top as int, bucket.head_of().count_spec() as int, width.size() as int);
                    }
                    cursor.uppers = count;
                    Entry::read(store, top, 0).leaf
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_root(store, top as int, bucket.head_of().count_spec() as int, width.size() as int, 0);
                }
                cursor.page = page;
                cursor.roots = hub::header(store, page).0;
                cursor.directory = Entry::read(store, page, 0).leaf;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            cursor.load(store, buffer);
        }
        cursor
    }

    /// Reads the directory's entries into the buffer.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            bucket_ok(store, node, old(self).bucket, width),
            old(self).bucket.head_of().tier is Hub,
            old(buffer)@.len() == BUFFER,
            old(self).root < old(self).roots,
            old(self).upper < old(self).uppers,
            if level_of(word_of(store, old(self).top())) == 0 {
                old(self).roots == 1 && old(self).uppers == 1
            } else {
                &&& old(self).uppers == roots(store, old(self).top()).len()
                &&& old(self).page == roots(store, old(self).top())[old(self).upper as int]
                &&& old(self).roots == count_of(word_of(store, old(self).page as int))
            },
            0 <= old(self).at(store) < tables(store, old(self).top()).len(),
            old(self).directory == directory_of(store, old(self).top(), old(self).at(store)),
        ensures
            final(self).wf(store, node, width, final(buffer)@),
            final(self).leaf == 0,
            final(self).leaves >= 1,
            final(self).bucket == old(self).bucket,
            final(self).page == old(self).page,
            final(self).root == old(self).root,
            final(self).roots == old(self).roots,
            final(self).upper == old(self).upper,
            final(self).uppers == old(self).uppers,
            final(self).directory == old(self).directory,
    ))]
    fn load<M: Memory>(&mut self, store: &Store<M>, buffer: &mut Vec<u8>) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hub_held(store, self.bucket.head_of(), width.size() as int));
            self.bucket.head_of().lemma_count_tier();
            lemma_directory(store, self.top(), self.bucket.head_of().count_spec() as int, width.size() as int, self.at(store));
            assert forall|a: nat| self.directory <= a < self.directory + 4 implies #[trigger] store.owned().dom().contains(a) by {}
        }
        let leaves = hub::header(store, self.directory).0;
        self.leaves = leaves;
        self.leaf = 0;
        let len = index(leaves) * 12;
        if let Some(table) = buffer.as_mut_slice().get_mut(..len) {
            store.read(self.directory + DIRECTORY_HEADER, table);
        }
    }

    /// Whether a hub's cursor stands past its last directory's last leaf.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self.leaf == self.leaves && self.root + 1 >= self.roots && self.upper + 1 >= self.uppers),
    ))]
    const fn past_hub(&self) -> bool {
        self.leaf == self.leaves
            && self.root >= self.roots.saturating_sub(1)
            && self.upper >= self.uppers.saturating_sub(1)
    }

    /// Puts the next chunk of edges into the buffer: their targets, and their values when
    /// `values` wants them. None once every edge has been.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(self).wf(store, node, width, old(buffer)@),
            values.wide(width.size() as int),
        ensures
            final(self).wf(store, node, width, final(buffer)@),
            final(self).bucket == old(self).bucket,
            r is None ==> old(self).done(store, width) == bucket_edges(store, old(self).bucket, width)
                && *final(self) == *old(self) && final(buffer)@ == old(buffer)@,
            r matches Some(c) ==> {
                &&& 0 <= final(self).left(store) < old(self).left(store)
                &&& c.len <= 1024
                &&& values matches Values::Read(w) ==> VALUES + w * c.len <= BUFFER
                &&& extended(final(buffer)@, old(self).done(store, width), final(self).done(store, width), c.len as int, values)
                &&& c.sorted <= c.len
                &&& c.len - c.sorted <= TAIL_ROOM
                &&& ascends(final(buffer)@, c.sorted as int)
                &&& old(self).floor(store) <= final(self).floor(store)
                &&& between(final(buffer)@, c.len as int, old(self).floor(store), final(self).floor(store))
            },
    ))]
    fn next<M: Memory>(
        &mut self,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
        values: Values,
    ) -> Option<Chunk> {
        match self.bucket.head.tier {
            Tier::Inline { count, data } => {
                if self.leaf > 0 {
                    return None;
                }
                self.leaf = 1;
                let n = usize::from(count);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost slot = self.bucket.place_of().slot_of();
                    let ghost w = width.size() as int;
                    self.bucket.head_of().lemma_inline(slot, width);
                    slot.lemma_room(n as int, w);
                    let ghost head = buffer@.subrange(0, TARGETS as int);
                }
                let (targets, rest) = chunk_areas(buffer);
                le::put(targets, 0, le::slice(&data, 0, n * 4));
                if let Values::Read(w) = values {
                    let from = self.bucket.slot().cap_bytes(w);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(n * w <= 20) by (nonlinear_arith)
                            requires n * (4 + w) <= 20, 0 <= w;
                    }
                    le::put(rest, 0, le::slice(&data, from, n * w));
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    let buf = head + targets@ + rest@;
                    let edges = self.bucket.edges_of(width);
                    assert forall|k: int| 0 <= k < n implies {
                        &&& #[trigger] target_at(buf, k) == edges[k].0
                        &&& value_read(buf, k, values, edges[k].1)
                    } by {
                        assert(buf.subrange(TARGETS + 4 * k, TARGETS + 4 * k + 4)
                            =~= data@.subrange(0, 4 * n).subrange(4 * k, 4 * k + 4));
                        if let Values::Read(v) = values {
                            assert(v * k + v <= n * v && 0 <= v * k) by (nonlinear_arith)
                                requires 0 <= k < n, 0 <= v;
                            assert(value_at(buf, k, v as int) =~= data@.subrange(slot.values_at(w),
                                slot.values_at(w) + n * w).subrange(v * k, v * k + v));
                        }
                    }
                    assert(buffer@ =~= buf);
                    assert forall|k: int| 0 <= k < n implies {
                        &&& #[trigger] target_at(buffer@, k) == edges[k].0
                        &&& value_read(buffer@, k, values, edges[k].1)
                    } by {
                        assert(target_at(buf, k) == edges[k].0);
                    }
                    if let Values::Read(v) = values {
                        assert(v * n <= 20) by (nonlinear_arith)
                            requires n * (4 + v) <= 20, 0 <= v;
                    }
                    assert(edges.len() == n);
                    assert(holds_part(buffer@, edges, values));
                    lemma_whole_chunk(buffer@, edges, values);
                }
                Some(Chunk { len: n, sorted: n })
            }
            Tier::Array { count, class, at } => {
                if self.leaf > 0 {
                    return None;
                }
                self.leaf = 1;
                let n = usize::from(count);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost w = width.size() as int;
                    lemma_arrays(store, self.bucket.head_of(), w, n as int);
                }
                let values_at = match values {
                    Values::Read(w) => array::values_of(class, at, w),
                    Values::Skip => 0,
                };
                read_run(store, (at, values_at), n, values, buffer);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let edges = bucket_edges(store, self.bucket, width);
                    lemma_run_read(store, buffer@, arrays_of(self.bucket.head_of(), w), values_at, n as int, w, values);
                    assert(values matches Values::Read(v) ==> VALUES + v * n <= BUFFER);
                    assert(self.done(store, width) == edges);
                    lemma_whole_chunk(buffer@, edges, values);
                }
                Some(Chunk { len: n, sorted: n })
            }
            Tier::Hub { directory: top, .. } => {
                if self.past_hub() {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_hub_done(store, node, width, buffer@);
                    }
                    return None;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                let chunk = self.next_leaf(store, buffer, values, top);
                Some(chunk)
            }
        }
    }

    /// Puts the next leaf's edges into the buffer, moving to the next directory first when the
    /// cursor has read this one's.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(self).wf(store, node, width, old(buffer)@),
            old(self).bucket.head_of().tier matches Tier::Hub { directory, .. } && directory == top,
            old(self).leaf < old(self).leaves || old(self).root + 1 < old(self).roots || old(self).upper + 1 < old(self).uppers,
            values.wide(width.size() as int),
        ensures
            final(self).wf(store, node, width, final(buffer)@),
            final(self).bucket == old(self).bucket,
            0 <= final(self).left(store) < old(self).left(store),
            r.len <= 1024,
            values matches Values::Read(w) ==> VALUES + w * r.len <= BUFFER,
            extended(final(buffer)@, old(self).done(store, width), final(self).done(store, width), r.len as int, values),
            r.sorted <= r.len,
            r.len - r.sorted <= TAIL_ROOM,
            ascends(final(buffer)@, r.sorted as int),
            old(self).floor(store) <= final(self).floor(store),
            between(final(buffer)@, r.len as int, old(self).floor(store), final(self).floor(store)),
    ))]
    fn next_leaf<M: Memory>(
        &mut self,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
        values: Values,
        top: u64,
    ) -> Chunk {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost w = width.size() as int;
            let ghost done = self.done(store, width);
            let ghost pos = self.pos(store);
            let ghost prev = *self;
            self.lemma_hub(store, node, width, buffer@);
        }
        if self.leaf == self.leaves {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_next_directory(store, node, width, buffer@);
            }
            if self.root + 1 < self.roots {
                self.root += 1;
            } else {
                self.upper += 1;
                self.page = Entry::read(store, top, self.upper).leaf;
                self.roots = hub::header(store, self.page).0;
                self.root = 0;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                Self::lemma_moved(prev, *self, store, node, width, buffer@);
            }
            self.directory = Entry::read(store, self.page, self.root).leaf;
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            self.load(store, buffer);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_hub(store, node, width, buffer@);
            assert(self.pos(store) == pos);
            self.lemma_entry(store, node, width, buffer@);
            assert(leaf_ok(store, hub_leaves(store, top as int)[pos], w));
        }
        let entry = Entry::decode(le::slice(buffer.as_slice(), index(self.leaf) * 12, 12));
        self.leaf += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(entry == hub_leaves(store, top as int)[pos]);
            lemma_leaf_arrays(store, entry, w);
            lemma_leaf(w, entry.sorted + entry.tail);
        }
        let n = index(entry.len());
        let values_at = match values {
            Values::Read(w) => hub::value_at(entry.leaf, 0, w),
            Values::Skip => 0,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost table = buffer@.subrange(0, ENTRY * self.leaves);
        }
        read_run(store, (entry.leaf, values_at), n, values, buffer);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(buffer@.subrange(0, ENTRY * self.leaves) =~= table) by {
                assert(buffer@.subrange(0, ENTRY * self.leaves)
                    =~= buffer@.subrange(0, TARGETS as int).subrange(0, ENTRY * self.leaves));
            }
            lemma_run_read(store, buffer@, leaf_arrays(entry.leaf, w), values_at, n as int, w, values);
            lemma_runs_push(store, top as int, w, pos);
            let after = self.done(store, width);
            assert(after.take(done.len() as int) =~= done);
            assert(after.skip(done.len() as int) =~= leaf_edges(store, entry, w));
            assert(self.pos(store) == pos + 1);
            assert(after.skip(done.len() as int) == leaf_edges(store, entry, w));
            assert forall|k: int| 0 <= k < leaf_edges(store, entry, w).len()
                implies #[trigger] target_at(buffer@, k) == leaf_edges(store, entry, w)[k].0 by {
                assert(target_at(buffer@, k) == after.skip(done.len() as int)[k].0);
            }
            lemma_leaf_order(store, (top as int, self.hub_count(), w), pos, buffer@);
        }
        Chunk {
            len: n,
            sorted: index(entry.sorted),
        }
    }
}

/// The read buffer's areas for a chunk's targets and its values.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(buffer)@.len() == BUFFER,
    ensures
        r.0@ == old(buffer)@.subrange(TARGETS as int, VALUES as int),
        r.1@ == old(buffer)@.subrange(VALUES as int, BUFFER as int),
        final(buffer)@ == old(buffer)@.subrange(0, TARGETS as int) + final(r.0)@ + final(r.1)@,
))]
fn chunk_areas(buffer: &mut Vec<u8>) -> (&mut [u8], &mut [u8]) {
    let (_, rest) = buffer.as_mut_slice().split_at_mut(TARGETS);
    rest.split_at_mut(VALUES - TARGETS)
}

/// Reads the `count` targets at `arrays.0` into the read buffer, and their values at
/// `arrays.1` when `values` wants them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        old(buffer)@.len() == BUFFER,
        store.owns(arrays.0 as int, 4 * count),
        4 * count <= PAGE,
        values matches Values::Read(w) ==> store.owns(arrays.1 as int, w * count) && w * count <= PAGE,
    ensures
        final(buffer)@.len() == BUFFER,
        final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int),
        forall|k: int| 0 <= k < count ==> {
            &&& #[trigger] target_at(final(buffer)@, k) == word_of(store, arrays.0 + 4 * k)
            &&& value_read(final(buffer)@, k, values,
                bytes_of(store.owned(), (arrays.1 + values.size() * k) as nat, values.size() as nat))
        },
))]
#[expect(clippy::collapsible_if, reason = "Verus has no let chains")]
fn read_run<M: Memory>(
    store: &Store<M>,
    arrays: (u64, u64),
    count: usize,
    values: Values,
    buffer: &mut Vec<u8>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost head = buffer@.subrange(0, TARGETS as int);
    }
    let (targets, rest) = chunk_areas(buffer);
    if let Some(part) = targets.get_mut(..count * 4) {
        store.read(arrays.0, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(targets@.subrange(0, 4 * count) == part@);
        }
    }
    if let Values::Read(w) = values {
        if w > 0 {
            if let Some(part) = rest.get_mut(..w * count) {
                store.read(arrays.1, part);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(rest@.subrange(0, w * count) == part@);
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let buf = head + targets@ + rest@;
        assert forall|k: int| 0 <= k < count implies {
            &&& #[trigger] target_at(buf, k) == word_of(store, arrays.0 + 4 * k)
            &&& value_read(buf, k, values,
                bytes_of(store.owned(), (arrays.1 + values.size() * k) as nat, values.size() as nat))
        } by {
            assert(buf.subrange(TARGETS + 4 * k, TARGETS + 4 * k + 4)
                =~= bytes_of(store.owned(), (arrays.0 + 4 * k) as nat, 4));
            if let Values::Read(w) = values {
                assert(w * k + w <= w * count && 0 <= w * k) by (nonlinear_arith)
                    requires 0 <= k < count, 0 <= w;
                assert(value_at(buf, k, w as int) =~= bytes_of(store.owned(), (arrays.1 + w * k) as nat, w as nat));
            }
        }
        assert(buffer@ =~= buf);
        assert forall|k: int| 0 <= k < count implies #[trigger] value_read(buffer@, k, values,
                bytes_of(store.owned(), (arrays.1 + values.size() * k) as nat, values.size() as nat)) by {
            assert(target_at(buf, k) == word_of(store, arrays.0 + 4 * k));
        }
    }
}

/// Calls `f` with each target, in storage order, noting each in `log`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>, Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
    requires
        store.wf(),
        bucket.ok(store, node, width),
        forall|t: NodeId| call_requires(*old(f), (t,)),
    ensures
        final(log)@ == old(log)@ + targets(bucket.edges_in(store, width)),
        forall|t: NodeId| call_requires(*final(f), (t,)),
))]
pub(crate) fn visit<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    f: &mut impl FnMut(NodeId),
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = log@;
        bucket.lemma_model(store, node, width);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(width));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, width, buffer@),
        cursor.bucket == *bucket,
        log@ == log0 + targets(cursor.done(store, width)),
        forall|t: NodeId| call_requires(*f, (t,)),
    ensures
        log@ == log0 + targets(bucket_edges(store, *bucket, width)),
        forall|t: NodeId| call_requires(*f, (t,)),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost done = cursor.done(store, width);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let next = cursor.next(store, buffer, Values::Skip);
        let Some(chunk) = next else {
            break;
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= chunk.len <= 1024,
            buffer@.len() == BUFFER,
            log@ == log0 + targets(done) + Seq::new(i as nat, |k: int| target_at(buffer@, k)),
            forall|t: NodeId| call_requires(*f, (t,)),
        decreases chunk.len - i,
        ))]
        while i < chunk.len {
            let t = le::u32_at(buffer.as_slice(), TARGETS + i * 4);
            f(NodeId::new(t));
            #[cfg(verus_keep_ghost)]
            proof! {
                *log = Ghost(log@.push(t));
                assert(Seq::new((i + 1) as nat, |k: int| target_at(buffer@, k))
                    =~= Seq::new(i as nat, |k: int| target_at(buffer@, k)).push(t));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_extended(buffer@, done, cursor.done(store, width), chunk.len as int, Values::Skip);
            assert(log0 + targets(done) + chunk_targets(buffer@, chunk.len as int)
                =~= log0 + targets(cursor.done(store, width)));
        }
    }
}

/// Appends each target to `out`, in storage order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, width),
    ensures
        final(out)@ == old(out)@ + targets(bucket.edges_in(store, width)),
))]
pub(crate) fn neighbors<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    out: &mut Neighbors,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out0 = out@;
        bucket.lemma_model(store, node, width);
    }
    out.reserve(index(bucket.count()));
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(width));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, width, buffer@),
        cursor.bucket == *bucket,
        out@ == out0 + targets(cursor.done(store, width)),
    ensures
        out@ == out0 + targets(bucket_edges(store, *bucket, width)),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost done = cursor.done(store, width);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let next = cursor.next(store, buffer, Values::Skip);
        let Some(chunk) = next else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_extended(buffer@, done, cursor.done(store, width), chunk.len as int, Values::Skip);
        }
        copy_targets(out, buffer.as_slice(), chunk.len);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(out0 + targets(done) + chunk_targets(buffer@, chunk.len as int)
                =~= out0 + targets(cursor.done(store, width)));
        }
    }
}

/// Appends each target to `out`, in ascending order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, width),
        old(out)@.len() + bucket.edges_in(store, width).len() <= usize::MAX,
    ensures
        final(out)@.len() == old(out)@.len() + bucket.edges_in(store, width).len(),
        numbers(final(out)@).take(old(out)@.len() as int) == numbers(old(out)@),
        ordered(numbers(final(out)@).skip(old(out)@.len() as int)),
        numbers(final(out)@).skip(old(out)@.len() as int).to_multiset()
            == targets(bucket.edges_in(store, width)).to_multiset(),
))]
pub(crate) fn sorted_neighbors<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    out: &mut Vec<NodeId>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out0 = numbers(out@);
        let ghost base = out@.len() as int;
        bucket.lemma_model(store, node, width);
    }
    let mut room = [(0_u32, 0_usize); TAIL_ROOM];
    let mut spare = [(0_u32, 0_usize); TAIL_ROOM];
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(width));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(numbers(out@).skip(base) =~= Seq::<u32>::empty());
        assert(numbers(out@).take(base) =~= out0);
        assert(targets(cursor.done(store, width)) =~= Seq::<u32>::empty());
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, width, buffer@),
        cursor.bucket == *bucket,
        0 <= base,
        base + bucket_edges(store, *bucket, width).len() <= usize::MAX,
        out@.len() == base + cursor.done(store, width).len(),
        numbers(out@).take(base) == out0,
        ordered(numbers(out@).skip(base)),
        numbers(out@).skip(base).to_multiset() == targets(cursor.done(store, width)).to_multiset(),
        forall|i: int| 0 <= i < out@.len() - base ==> #[trigger] numbers(out@).skip(base)[i] <= cursor.floor(store),
    ensures
        out@.len() == base + bucket_edges(store, *bucket, width).len(),
        numbers(out@).take(base) == out0,
        ordered(numbers(out@).skip(base)),
        numbers(out@).skip(base).to_multiset() == targets(bucket_edges(store, *bucket, width)).to_multiset(),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost done = cursor.done(store, width);
            let ghost floor = cursor.floor(store);
            let ghost before = numbers(out@).skip(base);
            let ghost prev = numbers(out@);
            assert(prev.len() == out@.len());
            assert(0 <= base <= prev.len());
            assert(before.len() == prev.len() - base);
            assert(forall|i: int| 0 <= i < before.len() ==> #[trigger] before[i] <= floor);
            assert(prev.take(base) == out0);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let next = cursor.next(store, buffer, Values::Skip);
        let Some(chunk) = next else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost buf = buffer@;
            lemma_extended(buffer@, done, cursor.done(store, width), chunk.len as int, Values::Skip);
            cursor.lemma_done_bounded(store, node, width, buffer@);
            assert(out@.len() == numbers(out@).len());
        }
        append_sorted(out, buffer.as_slice(), chunk, &mut room, &mut spare);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_sorted_step((prev, numbers(out@)), (base, out0), (floor, cursor.floor(store)), chunk_targets(buf, chunk.len as int));
            broadcast use vstd::seq_lib::lemma_multiset_commutative;
            assert(targets(cursor.done(store, width)).to_multiset()
                == targets(done).to_multiset().add(chunk_targets(buf, chunk.len as int).to_multiset()));
        }
    }
}

/// Calls `f` with each target and its value (of `width` bytes), in storage order, noting
/// each in `log`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        width == model.size(),
        forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
    ensures
        final(log)@ == old(log)@ + bucket.edges_in(store, model),
        forall|t: NodeId, v: &[u8]| call_requires(*final(f), (t, v)),
))]
pub(crate) fn visit_values<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    width: usize,
    f: &mut impl FnMut(NodeId, &[u8]),
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = log@;
        bucket.lemma_model(store, node, model);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, model, buffer@),
        cursor.bucket == *bucket,
        width == model.size(),
        log@ == log0 + cursor.done(store, model),
        forall|t: NodeId, v: &[u8]| call_requires(*f, (t, v)),
    ensures
        log@ == log0 + bucket_edges(store, *bucket, model),
        forall|t: NodeId, v: &[u8]| call_requires(*f, (t, v)),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost done = cursor.done(store, model);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        let next = cursor.next(store, buffer, Values::Read(width));
        let Some(chunk) = next else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost after = cursor.done(store, model);
            let ghost part = after.skip(done.len() as int);
        }
        let bytes = buffer.as_slice();
        // Values this wide are walked with the width known to the compiler.
        match width {
            4 => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part), Tracked(log));
                visit_chunk(bytes, chunk.len, 4, f);
            }
            8 => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part), Tracked(log));
                visit_chunk(bytes, chunk.len, 8, f);
            }
            16 => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part), Tracked(log));
                visit_chunk(bytes, chunk.len, 16, f);
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part), Tracked(log));
                visit_chunk(bytes, chunk.len, width, f);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(after =~= done + part);
            assert(log0 + done + part =~= log0 + after);
        }
    }
}

/// Calls `f` with each of the chunk's `n` targets in the read buffer and its value, of
/// `width` bytes, noting each in `log`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
    requires
        bytes@.len() == BUFFER,
        chunk_len <= 1024,
        VALUES + width * chunk_len <= BUFFER,
        width <= 16,
        part.len() == chunk_len,
        holds_part(bytes@, part, Values::Read(width)),
        forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
    ensures
        final(log)@ == old(log)@ + part,
        forall|t: NodeId, v: &[u8]| call_requires(*final(f), (t, v)),
))]
#[expect(
    clippy::inline_always,
    reason = "each width's walk is laid out with the width known"
)]
#[inline(always)]
fn visit_chunk(bytes: &[u8], chunk_len: usize, width: usize, f: &mut impl FnMut(NodeId, &[u8])) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = log@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(width * chunk_len >= 0 && width * 0 == 0) by (nonlinear_arith)
            requires width >= 0, chunk_len >= 0;
    }
    let mut targets = le::slice(bytes, TARGETS, chunk_len * 4);
    let mut values = le::slice(bytes, VALUES, width * chunk_len);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut i: int = 0;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        0 <= i <= chunk_len <= 1024,
        VALUES + width * chunk_len <= BUFFER,
        width <= 16,
        bytes@.len() == BUFFER,
        part.len() == chunk_len,
        holds_part(bytes@, part, Values::Read(width)),
        targets@ == bytes@.subrange(TARGETS + 4 * i, TARGETS + 4 * chunk_len),
        values@ == bytes@.subrange(VALUES + width * i, VALUES + width * chunk_len),
        log@ == log0 + part.take(i),
        forall|t: NodeId, v: &[u8]| call_requires(*f, (t, v)),
    ensures
        i == chunk_len,
        log@ == log0 + part.take(i),
        forall|t: NodeId, v: &[u8]| call_requires(*f, (t, v)),
    decreases chunk_len - i,
    ))]
    loop {
        if targets.len() < 4 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if i < chunk_len {
                    assert(targets@.len() == 4 * (chunk_len - i));
                    assert(false);
                }
            }
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(width * i + width <= width * chunk_len) by (nonlinear_arith)
                requires i < chunk_len, width >= 0;
            assert(width * (i + 1) == width * i + width) by (nonlinear_arith);
        }
        let (word, rest) = targets.split_at(4);
        let (value, others) = values.split_at(width);
        let t = le::u32_at(word, 0);
        f(NodeId::new(t), value);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(word@ =~= bytes@.subrange(TARGETS + 4 * i, TARGETS + 4 * i + 4));
            assert(window(word@, 0, 4) =~= word@);
            assert(target_at(bytes@, i) == t);
            assert(value_read(bytes@, i, Values::Read(width), part[i].1));
            assert(value@ =~= value_at(bytes@, i, width as int));
            assert(part[i] == (t, value@));
            *log = Ghost(log@.push((t, value@)));
            assert(part.take(i + 1) =~= part.take(i).push(part[i]));
            assert(rest@ =~= bytes@.subrange(TARGETS + 4 * (i + 1), TARGETS + 4 * chunk_len));
            assert(others@ =~= bytes@.subrange(VALUES + width * (i + 1), VALUES + width * chunk_len));
            i = i + 1;
        }
        targets = rest;
        values = others;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(part.take(chunk_len as int) =~= part);
    }
}

/// Appends the `n` targets of the chunk in the read buffer to `out` in ascending order; the
/// first `sorted` already ascend, and `room` and `spare` give room to sort the rest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        buffer@.len() == BUFFER,
        chunk.len <= 1024,
        chunk.sorted <= chunk.len,
        chunk.len - chunk.sorted <= TAIL_ROOM,
        ascends(buffer@, chunk.sorted as int),
        old(out)@.len() + chunk.len <= usize::MAX,
    ensures
        final(out)@.len() == old(out)@.len() + chunk.len,
        numbers(final(out)@).take(old(out)@.len() as int) == numbers(old(out)@),
        ordered(numbers(final(out)@).skip(old(out)@.len() as int)),
        numbers(final(out)@).skip(old(out)@.len() as int).to_multiset()
            == chunk_targets(buffer@, chunk.len as int).to_multiset(),
))]
fn append_sorted(
    out: &mut Vec<NodeId>,
    buffer: &[u8],
    chunk: Chunk,
    room: &mut [(u32, usize); TAIL_ROOM],
    spare: &mut [(u32, usize); TAIL_ROOM],
) {
    let (n, sorted) = (chunk.len, chunk.sorted);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out0 = numbers(out@);
        let ghost buf = buffer@;
        let ghost base = out@.len() as int;
        let ghost all = chunk_targets(buf, n as int);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
    }
    if sorted == n {
        append_targets(out, buffer, n);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(numbers(out@).take(base) =~= out0);
            assert(numbers(out@).skip(base) =~= all);
        }
        return;
    }
    let words = le::slice(buffer, TARGETS, n * 4);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < n implies #[trigger] merge::key_of(words@, i) == all[i] by {
            merge::lemma_key_of(words@, i);
            assert(words@.subrange(4 * i, 4 * i + 4) =~= buf.subrange(TARGETS + 4 * i, TARGETS + 4 * i + 4));
        }
    }
    let Some(tail) = room.get_mut(..n - sorted) else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(false);
        }
        return;
    };
    merge::gather_tail(words, (sorted, n), tail);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost tail0 = tail@;
    }
    merge::sort_tail(tail, spare);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_tail_named(words@, (sorted as int, n as int), tail0, tail@);
    }
    let base = out.len();
    out.resize(base + n, NodeId::new(0));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        assert(out@.subrange(0, base as int) =~= old(out)@);
    }
    let (_head, dst) = out.as_mut_slice().split_at_mut(base);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost first = _head@;
    }
    merge_into(dst, words, sorted, tail);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(_head@ == first);
        lemma_merged_chunk(words@, (sorted as int, n as int), tail@, all);
        assert(numbers(out@).take(base as int) =~= out0);
        assert(numbers(out@).skip(base as int) =~= numbers(dst@));
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The first `sorted` targets of `words`.
spec fn sorted_part(words: Seq<u8>, sorted: int) -> Seq<u32> {
    Seq::new(sorted as nat, |i: int| merge::key_of(words, i))
}

/// The targets of `tail`.
spec fn tail_part(tail: Seq<(u32, usize)>) -> Seq<u32> {
    tail.map_values(|e: (u32, usize)| e.0)
}

/// A merge of the first `run.0` targets of `words`, ascending, with those of the sorted
/// `tail` has put the first `run.1` of the former and `j` of the latter into `done`, in
/// ascending order, none above what is left of either; `src` holds the targets of `words`
/// left, and `room` nodes are left to write.
spec fn merging(words: Seq<u8>, run: (int, int), tail: Seq<(u32, usize)>, j: int, done: Seq<NodeId>, src: Seq<u8>, room: int) -> bool {
    &&& 0 <= run.1 <= run.0
    &&& 0 <= j <= tail.len()
    &&& 4 * run.0 <= words.len()
    &&& done.len() == run.1 + j
    &&& room == run.0 + tail.len() - done.len()
    &&& src == words.subrange(4 * run.1, 4 * run.0)
    &&& forall|x: int, y: int| 0 <= x <= y < run.0 ==> #[trigger] merge::key_of(words, x) <= #[trigger] merge::key_of(words, y)
    &&& merge::by_target(tail, 0, tail.len() as int)
    &&& ordered(numbers(done))
    &&& numbers(done).to_multiset() == sorted_part(words, run.0).take(run.1).to_multiset()
        .add(tail_part(tail).take(j).to_multiset())
    &&& done.len() > 0 && run.1 < run.0 ==> numbers(done).last() <= merge::key_of(words, run.1)
    &&& done.len() > 0 && j < tail.len() ==> numbers(done).last() <= tail[j].0
}

/// The targets left in `src` are those of `words` from `run.1`, ascending.
proof fn lemma_merging_src(words: Seq<u8>, run: (int, int), src: Seq<u8>)
    requires
        0 <= run.1 <= run.0,
        4 * run.0 <= words.len(),
        src == words.subrange(4 * run.1, 4 * run.0),
    ensures
        forall|p: int| 0 <= p < run.0 - run.1 ==> #[trigger] merge::key_of(src, p) == merge::key_of(words, run.1 + p),
{
    assert forall|p: int| 0 <= p < run.0 - run.1 implies #[trigger] merge::key_of(src, p) == merge::key_of(words, run.1 + p) by {
        merge::lemma_key_of(src, p);
        merge::lemma_key_of(words, run.1 + p);
        assert(src.subrange(4 * p, 4 * p + 4) =~= words.subrange(4 * (run.1 + p), 4 * (run.1 + p) + 4));
    }
}

/// Before tail target `j` goes in: the targets left ascend, and there is room for all of them
/// and it.
proof fn lemma_merging_run(words: Seq<u8>, run: (int, int), tail: Seq<(u32, usize)>, j: int, done: Seq<NodeId>, src: Seq<u8>, room: int)
    requires
        merging(words, run, tail, j, done, src, room),
        j < tail.len(),
    ensures
        src.len() == 4 * (run.0 - run.1),
        src.len() / 4 == run.0 - run.1,
        room >= run.0 - run.1 + 1,
        merge::ascending(src, 0, run.0 - run.1),
{
    lemma_merging_src(words, run, src);
    assert forall|x: int, y: int| 0 <= x <= y < run.0 - run.1 implies #[trigger] merge::key_of(src, x) <= #[trigger] merge::key_of(src, y) by {
        assert(merge::key_of(words, run.1 + x) <= merge::key_of(words, run.1 + y));
    }
}

/// After the sorted targets not above tail target `j` and then it went in, the merge goes on.
proof fn lemma_merged_run(words: Seq<u8>, run: (int, int), tail: Seq<(u32, usize)>, j: int, put: (Seq<NodeId>, Seq<NodeId>), src: Seq<u8>, at: (int, int))
    requires
        merging(words, run, tail, j, put.0, src, at.1),
        j < tail.len(),
        0 <= at.0 <= run.0 - run.1,
        forall|p: int| 0 <= p < at.0 ==> #[trigger] merge::key_of(src, p) <= tail[j].0,
        at.0 < run.0 - run.1 ==> merge::key_of(src, at.0) > tail[j].0,
        put.1.len() == at.0 + 1,
        forall|k: int| 0 <= k < at.0 ==> (#[trigger] put.1[k]).number() == u32_of(src.subrange(4 * k, 4 * k + 4)),
        put.1[at.0].number() == tail[j].0,
    ensures
        merging(words, (run.0, run.1 + at.0), tail, j + 1, put.0 + put.1, src.subrange(4 * at.0, src.len() as int), at.1 - at.0 - 1),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    let (done, added) = put;
    let r = at.0;
    let (s, i) = run;
    let a = sorted_part(words, s);
    let b = tail_part(tail);
    let x = tail[j].0;
    lemma_merging_src(words, run, src);
    let got = numbers(added);
    assert forall|k: int| 0 <= k < r implies #[trigger] got[k] == a[i + k] by {
        merge::lemma_key_of(src, k);
    }
    assert(got.subrange(0, r) =~= a.subrange(i, i + r));
    assert(got =~= a.subrange(i, i + r).push(x));
    let now = numbers(done + added);
    assert(now =~= numbers(done) + got);
    assert(src.subrange(4 * r, src.len() as int) =~= words.subrange(4 * (i + r), 4 * s));
    assert(a.take(i + r) =~= a.take(i) + a.subrange(i, i + r));
    assert(b.take(j + 1) =~= b.take(j).push(x));
    assert(got.to_multiset() == a.subrange(i, i + r).to_multiset().insert(x));
    assert(now.to_multiset() =~= a.take(i + r).to_multiset().add(b.take(j + 1).to_multiset()));
    // In order: what was put, then the run, then the tail target.
    let d = done.len() as int;
    assert forall|m: int| i <= m < i + r implies #[trigger] a[m] <= x by {
        assert(merge::key_of(src, m - i) <= x);
    }
    assert forall|p: int, q: int| 0 <= p <= q < now.len() implies #[trigger] now[p] <= #[trigger] now[q] by {
        if q >= d && p < d {
            assert(now[p] == numbers(done)[p]);
            assert(numbers(done)[p] <= numbers(done).last());
            if r > 0 {
                assert(numbers(done).last() <= a[i]);
                if q < d + r {
                    assert(a[i] <= a[i + q - d]);
                } else {
                    assert(a[i] <= x);
                }
            } else {
                assert(numbers(done).last() <= x);
            }
        } else if p >= d {
            if q < d + r {
                assert(a[i + p - d] <= a[i + q - d]);
            } else if p < d + r {
                assert(a[i + p - d] <= x);
            }
        }
    }
    if i + r < s {
        assert(merge::key_of(src, r) == a[i + r]);
    }
    if j + 1 < tail.len() {
        assert(tail[j].0 <= tail[j + 1].0);
    }
}

/// Once the tail is in, the sorted targets left fill the room left.
proof fn lemma_merging_rest(words: Seq<u8>, run: (int, int), tail: Seq<(u32, usize)>, done: Seq<NodeId>, src: Seq<u8>, room: int)
    requires
        merging(words, run, tail, tail.len() as int, done, src, room),
    ensures
        src.len() == 4 * room,
{
}

/// The sorted targets left, after the rest, finish the merge.
proof fn lemma_merged_rest(words: Seq<u8>, run: (int, int), tail: Seq<(u32, usize)>, put: (Seq<NodeId>, Seq<NodeId>), src: Seq<u8>)
    requires
        merging(words, run, tail, tail.len() as int, put.0, src, put.1.len() as int),
        forall|k: int| 0 <= k < put.1.len() ==> (#[trigger] put.1[k]).number() == u32_of(src.subrange(4 * k, 4 * k + 4)),
    ensures
        (put.0 + put.1).len() == run.0 + tail.len(),
        ordered(numbers(put.0 + put.1)),
        numbers(put.0 + put.1).to_multiset() == sorted_part(words, run.0).to_multiset().add(tail_part(tail).to_multiset()),
{
    let (done, added) = put;
    let (s, i) = run;
    let a = sorted_part(words, s);
    let b = tail_part(tail);
    lemma_merging_src(words, run, src);
    let got = numbers(added);
    assert forall|k: int| 0 <= k < s - i implies #[trigger] got[k] == a[i + k] by {
        merge::lemma_key_of(src, k);
    }
    assert(got =~= a.subrange(i, s));
    let now = numbers(done + added);
    assert(now =~= numbers(done) + got);
    assert(a.take(s) =~= a.take(i) + a.subrange(i, s));
    assert(a.take(s) =~= a);
    assert(b.take(tail.len() as int) =~= b);
    vstd::seq_lib::lemma_multiset_commutative(numbers(done), got);
    vstd::seq_lib::lemma_multiset_commutative(a.take(i), a.subrange(i, s));
    assert(now.to_multiset() =~= a.to_multiset().add(b.to_multiset())) by {
        broadcast use vstd::multiset::group_multiset_axioms;
    }
    let d = done.len() as int;
    assert forall|p: int, q: int| 0 <= p <= q < now.len() implies #[trigger] now[p] <= #[trigger] now[q] by {
        if q >= d && p < d {
            assert(now[p] == numbers(done)[p]);
            assert(numbers(done)[p] <= numbers(done).last());
            assert(a[i] <= a[i + q - d]);
        } else if p >= d {
            assert(a[i + p - d] <= a[i + q - d]);
        }
    }
}

/// The targets a merge of a chunk's sorted part and its sorted `tail` gives are the chunk's:
/// the sorted part's, then those the tail names, which are the rest.
proof fn lemma_merged_chunk(words: Seq<u8>, run: (int, int), tail: Seq<(u32, usize)>, all: Seq<u32>)
    requires
        0 <= run.0 <= run.1 <= usize::MAX,
        all.len() == run.1,
        forall|i: int| 0 <= i < run.1 ==> #[trigger] merge::key_of(words, i) == all[i],
        tail.len() == run.1 - run.0,
        forall|k: int| 0 <= k < tail.len() ==> run.0 <= #[trigger] tail[k].1 < run.1 && tail[k].0 == merge::key_of(words, tail[k].1 as int),
        merge::named(tail, run.1 - run.0).to_multiset() == indices(run.0, run.1).to_multiset(),
    ensures
        Seq::new(run.0 as nat, |i: int| merge::key_of(words, i)).to_multiset()
            .add(tail.map_values(|e: (u32, usize)| e.0).to_multiset()) == all.to_multiset(),
{
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    let (s, n) = run;
    let g = |i: usize| merge::key_of(words, i as int);
    let named = merge::named(tail, n - s);
    merge::lemma_map_multiset(named, indices(s, n), g);
    assert(named.map_values(g) =~= tail.map_values(|e: (u32, usize)| e.0));
    assert(indices(s, n).map_values(g) =~= all.subrange(s, n));
    assert(Seq::new(s as nat, |i: int| merge::key_of(words, i)) =~= all.subrange(0, s));
    assert(all.subrange(0, s) + all.subrange(s, n) =~= all);
}

} // verus!

/// Writes into `room` the targets `words` holds before `sorted`, ascending, and those of the
/// sorted `tail`, merged in ascending order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(room)@.len() == sorted + tail@.len(),
        4 * sorted <= words@.len(),
        forall|a: int, b: int| 0 <= a <= b < sorted ==> #[trigger] merge::key_of(words@, a) <= #[trigger] merge::key_of(words@, b),
        merge::by_target(tail@, 0, tail@.len() as int),
    ensures
        final(room)@.len() == old(room)@.len(),
        ordered(numbers(final(room)@)),
        numbers(final(room)@).to_multiset() == Seq::new(sorted as nat, |i: int| merge::key_of(words@, i)).to_multiset()
            .add(tail@.map_values(|e: (u32, usize)| e.0).to_multiset()),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn merge_into(room: &mut [NodeId], words: &[u8], sorted: usize, tail: &[(u32, usize)]) {
    let t = tail.len();
    let mut j = 0;
    #[cfg(verus_keep_ghost)]
    let _len = words.len();
    let mut src = le::slice(words, 0, 4 * sorted);
    let mut dst = room;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost n = sorted + t;
        let ghost a = Seq::new(sorted as nat, |i: int| merge::key_of(words@, i));
        let ghost b = tail@.map_values(|e: (u32, usize)| e.0);
        let ghost mut done: Seq<NodeId> = Seq::empty();
        let ghost mut i: int = 0;
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(a.take(0) =~= Seq::<u32>::empty());
        assert(b.take(0) =~= Seq::<u32>::empty());
        assert(numbers(done) =~= Seq::<u32>::empty());
        assert(sorted_part(words@, sorted as int).take(0) =~= Seq::<u32>::empty());
        assert(tail_part(tail@).take(0) =~= Seq::<u32>::empty());
        assert(src@ =~= words@.subrange(0, 4 * sorted));
        assert(numbers(done).to_multiset() =~= sorted_part(words@, sorted as int).take(0).to_multiset()
            .add(tail_part(tail@).take(0).to_multiset()));
    }
    // Each tail target goes after the sorted targets not above it, which are copied as a run.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            merging(words@, (sorted as int, i), tail@, j as int, done, src@, dst@.len() as int),
            final(room)@ == done + final(dst)@,
            a == Seq::new(sorted as nat, |i: int| merge::key_of(words@, i)),
            b == tail@.map_values(|e: (u32, usize)| e.0),
            n == sorted + t,
            t == tail@.len(),
        decreases t - j,
    ))]
    while j < t {
        let x = tail[j].0;
        let left = src.len() / 4;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = done;
            let ghost room0 = dst@.len() as int;
            let ghost src0 = src@;
            lemma_merging_run(words@, (sorted as int, i), tail@, j as int, done, src@, room0);
        }
        let r = merge::first_above(src, left, x);
        let (run, others) = src.split_at(4 * r);
        let (out_run, more) = dst.split_at_mut(r);
        nodes_of(out_run, run);
        let Some((slot, after)) = more.split_first_mut() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return;
        };
        let id = NodeId::new(x);
        *slot = id;
        #[cfg(verus_keep_ghost)]
        proof! {
            let added = out_run@.push(id);
            assert forall|k: int| 0 <= k < r implies (#[trigger] added[k]).number() == u32_of(src0.subrange(4 * k, 4 * k + 4)) by {
                assert(run@.subrange(4 * k, 4 * k + 4) =~= src0.subrange(4 * k, 4 * k + 4));
            }
            lemma_merged_run(words@, (sorted as int, i), tail@, j as int, (before, added), src0, (r as int, room0));
            assert(others@ =~= src0.subrange(4 * r as int, src0.len() as int));
            done = before + added;
            i = i + r;
            assert(before + out_run@ + (seq![id] + final(after)@) =~= done + final(after)@);
        }
        dst = after;
        src = others;
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = done;
        lemma_merging_rest(words@, (sorted as int, i), tail@, done, src@, dst@.len() as int);
    }
    nodes_of(dst, src);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_merged_rest(words@, (sorted as int, i), tail@, (before, dst@), src@);
        done = before + dst@;
        assert(sorted_part(words@, sorted as int) =~= Seq::new(sorted as nat, |i: int| merge::key_of(words@, i)));
    }
}

/// Appends the `n` targets of the chunk in the read buffer to `out`, as they are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        buffer@.len() == BUFFER,
        n <= 1024,
    ensures
        final(out)@ == old(out)@ + chunk_targets(buffer@, n as int),
))]
fn copy_targets(out: &mut Neighbors, buffer: &[u8], n: usize) {
    let words = le::slice(buffer, TARGETS, n * 4);
    out.append(words);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(neighbors::words(words@) =~= chunk_targets(buffer@, n as int)) by {
            assert forall|k: int| 0 <= k < n implies #[trigger] words@.subrange(4 * k, 4 * k + 4)
                =~= buffer@.subrange(TARGETS + 4 * k, TARGETS + 4 * k + 4) by {}
        }
    }
}

/// Appends the `n` targets of the chunk in the read buffer to `out`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        buffer@.len() == BUFFER,
        n <= 1024,
        old(out)@.len() + n <= usize::MAX,
    ensures
        numbers(final(out)@) == numbers(old(out)@) + chunk_targets(buffer@, n as int),
))]
fn append_targets(out: &mut Vec<NodeId>, buffer: &[u8], n: usize) {
    let words = le::slice(buffer, TARGETS, n * 4);
    append_words(out, words, n);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(Seq::new(n as nat, |k: int| u32_of(words@.subrange(4 * k, 4 * k + 4))) =~= chunk_targets(buffer@, n as int)) by {
            assert forall|k: int| 0 <= k < n implies #[trigger] words@.subrange(4 * k, 4 * k + 4)
                =~= buffer@.subrange(TARGETS + 4 * k, TARGETS + 4 * k + 4) by {}
        }
    }
}

/// Appends the `n` targets in `words`, four bytes each, to `out`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        words@.len() == 4 * n,
        old(out)@.len() + n <= usize::MAX,
    ensures
        numbers(final(out)@) == numbers(old(out)@) + Seq::new(n as nat, |k: int| u32_of(words@.subrange(4 * k, 4 * k + 4))),
))]
fn append_words(out: &mut Vec<NodeId>, words: &[u8], n: usize) {
    let base = out.len();
    out.resize(base + n, NodeId::new(0));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost kept = out@.subrange(0, base as int);
        assert(kept =~= old(out)@);
    }
    let (_head, dst) = out.as_mut_slice().split_at_mut(base);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost first = _head@;
    }
    nodes_of(dst, words);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(_head@ == first);
        let got = numbers(out@);
        let want = numbers(old(out)@) + Seq::new(n as nat, |k: int| u32_of(words@.subrange(4 * k, 4 * k + 4)));
        assert forall|k: int| 0 <= k < got.len() implies got[k] == want[k] by {}
        assert(got =~= want);
    }
}

/// Writes the targets in `words`, four bytes each, into `room` as nodes.
///
/// Both are walked off the front, which the compiler lays out without a bounds check per target.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        words@.len() == 4 * old(room)@.len(),
    ensures
        final(room)@.len() == old(room)@.len(),
        forall|k: int| 0 <= k < old(room)@.len()
            ==> (#[trigger] final(room)@[k]).number() == u32_of(words@.subrange(4 * k, 4 * k + 4)),
))]
#[expect(
    clippy::while_let_loop,
    reason = "the exit needs a proof step, which a `while let` has no place for"
)]
fn nodes_of(room: &mut [NodeId], words: &[u8]) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut done: Seq<NodeId> = Seq::empty();
        let ghost whole = words@;
    }
    let mut dst = room;
    let mut src = words;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            src@.len() == 4 * dst@.len(),
            whole.len() == 4 * (done.len() + dst@.len()),
            src@ == whole.subrange(4 * done.len() as int, whole.len() as int),
            forall|k: int| 0 <= k < done.len()
                ==> (#[trigger] done[k]).number() == u32_of(whole.subrange(4 * k, 4 * k + 4)),
            final(room)@ == done + final(dst)@,
        ensures
            final(room)@ == done,
            done.len() * 4 == whole.len(),
            forall|k: int| 0 <= k < done.len()
                ==> (#[trigger] done[k]).number() == u32_of(whole.subrange(4 * k, 4 * k + 4)),
        decreases dst@.len(),
    ))]
    loop {
        let Some((slot, rest)) = dst.split_first_mut() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(done + final(dst)@ =~= done);
            }
            break;
        };
        let (word, tail) = src.split_at(4);
        let id = NodeId::new(le::u32_at(word, 0));
        *slot = id;
        #[cfg(verus_keep_ghost)]
        proof! {
            let k = done.len() as int;
            assert(word@ =~= whole.subrange(4 * k, 4 * k + 4));
            assert(window(word@, 0, 4) =~= word@);
            let prev = done;
            done = done.push(id);
            assert forall|j: int| 0 <= j < done.len()
                implies (#[trigger] done[j]).number() == u32_of(whole.subrange(4 * j, 4 * j + 4)) by {
                if j < k {
                    assert(done[j] == prev[j]);
                }
            }
            assert(tail@ =~= whole.subrange(4 * done.len() as int, whole.len() as int));
        }
        dst = rest;
        src = tail;
    }
}
