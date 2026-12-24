//! Reading a bucket's edges.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): a [`Cursor`] hands out a right bucket's edges chunk by
//! chunk, in storage order, until it has handed out exactly the bucket's edges; [`visit`]
//! and [`visit_values`] call `f` with each, and [`neighbors`] appends each target in storage
//! order. [`sorted_neighbors`] appends the same targets, as a multiset, in ascending order: each
//! chunk's sorted part ascends, a hub leaf's tail is sorted and merged into it run by run, and
//! every target of a chunk lies between the fences of its leaf and the next, so the chunks
//! follow one another in order.

#[cfg(verus_keep_ghost)]
use super::DIRECTORY_HEADER;
#[cfg(verus_keep_ghost)]
use super::ENTRY;
use super::Tier;
#[cfg(verus_keep_ghost)]
use super::array::{arrays_of, lemma_arrays};
#[cfg(verus_keep_ghost)]
use super::hub::Entry;
#[cfg(verus_keep_ghost)]
use super::hub::lemma_tail_named;
#[cfg(verus_keep_ghost)]
use super::hub::{
    count_of, directory_of, directory_ok, entry_in, entry_of, entry_spec, flat_at, hub_edges_of,
    hub_fences, hub_held, hub_leaves, hub_ok, hub_targets, leads_to, leaf_arrays, leaf_edges,
    leaf_ok, lemma_directory, lemma_flat, lemma_flat_prefix, lemma_flat_push, lemma_leads_in,
    lemma_leaf, lemma_leaf_arrays, lemma_leaf_word, lemma_root, lemma_tables, lemma_upper,
    level_of, root_base, roots, tables,
};
use super::merge;
#[cfg(verus_keep_ghost)]
use super::merge::indices;
#[cfg(verus_keep_ghost)]
use super::model::{bucket_edges, bucket_ok};
#[cfg(verus_keep_ghost)]
use super::run::{run_edges, run_of};
#[cfg(verus_keep_ghost)]
use super::search::word_of;
#[cfg(verus_keep_ghost)]
use super::sorted;
use super::{Bucket, TAIL_ROOM, index};
use crate::bucket::read::sink::Sink;
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
#[cfg(verus_keep_ghost)]
use crate::neighbors;
use crate::neighbors::Neighbors;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, u32_of, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, bytes_of};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) mod ascend;
mod check;
pub(crate) mod collect;
mod count;
mod cursor;
pub(crate) mod descend;
pub(crate) mod first;
pub(crate) mod lend;
pub(crate) mod pick;
pub(crate) mod picked;
pub(crate) mod room;
pub(crate) mod sink;
mod spot;
#[cfg(verus_keep_ghost)]
mod walk;

#[cfg(verus_keep_ghost)]
pub(crate) use spot::{
    _VERUS_VERIFIED_append_array, _VERUS_VERIFIED_visit_array, lemma_array_count,
};
#[cfg(verus_keep_ghost)]
use spot::{_VERUS_VERIFIED_array_spot, _VERUS_VERIFIED_sorted_array, _VERUS_VERIFIED_visit_spot};
pub(crate) use spot::{append_array, visit_array};
use spot::{append_spot, array_spot, sorted_array, visit_spot};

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

/// Where the targets of the next chunk of an array's or a hub's edges lie, which
/// [`Cursor::spot`] tells without reading them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
struct Spot {
    /// The first target.
    at: u64,
    /// How many edges.
    len: usize,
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
    /// How many more leaves a hub's cursor may step to: as many as the memory has pages, which a
    /// well-formed hub's leaves, each a page of its own, never outnumber. A memory opened on
    /// trust that is not well formed could name one page over and over.
    fuel: u64,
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
spec fn leaf_runs<M: Memory>(store: &Store<M>, top: int, width: int) -> Seq<Seq<(u32, Seq<u8>)>> {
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
    spec fn at<M: Memory>(self, store: &Store<M>) -> int {
        root_base(store, self.top(), self.upper as int) + self.root
    }

    /// For a hub, how many of its leaves the cursor has read.
    spec fn pos<M: Memory>(self, store: &Store<M>) -> int {
        flat_at(tables(store, self.top()), self.at(store)) + self.leaf
    }

    /// The cursor reads a right bucket of node `node`, with values of `width`, and the read
    /// buffer `buf` holds what it needs: a hub's directory's entries.
    spec fn wf<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>) -> bool {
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
                &&& self.fuel + self.pos(store) >= hub_leaves(store, self.top()).len()
                &&& buf.subrange(0, ENTRY * self.leaves) == bytes_of(store.owned(),
                    (self.directory + DIRECTORY_HEADER) as nat, (ENTRY * self.leaves) as nat)
            }
            _ => self.leaf <= 1,
        }
    }

    /// The edges the cursor has handed out.
    spec fn done<M: Memory>(self, store: &Store<M>, width: Width) -> Seq<(u32, Seq<u8>)> {
        match self.bucket.head_of().tier {
            Tier::Hub { .. } => leaf_runs(store, self.top(), width.size() as int).take(self.pos(store)).flatten(),
            _ => if self.leaf == 0 { Seq::empty() } else { bucket_edges(store, self.bucket, width) },
        }
    }

    /// No target the cursor has yet to hand out is below this, nor any it has handed out
    /// above it: the fence of a hub's next leaf.
    spec fn floor<M: Memory>(self, store: &Store<M>) -> int {
        match self.bucket.head_of().tier {
            Tier::Hub { .. } => {
                let fences = hub_fences(store, self.top());
                if self.pos(store) < fences.len() { fences[self.pos(store)] as int } else { u32::MAX as int }
            },
            _ => if self.leaf == 0 { 0 } else { u32::MAX as int },
        }
    }

    /// How many chunks are left at most.
    spec fn left<M: Memory>(self, store: &Store<M>) -> int {
        match self.bucket.head_of().tier {
            Tier::Hub { .. } => hub_leaves(store, self.top()).len() - self.pos(store),
            _ => 1 - self.leaf,
        }
    }
}


/// The edges after `done`, a chunk of `len` in `buf`, extend it to `after`.
spec fn extended(buf: Seq<u8>, done: Seq<(u32, Seq<u8>)>, after: Seq<(u32, Seq<u8>)>, len: int, values: Values) -> bool {
    &&& after.len() == done.len() + len
    &&& after.take(done.len() as int) == done
    &&& holds_part(buf, after.skip(done.len() as int), values)
}

/// The edges after `done`, `len` of them whose targets are the words from `at`, extend it to
/// `after`.
spec fn spotted<M: Memory>(store: &Store<M>, at: int, done: Seq<(u32, Seq<u8>)>, after: Seq<(u32, Seq<u8>)>, len: int) -> bool {
    &&& after.len() == done.len() + len
    &&& after.take(done.len() as int) == done
    &&& forall|k: int| 0 <= k < len ==> #[trigger] after.skip(done.len() as int)[k].0 == word_of(store, at + 4 * k)
}

/// The targets of `done` and then the `len` words from `at` are the targets of the edges a spot
/// there extends `done` to.
proof fn lemma_spotted<M: Memory>(store: &Store<M>, at: int, done: Seq<(u32, Seq<u8>)>, after: Seq<(u32, Seq<u8>)>, len: int)
    requires
        0 <= len,
        spotted(store, at, done, after, len),
    ensures
        targets(after) == targets(done) + run_of(store, at, len),
{
    let part = after.skip(done.len() as int);
    assert(after =~= done + part);
    assert(targets(part) =~= run_of(store, at, len)) by {
        assert forall|k: int| 0 <= k < len implies #[trigger] targets(part)[k] == run_of(store, at, len)[k] by {
            assert(part[k].0 == word_of(store, at + 4 * k));
        }
    }
    assert(targets(after) =~= targets(done) + targets(part));
}

/// The `len` words a memory lent from `at` spell the targets there.
proof fn lemma_lent<M: Memory>(store: &Store<M>, at: int, len: int, words: Seq<u8>)
    requires
        0 <= len,
        0 <= at,
        words == bytes_of(store.owned(), at as nat, (len * 4) as nat),
    ensures
        neighbors::words(words) == run_of(store, at, len),
{
    assert(words.len() / 4 == len) by (nonlinear_arith)
        requires words.len() == len * 4;
    assert forall|k: int| 0 <= k < len implies #[trigger] neighbors::words(words)[k] == run_of(store, at, len)[k] by {
        assert(4 * k + 4 <= len * 4) by (nonlinear_arith)
            requires k < len;
        assert(words.subrange(4 * k, 4 * k + 4) =~= bytes_of(store.owned(), (at + 4 * k) as nat, 4));
    }
    assert(neighbors::words(words) =~= run_of(store, at, len));
}

/// The `len` words read from `at` into the buffer `buf` spell the targets there.
proof fn lemma_read_words<M: Memory>(store: &Store<M>, buf: Seq<u8>, at: int, len: int, words: Seq<u8>)
    requires
        0 <= len <= 1024,
        buf.len() == BUFFER,
        words == window(buf, TARGETS as int, len * 4),
        forall|k: int| 0 <= k < len ==> #[trigger] target_at(buf, k) == word_of(store, at + 4 * k),
    ensures
        neighbors::words(words) == run_of(store, at, len),
{
    assert(words.len() / 4 == len) by (nonlinear_arith)
        requires words.len() == len * 4;
    assert forall|k: int| 0 <= k < len implies #[trigger] neighbors::words(words)[k] == run_of(store, at, len)[k] by {
        assert(4 * k + 4 <= len * 4) by (nonlinear_arith)
            requires k < len;
        assert(words.subrange(4 * k, 4 * k + 4) =~= buf.subrange(TARGETS + 4 * k, TARGETS + 4 * k + 4));
        assert(target_at(buf, k) == word_of(store, at + 4 * k));
    }
    assert(neighbors::words(words) =~= run_of(store, at, len));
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
proof fn lemma_leaf_order<M: Memory>(store: &Store<M>, hub: (int, int, int), pos: int, buf: Seq<u8>)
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
proof fn lemma_runs_push<M: Memory>(store: &Store<M>, top: int, width: int, pos: int)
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
proof fn lemma_run_read<M: Memory>(store: &Store<M>, buf: Seq<u8>, arrays: (u64, u64), from: u64, count: int, width: int, values: Values)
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


/// An inline bucket whose head `bytes` hold, in a slot of `size`: its edges are the words after
/// the head's name and the values after the room for them, rising by target.
pub(crate) proof fn lemma_head_bytes<M: Memory>(store: &Store<M>, node: int, b: Bucket, width: Width, bytes: Seq<u8>, size: u8)
    requires
        b.ok(store, node, width),
        b.place_of().slot_of() == super::Slot::Fit(size),
        b.head_of().written(super::Slot::Fit(size), bytes),
        b.head_of().is_inline(),
    ensures
        ({
            let (e, n, w) = (b.edges_in(store, width), b.head_of().count_spec() as int, width.size() as int);
            let at = super::NAME + super::Slot::Fit(size).values_at(w);
            &&& e.len() == n
            &&& super::NAME <= size <= super::FULL
            &&& 0 <= w <= 32
            &&& n * (4 + w) <= 20
            &&& super::NAME + 4 * n <= size
            &&& super::NAME + 4 * n <= at
            &&& at + n * w <= size
            &&& forall|k: int| 0 <= k < n ==> #[trigger] e[k]
                == (u32_of(window(bytes, super::NAME + 4 * k, 4)), bytes.subrange(at + w * k, at + w * k + w))
                && fits(bytes, super::NAME + 4 * k, 4)
            &&& forall|i: int, j: int| 0 <= i <= j < n ==> #[trigger] e[i].0 <= #[trigger] e[j].0
        }),
{
    let slot = super::Slot::Fit(size);
    let head = b.head_of();
    b.lemma_model(store, node, width);
    b.lemma_ok(store, node, width);
    super::model::lemma_values_wide(store, node, b, width);
    super::lemma_fitted(head, slot);
    head.lemma_inline(slot, width);
    head.lemma_count_tier();
    head.lemma_inline_written(slot, bytes);
    if let Tier::Inline { count, data } = head.tier {
        let (n, w) = (count as int, width.size() as int);
        let values = slot.values_at(w);
        slot.lemma_room(n, w);
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (4 + w) <= 20, 0 <= w;
        let e = b.edges_in(store, width);
        assert(n * (4 + w) <= slot.room());
        assert forall|k: int| 0 <= k < n implies #[trigger] e[k]
            == (u32_of(window(bytes, super::NAME + 4 * k, 4)), bytes.subrange(super::NAME + values + w * k, super::NAME + values + w * k + w))
            && fits(bytes, super::NAME + 4 * k, 4) by {
            assert(w * k + w <= n * w && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(4 * k + 4 <= 4 * n);
            assert forall|j: int| 0 <= j < 4 implies #[trigger] window(bytes, super::NAME + 4 * k, 4)[j]
                == data@.subrange(0, 4 * n).subrange(4 * k, 4 * k + 4)[j] by {
                assert(bytes[3 + (4 * k + j)] == data@[4 * k + j]);
            }
            assert(window(bytes, super::NAME + 4 * k, 4) =~= data@.subrange(0, 4 * n).subrange(4 * k, 4 * k + 4));
            assert forall|j: int| 0 <= j < w implies #[trigger] bytes.subrange(super::NAME + values + w * k, super::NAME + values + w * k + w)[j]
                == data@.subrange(values, values + n * w).subrange(w * k, w * k + w)[j] by {
                assert(bytes[3 + (values + w * k + j)] == data@[values + w * k + j]);
            }
            assert(bytes.subrange(super::NAME + values + w * k, super::NAME + values + w * k + w)
                =~= data@.subrange(values, values + n * w).subrange(w * k, w * k + w));
        }
        assert forall|i: int, j: int| 0 <= i <= j < n implies #[trigger] e[i].0 <= #[trigger] e[j].0 by {
            assert(sorted(b.edges_of(width)));
        }
    }
}

} // verus!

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
#[inline]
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

/// How many leaves of a hub a cursor with `fuel` leaves of fuel hands out.
#[cfg(test)]
pub(crate) fn leaves_read<M: Memory>(bucket: Bucket, store: &Store<M>, fuel: u64) -> usize {
    let mut buffer = Vec::new();
    let mut cursor = Cursor::new(bucket, store, &mut buffer).fueled(fuel);
    let mut read = 0;
    while cursor.next_entry(store, &mut buffer).is_some() {
        read += 1;
    }
    read
}

/// Calls `f` with each target, in storage order, noting each in `log`: an array's straight from
/// where they lie, others through a cursor.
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
    proof_with!(Ghost(node), Ghost(width));
    let array = array_spot(bucket, store);
    if let Some(spot) = array {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(log));
        visit_spot(store, spot, buffer, f);
        return;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(width), Tracked(log));
    visit_cursor(bucket, store, buffer, f);
}

/// [`visit`] through a cursor.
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
fn visit_cursor<M: Memory>(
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
    if !matches!(bucket.head.tier, Tier::Inline { .. }) {
        // Bound: fuel: the cursor reads an inline or array bucket's entries, counted in a u8 or
        // u16, or a hub's leaves, of u16 entries each, up to the fuel `Cursor::starting` (which
        // `Cursor::new` calls) sets from the memory's size.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cursor.wf(store, node, width, buffer@),
            cursor.bucket == *bucket,
            !(bucket.head_of().tier is Inline),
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
            let next = cursor.spot(store, buffer);
            let Some(spot) = next else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = buffer@;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(log));
            visit_spot(store, spot, buffer, f);
            #[cfg(verus_keep_ghost)]
            proof! {
                cursor.lemma_kept(store, node, width, before, buffer@);
                lemma_spotted(store, spot.at as int, done, cursor.done(store, width), spot.len as int);
                assert(log0 + targets(done) + run_of(store, spot.at as int, spot.len as int)
                    =~= log0 + targets(cursor.done(store, width)));
            }
        }
        return;
    }
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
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
        // Bound: slice: the chunk's entries lie in the cursor's buffer.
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
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(width));
    let array = array_spot(bucket, store);
    if let Some(spot) = array {
        append_spot(store, spot, buffer, out);
        return;
    }
    // Room for the edges the head counts, but no more than the memory could hold at four bytes
    // each: in a memory opened on trust that is not well formed the count can be any.
    let count = bucket.count();
    let most = store.backed_len() / 4;
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "below `count`, a u32; Verus has no `u32::try_from(u64)`"
    )]
    let room = if u64::from(count) <= most {
        count
    } else {
        most as u32
    };
    out.reserve(index(room));
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(width));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    if !matches!(bucket.head.tier, Tier::Inline { .. }) {
        // Bound: fuel: the cursor's steps, as in `visit_cursor`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cursor.wf(store, node, width, buffer@),
            cursor.bucket == *bucket,
            !(bucket.head_of().tier is Inline),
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
            let next = cursor.spot(store, buffer);
            let Some(spot) = next else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = buffer@;
            }
            append_spot(store, spot, buffer, out);
            #[cfg(verus_keep_ghost)]
            proof! {
                cursor.lemma_kept(store, node, width, before, buffer@);
                lemma_spotted(store, spot.at as int, done, cursor.done(store, width), spot.len as int);
                assert(out0 + targets(done) + run_of(store, spot.at as int, spot.len as int)
                    =~= out0 + targets(cursor.done(store, width)));
            }
        }
        return;
    }
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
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
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(width));
    let read = sorted_array(bucket, store, buffer, out);
    if read {
        return;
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
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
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

/// Hands `sink` each target and its value (of `width` bytes), in storage order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        old(sink).ok(),
        store.wf(),
        bucket.ok(store, node, model),
        width == model.size(),
    ensures
        final(sink).ok(),
        final(sink)@ == old(sink)@ + bucket.edges_in(store, model),
))]
pub(crate) fn visit_values<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    width: usize,
    sink: &mut impl Sink,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = sink@;
        bucket.lemma_model(store, node, model);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        sink.ok(),
        cursor.wf(store, node, model, buffer@),
        cursor.bucket == *bucket,
        width == model.size(),
        sink@ == log0 + cursor.done(store, model),
    ensures
        sink@ == log0 + bucket_edges(store, *bucket, model),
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
                proof_with!(Ghost(part));
                visit_chunk(bytes, chunk.len, 4, sink);
            }
            8 => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part));
                visit_chunk(bytes, chunk.len, 8, sink);
            }
            16 => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part));
                visit_chunk(bytes, chunk.len, 16, sink);
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part));
                visit_chunk(bytes, chunk.len, width, sink);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(after =~= done + part);
            assert(log0 + done + part =~= log0 + after);
        }
    }
}

/// Hands `sink` each of the chunk's `n` targets in the read buffer and its value, of
/// `width` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>
    requires
        old(sink).ok(),
        bytes@.len() == BUFFER,
        chunk_len <= 1024,
        VALUES + width * chunk_len <= BUFFER,
        width <= 32,
        part.len() == chunk_len,
        holds_part(bytes@, part, Values::Read(width)),
    ensures
        final(sink).ok(),
        final(sink)@ == old(sink)@ + part,
))]
#[expect(
    clippy::inline_always,
    reason = "each width's walk is laid out with the width known"
)]
#[inline(always)]
fn visit_chunk(bytes: &[u8], chunk_len: usize, width: usize, sink: &mut impl Sink) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = sink@;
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
    // Bound: slice: the chunk's entries lie in `bytes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        sink.ok(),
        0 <= i <= chunk_len <= 1024,
        VALUES + width * chunk_len <= BUFFER,
        width <= 32,
        bytes@.len() == BUFFER,
        part.len() == chunk_len,
        holds_part(bytes@, part, Values::Read(width)),
        targets@ == bytes@.subrange(TARGETS + 4 * i, TARGETS + 4 * chunk_len),
        values@ == bytes@.subrange(VALUES + width * i, VALUES + width * chunk_len),
        sink@ == log0 + part.take(i),
    ensures
        i == chunk_len,
        sink@ == log0 + part.take(i),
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
        let (value, others) = le::split(values, width);
        let t = le::u32_at(word, 0);
        sink.take(NodeId::new(t), value);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(word@ =~= bytes@.subrange(TARGETS + 4 * i, TARGETS + 4 * i + 4));
            assert(window(word@, 0, 4) =~= word@);
            assert(target_at(bytes@, i) == t);
            assert(value_read(bytes@, i, Values::Read(width), part[i].1));
            assert(value@ =~= value_at(bytes@, i, width as int));
            assert(part[i] == (t, value@));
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

/// Appends the `n` targets of the chunk in the read buffer, which ascend, to `out`: what
/// [`append_sorted`] does for a chunk with no tail, without the room a tail's sorting takes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        buffer@.len() == BUFFER,
        n <= 1024,
        ascends(buffer@, n as int),
        old(out)@.len() + n <= usize::MAX,
    ensures
        final(out)@.len() == old(out)@.len() + n,
        numbers(final(out)@).take(old(out)@.len() as int) == numbers(old(out)@),
        ordered(numbers(final(out)@).skip(old(out)@.len() as int)),
        numbers(final(out)@).skip(old(out)@.len() as int).to_multiset()
            == chunk_targets(buffer@, n as int).to_multiset(),
))]
fn append_whole(out: &mut Vec<NodeId>, buffer: &[u8], n: usize) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out0 = numbers(out@);
        let ghost base = out@.len() as int;
        let ghost all = chunk_targets(buffer@, n as int);
    }
    append_targets(out, buffer, n);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(numbers(out@).take(base) =~= out0);
        assert(numbers(out@).skip(base) =~= all);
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
        append_whole(out, buffer, n);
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
    // Bound: slice: `t` is the tail's length.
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Calls `f` with each node at the other end of the bucket's edges, if it holds them in its
    /// head, returning whether it did: those need no buffer. The proofs note each in `log`.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<Width>, Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
        requires
            self.head_of().fits(self.place_of().slot_of()),
            forall|t: NodeId| call_requires(*old(f), (t,)),
        ensures
            r == self.head_of().is_inline(),
            r ==> final(log)@ == old(log)@ + targets(self.edges_of(width)),
            !r ==> final(log)@ == old(log)@,
            forall|t: NodeId| call_requires(*final(f), (t,)),
    ))]
    pub(crate) fn visit_inline(&self, f: &mut impl FnMut(NodeId)) -> bool {
        let Tier::Inline { count, data } = self.head.tier else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost slot = self.place_of().slot_of();
            let ghost edges = self.edges_of(width);
            let ghost log0 = log@;
            super::lemma_fitted(self.head, slot);
            self.head.lemma_inline(slot, width);
            assert(edges.len() == count);
            assert(4 * count <= 20);
            assert forall|i: int| 0 <= i < count implies #[trigger] edges[i].0 == u32_of(window(data@, 4 * i, 4)) by {
                assert(window(data@, 4 * i, 4) =~= data@.subrange(0, 4 * count).subrange(4 * i, 4 * i + 4));
            }
        }
        let mut k = 0;
        // Bound: constant: an inline bucket's count, a u8.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= count,
            4 * count <= 20,
            edges == self.edges_of(width),
            edges.len() == count,
            forall|i: int| 0 <= i < count ==> #[trigger] edges[i].0 == u32_of(window(data@, 4 * i, 4)),
            log@ == log0 + targets(edges.take(k as int)),
            forall|t: NodeId| call_requires(*f, (t,)),
        decreases count - k,
        ))]
        while k < usize::from(count) {
            let t = le::u32_at(&data, 4 * k);
            f(NodeId::new(t));
            #[cfg(verus_keep_ghost)]
            proof! {
                *log = Ghost(log@.push(t));
                assert(targets(edges.take(k + 1)) =~= targets(edges.take(k as int)).push(t));
            }
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(edges.take(count as int) =~= edges);
        }
        true
    }
    /// Appends the nodes at the other end of the bucket's edges to `out`, if it holds them in its
    /// head, returning whether it did: those need no buffer.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<Width>
        requires
            self.head_of().fits(self.place_of().slot_of()),
        ensures
            r == self.head_of().is_inline(),
            r ==> final(out)@ == old(out)@ + targets(self.edges_of(width)),
            !r ==> final(out)@ == old(out)@,
    ))]
    pub(crate) fn append_inline(&self, out: &mut Neighbors) -> bool {
        let Tier::Inline { count, data } = self.head.tier else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place_of().slot_of();
            super::lemma_fitted(self.head, slot);
            self.head.lemma_inline(slot, width);
        }
        let words = le::slice(&data, 0, 4 * usize::from(count));
        #[cfg(verus_keep_ghost)]
        proof! {
            let edges = self.edges_of(width);
            assert(neighbors::words(words@) =~= targets(edges)) by {
                assert forall|k: int| 0 <= k < count implies #[trigger] neighbors::words(words@)[k] == targets(edges)[k] by {
                    assert(window(data@, 4 * k, 4) =~= data@.subrange(0, 4 * count).subrange(4 * k, 4 * k + 4));
                    assert(words@.subrange(4 * k, 4 * k + 4) =~= window(data@, 4 * k, 4));
                }
            }
        }
        out.append(words);
        true
    }
}
