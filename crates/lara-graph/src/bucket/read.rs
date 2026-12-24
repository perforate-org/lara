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
use super::search::{nth_of, word_of};
#[cfg(verus_keep_ghost)]
use super::sorted;
use super::{Bucket, TAIL_ROOM, index};
use crate::bucket::read::sink::Sink;
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::neighbors::Neighbors;
use crate::store::Store;
use crate::store::ids::{Ids, Targets};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, window};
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
    /// How wide the targets are.
    ids: Ids,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Chunk {
    /// The targets, which `buffer` holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            buffer@.len() == BUFFER,
            self.ids.off(self.len as int) <= PAGE,
        ensures
            r.whole(),
            r.width_spec() == self.ids,
            r@ == chunk_targets(buffer@, self.len as int, self.ids),
    ))]
    #[inline]
    fn targets(self, buffer: &[u8]) -> Targets<'_> {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_chunk(buffer@, self.len as int, self.ids);
        }
        Targets::within(buffer, TARGETS, self.len, self.ids)
    }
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
    /// How wide the targets are.
    ids: Ids,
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
spec fn target_at(buf: Seq<u8>, k: int, ids: Ids) -> u32 {
    ids.word(buf.subrange(TARGETS + ids.off(k), TARGETS + ids.off(k) + ids.size()))
}

/// The first `n` targets of the chunk in the read buffer `buf` ascend.
spec fn ascends(buf: Seq<u8>, n: int, ids: Ids) -> bool {
    forall|a: int, b: int| 0 <= a <= b < n ==> #[trigger] target_at(buf, a, ids) <= #[trigger] target_at(buf, b, ids)
}

/// The `n` targets of the chunk in the read buffer `buf` lie between `low` and `high`.
spec fn between(buf: Seq<u8>, n: int, low: int, high: int, ids: Ids) -> bool {
    forall|k: int| 0 <= k < n ==> low <= #[trigger] target_at(buf, k, ids) <= high
}

/// The `n` targets of the chunk in the read buffer `buf`.
spec fn chunk_targets(buf: Seq<u8>, n: int, ids: Ids) -> Seq<u32> {
    Seq::new(n as nat, |k: int| target_at(buf, k, ids))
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
spec fn holds_part(buf: Seq<u8>, part: Seq<(u32, Seq<u8>)>, values: Values, ids: Ids) -> bool {
    forall|k: int| 0 <= k < part.len() ==> {
        &&& #[trigger] target_at(buf, k, ids) == part[k].0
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
spec fn extended(buf: Seq<u8>, done: Seq<(u32, Seq<u8>)>, after: Seq<(u32, Seq<u8>)>, len: int, values: Values, ids: Ids) -> bool {
    &&& after.len() == done.len() + len
    &&& after.take(done.len() as int) == done
    &&& holds_part(buf, after.skip(done.len() as int), values, ids)
}

/// The edges after `done`, `len` of them whose targets are the words from `at`, extend it to
/// `after`.
spec fn spotted<M: Memory>(store: &Store<M>, at: int, done: Seq<(u32, Seq<u8>)>, after: Seq<(u32, Seq<u8>)>, len: int, ids: Ids) -> bool {
    &&& after.len() == done.len() + len
    &&& after.take(done.len() as int) == done
    &&& forall|k: int| 0 <= k < len ==> #[trigger] after.skip(done.len() as int)[k].0 == nth_of(store, at as int, k, ids)
}

/// The targets of `done` and then the `len` words from `at` are the targets of the edges a spot
/// there extends `done` to.
proof fn lemma_spotted<M: Memory>(store: &Store<M>, at: int, done: Seq<(u32, Seq<u8>)>, after: Seq<(u32, Seq<u8>)>, len: int, ids: Ids)
    requires
        0 <= len,
        spotted(store, at, done, after, len, ids),
    ensures
        targets(after) == targets(done) + run_of(store, at, len, ids),
{
    let part = after.skip(done.len() as int);
    assert(after =~= done + part);
    assert(targets(part) =~= run_of(store, at, len, ids)) by {
        assert forall|k: int| 0 <= k < len implies #[trigger] targets(part)[k] == run_of(store, at, len, ids)[k] by {
            assert(part[k].0 == nth_of(store, at as int, k, ids));
        }
    }
    assert(targets(after) =~= targets(done) + targets(part));
}

/// The bytes of the `len` targets a memory lent from `at` spell the targets there.
proof fn lemma_lent<M: Memory>(store: &Store<M>, at: int, len: int, words: Seq<u8>, ids: Ids)
    requires
        0 <= len,
        0 <= at,
        words == bytes_of(store.owned(), at as nat, ids.off(len) as nat),
    ensures
        ids.all(words) == run_of(store, at, len, ids),
{
    assert forall|k: int| 0 <= k < len implies #[trigger] ids.all(words)[k] == run_of(store, at, len, ids)[k] by {
        assert(words.subrange(ids.off(k), ids.off(k) + ids.size())
            =~= bytes_of(store.owned(), (at + ids.off(k)) as nat, ids.size() as nat));
    }
    assert(ids.all(words) =~= run_of(store, at, len, ids));
}

/// The bytes of a chunk's `len` targets in the buffer `buf` spell the chunk's targets.
proof fn lemma_chunk(buf: Seq<u8>, len: int, ids: Ids)
    requires
        0 <= len,
        ids.off(len) <= PAGE,
        buf.len() == BUFFER,
    ensures
        ids.all(buf.subrange(TARGETS as int, TARGETS + ids.off(len))) == chunk_targets(buf, len, ids),
{
    let words = buf.subrange(TARGETS as int, TARGETS + ids.off(len));
    assert forall|k: int| 0 <= k < len implies #[trigger] ids.all(words)[k] == target_at(buf, k, ids) by {
        assert(words.subrange(ids.off(k), ids.off(k) + ids.size())
            =~= buf.subrange(TARGETS + ids.off(k), TARGETS + ids.off(k) + ids.size()));
    }
    assert(ids.all(words) =~= chunk_targets(buf, len, ids));
}

/// The `len` targets read from `at` into the buffer `buf` spell the targets there.
proof fn lemma_read_words<M: Memory>(store: &Store<M>, buf: Seq<u8>, at: int, len: int, words: Seq<u8>, ids: Ids)
    requires
        0 <= len,
        ids.off(len) <= PAGE,
        buf.len() == BUFFER,
        words == buf.subrange(TARGETS as int, TARGETS + ids.off(len)),
        forall|k: int| 0 <= k < len ==> #[trigger] target_at(buf, k, ids) == nth_of(store, at, k, ids),
    ensures
        ids.all(words) == run_of(store, at, len, ids),
{
    lemma_chunk(buf, len, ids);
    assert(chunk_targets(buf, len, ids) =~= run_of(store, at, len, ids));
}

/// The targets of `done` and then of a chunk of `len` read from `buf` are the targets of the
/// edges it extends `done` to.
proof fn lemma_extended(buf: Seq<u8>, done: Seq<(u32, Seq<u8>)>, after: Seq<(u32, Seq<u8>)>, len: int, values: Values, ids: Ids)
    requires
        0 <= len,
        extended(buf, done, after, len, values, ids),
    ensures
        targets(after) == targets(done) + chunk_targets(buf, len, ids),
{
    let part = after.skip(done.len() as int);
    assert forall|k: int| 0 <= k < len implies #[trigger] target_at(buf, k, ids) == after[done.len() + k].0 by {
        assert(part[k] == after[done.len() + k]);
    }
    assert forall|k: int| 0 <= k < done.len() implies #[trigger] after[k] == done[k] by {
        assert(after.take(done.len() as int)[k] == after[k]);
    }
    assert(targets(after) =~= targets(done) + chunk_targets(buf, len, ids));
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
proof fn lemma_whole_chunk(buf: Seq<u8>, edges: Seq<(u32, Seq<u8>)>, values: Values, ids: Ids)
    requires
        sorted(edges),
        holds_part(buf, edges, values, ids),
    ensures
        extended(buf, Seq::empty(), edges, edges.len() as int, values, ids),
        ascends(buf, edges.len() as int, ids),
        between(buf, edges.len() as int, 0, u32::MAX as int, ids),
{
    assert(edges.skip(0) =~= edges);
    assert(edges.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
    lemma_sorted_chunk(buf, edges, ids);
}

/// A chunk that holds a sorted run of edges ascends throughout.
proof fn lemma_sorted_chunk(buf: Seq<u8>, edges: Seq<(u32, Seq<u8>)>, ids: Ids)
    requires
        sorted(edges),
        forall|k: int| 0 <= k < edges.len() ==> #[trigger] target_at(buf, k, ids) == edges[k].0,
    ensures
        ascends(buf, edges.len() as int, ids),
        between(buf, edges.len() as int, 0, u32::MAX as int, ids),
{
    assert forall|a: int, b: int| 0 <= a <= b < edges.len() implies #[trigger] target_at(buf, a, ids) <= #[trigger] target_at(buf, b, ids) by {
        assert(target_at(buf, a, ids) == edges[a].0);
        assert(target_at(buf, b, ids) == edges[b].0);
    }
}

/// The targets of a hub's leaf `pos` in the read buffer `buf` ascend in its sorted part and
/// lie between its fence and the next leaf's.
proof fn lemma_leaf_order<M: Memory>(store: &Store<M>, hub: (int, int, int), pos: int, buf: Seq<u8>)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        0 <= pos < hub_leaves(store, hub.0).len(),
        forall|k: int| 0 <= k < leaf_edges(store, hub_leaves(store, hub.0)[pos], hub.2).len()
            ==> #[trigger] target_at(buf, k, hub_leaves(store, hub.0)[pos].ids) == leaf_edges(store, hub_leaves(store, hub.0)[pos], hub.2)[k].0,
    ensures
        ({
            let e = hub_leaves(store, hub.0)[pos];
            let fences = hub_fences(store, hub.0);
            let high = if pos + 1 < fences.len() { fences[pos + 1] as int } else { u32::MAX as int };
            &&& ascends(buf, e.sorted as int, e.ids)
            &&& fences[pos] <= high
            &&& between(buf, e.sorted + e.tail, fences[pos] as int, high, e.ids)
        }),
{
    let (top, w) = (hub.0, hub.2);
    let e = hub_leaves(store, top)[pos];
    let edges = leaf_edges(store, e, w);
    let fences = hub_fences(store, top);
    let leaves = hub_targets(store, top, w);
    assert(leaf_ok(store, e, w));
    lemma_leaf_word(store, e, w);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] target_at(buf, a, e.ids) <= #[trigger] target_at(buf, b, e.ids) by {
        assert(target_at(buf, a, e.ids) == edges[a].0);
        assert(target_at(buf, b, e.ids) == edges[b].0);
        assert(nth_of(store, e.leaf as int, a, e.ids) <= nth_of(store, e.leaf as int, b, e.ids));
    }
    assert(leaves[pos] == edges.map_values(|x: (u32, Seq<u8>)| x.0));
    assert forall|k: int| 0 <= k < e.sorted + e.tail implies {
        let high = if pos + 1 < fences.len() { fences[pos + 1] as int } else { u32::MAX as int };
        fences[pos] <= #[trigger] target_at(buf, k, e.ids) <= high
    } by {
        assert(target_at(buf, k, e.ids) == edges[k].0);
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
proof fn lemma_run_read<M: Memory>(store: &Store<M>, buf: Seq<u8>, arrays: (u64, u64), from: u64, count: int, width: int, values: Values, ids: Ids)
    requires
        0 <= count,
        values.wide(width),
        values is Read ==> from == arrays.1,
        forall|k: int| 0 <= k < count ==> {
            &&& #[trigger] target_at(buf, k, ids) == nth_of(store, arrays.0 as int, k, ids)
            &&& value_read(buf, k, values,
                bytes_of(store.owned(), (from + values.size() * k) as nat, values.size() as nat))
        },
    ensures
        holds_part(buf, run_edges(store, arrays, count, width, ids), values, ids),
{
    let edges = run_edges(store, arrays, count, width, ids);
    assert forall|k: int| 0 <= k < edges.len() implies {
        &&& #[trigger] target_at(buf, k, ids) == edges[k].0
        &&& value_read(buf, k, values, edges[k].1)
    } by {
        assert(target_at(buf, k, ids) == nth_of(store, arrays.0 as int, k, ids));
    }
}


/// An inline bucket whose head `bytes` hold, in a slot of `size`: its edges are the words after
/// the head's name and the values after the room for them, rising by target.
pub(crate) proof fn lemma_head_bytes<M: Memory>(store: &Store<M>, node: int, b: Bucket, width: Width, bytes: Seq<u8>, size: u8)
    requires
        b.ok(store, node, width),
        b.place_of().slot_of().size() == size,
        b.head_of().written(super::Slot::Fit(size), bytes),
        b.head_of().is_inline(),
    ensures
        ({
            let (e, n, w) = (b.edges_in(store, width), b.head_of().count_spec() as int, width.size() as int);
            let ids = b.head_of().ids_spec();
            let at = super::NAME + super::Slot::Fit(size).values_at(w, ids);
            &&& e.len() == n
            &&& super::NAME <= size <= super::FULL
            &&& 0 <= w <= 32
            &&& n * (ids.size() + w) <= 20
            &&& super::NAME + ids.off(n) <= size
            &&& super::NAME + ids.off(n) <= at
            &&& at + n * w <= size
            &&& forall|k: int| 0 <= k < n ==> #[trigger] e[k]
                == (ids.word(window(bytes, super::NAME + ids.off(k), ids.size())), bytes.subrange(at + w * k, at + w * k + w))
                && fits(bytes, super::NAME + ids.off(k), ids.size())
            &&& forall|i: int, j: int| 0 <= i <= j < n ==> #[trigger] e[i].0 <= #[trigger] e[j].0
        }),
{
    let slot = super::Slot::Fit(size);
    let head = b.head_of();
    b.lemma_model(store, node, width);
    b.lemma_ok(store, node, width);
    super::model::lemma_values_wide(store, node, b, width);
    super::lemma_fitted(head, b.place_of().slot_of());
    head.lemma_sized(b.place_of().slot_of(), slot, bytes);
    head.lemma_inline(slot, width);
    head.lemma_count_tier();
    head.lemma_inline_written(slot, bytes);
    if let Tier::Inline { count, ids, data } = head.tier {
        let (n, w) = (count as int, width.size() as int);
        let values = slot.values_at(w, ids);
        slot.lemma_room(n, w, ids);
        let targets = data@.subrange(0, ids.off(n));
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (ids.size() + w) <= 20, 0 <= w, 0 <= n, 0 <= ids.size();
        let e = b.edges_in(store, width);
        assert(n * (ids.size() + w) <= slot.room());
        assert forall|k: int| 0 <= k < n implies #[trigger] e[k]
            == (ids.word(window(bytes, super::NAME + ids.off(k), ids.size())), bytes.subrange(super::NAME + values + w * k, super::NAME + values + w * k + w))
            && fits(bytes, super::NAME + ids.off(k), ids.size()) by {
            assert(w * k + w <= n * w && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(ids.off(k) + ids.size() <= ids.off(n));
            assert forall|j: int| 0 <= j < ids.size() implies #[trigger] window(bytes, super::NAME + ids.off(k), ids.size())[j]
                == targets.subrange(ids.off(k), ids.off(k) + ids.size())[j] by {
                assert(bytes[3 + (ids.off(k) + j)] == data@[ids.off(k) + j]);
            }
            assert(window(bytes, super::NAME + ids.off(k), ids.size()) =~= targets.subrange(ids.off(k), ids.off(k) + ids.size()));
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

/// Reads the `count` targets at `run.0.0` into the read buffer, and their values at
/// `run.0.1` when `values` wants them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        old(buffer)@.len() == BUFFER,
        store.owns(run.0.0 as int, run.1.off(count as int)),
        run.1.off(count as int) <= PAGE,
        values matches Values::Read(w) ==> store.owns(run.0.1 as int, w * count) && w * count <= PAGE,
    ensures
        final(buffer)@.len() == BUFFER,
        final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int),
        forall|k: int| 0 <= k < count ==> {
            &&& #[trigger] target_at(final(buffer)@, k, run.1) == nth_of(store, run.0.0 as int, k, run.1)
            &&& value_read(final(buffer)@, k, values,
                bytes_of(store.owned(), (run.0.1 + values.size() * k) as nat, values.size() as nat))
        },
))]
#[expect(clippy::collapsible_if, reason = "Verus has no let chains")]
fn read_run<M: Memory>(
    store: &Store<M>,
    run: ((u64, u64), Ids),
    count: usize,
    values: Values,
    buffer: &mut Vec<u8>,
) {
    let (arrays, ids) = run;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost head = buffer@.subrange(0, TARGETS as int);
    }
    let (targets, rest) = chunk_areas(buffer);
    if let Some(part) = targets.get_mut(..ids.span(count)) {
        store.read(arrays.0, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(targets@.subrange(0, ids.off(count as int)) == part@);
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
            &&& #[trigger] target_at(buf, k, ids) == nth_of(store, arrays.0 as int, k, ids)
            &&& value_read(buf, k, values,
                bytes_of(store.owned(), (arrays.1 + values.size() * k) as nat, values.size() as nat))
        } by {
            assert(buf.subrange(TARGETS + ids.off(k), TARGETS + ids.off(k) + ids.size())
                =~= bytes_of(store.owned(), (arrays.0 + ids.off(k)) as nat, ids.size() as nat));
            if let Values::Read(w) = values {
                assert(w * k + w <= w * count && 0 <= w * k) by (nonlinear_arith)
                    requires 0 <= k < count, 0 <= w;
                assert(value_at(buf, k, w as int) =~= bytes_of(store.owned(), (arrays.1 + w * k) as nat, w as nat));
            }
        }
        assert(buffer@ =~= buf);
        assert forall|k: int| 0 <= k < count implies #[trigger] value_read(buffer@, k, values,
                bytes_of(store.owned(), (arrays.1 + values.size() * k) as nat, values.size() as nat)) by {
            assert(target_at(buf, k, ids) == nth_of(store, arrays.0 as int, k, ids));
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
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that the edges are handed out in order"
)]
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
                lemma_spotted(store, spot.at as int, done, cursor.done(store, width), spot.len as int, spot.ids);
                assert(log0 + targets(done) + run_of(store, spot.at as int, spot.len as int, spot.ids)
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
            i <= chunk.len <= 2048,
            chunk.ids.off(chunk.len as int) <= PAGE,
            buffer@.len() == BUFFER,
            log@ == log0 + targets(done) + Seq::new(i as nat, |k: int| target_at(buffer@, k, chunk.ids)),
            forall|t: NodeId| call_requires(*f, (t,)),
        decreases chunk.len - i,
        ))]
        while i < chunk.len {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_chunk(buffer@, chunk.len as int, chunk.ids);
            }
            let t = chunk.targets(buffer.as_slice()).key(i);
            f(NodeId::new(t));
            #[cfg(verus_keep_ghost)]
            proof! {
                *log = Ghost(log@.push(t));
                assert(Seq::new((i + 1) as nat, |k: int| target_at(buffer@, k, chunk.ids))
                    =~= Seq::new(i as nat, |k: int| target_at(buffer@, k, chunk.ids)).push(t));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_extended(buffer@, done, cursor.done(store, width), chunk.len as int, Values::Skip, chunk.ids);
            assert(log0 + targets(done) + chunk_targets(buffer@, chunk.len as int, chunk.ids)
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
    // Room for the edges the head counts, but no more than the memory could hold at two bytes
    // each: in a memory opened on trust that is not well formed the count can be any.
    let count = bucket.count();
    let most = store.backed_len() / 2;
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
                lemma_spotted(store, spot.at as int, done, cursor.done(store, width), spot.len as int, spot.ids);
                assert(out0 + targets(done) + run_of(store, spot.at as int, spot.len as int, spot.ids)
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
            lemma_extended(buffer@, done, cursor.done(store, width), chunk.len as int, Values::Skip, chunk.ids);
        }
        copy_targets(out, buffer.as_slice(), chunk);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(out0 + targets(done) + chunk_targets(buffer@, chunk.len as int, chunk.ids)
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
            lemma_extended(buffer@, done, cursor.done(store, width), chunk.len as int, Values::Skip, chunk.ids);
            cursor.lemma_done_bounded(store, node, width, buffer@);
            assert(out@.len() == numbers(out@).len());
        }
        append_sorted(out, buffer.as_slice(), chunk, &mut room, &mut spare);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_sorted_step((prev, numbers(out@)), (base, out0), (floor, cursor.floor(store)), chunk_targets(buf, chunk.len as int, chunk.ids));
            broadcast use vstd::seq_lib::lemma_multiset_commutative;
            assert(targets(cursor.done(store, width)).to_multiset()
                == targets(done).to_multiset().add(chunk_targets(buf, chunk.len as int, chunk.ids).to_multiset()));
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
                visit_chunk(bytes, chunk, 4, sink);
            }
            8 => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part));
                visit_chunk(bytes, chunk, 8, sink);
            }
            16 => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part));
                visit_chunk(bytes, chunk, 16, sink);
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(part));
                visit_chunk(bytes, chunk, width, sink);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(after =~= done + part);
            assert(log0 + done + part =~= log0 + after);
        }
    }
}

/// Hands `sink` each of the chunk's targets in the read buffer and its value, of
/// `width` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>
    requires
        old(sink).ok(),
        bytes@.len() == BUFFER,
        chunk.len <= 2048,
        VALUES + width * chunk.len <= BUFFER,
        width <= 32,
        chunk.ids.off(chunk.len as int) <= PAGE,
        part.len() == chunk.len,
        holds_part(bytes@, part, Values::Read(width), chunk.ids),
    ensures
        final(sink).ok(),
        final(sink)@ == old(sink)@ + part,
))]
#[expect(
    clippy::inline_always,
    reason = "each width's walk is laid out with the width known"
)]
#[inline(always)]
fn visit_chunk(bytes: &[u8], chunk: Chunk, width: usize, sink: &mut impl Sink) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = sink@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(width * chunk.len >= 0 && width * 0 == 0) by (nonlinear_arith)
            requires width >= 0, chunk.len >= 0;
    }
    let mut targets = chunk.targets(bytes);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(targets@ =~= targets@.skip(0));
    }
    let mut values = le::slice(bytes, VALUES, width * chunk.len);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut i: int = 0;
    }
    // Bound: slice: the chunk's entries lie in `bytes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        sink.ok(),
        0 <= i <= chunk.len <= 2048,
        VALUES + width * chunk.len <= BUFFER,
        width <= 32,
        bytes@.len() == BUFFER,
        part.len() == chunk.len,
        holds_part(bytes@, part, Values::Read(width), chunk.ids),
        targets@ == chunk_targets(bytes@, chunk.len as int, chunk.ids).skip(i),
        values@ == bytes@.subrange(VALUES + width * i, VALUES + width * chunk.len),
        sink@ == log0 + part.take(i),
    ensures
        i == chunk.len,
        sink@ == log0 + part.take(i),
    decreases chunk.len - i,
    ))]
    #[expect(clippy::while_let_loop, reason = "Verus has no while let")]
    loop {
        let Some((t, rest)) = targets.split_first() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if i < chunk.len {
                    assert(targets@.len() == chunk.len - i);
                    assert(false);
                }
            }
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(width * i + width <= width * chunk.len) by (nonlinear_arith)
                requires i < chunk.len, width >= 0;
            assert(width * (i + 1) == width * i + width) by (nonlinear_arith);
        }
        let (value, others) = le::split(values, width);
        sink.take(NodeId::new(t), value);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(target_at(bytes@, i, chunk.ids) == t);
            assert(value_read(bytes@, i, Values::Read(width), part[i].1));
            assert(value@ =~= value_at(bytes@, i, width as int));
            assert(part[i] == (t, value@));
            assert(part.take(i + 1) =~= part.take(i).push(part[i]));
            assert(rest@ =~= chunk_targets(bytes@, chunk.len as int, chunk.ids).skip(i + 1));
            assert(others@ =~= bytes@.subrange(VALUES + width * (i + 1), VALUES + width * chunk.len));
            i = i + 1;
        }
        targets = rest;
        values = others;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(part.take(chunk.len as int) =~= part);
    }
}

/// Appends a chunk's `targets`, which ascend, to `out`: what [`append_sorted`] does for a chunk
/// with no tail, without the room a tail's sorting takes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        ordered(targets@),
        old(out)@.len() + targets@.len() <= usize::MAX,
    ensures
        final(out)@.len() == old(out)@.len() + targets@.len(),
        numbers(final(out)@).take(old(out)@.len() as int) == numbers(old(out)@),
        ordered(numbers(final(out)@).skip(old(out)@.len() as int)),
        numbers(final(out)@).skip(old(out)@.len() as int).to_multiset()
            == targets@.to_multiset(),
))]
fn append_whole(out: &mut Vec<NodeId>, targets: Targets<'_>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out0 = numbers(out@);
        let ghost base = out@.len() as int;
    }
    append_words(out, targets);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(numbers(out@).take(base) =~= out0);
        assert(numbers(out@).skip(base) =~= targets@);
    }
}

/// Appends the targets of the chunk in the read buffer to `out` in ascending order; the
/// first `sorted` already ascend, and `room` and `spare` give room to sort the rest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        buffer@.len() == BUFFER,
        chunk.ids.off(chunk.len as int) <= PAGE,
        chunk.sorted <= chunk.len,
        chunk.len - chunk.sorted <= TAIL_ROOM,
        ascends(buffer@, chunk.sorted as int, chunk.ids),
        old(out)@.len() + chunk.len <= usize::MAX,
    ensures
        final(out)@.len() == old(out)@.len() + chunk.len,
        numbers(final(out)@).take(old(out)@.len() as int) == numbers(old(out)@),
        ordered(numbers(final(out)@).skip(old(out)@.len() as int)),
        numbers(final(out)@).skip(old(out)@.len() as int).to_multiset()
            == chunk_targets(buffer@, chunk.len as int, chunk.ids).to_multiset(),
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
        let ghost all = chunk_targets(buf, n as int, chunk.ids);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
    }
    if sorted == n {
        let all = chunk.targets(buffer);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ordered(all@)) by {
                assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] all@[a] <= #[trigger] all@[b] by {
                    assert(target_at(buf, a, chunk.ids) <= target_at(buf, b, chunk.ids));
                }
            }
        }
        append_whole(out, all);
        return;
    }
    let words = chunk.targets(buffer);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < n implies #[trigger] merge::key_of(words@, i) == all[i] by {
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
spec fn sorted_part(words: Seq<u32>, sorted: int) -> Seq<u32> {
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
spec fn merging(words: Seq<u32>, run: (int, int), tail: Seq<(u32, usize)>, j: int, done: Seq<NodeId>, src: Seq<u32>, room: int) -> bool {
    &&& 0 <= run.1 <= run.0
    &&& 0 <= j <= tail.len()
    &&& run.0 <= words.len()
    &&& done.len() == run.1 + j
    &&& room == run.0 + tail.len() - done.len()
    &&& src == words.subrange(run.1, run.0)
    &&& forall|x: int, y: int| 0 <= x <= y < run.0 ==> #[trigger] merge::key_of(words, x) <= #[trigger] merge::key_of(words, y)
    &&& merge::by_target(tail, 0, tail.len() as int)
    &&& ordered(numbers(done))
    &&& numbers(done).to_multiset() == sorted_part(words, run.0).take(run.1).to_multiset()
        .add(tail_part(tail).take(j).to_multiset())
    &&& done.len() > 0 && run.1 < run.0 ==> numbers(done).last() <= merge::key_of(words, run.1)
    &&& done.len() > 0 && j < tail.len() ==> numbers(done).last() <= tail[j].0
}

/// The targets left in `src` are those of `words` from `run.1`, ascending.
proof fn lemma_merging_src(words: Seq<u32>, run: (int, int), src: Seq<u32>)
    requires
        0 <= run.1 <= run.0,
        run.0 <= words.len(),
        src == words.subrange(run.1, run.0),
    ensures
        forall|p: int| 0 <= p < run.0 - run.1 ==> #[trigger] merge::key_of(src, p) == merge::key_of(words, run.1 + p),
{
    assert forall|p: int| 0 <= p < run.0 - run.1 implies #[trigger] merge::key_of(src, p) == merge::key_of(words, run.1 + p) by {
    }
}

/// Before tail target `j` goes in: the targets left ascend, and there is room for all of them
/// and it.
proof fn lemma_merging_run(words: Seq<u32>, run: (int, int), tail: Seq<(u32, usize)>, j: int, done: Seq<NodeId>, src: Seq<u32>, room: int)
    requires
        merging(words, run, tail, j, done, src, room),
        j < tail.len(),
    ensures
        src.len() == run.0 - run.1,
        room >= run.0 - run.1 + 1,
        merge::ascending(src, 0, run.0 - run.1),
{
    lemma_merging_src(words, run, src);
    assert forall|x: int, y: int| 0 <= x <= y < run.0 - run.1 implies #[trigger] merge::key_of(src, x) <= #[trigger] merge::key_of(src, y) by {
        assert(merge::key_of(words, run.1 + x) <= merge::key_of(words, run.1 + y));
    }
}

/// After the sorted targets not above tail target `j` and then it went in, the merge goes on.
proof fn lemma_merged_run(words: Seq<u32>, run: (int, int), tail: Seq<(u32, usize)>, j: int, put: (Seq<NodeId>, Seq<NodeId>), src: Seq<u32>, at: (int, int))
    requires
        merging(words, run, tail, j, put.0, src, at.1),
        j < tail.len(),
        0 <= at.0 <= run.0 - run.1,
        forall|p: int| 0 <= p < at.0 ==> #[trigger] merge::key_of(src, p) <= tail[j].0,
        at.0 < run.0 - run.1 ==> merge::key_of(src, at.0) > tail[j].0,
        put.1.len() == at.0 + 1,
        forall|k: int| 0 <= k < at.0 ==> (#[trigger] put.1[k]).number() == src[k],
        put.1[at.0].number() == tail[j].0,
    ensures
        merging(words, (run.0, run.1 + at.0), tail, j + 1, put.0 + put.1, src.subrange(at.0, src.len() as int), at.1 - at.0 - 1),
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
        assert(merge::key_of(src, k) == merge::key_of(words, i + k));
    }
    assert(got.subrange(0, r) =~= a.subrange(i, i + r));
    assert(got =~= a.subrange(i, i + r).push(x));
    let now = numbers(done + added);
    assert(now =~= numbers(done) + got);
    assert(src.subrange(r, src.len() as int) =~= words.subrange(i + r, s));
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
proof fn lemma_merging_rest(words: Seq<u32>, run: (int, int), tail: Seq<(u32, usize)>, done: Seq<NodeId>, src: Seq<u32>, room: int)
    requires
        merging(words, run, tail, tail.len() as int, done, src, room),
    ensures
        src.len() == room,
{
}

/// The sorted targets left, after the rest, finish the merge.
proof fn lemma_merged_rest(words: Seq<u32>, run: (int, int), tail: Seq<(u32, usize)>, put: (Seq<NodeId>, Seq<NodeId>), src: Seq<u32>)
    requires
        merging(words, run, tail, tail.len() as int, put.0, src, put.1.len() as int),
        forall|k: int| 0 <= k < put.1.len() ==> (#[trigger] put.1[k]).number() == src[k],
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
        assert(merge::key_of(src, k) == merge::key_of(words, i + k));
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
proof fn lemma_merged_chunk(words: Seq<u32>, run: (int, int), tail: Seq<(u32, usize)>, all: Seq<u32>)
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
        sorted <= words@.len(),
        sorted < usize::MAX,
        tail@.len() <= TAIL_ROOM,
        forall|a: int, b: int| 0 <= a <= b < sorted ==> #[trigger] merge::key_of(words@, a) <= #[trigger] merge::key_of(words@, b),
        merge::by_target(tail@, 0, tail@.len() as int),
    ensures
        final(room)@.len() == old(room)@.len(),
        ordered(numbers(final(room)@)),
        numbers(final(room)@).to_multiset() == Seq::new(sorted as nat, |i: int| merge::key_of(words@, i)).to_multiset()
            .add(tail@.map_values(|e: (u32, usize)| e.0).to_multiset()),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn merge_into(room: &mut [NodeId], words: Targets<'_>, sorted: usize, tail: &[(u32, usize)]) {
    let t = tail.len();
    let mut j = 0;
    #[cfg(verus_keep_ghost)]
    let _len = words.len();
    let mut src = words.part(0, sorted);
    let stride = sorted / (t + 1) + 1;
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
        assert(src@ =~= words@.subrange(0, sorted as int));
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
            stride >= 1,
        decreases t - j,
    ))]
    while j < t {
        let x = tail[j].0;
        let left = src.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = done;
            let ghost room0 = dst@.len() as int;
            let ghost src0 = src@;
            lemma_merging_run(words@, (sorted as int, i), tail@, j as int, done, src@, room0);
        }
        let r = merge::gallop_from(src, (0, left), x, stride);
        let (run, others) = (src.part(0, r), src.part(r, left - r));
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
            assert forall|k: int| 0 <= k < r implies (#[trigger] added[k]).number() == src0[k] by {
                assert(run@[k] == src0[k]);
            }
            lemma_merged_run(words@, (sorted as int, i), tail@, j as int, (before, added), src0, (r as int, room0));
            assert(others@ =~= src0.subrange(r as int, src0.len() as int));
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

/// Appends the targets of the chunk in the read buffer to `out`, as they are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        buffer@.len() == BUFFER,
        chunk.ids.off(chunk.len as int) <= PAGE,
    ensures
        final(out)@ == old(out)@ + chunk_targets(buffer@, chunk.len as int, chunk.ids),
))]
fn copy_targets(out: &mut Neighbors, buffer: &[u8], chunk: Chunk) {
    out.append(chunk.targets(buffer));
}

/// Appends the targets `words` to `out`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(out)@.len() + words@.len() <= usize::MAX,
    ensures
        numbers(final(out)@) == numbers(old(out)@) + words@,
))]
fn append_words(out: &mut Vec<NodeId>, words: Targets<'_>) {
    let n = words.len();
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
        let want = numbers(old(out)@) + words@;
        assert forall|k: int| 0 <= k < got.len() implies got[k] == want[k] by {}
        assert(got =~= want);
    }
}

/// Writes `words` into `room` as nodes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        words@.len() == old(room)@.len(),
    ensures
        final(room)@.len() == old(room)@.len(),
        forall|k: int| 0 <= k < old(room)@.len() ==> (#[trigger] final(room)@[k]).number() == words@[k],
))]
fn nodes_of(room: &mut [NodeId], words: Targets<'_>) {
    let (bytes, ids) = words.parts();
    match ids {
        Ids::Short => nodes_in(room, Targets::new(bytes, Ids::Short)),
        Ids::Long => nodes_in(room, Targets::new(bytes, Ids::Long)),
    }
}

/// Writes the targets `words` into `room` as nodes.
///
/// Both are walked off the front, which the compiler lays out without a bounds check per target.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        words@.len() == old(room)@.len(),
    ensures
        final(room)@.len() == old(room)@.len(),
        forall|k: int| 0 <= k < old(room)@.len() ==> (#[trigger] final(room)@[k]).number() == words@[k],
))]
#[expect(
    clippy::while_let_loop,
    reason = "the exit needs a proof step, which a `while let` has no place for"
)]
#[expect(
    clippy::inline_always,
    reason = "each width of targets has its loop laid out with the width known"
)]
#[inline(always)]
fn nodes_in(room: &mut [NodeId], words: Targets<'_>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut done: Seq<NodeId> = Seq::empty();
        let ghost whole = words@;
    }
    let mut dst = room;
    let mut src = words;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(src@ =~= whole.skip(0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            whole.len() == done.len() + dst@.len(),
            src@ == whole.skip(done.len() as int),
            forall|k: int| 0 <= k < done.len()
                ==> (#[trigger] done[k]).number() == whole[k],
            final(room)@ == done + final(dst)@,
        ensures
            final(room)@ == done,
            done.len() == whole.len(),
            forall|k: int| 0 <= k < done.len()
                ==> (#[trigger] done[k]).number() == whole[k],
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
        let Some((number, tail)) = src.split_first() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            break;
        };
        let id = NodeId::new(number);
        *slot = id;
        #[cfg(verus_keep_ghost)]
        proof! {
            let k = done.len() as int;
            let prev = done;
            done = done.push(id);
            assert forall|j: int| 0 <= j < done.len()
                implies (#[trigger] done[j]).number() == whole[j] by {
                if j < k {
                    assert(done[j] == prev[j]);
                }
            }
            assert(tail@ =~= whole.skip(done.len() as int));
        }
        dst = rest;
        src = tail;
    }
}
