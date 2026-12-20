//! A walk back through a hub's leaves, from the last one a read down from a target ends in to
//! the first: a [`Cursor`] whose position falls, leaf by leaf and directory by directory.

#[cfg(verus_keep_ghost)]
use super::super::cursor::lemma_leaf_edges_order;
#[cfg(verus_keep_ghost)]
use super::super::*;
use super::super::{BUFFER, Cursor};
use crate::bucket::hub::{self, Entry};
use crate::bucket::{Bucket, Tier, index};
use crate::store::memory::Memory;
use crate::store::{Store, le};
use alloc::vec::Vec;

/// A walk back through a hub's leaves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(in crate::bucket::read) struct Back {
    /// Where the walk stands: the leaves before its position are those it has yet to step to.
    /// Its fuel covers the hub's leaves and is not spent.
    pub(in crate::bucket::read) cursor: Cursor,
    /// How many more leaves the walk may step to: as many as the memory has pages, which a
    /// well-formed hub's leaves never outnumber.
    pub(in crate::bucket::read) steps: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Back {
    /// The bucket walked.
    pub(in crate::bucket::read) open spec fn bucket(self) -> Bucket {
        self.cursor.bucket
    }

    /// The hub's top.
    pub(in crate::bucket::read) open spec fn top(self) -> int {
        self.cursor.top()
    }

    /// How many of the hub's leaves are before the walk's position: those it has yet to step to.
    pub(in crate::bucket::read) open spec fn pos<M: Memory>(self, store: &Store<M>) -> int {
        self.cursor.pos(store)
    }

    /// The walk is through a right hub of node `node`, with values of `width`, and the read
    /// buffer `buf` holds its directory's entries.
    pub(in crate::bucket::read) open spec fn wf<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>) -> bool {
        &&& self.cursor.wf(store, node, width, buf)
        &&& self.cursor.bucket.head_of().tier is Hub
        &&& self.cursor.fuel >= hub_leaves(store, self.top()).len()
        &&& self.steps >= self.pos(store)
    }

    /// The edges of the leaves the walk has yet to step to, in order.
    pub(in crate::bucket::read) open spec fn left<M: Memory>(self, store: &Store<M>, width: Width) -> Seq<(u32, Seq<u8>)> {
        leaf_runs(store, self.top(), width.size() as int).take(self.pos(store)).flatten()
    }

    /// No target the walk has yet to step to is above this: the fence of the leaf at its
    /// position, or the largest target past the last leaf.
    pub(in crate::bucket::read) open spec fn ceiling<M: Memory>(self, store: &Store<M>) -> int {
        let fences = hub_fences(store, self.top());
        if self.pos(store) < fences.len() { fences[self.pos(store)] as int } else { u32::MAX as int }
    }
}

/// Every edge of the runs from `p` on, flattened, has a target above `high` when every edge of
/// each of them does.
proof fn lemma_runs_beyond(runs: Seq<Seq<(u32, Seq<u8>)>>, p: int, high: int)
    requires
        0 <= p <= runs.len(),
        forall|k: int, j: int| p <= k < runs.len() && 0 <= j < runs[k].len() ==> #[trigger] runs[k][j].0 > high,
    ensures
        forall|i: int| 0 <= i < runs.skip(p).flatten().len() ==> #[trigger] runs.skip(p).flatten()[i].0 > high,
    decreases runs.len() - p,
{
    if p < runs.len() {
        lemma_runs_beyond(runs, p + 1, high);
        assert(runs.skip(p).drop_first() =~= runs.skip(p + 1));
        assert(runs.skip(p)[0] == runs[p]);
        assert(runs.skip(p).flatten() == runs[p] + runs.skip(p + 1).flatten());
        assert forall|i: int| 0 <= i < runs.skip(p).flatten().len() implies #[trigger] runs.skip(p).flatten()[i].0 > high by {
            if i >= runs[p].len() {
                assert(runs.skip(p).flatten()[i] == runs.skip(p + 1).flatten()[i - runs[p].len()]);
            }
        }
    } else {
        assert(runs.skip(p) =~= Seq::<Seq<(u32, Seq<u8>)>>::empty());
    }
}

/// No edge of a hub's first `p` leaves is above the fence of leaf `p`, or, past the last leaf,
/// above the largest target.
proof fn lemma_flat_below<M: Memory>(store: &Store<M>, hub: (int, int, int), p: int)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        0 <= p <= hub_leaves(store, hub.0).len(),
    ensures
        ({
            let flat = leaf_runs(store, hub.0, hub.2).take(p).flatten();
            let fences = hub_fences(store, hub.0);
            let c = if p < fences.len() { fences[p] as int } else { u32::MAX as int };
            forall|i: int| 0 <= i < flat.len() ==> #[trigger] flat[i].0 <= c
        }),
    decreases p,
{
    let runs = leaf_runs(store, hub.0, hub.2);
    if p > 0 {
        lemma_flat_below(store, hub, p - 1);
        lemma_runs_push(store, hub.0, hub.2, p - 1);
        lemma_leaf_edges_order(store, hub, p - 1);
        let prev = runs.take(p - 1).flatten();
        let edges = leaf_edges(store, hub_leaves(store, hub.0)[p - 1], hub.2);
        let flat = runs.take(p).flatten();
        assert forall|i: int| 0 <= i < flat.len() implies #[trigger] flat[i].0
            <= if p < hub_fences(store, hub.0).len() { hub_fences(store, hub.0)[p] as int } else { u32::MAX as int } by {
            if i < prev.len() {
                assert(flat[i] == prev[i]);
            } else {
                assert(flat[i] == edges[i - prev.len()]);
            }
        }
    } else {
        assert(runs.take(0) =~= Seq::<Seq<(u32, Seq<u8>)>>::empty());
    }
}

impl Back {
    /// No edge the walk has yet to step to is above its ceiling.
    pub(in crate::bucket::read) proof fn lemma_left_below<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
        ensures
            forall|e: (u32, Seq<u8>)| e.0 > self.ceiling(store)
                ==> #[trigger] self.left(store, width).to_multiset().count(e) == 0,
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        self.cursor.lemma_hub(store, node, width, buf);
        let left = self.left(store, width);
        lemma_flat_below(store, (self.top(), self.cursor.hub_count(), width.size() as int), self.pos(store));
        assert forall|e: (u32, Seq<u8>)| e.0 > self.ceiling(store) implies #[trigger] left.to_multiset().count(e) == 0 by {
            if left.contains(e) {
                let i = choose|i: int| 0 <= i < left.len() && left[i] == e;
                assert(left[i].0 <= self.ceiling(store));
            }
        }
    }
}

impl Cursor {
    /// A cursor moved back to the previous directory's root and index (from `prev`, before its
    /// directory's first leaf) stands at the previous directory, which its root lists.
    proof fn lemma_moved_back<M: Memory>(prev: Self, next: Self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            prev.wf(store, node, width, buf),
            prev.bucket.head_of().tier is Hub,
            prev.root > 0 || prev.upper > 0,
            next.bucket == prev.bucket,
            next.fuel == prev.fuel,
            if prev.root > 0 {
                next.page == prev.page && next.root == prev.root - 1 && next.roots == prev.roots
                    && next.upper == prev.upper && next.uppers == prev.uppers
            } else {
                &&& next.upper == prev.upper - 1
                &&& next.uppers == prev.uppers
                &&& next.page == entry_in(store, prev.top(), prev.upper - 1).leaf
                &&& next.roots == count_of(word_of(store, next.page as int))
                &&& next.root == next.roots - 1
            },
        ensures
            next.at(store) == prev.at(store) - 1,
            next.root < next.roots,
            next.upper < next.uppers,
            level_of(word_of(store, next.top())) >= 1,
            next.uppers == roots(store, next.top()).len(),
            next.page == roots(store, next.top())[next.upper as int],
            next.roots == count_of(word_of(store, next.page as int)),
            0 <= next.at(store) < tables(store, next.top()).len(),
            store.owns(entry_spec(next.page as int, next.root as int), ENTRY as int),
            entry_spec(next.page as int, next.root as int) + ENTRY <= u64::MAX,
            entry_in(store, next.page as int, next.root as int).leaf == directory_of(store, next.top(), next.at(store)),
    {
        prev.lemma_hub(store, node, width, buf);
        let (top, count, w) = (prev.top(), prev.hub_count(), width.size() as int);
        lemma_tables(store, top, count, w);
        if level_of(word_of(store, top)) == 0 {
            assert(false);
        }
        lemma_root(store, top, count, w, prev.upper as int);
        if prev.root == 0 {
            lemma_upper(store, top, count, w);
            lemma_root(store, top, count, w, next.upper as int);
            assert(directory_ok(store, next.page as int));
        }
        lemma_root(store, top, count, w, next.upper as int);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Back {
    /// A walk back through `bucket`, a hub, from the leaf a read down from `high` ends in: every
    /// leaf after its position holds only targets above `high`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            bucket_ok(store, node, bucket, width),
            bucket.head_of().tier is Hub,
        ensures
            r.wf(store, node, width, final(buffer)@),
            r.bucket() == bucket,
            ({
                let runs = leaf_runs(store, r.top(), width.size() as int);
                forall|k: int, j: int| r.pos(store) <= k < runs.len() && 0 <= j < runs[k].len()
                    ==> #[trigger] runs[k][j].0 > high
            }),
    ))]
    pub(in crate::bucket::read) fn ending<M: Memory>(
        bucket: Bucket,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
        high: u32,
    ) -> Self {
        if buffer.len() != BUFFER {
            buffer.resize(BUFFER, 0);
        }
        let Tier::Hub { directory: top, .. } = bucket.head.tier else {
            return Self {
                cursor: Cursor::new(bucket, store, buffer),
                steps: 0,
            };
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hub_held(store, bucket.head_of(), width.size() as int));
            bucket.head_of().lemma_count_tier();
            lemma_tables(store, top as int, bucket.head_of().count_spec() as int, width.size() as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(top as int),
            Ghost(bucket.head_of().count_spec() as int),
            Ghost(width.size() as int)
        );
        let fuel = hub::leaves_most(store);
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(bucket.head_of().count_spec() as int),
            Ghost(width.size() as int)
        );
        let landing = hub::land(store, top, high);
        let mut cursor = Cursor {
            bucket,
            leaf: 0,
            leaves: 0,
            directory: landing.directory,
            page: landing.page,
            root: landing.root.0,
            roots: landing.root.1,
            upper: landing.upper.0,
            uppers: landing.upper.1,
            fuel,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(cursor.top() == top as int);
            lemma_directory(store, top as int, bucket.head_of().count_spec() as int, width.size() as int, cursor.at(store));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        cursor.load(store, buffer);
        cursor.leaf = landing.leaf + 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            cursor.lemma_hub(store, node, width, buffer@);
            let w = width.size() as int;
            let runs = leaf_runs(store, top as int, w);
            let fences = hub_fences(store, top as int);
            let leaves = hub_targets(store, top as int, w);
            let pos = cursor.pos(store);
            assert forall|k: int, j: int| pos <= k < runs.len() && 0 <= j < runs[k].len() implies #[trigger] runs[k][j].0 > high by {
                lemma_leaf_edges_order(store, (top as int, cursor.hub_count(), w), k);
                assert(runs[k] == leaf_edges(store, hub_leaves(store, top as int)[k], w));
                assert(fences[k] > high);
            }
        }
        Self {
            cursor,
            steps: fuel,
        }
    }

    /// Steps back to the leaf before the walk's position and returns its entry; none once
    /// before the hub's first leaf.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(self).wf(store, node, width, old(buffer)@),
        ensures
            final(self).wf(store, node, width, final(buffer)@),
            final(self).bucket() == old(self).bucket(),
            r is None ==> old(self).pos(store) == 0 && *final(self) == *old(self),
            r matches Some(e) ==> {
                let edges = leaf_edges(store, e, width.size() as int);
                &&& final(self).pos(store) == old(self).pos(store) - 1
                &&& e == hub_leaves(store, old(self).top())[final(self).pos(store)]
                &&& leaf_ok(store, e, width.size() as int)
                &&& ENTRY * final(self).cursor.leaves <= TARGETS
                &&& old(self).left(store, width) == final(self).left(store, width) + edges
                &&& e.sorted + e.tail == edges.len()
                &&& final(self).ceiling(store) <= old(self).ceiling(store)
                &&& forall|a: int, b: int| 0 <= a <= b < e.sorted ==> #[trigger] edges[a].0 <= #[trigger] edges[b].0
                &&& forall|k: int| 0 <= k < edges.len()
                    ==> final(self).ceiling(store) <= #[trigger] edges[k].0 <= old(self).ceiling(store)
            },
    ))]
    pub(in crate::bucket::read) fn prev_entry<M: Memory>(
        &mut self,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
    ) -> Option<Entry> {
        let Tier::Hub { directory: top, .. } = self.cursor.bucket.head.tier else {
            return None;
        };
        if self.steps == 0 {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pos = self.pos(store);
            let ghost prev = self.cursor;
            self.cursor.lemma_hub(store, node, width, buffer@);
        }
        if self.cursor.leaf == 0 {
            if self.cursor.root > 0 {
                self.cursor.root -= 1;
            } else if self.cursor.upper > 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let (count, w) = (prev.hub_count(), width.size() as int);
                    lemma_tables(store, top as int, count, w);
                    lemma_upper(store, top as int, count, w);
                    lemma_root(store, top as int, count, w, prev.upper - 1);
                }
                self.cursor.upper -= 1;
                self.cursor.page = Entry::read(store, top, self.cursor.upper).leaf;
                let roots = hub::header(store, self.cursor.page).0;
                self.cursor.roots = roots;
                self.cursor.root = roots - 1;
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_tables(store, top as int, prev.hub_count(), width.size() as int);
                }
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                Cursor::lemma_moved_back(prev, self.cursor, store, node, width, buffer@);
            }
            self.cursor.directory = Entry::read(store, self.cursor.page, self.cursor.root).leaf;
            #[cfg(verus_keep_ghost)]
            proof! {
                let (count, w) = (prev.hub_count(), width.size() as int);
                lemma_tables(store, top as int, count, w);
                lemma_directory(store, top as int, count, w, self.cursor.at(store));
                lemma_directory(store, top as int, count, w, prev.at(store));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            self.cursor.load(store, buffer);
            self.cursor.leaf = self.cursor.leaves;
            #[cfg(verus_keep_ghost)]
            proof! {
                self.cursor.lemma_hub(store, node, width, buffer@);
                assert(self.pos(store) == pos);
            }
        }
        self.cursor.leaf -= 1;
        self.steps -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            self.cursor.lemma_hub(store, node, width, buffer@);
            assert(self.pos(store) == pos - 1);
            self.cursor.lemma_entry(store, node, width, buffer@);
        }
        let entry = Entry::decode(le::slice(
            buffer.as_slice(),
            index(self.cursor.leaf) * 12,
            12,
        ));
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            let fences = hub_fences(store, top as int);
            assert(entry == hub_leaves(store, top as int)[pos - 1]);
            lemma_leaf_arrays(store, entry, w);
            lemma_leaf(w, entry.sorted + entry.tail);
            lemma_runs_push(store, top as int, w, pos - 1);
            lemma_leaf_edges_order(store, (top as int, self.cursor.hub_count(), w), pos - 1);
            if pos < fences.len() {
                assert(fences[pos - 1] <= fences[pos]);
            }
        }
        Some(entry)
    }
}
