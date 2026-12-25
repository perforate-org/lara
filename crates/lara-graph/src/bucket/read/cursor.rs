//! A [`Cursor`]'s steps through a bucket: where it starts, and how it reads the next chunk of
//! edges, leaf by leaf and directory by directory through a hub.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{BUFFER, Chunk, Cursor, Spot, Values, chunk_areas, read_run};
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::fence::leaf_for;
use crate::bucket::hub::{self, Entry};
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::{hub_fences, hub_held, hub_targets, lemma_flat_push};
use crate::bucket::{Bucket, DIRECTORY_HEADER, Tier, array, index};
#[cfg(verus_keep_ghost)]
use crate::store::PAGE;
use crate::store::memory::Memory;
use crate::store::{Store, le};
use alloc::vec::Vec;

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
    pub(super) fn new<M: Memory>(bucket: Bucket, store: &Store<M>, buffer: &mut Vec<u8>) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let cursor = Self::starting(bucket, store, buffer, 0);
        #[cfg(verus_keep_ghost)]
        proof! {
            let done = cursor.done(store, width);
            if done.len() > 0 {
                assert(done[0].0 < 0);
            }
            assert(done =~= Seq::<(u32, Seq<u8>)>::empty());
        }
        cursor
    }

    /// A cursor at the leaf a read from `from` on begins in. A hub of several directories is
    /// come down from its top by the fences, so that the leaves and directories before that
    /// leaf are never read; every edge the cursor counts as done goes below `from`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            bucket_ok(store, node, bucket, width),
        ensures
            r.wf(store, node, width, final(buffer)@),
            r.bucket == bucket,
            r.left(store) >= 0,
            forall|i: int| 0 <= i < r.done(store, width).len() ==> #[trigger] r.done(store, width)[i].0 < from,
    ))]
    #[inline]
    pub(super) fn starting<M: Memory>(
        bucket: Bucket,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
        from: u32,
    ) -> Self {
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
            fuel: 0,
        };
        if let Tier::Hub { directory: top, .. } = bucket.head.tier {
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
            cursor.fuel = fuel;
            let header = hub::header(store, top);
            let (count, level) = (header.0, header.1);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(cursor.top() == top as int);
                assert(level == level_of(word_of(store, top as int)));
            }
            if level == 0 {
                cursor.directory = top;
            } else if from > 0 {
                #[cfg(verus_keep_ghost)]
                proof_with!(
                    Ghost(bucket.head_of().count_spec() as int),
                    Ghost(width.size() as int)
                );
                let landing = hub::land(store, top, from - 1);
                cursor.directory = landing.directory;
                cursor.page = landing.page;
                cursor.root = landing.root.0;
                cursor.roots = landing.root.1;
                cursor.upper = landing.upper.0;
                cursor.uppers = landing.upper.1;
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                cursor.load(store, buffer);
                cursor.leaf = landing.leaf;
                #[cfg(verus_keep_ghost)]
                proof! {
                    cursor.lemma_landed(store, node, width, buffer@, from);
                }
                return cursor;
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
            old(self).fuel + flat_at(tables(store, old(self).top()), old(self).at(store))
                >= hub_leaves(store, old(self).top()).len(),
        ensures
            final(self).wf(store, node, width, final(buffer)@),
            final(self).fuel == old(self).fuel,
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
    pub(super) fn load<M: Memory>(&mut self, store: &Store<M>, buffer: &mut [u8]) {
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
        if let Some(table) = buffer.get_mut(..len) {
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

    /// Whether a hub's cursor has handed out every edge: it stands past its last directory's
    /// last leaf, or has run out of fuel, which the proofs show it never does first.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>, Ghost(buf): Ghost<Seq<u8>>
        requires
            self.wf(_store, node, width, buf),
            self.bucket.head_of().tier is Hub,
        ensures
            r ==> self.done(_store, width) == bucket_edges(_store, self.bucket, width),
            !r ==> self.leaf < self.leaves || self.root + 1 < self.roots || self.upper + 1 < self.uppers,
    ))]
    fn hub_done<M: Memory>(&self, _store: &Store<M>) -> bool {
        if self.past_hub() {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_hub_done(_store, node, width, buf);
            }
            return true;
        }
        if self.fuel == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_left(_store, node, width, buf);
            }
            return true;
        }
        false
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
                &&& final(self).passed(store, width, c.len as int)
                &&& final(self).done(store, width) == old(self).done(store, width) + final(self).latest(store, width)
                &&& c.len <= 2048
                &&& c.ids.off(c.len as int) <= PAGE
                &&& values matches Values::Read(w) ==> VALUES + w * c.len <= BUFFER
                &&& extended(final(buffer)@, old(self).done(store, width), final(self).done(store, width), c.len as int, values, c.ids)
                &&& c.sorted <= c.len
                &&& c.len - c.sorted <= TAIL_ROOM
                &&& ascends(final(buffer)@, c.sorted as int, c.ids)
                &&& old(self).floor(store) <= final(self).floor(store)
                &&& between(final(buffer)@, c.len as int, old(self).floor(store), final(self).floor(store), c.ids)
            },
    ))]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the chunks hold the edges in order"
    )]
    pub(super) fn next<M: Memory>(
        &mut self,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
        values: Values,
    ) -> Option<Chunk> {
        match self.bucket.head.tier {
            Tier::Inline { count, ids, data } => {
                if self.leaf > 0 {
                    return None;
                }
                self.leaf = 1;
                let n = usize::from(count);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost (slot, w) = (self.bucket.place_of().slot_of(), width.size() as int);
                    crate::bucket::lemma_fitted(self.bucket.head_of(), slot);
                    self.bucket.head_of().lemma_inline(slot, width);
                    slot.lemma_room(n as int, w, ids);
                    let ghost head = buffer@.subrange(0, TARGETS as int);
                }
                let (targets, rest) = chunk_areas(buffer);
                le::put(targets, 0, le::slice(&data, 0, ids.span(n)));
                if let Values::Read(w) = values {
                    let from = self.bucket.slot().cap_bytes(ids, w);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(n * w <= 20) by (nonlinear_arith)
                            requires n * (ids.size() + w) <= 20, 0 <= w, 0 <= n, 0 <= ids.size();
                    }
                    le::put(rest, 0, le::slice(&data, from, n * w));
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    let buf = head + targets@ + rest@;
                    let edges = self.bucket.edges_of(width);
                    assert forall|k: int| 0 <= k < n implies {
                        &&& #[trigger] target_at(buf, k, ids) == edges[k].0
                        &&& value_read(buf, k, values, edges[k].1)
                    } by {
                        assert(buf.subrange(TARGETS + ids.off(k), TARGETS + ids.off(k) + ids.size())
                            =~= data@.subrange(0, ids.off(n as int)).subrange(ids.off(k), ids.off(k) + ids.size()));
                        if let Values::Read(v) = values {
                            assert(v * k + v <= n * v && 0 <= v * k) by (nonlinear_arith)
                                requires 0 <= k < n, 0 <= v;
                            assert(value_at(buf, k, v as int) =~= data@.subrange(slot.values_at(w, ids),
                                slot.values_at(w, ids) + n * w).subrange(v * k, v * k + v));
                        }
                    }
                    assert(buffer@ =~= buf);
                    assert forall|k: int| 0 <= k < n implies {
                        &&& #[trigger] target_at(buffer@, k, ids) == edges[k].0
                        &&& value_read(buffer@, k, values, edges[k].1)
                    } by {
                        assert(target_at(buf, k, ids) == edges[k].0);
                    }
                    assert(n <= 10) by (nonlinear_arith)
                        requires n * (ids.size() + w) <= 20, 0 <= w, 0 <= n, 2 <= ids.size();
                    if let Values::Read(v) = values {
                        assert(v * n <= 20) by (nonlinear_arith)
                            requires n * (ids.size() + v) <= 20, 0 <= v, 0 <= n, 0 <= ids.size();
                    }
                    assert(edges.len() == n);
                    assert(holds_part(buffer@, edges, values, ids));
                    lemma_whole_chunk(buffer@, edges, values, ids);
                }
                Some(Chunk {
                    len: n,
                    sorted: n,
                    ids,
                })
            }
            Tier::Array {
                count,
                class,
                at,
                ids,
            } => {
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
                    Values::Read(w) => array::values_of(class, at, w, ids),
                    Values::Skip => 0,
                };
                let run = ((at, values_at), ids);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(run.0.0 == at && run.0.1 == values_at && run.1 == ids);
                }
                read_run(store, run, n, values, buffer);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let edges = bucket_edges(store, self.bucket, width);
                    let arrays = arrays_of(self.bucket.head_of(), w);
                    assert(arrays.0 == at);
                    assert forall|k: int| 0 <= k < n implies {
                        &&& #[trigger] target_at(buffer@, k, ids) == nth_of(store, arrays.0 as int, k, ids)
                        &&& value_read(buffer@, k, values,
                            bytes_of(store.owned(), (values_at + values.size() * k) as nat, values.size() as nat))
                    } by {
                        assert(target_at(buffer@, k, ids) == nth_of(store, run.0.0 as int, k, ids));
                    }
                    lemma_run_read(store, buffer@, arrays, values_at, n as int, w, values, ids);
                    assert(values matches Values::Read(v) ==> VALUES + v * n <= BUFFER);
                    assert(self.done(store, width) == edges);
                    lemma_whole_chunk(buffer@, edges, values, ids);
                }
                Some(Chunk {
                    len: n,
                    sorted: n,
                    ids,
                })
            }
            Tier::Hub { directory: top, .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width), Ghost(buffer@));
                let done = self.hub_done(store);
                if done {
                    return None;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                let chunk = self.next_leaf(store, buffer, values, top);
                Some(chunk)
            }
        }
    }

    /// Moves a hub's cursor past its next leaf and returns the leaf's entry, without reading
    /// its edges; none once it has passed every leaf.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(self).wf(store, node, width, old(buffer)@),
            old(self).bucket.head_of().tier is Hub,
        ensures
            final(self).wf(store, node, width, final(buffer)@),
            final(self).bucket == old(self).bucket,
            r is None ==> old(self).done(store, width) == bucket_edges(store, old(self).bucket, width)
                && *final(self) == *old(self),
            r matches Some(e) ==> {
                &&& 0 <= final(self).left(store) < old(self).left(store)
                &&& leaf_ok(store, e, width.size() as int)
                &&& ENTRY * final(self).leaves <= TARGETS
                &&& final(self).done(store, width)
                    == old(self).done(store, width) + leaf_edges(store, e, width.size() as int)
                &&& e.sorted + e.tail == leaf_edges(store, e, width.size() as int).len()
                &&& old(self).floor(store) <= final(self).floor(store)
                &&& forall|a: int, b: int| 0 <= a <= b < e.sorted ==> #[trigger] leaf_edges(store, e, width.size() as int)[a].0
                    <= #[trigger] leaf_edges(store, e, width.size() as int)[b].0
                &&& forall|k: int| 0 <= k < leaf_edges(store, e, width.size() as int).len()
                    ==> old(self).floor(store) <= #[trigger] leaf_edges(store, e, width.size() as int)[k].0 <= final(self).floor(store)
            },
    ))]
    pub(super) fn next_entry<M: Memory>(
        &mut self,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
    ) -> Option<Entry> {
        let Tier::Hub { directory: top, .. } = self.bucket.head.tier else {
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width), Ghost(buffer@));
        let done = self.hub_done(store);
        if done {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pos = self.pos(store);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let entry = self.step(store, buffer, top);
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            lemma_leaf_arrays(store, entry, w);
            lemma_leaf_edges_order(store, (top as int, self.hub_count(), w), pos);
        }
        Some(entry)
    }

    /// Moves past the next chunk of an array's or a hub's edges without reading them, and returns
    /// where their targets lie. None once every edge has been.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(self).wf(store, node, width, old(buffer)@),
            !(old(self).bucket.head_of().tier is Inline),
        ensures
            final(self).wf(store, node, width, final(buffer)@),
            final(self).bucket == old(self).bucket,
            r is None ==> old(self).done(store, width) == bucket_edges(store, old(self).bucket, width)
                && *final(self) == *old(self) && final(buffer)@ == old(buffer)@,
            r matches Some(s) ==> {
                &&& 0 <= final(self).left(store) < old(self).left(store)
                &&& s.len <= 2048
                &&& store.owns(s.at as int, s.ids.off(s.len as int))
                &&& s.ids.off(s.len as int) <= PAGE
                &&& final(self).bucket.head_of().tier is Hub ==> ENTRY * final(self).leaves <= TARGETS
                &&& spotted(store, s.at as int, old(self).done(store, width), final(self).done(store, width), s.len as int, s.ids)
            },
    ))]
    pub(super) fn spot<M: Memory>(
        &mut self,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
    ) -> Option<Spot> {
        match self.bucket.head.tier {
            Tier::Array { count, at, ids, .. } => {
                if self.leaf > 0 {
                    return None;
                }
                self.leaf = 1;
                let n = usize::from(count);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let w = width.size() as int;
                    lemma_arrays(store, self.bucket.head_of(), w, n as int);
                    let edges = bucket_edges(store, self.bucket, width);
                    assert(self.done(store, width) == edges);
                    assert(edges == run_edges(store, arrays_of(self.bucket.head_of(), w), n as int, w, ids));
                    assert(edges.skip(0) =~= edges);
                    assert(edges.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
                    assert(arrays_of(self.bucket.head_of(), w).0 == at);
                    assert(edges.len() == n);
                    assert forall|k: int| 0 <= k < n implies #[trigger] edges.skip(0)[k].0 == nth_of(store, at as int, k, ids) by {
                        assert(edges[k].0 == run_of(store, at as int, n as int, ids)[k]);
                    }
                    assert(store.owns(at as int, ids.off(n as int)));
                    assert(ids.off(n as int) <= PAGE);
                    assert(0 <= self.left(store) < old(self).left(store));
                }
                Some(Spot { at, len: n, ids })
            }
            Tier::Hub { directory: top, .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width), Ghost(buffer@));
                let done = self.hub_done(store);
                if done {
                    return None;
                }
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost w = width.size() as int;
                    let ghost done = self.done(store, width);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                let entry = self.step(store, buffer, top);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_leaf_arrays(store, entry, w);
                    lemma_leaf(w, entry.sorted + entry.tail, entry.ids);
                    let after = self.done(store, width);
                    assert(after.take(done.len() as int) =~= done);
                    assert(after.skip(done.len() as int) =~= leaf_edges(store, entry, w));
                    let n = entry.sorted + entry.tail;
                    assert forall|k: int| 0 <= k < n implies #[trigger] after.skip(done.len() as int)[k].0 == nth_of(store, entry.leaf as int, k, entry.ids) by {
                        assert(leaf_edges(store, entry, w)[k].0 == run_of(store, entry.leaf as int, n, entry.ids)[k]);
                    }
                    assert(store.owns(entry.leaf as int, entry.ids.off(n)));
                    assert(entry.ids.off(n) <= PAGE);
                }
                Some(Spot {
                    at: entry.leaf,
                    len: index(entry.len()),
                    ids: entry.ids,
                })
            }
            Tier::Inline { .. } => None,
        }
    }

    /// Moves a hub's cursor past its next leaf, moving to the next directory first when it has
    /// passed this one's, and returns the leaf's entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(self).wf(store, node, width, old(buffer)@),
            old(self).bucket.head_of().tier matches Tier::Hub { directory, .. } && directory == top,
            old(self).leaf < old(self).leaves || old(self).root + 1 < old(self).roots || old(self).upper + 1 < old(self).uppers,
        ensures
            final(self).wf(store, node, width, final(buffer)@),
            final(self).bucket == old(self).bucket,
            0 <= old(self).pos(store) < hub_leaves(store, top as int).len(),
            r == hub_leaves(store, top as int)[old(self).pos(store)],
            leaf_ok(store, r, width.size() as int),
            final(self).pos(store) == old(self).pos(store) + 1,
            final(self).leaf >= 1,
            ENTRY * final(self).leaves <= TARGETS,
            final(self).done(store, width)
                == old(self).done(store, width) + leaf_edges(store, r, width.size() as int),
            0 <= final(self).left(store) < old(self).left(store),
    ))]
    fn step<M: Memory>(&mut self, store: &Store<M>, buffer: &mut Vec<u8>, top: u64) -> Entry {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost w = width.size() as int;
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
        self.fuel -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(entry == hub_leaves(store, top as int)[pos]);
            lemma_leaf_arrays(store, entry, w);
            lemma_leaf(w, entry.sorted + entry.tail, entry.ids);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_runs_push(store, top as int, w, pos);
            assert(self.pos(store) == pos + 1);
        }
        entry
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
            final(self).passed(store, width, r.len as int),
            final(self).done(store, width) == old(self).done(store, width) + final(self).latest(store, width),
            r.len <= 2048,
            r.ids.off(r.len as int) <= PAGE,
            values matches Values::Read(w) ==> VALUES + w * r.len <= BUFFER,
            extended(final(buffer)@, old(self).done(store, width), final(self).done(store, width), r.len as int, values, r.ids),
            r.sorted <= r.len,
            r.len - r.sorted <= TAIL_ROOM,
            ascends(final(buffer)@, r.sorted as int, r.ids),
            old(self).floor(store) <= final(self).floor(store),
            between(final(buffer)@, r.len as int, old(self).floor(store), final(self).floor(store), r.ids),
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
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let entry = self.step(store, buffer, top);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_leaf_arrays(store, entry, w);
            lemma_leaf(w, entry.sorted + entry.tail, entry.ids);
        }
        let n = index(entry.len());
        let values_at = match values {
            Values::Read(w) => hub::value_at(entry.run(), 0, w),
            Values::Skip => 0,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost table = buffer@.subrange(0, ENTRY * self.leaves);
        }
        let run = ((entry.leaf, values_at), entry.ids);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(run.0.0 == entry.leaf && run.0.1 == values_at && run.1 == entry.ids);
        }
        read_run(store, run, n, values, buffer);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(buffer@.subrange(0, ENTRY * self.leaves) =~= table) by {
                assert(buffer@.subrange(0, ENTRY * self.leaves)
                    =~= buffer@.subrange(0, TARGETS as int).subrange(0, ENTRY * self.leaves));
            }
            lemma_run_read(store, buffer@, leaf_arrays(entry.leaf, w, entry.ids), values_at, n as int, w, values, entry.ids);
            lemma_runs_push(store, top as int, w, pos);
            let after = self.done(store, width);
            assert(after.take(done.len() as int) =~= done);
            assert(after.skip(done.len() as int) =~= leaf_edges(store, entry, w));
            assert(self.pos(store) == pos + 1);
            assert(after.skip(done.len() as int) == leaf_edges(store, entry, w));
            assert forall|k: int| 0 <= k < leaf_edges(store, entry, w).len()
                implies #[trigger] target_at(buffer@, k, entry.ids) == leaf_edges(store, entry, w)[k].0 by {
                assert(target_at(buffer@, k, entry.ids) == after.skip(done.len() as int)[k].0);
            }
            lemma_leaf_order(store, (top as int, self.hub_count(), w), pos, buffer@);
        }
        Chunk {
            len: n,
            sorted: index(entry.sorted),
            ids: entry.ids,
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Leaf `pos` of a hub, as [`lemma_leaf_order`] says of a buffer holding it, said of its edges:
/// its sorted ones ascend, and every one lies between its fence and the next.
pub(super) proof fn lemma_leaf_edges_order<M: Memory>(store: &Store<M>, hub: (int, int, int), pos: int)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        0 <= pos < hub_leaves(store, hub.0).len(),
    ensures
        ({
            let e = hub_leaves(store, hub.0)[pos];
            let edges = leaf_edges(store, e, hub.2);
            let fences = hub_fences(store, hub.0);
            let high = if pos + 1 < fences.len() { fences[pos + 1] as int } else { u32::MAX as int };
            &&& forall|a: int, b: int| 0 <= a <= b < e.sorted ==> #[trigger] edges[a].0 <= #[trigger] edges[b].0
            &&& fences[pos] <= high
            &&& forall|k: int| 0 <= k < edges.len() ==> fences[pos] <= #[trigger] edges[k].0 <= high
        }),
{
    let (top, w) = (hub.0, hub.2);
    let e = hub_leaves(store, top)[pos];
    let edges = leaf_edges(store, e, w);
    let fences = hub_fences(store, top);
    let leaves = hub_targets(store, top, w);
    assert(leaf_ok(store, e, w));
    lemma_leaf_word(store, e, w);
    assert forall|a: int, b: int| 0 <= a <= b < e.sorted implies #[trigger] edges[a].0 <= #[trigger] edges[b].0 by {
        assert(nth_of(store, e.leaf as int, a, e.ids) <= nth_of(store, e.leaf as int, b, e.ids));
    }
    assert(leaves[pos] == edges.map_values(|x: (u32, Seq<u8>)| x.0));
    assert forall|k: int| 0 <= k < edges.len() implies {
        let high = if pos + 1 < fences.len() { fences[pos + 1] as int } else { u32::MAX as int };
        fences[pos] <= #[trigger] edges[k].0 <= high
    } by {
        assert(leaves[pos][k] == edges[k].0);
        assert(leaves[pos].contains(edges[k].0));
    }
    if pos + 1 < fences.len() {
        assert(fences[pos] <= fences[pos + 1]);
    }
}

/// Edge `k` of leaf `pos` of a hub lies between the leaf's fence and the next.
proof fn lemma_leaf_edge_between<M: Memory>(store: &Store<M>, hub: (int, int, int), pos: int, k: int)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        0 <= pos < hub_leaves(store, hub.0).len(),
        0 <= k < leaf_edges(store, hub_leaves(store, hub.0)[pos], hub.2).len(),
    ensures
        hub_fences(store, hub.0)[pos] <= leaf_edges(store, hub_leaves(store, hub.0)[pos], hub.2)[k].0,
        pos + 1 < hub_fences(store, hub.0).len()
            ==> leaf_edges(store, hub_leaves(store, hub.0)[pos], hub.2)[k].0 <= hub_fences(store, hub.0)[pos + 1],
{
    lemma_leaf_edges_order(store, hub, pos);
    let edges = leaf_edges(store, hub_leaves(store, hub.0)[pos], hub.2);
    assert(hub_fences(store, hub.0)[pos] <= edges[k].0);
}

/// When every edge of the first `p` runs goes below `from`, so does every edge of them
/// flattened.
proof fn lemma_runs_below(runs: Seq<Seq<(u32, Seq<u8>)>>, p: int, from: int)
    requires
        0 <= p <= runs.len(),
        forall|k: int, j: int| 0 <= k < p && 0 <= j < runs[k].len() ==> #[trigger] runs[k][j].0 < from,
    ensures
        forall|i: int| 0 <= i < runs.take(p).flatten().len() ==> #[trigger] runs.take(p).flatten()[i].0 < from,
    decreases p,
{
    if p == 0 {
        assert(runs.take(0) =~= Seq::<Seq<(u32, Seq<u8>)>>::empty());
    } else {
        lemma_runs_below(runs, p - 1, from);
        lemma_flat_push(runs, p - 1);
        let (before, last) = (runs.take(p - 1).flatten(), runs[p - 1]);
        assert forall|i: int| 0 <= i < runs.take(p).flatten().len() implies #[trigger] runs.take(p).flatten()[i].0 < from by {
            if i >= before.len() {
                assert((before + last)[i] == last[i - before.len()]);
            }
        }
    }
}

impl Cursor {
    /// A hub's cursor at the leaf `from - 1` belongs in has passed only edges below `from`.
    proof fn lemma_landed<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>, from: u32)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            from > 0,
            leaf_for(hub_fences(store, self.top()), (from - 1) as u32, self.pos(store)),
        ensures
            self.left(store) >= 0,
            forall|i: int| 0 <= i < self.done(store, width).len() ==> #[trigger] self.done(store, width)[i].0 < from,
    {
        self.lemma_hub(store, node, width, buf);
        let (top, w) = (self.top(), width.size() as int);
        let runs = leaf_runs(store, top, w);
        let pos = self.pos(store);
        let fences = hub_fences(store, top);
        let leaves = hub_targets(store, top, w);
        assert forall|k: int, j: int| 0 <= k < pos && 0 <= j < runs[k].len() implies #[trigger] runs[k][j].0 < from by {
            assert(leaves[k] == runs[k].map_values(|x: (u32, Seq<u8>)| x.0));
            assert(leaves[k][j] == runs[k][j].0);
            assert(leaves[k].contains(runs[k][j].0));
            assert(fences[k + 1] <= fences[pos]);
        }
        lemma_runs_below(runs, pos, from as int);
    }
}

} // verus!

#[cfg(test)]
impl Cursor {
    /// The cursor with `fuel` leaves of fuel instead.
    pub(super) const fn fueled(self, fuel: u64) -> Self {
        Self { fuel, ..self }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cursor {
    /// The last leaf of a hub cursor's directory, from the cursor's on, whose fence is below
    /// `from`, or the cursor's own leaf when none is: every leaf before it holds only edges
    /// below `from`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            self.wf(store, node, width, buffer@),
            self.bucket.head_of().tier is Hub,
            self.leaf < self.leaves,
        ensures
            self.leaf <= r < self.leaves,
            r == self.leaf
                || hub_fences(store, self.top())[self.pos(store) + (r - self.leaf)] < from,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs read the store")
    )]
    pub(super) fn last_below<M: Memory>(&self, store: &Store<M>, buffer: &[u8], from: u32) -> u32 {
        let (mut lo, mut hi) = (self.leaf, self.leaves - 1);
        // Bound: halves: a binary search.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.wf(store, node, width, buffer@),
            self.bucket.head_of().tier is Hub,
            self.leaf <= lo <= hi < self.leaves,
            lo == self.leaf
                || hub_fences(store, self.top())[self.pos(store) + (lo - self.leaf)] < from,
        decreases hi - lo,
        ))]
        while lo < hi {
            let mid = hi - (hi - lo) / 2;
            #[cfg(verus_keep_ghost)]
            proof! {
                let ghost at = Cursor { leaf: mid, ..*self };
                self.lemma_hub(store, node, width, buffer@);
                at.lemma_entry(store, node, width, buffer@);
                assert(at.pos(store) == self.pos(store) + (mid - self.leaf));
            }
            if Entry::decode(le::slice(buffer, index(mid) * 12, 12)).fence < from {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
        lo
    }
}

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
                assert(runs[k] == leaf_edges(store, hub_leaves(store, top as int)[k], w));
                lemma_leaf_edge_between(store, (top as int, cursor.hub_count(), w), k, j);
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
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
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
            lemma_leaf(w, entry.sorted + entry.tail, entry.ids);
            lemma_runs_push(store, top as int, w, pos - 1);
            lemma_leaf_edges_order(store, (top as int, self.cursor.hub_count(), w), pos - 1);
            let edges = leaf_edges(store, entry, w);
            let (low, high) = (self.ceiling(store), old(self).ceiling(store));
            assert(self.pos(store) == pos - 1);
            assert(low == fences[pos - 1]);
            assert(high == if pos < fences.len() { fences[pos] as int } else { u32::MAX as int });
            assert forall|k: int| 0 <= k < edges.len() implies low <= #[trigger] edges[k].0 <= high by {
                lemma_leaf_edge_between(store, (top as int, self.cursor.hub_count(), w), pos - 1, k);
            }
            assert(old(self).left(store, width) == self.left(store, width) + edges);
        }
        Some(entry)
    }
}
