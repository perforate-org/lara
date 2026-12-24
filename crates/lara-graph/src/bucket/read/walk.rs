//! Lemmas for a [`Cursor`] through a hub: where its directory, root and top are among the hub's,
//! and how a step to the next leaf, directory or root moves it.

use super::*;

verus! {

impl Cursor {
    /// The edges of the last chunk the cursor handed out, once it has.
    pub(super) open spec fn latest<M: Memory>(self, store: &Store<M>, width: Width) -> Seq<(u32, Seq<u8>)> {
        match self.bucket.head_of().tier {
            Tier::Hub { .. } => leaf_edges(store, hub_leaves(store, self.top())[self.pos(store) - 1], width.size() as int),
            _ => bucket_edges(store, self.bucket, width),
        }
    }

    /// The cursor has handed out a chunk, the last of `len` edges.
    pub(super) open spec fn passed<M: Memory>(self, store: &Store<M>, width: Width, len: int) -> bool {
        &&& self.leaf >= 1
        &&& self.bucket.head_of().tier is Hub ==> ENTRY * self.leaves <= TARGETS
        &&& self.latest(store, width).len() == len
    }

    /// The edges a hub's head counts.
    pub(super) open spec fn hub_count(self) -> int {
        match self.bucket.head_of().tier {
            Tier::Hub { count, .. } => count as int,
            _ => 0,
        }
    }

    /// A cursor stays right when the buffer keeps what comes before the targets' area, where a
    /// hub's directory's entries are.
    pub(super) proof fn lemma_kept<M: Memory>(self, store: &Store<M>, node: int, width: Width, before: Seq<u8>, after: Seq<u8>)
        requires
            self.wf(store, node, width, before),
            self.bucket.head_of().tier is Hub ==> ENTRY * self.leaves <= TARGETS,
            after.len() == BUFFER,
            after.subrange(0, TARGETS as int) == before.subrange(0, TARGETS as int),
        ensures
            self.wf(store, node, width, after),
    {
        if self.bucket.head_of().tier is Hub {
            assert(after.subrange(0, ENTRY * self.leaves)
                =~= after.subrange(0, TARGETS as int).subrange(0, ENTRY * self.leaves));
            assert(before.subrange(0, ENTRY * self.leaves)
                =~= before.subrange(0, TARGETS as int).subrange(0, ENTRY * self.leaves));
        }
    }

    /// A cursor through a hub reads a right hub: its directory is the hub's and lists the
    /// hub's leaves from where the cursor's directory starts, and those before the cursor and
    /// after it are the hub's too.
    pub(super) proof fn lemma_hub<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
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
    pub(super) proof fn lemma_hub_done<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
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

    /// A cursor through a hub not yet past its last directory's last leaf has fuel left: a leaf
    /// it has yet to step to is one of the hub's, which its fuel covers.
    pub(super) proof fn lemma_left<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            !(self.leaf == self.leaves && self.root + 1 >= self.roots && self.upper + 1 >= self.uppers),
        ensures
            self.fuel > 0,
    {
        self.lemma_hub(store, node, width, buf);
        if self.leaf < self.leaves {
            self.lemma_entry(store, node, width, buf);
        } else {
            let (top, count, w) = (self.top(), self.hub_count(), width.size() as int);
            let ts = tables(store, top);
            let k = self.at(store);
            let next = if self.root + 1 < self.roots {
                Cursor { root: (self.root + 1) as u32, ..self }
            } else {
                let page = entry_in(store, top, self.upper + 1).leaf;
                Cursor {
                    upper: (self.upper + 1) as u32,
                    page,
                    roots: count_of(word_of(store, page as int)),
                    root: 0,
                    ..self
                }
            };
            Self::lemma_moved(self, next, store, node, width, buf);
            lemma_tables(store, top, count, w);
            lemma_directory(store, top, count, w, k + 1);
            lemma_flat(ts, k + 1, 0);
        }
    }

    /// A cursor has handed out no more edges than its bucket holds.
    pub(super) proof fn lemma_done_bounded<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
        ensures
            self.done(store, width).len() <= bucket_edges(store, self.bucket, width).len(),
            bucket_edges(store, self.bucket, width).take(self.done(store, width).len() as int)
                == self.done(store, width),
    {
        if self.bucket.head_of().tier is Hub {
            self.lemma_hub(store, node, width, buf);
            let w = width.size() as int;
            let runs = leaf_runs(store, self.top(), w);
            assert(runs =~= hub_leaves(store, self.top()).map_values(|e: Entry| leaf_edges(store, e, w)));
            lemma_flat_prefix(runs, self.pos(store));
            assert(bucket_edges(store, self.bucket, width).take(self.done(store, width).len() as int)
                =~= self.done(store, width));
        } else {
            assert(bucket_edges(store, self.bucket, width).take(self.done(store, width).len() as int)
                =~= self.done(store, width));
        }
    }

    /// Entry `l` of the directory a cursor through a hub is in, which the buffer holds, is the
    /// hub's leaf at that place, a right one.
    proof fn lemma_listed<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>, l: int)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            0 <= l < self.leaves,
        ensures
            0 <= flat_at(tables(store, self.top()), self.at(store)) + l < hub_leaves(store, self.top()).len(),
            0 <= ENTRY * l,
            ENTRY * l + ENTRY <= ENTRY * self.leaves <= TARGETS,
            entry_in(store, self.directory as int, l)
                == hub_leaves(store, self.top())[flat_at(tables(store, self.top()), self.at(store)) + l],
            entry_of(window(buf, ENTRY * l, ENTRY as int)) == entry_in(store, self.directory as int, l),
            leaf_ok(store, entry_in(store, self.directory as int, l), width.size() as int),
    {
        self.lemma_hub(store, node, width, buf);
        let ts = tables(store, self.top());
        let d = self.directory as int;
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

    /// The entry a cursor through a hub reads next from the buffer is the hub's leaf at its
    /// position, a right one.
    pub(super) proof fn lemma_entry<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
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
        self.lemma_listed(store, node, width, buf, self.leaf as int);
    }

    /// The leaf a cursor through a hub handed out last is the hub's before its position, listed
    /// in the cursor's directory, whose entries the buffer holds, just before the next.
    pub(super) proof fn lemma_latest<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            self.leaf >= 1,
            ENTRY * self.leaves <= TARGETS,
        ensures
            0 < self.pos(store) <= hub_leaves(store, self.top()).len(),
            0 <= ENTRY * (self.leaf - 1),
            ENTRY * (self.leaf - 1) + ENTRY <= TARGETS,
            entry_of(window(buf, ENTRY * (self.leaf - 1), ENTRY as int)) == hub_leaves(store, self.top())[self.pos(store) - 1],
            entry_in(store, self.directory as int, self.leaf - 1) == hub_leaves(store, self.top())[self.pos(store) - 1],
            leaf_ok(store, hub_leaves(store, self.top())[self.pos(store) - 1], width.size() as int),
            leads_to(store, self.top(), self.directory, (self.leaf - 1) as u32),
    {
        self.lemma_listed(store, node, width, buf, self.leaf - 1);
        self.lemma_hub(store, node, width, buf);
        lemma_directory(store, self.top(), self.hub_count(), width.size() as int, self.at(store));
        lemma_leads_in(store, self.top() as u64, (self.hub_count(), width.size() as int), (self.upper as int, self.root as int), self.directory, (self.leaf - 1) as u32);
    }

    /// A cursor through a hub past its directory's last leaf but not the hub's has a next
    /// directory: the next entry of its root, or the first of the next root.
    pub(super) proof fn lemma_next_directory<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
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
    pub(super) proof fn lemma_moved<M: Memory>(prev: Self, next: Self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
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

} // verus!
