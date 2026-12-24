//! Looking up many targets in one hub, each above the last: the leaf the last one fell in is
//! kept, with how far into it the search came, so that the next that falls in it walks no
//! directory, searches only what lies past there, and reads the leaf's tail at most once.

#[cfg(verus_keep_ghost)]
use super::find::{_VERUS_VERIFIED_find, _VERUS_VERIFIED_read_tail};
use super::find::{find, read_tail, tail_position};
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Entry, Path, TAIL_BYTES, entry_at};
#[cfg(verus_keep_ghost)]
use crate::bucket::search::lemma_nth_on;
use crate::bucket::search::search_before;
use crate::bucket::{Bucket, Tier, Want, index};
use crate::store::Store;
use crate::store::ids::Ids;
use crate::store::le;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Where the fence of the entry after one ends, from the start of the one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const NEXT_FENCE_END: usize = 16;

/// Where lookups of ascending targets in one hub have come to. A target not above the last is
/// found too, from the top.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Seek {
    /// The leaf the last target fell in.
    entry: Entry,
    /// The fence of the leaf after it, up to which targets fall in it, or 0 when none is known.
    next: u32,
    /// The last target, or the leaf's fence before there is one.
    last: u32,
    /// How many of the leaf's sorted targets are known not to be above the last target.
    low: u32,
    /// The targets of the leaf's tail, once read.
    tail: [u8; TAIL_BYTES],
    /// How many of them are read: all, or none yet.
    held: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Seek {
    /// The leaf kept is leaf `pos` of the hub under `top`, and what is known of it is so.
    spec fn at<M: Memory>(&self, store: &Store<M>, top: int, width: int, pos: int) -> bool {
        &&& 0 <= pos < hub_leaves(store, top).len()
        &&& hub_leaves(store, top)[pos] == self.entry
        &&& self.entry.fence <= self.last
        &&& self.next != 0 ==> pos + 1 < hub_leaves(store, top).len() && hub_fences(store, top)[pos + 1] == self.next
        &&& self.low <= self.entry.sorted
        &&& forall|k: int| 0 <= k < self.low ==> #[trigger] nth_of(store, self.entry.leaf as int, k, self.entry.ids) <= self.last
        &&& self.held == 0 || self.held == self.entry.tail
        &&& self.held <= self.entry.ids.all(self.tail@).len()
        &&& forall|k: int| 0 <= k < self.held ==> #[trigger] self.entry.ids.all(self.tail@)[k]
            == nth_of(store, self.entry.leaf as int, self.entry.sorted + k, self.entry.ids)
    }

    /// No leaf is kept, or what is known of it is so in the hub of `head`.
    pub(in crate::bucket) closed spec fn fits<M: Memory>(&self, store: &Store<M>, head: Head, width: int) -> bool {
        head.tier matches Tier::Hub { directory, .. } ==> {
            ||| self.next == 0
            ||| exists|pos: int| self.at(store, directory as int, width, pos)
        }
    }

    /// [`Self::fits`], for the hub of bucket `b`, if it is one.
    pub(crate) open(in crate::bucket) spec fn fits_in<M: Memory>(&self, store: &Store<M>, b: Bucket, width: Width) -> bool {
        self.fits(store, b.head_of(), width.size() as int)
    }

    /// No leaf is kept.
    pub(crate) closed spec fn fresh(&self) -> bool {
        self.next == 0
    }

    /// With no leaf kept, lookups can start in any hub.
    pub(crate) proof fn lemma_fresh<M: Memory>(&self, store: &Store<M>, b: Bucket, width: Width)
        requires
            self.fresh(),
        ensures
            self.fits_in(store, b, width),
    {
    }
}

/// A target strictly between a leaf's fence and the next one's is in no other leaf.
proof fn lemma_only_there<M: Memory>(store: &Store<M>, hub: (int, int, int), pos: int, x: u32)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        leaf_for(hub_fences(store, hub.0), x, pos),
        hub_fences(store, hub.0)[pos] < x,
        lacks_wanted(store, hub_leaves(store, hub.0)[pos], hub.2, Want::Target, x),
    ensures
        forall|m: int| 0 <= m < hub_leaves(store, hub.0).len()
            ==> #[trigger] lacks_wanted(store, hub_leaves(store, hub.0)[m], hub.2, Want::Target, x),
{
    let (top, width) = (hub.0, hub.2);
    assert forall|m: int| 0 <= m < hub_leaves(store, top).len()
        implies #[trigger] lacks_wanted(store, hub_leaves(store, top)[m], width, Want::Target, x) by {
        if !lacks_wanted(store, hub_leaves(store, top)[m], width, Want::Target, x) {
            lemma_wanted_targets(store, top, width, Want::Target, x, m);
            lemma_walk_finds(hub_fences(store, top), hub_targets(store, top, width), x, pos, m);
            assert(m == pos);
        }
    }
}

/// A hub one of whose leaves holds an edge to `x` holds one.
proof fn lemma_held_there<M: Memory>(store: &Store<M>, top: int, width: int, pos: int, x: u32)
    requires
        0 <= pos < hub_leaves(store, top).len(),
        !lacks_wanted(store, hub_leaves(store, top)[pos], width, Want::Target, x),
    ensures
        exists|k: int| 0 <= k < hub_edges(store, top, width).len() && #[trigger] hub_edges(store, top, width)[k].0 == x,
{
    let e = hub_leaves(store, top)[pos];
    let es = leaf_edges(store, e, width);
    let i = choose|i: int| 0 <= i < e.sorted + e.tail && Want::Target.admits(#[trigger] es[i], x);
    let seqs = hub_leaves(store, top).map_values(|f: Entry| leaf_edges(store, f, width));
    assert(seqs[pos] == es);
    assert(es.contains(es[i]));
    lemma_flat_has(seqs, es[i]);
    let k = choose|k: int| 0 <= k < seqs.flatten().len() && seqs.flatten()[k] == es[i];
    assert(hub_edges(store, top, width)[k].0 == x);
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Seek {
    /// Lookups about to start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.fresh(),
    ))]
    pub(crate) const fn new() -> Self {
        Self {
            entry: Entry {
                fence: 0,
                leaf: 0,
                sorted: 0,
                tail: 0,
                ids: Ids::Long,
            },
            next: 0,
            last: 0,
            low: 0,
            tail: [0; TAIL_BYTES],
            held: 0,
        }
    }

    /// Whether the hub under `top` holds an edge to `x`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(head): Ghost<Head>, Ghost(width): Ghost<int>
        requires
            store.wf(),
            hub_held(store, head, width),
            head.tier matches Tier::Hub { directory, .. } && directory == top,
            old(self).fits(store, head, width),
        ensures
            final(self).fits(store, head, width),
            r == exists|k: int| 0 <= k < hub_edges_of(store, head, width).len()
                && #[trigger] hub_edges_of(store, head, width)[k].0 == x,
    ))]
    pub(in crate::bucket) fn contains<M: Memory>(
        &mut self,
        store: &Store<M>,
        top: u64,
        x: u32,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost count = match head.tier {
                Tier::Hub { count, .. } => count as int,
                _ => 0,
            };
            let ghost t = top as int;
            assert(hub_edges_of(store, head, width) == hub_edges(store, t, width));
            let ghost mut pos = 0int;
            if self.next != 0 {
                pos = choose|pos: int| self.at(store, t, width, pos);
            }
        }
        if !(self.last < x && x < self.next) {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(count), Ghost(width));
            let path = Path::to(store, top, x);
            #[cfg(verus_keep_ghost)]
            proof! {
                pos = path_pos(store, t, path);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(t), Ghost(count), Ghost(width));
            self.enter(store, &path);
            if self.entry.fence >= x {
                self.next = 0;
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(count), Ghost(width));
                let found = find(store, top, x, Want::Target);
                #[cfg(verus_keep_ghost)]
                proof! {
                    match found {
                        Some(spot) => {
                            lemma_spot_held(store, t, spot, width);
                            let e = spot_edge(store, spot, width);
                            let k = choose|k: int| 0 <= k < hub_edges(store, t, width).len() && hub_edges(store, t, width)[k] == e;
                            assert(hub_edges_of(store, head, width)[k].0 == x);
                        }
                        None => lemma_none_held(store, t, width, Want::Target, x),
                    }
                    if found.is_none() {
                        assert forall|k: int| 0 <= k < hub_edges(store, t, width).len() implies #[trigger] hub_edges_of(store, head, width)[k].0 != x by {
                            assert(!Want::Target.admits(hub_edges(store, t, width)[k], x));
                        }
                    }
                }
                return found.is_some();
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hub_fences(store, t)[pos] == self.entry.fence);
            assert(leaf_for(hub_fences(store, t), x, pos));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((t, count, width)), Ghost(pos));
        let met = self.in_leaf(store, x);
        #[cfg(verus_keep_ghost)]
        proof! {
            if met {
                lemma_held_there(store, t, width, pos, x);
                let k = choose|k: int| 0 <= k < hub_edges(store, t, width).len() && #[trigger] hub_edges(store, t, width)[k].0 == x;
                assert(hub_edges_of(store, head, width)[k].0 == x);
            } else {
                lemma_only_there(store, (t, count, width), pos, x);
                lemma_none_held(store, t, width, Want::Target, x);
                assert forall|k: int| 0 <= k < hub_edges(store, t, width).len() implies #[trigger] hub_edges_of(store, head, width)[k].0 != x by {
                    assert(!Want::Target.admits(hub_edges(store, t, width)[k], x));
                }
            }
        }
        met
    }

    /// Keeps the leaf at `path`, of which nothing more is known yet.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
        requires
            store.wf(),
            hub_ok(store, top, count, width),
            path_ok(store, top, *path),
        ensures
            final(self).at(store, top, width, path_pos(store, top, *path)),
            final(self).last == final(self).entry.fence,
    ))]
    fn enter<M: Memory>(&mut self, store: &Store<M>, path: &Path) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost r = path_r(store, top, *path);
            let ghost (d, l) = (path.directory as int, path.leaf as int);
            lemma_path(store, top, count, width, *path);
            lemma_directory(store, top, count, width, r);
        }
        let (entry, next) = if path.leaf + 1 < path.leaves {
            // The next entry follows, and starts with its fence: both in one read.
            let mut bytes = [0; NEXT_FENCE_END];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(store.owns(entry_spec(d, l + 1), ENTRY as int));
                assert(entry_spec(d, l + 1) == entry_spec(d, l) + ENTRY);
            }
            store.read(entry_at(path.directory, path.leaf), &mut bytes);
            let (first, second) = bytes.split_at(12);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(first@ =~= bytes_of(store.owned(), entry_spec(d, l) as nat, ENTRY as nat));
                assert(second@ =~= bytes_of(store.owned(), entry_spec(d, l + 1) as nat, 4));
                assert(window(second@, 0, 4) =~= second@);
                assert(hub_fences(store, top)[flat_at(tables(store, top), r) + (l + 1)] == fence_of(store, d, l + 1));
            }
            (Entry::decode(first), le::u32_at(second, 0))
        } else {
            (Entry::read(store, path.directory, path.leaf), 0)
        };
        self.entry = entry;
        self.next = next;
        self.last = entry.fence;
        self.low = 0;
        self.held = 0;
    }

    /// Whether the leaf kept holds an edge to `x`, which is above the last target.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(hub): Ghost<(int, int, int)>, Ghost(pos): Ghost<int>
        requires
            store.wf(),
            hub_ok(store, hub.0, hub.1, hub.2),
            old(self).at(store, hub.0, hub.2, pos),
            old(self).last < x,
        ensures
            final(self).at(store, hub.0, hub.2, pos),
            r == !lacks_wanted(store, hub_leaves(store, hub.0)[pos], hub.2, Want::Target, x),
    ))]
    fn in_leaf<M: Memory>(&mut self, store: &Store<M>, x: u32) -> bool {
        let entry = self.entry;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost width = hub.2;
            let ghost es = leaf_edges(store, entry, width);
            let ghost (leaf, low0) = (entry.leaf as int, self.low as int);
            assert(leaf_ok(store, hub_leaves(store, hub.0)[pos], width));
            lemma_leaf(width, (entry.sorted + entry.tail) as int, entry.ids);
            lemma_leaf(width, entry.sorted as int, entry.ids);
            lemma_leaf_word(store, entry, width);
            assert forall|a: nat| leaf <= a < leaf + entry.ids.off(entry.sorted + entry.tail)
                implies #[trigger] store.owned().dom().contains(a) by {}
        }
        let from = entry.at(self.low);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int| 0 <= a <= b < entry.sorted - low0
                implies #[trigger] nth_of(store, from as int, a, entry.ids) <= #[trigger] nth_of(store, from as int, b, entry.ids) by {
                lemma_nth_on(store.owned(), leaf, low0, a, entry.ids);
                lemma_nth_on(store.owned(), leaf, low0, b, entry.ids);
                assert(nth_of(store, leaf, low0 + a, entry.ids) <= nth_of(store, leaf, low0 + b, entry.ids));
            }
        }
        let (i, before) = search_before(store, (from, entry.ids), entry.sorted - self.low, x);
        let met = i > 0 && before == x;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < low0 + i implies #[trigger] nth_of(store, leaf, k, entry.ids) <= x by {
                if k >= low0 {
                    lemma_nth_on(store.owned(), leaf, low0, k - low0, entry.ids);
                    assert(nth_of(store, from as int, k - low0, entry.ids) <= x);
                }
            }
            if met {
                lemma_nth_on(store.owned(), leaf, low0, i - 1, entry.ids);
                assert(Want::Target.admits(es[low0 + i - 1], x));
            } else {
                assert forall|k: int| 0 <= k < entry.sorted implies #[trigger] nth_of(store, leaf, k, entry.ids) != x by {
                    if k >= low0 + i {
                        lemma_nth_on(store.owned(), leaf, low0, i as int, entry.ids);
                        assert(nth_of(store, leaf, low0 + i, entry.ids) <= nth_of(store, leaf, k, entry.ids));
                    } else if k >= low0 {
                        lemma_nth_on(store.owned(), leaf, low0, i - 1, entry.ids);
                        assert(nth_of(store, leaf, k, entry.ids) <= nth_of(store, leaf, low0 + i - 1, entry.ids));
                    }
                }
            }
        }
        self.low += i;
        self.last = x;
        if met {
            return true;
        }
        if self.held != entry.tail {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(width));
            read_tail(store, &entry, &mut self.tail);
            self.held = entry.tail;
        }
        let tail = (&self.tail, entry.ids);
        let found = tail_position(tail, index(self.held), x);
        #[cfg(verus_keep_ghost)]
        proof! {
            match found {
                Some(k) => {
                    assert(entry.ids.all(self.tail@)[k as int] == nth_of(store, leaf, entry.sorted + k, entry.ids));
                    assert(Want::Target.admits(es[entry.sorted + k], x));
                }
                None => {
                    assert forall|k: int| 0 <= k < entry.sorted + entry.tail implies !Want::Target.admits(#[trigger] es[k], x) by {
                        if k >= entry.sorted {
                            let t = k - entry.sorted;
                            assert(tail.0@ == self.tail@ && tail.1 == entry.ids);
                            assert(entry.ids.all(self.tail@)[t] != x);
                            assert(entry.ids.all(self.tail@)[t] == nth_of(store, leaf, entry.sorted + t, entry.ids));
                        }
                    }
                }
            }
        }
        found.is_some()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Whether the bucket holds an edge to `target`, one of many looked up in ascending order,
    /// which `seek` has come through: a hub then need not be searched from the top for each.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            old(seek).fits_in(store, *self, width),
        ensures
            final(seek).fits_in(store, *self, width),
            r == exists|k: int| 0 <= k < self.edges_in(store, width).len()
                && #[trigger] self.edges_in(store, width)[k].0 == target,
    ))]
    pub(crate) fn contains_next<M: Memory>(
        &self,
        store: &Store<M>,
        seek: &mut Seek,
        target: u32,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
        }
        if let Tier::Hub { directory, .. } = self.head.tier {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(self.head), Ghost(width.size() as int));
            let held = seek.contains(store, directory, target);
            return held;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        self.contains(store, target)
    }
}
