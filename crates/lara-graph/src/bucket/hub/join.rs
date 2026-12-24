//! Joining two leaves of a hub's directory that removals left far from full: the second's edges
//! go after the first's, whose tail is merged first, the directory stops listing the second,
//! and its page goes back to the store.

pub(super) mod even;
#[cfg(verus_keep_ghost)]
mod evened;
use super::gather;
#[cfg(verus_keep_ghost)]
use super::joined::*;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{
    Entry, Path, header, index, leaf_cap, merge_tail, remove_entry, respell, shift, value_at,
    values_of,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::{bucket_edges, bucket_ok, bucket_set, grew, stored, took_run};
use crate::bucket::{Bucket, Removed, Scratch, Spot, Tier};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Place, changed, in_place, records_kept};
use crate::edge::Width;
use crate::store::ids::Ids;
use crate::store::memory::Memory;
use crate::store::{Class, Store};

/// Copies the `nm.1` edges of the leaf at `leaves.1` after the `nm.0` of the leaf at
/// `leaves.0`, targets `shape.1` wide and values
/// `shape.0` bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        shape.0 <= MAX_WIDTH,
        nm.0 + nm.1 <= leaf_cap_of(shape.0 as int, shape.1),
        leaves.0 % PAGE == 0,
        leaves.1 % PAGE == 0,
        leaves.0 != leaves.1,
        old(store).owns(leaves.0 as int, PAGE as int),
        old(store).owns(leaves.1 as int, PAGE as int),
        leaves.0 + PAGE <= u64::MAX,
        leaves.1 + PAGE <= u64::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        ({
            let (n, m, w) = (nm.0 as int, nm.1 as int, shape.0 as int);
            let ids = shape.1;
            let (a0, a1) = (leaf_arrays(leaves.0, w, ids), leaf_arrays(leaves.1, w, ids));
            let (after, before) = (final(store).owned(), old(store).owned());
            &&& after.dom() == before.dom()
            &&& forall|a: nat| #[trigger] before.contains_key(a) && !(leaves.0 <= a < leaves.0 + BODY)
                ==> after[a] == before[a]
            &&& bytes_of(after, a0.0 as nat, ids.off(n as int) as nat) == bytes_of(before, a0.0 as nat, ids.off(n as int) as nat)
            &&& bytes_of(after, a0.1 as nat, (w * n) as nat) == bytes_of(before, a0.1 as nat, (w * n) as nat)
            &&& bytes_of(after, (a0.0 + ids.off(n as int)) as nat, ids.off(m as int) as nat) == bytes_of(before, a1.0 as nat, ids.off(m as int) as nat)
            &&& bytes_of(after, (a0.1 + w * n) as nat, (w * m) as nat) == bytes_of(before, a1.1 as nat, (w * m) as nat)
        }),
))]
fn copy_after<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    leaves: (u64, u64),
    nm: (u32, u32),
    shape: (usize, Ids),
) {
    let (width, ids) = shape;
    let ((first, second), (n, m)) = (leaves, nm);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost before = *store;
        lemma_leaf(w, n as int, ids);
        lemma_leaf(w, m as int, ids);
        lemma_leaf(w, (n + m) as int, ids);
        assert(w * n + w * m == w * (n + m) && 0 <= w * n) by (nonlinear_arith) requires 0 <= n, 0 <= m, 0 <= w;
    }
    if m == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let (a0, a1) = (leaf_arrays(first, w, ids), leaf_arrays(second, w, ids));
            lemma_no_bytes(store.owned(), store.owned(), (a0.0 + ids.off(n as int)) as nat, a1.0 as nat);
            lemma_no_bytes(store.owned(), store.owned(), (a0.1 + w * n) as nat, a1.1 as nat);
        }
        return;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let (a0, a1) = (leaf_arrays(first, w, ids), leaf_arrays(second, w, ids));
        assert(m * w == w * m && n * w == w * n) by (nonlinear_arith);
        assert(store.owns(a1.1 as int, w * m) && store.owns(a0.1 + w * n, w * m)) by {
            assert forall|a: nat| a1.1 <= a < a1.1 + w * m implies #[trigger] store.owned().dom().contains(a) by {}
            assert forall|a: nat| a0.1 + w * n <= a < a0.1 + w * n + w * m implies #[trigger] store.owned().dom().contains(a) by {}
        }
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        second,
        first + ids.offset(n),
        ids.span(index(m)),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m1 = *store;
    }
    if width > 0 {
        shift(
            store,
            scratch.one.as_mut_slice(),
            values_of((second, ids), width),
            value_at((first, ids), n, width),
            index(m) * width,
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_join_copied(store, &m1, &before, leaves, (n as int, m as int), w, ids);
    }
}

/// Joins the leaf of `path`, entry `at.1` of the `at.2` the directory at `at.0` lists, and the
/// next one, which together hold at most a leaf of edges: the next one's edges go after the
/// leaf's, whose tail is merged first, the directory stops listing the next one, and its page
/// goes back to the store. Then, unless the directory is the top `hub.0` itself, gathers the
/// directory where `hub.1` belongs with a neighbour ([`gather::gather`]).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(path): Ghost<Path>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, width as int),
        path_ok(old(store), top, path),
        at == (path.directory, path.leaf, path.leaves),
        hub.0 == top,
        path.leaf + 1 < path.leaves,
        ({
            let (a, b) = (entry_in(old(store), path.directory as int, path.leaf as int), entry_in(old(store), path.directory as int, path.leaf + 1));
            a.sorted + a.tail + b.sorted + b.tail <= leaf_cap_of(width as int, meeting_spec(a, b))
        }),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count, width as int),
        hub_edges(final(store), top, width as int).to_multiset() == hub_edges(old(store), top, width as int).to_multiset(),
        hub_shrunk(final(store), old(store), top),
))]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that the joined leaves hold the edges of both"
)]
fn join_leaves<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    at: (u64, u32, u32),
    hub: (u64, u32),
    width: usize,
) {
    let (directory, l, leaves) = at;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost next = Path { leaf: (path.leaf + 1) as u32, ..path };
        let ghost pos = path_pos(store, top, path);
        lemma_path(store, top, count, w, path);
        assert(path_pos(store, top, next) == pos + 1);
        lemma_path(store, top, count, w, next);
    }
    let mut first = Entry::read(store, directory, l);
    let mut second = Entry::read(store, directory, l + 1);
    let ids = meeting(&first, &second);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = *store;
        lemma_leaf(w, 0, first.ids);
        lemma_leaf(w, 0, second.ids);
        lemma_leaf(w, 0, ids);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count), Ghost(path));
    respell(store, scratch, (directory, l), &mut first, (width, ids));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost one = *store;
        lemma_path(store, top, count, w, next);
        assert(hub_leaves(store, top)[pos + 1] == second);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count), Ghost(next));
    respell(
        store,
        scratch,
        (directory, l + 1),
        &mut second,
        (width, ids),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost both = *store;
        lemma_path(store, top, count, w, path);
        assert(hub_leaves(store, top)[pos] == first);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count), Ghost(path));
    merge_tail(store, scratch, (directory, l), &mut first, width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
        assert(path_pos(store, top, next) == pos + 1);
        lemma_path(store, top, count, w, next);
        lemma_path(store, top, count, w, path);
        assert(hub_leaves(store, top)[pos + 1] == second);
        evened::lemma_frame_twice(&both, &one, &start, top);
        evened::lemma_frame_twice(&mid, &both, &start, top);
    }
    let (n, m) = (first.sorted, second.len());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        lemma_join_room(store, (top, count, w), path);
        lemma_leaf(w, n as int, ids);
        lemma_leaf(w, m as int, ids);
        lemma_leaf(w, (n + m) as int, ids);
        assert(w * n + w * m == w * (n + m) && 0 <= w * n) by (nonlinear_arith) requires 0 <= n, 0 <= m, 0 <= w;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(store.owns(first.leaf as int, PAGE as int) && store.owns(second.leaf as int, PAGE as int));
    }
    copy_after(
        store,
        scratch,
        (first.leaf, second.leaf),
        (n, m),
        (width, ids),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost copied = *store;
    }
    let joined = Entry {
        sorted: n + second.sorted,
        tail: second.tail,
        ..first
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&mid, directory as int, l as int);
        lemma_entry_in_fits(&mid, directory as int, l + 1);
    }
    joined.write(store, directory, l);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost written = *store;
        lemma_join_listing(store, &copied, &mid, (top, count, w), path, joined);
    }
    remove_entry(store, scratch, (directory, l + 1, leaves), 0);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost after = *store;
        assert(joined == joined_entry((entry_in(&mid, directory as int, l as int), entry_in(&mid, directory as int, l + 1))));
        assert(table(&after, directory as int) =~= table(&mid, directory as int).update(l as int, joined).remove(l + 1));
        assert(only_page(&after, &copied, directory as int));
        assert(leaves_joined(&after, &copied, &mid, (top, count, w), path));
        lemma_leaves_joined(&after, &copied, &mid, (top, count, w), path);
    }
    store.give(Class::page(), second.leaf);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        lemma_pages(&mid, top, count, w);
        assert(hub_pages(&mid, top)[leaf_at(&mid, top, pos + 1)] == hub_leaves(&mid, top)[pos + 1].leaf);
        assert(hub_pages(&mid, top)[leaf_at(&mid, top, 0)] == hub_leaves(&mid, top)[0].leaf);
        assert(leaf_ok(&mid, hub_leaves(&mid, top)[pos + 1], w));
        lemma_join_done(store, &after, &mid, old(store), (top, count, w), leaf_at(&mid, top, pos + 1));
        let ghost joined = *store;
    }
    if directory == hub.0 {
        return;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(w));
    gather::gather(store, scratch, hub);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_shrunk_then(store, &joined, old(store), top);
    }
}

/// Whether leaves `a` and `b`, with values `width` bytes each, are joined: they hold at most half a
/// leaf between them, or one of them is empty.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
        a.sorted + a.tail <= leaf_cap_of(width as int, a.ids),
        b.sorted + b.tail <= leaf_cap_of(width as int, b.ids),
    ensures
        r ==> a.sorted + a.tail + b.sorted + b.tail <= leaf_cap_of(width as int, meeting_spec(*a, *b)),
))]
fn joinable(a: &Entry, b: &Entry, width: usize) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width as int, 0, a.ids);
        lemma_leaf(width as int, 0, b.ids);
    }
    a.len() + b.len() <= leaf_cap(meeting(a, b), width) / 2 || a.len() == 0 || b.len() == 0
}

#[cfg(verus_keep_ghost)]
verus! {

/// How wide the targets are of a leaf that takes the edges of both `a` and `b`: as wide as the
/// wider one's, but an empty one's do not count.
pub(super) open spec fn meeting_spec(a: Entry, b: Entry) -> Ids {
    if a.sorted + a.tail == 0 {
        b.ids
    } else if b.sorted + b.tail == 0 {
        a.ids
    } else {
        a.ids.or_spec(b.ids)
    }
}

} // verus!

/// `meeting_spec`: how wide the targets are of a leaf that takes the edges of both `a` and `b`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        a.sorted + a.tail <= u32::MAX,
        b.sorted + b.tail <= u32::MAX,
    ensures
        r == meeting_spec(*a, *b),
))]
fn meeting(a: &Entry, b: &Entry) -> Ids {
    if a.len() == 0 {
        return b.ids;
    }
    if b.len() == 0 {
        return a.ids;
    }
    a.ids.or(b.ids)
}

/// Whether [`Bucket::shrink_hub`] joined two leaves, so that a directory lists one fewer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(in crate::bucket) enum Joined {
    /// Two leaves became one.
    Leaves,
    /// Nothing moved.
    Kept,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Joins the leaf of a hub bucket where the edge `hint.1` was removed, once removals left it
    /// at most a quarter full, with the leaf before or after it in its directory, when the two
    /// hold at most half a leaf, or it is empty.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            bucket_ok(old(store), node, *self, hint.0),
            stored(old(store), node, *self),
            self.head_of().tier is Hub,
            hint.1 matches Removed::At(s) ==> self.lists(old(store), s),
        ensures
            final(store).spare() >= old(store).spare(),
            final(store).id() == old(store).id(),
            final(scratch).ready(),
            took_run(final(store), old(store), node, (*self, *self), hint.0, Seq::empty()),
            forall|x: nat| #[trigger] final(store).owned().contains_key(x) ==> old(store).owned().contains_key(x),
            records_kept(final(store), old(store)),
    ))]
    pub(in crate::bucket) fn shrink_hub<M: Memory>(
        &self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        hint: (Width, Removed),
    ) -> Joined {
        let (width, removed) = hint;
        let Tier::Hub { directory: top, .. } = self.head.tier else {
            return Joined::Kept;
        };
        let w = width.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost count = match self.head.tier {
                Tier::Hub { count, .. } => count,
                _ => 0,
            };
            let ghost wi = w as int;
            let ghost hub = (top as int, count as int, wi);
            self.lemma_hub_kept(store, node, width);
            self.lemma_lists(store, match removed { Removed::At(s) => s, Removed::To(_) => Spot::Index(0) });
        }
        let (directory, l) = match removed {
            Removed::At(Spot::Leaf {
                directory, entry, ..
            }) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let p = lemma_path_of(store, top as int, directory, entry);
                    lemma_path(store, top as int, count as int, wi, p);
                    lemma_tables(store, top as int, count as int, wi);
                    lemma_directory(store, top as int, count as int, wi, path_r(store, top as int, p));
                }
                (directory, entry)
            }
            Removed::At(Spot::Index(_)) => return Joined::Kept,
            Removed::To(target) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(count as int), Ghost(wi));
                let path = Path::to(store, top, target);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_leads_to(store, top as int, path);
                }
                (path.directory, path.leaf)
            }
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost path = lemma_path_of(store, top as int, directory, l);
            lemma_path(store, top as int, count as int, wi, path);
            lemma_tables(store, top as int, count as int, wi);
            lemma_directory(store, top as int, count as int, wi, path_r(store, top as int, path));
            lemma_leaf(wi, 0, Ids::Short);
            lemma_leaf(wi, 0, Ids::Long);
        }
        let entry = Entry::read(store, directory, l);
        let (here, fence) = (entry.len(), entry.fence);
        let cap = leaf_cap(entry.ids, w);
        if here > cap / 4 {
            return Joined::Kept;
        }
        let leaves = header(store, directory).0;
        if leaves < 2 {
            return Joined::Kept;
        }
        if l + 1 < leaves {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_join_room(store, hub, path);
                lemma_path(store, top as int, count as int, wi, Path { leaf: (l + 1) as u32, ..path });
            }
            let next = Entry::read(store, directory, l + 1);
            if joinable(&entry, &next, w) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(top as int), Ghost(count as int), Ghost(path));
                join_leaves(store, scratch, (directory, l, leaves), (top, fence), w);
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_hub_joined(store, old(store), node, width);
                }
                return Joined::Leaves;
            }
        }
        let mut joined = Joined::Kept;
        if l > 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost back = Path { leaf: (l - 1) as u32, ..path };
                lemma_join_room(store, hub, back);
                lemma_path(store, top as int, count as int, wi, back);
            }
            let before = Entry::read(store, directory, l - 1);
            if joinable(&before, &entry, w) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(top as int), Ghost(count as int), Ghost(back));
                join_leaves(store, scratch, (directory, l - 1, leaves), (top, fence), w);
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_hub_joined(store, old(store), node, width);
                }
                joined = Joined::Leaves;
            }
        }
        joined
    }
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

impl Bucket {
    /// A hub bucket left as it was took no edges, and its hub is right.
    pub(in crate::bucket) proof fn lemma_hub_kept<M: Memory>(self, store: &Store<M>, node: int, width: Width)
        requires
            store.wf(),
            bucket_ok(store, node, self, width),
            stored(store, node, self),
            self.head_of().tier is Hub,
        ensures
            took_run(store, store, node, (self, self), width, Seq::empty()),
            self.head_of().tier matches Tier::Hub { count, directory } && hub_ok(store, directory as int, count as int, width.size() as int),
    {
        if let Tier::Hub { directory, .. } = self.head_of().tier {
            hub_shrunk_refl(store, directory as int);
        }
        self.lemma_hub_joined(store, store, node, width);
    }

    /// A hub bucket whose hub shrank ([`hub_shrunk`]), right and holding the same edges, took
    /// no edges.
    pub(super) proof fn lemma_hub_joined<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, width: Width)
        requires
            bucket_ok(before, node, self, width),
            stored(before, node, self),
            after.wf(),
            after.id() == before.id(),
            records_kept(after, before),
            self.head_of().tier matches Tier::Hub { count, directory } && {
                &&& hub_ok(after, directory as int, count as int, width.size() as int)
                &&& hub_edges(after, directory as int, width.size() as int).to_multiset()
                    == hub_edges(before, directory as int, width.size() as int).to_multiset()
                &&& hub_shrunk(after, before, directory as int)
            },
        ensures
            took_run(after, before, node, (self, self), width, Seq::empty()),
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        if let Tier::Hub { count, directory } = self.head_of().tier {
            let top = directory as int;
            let (sb, sa) = (bucket_set(before, self), bucket_set(after, self));
            lemma_pages_placed(before, top);
            lemma_pages_placed(after, top);
            assert forall|x: nat| #[trigger] sa.contains(x) implies sb.contains(x) by {
                assert(in_pages(hub_pages(after, top), x as int));
            }
            assert forall|x: nat| #[trigger] in_place(self.place_of(), x as int)
                implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
                if !(self.place_of() is Record) {
                    assert(before.owned().dom().contains(x));
                }
                assert(!sb.contains(x));
                assert(!in_pages(hub_pages(before, top), x as int));
            }
            if !(self.place_of() is Record) {
                let (at, len) = crate::bucket::span_of(self.place_of());
                assert forall|k: nat| at <= k < at + len implies #[trigger] after.owned().dom().contains(k) by {
                    assert(in_place(self.place_of(), k as int));
                }
                assert(bytes_of(after.owned(), at as nat, len as nat) =~= bytes_of(before.owned(), at as nat, len as nat)) by {
                    assert forall|k: int| 0 <= k < len implies #[trigger] after.owned()[(at + k) as nat] == before.owned()[(at + k) as nat] by {
                        assert(in_place(self.place_of(), at + k));
                    }
                }
            }
            let r = sb + sa;
            assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !r.contains(a) && !in_place(self.place_of(), a as int)
                implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
                assert(!in_pages(hub_pages(before, top), a as int));
            }
            assert(changed(after, before, node, self, r));
            assert(bucket_ok(after, node, self, width));
            assert(grew(after, before, self, self));
            let m = bucket_edges(before, self, width).to_multiset();
            assert(m.add(Seq::<(u32, Seq<u8>)>::empty().to_multiset()) =~= m);
        }
    }
}

/// A hub that shrank twice shrank.
proof fn lemma_shrunk_then<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, top: int)
    requires
        hub_shrunk(after, mid, top),
        hub_shrunk(mid, before, top),
    ensures
        hub_shrunk(after, before, top),
{
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_pages(hub_pages(before, top), a as int)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        if in_pages(hub_pages(mid, top), a as int) {
            assert(in_pages(hub_pages(before, top), a as int));
        }
    }
}

/// A store is a shrunk hub of itself.
proof fn hub_shrunk_refl<M: Memory>(store: &Store<M>, top: int)
    ensures
        hub_shrunk(store, store, top),
{
}

} // verus!
