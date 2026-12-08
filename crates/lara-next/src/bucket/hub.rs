//! Hub buckets: 4 KiB leaves under a directory page of fences.
//!
//! A leaf is `[targets; L][values; L]` with `L = 4096 / (4 + width)`: a sorted part, then an
//! unsorted tail of up to [`TAIL`] edges, merged into the sorted part when it fills. The
//! directory lists the leaves in order, each with its fence (no target of the leaf is below it,
//! and none of a later leaf is below the later fence), its page, and its sorted and tail counts.
//! A leaf that fills splits in half, or, when it is the last and the new target is past all of
//! it, gets a new leaf after it. Copies of a target equal to a fence can stay in the leaf before
//! it.
//!
//! A directory lists up to [`DIRECTORY_MAX`] leaves. When one fills, it splits in half under a
//! root page, which lists directories the same way (each with the fence of its first leaf); a
//! directory page's third byte is its level, 0 for leaves and 1 for directories.
//!
//! # Proof
//!
//! Checked by Verus (`just verus-next`) against `model`: a hub is its directories' entries,
//! flattened into its leaves, and holds the multiset of its leaves' edges; `hub_ok` keeps its
//! pages the graph's and apart, each leaf's sorted part ascending, and the fences right. [`find`]
//! finds an edge to the target when the hub holds one; `append_tail`, `merge_tail` and
//! `remove_in_leaf` keep the hub right and add, keep or remove one edge of the multiset, touching
//! only the hub's pages (`edits`). Not yet checked: splitting leaves and directories, making a
//! hub, and the bucket's insert and remove that drive them.

#[cfg(verus_keep_ghost)]
mod edits;
#[cfg(verus_keep_ghost)]
mod model;
#[cfg(verus_keep_ghost)]
mod regroup;
#[cfg(verus_keep_ghost)]
mod shape;

use super::fence::entry_for;
#[cfg(verus_keep_ghost)]
use super::fence::{
    fence_of, fenced, fences_ascend, leaf_for, lemma_fewer_keeps, lemma_insert_keeps,
    lemma_walk_finds,
};
#[cfg(verus_keep_ghost)]
use super::merge::{
    ascending, by_target, copied, holds, in_order, indices, key_of, lemma_key, lemma_map_multiset,
    named,
};
use super::run::{append_at, remove_at};
#[cfg(verus_keep_ghost)]
use super::run::{
    kept_outside, lemma_read_key, lemma_same_edges, lemma_zip, run_edges, run_of, vals_of, zip,
};
use super::search::{lower_bound, word};
#[cfg(verus_keep_ghost)]
use super::search::{run_ascending, word_of};
use super::{
    Bucket, DIRECTORY_HEADER, DIRECTORY_MAX, ENTRY, Scratch, Spot, TAIL, TAIL_ROOM, Tier, index,
    merge, page_of, shift,
};
#[cfg(verus_keep_ghost)]
use super::{page_spec, records_kept};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::Width;
use crate::le;
#[cfg(verus_keep_ghost)]
use crate::le::{lemma_u32, u16_bytes, u16_of, u32_bytes, u32_of, window};
use crate::store::{Class, PAGE, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, lemma_inside, lemma_outside, owned, placed_map};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use edits::*;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use model::*;
#[cfg(verus_keep_ghost)]
use regroup::*;
#[cfg(verus_keep_ghost)]
use shape::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How many edges a leaf holds with values of `width` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
    ensures
        r == leaf_cap_of(width as int),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no `u64::from(usize)` or `u32::try_from(u64)`; both are below 4097"
)]
pub(super) fn leaf_cap(width: usize) -> u32 {
    (PAGE / (4 + width as u64)) as u32
}

/// Where the value of edge `i` of the leaf at `leaf` is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
        leaf + PAGE <= u64::MAX,
        i < leaf_cap_of(width as int),
    ensures
        r == leaf_arrays(leaf, width as int).1 + width * i,
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn value_at(leaf: u64, i: u32, width: usize) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width as int, i as int);
        assert(i * width == width * i) by (nonlinear_arith);
    }
    values_of(leaf, width) + u64::from(i) * width as u64
}

/// Where the values of the leaf at `leaf` start.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
        leaf + PAGE <= u64::MAX,
    ensures
        r == leaf_arrays(leaf, width as int).1,
))]
fn values_of(leaf: u64, width: usize) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width as int, 0);
    }
    leaf + u64::from(leaf_cap(width)) * 4
}

/// How many entries the directory at `directory` lists, and its level.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(directory as int, 4),
    ensures
        r == (count_of(word_of(store, directory as int)), level_of(word_of(store, directory as int))),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u8::try_from(u32)`; the level is masked to 8 bits"
)]
fn header<M: Memory>(store: &Store<M>, directory: u64) -> (u32, u8) {
    let word = word(store, directory);
    (word & 0xFFFF, (word >> 16 & 0xFF) as u8)
}

/// Writes the directory's header: `count` entries of `level`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(directory as int, 4),
        count <= 0xFFFF,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(store).owned() == placed_map(old(store).owned(), directory as int, u32_bytes(header_word(count, level))),
        count_of(header_word(count, level)) == count,
        level_of(header_word(count, level)) == level,
        word_of(final(store), directory as int) == header_word(count, level),
))]
fn set_header<M: Memory>(store: &mut Store<M>, directory: u64, count: u32, level: u8) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
    }
    let word = count | u32::from(level) << 16;
    store.write(directory, &le::u32_to(word));
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_header_word(count, level);
        lemma_header_written(store, before, directory as int, word);
    }
}

/// Lists `entry` as entry `k` of the directory at `directory`, which lists `n` (`place` is the
/// three): the entries from `k` on move one up, and the header counts one more, at `level`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        page_ok(old(store), place.0 as int),
        count_of(word_of(old(store), place.0 as int)) == place.2,
        place.1 <= place.2 < DIRECTORY_MAX,
        entry_fits(*entry),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        only_page(final(store), old(store), place.0 as int),
        table(final(store), place.0 as int) == table(old(store), place.0 as int).insert(place.1 as int, *entry),
        level_of(word_of(final(store), place.0 as int)) == level,
))]
fn insert_entry<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    place: (u64, u32, u32),
    level: u8,
    entry: &Entry,
) {
    let (directory, k, n) = place;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost d = directory as int;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_place(d, n as int);
        lemma_entry_place(d, k as int);
        assert(store.owns(entry_spec(d, k as int), ENTRY * (n - k) + ENTRY));
    }
    let after = entry_at(directory, k);
    shift(
        store,
        scratch.one.as_mut_slice(),
        after,
        after + ENTRY,
        index(n - k) * 12,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m1 = store.owned();
    }
    entry.write(store, directory, k);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m2 = store.owned();
    }
    set_header(store, directory, n + 1, level);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_inserted(store, &before, d, (k as int, n as int), *entry, (m1, m2), header_word((n + 1) as u32, level));
    }
}

/// Where a leaf's entry is: its directory, the root above that, if any, and its index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
struct Path {
    /// The root, the directory's index in it, and how many it lists.
    root: Option<(u64, u32, u32)>,
    /// The directory listing the leaf.
    directory: u64,
    /// How many leaves the directory lists.
    leaves: u32,
    /// The leaf's index in it.
    leaf: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Path {
    /// The path to the leaf where `target` belongs in the hub under `top`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
        requires
            store.wf(),
            hub_ok(store, top as int, count, width),
        ensures
            path_ok(store, top as int, r),
            leaf_for(hub_fences(store, top as int), target, path_pos(store, top as int, r)),
    ))]
    fn to<M: Memory>(store: &Store<M>, top: u64, target: u32) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_tables(store, top as int, count, width);
        }
        let (count_top, level) = header(store, top);
        let (root, directory) = if level == 0 {
            (None, top)
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_root(store, top as int, count, width);
            }
            let r = entry_for(store, top, count_top, target);
            (Some((top, r, count_top)), Entry::read(store, top, r).leaf)
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost r: int = match root {
                None => 0,
                Some(x) => x.1 as int,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_directory(store, top as int, count, width, r);
        }
        let leaves = header(store, directory).0;
        let leaf = entry_for(store, directory, leaves, target);
        let path = Self {
            root,
            directory,
            leaves,
            leaf,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_path_to(store, (top as int, count, width), path, target);
        }
        path
    }

    /// The path to the leaf before, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
        requires
            store.wf(),
            hub_ok(store, top, count, width),
            path_ok(store, top, self),
        ensures
            match r {
                Some(p) => path_ok(store, top, p) && path_pos(store, top, p) == path_pos(store, top, self) - 1,
                None => path_pos(store, top, self) == 0,
            },
    ))]
    fn back<M: Memory>(self, store: &Store<M>) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_tables(store, top, count, width);
        }
        if self.leaf > 0 {
            return Some(Self {
                leaf: self.leaf - 1,
                ..self
            });
        }
        let (root, r, count_top) = self.root?;
        if r == 0 {
            return None;
        }
        let r = r - 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_root(store, top, count, width);
            lemma_directory(store, top, count, width, r as int);
        }
        let directory = Entry::read(store, root, r).leaf;
        let leaves = header(store, directory).0;
        Some(Self {
            root: Some((root, r, count_top)),
            directory,
            leaves,
            leaf: leaves - 1,
        })
    }
}

/// Where directory entry `i` is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        entry_spec(directory as int, i as int) + ENTRY <= u64::MAX,
    ensures
        r == entry_spec(directory as int, i as int),
))]
fn entry_at(directory: u64, i: u32) -> u64 {
    directory + DIRECTORY_HEADER + u64::from(i) * ENTRY
}

/// A directory entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(super) struct Entry {
    /// No target of the leaf is below this.
    pub(in crate::bucket) fence: u32,
    /// The leaf page's offset.
    pub(in crate::bucket) leaf: u64,
    /// Edges in the sorted part.
    pub(in crate::bucket) sorted: u32,
    /// Edges in the tail after it.
    pub(in crate::bucket) tail: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Entry {
    /// Entry `i` of the directory at `directory`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            store.owns(entry_spec(directory as int, i as int), ENTRY as int),
            entry_spec(directory as int, i as int) + ENTRY <= u64::MAX,
        ensures
            r == entry_in(store, directory as int, i as int),
    ))]
    pub(super) fn read<M: Memory>(store: &Store<M>, directory: u64, i: u32) -> Self {
        let mut bytes = [0; 12];
        store.read(entry_at(directory, i), &mut bytes);
        Self::decode(&bytes)
    }

    /// The entry in `bytes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            bytes@.len() == ENTRY,
        ensures
            r == entry_of(bytes@),
    ))]
    pub(super) fn decode(bytes: &[u8]) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(bytes@, 0, 4) == bytes@.subrange(0, 4));
            assert(window(bytes@, 4, 4) == bytes@.subrange(4, 8));
            assert(window(bytes@, 8, 2) == bytes@.subrange(8, 10));
            assert(window(bytes@, 10, 2) == bytes@.subrange(10, 12));
            lemma_u32();
        }
        Self {
            fence: le::u32_at(bytes, 0),
            leaf: u64::from(le::u32_at(bytes, 4)) * PAGE,
            sorted: u32::from(le::u16_at(bytes, 8)),
            tail: u32::from(le::u16_at(bytes, 10)),
        }
    }

    /// The entry's bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.sorted <= u16::MAX,
            self.tail <= u16::MAX,
        ensures
            r@ == entry_bytes(*self),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus has no specification of `u16::try_from(u32)`; both counts fit, as required"
    )]
    fn encode(&self) -> [u8; 12] {
        let mut bytes = [0; 12];
        le::put_u32(&mut bytes, 0, self.fence);
        le::put_u32(&mut bytes, 4, page_of(self.leaf));
        le::put_u16(&mut bytes, 8, self.sorted as u16);
        le::put_u16(&mut bytes, 10, self.tail as u16);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_u32();
            assert(u32_bytes(self.fence).len() == 4 && u32_bytes(page_spec(self.leaf)).len() == 4);
            assert(bytes@ =~= entry_bytes(*self));
        }
        bytes
    }

    /// Writes the entry as entry `i`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(store).owns(entry_spec(directory as int, i as int), ENTRY as int),
            entry_spec(directory as int, i as int) + ENTRY <= u64::MAX,
            self.sorted <= u16::MAX,
            self.tail <= u16::MAX,
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() == old(store).spare(),
            records_kept(final(store), old(store)),
            final(store).owned() == placed_map(old(store).owned(), entry_spec(directory as int, i as int), entry_bytes(*self)),
    ))]
    fn write<M: Memory>(&self, store: &mut Store<M>, directory: u64, i: u32) {
        store.write(entry_at(directory, i), &self.encode());
    }

    /// The leaf page's offset.
    pub(super) const fn leaf(&self) -> u64 {
        self.leaf
    }

    /// How many edges the leaf holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.sorted + self.tail <= u32::MAX,
        ensures
            r == self.sorted + self.tail,
    ))]
    pub(super) const fn len(&self) -> u32 {
        self.sorted + self.tail
    }

    /// How many edges the leaf's sorted part holds.
    pub(super) const fn sorted(&self) -> u32 {
        self.sorted
    }
}

/// Whether the hub under `top` can take a leaf more: its root has room for a directory more.
pub(super) fn has_room<M: Memory>(store: &Store<M>, top: u64) -> bool {
    let (count, level) = header(store, top);
    level == 0 || count < DIRECTORY_MAX
}

/// Where an edge to `target` is in the hub under `top`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_ok(store, top as int, count, width),
    ensures
        match r {
            Some(Spot::Leaf { directory, entry, leaf, index }) => {
                let e = entry_in(store, directory as int, entry as int);
                &&& e.leaf == leaf
                &&& index < e.sorted + e.tail
                &&& leaf_edges(store, e, width)[index as int].0 == target
                &&& exists|i: int| 0 <= i < hub_leaves(store, top as int).len() && #[trigger] hub_leaves(store, top as int)[i] == e
            },
            Some(Spot::Index(_)) => false,
            None => forall|i: int| 0 <= i < hub_leaves(store, top as int).len()
                ==> !(#[trigger] hub_targets(store, top as int, width)[i]).contains(target),
        },
))]
pub(super) fn find<M: Memory>(store: &Store<M>, top: u64, target: u32) -> Option<Spot> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(width));
    let mut path = Path::to(store, top, target);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t = top as int;
        let ghost k = path_pos(store, t, path);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            hub_ok(store, t, count, width),
            t == top,
            path_ok(store, t, path),
            leaf_for(hub_fences(store, t), target, k),
            path_pos(store, t, path) <= k,
            forall|j: int| path_pos(store, t, path) < j <= k ==> {
                &&& hub_fences(store, t)[j] == target
                &&& !(#[trigger] hub_targets(store, t, width)[j]).contains(target)
            },
        decreases path_pos(store, t, path),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_path(store, t, count, width, path);
        }
        let entry = Entry::read(store, path.directory, path.leaf);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pos = path_pos(store, t, path);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width));
        let found = find_in_leaf(store, &entry, target);
        if let Some(index) = found {
            return Some(Spot::Leaf {
                directory: path.directory,
                entry: path.leaf,
                leaf: entry.leaf,
                index,
            });
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let targets = hub_targets(store, t, width);
            assert(targets[pos] =~= leaf_edges(store, entry, width).map_values(|x: (u32, Seq<u8>)| x.0));
            if targets[pos].contains(target) {
                let k2 = choose|k2: int| 0 <= k2 < targets[pos].len() && targets[pos][k2] == target;
                assert(leaf_edges(store, entry, width)[k2].0 == target);
            }
            assert(hub_fences(store, t)[pos] == entry.fence);
        }
        if entry.fence != target {
            #[cfg(verus_keep_ghost)]
            proof! {
                let (fences, targets) = (hub_fences(store, t), hub_targets(store, t, width));
                assert forall|m: int| 0 <= m < hub_leaves(store, t).len() implies !(#[trigger] targets[m]).contains(target) by {
                    if targets[m].contains(target) {
                        lemma_walk_finds(fences, targets, target, k, m);
                        if m < pos {
                            assert(fences[pos] == target);
                        }
                    }
                }
            }
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(count), Ghost(width));
        let back = path.back(store);
        let Some(earlier) = back else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let (fences, targets) = (hub_fences(store, t), hub_targets(store, t, width));
                assert forall|m: int| 0 <= m < hub_leaves(store, t).len() implies !(#[trigger] targets[m]).contains(target) by {
                    if targets[m].contains(target) {
                        lemma_walk_finds(fences, targets, target, k, m);
                    }
                }
            }
            return None;
        };
        path = earlier;
    }
}

/// Calls `f` with the entry of each leaf of the hub under `top`, in order, and a buffer of two
/// pages.
pub(super) fn each_leaf<M: Memory>(
    store: &Store<M>,
    top: u64,
    buffer: &mut Vec<u8>,
    mut f: impl FnMut(&Entry, &mut [u8]),
) {
    let page = 4096;
    if buffer.len() < 3 * page {
        buffer.resize(3 * page, 0);
    }
    let (table, rest) = buffer.split_at_mut(page);
    let (count, level) = header(store, top);
    let mut each = |directory: u64| {
        let leaves = header(store, directory).0;
        let table = table.get_mut(..index(leaves) * 12).unwrap_or_default();
        store.read(directory + DIRECTORY_HEADER, table);
        for bytes in table.as_chunks::<12>().0 {
            f(&Entry::decode(bytes), rest);
        }
    };
    if level == 0 {
        each(top);
    } else {
        for r in 0..count {
            each(Entry::read(store, top, r).leaf);
        }
    }
}

/// The index of an edge to `target` in the leaf of `entry`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no specification of `u32::try_from(usize)`; a tail holds at most 64 edges"
)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<int>
    requires
        store.wf(),
        leaf_ok(store, *entry, width),
    ensures
        match r {
            Some(i) => i < entry.sorted + entry.tail && leaf_edges(store, *entry, width)[i as int].0 == target,
            None => forall|k: int| 0 <= k < entry.sorted + entry.tail
                ==> #[trigger] leaf_edges(store, *entry, width)[k].0 != target,
        },
))]
fn find_in_leaf<M: Memory>(store: &Store<M>, entry: &Entry, target: u32) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width, (entry.sorted + entry.tail) as int);
        assert forall|a: nat| entry.leaf <= a < entry.leaf + 4 * (entry.sorted + entry.tail)
            implies #[trigger] store.owned().dom().contains(a) by {}
    }
    let i = lower_bound(store, entry.leaf, entry.sorted, target);
    if i < entry.sorted && word(store, entry.leaf + u64::from(i) * 4) == target {
        return Some(i);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_word(store, *entry, width);
        assert forall|k: int| 0 <= k < entry.sorted implies #[trigger] word_of(store, entry.leaf + 4 * k) != target by {
            if k > i {
                assert(word_of(store, entry.leaf + 4 * i) <= word_of(store, entry.leaf + 4 * k));
            }
        }
    }
    if entry.tail == 0 {
        return None;
    }
    let mut bytes = [0; TAIL_BYTES];
    let len = index(entry.tail) * 4;
    let from = entry.leaf + u64::from(entry.sorted) * 4;
    if let Some(part) = bytes.get_mut(..len) {
        store.read(from, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, len as int) == part@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < entry.tail implies #[trigger] key_of(bytes@, k) == word_of(store, from + 4 * k) by {
            lemma_read_key(bytes@, store.owned(), from as int, len as int, k);
        }
    }
    let Some(found) = tail_position(&bytes, index(entry.tail), target) else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| entry.sorted <= k < entry.sorted + entry.tail
                implies #[trigger] word_of(store, entry.leaf + 4 * k) != target by {
                assert(key_of(bytes@, k - entry.sorted) == word_of(store, from + 4 * (k - entry.sorted)));
            }
        }
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(key_of(bytes@, found as int) == word_of(store, from + 4 * found));
    }
    Some(entry.sorted + found as u32)
}

/// The first of the `n` targets in `bytes` equal to `target`, if one is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        4 * n <= TAIL_BYTES,
    ensures
        match r {
            Some(k) => k < n && key_of(bytes@, k as int) == target,
            None => forall|k: int| 0 <= k < n ==> #[trigger] key_of(bytes@, k) != target,
        },
))]
fn tail_position(bytes: &[u8; TAIL_BYTES], n: usize, target: u32) -> Option<usize> {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            4 * n <= TAIL_BYTES,
            forall|j: int| 0 <= j < k ==> #[trigger] key_of(bytes@, j) != target,
        decreases n - k,
    ))]
    while k < n {
        if tail_word(bytes, k) == target {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// Target `k` of a tail read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        4 * k + 4 <= TAIL_BYTES,
    ensures
        r == key_of(bytes@, k as int),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline]
fn tail_word(bytes: &[u8; TAIL_BYTES], k: usize) -> u32 {
    let at = k * 4;
    let word = [bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_key(bytes@, k as int, word@);
    }
    le::u32_from(word)
}

/// Bytes of a leaf's tail read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TAIL_BYTES: usize = 256;

impl Bucket {
    /// Copies the `n` edges of the array whose targets are at `at` and values at `values` into a
    /// hub of one leaf.
    pub(super) fn make_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        (at, array_values, n): (u64, u64, u32),
        width: usize,
    ) {
        let leaf = store.take(Class::PAGE);
        let directory = store.take(Class::PAGE);
        let len = index(n);
        if let Some(bytes) = scratch.one.get_mut(..len * 4) {
            store.read(at, bytes);
            store.write(leaf, bytes);
        }
        if width > 0
            && let Some(bytes) = scratch.one.get_mut(..len * width)
        {
            store.read(array_values, bytes);
            store.write(values_of(leaf, width), bytes);
        }
        let fence = word(store, leaf);
        set_header(store, directory, 1, 0);
        Entry {
            fence,
            leaf,
            sorted: n,
            tail: 0,
        }
        .write(store, directory, 0);
        self.head.tier = Tier::Hub {
            count: n,
            directory,
        };
    }

    /// Inserts into the tail of the leaf where `target` belongs, making room first when the
    /// leaf is full.
    pub(super) fn insert_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        target: u32,
        value: &[u8],
    ) {
        let Tier::Hub { count, directory } = self.head.tier else {
            return;
        };
        let directory = insert_in_hub(store, scratch, directory, (target, value));
        self.head.tier = Tier::Hub {
            count: count + 1,
            directory,
        };
        self.save(store);
    }

    /// Removes the edge at `spot`: a tail edge is replaced by the tail's last, a sorted one closes
    /// the gap.
    pub(super) fn remove_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        spot: Spot,
        width: Width,
    ) {
        let (
            Tier::Hub {
                count,
                directory: top,
            },
            Spot::Leaf {
                directory,
                entry: i,
                index,
                ..
            },
        ) = (self.head.tier, spot)
        else {
            return;
        };
        let mut entry = Entry::read(store, directory, i);
        remove_in_leaf(
            store,
            scratch,
            &mut entry,
            (directory, i, index),
            width.len(),
        );
        self.head.tier = Tier::Hub {
            count: count - 1,
            directory: top,
        };
        self.save(store);
    }
}

/// Inserts `edge` into the hub under `top`, making room first when the leaf it goes to is full
/// ([`insert_in_full`]). Returns the hub's top.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 3,
        old(scratch).ready(),
        hub_ok(old(store), top as int, count, edge.1@.len() as int),
        level_of(word_of(old(store), top as int)) == 0 || count_of(word_of(old(store), top as int)) < DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 3 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r as int, count + 1, edge.1@.len() as int),
        hub_edges(final(store), r as int, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top as int, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_grown(final(store), old(store), (r as int, top as int)),
))]
fn insert_in_hub<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    top: u64,
    edge: (u32, &[u8]),
) -> u64 {
    let (target, value) = edge;
    let width = value.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(w));
    let path = Path::to(store, top, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top as int, count, w, path);
    }
    let mut entry = Entry::read(store, path.directory, path.leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(leaf_ok(store, entry, w));
    }
    if entry.len() >= leaf_cap(width) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hub_ok(store, top as int, count, w));
            assert(path_ok(store, top as int, path));
            assert(entry == entry_in(store, path.directory as int, path.leaf as int));
            assert(entry.sorted + entry.tail >= leaf_cap_of(w));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count));
        let grown = insert_in_full(store, scratch, (top, path), entry, edge);
        return grown;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t = top as int;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count));
    put_in_tail(store, scratch, path, &mut entry, edge);
    top
}

/// Inserts `edge` into the hub under `hub.0`, whose leaf at `hub.1` (with entry `entry`) it goes
/// to is full: the tail is merged, then the directory split if that is full, then a leaf of just
/// the edge appended when the leaf is the last and the edge past it, or else the leaf split.
/// Returns the hub's top.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 3,
        old(scratch).ready(),
        hub_ok(old(store), hub.0 as int, count, edge.1@.len() as int),
        level_of(word_of(old(store), hub.0 as int)) == 0 || count_of(word_of(old(store), hub.0 as int)) < DIRECTORY_MAX,
        path_ok(old(store), hub.0 as int, hub.1),
        leaf_for(hub_fences(old(store), hub.0 as int), edge.0, path_pos(old(store), hub.0 as int, hub.1)),
        entry == entry_in(old(store), hub.1.directory as int, hub.1.leaf as int),
        entry.sorted + entry.tail >= leaf_cap_of(edge.1@.len() as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 3 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r as int, count + 1, edge.1@.len() as int),
        hub_edges(final(store), r as int, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), hub.0 as int, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_grown(final(store), old(store), (r as int, hub.0 as int)),
))]
fn insert_in_full<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    hub: (u64, Path),
    entry: Entry,
    edge: (u32, &[u8]),
) -> u64 {
    let (mut top, mut path) = hub;
    let mut entry = entry;
    let (target, value) = edge;
    let width = value.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
        let ghost top0 = top as int;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top0), Ghost(count));
    merge_tail(store, scratch, path, &mut entry, width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost merged = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_frame_grown(&merged, &before, top0);
    }
    if path.leaves == DIRECTORY_MAX {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top0), Ghost(count), Ghost(w));
        let split = split_directory(store, scratch, path);
        top = split.0;
        path = split.1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_grown_twice(store, &merged, &before, (top as int, top0, top0));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost roomy = *store;
        let ghost t = top as int;
        let ghost pos = path_pos(store, t, path);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_full_leaf(store, (t, count, w), path, entry);
        lemma_directory(store, t, count, w, path_r(path));
        assert(path.leaves < DIRECTORY_MAX);
    }
    let last = word(store, entry.leaf + u64::from(entry.sorted - 1) * 4);
    if path.leaf + 1 == path.leaves && target > last {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(count));
        append_leaf(store, scratch, path, edge);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_grown_twice(store, &roomy, &before, (t, t, top0));
        }
        return top;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count));
    let upper = split_leaf(store, scratch, path, &mut entry, width);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_grown_twice(store, &roomy, &before, (t, t, top0));
        lemma_split_for(hub_fences(&roomy, t), target, pos, upper.fence);
    }
    path.leaves += 1;
    if target >= upper.fence {
        path.leaf += 1;
        entry = upper;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost split = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count));
    put_in_tail(store, scratch, path, &mut entry, edge);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_grown_twice(store, &split, &before, (t, t, top0));
    }
    top
}

/// Writes `edge` at the end of the tail of the leaf of `path` (whose entry is `entry`), merging
/// the tail first when it is full.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, edge.1@.len() as int),
        path_ok(old(store), top, path),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
        old(entry).sorted + old(entry).tail < leaf_cap_of(edge.1@.len() as int),
        leaf_for(hub_fences(old(store), top), edge.0, path_pos(old(store), top, path)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count + 1, edge.1@.len() as int),
        hub_edges(final(store), top, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_grown(final(store), old(store), (top, top)),
))]
fn put_in_tail<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: &mut Entry,
    edge: (u32, &[u8]),
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
    }
    if entry.tail == TAIL {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top), Ghost(count));
        merge_tail(store, scratch, path, entry, edge.1.len());
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_frame_grown(&mid, &before, top);
        lemma_path(&mid, top, count, edge.1@.len() as int, path);
        assert(leaf_ok(&mid, *entry, edge.1@.len() as int));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count));
    append_tail(store, path, entry, edge);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_frame_grown(store, &mid, top);
        lemma_grown_twice(store, &mid, &before, (top, top, top));
    }
}

/// Writes `edge` at the end of the tail of the leaf of `path` (whose entry is `entry`), which has
/// room for it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        hub_ok(old(store), top, count, edge.1@.len() as int),
        path_ok(old(store), top, path),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
        old(entry).sorted + old(entry).tail < leaf_cap_of(edge.1@.len() as int),
        old(entry).tail < TAIL,
        leaf_for(hub_fences(old(store), top), edge.0, path_pos(old(store), top, path)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        hub_ok(final(store), top, count + 1, edge.1@.len() as int),
        hub_edges(final(store), top, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_frame(final(store), old(store), top),
        hub_pages(final(store), top) == hub_pages(old(store), top),
        path_ok(final(store), top, path),
        *final(entry) == entry_in(final(store), path.directory as int, path.leaf as int),
))]
fn append_tail<M: Memory>(store: &mut Store<M>, path: Path, entry: &mut Entry, edge: (u32, &[u8])) {
    let width = edge.1.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
        let ghost n = entry.sorted + entry.tail;
        let ghost hub = (top, count, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, path);
        lemma_leaf(w, n + 1);
        assert(leaf_ok(store, *entry, w));
        assert(store.owns(entry.leaf as int, 4 * (n + 1)));
        assert(w > 0 ==> store.owns(leaf_arrays(entry.leaf, w).1 as int, w * (n + 1)));
    }
    let slot = entry.len();
    let arrays = (entry.leaf, values_of(entry.leaf, width));
    append_at(store, arrays, slot, edge);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    entry.tail += 1;
    if path.leaf == 0 && edge.0 < entry.fence {
        entry.fence = edge.0;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&before, path.directory as int, path.leaf as int);
    }
    entry.write(store, path.directory, path.leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(*entry == tail_grown(entry_in(&before, path.directory as int, path.leaf as int), edge.0, path.leaf == 0));
        lemma_tail_put(store, &mid, &before, hub, path, (edge.0, edge.1@));
    }
}

/// Removes edge `at.2` of the leaf listed as entry `at.1` of the directory at `at.0` (whose
/// entry is `entry`), then rewrites the entry: a tail edge is replaced by the tail's last, a sorted
/// one closes the gap.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(path): Ghost<Path>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, width as int),
        path_ok(old(store), top, path),
        path.directory == at.0,
        path.leaf == at.1,
        *old(entry) == entry_in(old(store), at.0 as int, at.1 as int),
        at.2 < old(entry).sorted + old(entry).tail,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count - 1, width as int),
        hub_edges(final(store), top, width as int).to_multiset()
            == hub_edges(old(store), top, width as int).to_multiset().remove(leaf_edges(old(store), *old(entry), width as int)[at.2 as int]),
        hub_frame(final(store), old(store), top),
        hub_pages(final(store), top) == hub_pages(old(store), top),
        path_ok(final(store), top, path),
        *final(entry) == entry_in(final(store), at.0 as int, at.1 as int),
))]
fn remove_in_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    entry: &mut Entry,
    at: (u64, u32, u32),
    width: usize,
) {
    let (directory, i, index) = at;
    let leaf = entry.leaf;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost e0 = *entry;
        let ghost w = width as int;
        let ghost n = e0.sorted + e0.tail;
        let ghost arrays = leaf_arrays(leaf, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, path);
        lemma_leaf(w, n);
        assert(leaf_ok(store, e0, w));
        assert(0 <= w * n);
        assert(store.owns(leaf as int, 4 * n));
        assert(w > 0 ==> store.owns(arrays.1 as int, w * n));
    }
    if index < entry.sorted {
        remove_at(
            store,
            scratch,
            (leaf, values_of(leaf, width)),
            (entry.len(), index),
            width,
        );
        entry.sorted -= 1;
    } else {
        let last = entry.len() - 1;
        if index == last {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(run_of(store, leaf as int, n - 1) =~= run_of(store, leaf as int, n as int).remove(index as int));
                assert(vals_of(store, arrays.1 as int, n - 1, w) =~= vals_of(store, arrays.1 as int, n as int, w).remove(index as int));
            }
        } else {
            let (from, to) = (u64::from(last), u64::from(index));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(w * last + w <= w * n && 0 <= w * index && w * index + w <= w * n) by (nonlinear_arith)
                    requires last == n - 1, index < n, 0 <= w;
            }
            shift(
                store,
                scratch.one.as_mut_slice(),
                leaf + from * 4,
                leaf + to * 4,
                4,
            );
            shift(
                store,
                scratch.one.as_mut_slice(),
                value_at(leaf, last, width),
                value_at(leaf, index, width),
                width,
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_swap_last(store, &before, arrays, (n as int, index as int), w);
            }
        }
        entry.tail -= 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&before, directory as int, i as int);
        assert(*entry == removed_entry(e0, index as int));
    }
    entry.write(store, directory, i);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_removed(store, &mid, &before, (top, count, w), (path, index as int));
    }
}

/// Sorts the tail of the leaf of `path` (whose entry is `entry`) into its sorted part.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, width as int),
        path_ok(old(store), top, path),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count, width as int),
        hub_edges(final(store), top, width as int).to_multiset() == hub_edges(old(store), top, width as int).to_multiset(),
        hub_frame(final(store), old(store), top),
        hub_pages(final(store), top) == hub_pages(old(store), top),
        hub_fences(final(store), top) == hub_fences(old(store), top),
        path_ok(final(store), top, path),
        path_pos(final(store), top, path) == path_pos(old(store), top, path),
        *final(entry) == entry_in(final(store), path.directory as int, path.leaf as int),
        *final(entry) == merged_entry(*old(entry)),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn merge_tail<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: &mut Entry,
    width: usize,
) {
    if entry.tail == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(*entry =~= merged_entry(*entry));
        }
        return;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost e0 = *entry;
        let ghost w = width as int;
        let ghost n = e0.sorted + e0.tail;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, path);
        lemma_leaf(w, n);
        assert(leaf_ok(store, *entry, w));
        assert(n * w == w * n) by (nonlinear_arith);
    }
    let (sorted, len) = (index(entry.sorted), index(entry.len()));
    let (one_targets, one_values) = scratch.one.split_at_mut(4096);
    let (Some(targets), Some(values)) = (
        one_targets.get_mut(..len * 4),
        one_values.get_mut(..len * width),
    ) else {
        return;
    };
    store.read(entry.leaf, targets);
    if width > 0 {
        store.read(values_of(entry.leaf, width), values);
    }
    let mut room = [(0_u32, 0_usize); TAIL_ROOM];
    let Some(tail) = room.get_mut(..len - sorted) else {
        return;
    };
    merge::gather_tail(targets, (sorted, len), tail);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost tail0 = tail@;
    }
    let mut spare = [(0_u32, 0_usize); TAIL_ROOM];
    merge::sort_tail(tail, &mut spare);
    let first = tail[0].0;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_tail_read(&before, e0, w, (targets@, values@), (tail0, tail@));
    }
    let start = merge::first_above(targets, sorted, first);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(w * (n - start) <= 4096 && 0 <= w * start && w * start + w * (n - start) == w * n) by (nonlinear_arith)
            requires w * n <= 4096, 0 <= start <= n, 0 <= w;
    }
    let (out_targets, out_values) = scratch.two.split_at_mut(4096);
    #[cfg_attr(verus_keep_ghost, verus_spec(with => Ghost(order)))]
    let written = merge::merge_order(
        merge::Leaf::new(targets, values, width),
        (start, sorted),
        tail,
        out_targets,
        out_values,
    );
    put_merged(
        store,
        (entry.leaf, width),
        (start, written),
        (out_targets, out_values),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    entry.sorted += entry.tail;
    entry.tail = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&before, path.directory as int, path.leaf as int);
        let at = (e0.leaf as int, leaf_arrays(e0.leaf, w).1 as int, w);
        let run = (start as int, n as int);
        let m = (order, out_targets@, out_values@);
        lemma_order_below(order, (start as int, sorted as int, n as int), tail@);
        assert(merge_wrote(mid.owned(), before.owned(), at, run, (out_targets@, out_values@)));
        lemma_merge_targets(mid.owned(), before.owned(), at, run, m);
        lemma_merge_values(mid.owned(), before.owned(), at, run, m);
    }
    entry.write(store, path.directory, path.leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(*entry == merged_entry(e0));
        lemma_merge_done(store, &before, (top, count, w), path, (start as int, order, tail@, mid.owned()));
    }
}

/// Writes the `run.1` edges of `out` over the leaf at `leaf.0`, from edge `run.0` on, values
/// `leaf.1` bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        leaf.1 <= MAX_WIDTH,
        leaf.0 + PAGE <= u64::MAX,
        old(store).owns(leaf.0 as int, PAGE as int),
        run.0 + run.1 <= leaf_cap_of(leaf.1 as int),
        4 * run.1 <= out.0@.len(),
        leaf.1 * run.1 <= out.1@.len(),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        merge_wrote(final(store).owned(), old(store).owned(), (leaf.0 as int, leaf_arrays(leaf.0, leaf.1 as int).1 as int, leaf.1 as int),
            (run.0 as int, run.0 + run.1), (out.0@, out.1@)),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
fn put_merged<M: Memory>(
    store: &mut Store<M>,
    leaf: (u64, usize),
    run: (usize, usize),
    out: (&[u8], &[u8]),
) {
    let ((at, width), (start, written)) = (leaf, run);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
        let ghost n = start + written;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(w, n as int);
        assert(written * width == w * written && start * width == w * start && 0 <= w * start
            && w * start + w * written == w * n) by (nonlinear_arith)
            requires n == start + written, w == width;
    }
    store.write(at + start as u64 * 4, le::slice(out.0, 0, written * 4));
    if width > 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = leaf_arrays(at, w).1 as int;
            assert(store.owned().dom() == before.owned().dom());
            assert forall|a: nat| v + w * start <= a < v + w * start + w * written implies #[trigger] store.owned().dom().contains(a) by {
                assert(before.owned().dom().contains(a));
            }
        }
        store.write(
            values_of(at, width) + start as u64 * width as u64,
            le::slice(out.1, 0, written * width),
        );
    }
}

/// Moves the upper half of the `n` entries of the directory at `directory` to the start of the
/// page at `moved_to`; returns how many stay.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(scratch).ready(),
        page_ok(old(store), directory as int),
        page_ok(old(store), moved_to as int),
        directory != moved_to,
        count_of(word_of(old(store), directory as int)) == n,
        2 <= n <= DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r == n / 2,
        table(final(store), directory as int) == table(old(store), directory as int).take(r as int),
        table(final(store), moved_to as int) == table(old(store), directory as int).skip(r as int),
        level_of(word_of(final(store), directory as int)) == 0,
        level_of(word_of(final(store), moved_to as int)) == 0,
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !(directory <= a < directory + PAGE)
            && !(moved_to <= a < moved_to + PAGE) ==> final(store).owned()[a] == old(store).owned()[a],
))]
fn cut_directory<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    directory: u64,
    n: u32,
    moved_to: u64,
) -> u32 {
    let half = n / 2;
    let moved = n - half;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_place(directory as int, n - 1);
        lemma_entry_place(moved_to as int, moved - 1);
        lemma_entry_place(directory as int, half as int);
        lemma_entry_place(moved_to as int, 0);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        entry_at(directory, half),
        entry_at(moved_to, 0),
        index(moved) * 12,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m1 = store.owned();
    }
    set_header(store, moved_to, moved, 0);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m2 = store.owned();
    }
    set_header(store, directory, half, 0);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_directory_cut(store, &before, (directory as int, moved_to as int), n as int, (m1, m2));
    }
    half
}

/// Makes a root listing the directory at `lower` with fence 0, then `upper`; returns its page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        page_ok(old(store), lower as int),
        entry_fits(*upper),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        fresh_page(final(store), old(store), r as int),
        table(final(store), r as int) == seq![listing(lower as int, 0), *upper],
        level_of(word_of(final(store), r as int)) == 1,
))]
fn make_root<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    lower: u64,
    upper: &Entry,
) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(lower as int, PAGE as int);
    }
    let root = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(root as int, PAGE as int);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    set_header(store, root, 0, 1);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_header_only(store, &mid, root as int, header_word(0, 1));
        assert(table(store, root as int) =~= Seq::<Entry>::empty());
    }
    let first = Entry {
        fence: 0,
        leaf: lower,
        sorted: 0,
        tail: 0,
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost headed = *store;
    }
    insert_entry(store, scratch, (root, 0, 0), 1, &first);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost listed = *store;
    }
    insert_entry(store, scratch, (root, 1, 1), 1, upper);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_only_twice(&listed, &headed, &mid, root as int);
        lemma_only_twice(store, &listed, &mid, root as int);
        lemma_fresh_written(store, &mid, &old(store), root as int);
        assert(table(store, root as int) =~= seq![first, *upper]);
    }
    root
}

/// Splits the full directory of `path` in half, the upper half moving to a new directory listed
/// after it in the hub's root, which is made when there is none; returns the hub's top and the
/// path to the same leaf.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 2,
        old(scratch).ready(),
        hub_ok(old(store), top, count, width),
        path_ok(old(store), top, path),
        path.leaves == DIRECTORY_MAX,
        level_of(word_of(old(store), top)) == 0 || count_of(word_of(old(store), top)) < DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 2 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r.0 as int, count, width),
        hub_leaves(final(store), r.0 as int) == hub_leaves(old(store), top),
        hub_edges(final(store), r.0 as int, width) == hub_edges(old(store), top, width),
        hub_fences(final(store), r.0 as int) == hub_fences(old(store), top),
        hub_grown(final(store), old(store), (r.0 as int, top)),
        path_ok(final(store), r.0 as int, r.1),
        path_pos(final(store), r.0 as int, r.1) == path_pos(old(store), top, path),
        r.1.leaves < DIRECTORY_MAX,
        entry_in(final(store), r.1.directory as int, r.1.leaf as int) == entry_in(old(store), path.directory as int, path.leaf as int),
))]
fn split_directory<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
) -> (u64, Path) {
    let directory = path.directory;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost hub = (top, count, width);
        let ghost d = directory as int;
        let ghost old_path = path;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(&before, top, count, width, path);
        lemma_directory(&before, top, count, width, path_r(path));
        store.lemma_bounded(d, PAGE as int);
    }
    let moved_to = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(moved_to as int, PAGE as int);
        assert(fresh_page(store, &before, moved_to as int));
        assert(before.owned().dom().contains(d as nat));
        assert(!before.owned().contains_key(moved_to as nat));
        lemma_fresh_kept(store, &before, moved_to as int, d);
        lemma_directory_kept(store, &before, d);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost taken = *store;
    }
    let half = cut_directory(store, scratch, directory, path.leaves, moved_to);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost cut = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_cut_frame(&cut, &taken, &before, d, moved_to as int);
        assert(cut_off(&cut, &before, hub, path, moved_to as int));
        lemma_entry_place(moved_to as int, 0);
    }
    let upper = Entry {
        fence: word(store, entry_at(moved_to, 0)),
        leaf: moved_to,
        sorted: 0,
        tail: 0,
    };
    let (root, r, listed) = match path.root {
        None => {
            let root = make_root(store, scratch, directory, &upper);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_root_made(store, &cut, &before, hub, path, moved_to as int, root as int);
            }
            (root, 0, 2)
        }
        Some((root, r, listed)) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_cut_off(&cut, &before, hub, path, moved_to as int);
                lemma_pages(&before, top, count, width);
                assert(hub_pages(&before, top)[0] == top);
                assert(hub_pages(&before, top)[0] != d);
                lemma_page_ok(&before, top, count, width, 0);
                lemma_kept_page(&cut, &before, top);
                lemma_directory_kept(&cut, &before, top);
            }
            insert_entry(store, scratch, (root, r + 1, listed), 1, &upper);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(root_grown(store, &cut, &before, hub, path, moved_to as int));
                lemma_root_grown(store, &cut, &before, hub, path, moved_to as int);
            }
            (root, r, listed + 1)
        }
    };
    let path = if path.leaf < half {
        Path {
            root: Some((root, r, listed)),
            directory,
            leaves: half,
            leaf: path.leaf,
        }
    } else {
        Path {
            root: Some((root, r + 1, listed)),
            directory: moved_to,
            leaves: path.leaves - half,
            leaf: path.leaf - half,
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let at = (path_r(old_path), half as int);
        let pages = (root as int, moved_to as int);
        lemma_regrouped(store, &before, hub, at, pages);
        lemma_path_moved(store, &before, hub, at, pages, old_path, path);
    }
    (root, path)
}

/// Adds a leaf holding just `edge` after the last leaf of the directory of `path`, past all of
/// whose targets it is.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        hub_ok(old(store), top, count, edge.1@.len() as int),
        path_ok(old(store), top, path),
        path.leaf + 1 == path.leaves < DIRECTORY_MAX,
        leaf_for(hub_fences(old(store), top), edge.0, path_pos(old(store), top, path)),
        hub_fences(old(store), top)[path_pos(old(store), top, path)] <= edge.0,
        forall|x: u32| #[trigger] hub_targets(old(store), top, edge.1@.len() as int)[path_pos(old(store), top, path)].contains(x)
            ==> x < edge.0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count + 1, edge.1@.len() as int),
        hub_edges(final(store), top, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_grown(final(store), old(store), (top, top)),
))]
fn append_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    edge: (u32, &[u8]),
) {
    let (target, value) = edge;
    let width = value.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
    }
    let leaf = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m0 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(leaf as int, PAGE as int);
        lemma_leaf(w, 0);
        lemma_leaf(w, 1);
        lemma_u32();
        assert(u32_bytes(target).len() == 4);
    }
    store.write(leaf, &le::u32_to(target));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m1 = *store;
    }
    if width > 0 {
        store.write(values_of(leaf, width), value);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let arrays = leaf_arrays(leaf, w);
        lemma_inside(m0.owned(), leaf as int, u32_bytes(target), 0, 4);
        assert(u32_bytes(target).subrange(0, 4) =~= u32_bytes(target));
        if w > 0 {
            lemma_outside(m1.owned(), arrays.1 as int, value@, leaf as int, 4);
            lemma_inside(m1.owned(), arrays.1 as int, value@, 0, w);
            assert(value@.subrange(0, w) =~= value@);
        } else {
            assert(bytes_of(mid.owned(), arrays.1 as nat, 0) =~= value@);
        }
        assert(fresh_page(&mid, &before, leaf as int));
        lemma_path(&before, top, count, w, path);
        lemma_directory(&before, top, count, w, path_r(path));
        lemma_fresh_kept(&mid, &before, leaf as int, path.directory as int);
        lemma_directory_kept(&mid, &before, path.directory as int);
    }
    let entry = Entry {
        fence: target,
        leaf,
        sorted: 1,
        tail: 0,
    };
    insert_entry(
        store,
        scratch,
        (path.directory, path.leaves, path.leaves),
        0,
        &entry,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_appended(store, &mid, &before, (top, count, w), path, (target, value@), leaf);
    }
}

/// Splits the merged leaf of `path` (whose entry is `entry`) in half, the upper half moving to a
/// new leaf listed after it; `entry` becomes the lower half's, and the upper half's is returned.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        hub_ok(old(store), top, count, width as int),
        path_ok(old(store), top, path),
        path.leaves < DIRECTORY_MAX,
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
        old(entry).tail == 0,
        old(entry).sorted >= 2,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count, width as int),
        hub_edges(final(store), top, width as int).to_multiset() == hub_edges(old(store), top, width as int).to_multiset(),
        hub_grown(final(store), old(store), (top, top)),
        hub_fences(final(store), top) == hub_fences(old(store), top).insert(path_pos(old(store), top, path) + 1, r.fence),
        *final(entry) == entry_in(final(store), path.directory as int, path.leaf as int),
        r == entry_in(final(store), path.directory as int, path.leaf + 1),
        final(entry).fence == old(entry).fence,
        final(entry).tail == 0 && r.tail == 0,
        final(entry).sorted + r.sorted == old(entry).sorted,
        final(entry).sorted == old(entry).sorted / 2,
        path_ok(final(store), top, Path { leaves: (path.leaves + 1) as u32, ..path }),
        path_pos(final(store), top, Path { leaves: (path.leaves + 1) as u32, ..path }) == path_pos(old(store), top, path),
        path_ok(final(store), top, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path }),
        path_pos(final(store), top, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path })
            == path_pos(old(store), top, path) + 1,
))]
fn split_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: &mut Entry,
    width: usize,
) -> Entry {
    let (directory, i, leaves) = (path.directory, path.leaf, path.leaves);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost e0 = *entry;
        let ghost w = width as int;
        let ghost n = e0.sorted as int;
        let ghost a0 = leaf_arrays(e0.leaf, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, path);
        lemma_leaf(w, 0);
        lemma_leaf(w, n);
        assert(leaf_ok(store, e0, w));
    }
    let leaf = store.take(Class::page());
    let half = entry.sorted / 2;
    let moved = entry.sorted - half;
    let (from, len) = (u64::from(half), index(moved));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m0 = *store;
        let ghost a2 = leaf_arrays(leaf, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(leaf as int, PAGE as int);
        lemma_leaf(w, moved as int);
        assert(w * moved + w * half == w * n && 0 <= w * half && 0 <= w * moved && len * width == w * moved) by (nonlinear_arith)
            requires moved + half == n, 0 <= half, 0 <= moved, 0 <= w, len == moved, w == width;
        lemma_owns_grown(store, &before, e0.leaf as int, PAGE as int);
        assert(store.owns(e0.leaf + 4 * half, 4 * moved));
        assert(store.owns(leaf as int, 4 * moved));
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        entry.leaf + from * 4,
        leaf,
        len * 4,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m1 = *store;
    }
    if width > 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(store.owns(a0.1 + w * half, w * moved));
            assert(store.owns(a2.1 as int, w * moved));
        }
        shift(
            store,
            scratch.one.as_mut_slice(),
            value_at(entry.leaf, half, width),
            values_of(leaf, width),
            len * width,
        );
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_split_moved(&mid, &m1, &m0, &before, (e0, leaf), (half as int, w));
    }
    let new = Entry {
        fence: word(store, leaf),
        leaf,
        sorted: moved,
        tail: 0,
    };
    entry.sorted = half;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&before, directory as int, i as int);
        lemma_directory(&before, top, count, w, path_r(path));
        lemma_fresh_kept(&mid, &before, leaf as int, directory as int);
        assert(*entry == (Entry { sorted: half, ..e0 }));
        lemma_entry_place(directory as int, i as int);
    }
    entry.write(store, directory, i);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost rewritten = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_rewritten(&rewritten, &mid, &before, (top, count, w), path, (*entry, leaf as int));
        assert(new.leaf % PAGE == 0 && new.leaf / PAGE <= u32::MAX);
    }
    insert_entry(store, scratch, (directory, i + 1, leaves), 0, &new);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_split(store, &rewritten, &mid, &before, (top, count, w), path, (half as int, leaf));
        lemma_inserted_shape(store, &before, (top, count, w), path, halves(&mid, e0, (half as int, leaf)));
        lemma_inserted_paths(store, &before, (top, count, w), path, halves(&mid, e0, (half as int, leaf)));
        lemma_split_pages(store, &rewritten, &mid, &before, (top, count, w), path, (half as int, leaf));
        let t = table(store, directory as int);
        assert(t[i as int] == *entry && t[i + 1] == new);
    }
    new
}
