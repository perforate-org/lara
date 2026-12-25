//! Hub buckets: 4 KiB leaves under a directory page of fences.
//!
//! A leaf is `[targets; L][values; L]` with `L = 4032 / (ids + width)`, where `ids` is the bytes
//! of each of its targets: two while all are below 2^16, else four ([`crate::store::ids`]). Each leaf has
//! its own, named by the top bit of its tail count in the directory; a target its leaf cannot hold
//! rewrites that leaf alone. It is a sorted part, then a tail of up to [`TAIL`] edges, merged into the sorted part when it fills. An insert puts its edge
//! in the tail in order, so that the merge has nothing to sort; readers and the merge still take
//! the tail in any order, as a removal moves the tail's last edge into the gap. The
//! directory lists the leaves in order, each with its fence (no target of the leaf is below it,
//! and none of a later leaf is below the later fence), its page, and its sorted and tail counts.
//! A leaf that fills splits in half, or, when it is the last and the new target is past all of
//! it, gets a new leaf after it. Copies of a target equal to a fence can stay in the leaf before
//! it.
//!
//! A directory lists up to [`DIRECTORY_MAX`] leaves. When one fills, it splits in half under a
//! root page, which lists directories the same way (each with the fence of its first leaf). When
//! a root fills, it splits in half under a top page, which lists roots the same way; the hub is
//! full when its top is. A directory page's third byte is its level: 0 for leaves, 1 for
//! directories, 2 for roots.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`) against `model`: a hub is its directories' entries,
//! flattened into its leaves, and holds the multiset of its leaves' edges; `hub_ok` keeps its
//! pages the graph's and apart, each leaf's sorted part ascending, and the fences right. [`find()`]
//! finds an edge to the target when the hub holds one; `append_tail`, `merge_tail` and
//! `remove_in_leaf` keep the hub right and add, keep or remove one edge of the multiset, touching
//! only the hub's pages (`edits`). Inserting an edge (`grow`), with the room it may make first
//! (splitting a leaf or appending one, `shape`; splitting a directory under a root, made when
//! there is none, `regroup`, or under a root of a top, `branch`; splitting a root under a top,
//! made when there is none, `lift`), keeps the hub right, adds the edge to the multiset, and only
//! grows the hub by pages that held nothing. Making a hub from a full array (`Bucket::make_hub`)
//! keeps the array's edges, and the bucket's insert and remove that drive these are checked
//! against the bucket's model (`bucket::model`).

#[cfg(verus_keep_ghost)]
mod branch;
mod check;
#[cfg(verus_keep_ghost)]
mod edits;
#[cfg(verus_keep_ghost)]
pub(super) mod fence;
mod fill;
mod find;
mod gather;
#[cfg(verus_keep_ghost)]
mod gathered;
mod grow;
#[cfg(verus_keep_ghost)]
mod held;
mod join;
#[cfg(verus_keep_ghost)]
mod joined;
#[cfg(verus_keep_ghost)]
mod lift;
mod listing;
pub(super) mod lone;
mod lower;
#[cfg(verus_keep_ghost)]
mod model;
mod refill;
#[cfg(verus_keep_ghost)]
mod regroup;
mod rise;
mod seek;
#[cfg(verus_keep_ghost)]
mod shape;
#[cfg(verus_keep_ghost)]
mod spine;
mod swell;

#[cfg(verus_keep_ghost)]
use super::array::{array_edges, array_ok, arrays_of, cap_of, extent_set, lemma_arrays, room_of};
#[cfg(verus_keep_ghost)]
use super::head::FULL;
#[cfg(verus_keep_ghost)]
use super::merge::{
    ascending, by_target, copied, holds, in_order, indices, key_of, lemma_map_multiset, named,
};
#[cfg(verus_keep_ghost)]
use super::run::{
    edge_at, kept_outside, lemma_arrays_prefix, lemma_same_edges, lemma_zip, run_edges, run_of,
    vals_of, zip,
};
use super::run::{insert_at, remove_at};
#[cfg(verus_keep_ghost)]
use super::search::{lemma_run_bytes, nth_of, run_ascending, word_of};
use super::search::{nth, tail_slot, word};
use super::{
    BODY, Bucket, DIRECTORY_HEADER, DIRECTORY_MAX, ENTRY, NOOK_MAX, Scratch, Spot, TAIL, TAIL_ROOM,
    Tier, Want, index, merge, page_of, shift,
};
#[cfg(verus_keep_ghost)]
use super::{
    Head, Place, changed, in_place, lemma_changed, lemma_saved_apart, page_spec, records_kept, sits,
};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::Width;
use crate::store::ids::{self, Ids, Targets};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u16_bytes, u16_of, u32_bytes, u32_of, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{NODE_RECORD, size_of};
use crate::store::{PAGE, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, lemma_inside, lemma_outside, owned, placed_map};
#[cfg(verus_keep_ghost)]
use branch::*;
pub(super) use check::hub_checked;
#[cfg(verus_keep_ghost)]
use edits::*;
#[cfg(verus_keep_ghost)]
pub(super) use edits::{lemma_order_below, lemma_tail_named};
#[cfg(verus_keep_ghost)]
use fence::{
    fence_of, fenced, fences_ascend, leaf_for, lemma_fewer_keeps, lemma_insert_keeps,
    lemma_walk_finds,
};
#[cfg(verus_keep_ghost)]
pub(super) use fill::{hub_fits, leaves_for};
pub(super) use find::find;
use find::find_past;
#[cfg(verus_keep_ghost)]
pub(super) use find::{_VERUS_VERIFIED_find, _VERUS_VERIFIED_find_past, found_at, none_wanted};
#[cfg(verus_keep_ghost)]
use grow::*;
use grow::{insert_in_hub, new_hub};
#[cfg(verus_keep_ghost)]
use held::*;
#[cfg(verus_keep_ghost)]
pub(super) use held::{
    hub_edges_of, hub_held, hub_roomy, hub_set, hub_spot, lemma_hub_apart, lemma_hub_few,
    lemma_hub_frame, lemma_hub_owned, lemma_hub_wide, lemma_leads_kept, lemma_spot_in,
    lemma_spot_kept, lemma_spot_run, pages_set, spot_edge, spot_run,
};
pub(super) use join::Joined;
#[cfg(verus_keep_ghost)]
use lift::*;
use listing::entry_for;
#[cfg(verus_keep_ghost)]
pub(super) use lone::{lone_hub, lone_merged};
#[cfg(verus_keep_ghost)]
pub(super) use lower::lemma_lower_took;
#[cfg(verus_keep_ghost)]
use model::*;
#[cfg(verus_keep_ghost)]
pub(super) use model::{
    count_of, directory_of, directory_ok, entry_in, entry_of, entry_spec, flat_at, hub_fences,
    hub_leaves, hub_ok, hub_pages, hub_targets, leads_to, leaf_arrays, leaf_cap_of, leaf_edges,
    leaf_ok, lemma_directory, lemma_extent_apart, lemma_flat, lemma_flat_prefix, lemma_flat_push,
    lemma_hub_page_owns, lemma_leads_in, lemma_leaf, lemma_leaf_arrays, lemma_leaf_word,
    lemma_root, lemma_tables, lemma_upper, level_of, root_base, roots, tables,
};
#[cfg(verus_keep_ghost)]
use regroup::*;
#[cfg(verus_keep_ghost)]
pub(super) use rise::_VERUS_VERIFIED_relist;
use rise::rise;
#[cfg(verus_keep_ghost)]
use rise::*;
#[cfg(verus_keep_ghost)]
pub(super) use rise::{fresh_dir, lemma_risen_place, risen, rises};
pub(super) use rise::{relist, smaller, take_extent};
pub(crate) use seek::Seek;
#[cfg(verus_keep_ghost)]
use shape::*;
#[cfg(verus_keep_ghost)]
use spine::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How many edges a leaf holds with values of `width` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
    ensures
        r == leaf_cap_of(width as int, ids),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no `u64::from(usize)` or `u32::try_from(u64)`; both are below 4097"
)]
pub(super) fn leaf_cap(ids: Ids, width: usize) -> u32 {
    ids.edges_in(BODY, width) as u32
}

/// Where the value of edge `i` of the leaf at `leaf` is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
        leaf.0 + PAGE <= u64::MAX,
        i < leaf_cap_of(width as int, leaf.1),
    ensures
        r == leaf_arrays(leaf.0, width as int, leaf.1).1 + width * i,
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn value_at(leaf: (u64, Ids), i: u32, width: usize) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width as int, i as int, leaf.1);
        assert(i * width == width * i) by (nonlinear_arith);
    }
    values_of(leaf, width) + u64::from(i) * width as u64
}

/// Where the values of the leaf at `leaf` start.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
        leaf.0 + PAGE <= u64::MAX,
    ensures
        r == leaf_arrays(leaf.0, width as int, leaf.1).1,
))]
fn values_of(leaf: (u64, Ids), width: usize) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width as int, 0, leaf.1);
    }
    leaf.0 + leaf.1.offset(leaf_cap(leaf.1, width))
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
pub(super) fn header<M: Memory>(store: &Store<M>, directory: u64) -> (u32, u8) {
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

/// Where a read of a hub from a target on begins: the leaf the target belongs in, by its index
/// in its directory, with the directory's place among the hub's roots.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(in crate::bucket) struct Landing {
    /// The leaf's index in its directory.
    pub(in crate::bucket) leaf: u32,
    /// The directory listing the leaf.
    pub(in crate::bucket) directory: u64,
    /// The root listing the directory, for a hub with roots.
    pub(in crate::bucket) page: u64,
    /// The directory's index in its root, and how many the root lists (1 without roots).
    pub(in crate::bucket) root: (u32, u32),
    /// The root's index among the hub's, and how many the hub has (1 without roots).
    pub(in crate::bucket) upper: (u32, u32),
}

#[cfg(verus_keep_ghost)]
verus! {

/// `l` is where `target` belongs in the hub under `top`.
pub(in crate::bucket) open spec fn landed<M: Memory>(store: &Store<M>, top: int, l: Landing, target: u32) -> bool {
    let ts = tables(store, top);
    let at = root_base(store, top, l.upper.0 as int) + l.root.0;
    &&& l.root.0 < l.root.1
    &&& l.upper.0 < l.upper.1
    &&& if level_of(word_of(store, top)) == 0 {
        l.root.1 == 1 && l.upper.1 == 1
    } else {
        &&& l.upper.1 == roots(store, top).len()
        &&& l.page == roots(store, top)[l.upper.0 as int]
        &&& l.root.1 == count_of(word_of(store, l.page as int))
    }
    &&& 0 <= at < ts.len()
    &&& l.directory == directory_of(store, top, at)
    &&& l.leaf < ts[at].len()
    &&& leaf_for(hub_fences(store, top), target, flat_at(ts, at) + l.leaf)
}

} // verus!

/// How many leaves a walk through the hub under `top` may step to: as many as the memory has
/// pages, which a well-formed hub's leaves never outnumber. A memory opened on trust that is not
/// well formed could name one leaf over and over; a walk that has stepped this far stops.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_ok(store, top, count, width),
    ensures
        hub_leaves(store, top).len() <= r,
))]
pub(in crate::bucket) fn leaves_most<M: Memory>(store: &Store<M>) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_owned_backed();
        lemma_leaves_few(store, top, count, width);
        let len = hub_leaves(store, top).len();
        assert(len <= store.backed() / (PAGE as nat)) by (nonlinear_arith)
            requires len * PAGE <= store.backed();
    }
    store.backed_len() / PAGE
}

/// Where `target` belongs in the hub under `top`, found from the top down by the fences: the
/// leaf a read from `target` on begins in, whatever came before it left unread.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_ok(store, top as int, count, width),
    ensures
        landed(store, top as int, r, target),
))]
pub(in crate::bucket) fn land<M: Memory>(store: &Store<M>, top: u64, target: u32) -> Landing {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(width));
    let path = Path::to(store, top, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_tables(store, top as int, count, width);
        if level_of(word_of(store, top as int)) == 2 {
            lemma_upper(store, top as int, count, width);
        }
        lemma_directory(store, top as int, count, width, path_r(store, top as int, path));
    }
    let (page, root) = match path.root {
        Some(x) => (x.0, (x.1, x.2)),
        None => (0, (0, 1)),
    };
    let upper = match path.upper {
        Some(y) => (y.1, y.2),
        None => (0, 1),
    };
    Landing {
        leaf: path.leaf,
        directory: path.directory,
        page,
        root,
        upper,
    }
}

/// Where a leaf's entry is: its directory, the root above that and the top above the root, if
/// any, and its index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
struct Path {
    /// The top over the roots, the root's index in it, and how many it lists.
    upper: Option<(u64, u32, u32)>,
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
        let (upper, root, directory) = if level == 0 {
            (None, None, top)
        } else {
            let (upper, page, listed) = if level == 1 {
                (None, top, count_top)
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_upper(store, top as int, count, width);
                }
                let u = entry_for(store, top, count_top, target);
                let page = Entry::read(store, top, u).leaf;
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_root(store, top as int, count, width, u as int);
                }
                (Some((top, u, count_top)), page, header(store, page).0)
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_root(store, top as int, count, width, match upper { None => 0, Some(y) => y.1 as int });
            }
            let r = entry_for(store, page, listed, target);
            (
                upper,
                Some((page, r, listed)),
                Entry::read(store, page, r).leaf,
            )
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost probe = Self { upper, root, directory, leaves: 0, leaf: 0 };
            let ghost r = path_r(store, top as int, probe);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_directory(store, top as int, count, width, r);
            assert(directory as int == directory_of(store, top as int, r));
            assert forall|a: nat| directory <= a < directory + 4 implies #[trigger] store.owned().dom().contains(a) by {}
        }
        // A lone directory is the top, whose header is read already.
        let leaves = if level == 0 {
            count_top
        } else {
            header(store, directory).0
        };
        let leaf = entry_for(store, directory, leaves, target);
        let path = Self {
            upper,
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
            lemma_path(store, top, count, width, self);
        }
        if self.leaf > 0 {
            return Some(Self {
                leaf: self.leaf - 1,
                ..self
            });
        }
        let (page, r, listed) = self.root?;
        let (upper, root) = if r > 0 {
            (self.upper, (page, r - 1, listed))
        } else {
            let (top_page, u, roots) = self.upper?;
            if u == 0 {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_upper(store, top, count, width);
                lemma_root(store, top, count, width, u - 1);
            }
            let page = Entry::read(store, top_page, u - 1).leaf;
            let listed = header(store, page).0;
            (Some((top_page, u - 1, roots)), (page, listed - 1, listed))
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_back(store, (top, count, width), self, upper, root);
        }
        let directory = Entry::read(store, root.0, root.1).leaf;
        let leaves = header(store, directory).0;
        Some(Self {
            upper,
            root: Some(root),
            directory,
            leaves,
            leaf: leaves - 1,
        })
    }
}

/// Stops listing entry `place.1` of the directory at `place.0`, which lists `place.2`: the
/// entries after it move one down, and the header counts one fewer, at `level`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_page_ok(old(store), place.0 as int),
        count_of(word_of(old(store), place.0 as int)) == place.2,
        place.1 < place.2 <= dir_max(place.0 as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        only_page(final(store), old(store), place.0 as int),
        table(final(store), place.0 as int) == table(old(store), place.0 as int).remove(place.1 as int),
        level_of(word_of(final(store), place.0 as int)) == level,
))]
pub(super) fn remove_entry<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    place: (u64, u32, u32),
    level: u8,
) {
    let (directory, k, n) = place;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost d = directory as int;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_place(d, n - 1);
        lemma_entry_place(d, k as int);
        assert(store.owns(entry_spec(d, k as int), ENTRY * (n - k)));
    }
    let at = entry_at(directory, k);
    shift(
        store,
        scratch.one.as_mut_slice(),
        at + ENTRY,
        at,
        index(n - k - 1) * 12,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost moved = store.owned();
    }
    set_header(store, directory, n - 1, level);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_removed(store, &before, d, (k as int, n as int), moved, header_word((n - 1) as u32, level));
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
    /// How wide the leaf's targets are.
    pub(in crate::bucket) ids: Ids,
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
            tail: u32::from(le::u16_at(bytes, 10) & 0x7FFF),
            ids: if le::u16_at(bytes, 10) & 0x8000 == 0 {
                Ids::Short
            } else {
                Ids::Long
            },
        }
    }

    /// The entry's bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.sorted <= u16::MAX,
            self.tail < 0x8000,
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
        let wide = match self.ids {
            Ids::Short => 0,
            Ids::Long => 0x8000,
        };
        le::put_u16(&mut bytes, 10, self.tail as u16 | wide);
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
            self.tail < 0x8000,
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

    /// The leaf page, and how wide its targets are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self.leaf, self.ids),
    ))]
    pub(super) const fn run(&self) -> (u64, Ids) {
        (self.leaf, self.ids)
    }

    /// Where target `i` of the leaf is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.leaf + self.ids.off(i as int) <= u64::MAX,
        ensures
            r == self.leaf + self.ids.off(i as int),
    ))]
    pub(super) fn at(&self, i: u32) -> u64 {
        self.leaf + self.ids.offset(i)
    }

    /// How wide the leaf's targets are once it holds `target` too.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.ids.or_spec(Ids::holding_spec(target)),
            r.holds(target),
    ))]
    const fn holding(&self, target: u32) -> Ids {
        self.ids.or(Ids::holding(target))
    }
}

/// How many edges more a hub of `roots` roots takes for certain, whatever their targets and
/// whatever edges leave it in between; none exactly when its top can list no root more. One
/// without roots yet, or not yet a hub, takes as many as one with a single root.
///
/// An edge splits at most one root, so a top with room for as many roots takes them. And a half
/// of a root splits only once it lists half a page more: past the split each root of now may be
/// about to make, it takes that many edges for each root more.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r > 0) == (roots < DIRECTORY_MAX),
))]
pub(super) const fn spare_under(roots: u32) -> u32 {
    if roots >= DIRECTORY_MAX {
        return 0;
    }
    if roots >= DIRECTORY_MAX / 2 {
        return DIRECTORY_MAX - roots;
    }
    let (slots, half) = (DIRECTORY_MAX - 2 * roots, DIRECTORY_MAX / 2);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(0 < slots * half <= DIRECTORY_MAX * DIRECTORY_MAX) by (nonlinear_arith)
            requires 0 < slots <= DIRECTORY_MAX, 0 < half <= DIRECTORY_MAX;
    }
    slots * half
}

/// How many edges more the hub under `top`, of `edges` edges, takes for certain, as
/// [`spare_under`] says; none exactly when it cannot count one more or its top is full.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(top as int, 4),
    ensures
        (r > 0) == (edges < u32::MAX && (level_of(word_of(store, top as int)) <= 1
            || count_of(word_of(store, top as int)) < DIRECTORY_MAX)),
))]
fn spare<M: Memory>(store: &Store<M>, top: u64, edges: u32) -> u32 {
    let (count, level) = header(store, top);
    let most = spare_under(if level <= 1 { 1 } else { count });
    let countable = u32::MAX - edges;
    if most < countable { most } else { countable }
}

/// Bytes of a leaf's tail read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TAIL_BYTES: usize = 512;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Copies the edges of an array, whose values start at `values`, into a hub of one leaf and
    /// gives the array's extent back, leaving the head unsaved.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(store).spare() >= 2,
            old(scratch).ready(),
            width <= MAX_WIDTH,
            old(self).head_of().fits(old(self).place_of().slot_of()),
            array_ok(old(store), old(self).head_of(), width as int),
            values == arrays_of(old(self).head_of(), width as int).1,
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().tier matches Tier::Hub { count, .. }
                && old(self).head_of().tier matches Tier::Array { count: n, .. } && count == n,
            hub_held(final(store), final(self).head_of(), width as int),
            hub_roomy(final(store), final(self).head_of()),
            hub_edges_of(final(store), final(self).head_of(), width as int)
                == array_edges(old(store), old(self).head_of(), width as int),
            final(self).head_of().tier matches Tier::Hub { count, directory } && {
                &&& level_of(word_of(final(store), directory as int)) == 0
                &&& hub_leaves(final(store), directory as int).len() == 1
                &&& hub_leaves(final(store), directory as int)[0].sorted == count
                &&& hub_leaves(final(store), directory as int)[0].tail == 0
            },
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() + 2 >= old(store).spare(),
            records_kept(final(store), old(store)),
            final(scratch).ready(),
            forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !extent_set(old(self).head_of()).contains(a)
                ==> final(store).owned().contains_key(a) && final(store).owned()[a] == old(store).owned()[a],
            forall|a: nat| #[trigger] final(store).owned().contains_key(a) && !old(store).owned().contains_key(a)
                ==> hub_set(final(store), final(self).head_of()).contains(a),
            forall|a: nat| #[trigger] hub_set(final(store), final(self).head_of()).contains(a)
                ==> !old(store).owned().contains_key(a),
    ))]
    pub(super) fn make_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        values: u64,
        width: usize,
    ) {
        let Tier::Array {
            count,
            class,
            at,
            ids,
        } = self.head.tier
        else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost w = width as int;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::bucket::lemma_fitted(was, self.place.slot_of());
            crate::bucket::head::lemma_least(was);
            was.lemma_array(self.place.slot_of(), Width::of_size(0));
            class.lemma_valid();
            lemma_arrays(store, was, w, count as int);
            let z = ids.size();
            let size = size_of(class.id()) as int;
            assert(cap_of(class.id(), w, ids) <= leaf_cap_of(w, ids)) by (nonlinear_arith)
                requires size <= 4096, size >= 0, w >= 0, z >= 2, cap_of(class.id(), w, ids) == room_of(class.id()) / (z + w),
                    room_of(class.id()) <= BODY, leaf_cap_of(w, ids) == BODY as int / (z + w);
        }
        let n = u32::from(count);
        let directory = new_hub(store, scratch, ((at, values), ids), n, width);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost made = *store;
            let ghost pages = hub_pages(store, directory as int);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_pages_placed(store, directory as int);
            lemma_page_ok(store, directory as int, n as int, w, 0);
            lemma_pages(store, directory as int, n as int, w);
            lemma_hub_page_owns(store, directory as int);
            assert(store.owns(directory as int, PAGE - BODY));
            store.lemma_bounded(directory as int, PAGE - BODY);
            assert(directory / PAGE <= u32::MAX) by (nonlinear_arith)
                requires directory + 64 < 0x1000_0000_0000;
            assert forall|x: nat| #[trigger] extent_set(was).contains(x) implies !pages_set(pages).contains(x) by {
                assert(old(store).owned().dom().contains(x));
            }
            assert forall|x: nat| at <= x < at + size_of(class.id()) implies #[trigger] store.owned().dom().contains(x) by {
                assert(old(store).owned().dom().contains(x));
            }
        }
        store.give(class, at);
        self.head.tier = Tier::Hub {
            count: n,
            directory,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            crate::bucket::lemma_fitted(was, slot);
            crate::bucket::head::lemma_least(was);
            self.head.lemma_hub(slot);
            assert(store.owned() =~= made.owned().remove_keys(extent_set(was)));
            lemma_hub_given(store, &made, (directory as int, n as int, w), extent_set(was));
            assert forall|x: nat| directory <= x < directory + 4 implies #[trigger] pages_set(pages).contains(x) by {
                assert(page_start(pages[0]) <= x < page_end(pages[0]));
            }
            assert(bytes_of(store.owned(), directory as nat, 4) =~= bytes_of(made.owned(), directory as nat, 4));
            assert forall|a: nat| #[trigger] hub_set(store, self.head).contains(a) implies !old(store).owned().contains_key(a) by {
                assert(pages_set(pages).contains(a));
            }
            assert forall|a: nat| #[trigger] store.owned().contains_key(a) && !old(store).owned().contains_key(a)
                implies hub_set(store, self.head).contains(a) by {
                assert(made.owned().contains_key(a));
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Where an edge `want` admits to `target` is in a hub, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<int>
        requires
            store.wf(),
            hub_held(store, self.head_of(), width),
            want.wide(width),
        ensures
            match r {
                Some(spot) => {
                    &&& hub_spot(store, self.head_of(), spot)
                    &&& want.admits(spot_edge(store, spot, width), target)
                    &&& hub_edges_of(store, self.head_of(), width).contains(spot_edge(store, spot, width))
                },
                None => forall|k: int| 0 <= k < hub_edges_of(store, self.head_of(), width).len()
                    ==> !want.admits(#[trigger] hub_edges_of(store, self.head_of(), width)[k], target),
            },
    ))]
    #[inline]
    pub(super) fn find_hub<M: Memory>(
        &self,
        store: &Store<M>,
        target: u32,
        want: Want<'_>,
    ) -> Option<Spot> {
        let Tier::Hub { directory, .. } = self.head.tier else {
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost count = match self.head.tier {
                Tier::Hub { count, .. } => count as int,
                _ => 0,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count), Ghost(width));
        let found = find(store, directory, target, want);
        #[cfg(verus_keep_ghost)]
        proof! {
            match found {
                Some(spot) => lemma_spot_held(store, directory as int, spot, width),
                None => lemma_none_held(store, directory as int, width, want, target),
            }
        }
        found
    }

    /// [`Self::find_hub`], but trying first the leaves from `past` before the last that `target`
    /// may lie in, and how many before it that leaf is ([`find_past`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<int>
        requires
            store.wf(),
            hub_held(store, self.head_of(), width),
            want.wide(width),
        ensures
            r matches Some(at) ==> {
                &&& hub_spot(store, self.head_of(), at.0)
                &&& want.admits(spot_edge(store, at.0, width), target)
                &&& hub_edges_of(store, self.head_of(), width).contains(spot_edge(store, at.0, width))
            },
    ))]
    pub(super) fn find_hub_past<M: Memory>(
        &self,
        store: &Store<M>,
        target: u32,
        want: Want<'_>,
        past: u32,
    ) -> Option<(Spot, u32)> {
        let Tier::Hub { directory, .. } = self.head.tier else {
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost count = match self.head.tier {
                Tier::Hub { count, .. } => count as int,
                _ => 0,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count), Ghost(width));
        let found = find_past(store, directory, target, want, past);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Some(at) = found {
                lemma_spot_held(store, directory as int, at.0, width);
            }
        }
        found
    }

    /// How many edges more a hub takes for certain ([`spare`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<int>
        requires
            store.wf(),
            hub_held(store, self.head_of(), width),
        ensures
            (r > 0) == hub_roomy(store, self.head_of()),
    ))]
    pub(super) fn hub_spare<M: Memory>(&self, store: &Store<M>) -> u32 {
        let Tier::Hub { count, directory } = self.head.tier else {
            return 0;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_page_ok(store, directory as int, count as int, width, 0);
            lemma_pages(store, directory as int, count as int, width);
        }
        spare(store, directory, count)
    }

    /// Inserts into the tail of the leaf where `target` belongs, making room first when the
    /// leaf is full, and before that moving the directory up ([`rise()`]) when it is a full nook
    /// or extent.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(store).spare() >= if rises(old(store), old(self).head_of()) { 6int } else { 4int },
            old(scratch).ready(),
            sits(old(store), node, old(self).place_of()),
            old(self).place_of() matches Place::Record { .. } ==> old(store).record_bytes(node).len() == NODE_RECORD,
            old(self).head_of().fits(old(self).place_of().slot_of()),
            hub_held(old(store), old(self).head_of(), value@.len() as int),
            hub_roomy(old(store), old(self).head_of()),
            forall|x: nat| #[trigger] hub_set(old(store), old(self).head_of()).contains(x)
                ==> !in_place(old(self).place_of(), x as int),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            hub_held(final(store), final(self).head_of(), value@.len() as int),
            forall|x: nat| #[trigger] hub_set(final(store), final(self).head_of()).contains(x)
                ==> !in_place(final(self).place_of(), x as int),
            changed(final(store), old(store), node, *final(self),
                hub_set(old(store), old(self).head_of()) + hub_set(final(store), final(self).head_of())),
            !rises(old(store), old(self).head_of())
                ==> hub_set(old(store), old(self).head_of()).subset_of(hub_set(final(store), final(self).head_of())),
            forall|x: nat| #[trigger] hub_set(final(store), final(self).head_of()).contains(x)
                ==> hub_set(old(store), old(self).head_of()).contains(x) || !old(store).owned().contains_key(x),
            final(store).spare() + (if rises(old(store), old(self).head_of()) { 6int } else { 4int }) >= old(store).spare(),
            final(scratch).ready(),
            hub_edges_of(final(store), final(self).head_of(), value@.len() as int).to_multiset()
                == hub_edges_of(old(store), old(self).head_of(), value@.len() as int).to_multiset().insert((target, value@)),
    ))]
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost w = value@.len() as int;
            let ghost d = directory as int;
            let ghost slot = self.place.slot_of();
            crate::bucket::lemma_fitted(was, slot);
            crate::bucket::head::lemma_least(was);
            was.lemma_hub(slot);
            lemma_pages(store, d, count as int, w);
            lemma_page_ok(store, d, count as int, w, 0);
            lemma_hub_page_owns(store, d);
            let ghost mut top = d;
            let ghost mut moved = *store;
            lemma_risen_same(store, d);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count as int));
        let first = insert_in_hub(store, scratch, directory, (target, value));
        let grown = if let Some(grown) = first {
            grown
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(count as int), Ghost(w));
            let risen = rise(store, scratch, directory);
            #[cfg(verus_keep_ghost)]
            proof! {
                top = risen as int;
                moved = *store;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(count as int));
            let again = insert_in_hub(store, scratch, risen, (target, value));
            let Some(grown) = again else {
                return;
            };
            grown
        };
        self.head.tier = Tier::Hub {
            count: count + 1,
            directory: grown,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            self.head.lemma_hub(slot);
            assert(hub_page_ok(&mid, grown as int));
            lemma_hub_page_owns(&mid, grown as int);
            if !in_extent(grown as int) {
                store.lemma_bounded(grown as int, 1);
                assert(grown / PAGE <= u32::MAX) by (nonlinear_arith)
                    requires grown < 0x1000_0000_0000;
            }
            assert(hub_set(old(store), was) == pages_set(hub_pages(old(store), d)));
            lemma_risen_grown(&mid, &moved, old(store), (d, top, grown as int), self.place);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            let region = hub_set(&mid, self.head);
            lemma_saved_apart(store, &mid, node, *self, region);
            lemma_hub_apart(store, &mid, (grown as int, count + 1, w));
            lemma_changed(store, &mid, old(store), node, *self, hub_set(old(store), was) + region);
        }
    }

    /// Removes the edge at `spot`: a tail edge is replaced by the tail's last, a sorted one closes
    /// the gap.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            sits(old(store), node, old(self).place_of()),
            old(self).place_of() matches Place::Record { .. } ==> old(store).record_bytes(node).len() == NODE_RECORD,
            old(self).head_of().fits(old(self).place_of().slot_of()),
            hub_held(old(store), old(self).head_of(), width.size() as int),
            hub_spot(old(store), old(self).head_of(), spot),
            forall|x: nat| #[trigger] hub_set(old(store), old(self).head_of()).contains(x)
                ==> !in_place(old(self).place_of(), x as int),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            hub_held(final(store), final(self).head_of(), width.size() as int),
            hub_set(final(store), final(self).head_of()) == hub_set(old(store), old(self).head_of()),
            changed(final(store), old(store), node, *final(self), hub_set(old(store), old(self).head_of())),
            final(store).spare() == old(store).spare(),
            final(scratch).ready(),
            hub_edges_of(final(store), final(self).head_of(), width.size() as int).to_multiset()
                == hub_edges_of(old(store), old(self).head_of(), width.size() as int).to_multiset()
                    .remove(spot_edge(old(store), spot, width.size() as int)),
            spot.earlier_of() matches Some(s) ==> hub_spot(final(store), final(self).head_of(), s),
            final(self).head_of().tier matches Tier::Hub { directory: top, .. }
                && (spot matches Spot::Leaf { directory, entry, .. } ==> leads_to(final(store), top as int, directory, entry)),
    ))]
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost w = width.size() as int;
            let ghost path: Path = choose|p: Path| path_ok(store, top as int, p) && p.directory == directory && p.leaf == i;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = lemma_path_of(store, top as int, directory, i);
            assert(path_ok(store, top as int, p) && p.directory == directory && p.leaf == i);
            lemma_path(store, top as int, count as int, w, path);
        }
        let mut entry = Entry::read(store, directory, i);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top as int), Ghost(count as int), Ghost(path));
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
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
            lemma_hub_apart(store, &mid, (top as int, count - 1, w));
            lemma_changed(store, &mid, old(store), node, *self, region);
            lemma_leads_to(&mid, top as int, path);
            lemma_hub_owned(&mid, self.head, w);
            assert forall|x: nat| #[trigger] hub_set(&mid, self.head).contains(x)
                implies store.owned().contains_key(x) && store.owned()[x] == mid.owned()[x] by {
                assert(region.contains(x));
                assert(mid.owned().dom().contains(x));
            }
            if let Some(s) = spot.earlier_of() {
                assert(hub_spot(&mid, self.head, s));
                lemma_spot_kept(store, &mid, self.head, s, w);
            }
            lemma_leads_kept(store, &mid, self.head, (directory, i), w);
        }
    }

    /// Removes the edge at `last`, the last of its leaf, and those before it, `gone` in all.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            sits(old(store), node, old(self).place_of()),
            old(self).place_of() matches Place::Record { .. } ==> old(store).record_bytes(node).len() == NODE_RECORD,
            old(self).head_of().fits(old(self).place_of().slot_of()),
            hub_held(old(store), old(self).head_of(), width.size() as int),
            hub_spot(old(store), old(self).head_of(), last),
            gone <= spot_run(old(store), last, width.size() as int).len(),
            forall|x: nat| #[trigger] hub_set(old(store), old(self).head_of()).contains(x)
                ==> !in_place(old(self).place_of(), x as int),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().tier is Hub,
            hub_held(final(store), final(self).head_of(), width.size() as int),
            hub_set(final(store), final(self).head_of()) == hub_set(old(store), old(self).head_of()),
            changed(final(store), old(store), node, *final(self), hub_set(old(store), old(self).head_of())),
            final(store).spare() == old(store).spare(),
            hub_edges_of(final(store), final(self).head_of(), width.size() as int).to_multiset()
                .add(spot_run(old(store), last, width.size() as int)
                    .skip(spot_run(old(store), last, width.size() as int).len() - gone).to_multiset())
                == hub_edges_of(old(store), old(self).head_of(), width.size() as int).to_multiset(),
    ))]
    pub(super) fn cut_hub<M: Memory>(&mut self, store: &mut Store<M>, last: Spot, gone: u32) {
        let (
            Tier::Hub {
                count,
                directory: top,
            },
            Spot::Leaf {
                directory,
                entry: i,
                ..
            },
        ) = (self.head.tier, last)
        else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost w = width.size() as int;
            let ghost path = lemma_path_of(store, top as int, directory, i);
            lemma_path(store, top as int, count as int, w, path);
            lemma_entry_in_fits(store, directory as int, i as int);
            lemma_leaf(w, 0, entry_in(store, directory as int, i as int).ids);
        }
        let mut entry = Entry::read(store, directory, i);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost e0 = entry;
            assert(leaf_ok(store, e0, w));
            lemma_spot_run(store, was, last, w);
        }
        let keep = entry.len() - gone;
        entry.sorted = entry.sorted.min(keep);
        entry.tail = keep - entry.sorted;
        entry.write(store, directory, i);
        self.head.tier = Tier::Hub {
            count: count - gone,
            directory: top,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(entry == cut_entry(e0, keep as int));
            lemma_leaf_cut(&mid, old(store), (top as int, count as int, w), (path, keep as int));
            let slot = self.place.slot_of();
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
            lemma_saved_apart(store, &mid, node, *self, region);
            lemma_hub_apart(store, &mid, (top as int, count - gone, w));
            lemma_changed(store, &mid, old(store), node, *self, region);
        }
    }
}

/// Reads the value of the edge at `spot` of the hub of `head` into `out`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(head): Ghost<Head>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_held(store, head, width),
        hub_spot(store, head, spot),
        old(out)@.len() == width,
    ensures
        final(out)@ == spot_edge(store, spot, width).1,
))]
pub(super) fn read_spot<M: Memory>(store: &Store<M>, spot: Spot, out: &mut [u8]) {
    let Spot::Leaf {
        leaf, index, ids, ..
    } = spot
    else {
        return;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_spot_leaf(store, head, spot, width);
    }
    store.read(value_at((leaf, ids), index, out.len()), out);
}

/// The target of the edge at `spot` of the hub of `head`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(head): Ghost<Head>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_held(store, head, width),
        hub_spot(store, head, spot),
    ensures
        r == spot_edge(store, spot, width).0,
))]
#[inline]
pub(super) fn target_at_spot<M: Memory>(store: &Store<M>, spot: Spot) -> u32 {
    let Spot::Leaf {
        leaf, index, ids, ..
    } = spot
    else {
        return 0;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_spot_leaf(store, head, spot, width);
        if let Spot::Leaf { directory, entry, .. } = spot {
            let e = entry_in(store, directory as int, entry as int);
            lemma_leaf(width, (e.sorted + e.tail) as int, ids);
            assert(store.owns(leaf as int, ids.off(e.sorted + e.tail)));
            assert forall|a: int| leaf + ids.off(index as int) <= a < leaf + ids.off(index as int) + ids.size()
                implies #[trigger] store.owned().dom().contains(a as nat) by {
                assert(leaf <= a < leaf + ids.off(e.sorted + e.tail));
            }
        }
    }
    nth(store, leaf, index, ids)
}

/// Writes `value` to the edge at `spot` of the hub of `head`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(head): Ghost<Head>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        hub_held(old(store), head, width),
        hub_spot(old(store), head, spot),
        value@.len() == width,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        hub_held(final(store), head, width),
        hub_set(final(store), head) == hub_set(old(store), head),
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !hub_set(old(store), head).contains(a)
            ==> final(store).owned()[a] == old(store).owned()[a],
        hub_edges_of(final(store), head, width).to_multiset()
            == hub_edges_of(old(store), head, width).to_multiset()
                .remove(spot_edge(old(store), spot, width))
                .insert((spot_edge(old(store), spot, width).0, value@)),
))]
pub(super) fn write_spot<M: Memory>(store: &mut Store<M>, spot: Spot, value: &[u8]) {
    let Spot::Leaf {
        leaf, index, ids, ..
    } = spot
    else {
        return;
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost path = lemma_spot_leaf(store, head, spot, width);
    }
    store.write(value_at((leaf, ids), index, value.len()), value);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Tier::Hub { count, directory: top } = head.tier {
            let hub = (top as int, count as int, width);
            lemma_leaf_set(store, old(store), hub, (path, index as int), value@);
            lemma_pages_placed(old(store), top as int);
            assert forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !hub_set(old(store), head).contains(a)
                implies store.owned()[a] == old(store).owned()[a] by {}
        }
    }
}

/// Writes `edge` into the tail of the leaf of `path` (whose entry is `entry`), which has room for
/// it: where [`tail_slot`] puts it, so that a tail that ascends still does and the merge that
/// empties it has nothing to sort.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, edge.1@.len() as int),
        path_ok(old(store), top, path),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
        old(entry).sorted + old(entry).tail < leaf_cap_of(edge.1@.len() as int, old(entry).ids),
        old(entry).ids.holds(edge.0),
        old(entry).tail < TAIL,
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
        hub_frame(final(store), old(store), top),
        hub_pages(final(store), top) == hub_pages(old(store), top),
        path_ok(final(store), top, path),
        *final(entry) == entry_in(final(store), path.directory as int, path.leaf as int),
))]
fn append_tail<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: &mut Entry,
    edge: (u32, &[u8]),
) {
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
        lemma_leaf(w, n + 1, entry.ids);
        lemma_leaf(w, n as int, entry.ids);
        assert(leaf_ok(store, *entry, w));
        assert(store.owns(entry.leaf as int, entry.ids.off(n + 1)));
        assert(w > 0 ==> store.owns(leaf_arrays(entry.leaf, w, entry.ids).1 as int, w * (n + 1)));
    }
    let len = entry.len();
    let arrays = (entry.leaf, values_of(entry.run(), width));
    let tail = (entry.at(entry.sorted), entry.ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(store.owns(tail.0 as int, tail.1.off(entry.tail as int)));
    }
    let slot = entry.sorted + tail_slot(store, tail, entry.tail, edge.0);
    insert_at(store, scratch, (arrays, entry.ids), (len, slot), edge);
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
        lemma_tail_put(store, &mid, &before, hub, path, (edge.0, edge.1@), slot as int);
    }
}

/// Removes edge `at.2` of the leaf listed as entry `at.1` of the directory at `at.0` (whose
/// entry is `entry`), then rewrites the entry: a tail edge, or the last sorted one before a tail,
/// is replaced by the tail's last, any other sorted one closes the gap, or an edge of the tail
/// fills it ([`refill`]).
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
        final(entry).leaf == old(entry).leaf,
        final(entry).ids == old(entry).ids,
        final(entry).sorted + final(entry).tail == old(entry).sorted + old(entry).tail - 1,
))]
fn remove_in_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    entry: &mut Entry,
    at: (u64, u32, u32),
    width: usize,
) {
    let (directory, i, index) = at;
    let (leaf, ids) = entry.run();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost e0 = *entry;
        let ghost w = width as int;
        let ghost n = e0.sorted + e0.tail;
        let ghost arrays = leaf_arrays(leaf, w, ids);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, path);
        lemma_leaf(w, n as int, ids);
        assert(leaf_ok(store, e0, w));
        assert(0 <= w * n);
        assert(store.owns(leaf as int, ids.off(n as int)));
        assert(w > 0 ==> store.owns(arrays.1 as int, w * n));
    }
    if refill::refills(store, entry, index) {
        refill::refill(store, scratch, entry, index, width);
        entry.tail -= 1;
    // The last sorted edge before a tail takes the tail's last in its place, which joins the
    // tail, rather than the tail moving down.
    } else if index < entry.sorted && !(index + 1 == entry.sorted && entry.tail > 0) {
        remove_at(
            store,
            scratch,
            ((leaf, values_of((leaf, ids), width)), ids),
            (entry.len(), index),
            width,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_closed(store, &before, e0, index as int, w);
        }
        entry.sorted -= 1;
    } else {
        let last = entry.len() - 1;
        if index == last {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(run_of(store, leaf as int, n - 1, ids) =~= run_of(store, leaf as int, n as int, ids).remove(index as int));
                assert(vals_of(store, arrays.1 as int, n - 1, w) =~= vals_of(store, arrays.1 as int, n as int, w).remove(index as int));
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(w * last + w <= w * n && 0 <= w * index && w * index + w <= w * n) by (nonlinear_arith)
                    requires last == n - 1, index < n, 0 <= w;
            }
            shift(
                store,
                scratch.one.as_mut_slice(),
                leaf + ids.offset(last),
                leaf + ids.offset(index),
                ids.len(),
            );
            shift(
                store,
                scratch.one.as_mut_slice(),
                value_at((leaf, ids), last, width),
                value_at((leaf, ids), index, width),
                width,
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_swap_last(store, &before, arrays, (n as int, index as int), w, ids);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_closed(store, &before, e0, index as int, w);
        }
        if index < entry.sorted {
            entry.sorted -= 1;
        } else {
            entry.tail -= 1;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&before, directory as int, i as int);
    }
    entry.write(store, directory, i);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_removed(store, &mid, &before, (top, count, w), (path, index as int), *entry);
    }
}

/// Sorts the tail of the leaf of `path`, entry `at.1` of the directory at `at.0` (whose entry is
/// `entry`), into its sorted part.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(path): Ghost<Path>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, width as int),
        path_ok(old(store), top, path),
        at == (path.directory, path.leaf),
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
        hub_leaves(final(store), top) == hub_leaves(old(store), top).update(path_pos(old(store), top, path), *final(entry)),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn merge_tail<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    at: (u64, u32),
    entry: &mut Entry,
    width: usize,
) {
    if entry.tail == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(*entry =~= merged_entry(*entry));
            lemma_path(store, top, count, width as int, path);
            assert(hub_leaves(store, top).update(path_pos(store, top, path), *entry) =~= hub_leaves(store, top));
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
        lemma_leaf(w, n as int, e0.ids);
        assert(leaf_ok(store, *entry, w));
        assert(n * w == w * n) by (nonlinear_arith);
    }
    let (sorted, len) = (index(entry.sorted), index(entry.len()));
    let (one_targets, one_values) = scratch.one.split_at_mut(4096);
    let (Some(targets), Some(values)) = (
        one_targets.get_mut(..entry.ids.span(len)),
        one_values.get_mut(..len * width),
    ) else {
        return;
    };
    store.read(entry.leaf, targets);
    if width > 0 {
        store.read(values_of(entry.run(), width), values);
    }
    let mut room = [(0_u32, 0_usize); TAIL_ROOM];
    let Some(tail) = room.get_mut(..len - sorted) else {
        return;
    };
    let targets = Targets::new(targets, entry.ids);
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
        (entry.run(), width),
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
        let at = (e0.leaf as int, leaf_arrays(e0.leaf, w, e0.ids).1 as int, w);
        let run = (start as int, n as int);
        let m = (order, out_targets@, out_values@);
        lemma_order_below(order, (start as int, sorted as int, n as int), tail@);
        assert(merge_wrote(mid.owned(), before.owned(), at, run, (out_targets@, out_values@), e0.ids));
        lemma_merge_targets(mid.owned(), before.owned(), at, run, m, e0.ids);
        lemma_merge_values(mid.owned(), before.owned(), at, run, m, e0.ids);
    }
    entry.write(store, at.0, at.1);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(*entry == merged_entry(e0));
        lemma_merge_done(store, &before, (top, count, w), path, (start as int, order, tail@, mid.owned()));
    }
}

/// Writes the `run.1` edges of `out` over the leaf at `leaf.0.0`, whose targets are as wide as
/// `leaf.0.1`, from edge `run.0` on, values `leaf.1` bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        leaf.1 <= MAX_WIDTH,
        leaf.0.0 + PAGE <= u64::MAX,
        old(store).owns(leaf.0.0 as int, PAGE as int),
        run.0 + run.1 <= leaf_cap_of(leaf.1 as int, leaf.0.1),
        leaf.0.1.off(run.1 as int) <= out.0@.len(),
        leaf.1 * run.1 <= out.1@.len(),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        merge_wrote(final(store).owned(), old(store).owned(), (leaf.0.0 as int, leaf_arrays(leaf.0.0, leaf.1 as int, leaf.0.1).1 as int, leaf.1 as int),
            (run.0 as int, run.0 + run.1), (out.0@, out.1@), leaf.0.1),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
fn put_merged<M: Memory>(
    store: &mut Store<M>,
    leaf: ((u64, Ids), usize),
    run: (usize, usize),
    out: (&[u8], &[u8]),
) {
    let (((at, ids), width), (start, written)) = (leaf, run);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
        let ghost n = start + written;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(w, n as int, ids);
        lemma_leaf(w, start as int, ids);
        ids.lemma_off(start as int);
        assert(written * width == w * written && start * width == w * start && 0 <= w * start
            && w * start + w * written == w * n) by (nonlinear_arith)
            requires n == start + written, w == width;
    }
    store.write(
        at + start as u64 * ids.bytes(),
        le::slice(out.0, 0, ids.span(written)),
    );
    if width > 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = leaf_arrays(at, w, ids).1 as int;
            assert(store.owned().dom() == before.owned().dom());
            assert forall|a: nat| v + w * start <= a < v + w * start + w * written implies #[trigger] store.owned().dom().contains(a) by {
                assert(before.owned().dom().contains(a));
            }
        }
        store.write(
            values_of((at, ids), width) + start as u64 * width as u64,
            le::slice(out.1, 0, written * width),
        );
    }
}

/// Spells the targets of the leaf of `entry`, at `at` in its directory, in `to.1` each, if they
/// are not: an empty leaf's in any width, another's only in the wider one. Its values, `to.0`
/// bytes each, move to where that leaves room for them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(path): Ghost<Path>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, to.0 as int),
        path_ok(old(store), top, path),
        at == (path.directory, path.leaf),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
        old(entry).sorted + old(entry).tail <= leaf_cap_of(to.0 as int, to.1),
        to.1 is Long || to.1 == old(entry).ids || old(entry).sorted + old(entry).tail == 0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count, to.0 as int),
        hub_edges(final(store), top, to.0 as int).to_multiset() == hub_edges(old(store), top, to.0 as int).to_multiset(),
        hub_frame(final(store), old(store), top),
        hub_pages(final(store), top) == hub_pages(old(store), top),
        hub_fences(final(store), top) == hub_fences(old(store), top),
        path_ok(final(store), top, path),
        path_pos(final(store), top, path) == path_pos(old(store), top, path),
        *final(entry) == entry_in(final(store), path.directory as int, path.leaf as int),
        *final(entry) == wide_entry(*old(entry), to.1),
        hub_leaves(final(store), top) == hub_leaves(old(store), top).update(path_pos(old(store), top, path), *final(entry)),
))]
fn respell<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    at: (u64, u32),
    entry: &mut Entry,
    to: (usize, Ids),
) {
    let (width, ids) = to;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost e0 = *entry;
        let ghost w = width as int;
        let ghost n = e0.sorted + e0.tail;
        let ghost hub = (top, count, w);
        lemma_path(store, top, count, w, path);
        assert(leaf_ok(store, e0, w));
        lemma_leaf(w, n as int, e0.ids);
        lemma_leaf(w, n as int, ids);
        lemma_entry_in_fits(store, path.directory as int, path.leaf as int);
    }
    if entry.ids.same(ids) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hub_leaves(store, top).update(path_pos(store, top, path), *entry) =~= hub_leaves(store, top));
        }
        return;
    }
    let len = index(entry.len());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(len * width == w * n) by (nonlinear_arith)
            requires len == n, w == width;
    }
    let (one_targets, one_values) = scratch.one.split_at_mut(4096);
    if len > 0 {
        let (Some(words), Some(values)) = (
            one_targets.get_mut(..len * 4),
            one_values.get_mut(..len * width),
        ) else {
            return;
        };
        let (_, half) = words.split_at_mut(len * 2);
        store.read(entry.leaf, half);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost short = half@;
            lemma_run_bytes(before.owned(), e0.leaf as int, n as int, Ids::Short);
        }
        if width > 0 {
            store.read(values_of(entry.run(), width), values);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words@.skip(words@.len() as int / 2) =~= short);
        }
        ids::widen(words);
        store.write(entry.leaf, words);
        if width > 0 {
            store.write(values_of((entry.leaf, ids), width), values);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_spelled_anew(store.owned(), before.owned(), e0.leaf, (n as int, w), leaf_arrays(e0.leaf, w, e0.ids).1 as int, ids, (words@, values@));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = store.owned();
    }
    entry.ids = ids;
    entry.write(store, at.0, at.1);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_respelled(store, mid, &before, hub, path, ids);
    }
}
