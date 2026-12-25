//! A bucket: one node's edges of one key, kept in ascending order of the other end.
//!
//! A bucket's head sits in its node's record (or in the record's list of heads) and says which of
//! three tiers holds the edges:
//!
//! - **inline**: in the head itself, up to 20 bytes of targets then values;
//! - **array**: a sorted array in one slab extent, targets then values, up to [`ARRAY_MAX`]
//!   edges, or twice as many when its targets take two bytes each;
//! - **hub**: 4 KiB leaves `[targets; L][values; L]`, each a sorted part then an unsorted tail of
//!   up to [`TAIL`], under a directory page of fences.
//!
//! Targets take two bytes each while all those of the bucket, or of a hub's leaf, are below 2^16,
//! and four once one is not ([`Ids`]).
//!
//! Parallel edges are a multiset: a bucket holds a target as often as there are such edges.

use crate::edge::MAX_LEN;
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::{Key, Width};
use crate::store::ids::Ids;
#[cfg(verus_keep_ghost)]
use crate::store::ids::Targets;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u16_bytes, u32_bytes, u32_of, u64_bytes, u64_of, window};
use crate::store::memory::Memory;
use crate::store::{Class, PAGE, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{
    NODE_RECORD, bytes_of, lemma_inside, lemma_written_inside, lemma_written_outside, placed_map,
    written,
};
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod array;
mod bag;
pub(crate) use bag::Bag;
#[cfg(verus_keep_ghost)]
pub use bag::values_in;
mod build;
pub(crate) use build::fill_pages;
#[cfg(verus_keep_ghost)]
pub(crate) use build::{fill_cost, fill_fits, lemma_fill_cost};
mod fence;
mod head;
mod hub;
mod inline;
pub(crate) use hub::Seek;
mod merge;
#[cfg(verus_keep_ghost)]
pub(crate) use merge::lemma_map_multiset;
#[cfg(verus_keep_ghost)]
mod model;
pub(crate) mod read;
#[cfg(verus_keep_ghost)]
pub use read::ascend::{kept, rising_from};
#[cfg(verus_keep_ghost)]
pub use read::{numbers, ordered, targets};
mod run;
mod search;
mod seat;
mod shrink;

pub(crate) use head::NAME;
#[cfg(verus_keep_ghost)]
pub(crate) use head::names_of;
#[cfg(verus_keep_ghost)]
pub(crate) use head::{_VERUS_VERIFIED_peek_array, _VERUS_VERIFIED_peek_inline};
pub(crate) use head::{FULL, Slot, key_in, peek_array, peek_bare, peek_count, peek_inline};
#[cfg(verus_keep_ghost)]
pub(crate) use head::{lemma_blank_held, lemma_fitted, lemma_least_small};
#[cfg(verus_keep_ghost)]
pub(crate) use model::stored;
#[cfg(verus_keep_ghost)]
use model::*;
#[cfg(verus_keep_ghost)]
pub(crate) use seat::{extent_len, in_extent};

/// The most edges an array holds whose targets take four bytes each; twice as many fit one whose
/// targets take two. One more makes the bucket a hub.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ARRAY_MAX: u32 = 512;

/// The most edges a leaf's unsorted tail holds before this writer merges it into the sorted part:
/// a tuning of the writer, free to change up to [`MAX_TAIL`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TAIL: u32 = 64;

/// The most edges a leaf's unsorted tail may hold: part of the layout, as every reader of it
/// keeps room for a tail this long, whatever [`TAIL`] the writer of a leaf merged at.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_TAIL: u32 = 128;

/// [`MAX_TAIL`], as a buffer length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TAIL_ROOM: usize = 128;

const _: () = assert!(TAIL <= MAX_TAIL);

/// Bytes of a directory page before its entries: the number of leaves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const DIRECTORY_HEADER: u64 = 4;

/// Bytes of a directory entry: the leaf's fence, page, sorted and tail counts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ENTRY: u64 = 12;

/// The bytes of a hub page its leaf, directory or root may use: the last 64 are left for a small
/// hub's directory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BODY: u64 = 4032;

/// The most entries a small hub's directory lists, in the last 64 bytes of its first leaf's page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const NOOK_MAX: u32 = 4;

/// The most entries a directory (or root) lists: as many as fill a page's [`BODY`].
#[cfg(not(test))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
const DIRECTORY_MAX: u32 = 335;

/// The most entries a directory (or root) lists in tests: few, so that hubs of thousands of edges
/// reach every level.
#[cfg(test)]
const DIRECTORY_MAX: u32 = 16;

/// The pages one edge's two halves can take at most: per half, three for its list of heads and
/// six for the insert ([`Bucket::insert`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const PAGES_PER_EDGE: u64 = 18;

/// A bucket's head: its key and where its edges are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Head {
    pub(in crate::bucket) key: Key,
    pub(in crate::bucket) tier: Tier,
}

/// Where a bucket's edges are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::bucket) enum Tier {
    /// In the head: targets, then values from the end of the targets' room.
    Inline { count: u8, ids: Ids, data: [u8; 20] },
    /// In the extent of `class` at `at`: `[targets; cap][values; cap]`.
    Array {
        count: u16,
        class: Class,
        at: u64,
        ids: Ids,
    },
    /// Under the directory page at `directory`.
    Hub { count: u32, directory: u64 },
}

/// Bytes a prefetch brings in: a cache line of the common processors.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const LINE: u64 = 64;

/// Buffers a write moves bytes through: a bucket's array or a leaf, targets and values.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Scratch {
    one: Vec<u8>,
    two: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {


impl Scratch {
    /// Each buffer holds [`SCRATCH`] bytes.
    pub(crate) closed spec fn ready(&self) -> bool {
        self.one@.len() == SCRATCH && self.two@.len() == SCRATCH
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Scratch {
    /// Buffers for any bucket.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.ready(),
    ))]
    pub(crate) fn new() -> Self {
        Self {
            one: vec![0; SCRATCH],
            two: vec![0; SCRATCH],
        }
    }

    /// The two buffers.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).ready(),
        ensures
            r.0@.len() == SCRATCH,
            r.1@.len() == SCRATCH,
            final(r.0)@.len() == SCRATCH && final(r.1)@.len() == SCRATCH ==> final(self).ready(),
    ))]
    #[inline]
    pub(crate) fn both(&mut self) -> (&mut [u8], &mut [u8]) {
        (self.one.as_mut_slice(), self.two.as_mut_slice())
    }
}

/// Bytes of each scratch buffer: a leaf's targets and values.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const SCRATCH: usize = 2 * 4096;

/// Where a head is stored, and so the room it has.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(crate) enum Place {
    /// In the node record at `at`, from byte `from` of it, with `slot`'s room.
    Record { from: u8, slot: Slot, at: u64 },
    /// In a list of heads, at offset `at` of an extent the graph took, with [`Slot::Full`]'s
    /// room.
    Listed { at: u64 },
    /// In a packed list of heads, at offset `at` of an extent the graph took, with `size` bytes
    /// of room, the list's `index`-th head.
    Packed { at: u64, size: u8, index: u8 },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Place {
    /// The room a head here has.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.slot_of(),
    ))]
    const fn slot(self) -> Slot {
        match self {
            Self::Record { slot, .. } => slot,
            Self::Listed { .. } => Slot::Full,
            Self::Packed { size, .. } => Slot::Fit(size),
        }
    }
}

/// A head and where it is stored.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct Bucket {
    /// Where the head is.
    place: Place,
    head: Head,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Hints the memory at what an edit here reads first: the front of an array's targets and
    /// their end, or a hub's directory. The two ends of an edge are apart in memory, and hinted
    /// together they are fetched together, where reading one after the other waits for each.
    #[inline]
    pub(crate) fn hint<M: Memory>(&self, store: &Store<M>) {
        match self.head.tier {
            Tier::Array { at, count, ids, .. } => {
                let _front = store.prefetch(at);
                let _next = store.prefetch(at.wrapping_add(LINE));
                let _end = store.prefetch(at.wrapping_add(ids.offset(u32::from(count))));
            }
            Tier::Hub { directory, .. } => {
                let _top = store.prefetch(directory);
            }
            Tier::Inline { .. } => {}
        }
    }
}

/// Which edges a search finds: any to the target, or only one carrying a value too.
///
/// An edge's two halves are found apart, at each end; with parallel edges of differing values,
/// the second half is looked up by the value the first carries, so that both are of one edge.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Want<'a> {
    /// Any edge to the target.
    Target,
    /// An edge to the target carrying this value.
    Edge(&'a [u8]),
    /// An edge to the target carrying a value of these.
    Among(&'a Bag<'a>),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Want<'a> {
    /// How many bytes a value it admits has; 0 when it asks for none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.width_of(),
    ))]
    #[inline]
    pub(crate) const fn width(self) -> usize {
        match self {
            Want::Target => 0,
            Want::Edge(v) => v.len(),
            Want::Among(bag) => bag.width(),
        }
    }

    /// Whether an edge to the target carrying `value` is one it admits.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self matches Want::Among(bag) ==> bag.wf(),
        ensures
            r == self.accepts(value@),
    ))]
    #[inline]
    fn takes(self, value: &[u8]) -> bool {
        match self {
            Want::Target => true,
            Want::Edge(v) => le::same(value, v),
            Want::Among(bag) => bag.holds(value),
        }
    }

    /// The search for an edge carrying `value`. Without a value any edge to the target is the
    /// one, and a search for the target alone finds the last, which moves the fewest when removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (if value@.len() == 0 { Want::Target } else { Want::Edge(value) }),
    ))]
    pub(crate) fn carrying(value: &'a [u8]) -> Self {
        if value.is_empty() {
            Want::Target
        } else {
            Want::Edge(value)
        }
    }
}

/// Where an edge was removed from a bucket, for the bucket to check whether it shrinks there.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(crate) enum Removed {
    /// At this spot, whose leaf a hub still lists.
    At(Spot),
    /// An edge to this target.
    To(u32),
}

/// Where one edge of a bucket is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(crate) enum Spot {
    /// At this index of an inline or array bucket.
    Index(u32),
    /// In a hub's leaf.
    Leaf {
        /// The directory listing the leaf.
        directory: u64,
        /// The leaf's entry in it.
        entry: u32,
        /// The leaf page's offset.
        leaf: u64,
        /// How wide the leaf's targets are.
        ids: Ids,
        /// The edge's index in the leaf.
        index: u32,
    },
}

#[cfg(verus_keep_ghost)]
verus! {

impl Spot {
    /// The spot one edge earlier in the same run, if there is one.
    pub(crate) open spec fn earlier_of(self) -> Option<Spot> {
        match self {
            Spot::Index(i) => if i > 0 { Some(Spot::Index((i - 1) as u32)) } else { None },
            Spot::Leaf { directory, entry, leaf, ids, index } => if index > 0 {
                Some(Spot::Leaf { directory, entry, leaf, ids, index: (index - 1) as u32 })
            } else {
                None
            },
        }
    }

    /// The edge's index in its run.
    pub(crate) open spec fn at(self) -> int {
        match self {
            Spot::Index(i) => i as int,
            Spot::Leaf { index, .. } => index as int,
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Spot {
    /// The index in an inline or array bucket, if the spot is in one.
    #[inline]
    pub(crate) const fn index(self) -> Option<u32> {
        match self {
            Self::Index(i) => Some(i),
            Self::Leaf { .. } => None,
        }
    }

    /// The spot one edge earlier in the same run, if there is one: after the edge at a spot is
    /// removed, the one before it is still where it was.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.earlier_of(),
    ))]
    #[inline]
    pub(crate) const fn earlier(self) -> Option<Self> {
        match self {
            Self::Index(i) => match i.checked_sub(1) {
                Some(i) => Some(Self::Index(i)),
                None => None,
            },
            Self::Leaf {
                directory,
                entry,
                leaf,
                ids,
                index,
            } => match index.checked_sub(1) {
                Some(index) => Some(Self::Leaf {
                    directory,
                    entry,
                    leaf,
                    ids,
                    index,
                }),
                None => None,
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Head {
    /// How many edges the bucket holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.count_spec(),
    ))]
    fn count(&self) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_count_tier();
        }
        match self.tier {
            Tier::Inline { count, .. } => u32::from(count),
            Tier::Array { count, .. } => u32::from(count),
            Tier::Hub { count, .. } => count,
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// What a head holds, whichever slot holds it: an inline bucket's targets and values, or where
/// the other tiers keep their edges.
pub(crate) enum Held {
    /// Edges in the head: targets, how wide the head keeps them, and values.
    Inline { key: Key, ids: Ids, targets: Seq<u32>, values: Seq<u8> },
    /// An array's or hub's head, the same in every slot.
    Other { head: Head },
}

impl Held {
    /// An empty bucket of `key`.
    pub(crate) open spec fn empty(key: Key) -> Self {
        Held::Inline { key, ids: Ids::Short, targets: Seq::empty(), values: Seq::empty() }
    }

    /// The edges an inline bucket holds, with values of `width` bytes, in order.
    pub(crate) open spec fn edges(self, width: int) -> Seq<(u32, Seq<u8>)> {
        match self {
            Held::Inline { targets, values, .. } => pairs(targets, values, width),
            Held::Other { .. } => Seq::empty(),
        }
    }
}

/// The edges to `targets` whose values (`width` bytes each) are `values`, in order.
pub(crate) open spec fn pairs(targets: Seq<u32>, values: Seq<u8>, width: int) -> Seq<(u32, Seq<u8>)> {
    Seq::new(
        targets.len(),
        |k: int| (targets[k], values.subrange(width * k, width * k + width)),
    )
}

/// The edges of a run are those of all but its last, then its last.
pub(crate) proof fn lemma_pairs_last(targets: Seq<u32>, values: Seq<u8>, width: int, n: int)
    requires
        n >= 1,
        width >= 0,
        targets.len() == n,
        values.len() == width * n,
    ensures
        pairs(targets, values, width) == pairs(targets.subrange(0, n - 1), values.subrange(0, width * (n - 1)), width)
            .insert(n - 1, (targets[n - 1], window(values, width * (n - 1), width))),
{
    let whole = pairs(targets, values, width);
    let first = pairs(targets.subrange(0, n - 1), values.subrange(0, width * (n - 1)), width);
    assert(width * (n - 1) + width == width * n) by (nonlinear_arith);
    assert forall|k: int| 0 <= k < n - 1 implies #[trigger] first[k] == whole[k] by {
        assert(width * k + width <= width * (n - 1)) by (nonlinear_arith)
            requires k < n - 1, width >= 0;
        assert(values.subrange(0, width * (n - 1)).subrange(width * k, width * k + width)
            =~= values.subrange(width * k, width * k + width));
    }
    assert(whole =~= first.insert(n - 1, (targets[n - 1], window(values, width * (n - 1), width))));
}

/// The edges of a window of a run, `k` edges from edge `a`, are the run's from `a` to `a + k`.
pub(crate) proof fn lemma_pairs_window(targets: Seq<u32>, values: Seq<u8>, width: int, n: int, a: int, k: int)
    requires
        0 <= a,
        0 <= k,
        a + k <= n,
        width >= 0,
        targets.len() == n,
        values.len() == width * n,
    ensures
        pairs(targets.subrange(a, a + k), window(values, width * a, width * k), width)
            == pairs(targets, values, width).subrange(a, a + k),
{
    let whole = pairs(targets, values, width);
    assert(width * a + width * k <= width * n && 0 <= width * a && 0 <= width * k) by (nonlinear_arith)
        requires a + k <= n, width >= 0, a >= 0, k >= 0;
    let (ts, vs) = (targets.subrange(a, a + k), window(values, width * a, width * k));
    assert(vs == values.subrange(width * a, width * a + width * k));
    let part = pairs(ts, vs, width);
    assert forall|j: int| 0 <= j < k implies #[trigger] part[j] == whole[a + j] by {
        assert(width * j + width <= width * k && width * (a + j) == width * a + width * j && 0 <= width * j) by (nonlinear_arith)
            requires j < k, width >= 0, j >= 0;
        assert(vs.subrange(width * j, width * j + width) =~= values.subrange(width * (a + j), width * (a + j) + width));
    }
    assert(part =~= whole.subrange(a, a + k));
}

/// One edge's target and value are a run of just that edge.
pub(crate) proof fn lemma_one_pair(target: u32, value: Seq<u8>, width: int)
    requires
        value.len() == width,
    ensures
        pairs(seq![target], value, width) == seq![(target, value)],
        pairs(seq![target], value, width).to_multiset() == vstd::multiset::Multiset::singleton((target, value)),
        sorted(pairs(seq![target], value, width)),
{
    assert(value.subrange(0, width) =~= value);
    assert(pairs(seq![target], value, width) =~= seq![(target, value)]);
    assert(seq![(target, value)].to_multiset() =~= vstd::multiset::Multiset::singleton((target, value))) by {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(seq![(target, value)].drop_last() =~= Seq::<(u32, Seq<u8>)>::empty());
    }
}

impl Want<'_> {
    /// Edge `e` is one the search for `target` finds.
    pub(crate) open spec fn admits(self, e: (u32, Seq<u8>), target: u32) -> bool {
        &&& e.0 == target
        &&& self.accepts(e.1)
    }

    /// An edge to the target carrying `value` is one the search finds.
    pub(crate) open spec fn accepts(self, value: Seq<u8>) -> bool {
        match self {
            Want::Target => true,
            Want::Edge(v) => value == v@,
            Want::Among(bag) => bag.rest().count(value) > 0,
        }
    }

    /// How many bytes a value sought has.
    pub(crate) open spec fn width_of(self) -> int {
        match self {
            Want::Target => 0,
            Want::Edge(v) => v@.len() as int,
            Want::Among(bag) => bag.width_of(),
        }
    }

    /// The values sought, if any, are `width` bytes.
    pub(crate) open spec fn wide(self, width: int) -> bool {
        &&& !(self is Target) ==> self.width_of() == width
        &&& self matches Want::Among(bag) ==> bag.wf()
    }
}

impl Head {
    /// The head holds its edges itself.
    pub(crate) closed spec fn is_inline(self) -> bool {
        self.tier is Inline
    }

    /// Whether the head holds its edges itself, said of its tier.
    pub(in crate::bucket) proof fn lemma_tier_inline(self)
        ensures
            self.is_inline() == (self.tier is Inline),
    {
    }

    /// An inline head fits a slot of the fewest bytes a slot has.
    pub(crate) proof fn lemma_inline_least(self)
        requires
            self.is_inline(),
        ensures
            self.least() == 3,
    {
        head::lemma_least(self);
    }

    /// The head holds `k` edges itself.
    pub(crate) closed spec fn holds_inline(self, k: int) -> bool {
        self.tier matches Tier::Inline { count, .. } && count == k
    }
}

/// The edges are in ascending order of their targets.
pub(crate) open spec fn sorted(edges: Seq<(u32, Seq<u8>)>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < edges.len() ==> #[trigger] edges[a].0 <= #[trigger] edges[b].0
}

impl Place {
    /// The room a head here has.
    pub(crate) open spec fn slot_of(self) -> Slot {
        match self {
            Place::Record { slot, .. } => slot,
            Place::Listed { .. } => Slot::Full,
            Place::Packed { size, .. } => Slot::Fit(size),
        }
    }
}

impl Bucket {
    /// The bucket of `head` at `place`.
    pub(crate) closed spec fn of(place: Place, head: Head) -> Self {
        Bucket { place, head }
    }

    /// A bucket made of a place and a head has them.
    pub(crate) proof fn lemma_of(place: Place, head: Head)
        ensures
            Self::of(place, head).place_of() == place,
            Self::of(place, head).head_of() == head,
    {
    }

    /// Where the head is.
    pub(crate) closed spec fn place_of(self) -> Place {
        self.place
    }

    /// The head.
    pub(crate) closed spec fn head_of(self) -> Head {
        self.head
    }

    /// A bucket whose place lacks the room for `more` edges inline, though it takes them, takes
    /// any head.
    pub(in crate::bucket) proof fn lemma_spilling(self, width: Width, more: (int, Ids))
        requires
            self.spacious(width, more),
            self.place_of().slot_of().wf(),
            more.0 > self.place_of().slot_of().room() / (self.head_of().ids_spec().or_spec(more.1).size() + width.size()) - self.head_of().count_spec(),
            self.head_of().tier is Inline,
        ensures
            11 <= self.place_of().slot_of().size(),
    {
        let (room, w) = (self.place_of().slot_of().room(), width.size() as int);
        let c = self.head_of().count_spec() as int;
        self.head.lemma_count_tier();
        self.head.lemma_takes_more(width, more, self.place_of().slot_of().size());
        let z = self.head_of().ids_spec().or_spec(more.1).size();
        assert((c + more.0) * (z + w) > room) by (nonlinear_arith)
            requires c + more.0 > room / (z + w), z >= 2, w >= 0, room >= 0;
    }

    /// The bucket's place takes its head with `more` edges of `width` (how many, and how wide their
    /// targets are) past those it holds: it is as large as any head's, or the head holds them inline.
    pub(crate) open spec fn spacious(self, width: Width, more: (int, Ids)) -> bool {
        ||| 11 <= self.place_of().slot_of().size()
        ||| self.head_of().takes_more(width, more, self.place_of().slot_of().size())
    }

    /// The edges an inline bucket holds, with values of `width`, in order.
    pub(crate) open spec fn edges_of(self, width: Width) -> Seq<(u32, Seq<u8>)> {
        self.head_of().held(self.place_of().slot_of(), width).edges(width.size() as int)
    }
}

/// Taking one of an element out of a multiset that has it leaves one fewer.
pub(crate) proof fn lemma_remove_len<V>(m: vstd::multiset::Multiset<V>, x: V)
    requires
        m.count(x) > 0,
    ensures
        m.remove(x).len() + 1 == m.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(m.remove(x) =~= m.sub(vstd::multiset::Multiset::singleton(x)));
    assert(vstd::multiset::Multiset::singleton(x).subset_of(m));
}

/// Inserting `edge` at `at`, after every edge not above it and before every one after,
/// keeps sorted edges sorted.
pub(crate) proof fn lemma_sorted_insert(edges: Seq<(u32, Seq<u8>)>, at: int, edge: (u32, Seq<u8>))
    requires
        sorted(edges),
        0 <= at <= edges.len(),
        forall|k: int| 0 <= k < at ==> #[trigger] edges[k].0 <= edge.0,
        at < edges.len() ==> edge.0 <= edges[at].0,
    ensures
        sorted(edges.insert(at, edge)),
{
    let r = edges.insert(at, edge);
    assert forall|a: int, b: int| 0 <= a <= b < r.len() implies #[trigger] r[a].0 <= #[trigger] r[b].0 by {
        if a < at && b > at {
            assert(edges[a].0 <= edges[b - 1].0);
        } else if a == at && b > at {
            assert(edges[at].0 <= edges[b - 1].0);
        } else if a > at {
            assert(edges[a - 1].0 <= edges[b - 1].0);
        } else if b < at {
            assert(edges[a].0 <= edges[b].0);
        }
    }
}

/// Whether a head can be written at `place` for node `node`: in the node's record, or in bytes the
/// graph owns.
pub(crate) open spec fn sits<M: Memory>(store: &Store<M>, node: int, place: Place) -> bool {
    match place {
        Place::Record { from, slot, at } => {
            &&& 0 <= node < store.nodes()
            &&& node <= u32::MAX
            &&& at == store.spec_record_at(node)
            &&& from + slot.size() <= NODE_RECORD
        },
        Place::Listed { at } => store.owns(at as int, FULL as int),
        Place::Packed { at, size, .. } => store.owns(at as int, size as int),
    }
}

/// The store `after` is `before` with `bytes` written at `place` of node `node`, and nothing else
/// changed.
pub(crate) open spec fn rewrote<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, place: Place, bytes: Seq<u8>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.spare() == before.spare()
    &&& after.nodes() == before.nodes()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& match place {
        Place::Record { from, .. } => {
            &&& after.owned() == before.owned()
            &&& after.record_bytes(node) == written(before.record_bytes(node), from as int, bytes)
            &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i)
                == before.record_bytes(i)
        },
        Place::Listed { at } | Place::Packed { at, .. } => {
            &&& after.owned() == placed_map(before.owned(), at as int, bytes)
            &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
        },
    }
}

/// `after` has the node records `before` had.
pub(crate) open spec fn records_kept<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.nodes() == before.nodes()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
}

/// Where a place outside a record starts, and its bytes.
pub(crate) open spec fn span_of(place: Place) -> (int, int) {
    match place {
        Place::Record { .. } => (0, 0),
        Place::Listed { at } => (at as int, FULL as int),
        Place::Packed { at, size, .. } => (at as int, size as int),
    }
}

/// Whether the graph's byte at `a` is one a head at `place` takes: a listed or packed head's.
pub(crate) open spec fn in_place(place: Place, a: int) -> bool {
    match place {
        Place::Record { .. } => false,
        Place::Listed { at } => at <= a < at + FULL,
        Place::Packed { at, size, .. } => at <= a < at + size,
    }
}

/// `after` has the graph's bytes `before` had, as they were, but at addresses `region` holds and
/// those `skip` says; any it has that `before` did not are in `region`.
pub(crate) open spec fn kept_but<M: Memory>(after: &Store<M>, before: &Store<M>, region: Set<nat>, skip: Place) -> bool {
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !region.contains(a) && !in_place(skip, a as int)
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) ==> region.contains(a)
}

/// The store `after` is `before` with bucket `b`'s head written at its place for node `node`, and
/// the graph's bytes changed only at addresses `region` holds.
pub(crate) open spec fn changed<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, region: Set<nat>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& kept_but(after, before, region, b.place_of())
    &&& match b.place_of() {
        Place::Record { from, slot, .. } => {
            &&& after.record_bytes(node).len() == before.record_bytes(node).len()
            &&& forall|k: int| 0 <= k < before.record_bytes(node).len() && !(from <= k < from + slot.size())
                ==> #[trigger] after.record_bytes(node)[k] == before.record_bytes(node)[k]
            &&& from + slot.size() <= after.record_bytes(node).len()
            &&& b.head_of().written(slot, after.record_bytes(node).subrange(from as int, from + slot.size()))
        },
        Place::Listed { at } => {
            &&& after.record_bytes(node) == before.record_bytes(node)
            &&& after.owns(at as int, FULL as int)
            &&& b.head_of().written(Slot::Full, bytes_of(after.owned(), at as nat, FULL as nat))
        },
        Place::Packed { at, size, .. } => {
            &&& after.record_bytes(node) == before.record_bytes(node)
            &&& after.owns(at as int, size as int)
            &&& b.head_of().written(Slot::Fit(size), bytes_of(after.owned(), at as nat, size as nat))
        },
    }
}

/// Saving a head leaves the graph's bytes as they were away from its place.
pub(crate) proof fn lemma_saved_apart<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, region: Set<nat>)
    requires
        saved(after, before, node, b),
        forall|x: nat| #[trigger] region.contains(x) ==> !in_place(b.place_of(), x as int),
    ensures
        after.owned().dom() == before.owned().dom(),
        forall|x: nat| #[trigger] region.contains(x) && before.owned().contains_key(x) ==> after.owned()[x] == before.owned()[x],
        after.wf(),
        after.id() == before.id(),
        after.spare() == before.spare(),
        after.nodes() == before.nodes(),
{
    let bytes = choose|bytes: Seq<u8>| {
        &&& bytes.len() == b.place_of().slot_of().size()
        &&& b.head_of().written(b.place_of().slot_of(), bytes)
        &&& #[trigger] rewrote(after, before, node, b.place_of(), bytes)
    };
    assert(after.owned().dom() =~= before.owned().dom());
}

/// A head saved to a store that changed only in `region` since `before` leaves the store changed
/// only there and at the head's place.
pub(crate) proof fn lemma_changed<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, node: int, b: Bucket, region: Set<nat>)
    requires
        sits(mid, node, b.place_of()),
        b.place_of() matches Place::Record { .. } ==> mid.record_bytes(node).len() == NODE_RECORD,
        saved(after, mid, node, b),
        mid.id() == before.id(),
        mid.nodes() == before.nodes(),
        forall|i: int| #[trigger] mid.spec_record_at(i) == before.spec_record_at(i),
        forall|i: int| #[trigger] mid.record_bytes(i) == before.record_bytes(i),
        kept_but(mid, before, region, b.place_of()),
    ensures
        changed(after, before, node, b, region),
{
    let bytes = choose|bytes: Seq<u8>| {
        &&& bytes.len() == b.place_of().slot_of().size()
        &&& b.head_of().written(b.place_of().slot_of(), bytes)
        &&& #[trigger] rewrote(after, mid, node, b.place_of(), bytes)
    };
    match b.place_of() {
        Place::Record { from, slot, .. } => {
            let rb = mid.record_bytes(node);
            lemma_written_inside(rb, from as int, bytes);
            assert forall|k: int| 0 <= k < rb.len() && !(from <= k < from + slot.size())
                implies #[trigger] after.record_bytes(node)[k] == rb[k] by {
                lemma_written_outside(rb, from as int, bytes, k, 1);
                assert(after.record_bytes(node)[k] == after.record_bytes(node).subrange(k, k + 1)[0]);
            }
        },
        Place::Listed { at } => {
            lemma_inside(mid.owned(), at as int, bytes, 0, FULL as int);
            assert(bytes.subrange(0, FULL as int) =~= bytes);
        },
        Place::Packed { at, size, .. } => {
            lemma_inside(mid.owned(), at as int, bytes, 0, size as int);
            assert(bytes.subrange(0, size as int) =~= bytes);
        },
    }
}

/// The store `after` is `before` with bucket `b`'s head written at its place for node `node`, and
/// nothing else changed.
pub(crate) open spec fn saved<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket) -> bool {
    exists|bytes: Seq<u8>| {
        &&& bytes.len() == b.place_of().slot_of().size()
        &&& b.head_of().written(b.place_of().slot_of(), bytes)
        &&& #[trigger] rewrote(after, before, node, b.place_of(), bytes)
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// The head stored at `place`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.place_of() == place,
            r.head_of() == head,
    ))]
    pub(crate) const fn new(place: Place, head: Head) -> Self {
        Self { place, head }
    }

    /// The bucket's key.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.head_of().spec_key(),
    ))]
    pub(crate) const fn key(&self) -> Key {
        self.head.key()
    }

    /// The room the head has.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.place_of().slot_of(),
    ))]
    const fn slot(&self) -> Slot {
        self.place.slot()
    }

    /// The head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.head_of(),
    ))]
    pub(crate) const fn head(&self) -> Head {
        self.head
    }

    /// Whether the head is laid out for its place with values of `width`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
        ensures
            r == self.head_of().laid(self.place_of().slot_of(), width),
    ))]
    pub(crate) fn laid(&self, width: Width) -> bool {
        self.head.laid_in(self.slot(), width)
    }

    /// Whether the head fits a compact slot with values of `width`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
        ensures
            r == self.head_of().laid(Slot::Compact, width),
            self.head_of().least() <= Slot::Compact.size(),
    ))]
    pub(crate) fn compacts(&self, width: Width) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            head::lemma_least(self.head);
        }
        self.head.compacts(width)
    }

    /// The head laid out for `slot` (its values, if inline, moved to that slot's room).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            self.head_of().laid(slot, width),
            slot.wf(),
            self.head_of().least() <= slot.size(),
        ensures
            r.spec_key() == self.head_of().spec_key(),
            r.fits(slot),
            r.laid(slot, width),
            r.held(slot, width) == self.head_of().held(self.place_of().slot_of(), width),
    ))]
    pub(crate) fn moved_to(&self, slot: Slot, width: Width) -> Head {
        self.head.moved(self.slot(), slot, width)
    }

    /// Where the head is, its size and its index, when it is in a packed list.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some((at, size, index)) ==> self.place_of() == (Place::Packed { at, size, index }),
            self.place_of() is Packed ==> r is Some,
    ))]
    pub(crate) const fn place_of_packed(&self) -> Option<(u64, u8, u8)> {
        match self.place {
            Place::Packed { at, size, index } => Some((at, size, index)),
            Place::Record { .. } | Place::Listed { .. } => None,
        }
    }

    /// Where a read of the edges outside the head starts: an array's targets or a hub's top.
    #[inline]
    pub(crate) const fn edges_at(&self) -> Option<u64> {
        match self.head.tier {
            Tier::Array { at, .. } => Some(at),
            Tier::Hub { directory, .. } => Some(directory),
            Tier::Inline { .. } => None,
        }
    }

    /// The bytes a packed entry needs for the bucket to take `more` edges, when its place has
    /// too few: an inline head in a packed list grows before it spills.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
        ensures
            r is None && self.place_of() is Packed ==> self.spacious(width, (more.0 as int, more.1)),
            r matches Some(s) ==> {
                &&& self.place_of() is Packed
                &&& s as int > self.place_of().slot_of().size()
                &&& 3 <= s <= 23
                &&& s >= self.head_of().least()
                &&& s < 11 ==> self.head_of().takes_more(width, (more.0 as int, more.1), s as int)
                &&& self.head_of().laid(Slot::Full, width) ==> self.head_of().laid(Slot::Fit(s), width)
                &&& self.head_of().fits(self.place_of().slot_of()) ==> self.head_of().is_inline()
            },
    ))]
    pub(crate) fn wants(&self, width: Width, more: (u8, Ids)) -> Option<u8> {
        let Place::Packed { size, .. } = self.place else {
            return None;
        };
        let fit = self.head.fit(width, more);
        #[cfg(verus_keep_ghost)]
        proof! {
            if fit < 11 && fit <= size {
                self.head.lemma_takes_more_in(width, (more.0 as int, more.1), fit as int, size as int);
            }
            lemma_fitted(self.head, self.place.slot_of());
            head::lemma_least(self.head);
        }
        if fit > size { Some(fit) } else { None }
    }

    /// The bytes to give the entry of an inline bucket in a packed list that lacks the room for
    /// an edge more: room for one more past that while the head holds them inline, so that half
    /// as many entries move.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
        ensures
            r is None && self.place_of() is Packed ==> self.spacious(width, (1, Ids::holding_spec(target))),
            r matches Some(s) ==> {
                &&& self.place_of() is Packed
                &&& 3 <= s <= 23
                &&& s < 11 ==> self.head_of().takes_more(width, (1, Ids::holding_spec(target)), s as int)
                &&& self.head_of().laid(Slot::Full, width) ==> self.head_of().laid(Slot::Fit(s), width)
                &&& self.head_of().fits(self.place_of().slot_of()) ==> self.head_of().is_inline()
            },
    ))]
    #[inline]
    pub(crate) fn widening(&self, width: Width, target: u32) -> Option<u8> {
        let coming = match self.head.tier {
            Tier::Inline { ids, .. } => ids.or(Ids::holding(target)),
            Tier::Array { .. } | Tier::Hub { .. } => Ids::Long,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_count_tier();
            self.head.lemma_takes_coming(width, Ids::holding_spec(target), coming);
        }
        let size = self.wants(width, (1, coming))?;
        let most = u64::from(Slot::Full.cap(coming, width.len()));
        if u64::from(self.count()) + 2 <= most {
            let roomier = self.head.fit(width, (2, coming));
            #[cfg(verus_keep_ghost)]
            proof! {
                if roomier < 11 {
                    self.head.lemma_takes_fewer(width, (2, coming), (1, coming), roomier as int);
                }
            }
            Some(roomier)
        } else {
            Some(size)
        }
    }

    /// The bytes to give the entry of an inline bucket in a packed list that removals left with
    /// room for two edges more or more: room for one more, as a list laid anew gives it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
        ensures
            r matches Some(s) ==> {
                &&& self.place_of() is Packed
                &&& self.head_of().is_inline()
                &&& 3 <= s <= 23
                &&& s < 11 ==> self.head_of().takes_more(width, (1, self.head_of().ids_spec()), s as int)
                &&& self.head_of().laid(Slot::Full, width) ==> self.head_of().laid(Slot::Fit(s), width)
            },
    ))]
    pub(crate) fn refitting(&self, width: Width) -> Option<u8> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_count_tier();
        }
        let Tier::Inline { ids, .. } = self.head.tier else {
            return None;
        };
        let Place::Packed { size, .. } = self.place else {
            return None;
        };
        let fit = self.head.fit(width, (1, ids));
        if fit < size { Some(fit) } else { None }
    }

    /// Inserts `target` and `value` in order into the head of an inline bucket holding `k`
    /// edges with room for one more, leaving it unsaved.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(width): Ghost<Width>, Ghost(k): Ghost<int>
        requires
            width.size() <= MAX_WIDTH,
            value@.len() == width.size(),
            old(self).head_of().fits(old(self).place_of().slot_of()),
            old(self).head_of().holds_inline(k),
            old(self).head_of().takes_more(width, (1, Ids::holding_spec(target)), old(self).place_of().slot_of().size()),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().laid(final(self).place_of().slot_of(), width),
            final(self).head_of().holds_inline(k + 1),
            final(self).head_of().is_inline(),
            final(self).edges_of(width).to_multiset() == old(self).edges_of(width).to_multiset().insert((target, value@)),
            sorted(old(self).edges_of(width)) ==> sorted(final(self).edges_of(width)),
            forall|more: int, ids: Ids, size: int| ids.holds(target) && old(self).head_of().takes_more(width, (more + 1, ids), size)
                ==> #[trigger] final(self).head_of().takes_more(width, (more, ids), size),
    ))]
    #[inline]
    pub(crate) fn add_inline(&mut self, target: u32, value: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width));
        self.put_inline(target, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_took_one(old(self).head, width, target);
        }
    }

    /// Writes the head into `out` for its place's slot, returning its length.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.head_of().fits(self.place_of().slot_of()),
        ensures
            r as int == self.place_of().slot_of().size(),
            self.head_of().written(self.place_of().slot_of(), final(out)@),
    ))]
    pub(crate) fn encode(&self, out: &mut [u8; FULL]) -> usize {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_fitted(self.head, self.place.slot_of());
        }
        self.head.encode(self.slot(), out)
    }

    /// Writes the head back.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            sits(old(store), node, self.place_of()),
            self.head_of().fits(self.place_of().slot_of()),
        ensures
            saved(final(store), old(store), node, *self),
    ))]
    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "inlined, the head's bytes go from registers to the store without a round trip through memory (measured on adds)"
    )]
    fn save<M: Memory>(&self, store: &mut Store<M>) {
        let mut buf = [0; FULL];
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_fitted(self.head, self.place.slot_of());
        }
        let len = self.head.encode(self.slot(), &mut buf);
        let bytes = le::slice(&buf, 0, len);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            assert(bytes@.subrange(0, slot.size()) =~= buf@.subrange(0, slot.size()));
            self.head.lemma_prefix(slot, buf@, bytes@);
        }
        match self.place {
            Place::Record { from, at, .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node as u64));
                store.write_record(at, usize::from(from), bytes);
            }
            Place::Listed { at } | Place::Packed { at, .. } => store.write(at, bytes),
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rewrote(store, old(store), node, self.place, bytes@));
        }
    }

    /// Writes back the count of an array, all that changed of its head since the store held it as
    /// `was`'s: two bytes, where [`Self::save`] spells the whole head.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(was): Ghost<Bucket>
        requires
            old(store).wf(),
            sits(old(store), node, self.place_of()),
            self.place_of() matches Place::Record { .. } ==> old(store).record_bytes(node).len() == NODE_RECORD,
            self.head_of().fits(self.place_of().slot_of()),
            stored(old(store), node, was),
            was.place_of() == self.place_of(),
            self.head_of().recounts(was.head_of()),
        ensures
            saved(final(store), old(store), node, *self),
    ))]
    #[inline]
    fn save_count<M: Memory>(&self, store: &mut Store<M>) {
        let Tier::Array { count, .. } = self.head.tier else {
            return;
        };
        let mut bytes = [0; 2];
        le::put_u16(&mut bytes, 0, count);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost data = u16_bytes(count);
            assert(bytes@ =~= data);
            let ghost slot = self.place.slot_of();
            let ghost size = slot.size();
            lemma_fitted(self.head, slot);
            head::lemma_least(self.head);
            let ghost held = match self.place {
                Place::Record { from, .. } => store.record_bytes(node).subrange(from as int, from + size),
                Place::Listed { at } | Place::Packed { at, .. } => bytes_of(store.owned(), at as nat, size as nat),
            };
            let ghost now = written(held, NAME as int, data);
            self.head.lemma_recounted(was.head, slot, held, now);
        }
        match self.place {
            Place::Record { from, at, .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node as u64));
                store.write_record(at, usize::from(from) + NAME, &bytes);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(store.record_bytes(node) =~= written(old(store).record_bytes(node), from as int, now));
                }
            }
            Place::Listed { at } | Place::Packed { at, .. } => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    store.lemma_bounded(at as int, size);
                }
                store.write(at + head::NAME_LEN, &bytes);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(store.owned() =~= placed_map(old(store).owned(), at as int, now));
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rewrote(store, old(store), node, self.place, now));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// The offset of the node's record, when the bucket is the only one in it and holds one
    /// edge, in its head: without that edge the record is empty.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(at) ==> self.place_of() == (Place::Record { from: 1, slot: Slot::Full, at })
                && self.head_of().count_spec() == 1 && self.head_of().is_inline(),
    ))]
    #[inline]
    pub(crate) fn sole(&self) -> Option<u64> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_count_tier();
        }
        match (self.place, self.head.tier) {
            (
                Place::Record {
                    from: 1,
                    slot: Slot::Full,
                    at,
                },
                Tier::Inline { count: 1, .. },
            ) => Some(at),
            _ => None,
        }
    }

    /// How many edges the bucket holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.head_of().count_spec(),
    ))]
    pub(crate) fn count(&self) -> u32 {
        self.head.count()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Inserts an edge to `target` carrying `value` (of the bucket's label's width).
    ///
    /// The caller made sure the store can take [`PAGES_PER_EDGE`] pages, and that a hub's
    /// directory has room ([`Self::spare`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(store).spare() >= 6,
            old(scratch).ready(),
            value@.len() == width.size(),
            old(self).ok(old(store), node, width),
            old(self).stored_in(old(store), node),
            old(self).roomy_in(old(store)),
            old(self).spacious(width, (1, Ids::holding_spec(target))),
        ensures
            final(store).spare() + 6 >= old(store).spare(),
            final(store).id() == old(store).id(),
            final(scratch).ready(),
            final(self).took(final(store), old(store), node, *old(self), width, (target, value@)),
    ))]
    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "two callers, one per edge half and one for batches: inlined into both, adding edges one at a time stays as fast as with one caller (canbench)"
    )]
    pub(crate) fn insert<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        target: u32,
        value: &[u8],
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
            self.lemma_edited(store, store, node, *self, width);
        }
        match self.head.tier {
            Tier::Inline { .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                self.insert_inline(store, target, value);
            }
            Tier::Array { .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                self.insert_array(store, scratch, target, value);
            }
            Tier::Hub { .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node));
                self.insert_hub(store, scratch, target, value);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_fitted(self.head, self.place.slot_of());
                    head::lemma_least(self.head);
                    self.head.lemma_hub(self.place.slot_of());
                    let r = bucket_set(old(store), was) + bucket_set(store, *self);
                    assert(r == hub::hub_set(old(store), was.head_of()) + hub::hub_set(store, self.head_of()));
                    lemma_changed_sits(store, old(store), node, *self, r);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_took(store, old(store), node, was, width, (target, value@));
        }
    }

    /// How many edges more the bucket takes for certain, whatever their targets and whatever edges
    /// leave it in between; none exactly when an insert may lack the room it needs: a hub that can
    /// count no edge more, or whose top is full, so that it can split no root.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
        ensures
            (r > 0) == self.roomy_in(store),
    ))]
    pub(crate) fn spare<M: Memory>(&self, store: &Store<M>) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
        }
        match self.head.tier {
            Tier::Hub { .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(width.size() as int));
                self.hub_spare(store)
            }
            Tier::Inline { .. } | Tier::Array { .. } => Self::spare_new(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// How many edges a new bucket takes for certain, as [`Self::spare`] counts them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r > 0,
    ))]
    pub(crate) const fn spare_new() -> u32 {
        hub::spare_under(1)
    }

    /// Where an edge `want` admits to `target` is, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            want.wide(width.size() as int),
        ensures
            match r {
                Some(spot) => {
                    &&& self.spot_in(store, spot, width)
                    &&& want.admits(self.edge_in(store, spot, width), target)
                    &&& self.edges_in(store, width).contains(self.edge_in(store, spot, width))
                },
                None => forall|k: int| 0 <= k < self.edges_in(store, width).len()
                    ==> !want.admits(#[trigger] self.edges_in(store, width)[k], target),
            },
    ))]
    pub(crate) fn find<M: Memory>(
        &self,
        store: &Store<M>,
        target: u32,
        want: Want<'_>,
    ) -> Option<Spot> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
        }
        match self.head.tier {
            Tier::Inline { .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(width));
                let i = self.find_inline(target, want)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(self.edges_of(width)[i as int] == spot_of(store, *self, Spot::Index(i), width));
                }
                Some(Spot::Index(i))
            }
            Tier::Array { .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(width));
                let i = self.find_array(store, target, want)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    let edges = bucket_edges(store, *self, width);
                    assert(edges[i as int] == spot_of(store, *self, Spot::Index(i), width));
                }
                Some(Spot::Index(i))
            }
            Tier::Hub { .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(width.size() as int));
                self.find_hub(store, target, want)
            }
        }
    }

    /// Whether the bucket holds an edge to `target`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
        ensures
            r == exists|k: int| 0 <= k < self.edges_in(store, width).len()
                && #[trigger] self.edges_in(store, width)[k].0 == target,
    ))]
    pub(crate) fn contains<M: Memory>(&self, store: &Store<M>, target: u32) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let found = self.find(store, target, Want::Target);
        #[cfg(verus_keep_ghost)]
        proof! {
            let edges = self.edges_in(store, width);
            if let Some(spot) = found {
                let k = choose|k: int| 0 <= k < edges.len() && edges[k] == self.edge_in(store, spot, width);
                assert(edges[k].0 == target);
            } else {
                assert forall|k: int| 0 <= k < edges.len() implies #[trigger] edges[k].0 != target by {
                    assert(!Want::Target.admits(edges[k], target));
                }
            }
        }
        found.is_some()
    }

    /// Reads the value of the edge at `spot` into `out` (the label's width).
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            self.spot_in(store, spot, width),
            old(out)@.len() == width.size(),
        ensures
            final(out)@ == self.edge_in(store, spot, width).1,
    ))]
    #[inline]
    pub(crate) fn read<M: Memory>(&self, store: &Store<M>, spot: Spot, out: &mut [u8]) {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
            lemma_spot_listed(store, node, *self, spot, width);
        }
        if out.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spot_of(store, *self, spot, width).1 =~= out@);
            }
            return;
        }
        match (self.head.tier, spot) {
            (Tier::Inline { .. }, Spot::Index(i)) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_fitted(self.head, self.place.slot_of());
                    self.head.lemma_inline(self.place.slot_of(), width);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(width));
                self.value_inline(i, out);
            }
            (Tier::Array { .. }, Spot::Index(i)) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(width));
                self.value_array(store, i, out);
            }
            (_, Spot::Leaf { .. }) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(self.head), Ghost(width.size() as int));
                hub::read_spot(store, spot, out);
            }
            (Tier::Hub { .. }, Spot::Index(_)) => {}
        }
    }

    /// Where an edge `sought.1` admits to `sought.0` is, trying `hint` first: after removing the edge
    /// at a spot, the one before it is often the next to the same target.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            hint matches Some(s) ==> self.spot_in(store, s, width),
            sought.1.wide(width.size() as int),
        ensures
            match r {
                Some(spot) => {
                    &&& self.spot_in(store, spot, width)
                    &&& sought.1.admits(self.edge_in(store, spot, width), sought.0)
                    &&& self.edges_in(store, width).contains(self.edge_in(store, spot, width))
                },
                None => forall|k: int| 0 <= k < self.edges_in(store, width).len()
                    ==> !sought.1.admits(#[trigger] self.edges_in(store, width)[k], sought.0),
            },
    ))]
    #[inline]
    pub(crate) fn find_from<M: Memory>(
        &self,
        store: &Store<M>,
        hint: Option<Spot>,
        sought: (u32, Want<'_>),
    ) -> Option<Spot> {
        let target = sought.0;
        let want = sought.1;
        if let Some(spot) = hint {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            let held = self.holds_at(store, spot, target, want);
            if held {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_spot(store, node, spot, width);
                }
                return Some(spot);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        self.find(store, target, want)
    }

    /// Where an edge `want` admits to `target` is, looking from `from` back while the edges are to
    /// `target`. None found says nothing of the others.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            self.spot_in(store, from, width),
            want.wide(width.size() as int),
        ensures
            r matches Some(spot) ==> {
                &&& self.spot_in(store, spot, width)
                &&& want.admits(self.edge_in(store, spot, width), target)
                &&& self.edges_in(store, width).contains(self.edge_in(store, spot, width))
            },
    ))]
    pub(crate) fn find_back<M: Memory>(
        &self,
        store: &Store<M>,
        from: Spot,
        target: u32,
        want: Want<'_>,
    ) -> Option<Spot> {
        let mut spot = from;
        // Bound: constant: an array's edges and a leaf's are counted by a u16.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf(),
                self.ok(store, node, width),
                self.spot_in(store, spot, width),
                want.wide(width.size() as int),
            decreases spot.at(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            let here = self.target_at(store, spot);
            if here != target {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            let taken = self.takes_at(store, spot, want);
            if taken {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_spot(store, node, spot, width);
                }
                return Some(spot);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_spot_earlier(store, spot, width);
            }
            spot = spot.earlier()?;
        }
    }

    /// Where an edge `want` admits to `target` is, if there is one, and how many of a hub's leaves
    /// before the last that `target` may lie in: tried first from `past` before it, which is as
    /// far as an earlier search came.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            want.wide(width.size() as int),
        ensures
            match r {
                Some(at) => {
                    &&& self.spot_in(store, at.0, width)
                    &&& want.admits(self.edge_in(store, at.0, width), target)
                    &&& self.edges_in(store, width).contains(self.edge_in(store, at.0, width))
                },
                None => forall|k: int| 0 <= k < self.edges_in(store, width).len()
                    ==> !want.admits(#[trigger] self.edges_in(store, width)[k], target),
            },
    ))]
    pub(crate) fn find_past<M: Memory>(
        &self,
        store: &Store<M>,
        target: u32,
        want: Want<'_>,
        past: u32,
    ) -> Option<(Spot, u32)> {
        if let Tier::Hub { .. } = self.head.tier {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_model(store, node, width);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(width.size() as int));
            let found = self.find_hub_past(store, target, want, past);
            if found.is_some() {
                return found;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let spot = self.find(store, target, want)?;
        Some((spot, 0))
    }

    /// Whether `want` admits the edge at `spot` to `target`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            self.spot_in(store, spot, width),
            want.wide(width.size() as int),
        ensures
            r == want.admits(self.edge_in(store, spot, width), target),
    ))]
    #[inline]
    fn holds_at<M: Memory>(
        &self,
        store: &Store<M>,
        spot: Spot,
        target: u32,
        want: Want<'_>,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let here = self.target_at(store, spot);
        if here != target {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        self.takes_at(store, spot, want)
    }

    /// Whether `want` admits the edge at `spot` to its target.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            self.spot_in(store, spot, width),
            want.wide(width.size() as int),
        ensures
            r == want.accepts(self.edge_in(store, spot, width).1),
    ))]
    #[inline]
    fn takes_at<M: Memory>(&self, store: &Store<M>, spot: Spot, want: Want<'_>) -> bool {
        if let Want::Target = want {
            return true;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
            assert(width.size() <= MAX_WIDTH);
        }
        let mut room = [0; MAX_LEN];
        let Some(got) = room.get_mut(..want.width()) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        self.read(store, spot, got);
        want.takes(got)
    }

    /// The target of the edge at `spot`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            self.spot_in(store, spot, width),
        ensures
            r == self.edge_in(store, spot, width).0,
    ))]
    #[inline]
    pub(crate) fn target_at<M: Memory>(&self, store: &Store<M>, spot: Spot) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
        }
        match (self.head.tier, spot) {
            (Tier::Inline { .. }, Spot::Index(i)) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(width));
                self.target_inline(i)
            }
            (Tier::Array { .. }, Spot::Index(i)) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(width.size() as int));
                self.target_array(store, i)
            }
            (_, Spot::Leaf { .. }) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(self.head), Ghost(width.size() as int));
                hub::target_at_spot(store, spot)
            }
            (Tier::Hub { .. }, Spot::Index(_)) => 0,
        }
    }

    /// Reads the value of an edge to `target` into `out` (the label's width), if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
            old(out)@.len() == width.size(),
        ensures
            r == exists|k: int| 0 <= k < self.edges_in(store, width).len()
                && #[trigger] self.edges_in(store, width)[k].0 == target,
            r ==> exists|e: (u32, Seq<u8>)| #[trigger] self.edges_in(store, width).contains(e) && e.0 == target
                && e.1 == final(out)@,
            !r ==> final(out)@ == old(out)@,
    ))]
    pub(crate) fn value<M: Memory>(&self, store: &Store<M>, target: u32, out: &mut [u8]) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let found = self.find(store, target, Want::Target);
        #[cfg(verus_keep_ghost)]
        proof! {
            let edges = self.edges_in(store, width);
            if found.is_none() {
                assert forall|k: int| 0 <= k < edges.len() implies #[trigger] edges[k].0 != target by {
                    assert(!Want::Target.admits(edges[k], target));
                }
            }
        }
        let Some(spot) = found else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        self.read(store, spot, out);
        #[cfg(verus_keep_ghost)]
        proof! {
            let edges = self.edges_in(store, width);
            let e = self.edge_in(store, spot, width);
            let k = choose|k: int| 0 <= k < edges.len() && edges[k] == e;
            assert(edges[k].0 == target);
        }
        true
    }

    /// Removes the edge at `spot`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            old(self).ok(old(store), node, width),
            old(self).stored_in(old(store), node),
            old(self).spot_in(old(store), spot, width),
        ensures
            final(store).spare() == old(store).spare(),
            final(store).id() == old(store).id(),
            final(scratch).ready(),
            final(self).edited_from(final(store), old(store), node, *old(self), width),
            final(self).edges_in(final(store), width).to_multiset()
                == old(self).edges_in(old(store), width).to_multiset().remove(old(self).edge_in(old(store), spot, width)),
            final(self).edges_in(final(store), width).len() + 1 == old(self).edges_in(old(store), width).len(),
            spot.earlier_of() matches Some(s) ==> final(self).spot_in(final(store), s, width),
            final(self).lists(final(store), spot),
    ))]
    pub(crate) fn remove<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        spot: Spot,
        width: Width,
    ) {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
            self.lemma_edited(store, store, node, *self, width);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost edges = bucket_edges(old(store), was, width);
            let ghost region = bucket_set(old(store), was);
        }
        match (self.head.tier, spot) {
            (Tier::Inline { .. }, Spot::Index(i)) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_fitted(self.head, self.place.slot_of());
                    self.head.lemma_inline(self.place.slot_of(), width);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node));
                self.remove_inline(store, i, width);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_fitted(self.head, self.place.slot_of());
                    self.head.lemma_inline(self.place.slot_of(), width);
                    lemma_sorted_remove(edges, i as int);
                    lemma_saved_apart(store, old(store), node, *self, Set::empty());
                    lemma_saved_in(store, old(store), node, *self, region);
                }
            }
            (Tier::Array { .. }, Spot::Index(i)) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node));
                self.remove_array(store, scratch, i, width);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_fitted(self.head, self.place.slot_of());
                    head::lemma_least(self.head);
                    self.head.lemma_array(self.place.slot_of(), width);
                    lemma_changed_sits(store, old(store), node, *self, region);
                }
            }
            (Tier::Hub { .. }, _) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node));
                self.remove_hub(store, scratch, spot, width);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_fitted(self.head, self.place.slot_of());
                    head::lemma_least(self.head);
                    self.head.lemma_hub(self.place.slot_of());
                    lemma_changed_sits(store, old(store), node, *self, region);
                }
            }
            (Tier::Inline { .. } | Tier::Array { .. }, Spot::Leaf { .. }) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            self.lemma_model(store, node, width);
            self.lemma_edited(store, old(store), node, was, width);
            lemma_spot_listed(old(store), node, was, spot, width);
            lemma_remove_len(edges.to_multiset(), spot_of(old(store), was, spot, width));
            self.lemma_lists(store, spot);
        }
    }

    /// Writes `value` to the edge at `spot`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(self).ok(old(store), node, width),
            old(self).stored_in(old(store), node),
            old(self).spot_in(old(store), spot, width),
            value@.len() == width.size(),
        ensures
            final(store).spare() == old(store).spare(),
            final(store).id() == old(store).id(),
            final(self).edited_from(final(store), old(store), node, *old(self), width),
            ({
                let e = old(self).edge_in(old(store), spot, width);
                final(self).edges_in(final(store), width).to_multiset()
                    == old(self).edges_in(old(store), width).to_multiset().remove(e).insert((e.0, value@))
            }),
    ))]
    pub(crate) fn set<M: Memory>(&mut self, store: &mut Store<M>, spot: Spot, value: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
            self.lemma_edited(store, store, node, *self, width);
            lemma_spot_listed(store, node, *self, spot, width);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost edges = bucket_edges(old(store), was, width);
            let ghost e = spot_of(old(store), was, spot, width);
            let ghost region = bucket_set(old(store), was);
        }
        if value.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(e == (e.0, value@));
                let m = edges.to_multiset();
                assert(m.count(e) > 0);
                assert(m.remove(e).insert(e) =~= m);
                lemma_kept_changed(store, store, node, *self, region);
            }
            return;
        }
        match (self.head.tier, spot) {
            (Tier::Inline { .. }, Spot::Index(i)) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_fitted(self.head, self.place.slot_of());
                    self.head.lemma_inline(self.place.slot_of(), width);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                self.set_inline(store, i, value);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_fitted(self.head, self.place.slot_of());
                    self.head.lemma_inline(self.place.slot_of(), width);
                    let after = edges.update(i as int, (e.0, value@));
                    assert forall|a: int, b: int| 0 <= a <= b < after.len() implies #[trigger] after[a].0 <= #[trigger] after[b].0 by {
                        assert(after[a].0 == edges[a].0 && after[b].0 == edges[b].0);
                    }
                    lemma_saved_apart(store, old(store), node, *self, Set::empty());
                    lemma_saved_in(store, old(store), node, *self, region);
                }
            }
            (Tier::Array { .. }, Spot::Index(i)) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(width));
                self.set_array(store, i, value);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_kept_changed(store, old(store), node, *self, region);
                    lemma_changed_sits(store, old(store), node, *self, region);
                }
            }
            (_, Spot::Leaf { .. }) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(self.head), Ghost(width.size() as int));
                hub::write_spot(store, spot, value);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_kept_changed(store, old(store), node, *self, region);
                    lemma_changed_sits(store, old(store), node, *self, region);
                }
            }
            (Tier::Hub { .. }, Spot::Index(_)) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            broadcast use vstd::multiset::group_multiset_axioms;
            self.lemma_model(store, node, width);
            self.lemma_edited(store, old(store), node, was, width);
            let m = edges.to_multiset();
            assert(m.count(e) > 0);
            assert(m.insert((e.0, value@)).remove(e) =~= m.remove(e).insert((e.0, value@)));
        }
    }
}

/// A count or index as a buffer index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == i,
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `usize::try_from(u32)`; usize has at least 32 bits"
)]
const fn index(i: u32) -> usize {
    i as usize
}

/// Moves `len` bytes at `from` to `to` (they may overlap), where they lie or, in a memory that does
/// not do that, through `buffer`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(from as int, len as int),
        old(store).owns(to as int, len as int),
        len <= old(buffer)@.len(),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned() == placed_map(
            old(store).owned(),
            to as int,
            bytes_of(old(store).owned(), from as nat, len as nat),
        ),
        final(buffer)@.len() == old(buffer)@.len(),
        records_kept(final(store), old(store)),
))]
fn shift<M: Memory>(store: &mut Store<M>, buffer: &mut [u8], from: u64, to: u64, len: usize) {
    if len == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(store.owned() =~= placed_map(store.owned(), to as int, bytes_of(store.owned(), from as nat, 0)));
        }
        return;
    }
    if store.copy_within(from, to, len) {
        return;
    }
    if let Some(bytes) = buffer.get_mut(..len) {
        store.read(from, bytes);
        store.write(to, bytes);
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The page holding offset `at`, as a head records it: `u32::MAX` past the pages a `u32` names.
pub(crate) open spec fn page_spec(at: u64) -> u32 {
    if at / PAGE <= u32::MAX as u64 { (at / PAGE) as u32 } else { u32::MAX }
}

} // verus!

/// The page holding `PAGE`-aligned offset `at`, as a head records it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == page_spec(at),
))]
#[expect(
    clippy::manual_unwrap_or,
    reason = "Verus has no specification of `Result::unwrap_or`"
)]
fn page_of(at: u64) -> u32 {
    match u32::try_from(at / PAGE) {
        Ok(page) => page,
        Err(_) => u32::MAX,
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn tail_room_is_the_longest_tail() {
        assert_eq!(super::TAIL_ROOM, usize::try_from(super::MAX_TAIL).unwrap());
    }
}
