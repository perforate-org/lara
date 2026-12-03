//! The page index of a paged bucket.
//!
//! Data pages hold 1024 slots each; position `p` is slot `p % 1024` of data page `p / 1024`.
//! The index lists data pages in order. Each entry is 8 bytes: a page id, a count and a slot.
//! - At the bottom level, the count is the data page's tombstones, so a scan skips dead pages
//!   without reading them, and the slot is the page's first hole, so an insert that reuses holes
//!   finds one without reading the page.
//! - Above it, the count is how many of the node's children hold a hole an insert can fill, so a
//!   search for one goes straight to it.
//!
//! The index is a tree of fixed fanout [`FANOUT`] (512 entries fill a page). Its depth follows
//! from the number of data pages and is never stored. The top level is an extent sized to its
//! entries; every lower node is a whole page. Growth is bounded: the top grows by copying at most
//! one page of entries, and a full one-page top becomes a child of a new top without copying.
//!
//! # Entry
//!
//! The top level is an extent of entries; each lower node is a page of 512.
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Page id; u32::MAX if hollow     ↕ 4 bytes       (the child node above the bottom)
//! ----------------------------------------
//! Tombstones                      ↕ 2 bytes       (children with a fillable hole above)
//! ----------------------------------------
//! First hole slot; 1024 for none  ↕ 2 bytes
//! ----------------------------------------
//! ```

use crate::bucket::descriptor::{PAGE_SLOTS, Paged};
use crate::input::Order;
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, Extent, PageId, PageStore, Pages};
use crate::store::txn::SpanTxn;
use crate::store::units::ByteOffset;
use alloc::vec::Vec;
use core::ops::{ControlFlow, Range};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod growth;
mod holes;
#[cfg(verus_keep_ghost)]
mod model;
mod shape;
mod window;

pub(crate) use growth::append_page;
use holes::fillable;
pub(crate) use holes::{first_hole_in, merged_holes};
pub(crate) use shape::data_pages;
use shape::{MAX_DEPTH, depth, entry_index, span};
use window::{node_entries, reach_entries, window};
#[cfg(verus_keep_ghost)]
use {
    crate::store::page_store::{
        apart, bytes, lemma_page_start_bound, lemma_served, lemma_write, window as bytes_window,
    },
    crate::store::page_store::{
        extent_start, lemma_held_page, lemma_held_whole, placed, whole_spec, within,
    },
    crate::store::txn::{held, sound, token},
    holes::{
        change, counted, filled_spec, flip_to, leaf_fillable, lemma_carry_step,
        lemma_count_says_fillable, lemma_unchanged_above, on_path, removed_spec,
    },
    model::{
        counts_hold, depth_of, entry_in, entry_spec, in_index, index_held, index_ok, keeps_path,
        leaf_at, leaves_spec, lemma_entry_held, lemma_hollowed, lemma_owned_kept,
        lemma_owned_placed, lemma_pages_rewritten, lemma_rewritten, lemma_write_on_path, linked,
        node_extent, node_spec, owned, page_token, pages_of, pages_owned,
    },
    shape::{depth_spec, fan, lemma_fan_values, lemma_max_depth, top_entries},
};

/// Bytes per index entry.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
const ENTRY: usize = 8;
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) const ENTRY_BYTES: u32 = 8;
/// Entries per index page.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) const FANOUT: u32 = 4096 / ENTRY_BYTES;
/// The first-hole slot of a page without holes.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) const NO_HOLE: u16 = 1024;

/// A data page, its tombstone count and the slot of its first hole ([`NO_HOLE`] for none). A
/// hollow entry (`page: None`) stands for a page whose positions are all dead: its page was
/// released without renumbering anything after it.
///
/// An entry above the bottom level is read as one too: its page is the child node, and its count
/// is how many of the child's entries have a fillable hole below them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct Leaf {
    pub(crate) page: Option<PageId>,
    pub(crate) tombstones: u16,
    pub(crate) first_hole: u16,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Leaf {
    /// A data page with `tombstones` holes, the first at slot `first_hole`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (Leaf { page: Some(page), tombstones, first_hole }),
    ))]
    pub(crate) const fn data(page: PageId, tombstones: u16, first_hole: u16) -> Self {
        Self {
            page: Some(page),
            tombstones,
            first_hole,
        }
    }

    /// A node entry: its child, and how many of the child's entries have a fillable hole.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (Leaf { page: Some(page), tombstones: holed, first_hole: NO_HOLE }),
    ))]
    const fn node(page: PageId, holed: u16) -> Self {
        Self {
            page: Some(page),
            tombstones: holed,
            first_hole: NO_HOLE,
        }
    }

    /// The page, where one must exist (index nodes, the last data page).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.page is Some,
        ensures
            self.page == Some(r),
    ))]
    pub(crate) fn present(self) -> PageId {
        match self.page {
            Some(page) => page,
            None => corrupt("hollow entry where a page must exist"),
        }
    }
}

/// Encoded page id of a hollow entry.
const HOLLOW: u32 = u32::MAX;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        index <= FANOUT,
        node.spec_get() < 0x4000_0000_0000,
    ensures
        r.spec_get() == node.spec_get() + 8 * index,
))]
fn entry_at(node: ByteOffset, index: u64) -> ByteOffset {
    ByteOffset::new(node.get() + index * u64::from(ENTRY_BYTES))
}

/// The entry's bytes. Trusted: Kani checks that they decode back to it.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        encodes(leaf),
    ensures
        leaf_of(r@) == leaf,
))]
fn encode(leaf: Leaf) -> [u8; ENTRY] {
    let [p0, p1, p2, p3] = leaf.page.map_or(HOLLOW, PageId::get).to_le_bytes();
    let [t0, t1] = leaf.tombstones.to_le_bytes();
    let [h0, h1] = leaf.first_hole.to_le_bytes();
    [p0, p1, p2, p3, t0, t1, h0, h1]
}

/// The entry `bytes` hold. Unverified: it defines `leaf_of`, which says nothing else; and
/// trusted that it never yields the hollow id as a page (checked by Kani).
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == leaf_of(bytes@),
        encodes(r),
))]
fn decode(bytes: [u8; ENTRY]) -> Leaf {
    let [p0, p1, p2, p3, t0, t1, h0, h1] = bytes;
    let raw = u32::from_le_bytes([p0, p1, p2, p3]);
    Leaf {
        page: (raw != HOLLOW).then_some(PageId::new(raw)),
        tombstones: u16::from_le_bytes([t0, t1]),
        first_hole: u16::from_le_bytes([h0, h1]),
    }
}

/// The entry at `at`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == leaf_of(window_of(view.spec_bytes(), at)),
        encodes(r),
))]
#[inline]
fn read_entry<M: Memory>(view: &Pages<'_, M>, at: ByteOffset) -> Leaf {
    decode(view.read_array(at))
}

/// Writes `leaf` as the entry at `at`, inside an extent the store holds, changing no other byte.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        encodes(leaf),
        sound(old(store)),
        exists|e: Extent| #[trigger] held(old(store)).contains(token(e)) && within(e, at.spec_get() as int, 8),
    ensures
        sound(final(store)),
        held(final(store)) == held(old(store)),
        leaf_of(window_of(bytes(final(store)), at)) == leaf,
        forall|c: int, n: nat| #[trigger] apart(at.spec_get() as int, ENTRY_BYTES as int, c, n as int)
            ==> bytes_window(bytes(final(store)), c, n) == bytes_window(bytes(old(store)), c, n),
))]
#[inline]
fn write_entry<M: Memory>(store: &mut PageStore<M>, at: ByteOffset, leaf: Leaf) {
    let entry = encode(leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_write(bytes(old(store)), at.spec_get() as int, entry@);
    }
    store.write(at, entry.as_slice());
}

#[cfg(verus_keep_ghost)]
verus! {

/// The entry eight bytes hold. Named by [`decode`], its only definition.
pub(crate) uninterp spec fn leaf_of(b: Seq<u8>) -> Leaf;

/// The entry's bytes decode back to it: a present page is never the hollow id.
pub(crate) open spec fn encodes(leaf: Leaf) -> bool {
    leaf.page matches Some(p) ==> p.spec_get() != u32::MAX
}

/// `path` holds data page `number`'s path entries, top first, as `b` places them.
spec fn path_is(path: Path, b: spec_fn(int) -> u8, paged: Paged, number: int) -> bool {
    &&& path.len == depth_of(paged)
    &&& 1 <= path.len <= MAX_DEPTH
    &&& forall|k: int| 0 <= k < path.len ==> (#[trigger] path.entries@[k]).spec_get()
        == entry_spec(b, paged, number, (path.len - k) as nat)
}

/// Every node on data page `p`'s path is an extent the store holds, the path entry inside it:
/// where each write `set_leaf` makes may go.
proof fn lemma_path_held<M: Memory>(s: &PageStore<M>, paged: Paged, p: int)
    requires
        owned(s, paged),
        linked(bytes(s), paged),
        0 <= p < pages_of(paged),
    ensures
        forall|l: nat| 1 <= l <= depth_of(paged) ==> held(s).contains(token(#[trigger] node_extent(bytes(s), paged, p, l)))
            && within(node_extent(bytes(s), paged, p, l), entry_spec(bytes(s), paged, p, l), 8),
{
    assert forall|l: nat| 1 <= l <= depth_of(paged) implies held(s).contains(token(#[trigger] node_extent(bytes(s), paged, p, l)))
        && within(node_extent(bytes(s), paged, p, l), entry_spec(bytes(s), paged, p, l), 8) by {
        assert(in_index(paged, p, l));
        lemma_entry_held(s, paged, p, l);
    }
}

/// Once the carry up data page `p`'s path stops below the top, or reaches it, every count on the
/// path is the one the new pages call for: those above where it stopped keep theirs.
proof fn lemma_carried(b0: spec_fn(int) -> u8, b: spec_fn(int) -> u8, paged: Paged, p: int, after: Seq<Leaf>, level: nat)
    requires
        counts_hold(b0, paged),
        0 <= p < pages_of(paged),
        after.len() == pages_of(paged),
        forall|j: int| 0 <= j < after.len() && j != p ==> #[trigger] after[j] == leaves_spec(b0, paged)[j],
        1 <= level <= depth_of(paged),
        level < depth_of(paged) ==> change(leaves_spec(b0, paged), after, p, level) is None,
        forall|l: nat| 2 <= l <= level ==> (#[trigger] entry_in(b, entry_spec(b0, paged, p, l))).tombstones
            == counted(after, l, on_path(p, l)),
        forall|l: nat| level < l <= depth_of(paged) ==> #[trigger] entry_in(b, entry_spec(b0, paged, p, l))
            == entry_in(b0, entry_spec(b0, paged, p, l)),
    ensures
        forall|l: nat| 2 <= l <= depth_of(paged) ==> (#[trigger] entry_in(b, entry_spec(b0, paged, p, l))).tombstones
            == counted(after, l, on_path(p, l)),
{
    let (before, d) = (leaves_spec(b0, paged), depth_of(paged));
    if level < d {
        lemma_unchanged_above(before, after, p, level + 1, d);
    }
    assert forall|l: nat| 2 <= l <= d implies (#[trigger] entry_in(b, entry_spec(b0, paged, p, l))).tombstones
        == counted(after, l, on_path(p, l)) by {
        if l > level {
            assert(in_index(paged, p, l));
            assert(counted(after, l, on_path(p, l)) == counted(before, l, on_path(p, l)));
        }
    }
}

/// Two data pages take one level, its top two entries.
proof fn lemma_two_pages()
    ensures
        depth_spec(2) == 1,
        top_entries(2) == 2,
{
    lemma_fan_values();
    assert(depth_spec(2) == 1);
    assert(fan(0) == 1);
    assert((2 - 1) as int / 1 == 1);
}

/// A two-page index whose top holds `first` and then `data` at `at` is owned and sound, its
/// pages those two.
proof fn lemma_start_index<M: Memory>(s: &PageStore<M>, paged: Paged, at: int, first: Leaf, data: Leaf)
    requires
        sound(s),
        pages_of(paged) == 2,
        at == extent_start(paged.index),
        placed(paged.index),
        paged.index.spec_len() >= 16,
        held(s).contains(token(paged.index)),
        entry_in(bytes(s), at) == first,
        entry_in(bytes(s), at + 8) == data,
        first.page is Some ==> held(s).contains(page_token(first)) && page_token(first) != token(paged.index),
        data.page is Some ==> held(s).contains(page_token(data)) && page_token(data) != token(paged.index),
        first.page is Some && data.page is Some ==> page_token(first) != page_token(data),
    ensures
        owned(s, paged),
        index_ok(bytes(s), paged),
        leaves_spec(bytes(s), paged) == seq![first, data],
        pages_owned(s, paged),
{
    let b = bytes(s);
    lemma_two_pages();
    assert(depth_of(paged) == 1);
    assert forall|q: int, level: nat| in_index(paged, q, level) implies node_extent(b, paged, q, level) == paged.index
        && entry_spec(b, paged, q, level) == at + 8 * q by {
        assert(level == 1);
        assert(on_path(q, 1) == q);
    }
    assert(leaves_spec(b, paged) =~= seq![first, data]) by {
        assert(entry_spec(b, paged, 0, 1) == at);
        assert(entry_spec(b, paged, 1, 1) == at + 8);
    }
    assert(owned(s, paged));
    assert(linked(b, paged));
    assert(counts_hold(b, paged));
    lemma_owned_placed(s, paged);
    let leaves = leaves_spec(b, paged);
    assert(leaves[0] == first && leaves[1] == data);
}

/// The entry's eight bytes at `at` of `b`.
pub(crate) open spec fn window_of(b: spec_fn(int) -> u8, at: ByteOffset) -> Seq<u8> {
    bytes_window(b, at.spec_get() as int, ENTRY_BYTES as nat)
}

} // verus!

/// The class for an index level of `entries` entries: one that holds them.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= entries <= FANOUT,
    ensures
        r.spec_bytes() >= entries * ENTRY_BYTES,
))]
fn index_class(entries: u32) -> ByteClass {
    match ByteClass::for_bytes(entries * ENTRY_BYTES) {
        Some(class) => class,
        None => corrupt("index level beyond a page"),
    }
}

/// One index node during a walk: where it is, its level, and the first data page it covers.
#[derive(Clone, Copy)]
struct Node {
    offset: ByteOffset,
    level: u32,
    first: u64,
}

impl Node {
    fn top(paged: &Paged) -> Self {
        Self {
            offset: paged.index.offset(),
            level: depth(data_pages(paged.stored)),
            first: 0,
        }
    }
}

/// Whether a walk goes below a node entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Descend {
    Into,
    Past,
}

/// Entries read at a time: a walk that stops early reads little of a large node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WALK_ENTRIES: u64 = 64;
/// Bytes of the largest window a walk reads.
const WALK_BYTES: usize = 64 * ENTRY;
const _: () = assert!(WALK_ENTRIES == 64 && ENTRY_BYTES == 8 && WALK_BYTES == 512);

/// Which data pages a walk covers, and in which order.
#[derive(Clone)]
struct Reach {
    pages: Range<u64>,
    order: Order,
}

impl Reach {
    /// Every data page from `from` on, in order.
    const fn from(from: u64) -> Self {
        Self {
            pages: from..u64::MAX,
            order: Order::Ascending,
        }
    }
}

/// Visits the entries under `node` whose subtrees hold data pages in `reach`, in its order,
/// parents before their children, as `(level, first data page covered, entry)`, until
/// `on_entry` breaks; it says for each node entry whether to go below it. Level-1 entries are
/// data pages. Reads each node from the first such entry in the walk's order, a window at a
/// time.
fn walk<M: Memory, B>(
    view: &Pages<'_, M>,
    node: Node,
    total: u32,
    reach: &Reach,
    on_entry: &mut impl FnMut(u32, u64, Leaf) -> ControlFlow<B, Descend>,
) -> ControlFlow<B> {
    let covered = span(node.level);
    let entries = node_entries(total, node.first, node.level);
    let (low, high) = reach_entries(&reach.pages, node.first, covered, entries);
    let mut window = next_window(low..high, reach.order, None);
    // One stack buffer for the node's windows: a heap one per window cost about 250 instructions
    // a read on the IC.
    let mut buf = [0u8; WALK_BYTES];
    while let Some(range) = window {
        let len = usize::try_from((range.end - range.start) * u64::from(ENTRY_BYTES))
            .unwrap_or_else(|_| corrupt("index"));
        let bytes = buf
            .get_mut(..len)
            .unwrap_or_else(|| corrupt("an index window"));
        view.read_into(entry_at(node.offset, range.start), bytes);
        let raws = bytes.as_chunks::<ENTRY>().0;
        for step in 0..raws.len() {
            let k = match reach.order {
                Order::Ascending => step,
                Order::Descending => raws.len() - 1 - step,
            };
            let Some(&raw) = raws.get(k) else { break };
            let entry = decode(raw);
            let first = node.first + (range.start + u64::try_from(k).unwrap_or(u64::MAX)) * covered;
            if on_entry(node.level, first, entry)? == Descend::Into && node.level > 1 {
                let child = Node {
                    offset: entry.present().offset(),
                    level: node.level - 1,
                    first,
                };
                walk(view, child, total, reach, on_entry)?;
            }
        }
        window = next_window(low..high, reach.order, Some(range));
    }
    ControlFlow::Continue(())
}

/// The entries a walk over `entries` reads after `last`, in `order`: at most [`WALK_ENTRIES`],
/// from the near end.
fn next_window(entries: Range<u64>, order: Order, last: Option<Range<u64>>) -> Option<Range<u64>> {
    let last = last.map(|l| (l.start, l.end));
    window(entries.start, entries.end, order, last).map(|(start, end)| start..end)
}

/// Visits every index entry, as `(level, entry)`.
fn every_entry<M: Memory>(view: &Pages<'_, M>, paged: &Paged, mut f: impl FnMut(u32, Leaf)) {
    let _: ControlFlow<()> = walk(
        view,
        Node::top(paged),
        data_pages(paged.stored),
        &Reach::from(0),
        &mut |level, _, entry| {
            f(level, entry);
            ControlFlow::Continue(Descend::Into)
        },
    );
}

/// Calls `f` with each data page numbered in `numbers`, as `(number, leaf)`, in `order`, until
/// it breaks. Reads only the index entries those pages need.
pub(crate) fn visit_leaves<M: Memory, B>(
    view: &Pages<'_, M>,
    paged: &Paged,
    (numbers, order): (Range<u32>, Order),
    mut f: impl FnMut(u32, Leaf) -> ControlFlow<B>,
) -> ControlFlow<B> {
    let reach = Reach {
        pages: u64::from(numbers.start)..u64::from(numbers.end),
        order,
    };
    walk(
        view,
        Node::top(paged),
        data_pages(paged.stored),
        &reach,
        &mut |level, first, entry| {
            if level == 1 {
                f(page_number(first), entry)?;
            }
            ControlFlow::Continue(Descend::Into)
        },
    )
}

/// Every data page in order, with its tombstone count.
pub(crate) fn leaves<M: Memory>(view: &Pages<'_, M>, paged: &Paged) -> Vec<Leaf> {
    let mut out = Vec::new();
    every_entry(view, paged, |level, entry| {
        if level == 1 {
            out.push(entry);
        }
    });
    out
}

/// The entries on the way to data page `number`, top first, ending at its bottom-level entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        (number as int) < pages_of(*paged),
        linked(view.spec_bytes(), *paged),
    ensures
        path_is(r, view.spec_bytes(), *paged, number as int),
))]
fn path<M: Memory>(view: &Pages<'_, M>, paged: &Paged, number: u32) -> Path {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fan_values();
        lemma_max_depth(paged.stored);
        lemma_page_start_bound(paged.index.spec_page());
    }
    let mut entries = [ByteOffset::new(0); MAX_DEPTH];
    let mut node = paged.index.offset();
    let depth = depth(data_pages(paged.stored));
    let mut level = depth;
    let mut len: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            depth == depth_of(*paged),
            1 <= depth <= MAX_DEPTH,
            level <= depth,
            len + level == depth,
            (number as int) < pages_of(*paged),
            linked(view.spec_bytes(), *paged),
            level >= 1 ==> node.spec_get() == node_spec(view.spec_bytes(), *paged, number as int, level as nat),
            node.spec_get() < 0x4000_0000_0000,
            forall|k: int| 0 <= k < len ==> (#[trigger] entries@[k]).spec_get()
                == entry_spec(view.spec_bytes(), *paged, number as int, (depth - k) as nat),
        decreases
            level,
    ))]
    while level > 0 {
        let at = entry_at(node, entry_index(number, level));
        #[expect(
            clippy::indexing_slicing,
            reason = "Verus proves the index within the depth"
        )]
        {
            entries[len] = at;
        }
        if level > 1 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(in_index(*paged, number as int, level as nat));
                assert(entry_in(view.spec_bytes(), entry_spec(view.spec_bytes(), *paged, number as int, level as nat)).page is Some);
            }
            let page = read_entry(view, at).present();
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_page_start_bound(page);
            }
            node = page.offset();
        }
        level -= 1;
        len += 1;
    }
    Path { entries, len }
}

/// The index entries above and at a data page's, top first.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
struct Path {
    entries: [ByteOffset; MAX_DEPTH],
    len: usize,
}

impl Path {
    /// The data page's own entry.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            1 <= self.len <= MAX_DEPTH,
        ensures
            r == self.entries@[self.len - 1],
    ))]
    fn bottom(&self) -> ByteOffset {
        #[expect(
            clippy::indexing_slicing,
            reason = "Verus proves the index within the depth"
        )]
        self.entries[self.len - 1]
    }
}

/// Where the bottom-level entry of data page `number` is.
fn leaf_entry<M: Memory>(view: &Pages<'_, M>, paged: &Paged, number: u32) -> ByteOffset {
    path(view, paged, number).bottom()
}

/// Data page `number`'s path and its entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        (number as int) < pages_of(*paged),
        linked(view.spec_bytes(), *paged),
    ensures
        path_is(r.0, view.spec_bytes(), *paged, number as int),
        r.1 == leaf_at(view.spec_bytes(), *paged, number as int),
        encodes(r.1),
))]
fn leaf_path<M: Memory>(view: &Pages<'_, M>, paged: &Paged, number: u32) -> (Path, Leaf) {
    let path = path(view, paged, number);
    let leaf = read_entry(view, path.bottom());
    (path, leaf)
}

/// Writes `entries.1` as data page `number`'s entry, `entries.0` before it, and up the path each
/// count while the one below starts or stops being zero.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        sound(old(store)),
        owned(old(store), *paged),
        linked(bytes(old(store)), *paged),
        counts_hold(bytes(old(store)), *paged),
        (number as int) < pages_of(*paged),
        path_is(*path, bytes(old(store)), *paged, number as int),
        entries.0 == leaf_at(bytes(old(store)), *paged, number as int),
        encodes(entries.1),
    ensures
        sound(final(store)),
        held(final(store)) == held(old(store)),
        owned(final(store), *paged),
        index_ok(bytes(final(store)), *paged),
        leaves_spec(bytes(final(store)), *paged)
            == leaves_spec(bytes(old(store)), *paged).update(number as int, entries.1),
        forall|q: int, level: nat| in_index(*paged, q, level)
            ==> #[trigger] node_extent(bytes(final(store)), *paged, q, level) == node_extent(bytes(old(store)), *paged, q, level),
        pages_owned(old(store), *paged) && (entries.1.page is None || entries.1.page == entries.0.page)
            ==> pages_owned(final(store), *paged),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        unused_variables,
        reason = "the bucket and the page number name what the proof writes"
    )
)]
fn set_leaf<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    number: u32,
    path: &Path,
    entries: (Leaf, Leaf),
) {
    let (was, new) = entries;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b0 = bytes(store);
        let ghost p = number as int;
        let ghost before = leaves_spec(b0, *paged);
        let ghost after = before.update(p, new);
        let ghost d = depth_of(*paged);
        let ghost h0 = held(store);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_owned_placed(store, *paged);
        lemma_path_held(store, *paged, p);
        assert(held(store).contains(token(node_extent(b0, *paged, p, 1))));
    }
    write_entry(store, path.bottom(), new);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_write_on_path(b0, b0, bytes(store), *paged, p, 1);
        assert(before[p] == was);
        assert(change(before, after, p, 1) == (if leaf_fillable(was) != leaf_fillable(new) {
            Some(flip_to(leaf_fillable(new)))
        } else {
            None
        }));
    }
    let mut gained = holes::gained(was, new);
    let mut level: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            index_ok(b0, *paged),
            sound(store),
            held(store) == h0,
            forall|l: nat| 1 <= l <= d ==> h0.contains(token(#[trigger] node_extent(b0, *paged, p, l)))
                && within(node_extent(b0, *paged, p, l), entry_spec(b0, *paged, p, l), 8),
            0 <= p < pages_of(*paged),
            path_is(*path, b0, *paged, p),
            d == path.len,
            before == leaves_spec(b0, *paged),
            after == before.update(p, new),
            1 <= level <= path.len,
            keeps_path(b0, bytes(store), *paged, p),
            entry_in(bytes(store), entry_spec(b0, *paged, p, 1)) == new,
            forall|l: nat| 2 <= l <= level ==> (#[trigger] entry_in(bytes(store), entry_spec(b0, *paged, p, l))).tombstones
                == counted(after, l, on_path(p, l)),
            forall|l: nat| level < l <= d ==> #[trigger] entry_in(bytes(store), entry_spec(b0, *paged, p, l))
                == entry_in(b0, entry_spec(b0, *paged, p, l)),
            gained == change(before, after, p, level as nat),
        decreases
            path.len - level,
    ))]
    while level < path.len && gained.is_some() {
        if let Some(flip) = gained {
            level += 1;
            #[expect(
                clippy::indexing_slicing,
                reason = "Verus proves the index within the depth"
            )]
            let above = path.entries[path.len - level];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost l = level as nat;
                let ghost b1 = bytes(store);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(above.spec_get() == entry_spec(b0, *paged, p, l));
                assert(in_index(*paged, p, l));
                assert(entry_in(b0, entry_spec(b0, *paged, p, l)).tombstones == counted(before, l, on_path(p, l)));
                lemma_carry_step(before, after, p, l);
                lemma_count_says_fillable(before, l, on_path(p, l));
                assert(held(store).contains(token(node_extent(b0, *paged, p, l))));
                assert(entry_in(b1, entry_spec(b0, *paged, p, l)) == entry_in(b0, entry_spec(b0, *paged, p, l)));
                assert(entry_in(b0, entry_spec(b0, *paged, p, l)).page is Some);
            }
            let entry = read_entry(&store.pages(), above);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(entry == entry_in(b0, entry_spec(b0, *paged, p, l)));
            }
            let Some((count, next)) = holes::carry(entry.tombstones, flip) else {
                corrupt("index hole count")
            };
            write_entry(store, above, Leaf::node(entry.present(), count));
            gained = next;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_write_on_path(b0, b1, bytes(store), *paged, p, l);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_carried(b0, bytes(store), *paged, p, after, level as nat);
        lemma_rewritten(b0, bytes(store), *paged, p, new);
        lemma_owned_kept(old(store), store, *paged, p);
        lemma_pages_rewritten(old(store), store, *paged, p, new);
    }
}

/// The first data page numbered `from` or later with a hole an insert can fill, and its entry.
/// Goes below a node entry only when its count says a child has one; a child that holds `from`
/// may still have none at `from` or later, so the walk goes on past it.
pub(crate) fn first_fillable<M: Memory>(
    view: &Pages<'_, M>,
    paged: &Paged,
    from: u32,
) -> Option<(u32, Leaf)> {
    let found = walk(
        view,
        Node::top(paged),
        data_pages(paged.stored),
        &Reach::from(u64::from(from)),
        &mut |level, first, entry| match (fillable(level, entry), level) {
            (false, _) => ControlFlow::Continue(Descend::Past),
            (true, 1) => ControlFlow::Break((page_number(first), entry)),
            (true, _) => ControlFlow::Continue(Descend::Into),
        },
    );
    match found {
        ControlFlow::Break(found) => Some(found),
        ControlFlow::Continue(()) => None,
    }
}

fn page_number(first: u64) -> u32 {
    u32::try_from(first).unwrap_or_else(|_| corrupt("page number"))
}

/// Data page `number` of a paged bucket.
pub(crate) fn data_page<M: Memory>(view: &Pages<'_, M>, paged: &Paged, number: u32) -> Leaf {
    read_entry(view, leaf_entry(view, paged, number))
}

/// Records that the edge at `slot` of data page `number` was removed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        index_held(old(store), *paged),
        (number as int) < pages_of(*paged),
        leaves_spec(bytes(old(store)), *paged)[number as int].tombstones < u16::MAX,
    ensures
        index_held(final(store), *paged),
        held(final(store)) == held(old(store)),
        leaves_spec(bytes(final(store)), *paged) == leaves_spec(bytes(old(store)), *paged)
            .update(number as int, removed_spec(leaves_spec(bytes(old(store)), *paged)[number as int], slot)),
))]
pub(crate) fn removed<M: Memory>(store: &mut PageStore<M>, paged: &Paged, number: u32, slot: u16) {
    let (path, leaf) = leaf_path(&store.pages(), paged, number);
    let Some(new) = holes::removed_leaf(leaf, slot) else {
        corrupt("tombstone count")
    };
    set_leaf(store, paged, number, &path, (leaf, new));
}

/// Records that the hole at `slot` of data page `number` was filled. When it was the page's
/// first, `next_hole` finds the next one: the first after `slot`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        index_held(old(store), *paged),
        (number as int) < pages_of(*paged),
        leaves_spec(bytes(old(store)), *paged)[number as int].tombstones > 0,
    ensures
        index_held(final(store), *paged),
        held(final(store)) == held(old(store)),
        exists|next: u16| leaves_spec(bytes(final(store)), *paged) == leaves_spec(bytes(old(store)), *paged)
            .update(number as int, filled_spec(leaves_spec(bytes(old(store)), *paged)[number as int], slot, next)),
))]
pub(crate) fn filled<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    number: u32,
    slot: u16,
    next_hole: impl FnOnce(&Pages<'_, M>) -> u16,
) {
    let (path, leaf) = leaf_path(&store.pages(), paged, number);
    let next = if holes::needs_next(leaf, slot) {
        next_hole_by(next_hole, &store.pages())
    } else {
        NO_HOLE
    };
    let Some(new) = holes::filled_leaf(leaf, slot, next) else {
        corrupt("tombstone count")
    };
    set_leaf(store, paged, number, &path, (leaf, new));
}

/// Calls `next_hole` on `view`. Outside what Verus checks: it says nothing of the hole found, so
/// nothing is trusted of it.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn next_hole_by<M: Memory>(
    next_hole: impl FnOnce(&Pages<'_, M>) -> u16,
    view: &Pages<'_, M>,
) -> u16 {
    next_hole(view)
}

/// Releases data page `number` (all of its positions are dead) and leaves a hollow entry, so
/// no later position moves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        index_held(old(store), *paged),
        (number as int) < pages_of(*paged),
        leaves_spec(bytes(old(store)), *paged)[number as int].page is Some,
    ensures
        index_held(final(store), *paged),
        held(final(store)) == held(old(store)).remove(page_token(leaves_spec(bytes(old(store)), *paged)[number as int])),
        leaves_spec(bytes(final(store)), *paged) == leaves_spec(bytes(old(store)), *paged)
            .update(number as int, Leaf { page: None, tombstones: PAGE_SLOTS as u16, first_hole: 0 }),
))]
pub(crate) fn hollow<M: Memory>(store: &mut PageStore<M>, paged: &Paged, number: u32) {
    let (path, leaf) = leaf_path(&store.pages(), paged, number);
    let new = Leaf {
        page: None,
        tombstones: narrow(PAGE_SLOTS),
        first_hole: 0,
    };
    set_leaf(store, paged, number, &path, (leaf, new));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    store.release(Extent::whole(leaf.present()));
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_hollowed(old(store), &s1, store, *paged, number as int);
    }
}

/// Overwrites data page `number`'s tombstone count and first hole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        index_held(old(store), *paged),
        (number as int) < pages_of(*paged),
    ensures
        index_held(final(store), *paged),
        held(final(store)) == held(old(store)),
        leaves_spec(bytes(final(store)), *paged) == leaves_spec(bytes(old(store)), *paged)
            .update(number as int, Leaf { tombstones: holes.0, first_hole: holes.1, ..leaves_spec(bytes(old(store)), *paged)[number as int] }),
))]
pub(crate) fn set_holes<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    number: u32,
    holes: (u16, u16),
) {
    let (tombstones, first_hole) = holes;
    let (path, leaf) = leaf_path(&store.pages(), paged, number);
    set_leaf(
        store,
        paged,
        number,
        &path,
        (
            leaf,
            Leaf {
                tombstones,
                first_hole,
                ..leaf
            },
        ),
    );
}

/// Every index node below the top (whole pages), for releasing a demoted bucket's index.
pub(crate) fn index_nodes<M: Memory>(view: &Pages<'_, M>, paged: &Paged) -> Vec<PageId> {
    let mut out = Vec::new();
    every_entry(view, paged, |level, entry| {
        if level > 1 {
            out.push(entry.present());
        }
    });
    out
}

/// Bytes of `entries` index entries: no more than a node's.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        entries <= FANOUT,
    ensures
        r == entries * ENTRY_BYTES,
))]
fn byte_len_of(entries: u32) -> usize {
    usize::try_from(entries * ENTRY_BYTES).unwrap_or(usize::MAX)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count <= u16::MAX,
    ensures
        r == count,
))]
fn narrow(count: u32) -> u16 {
    match u16::try_from(count) {
        Ok(narrow) => narrow,
        Err(_) => corrupt("page slot count"),
    }
}

/// The index of a new paged bucket: the full run's page first (with its tombstones), then a new
/// empty page. Returns the index and the new page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(old(store)),
        encodes(first),
        first.page is Some ==> held(old(store)).contains(page_token(first)),
    ensures
        r matches Ok((index, page)) ==> sound(final(store)) && forall|paged: Paged| paged.index == index && pages_of(paged) == 2
            ==> {
                &&& #[trigger] owned(final(store), paged)
                &&& index_ok(bytes(final(store)), paged)
                &&& pages_owned(final(store), paged)
                &&& leaves_spec(bytes(final(store)), paged) == seq![first, Leaf { page: Some(page), tombstones: 0, first_hole: NO_HOLE }]
            },
))]
pub(crate) fn start<M: Memory>(
    store: &mut PageStore<M>,
    first: Leaf,
) -> Result<(Extent, PageId), WriteError> {
    let (page, index) = start_extents(store)?;
    let data = Leaf::data(page.page(), 0, NO_HOLE);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_two_pages();
        lemma_page_start_bound(index.spec_page());
        lemma_held_page(store, page);
        assert(held(store).contains(token(index)) && within(index, extent_start(index), 8));
        assert(within(index, extent_start(index) + 8, 8));
    }
    let (at0, at1) = (entry_at(index.offset(), 0), entry_at(index.offset(), 1));
    write_entry(store, at0, first);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b1 = bytes(store);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(held(store).contains(token(index)));
        assert(apart(at0.spec_get() as int, ENTRY_BYTES as int, at1.spec_get() as int, 8));
    }
    write_entry(store, at1, data);
    #[cfg(verus_keep_ghost)]
    proof! {
        let b = bytes(store);
        assert(apart(at1.spec_get() as int, ENTRY_BYTES as int, at0.spec_get() as int, 8));
        assert(entry_in(b, at0.spec_get() as int) == first);
        assert(entry_in(b, at1.spec_get() as int) == data);
        assert(page_token(data) == token(page));
        assert(first.page is Some ==> held(store).contains(page_token(first)) && page_token(first) != token(index)
            && page_token(first) != token(page));
        assert forall|paged: Paged| paged.index == index && pages_of(paged) == 2 implies {
            &&& #[trigger] owned(store, paged)
            &&& index_ok(bytes(store), paged)
            &&& leaves_spec(bytes(store), paged) == seq![first, data]
            &&& pages_owned(store, paged)
        } by {
            lemma_start_index(store, paged, at0.spec_get() as int, first, data);
        }
    }
    Ok((index, page.page()))
}

/// A new paged bucket's new data page and its index's top, together: a top that holds the
/// index's two entries.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(old(store)),
    ensures
        r matches Ok((page, index)) ==> {
            &&& index.spec_len() >= top_entries(2) * ENTRY_BYTES
            &&& placed(index)
            &&& sound(final(store))
            &&& held(final(store)) == held(old(store)).insert(token(page)).insert(token(index))
            &&& !held(old(store)).contains(token(page))
            &&& !held(old(store)).contains(token(index))
            &&& token(page) != token(index)
            &&& token(page) == token(whole_spec(page.spec_page()))
        },
))]
fn start_extents<M: Memory>(store: &mut PageStore<M>) -> Result<(Extent, Extent), WriteError> {
    let mut txn = SpanTxn::begin(store);
    let whole = ByteClass::page();
    let page = txn.allocate(whole)?;
    let class = index_class(2);
    let index = txn.allocate(class)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_served(whole, page);
        lemma_served(class, index);
        lemma_fan_values();
    }
    txn.commit();
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_held_whole(store, page);
    }
    Ok((page, index))
}

/// Checks that every count above the bottom level is the number of its child's entries with a
/// fillable hole (invariant checks).
#[cfg(test)]
pub(crate) fn check_hole_counts<M: Memory>(view: &Pages<'_, M>, paged: &Paged) {
    fn count<M: Memory>(view: &Pages<'_, M>, node: Node, total: u32) -> u16 {
        let mut holed = 0u16;
        let _: ControlFlow<()> = walk(
            view,
            node,
            total,
            &Reach::from(node.first),
            &mut |level, first, entry| {
                if level == node.level {
                    if level > 1 {
                        let child = Node {
                            offset: entry.present().offset(),
                            level: level - 1,
                            first,
                        };
                        assert_eq!(count(view, child, total), entry.tombstones, "level {level}");
                    }
                    holed += u16::from(fillable(level, entry));
                }
                ControlFlow::Continue(Descend::Past)
            },
        );
        holed
    }
    count(view, Node::top(paged), data_pages(paged.stored));
}

/// Every extent the index itself uses, for invariant checks: the top and every lower node.
#[cfg(test)]
pub(crate) fn index_extents<M: Memory>(view: &Pages<'_, M>, paged: &Paged) -> Vec<Extent> {
    let mut out = alloc::vec![paged.index];
    every_entry(view, paged, |level, entry| {
        if level > 1 {
            out.push(Extent::whole(entry.present()));
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constants_agree() {
        assert_eq!(u32::from(NO_HOLE), PAGE_SLOTS);
        assert_eq!(u32::try_from(ENTRY).unwrap(), ENTRY_BYTES);
    }
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// Every entry whose page is not the hollow id encodes to bytes that decode back to it:
    /// what `encode` is trusted with.
    #[kani::proof]
    fn index_entries_round_trip() {
        let raw: u32 = kani::any();
        kani::assume(raw != HOLLOW);
        let leaf = Leaf {
            page: kani::any::<bool>().then_some(PageId::new(raw)),
            tombstones: kani::any(),
            first_hole: kani::any(),
        };
        assert_eq!(decode(encode(leaf)), leaf);
    }

    /// No eight bytes decode to an entry whose page is the hollow id: what `decode` is trusted
    /// with beyond defining `leaf_of`.
    #[kani::proof]
    fn decoded_entries_encode() {
        let leaf = decode(kani::any());
        assert_ne!(leaf.page, Some(PageId::new(HOLLOW)));
    }
}
