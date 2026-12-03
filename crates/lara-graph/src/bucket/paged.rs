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
    crate::store::page_store::{apart, bytes, lemma_served, lemma_write, window as bytes_window},
    crate::store::txn::sound,
    shape::top_entries,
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

impl Leaf {
    /// A data page with `tombstones` holes, the first at slot `first_hole`.
    pub(crate) const fn data(page: PageId, tombstones: u16, first_hole: u16) -> Self {
        Self {
            page: Some(page),
            tombstones,
            first_hole,
        }
    }

    /// A node entry: its child, and how many of the child's entries have a fillable hole.
    const fn node(page: PageId, holed: u16) -> Self {
        Self {
            page: Some(page),
            tombstones: holed,
            first_hole: NO_HOLE,
        }
    }

    /// The page, where one must exist (index nodes, the last data page).
    pub(crate) fn present(self) -> PageId {
        self.page
            .unwrap_or_else(|| corrupt("hollow entry where a page must exist"))
    }
}

/// Encoded page id of a hollow entry.
const HOLLOW: u32 = u32::MAX;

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

/// The entry `bytes` hold. Unverified: it defines `leaf_of`, which says nothing else.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == leaf_of(bytes@),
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
))]
#[inline]
fn read_entry<M: Memory>(view: &Pages<'_, M>, at: ByteOffset) -> Leaf {
    decode(view.read_array(at))
}

/// Writes `leaf` as the entry at `at`, changing no other byte.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        encodes(leaf),
    ensures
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
fn path<M: Memory>(view: &Pages<'_, M>, paged: &Paged, number: u32) -> Path {
    let mut entries = [ByteOffset::new(0); MAX_DEPTH];
    let mut node = paged.index.offset();
    let depth = depth(data_pages(paged.stored));
    for (slot, level) in entries.iter_mut().zip((1..=depth).rev()) {
        let at = entry_at(node, entry_index(number, level));
        *slot = at;
        if level > 1 {
            node = read_entry(view, at).present().offset();
        }
    }
    let len = usize::try_from(depth).unwrap_or(MAX_DEPTH);
    if len > MAX_DEPTH {
        corrupt("index depth");
    }
    Path { entries, len }
}

/// The index entries above and at a data page's, top first.
struct Path {
    entries: [ByteOffset; MAX_DEPTH],
    len: usize,
}

impl Path {
    fn entries(&self) -> &[ByteOffset] {
        self.entries.get(..self.len).unwrap_or(&[])
    }

    /// The data page's own entry.
    fn bottom(&self) -> ByteOffset {
        self.entries()
            .last()
            .copied()
            .unwrap_or_else(|| corrupt("index depth"))
    }
}

/// Where the bottom-level entry of data page `number` is.
fn leaf_entry<M: Memory>(view: &Pages<'_, M>, paged: &Paged, number: u32) -> ByteOffset {
    path(view, paged, number).bottom()
}

/// Rewrites data page `number`'s entry with `make` applied to it, and keeps the counts above it
/// in step when whether it has a fillable hole changes. Returns the old entry.
fn rewrite_leaf<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    number: u32,
    make: impl FnOnce(&Pages<'_, M>, Leaf) -> Leaf,
) -> Leaf {
    let path = path(&store.pages(), paged, number);
    let at = path.bottom();
    let old = read_entry(&store.pages(), at);
    let new = make(&store.pages(), old);
    write_entry(store, at, new);
    // Up the path, each count changes only while the one below starts or stops being zero.
    let mut gained = holes::gained(old, new);
    for &above in path.entries().iter().rev().skip(1) {
        let Some(flip) = gained else { break };
        let entry = read_entry(&store.pages(), above);
        let (count, next) =
            holes::carry(entry.tombstones, flip).unwrap_or_else(|| corrupt("index hole count"));
        write_entry(store, above, Leaf::node(entry.present(), count));
        gained = next;
    }
    old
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
pub(crate) fn removed<M: Memory>(store: &mut PageStore<M>, paged: &Paged, number: u32, slot: u16) {
    rewrite_leaf(store, paged, number, |_, leaf| {
        holes::removed_leaf(leaf, slot).unwrap_or_else(|| corrupt("tombstone count"))
    });
}

/// Records that the hole at `slot` of data page `number` was filled. When it was the page's
/// first, `next_hole` finds the next one: the first after `slot`.
pub(crate) fn filled<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    number: u32,
    slot: u16,
    next_hole: impl FnOnce(&Pages<'_, M>) -> u16,
) {
    rewrite_leaf(store, paged, number, |view, leaf| {
        let next = if holes::needs_next(leaf, slot) {
            next_hole(view)
        } else {
            NO_HOLE
        };
        holes::filled_leaf(leaf, slot, next).unwrap_or_else(|| corrupt("tombstone count"))
    });
}

/// Releases data page `number` (all of its positions are dead) and leaves a hollow entry, so
/// no later position moves.
pub(crate) fn hollow<M: Memory>(store: &mut PageStore<M>, paged: &Paged, number: u32) {
    let leaf = rewrite_leaf(store, paged, number, |_, _| Leaf {
        page: None,
        tombstones: narrow(PAGE_SLOTS),
        first_hole: 0,
    });
    store.release(Extent::whole(leaf.present()));
}

/// Overwrites data page `number`'s tombstone count and first hole.
pub(crate) fn set_holes<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
    number: u32,
    (tombstones, first_hole): (u16, u16),
) {
    rewrite_leaf(store, paged, number, |_, leaf| Leaf {
        tombstones,
        first_hole,
        ..leaf
    });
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

/// Bytes of `entries` index entries.
fn byte_len_of(entries: u32) -> usize {
    usize::try_from(entries * ENTRY_BYTES).unwrap_or_else(|_| corrupt("index"))
}

fn narrow(count: u32) -> u16 {
    u16::try_from(count).unwrap_or_else(|_| corrupt("page slot count"))
}

/// The index of a new paged bucket: the full run's page first (with its tombstones), then a new
/// empty page. Returns the index and the new page.
pub(crate) fn start<M: Memory>(
    store: &mut PageStore<M>,
    first: Leaf,
) -> Result<(Extent, PageId), WriteError> {
    let (page, index) = start_extents(store)?;
    write_entry(store, entry_at(index.offset(), 0), first);
    write_entry(
        store,
        entry_at(index.offset(), 1),
        Leaf::data(page.page(), 0, NO_HOLE),
    );
    Ok((index, page.page()))
}

/// A new paged bucket's new data page and its index's top, together: a top that holds the
/// index's two entries.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(old(store)),
    ensures
        r matches Ok((_, index)) ==> index.spec_len() >= top_entries(2) * ENTRY_BYTES,
))]
fn start_extents<M: Memory>(store: &mut PageStore<M>) -> Result<(Extent, Extent), WriteError> {
    let mut txn = SpanTxn::begin(store);
    let page = txn.allocate(ByteClass::page())?;
    let class = index_class(2);
    let index = txn.allocate(class)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_served(class, index);
        shape::lemma_fan_values();
    }
    txn.commit();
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
}
