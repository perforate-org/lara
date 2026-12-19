//! The cheap checks [`Store::open`](super::Store::open) makes before it reads a memory back.
//!
//! [`check`] refuses a memory whose header fields contradict each other or the memory's size, or
//! whose page lists that opening reads (the graph's roots, the label table's pages, the node
//! tables and the node pages they list) name a page the store never made. It is there for
//! unproved callers, so that a memory holding something else is refused rather than read out of
//! bounds: the proofs show it reads only inside the memory, whatever the memory holds, and that
//! it accepts every memory a graph gave back (`accepted`). It checks only what opening reads:
//! what a later read of a damaged graph reaches is `open`'s precondition, or
//! [`Store::open_checked`](super::Store::open_checked)'s to check.

use super::bytes::Bytes;
#[cfg(verus_keep_ghost)]
use super::header::field_at;
use super::header::{FIELDS, GRAPH_AREA, GRAPH_ROOTS, LABEL_LIST, LABEL_LIST_LEN, PAGE, field};
use super::le;
#[cfg(verus_keep_ghost)]
use super::le::{u32_of, u64_of, window};
use super::nodes::{FANOUT, MAX_NODES, PER_PAGE, ROOT_FANOUT, ROOTS};
#[cfg(verus_keep_ghost)]
use super::nodes::{
    id_at, made, node_page_at, node_pages_of, readable, root_pages_of, table_at, table_pages_of, up,
};
use super::pages::MAX_PAGES;
use super::slabs::SLAB_CLASSES;
#[cfg(verus_keep_ghost)]
use super::span::Span;
#[cfg(verus_keep_ghost)]
use super::{Saved, Store};
use crate::error::OpenError;
use crate::store::memory::Memory;
use alloc::vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The bytes of the header's fields, past its name.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FIELD_BYTES: usize = 672;

/// The label table's page ids, each four bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LABEL_IDS: u64 = 16;

const _: () = assert!(
    FIELDS * 8 == 672 && PAGE == 4096 && LABEL_LIST_LEN == 64 && GRAPH_ROOTS + 16 <= GRAPH_AREA
);

#[cfg(verus_keep_ghost)]
verus! {

/// `offset` is none (0), or lies in a page of `minted` past the header's.
pub(crate) open spec fn inside(offset: int, minted: int) -> bool {
    offset == 0 || (PAGE <= offset < minted * PAGE)
}

/// `at` is none (0), or the start of a page of `minted` past the header's.
pub(crate) open spec fn aside(at: int, minted: int) -> bool {
    at == 0 || (made(at / PAGE as int, minted) && at % PAGE as int == 0)
}

/// The header in `contents` keeps slab class `c`'s offsets in the pages of `minted`.
pub(crate) open spec fn class_ok(contents: Seq<u8>, c: int, minted: int) -> bool {
    &&& inside(field_at(contents, field::SLAB_HEADS + c) as int, minted)
    &&& inside(field_at(contents, field::SLAB_BUMPS + c) as int, minted)
    &&& inside(field_at(contents, field::SLAB_PAGES + c) as int, minted)
    &&& field_at(contents, field::SLAB_PAGES + c) % PAGE == 0
}

/// The counts the header in `contents` keeps of the graph can hold: the mark that says whether
/// they hold is 0 or 1, and where it is 0 no more nodes are deleting or deleted than there are,
/// and no more undirected self-loops than undirected ends.
pub(crate) open spec fn counts_hold(contents: Seq<u8>) -> bool {
    let stale = field_at(contents, field::STALE as int);
    ||| stale == 1
    ||| stale == 0
        && field_at(contents, field::DELETING as int) + field_at(contents, field::DELETED as int)
            <= field_at(contents, field::NODES as int)
        && field_at(contents, field::LOOPS as int) <= field_at(contents, field::ENDS as int)
}

/// The header's fields in `contents` agree with each other and with the memory's size.
pub(crate) open spec fn fields_ok(contents: Seq<u8>) -> bool {
    let minted = field_at(contents, field::MINTED as int) as int;
    let nodes = field_at(contents, field::NODES as int) as int;
    &&& 1 <= minted <= MAX_PAGES
    &&& minted * PAGE <= contents.len()
    &&& field_at(contents, field::FREE_COUNT as int) < minted
    &&& field_at(contents, field::FREE_HEAD as int) < minted
    &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] class_ok(contents, c, minted)
    &&& nodes <= MAX_NODES
    &&& counts_hold(contents)
    &&& root_pages_of(nodes) <= ROOTS
    &&& node_pages_of(nodes) < minted
    &&& forall|r: int| 0 <= r < root_pages_of(nodes)
        ==> made(#[trigger] field_at(contents, field::NODE_ROOTS + r) as int, minted)
}

/// Root `k` of the graph's, an offset, in `contents`.
pub(crate) open spec fn graph_root(contents: Seq<u8>, k: int) -> int {
    u64_of(contents.subrange(GRAPH_ROOTS + 8 * k, GRAPH_ROOTS + 8 * k + 8)) as int
}

/// Page `k` of the label table's, in `contents`.
pub(crate) open spec fn label_page(contents: Seq<u8>, k: int) -> int {
    id_at(contents, GRAPH_AREA + LABEL_LIST + 4 * k)
}

/// The page lists opening reads in `contents` name pages the store made.
pub(crate) open spec fn lists_ok(contents: Seq<u8>) -> bool {
    let minted = field_at(contents, field::MINTED as int) as int;
    let nodes = field_at(contents, field::NODES as int) as int;
    &&& forall|k: int| 0 <= k < 2 ==> aside(#[trigger] graph_root(contents, k), minted)
    &&& forall|k: int| 0 <= k < LABEL_IDS ==> {
        let id = #[trigger] label_page(contents, k);
        id == 0 || made(id, minted)
    }
    &&& forall|t: int| 0 <= t < table_pages_of(nodes) ==> made(#[trigger] table_at(contents, t), minted)
    &&& forall|j: int| 0 <= j < node_pages_of(nodes) ==> made(#[trigger] node_page_at(contents, j), minted)
}

/// What a store keeps in memory bytes `contents` of its allocators and node table: the fields
/// of the allocators lie in the pages made, which the memory holds, and the node table is
/// where a reopening reads it.
pub(crate) open spec fn store_ok(contents: Seq<u8>) -> bool {
    let minted = field_at(contents, field::MINTED as int) as int;
    &&& 1 <= minted <= MAX_PAGES
    &&& minted * PAGE <= contents.len()
    &&& field_at(contents, field::FREE_COUNT as int) < minted
    &&& field_at(contents, field::FREE_HEAD as int) < minted
    &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] class_ok(contents, c, minted)
    &&& readable(contents)
}

/// What a graph keeps in memory bytes `contents` of its own: counts that can hold, its roots
/// none or the start of a page made, and its label table's pages none or pages made.
pub(crate) open spec fn graph_ok(contents: Seq<u8>) -> bool {
    let minted = field_at(contents, field::MINTED as int) as int;
    &&& counts_hold(contents)
    &&& forall|k: int| 0 <= k < 2 ==> aside(#[trigger] graph_root(contents, k), minted)
    &&& forall|k: int| 0 <= k < LABEL_IDS ==> {
        let id = #[trigger] label_page(contents, k);
        id == 0 || made(id, minted)
    }
}

/// [`check`] accepts what a store and the graph in it keep.
pub(crate) proof fn lemma_accepted(contents: Seq<u8>)
    requires
        store_ok(contents),
        graph_ok(contents),
    ensures
        accepted(contents),
{
}

/// What [`check`] accepts of memory bytes `contents`.
pub(crate) open spec fn accepted(contents: Seq<u8>) -> bool {
    fields_ok(contents) && lists_ok(contents)
}

/// Units of `d` from `n` on number what `n` and its units past it take, rounded up: below
/// `up(n, d)`, a unit starts below `n`.
proof fn lemma_up(n: int, d: int, t: int)
    requires
        0 <= n,
        0 < d,
        0 <= t < up(n, d),
    ensures
        t * d < n,
{
    assert(t * d < n) by (nonlinear_arith)
        requires 0 <= n, 0 < d, 0 <= t, t < (n + d - 1) / d;
}

impl Saved {
    /// The memory holding `bytes` holds the counts and node count of `store`, which saved it.
    pub(crate) proof fn lemma_fields<M: Memory>(tracked &self, store: &Store<M>, bytes: Seq<u8>)
        requires
            self.holds(bytes),
            self.was(store),
        ensures
            store.tally_fields() == (
                field_at(bytes, field::DIRECTED as int),
                field_at(bytes, field::ENDS as int),
                field_at(bytes, field::LOOPS as int),
                field_at(bytes, field::STALE as int),
            ),
            store.census_fields() == (field_at(bytes, field::DELETING as int), field_at(bytes, field::DELETED as int)),
            store.nodes() == field_at(bytes, field::NODES as int),
    {
        self.header.lemma_read_in(&self.auth, bytes);
        self.nodes.lemma_same_records(&store.nodes);
        self.nodes.lemma_len(&self.header);
    }

    /// A token `t` of the memory holding `bytes` holds what it does there.
    pub(crate) proof fn lemma_agree(tracked &self, bytes: Seq<u8>, tracked t: &Span)
        requires
            self.holds(bytes),
            t.id() == self.id(),
            t.bytes().len() > 0,
        ensures
            t.end() <= bytes.len(),
            t.bytes() == bytes.subrange(t.start() as int, t.end() as int),
    {
        t.lemma_in(&self.auth, bytes);
    }

    /// A token `t` held beside what a store saved lies in the pages it minted.
    pub(crate) proof fn lemma_minted<M: Memory>(tracked &mut self, store: &Store<M>, bytes: Seq<u8>, tracked t: &Span)
        requires
            old(self).holds(bytes),
            old(self).was(store),
            t.id() == old(self).id(),
            t.bytes().len() > 0,
        ensures
            final(self).holds(bytes),
            final(self).was(store),
            final(self).id() == old(self).id(),
            final(self).model() == old(self).model(),
            final(self).owned() == old(self).owned(),
            t.end() <= field_at(bytes, field::MINTED as int) * PAGE,
    {
        self.header.lemma_read_in(&self.auth, bytes);
        self.pages.lemma_minted_in(&self.header, &self.auth, bytes, t);
    }
}

/// Entry `k` of unit `r` of `d` entries is entry `r * d + k`.
proof fn lemma_entry(r: int, d: int, k: int)
    requires
        0 <= r,
        0 <= k < d,
    ensures
        (r * d + k) / d == r,
        (r * d + k) % d == k,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(r * d + k, d, r, k);
}

} // verus!

/// Field `f` of `raw`, the bytes of the header's fields that memory bytes `contents` hold.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(contents): Ghost<Seq<u8>>
    requires
        8 + FIELD_BYTES <= contents.len(),
        raw@ == contents.subrange(8, 8 + FIELD_BYTES),
        f < FIELDS,
    ensures
        r == field_at(contents, f as int),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "below 672; Verus has no `usize::try_from`"
)]
fn get(raw: &[u8], f: u64) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(window(raw@, 8 * f as int, 8) =~= contents.subrange(8 + 8 * f, 16 + 8 * f));
    }
    le::u64_at(raw, (8 * f) as usize)
}

/// Page `id` is one the store made of `minted`, past the header's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == made(id as int, minted as int),
))]
const fn is_made(id: u64, minted: u64) -> bool {
    1 <= id && id < minted
}

/// `offset` is none (0), or lies in a page past the header's and before `end`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (offset == 0 || (PAGE <= offset < end)),
))]
const fn is_inside(offset: u64, end: u64) -> bool {
    offset == 0 || (PAGE <= offset && offset < end)
}

/// Refuses `bytes`, a page or more, when the header's fields contradict each other or the
/// memory's size, or a page list that opening reads names a page the store never made.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        PAGE <= bytes.contents().len(),
    ensures
        accepted(bytes.contents()) ==> r is Ok,
))]
pub(super) fn check<M: Memory>(bytes: &Bytes<M>) -> Result<(), OpenError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        bytes.lemma_contents();
    }
    let len = bytes.len();
    let mut raw = vec![0; FIELD_BYTES];
    bytes.peek(8, &mut raw);
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(bytes.contents())))]
    let minted = check_fields(&raw, len)?;
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(bytes.contents())))]
    let listed = check_lists(bytes, &raw, minted);
    listed
}

/// Refuses the header's fields `raw`, those of memory bytes `contents`, when they contradict
/// each other or the memory's size, `len`; returns how many pages the store made.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(contents): Ghost<Seq<u8>>
    requires
        PAGE <= contents.len(),
        raw@ == contents.subrange(8, 8 + FIELD_BYTES),
        len == contents.len(),
    ensures
        r matches Ok(minted) ==> fields_ok(contents) && minted == field_at(contents, field::MINTED as int),
        fields_ok(contents) ==> r is Ok,
))]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `Range::contains`"
)]
fn check_fields(raw: &[u8], len: u64) -> Result<u64, OpenError> {
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let minted = get(raw, field::MINTED);
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let free_count = get(raw, field::FREE_COUNT);
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let free_head = get(raw, field::FREE_HEAD);
    if minted < 1 || minted > MAX_PAGES || minted * PAGE > len {
        return Err(OpenError::Corrupt);
    }
    if free_count >= minted || free_head >= minted {
        return Err(OpenError::Corrupt);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let classes = classes_ok(raw, minted);
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let roots = roots_ok(raw, minted);
    if classes && roots {
        Ok(minted)
    } else {
        Err(OpenError::Corrupt)
    }
}

/// Whether the header's fields `raw`, those of memory bytes `contents`, keep every slab class's
/// offsets in the `minted` pages.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(contents): Ghost<Seq<u8>>
    requires
        PAGE <= contents.len(),
        raw@ == contents.subrange(8, 8 + FIELD_BYTES),
        1 <= minted <= MAX_PAGES,
        minted == field_at(contents, field::MINTED as int),
    ensures
        r == forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] class_ok(contents, c, minted as int),
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn classes_ok(raw: &[u8], minted: u64) -> bool {
    // At most `MAX_PAGES * PAGE`: no overflow.
    let end = minted * PAGE;
    let mut c: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        c <= SLAB_CLASSES,
        forall|d: int| 0 <= d < c ==> #[trigger] class_ok(contents, d, minted as int),
    decreases SLAB_CLASSES - c,
    ))]
    while c < u64::from(SLAB_CLASSES) {
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
        let heads = get(raw, field::SLAB_HEADS + c);
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
        let bumps = get(raw, field::SLAB_BUMPS + c);
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
        let pages = get(raw, field::SLAB_PAGES + c);
        if !is_inside(heads, end)
            || !is_inside(bumps, end)
            || !is_inside(pages, end)
            || pages % PAGE != 0
        {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!class_ok(contents, c as int, minted as int));
            }
            return false;
        }
        c += 1;
    }
    true
}

/// Whether the header's fields `raw`, those of memory bytes `contents`, count nodes the node
/// table can hold, counts of them and their edges that can hold, and node table root pages among
/// the `minted` pages.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(contents): Ghost<Seq<u8>>
    requires
        PAGE <= contents.len(),
        raw@ == contents.subrange(8, 8 + FIELD_BYTES),
        minted == field_at(contents, field::MINTED as int),
    ensures
        r == ({
            let nodes = field_at(contents, field::NODES as int) as int;
            &&& nodes <= MAX_NODES
            &&& counts_hold(contents)
            &&& root_pages_of(nodes) <= ROOTS
            &&& node_pages_of(nodes) < minted
            &&& forall|q: int| 0 <= q < root_pages_of(nodes)
                ==> made(#[trigger] field_at(contents, field::NODE_ROOTS + q) as int, minted as int)
        }),
))]
#[expect(
    clippy::manual_div_ceil,
    reason = "Verus has no specification of `div_ceil`"
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn roots_ok(raw: &[u8], minted: u64) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let nodes = get(raw, field::NODES);
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let counted = counts_ok(raw, nodes);
    if nodes > MAX_NODES || !counted {
        return false;
    }
    let node_pages = (nodes + PER_PAGE - 1) / PER_PAGE;
    let tables = (node_pages + FANOUT - 1) / FANOUT;
    let root_pages = (tables + ROOT_FANOUT - 1) / ROOT_FANOUT;
    // Each node page is a page of its own: a count past what the pages made can hold would
    // have a walk over the nodes run past the memory.
    if root_pages > ROOTS || node_pages >= minted {
        return false;
    }
    let mut r: u64 = 0;
    // Bound: capped: `roots_ok` returns before it when the root pages are more than `ROOTS`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        r <= root_pages <= ROOTS,
        root_pages == root_pages_of(nodes as int),
        forall|q: int| 0 <= q < r ==> made(#[trigger] field_at(contents, field::NODE_ROOTS + q) as int, minted as int),
    decreases root_pages - r,
    ))]
    while r < root_pages {
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
        let root = get(raw, field::NODE_ROOTS + r);
        if !is_made(root, minted) {
            return false;
        }
        r += 1;
    }
    true
}

/// Whether the counts the header's fields `raw`, those of memory bytes `contents`, keep of the
/// graph's `nodes` nodes and of its edges can hold (`counts_hold`). The graph takes a count it
/// reads as true, so one that cannot be would make its live node count underflow.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(contents): Ghost<Seq<u8>>
    requires
        PAGE <= contents.len(),
        raw@ == contents.subrange(8, 8 + FIELD_BYTES),
        nodes == field_at(contents, field::NODES as int),
    ensures
        r == counts_hold(contents),
))]
fn counts_ok(raw: &[u8], nodes: u64) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let stale = get(raw, field::STALE);
    if stale == 1 {
        return true;
    }
    if stale != 0 {
        return false;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let deleting = get(raw, field::DELETING);
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let deleted = get(raw, field::DELETED);
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let loops = get(raw, field::LOOPS);
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let ends = get(raw, field::ENDS);
    let gone = match deleting.checked_add(deleted) {
        Some(gone) => gone <= nodes,
        None => false,
    };
    gone && loops <= ends
}

/// Refuses memory `bytes`, whose header's fields `raw` [`check_fields`] accepted with `minted`
/// pages, when a page list that opening reads names a page the store never made: the graph's
/// roots, each 0 or the offset of a page, the label table's, which may list 0 for a page not
/// taken, and the node tables and node pages, which list none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(contents): Ghost<Seq<u8>>
    requires
        contents == bytes.contents(),
        PAGE <= contents.len(),
        raw@ == contents.subrange(8, 8 + FIELD_BYTES),
        fields_ok(contents),
        minted == field_at(contents, field::MINTED as int),
    ensures
        lists_ok(contents) ==> r is Ok,
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn check_lists<M: Memory>(bytes: &Bytes<M>, raw: &[u8], minted: u64) -> Result<(), OpenError> {
    let mut roots = vec![0; 16];
    bytes.peek(GRAPH_ROOTS, &mut roots);
    let mut k: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        k <= 2,
        roots@ == contents.subrange(GRAPH_ROOTS as int, GRAPH_ROOTS + 16),
    decreases 2 - k,
    ))]
    while k < 2 {
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 16; Verus has no `usize::try_from`"
        )]
        let at = le::u64_at(&roots, (8 * k) as usize);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(roots@, 8 * k as int, 8) =~= contents.subrange(GRAPH_ROOTS + 8 * k, GRAPH_ROOTS + 8 * k + 8));
            assert(at == graph_root(contents, k as int));
        }
        if at != 0 && (!is_made(at / PAGE, minted) || at % PAGE != 0) {
            return Err(OpenError::Corrupt);
        }
        k += 1;
    }
    let mut labels = vec![0; LABEL_LIST_LEN];
    bytes.peek(GRAPH_AREA + LABEL_LIST, &mut labels);
    let mut k: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        k <= LABEL_IDS,
        labels@ == contents.subrange(GRAPH_AREA + LABEL_LIST, GRAPH_AREA + LABEL_LIST + 64),
    decreases LABEL_IDS - k,
    ))]
    while k < LABEL_IDS {
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 64; Verus has no `usize::try_from`"
        )]
        let id = u64::from(le::u32_at(&labels, (4 * k) as usize));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(labels@, 4 * k as int, 4) =~= contents.subrange(GRAPH_AREA + LABEL_LIST + 4 * k, GRAPH_AREA + LABEL_LIST + 4 * k + 4));
            assert(id == label_page(contents, k as int));
        }
        if id != 0 && !is_made(id, minted) {
            return Err(OpenError::Corrupt);
        }
        k += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let walked = check_tables(bytes, raw, minted);
    walked
}

/// How many pages the store minted, and how many node table pages and node pages its node table
/// spans.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Spans {
    minted: u64,
    tables: u64,
    node_pages: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Spans {
    /// What the header in `contents` says.
    spec fn of(self, contents: Seq<u8>) -> bool {
        let nodes = field_at(contents, field::NODES as int) as int;
        &&& self.minted == field_at(contents, field::MINTED as int)
        &&& self.tables == table_pages_of(nodes)
        &&& self.node_pages == node_pages_of(nodes)
        &&& self.tables <= 0x8001
        &&& self.node_pages <= 0x200_0000
    }
}

} // verus!

/// Refuses memory `bytes` when a node table page the root pages its header's fields `raw` list
/// name, or a node page those tables list, is not one of the `minted` the store made.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(contents): Ghost<Seq<u8>>
    requires
        contents == bytes.contents(),
        PAGE <= contents.len(),
        raw@ == contents.subrange(8, 8 + FIELD_BYTES),
        fields_ok(contents),
        minted == field_at(contents, field::MINTED as int),
    ensures
        lists_ok(contents) ==> r is Ok,
))]
#[expect(
    clippy::manual_div_ceil,
    reason = "Verus has no specification of `div_ceil`"
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn check_tables<M: Memory>(bytes: &Bytes<M>, raw: &[u8], minted: u64) -> Result<(), OpenError> {
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let nodes = get(raw, field::NODES);
    let node_pages = (nodes + PER_PAGE - 1) / PER_PAGE;
    let tables = (node_pages + FANOUT - 1) / FANOUT;
    let root_pages = (tables + ROOT_FANOUT - 1) / ROOT_FANOUT;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(node_pages <= 0x200_0000) by (nonlinear_arith)
            requires node_pages == (nodes + 127) / 128, nodes <= 0xFFFF_FFFF;
        assert(tables <= 0x8001) by (nonlinear_arith)
            requires tables == (node_pages + 1023) / 1024, node_pages <= 0x200_0000;
    }
    let spans = Spans {
        minted,
        tables,
        node_pages,
    };
    let mut r: u64 = 0;
    // Bound: capped: `fields_ok`, checked before it, holds the root pages to `ROOTS`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        r <= root_pages,
        contents == bytes.contents(),
        raw@ == contents.subrange(8, 8 + FIELD_BYTES),
        fields_ok(contents),
        minted == field_at(contents, field::MINTED as int),
        root_pages == root_pages_of(field_at(contents, field::NODES as int) as int),
        spans.of(contents),
    decreases root_pages - r,
    ))]
    while r < root_pages {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_up(spans.tables as int, ROOT_FANOUT as int, r as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
        let walked = check_root(bytes, raw, r, spans);
        walked?;
        r += 1;
    }
    Ok(())
}

/// Refuses memory `bytes` when one of the node table pages that root page `root` lists, as the
/// header's fields `raw` name it, or a node page they list, is not one of those the store made,
/// of `spans`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(contents): Ghost<Seq<u8>>
    requires
        contents == bytes.contents(),
        PAGE <= contents.len(),
        raw@ == contents.subrange(8, 8 + FIELD_BYTES),
        fields_ok(contents),
        spans.of(contents),
        root < ROOTS,
        root * ROOT_FANOUT < spans.tables,
    ensures
        lists_ok(contents) ==> r is Ok,
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "lengths below a page; Verus has no `usize::try_from`"
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn check_root<M: Memory>(
    bytes: &Bytes<M>,
    raw: &[u8],
    root: u64,
    spans: Spans,
) -> Result<(), OpenError> {
    let Spans {
        minted,
        tables,
        node_pages,
    } = spans;
    let left = tables - root * ROOT_FANOUT;
    let count = if left < ROOT_FANOUT {
        left
    } else {
        ROOT_FANOUT
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents)))]
    let root_id = get(raw, field::NODE_ROOTS + root);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(made(root_id as int, minted as int));
        bytes.lemma_contents();
        assert(root_id * PAGE + PAGE <= minted * PAGE) by (nonlinear_arith)
            requires root_id < minted;
    }
    // Only the ids listed: reading the whole page would cost a page's copy.
    let mut ids = vec![0; (4 * count) as usize];
    bytes.peek(root_id * PAGE, &mut ids);
    let mut k: u64 = 0;
    // Bound: capped: at most `ROOT_FANOUT` tables a root page.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        k <= count,
        ids@ == contents.subrange(root_id * PAGE, root_id * PAGE + 4 * count),
    decreases count - k,
    ))]
    while k < count {
        let t = root * ROOT_FANOUT + k;
        let id = u64::from(le::u32_at(&ids, (4 * k) as usize));
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_entry(root as int, ROOT_FANOUT as int, k as int);
            let at = root_id * PAGE;
            assert(window(ids@, 4 * k as int, 4) =~= contents.subrange(at + 4 * k, at + 4 * k + 4));
            assert(id == table_at(contents, t as int));
        }
        if !is_made(id, minted) {
            #[cfg(verus_keep_ghost)]
            proof! {
                if lists_ok(contents) {
                    assert(made(table_at(contents, t as int), minted as int));
                }
            }
            return Err(OpenError::Corrupt);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            bytes.lemma_contents();
            assert(id * PAGE + PAGE <= minted * PAGE) by (nonlinear_arith)
                requires id < minted;
            lemma_up(node_pages as int, FANOUT as int, t as int);
        }
        let left = node_pages - t * FANOUT;
        let pages = if left < FANOUT { left } else { FANOUT };
        let mut list = vec![0; (4 * pages) as usize];
        bytes.peek(id * PAGE, &mut list);
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(contents), Ghost(t as int)))]
        let walked = check_table(&list, pages, minted);
        walked?;
        k += 1;
    }
    Ok(())
}

/// Refuses node table page `table` when one of the first `count` node pages it lists, `list`,
/// is not one of the `minted` the store made.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(contents): Ghost<Seq<u8>>, Ghost(table): Ghost<int>
    requires
        0 <= table,
        minted == field_at(contents, field::MINTED as int),
        table_at(contents, table) * PAGE + PAGE <= contents.len(),
        count <= FANOUT,
        list@ == contents.subrange(
            table_at(contents, table) * PAGE,
            table_at(contents, table) * PAGE + 4 * count,
        ),
        table * FANOUT + count <= node_pages_of(field_at(contents, field::NODES as int) as int),
    ensures
        lists_ok(contents) ==> r is Ok,
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn check_table(list: &[u8], count: u64, minted: u64) -> Result<(), OpenError> {
    let mut i: u64 = 0;
    // Bound: capped: at most `FANOUT` node pages a table.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        i <= count,
    decreases count - i,
    ))]
    while i < count {
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 4096; Verus has no `usize::try_from`"
        )]
        let id = u64::from(le::u32_at(list, (4 * i) as usize));
        if !is_made(id, minted) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let j = table * FANOUT + i;
                lemma_entry(table, FANOUT as int, i as int);
                let at = table_at(contents, table) * PAGE;
                assert(window(list@, 4 * i as int, 4) =~= contents.subrange(at + 4 * i, at + 4 * i + 4));
                assert(id == node_page_at(contents, j));
                if lists_ok(contents) {
                    assert(made(node_page_at(contents, j), minted as int));
                }
            }
            return Err(OpenError::Corrupt);
        }
        i += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const MINTED: u64 = 40;

    /// The fields of a store of `MINTED` pages with no node and nothing freed, which
    /// [`check_fields`] accepts, as stored.
    fn empty() -> vec::Vec<u8> {
        stored(&[])
    }

    /// The fields of [`empty`] with `changes`, as stored.
    fn stored(changes: &[(u64, u64)]) -> vec::Vec<u8> {
        let mut fields = [0; 84];
        fields[0] = MINTED;
        for &(f, value) in changes {
            fields[usize::try_from(f).unwrap()] = value;
        }
        fields.iter().flat_map(|f| f.to_le_bytes()).collect()
    }

    fn with(changes: &[(u64, u64)]) -> Result<u64, OpenError> {
        check_fields(&stored(changes), MINTED * PAGE)
    }

    /// [`with`] on a store of `minted` pages.
    fn with_minted(minted: u64, changes: &[(u64, u64)]) -> Result<u64, OpenError> {
        let minted_too = [&[(field::MINTED, minted)], changes].concat();
        check_fields(&stored(&minted_too), minted * PAGE)
    }

    fn refused(changes: &[(u64, u64)]) -> bool {
        matches!(with(changes), Err(OpenError::Corrupt))
    }

    #[test]
    fn the_free_list_lies_below_the_pages_made() {
        assert!(with(&[]).is_ok());
        assert!(
            with(&[
                (field::FREE_COUNT, MINTED - 1),
                (field::FREE_HEAD, MINTED - 1)
            ])
            .is_ok()
        );
        assert!(refused(&[(field::FREE_COUNT, MINTED)]));
        assert!(refused(&[(field::FREE_HEAD, MINTED)]));
        assert!(check_fields(&empty(), MINTED * PAGE - 1).is_err());
    }

    #[test]
    fn each_slab_class_keeps_its_offsets_in_the_pages_made() {
        for class in [1, u64::from(SLAB_CLASSES) - 1] {
            for f in [field::SLAB_HEADS, field::SLAB_BUMPS, field::SLAB_PAGES] {
                assert!(with(&[(f + class, PAGE)]).is_ok());
                assert!(refused(&[(f + class, 8)]), "field {f} of class {class}");
                assert!(refused(&[(f + class, MINTED * PAGE)]));
            }
            assert!(refused(&[(field::SLAB_PAGES + class, PAGE + 16)]));
            assert!(with(&[(field::SLAB_HEADS + class, PAGE + 16)]).is_ok());
        }
    }

    #[test]
    fn as_many_root_pages_as_there_are_roots_are_read() {
        let per_root = PER_PAGE * FANOUT * ROOT_FANOUT;
        let roots: vec::Vec<(u64, u64)> =
            (0..ROOTS).map(|r| (field::NODE_ROOTS + r, 1 + r)).collect();
        // Enough pages made for every node page the count names.
        let minted = ROOTS * per_root / PER_PAGE + 1;
        let full = [&roots[..], &[(field::NODES, ROOTS * per_root)]].concat();
        assert!(with_minted(minted, &full).is_ok());
        let last = [&full[..], &[(field::NODE_ROOTS + ROOTS - 1, 0)]].concat();
        assert!(
            matches!(with_minted(minted, &last), Err(OpenError::Corrupt)),
            "the last root page is read"
        );
        let past = [&roots[..], &[(field::NODES, ROOTS * per_root + 1)]].concat();
        assert!(matches!(
            with_minted(minted + 1, &past),
            Err(OpenError::Corrupt)
        ));
        assert!(refused(&[(field::NODES, 1)]), "a node needs a root page");
        assert!(with(&[(field::NODES, 1), (field::NODE_ROOTS, 1)]).is_ok());
        assert!(refused(&[(field::NODES, MAX_NODES + 1)]));
    }

    #[test]
    fn no_more_node_pages_than_the_pages_made() {
        let root = (field::NODE_ROOTS, 1);
        assert!(with(&[root, (field::NODES, (MINTED - 1) * PER_PAGE)]).is_ok());
        assert!(refused(&[
            root,
            (field::NODES, (MINTED - 1) * PER_PAGE + 1)
        ]));
    }

    #[test]
    fn counts_that_cannot_hold_are_refused() {
        assert!(refused(&[(field::DELETING, 1)]));
        assert!(refused(&[(field::LOOPS, 1)]));
        assert!(with(&[(field::LOOPS, 1), (field::ENDS, 1)]).is_ok());
        assert!(with(&[(field::DELETING, 1), (field::STALE, 1)]).is_ok());
        assert!(refused(&[(field::STALE, 2)]));
    }
}
