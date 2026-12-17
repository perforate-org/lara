//! The node table: where each node's record lies.
//!
//! Node records are [`RECORD`] bytes, [`PER_PAGE`] to a node page, in node id order. The table is
//! two levels of pages of little-endian `u32` page numbers: up to [`ROOTS`] root pages, which the
//! header names, each list up to [`ROOT_FANOUT`] table pages, and each table page lists up to
//! [`FANOUT`] node pages, in order. A root page is taken only once the table pages before fill
//! the roots before. The store keeps a copy of both levels in the heap, read when it opens, so
//! finding a record reads no table page.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): `Nodes::wf` says the table holds the token of each root,
//! table and node page, the header, root and table pages list what the heap copy does, and there
//! are as many root, table and node pages as the nodes need. [`Nodes::add_run`] keeps it.

use super::bytes::Bytes;
use super::claims::Claims;
use super::header::{Header, PAGE, field};
#[cfg(verus_keep_ghost)]
use super::header::FIELDS;
use super::pages::{MAX_PAGES, PAGE_LEN, PageId, Pages};
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u32_bytes, u32_of};
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

#[cfg(verus_keep_ghost)]
use super::span::{Span, agrees, gather_all, lemma_written_inside, lemma_written_outside, range, reach, take, written};
#[cfg(verus_keep_ghost)]
use vstd::resource::map::GhostSubmap;

/// Bytes of a node record: 24 of edge heads ([`crate::record`]), then 8 for node labels.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const RECORD: u64 = 32;

/// Node records per node page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const PER_PAGE: u64 = 128;
const _: () = assert!(PER_PAGE == PAGE / RECORD);

/// [`RECORD`] as a length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const RECORD_LEN: usize = 32;
const _: () = assert!(RECORD < 256 && RECORD_LEN.to_le_bytes()[0] == RECORD.to_le_bytes()[0]);

/// Entries per table page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const FANOUT: u64 = 1024;

/// Entries per root page.
#[cfg(not(test))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const ROOT_FANOUT: u64 = 1024;

/// Entries per root page: two in tests, so that a test reaches past the first root page.
#[cfg(test)]
pub(crate) const ROOT_FANOUT: u64 = 2;

/// Root pages at most: the header names each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const ROOTS: u64 = 32;

/// Nodes past which ids do not reach.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX_NODES: u64 = 0xFFFF_FFFF;

// Every entry of every root and table page names a page before the table runs out of roots.
#[cfg(not(test))]
const _: () = assert!(MAX_NODES <= ROOTS * ROOT_FANOUT * FANOUT * PER_PAGE);

/// The node table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Nodes {
    /// How many nodes there are.
    count: u64,
    /// The root pages, in order.
    roots: Vec<PageId>,
    /// The table pages, in order.
    tables: Vec<PageId>,
    /// The node pages, in order.
    pages: Vec<PageId>,
    /// The token of each root page, by position.
    #[cfg(verus_keep_ghost)]
    root_spans: Tracked<Map<int, Span>>,
    /// The token of each table page, by position.
    #[cfg(verus_keep_ghost)]
    table_spans: Tracked<Map<int, Span>>,
    /// The token of each node page, by position.
    #[cfg(verus_keep_ghost)]
    page_spans: Tracked<Map<int, Span>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// A record of zeros: what a new node's record holds, and every record past the last node's in
/// its page.
pub(crate) open spec fn blank() -> Seq<u8> {
    Seq::new(RECORD as nat, |_i: int| 0u8)
}

/// Entry `k` of a root or table page whose token is `span`.
pub(crate) open spec fn entry(span: Span, k: int) -> u32 {
    u32_of(span.bytes().subrange(4 * k, 4 * k + 4))
}

/// Pages `ids` from the `k`-th on are pages of the memory past the header, at most
/// [`MAX_PAGES`], distinct, none of whose units is taken in `claims`.
#[verifier::opaque]
pub(crate) open spec fn untaken(claims: Claims, ids: Seq<nat>, k: int) -> bool {
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> 0 < #[trigger] ids[i] <= MAX_PAGES && ids[i] * PAGE + PAGE <= claims.len()
    &&& forall|i: int, u: int| #![trigger ids[i], claims.taken(u)]
        k <= i < ids.len() && ids[i] * 256 <= u < ids[i] * 256 + 256 ==> !claims.taken(u)
}

/// What `untaken` says of page `i`, and of it and page `j`.
proof fn lemma_untaken(claims: Claims, ids: Seq<nat>, k: int, i: int, j: int)
    requires
        untaken(claims, ids, k),
        0 <= i < ids.len(),
        0 <= j < ids.len(),
    ensures
        0 < ids[i] <= MAX_PAGES,
        ids[i] * PAGE + PAGE <= claims.len(),
        (ids[i] * PAGE) / 16 == ids[i] * 256,
        (ids[i] * PAGE + PAGE) / 16 == ids[i] * 256 + 256,
        k <= i ==> forall|u: int| ids[i] * 256 <= u < ids[i] * 256 + 256 ==> !#[trigger] claims.taken(u),
        i != j ==> ids[i] != ids[j],
{
    reveal(untaken);
    let n = ids[i];
    assert((n * PAGE) / 16 == n * 256 && (n * PAGE + PAGE) / 16 == n * 256 + 256) by (nonlinear_arith);
}

/// Taking page `k` of `ids`, and no unit outside it, leaves the pages after it untaken.
proof fn lemma_untaken_on(claims: Claims, before: Claims, ids: Seq<nat>, k: int)
    requires
        untaken(before, ids, k),
        0 <= k < ids.len(),
        claims.len() == before.len(),
        forall|u: int| 0 <= u < before.len() / 16 && #[trigger] claims.taken(u) ==> before.taken(u)
            || ids[k] * 256 <= u < ids[k] * 256 + 256,
    ensures
        untaken(claims, ids, k + 1),
{
    reveal(untaken);
    assert forall|i: int, u: int| #![trigger ids[i], claims.taken(u)]
        k + 1 <= i < ids.len() && ids[i] * 256 <= u < ids[i] * 256 + 256 implies !claims.taken(u) by {
        assert(ids[i] != ids[k]);
        assert(u < before.len() / 16) by (nonlinear_arith)
            requires u < ids[i] * 256 + 256, ids[i] * 4096 + 4096 <= before.len();
        assert(!before.taken(u));
    }
}

/// The pages `list` names, by number.
pub(crate) open spec fn ids_of(list: Seq<PageId>) -> Seq<nat> {
    list.map_values(|p: PageId| p.id())
}

/// Pages `parents`, `fanout` entries each, list pages `want` in `contents`.
pub(crate) open spec fn listed(want: Seq<nat>, parents: Seq<nat>, fanout: int, contents: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < want.len() ==> {
        let at = parents[j / fanout] * PAGE + 4 * (j % fanout);
        u32_of(contents.subrange(at, at + 4)) == #[trigger] want[j]
    }
}

/// None of the pages `ids` is taken in `claims` once what it took since `before` lies only in
/// the pages of `list`, none of them one of `ids`.
proof fn lemma_untaken_after(claims: Claims, before: Claims, list: Seq<PageId>, ids: Seq<nat>)
    requires
        untaken(before, ids, 0),
        claims.len() == before.len(),
        took_only(claims, before, list),
        forall|i: int, j: int| 0 <= i < ids.len() && 0 <= j < list.len() ==> #[trigger] ids[i] != #[trigger] list[j].id(),
    ensures
        untaken(claims, ids, 0),
{
    reveal(untaken);
    assert forall|i: int, u: int| #![trigger ids[i], claims.taken(u)]
        0 <= i < ids.len() && ids[i] * 256 <= u < ids[i] * 256 + 256 implies !claims.taken(u) by {
        assert(u < before.len() / 16) by (nonlinear_arith)
            requires u < ids[i] * 256 + 256, ids[i] * 4096 + 4096 <= before.len();
        if in_pages(list, u) {
            reveal(in_pages);
            let j = choose|j: int| 0 <= j < list.len() && #[trigger] list[j].id() * 256 <= u < list[j].id() * 256 + 256;
            assert(ids[i] != list[j].id());
            assert(false) by (nonlinear_arith)
                requires ids[i] != list[j].id(), ids[i] * 256 <= u < ids[i] * 256 + 256,
                    list[j].id() * 256 <= u < list[j].id() * 256 + 256;
        }
    }
}

/// The records past the `count`th in its page, the last of `pages`, hold zeros in `contents`.
pub(crate) open spec fn blank_left(count: nat, pages: Seq<nat>, contents: Seq<u8>) -> bool {
    pages.len() > 0 && count % PER_PAGE as nat != 0 ==> forall|x: int| (count % PER_PAGE as nat) * RECORD <= x < PAGE
        ==> #[trigger] contents[pages.last() * PAGE + x] == 0
}

/// Pages of two levels of the table share no page.
pub(crate) open spec fn apart(a: Seq<nat>, b: Seq<nat>) -> bool {
    forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() ==> #[trigger] a[i] != #[trigger] b[j]
}

/// What [`Nodes::check`] needs to read the table a store left in `contents` under `header`: its
/// root, table and node pages, `model`, as many as its count needs, each level listing the next,
/// the records past the count blank, no page twice, and none taken in `claims`.
pub(crate) open spec fn left(model: (Seq<nat>, Seq<nat>, Seq<nat>), header: &Header, contents: Seq<u8>, claims: Claims) -> bool {
    let (roots, tables, pages) = model;
    let count = header.value(field::NODES as int);
    &&& count <= MAX_NODES
    &&& count <= pages.len() * PER_PAGE < count + PER_PAGE
    &&& pages.len() <= tables.len() * FANOUT < pages.len() + FANOUT
    &&& tables.len() <= roots.len() * ROOT_FANOUT < tables.len() + ROOT_FANOUT
    &&& forall|i: int| 0 <= i < roots.len() ==> #[trigger] header.value(field::NODE_ROOTS + i) == roots[i]
    &&& listed(tables, roots, ROOT_FANOUT as int, contents)
    &&& listed(pages, tables, FANOUT as int, contents)
    &&& blank_left(count as nat, pages, contents)
    &&& untaken(claims, roots, 0)
    &&& untaken(claims, tables, 0)
    &&& untaken(claims, pages, 0)
    &&& apart(roots, tables)
    &&& apart(roots, pages)
    &&& apart(tables, pages)
}

/// Unit `u` lies in a page of the table `model` names.
pub(crate) open spec fn unit(model: (Seq<nat>, Seq<nat>, Seq<nat>), u: int) -> bool {
    &&& u >= 0
    &&& {
        ||| model.0.contains((u / 256) as nat)
        ||| model.1.contains((u / 256) as nat)
        ||| model.2.contains((u / 256) as nat)
    }
}

/// The pages `ids` stay untaken while `claims` takes no unit of theirs.
proof fn lemma_untaken_kept(ids: Seq<nat>, before: Claims, after: Claims)
    requires
        untaken(before, ids, 0),
        after.len() == before.len(),
        forall|u: int| 0 <= u < before.len() / 16 && #[trigger] after.taken(u) && ids.contains((u / 256) as nat) ==> before.taken(u),
    ensures
        untaken(after, ids, 0),
{
    reveal(untaken);
    assert forall|i: int, u: int| #![trigger ids[i], after.taken(u)]
        0 <= i < ids.len() && ids[i] * 256 <= u < ids[i] * 256 + 256 implies !after.taken(u) by {
        assert(u < before.len() / 16 && u / 256 == ids[i]) by (nonlinear_arith)
            requires ids[i] * 256 <= u < ids[i] * 256 + 256, ids[i] * 4096 + 4096 <= before.len();
        assert(ids.contains((u / 256) as nat));
        assert(!before.taken(u));
    }
}

/// What a store left of its table is still there to read once `after` took only units outside
/// its pages.
pub(crate) proof fn lemma_left_kept(model: (Seq<nat>, Seq<nat>, Seq<nat>), header: &Header, contents: Seq<u8>, before: Claims, after: Claims)
    requires
        left(model, header, contents, before),
        after.len() == before.len(),
        forall|u: int| 0 <= u < before.len() / 16 && #[trigger] after.taken(u) && unit(model, u) ==> before.taken(u),
    ensures
        left(model, header, contents, after),
{
    lemma_untaken_kept(model.0, before, after);
    lemma_untaken_kept(model.1, before, after);
    lemma_untaken_kept(model.2, before, after);
}

/// A unit lies in one of the pages `list` exactly when its page is one of them.
proof fn lemma_in_pages(list: Seq<PageId>, u: int)
    requires
        u >= 0,
    ensures
        in_pages(list, u) == ids_of(list).contains((u / 256) as nat),
{
    reveal(in_pages);
    if in_pages(list, u) {
        let i = choose|i: int| 0 <= i < list.len() && #[trigger] list[i].id() * 256 <= u < list[i].id() * 256 + 256;
        assert(u / 256 == list[i].id()) by (nonlinear_arith)
            requires list[i].id() * 256 <= u < list[i].id() * 256 + 256;
        assert(ids_of(list)[i] == list[i].id());
    }
    if ids_of(list).contains((u / 256) as nat) {
        let i = choose|i: int| 0 <= i < ids_of(list).len() && ids_of(list)[i] == (u / 256) as nat;
        assert(list[i].id() * 256 <= u < list[i].id() * 256 + 256) by (nonlinear_arith)
            requires list[i].id() == u / 256, u >= 0;
    }
}

/// Only one multiple of `k` lies in `[a, a + k)`.
proof fn lemma_one_multiple(a: int, k: int, x: int, y: int)
    requires
        k > 0,
        x >= 0,
        y >= 0,
        a <= x * k < a + k,
        a <= y * k < a + k,
    ensures
        x == y,
{
    assert(x == y) by (nonlinear_arith)
        requires k > 0, x >= 0, y >= 0, a <= x * k < a + k, a <= y * k < a + k;
}

/// Pages of `list` named `ids_of(list) == ids` are not of `other` when `ids` are apart from it.
proof fn lemma_apart_of(list: Seq<PageId>, ids: Seq<nat>, other: Seq<nat>)
    requires
        ids_of(list) == ids,
        apart(other, ids) || apart(ids, other),
    ensures
        forall|i: int, j: int| 0 <= i < other.len() && 0 <= j < list.len() ==> #[trigger] other[i] != #[trigger] list[j].id(),
{
    assert forall|i: int, j: int| 0 <= i < other.len() && 0 <= j < list.len() implies #[trigger] other[i] != #[trigger] list[j].id() by {
        assert(ids[j] == list[j].id());
    }
}

/// Unit `u` lies in one of the pages `list`.
#[verifier::opaque]
pub(crate) open spec fn in_pages(list: Seq<PageId>, u: int) -> bool {
    exists|i: int| 0 <= i < list.len() && #[trigger] list[i].id() * 256 <= u < list[i].id() * 256 + 256
}

/// What `claims` took since `start` lies in the pages of `list`.
spec fn took_only(claims: Claims, start: Claims, list: Seq<PageId>) -> bool {
    forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u) ==> start.taken(u) || in_pages(list, u)
}

/// Taking page `p` after `list` took only the pages of `list` and `p`.
proof fn lemma_took_more(claims: Claims, before: Claims, start: Claims, list: Seq<PageId>, p: PageId)
    requires
        took_only(before, start, list),
        forall|u: int| 0 <= u < before.len() / 16 && #[trigger] claims.taken(u) ==> before.taken(u)
            || p.id() * 256 <= u < p.id() * 256 + 256,
        before.len() == start.len(),
    ensures
        took_only(claims, start, list.push(p)),
{
    reveal(in_pages);
    let l2 = list.push(p);
    assert(l2[list.len() as int] == p);
    assert forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u) implies start.taken(u) || in_pages(l2, u) by {
        if !before.taken(u) {
            assert(l2[list.len() as int].id() * 256 <= u < l2[list.len() as int].id() * 256 + 256);
        } else if !start.taken(u) {
            let i = choose|i: int| 0 <= i < list.len() && #[trigger] list[i].id() * 256 <= u < list[i].id() * 256 + 256;
            assert(l2[i] == list[i]);
        }
    }
}

/// `spans` holds the token of each of `list`'s pages, by position.
pub(crate) open spec fn held(spans: Map<int, Span>, list: Seq<PageId>, id: Loc) -> bool {
    forall|j: int| 0 <= j < list.len() ==> {
        &&& #[trigger] spans.contains_key(j)
        &&& spans[j].id() == id
        &&& spans[j].start() == list[j].id() * PAGE
        &&& spans[j].bytes().len() == PAGE
    }
}

/// The pages whose tokens `spans` holds, `fanout` entries each, list `list`'s pages in order.
pub(crate) open spec fn lists(spans: Map<int, Span>, fanout: int, list: Seq<PageId>) -> bool {
    forall|t: int, k: int| 0 <= t && 0 <= k < fanout && t * fanout + k < list.len()
        ==> #[trigger] entry(spans[t], k) == list[t * fanout + k].id()
}

/// `header` names `roots` as the root pages.
pub(crate) open spec fn named(header: &Header, roots: Seq<PageId>) -> bool {
    forall|r: int| 0 <= r < roots.len() ==> #[trigger] header.value(field::NODE_ROOTS + r) == roots[r].id()
}

/// The positions `[0, n)`, in order.
pub(crate) open spec fn places(n: nat) -> Seq<int> {
    Seq::new(n, |j: int| j)
}

/// Pages `ids` are distinct pages past the header, each at most [`MAX_PAGES`].
pub(crate) open spec fn numbered(ids: Seq<nat>) -> bool {
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> 0 < #[trigger] ids[i] <= MAX_PAGES
}

/// Pages `ids` lie within a memory of `len` bytes.
pub(crate) open spec fn within(ids: Seq<nat>, len: nat) -> bool {
    forall|i: int| 0 <= i < ids.len() ==> #[trigger] ids[i] * PAGE + PAGE <= len
}

/// What the table `model` is under `header`, whatever memory holds it: as many pages of each
/// level as its count needs, the roots the header names, no page twice.
pub(crate) open spec fn shaped(model: (Seq<nat>, Seq<nat>, Seq<nat>), header: &Header) -> bool {
    let (roots, tables, pages) = model;
    let count = header.value(field::NODES as int);
    &&& count <= MAX_NODES
    &&& count <= pages.len() * PER_PAGE < count + PER_PAGE
    &&& pages.len() <= tables.len() * FANOUT < pages.len() + FANOUT
    &&& tables.len() <= roots.len() * ROOT_FANOUT < tables.len() + ROOT_FANOUT
    &&& roots.len() <= ROOTS
    &&& forall|i: int| 0 <= i < roots.len() ==> #[trigger] header.value(field::NODE_ROOTS + i) == roots[i]
    &&& numbered(roots)
    &&& numbered(tables)
    &&& numbered(pages)
    &&& apart(roots, tables)
    &&& apart(roots, pages)
    &&& apart(tables, pages)
}

/// What memory bytes `contents` hold of the table `model` under `header`: each level listing
/// the next, the records past the count blank, every page within.
pub(crate) open spec fn laid_in(model: (Seq<nat>, Seq<nat>, Seq<nat>), header: &Header, contents: Seq<u8>) -> bool {
    let (roots, tables, pages) = model;
    &&& listed(tables, roots, ROOT_FANOUT as int, contents)
    &&& listed(pages, tables, FANOUT as int, contents)
    &&& blank_left(header.value(field::NODES as int) as nat, pages, contents)
    &&& within(roots, contents.len())
    &&& within(tables, contents.len())
    &&& within(pages, contents.len())
}

/// What the table is under a header is what it is under any header of the same fields.
pub(crate) proof fn lemma_same_fields(model: (Seq<nat>, Seq<nat>, Seq<nat>), a: &Header, b: &Header, contents: Seq<u8>)
    requires
        forall|f: int| 0 <= f < FIELDS ==> #[trigger] a.value(f) == b.value(f),
        shaped(model, a),
        laid_in(model, a, contents),
    ensures
        shaped(model, b),
        laid_in(model, b, contents),
{
    assert(a.value(field::NODES as int) == b.value(field::NODES as int));
    assert forall|i: int| 0 <= i < model.0.len() implies #[trigger] b.value(field::NODE_ROOTS + i) == model.0[i] by {
        assert(a.value(field::NODE_ROOTS + i) == b.value(field::NODE_ROOTS + i));
    }
}

/// The pages `ids`, distinct and past the header within the memory, are untaken by claims that
/// took nothing past page 0.
proof fn lemma_untaken_fresh(ids: Seq<nat>, claims: Claims)
    requires
        numbered(ids),
        within(ids, claims.len()),
        forall|u: int| 0 <= u < claims.len() / 16 && #[trigger] claims.taken(u) ==> u < 256,
    ensures
        untaken(claims, ids, 0),
{
    reveal(untaken);
    assert forall|i: int, u: int| #![trigger ids[i], claims.taken(u)]
        0 <= i < ids.len() && ids[i] * 256 <= u < ids[i] * 256 + 256 implies !claims.taken(u) by {
        assert(u < claims.len() / 16 && u >= 256) by (nonlinear_arith)
            requires ids[i] * 256 <= u < ids[i] * 256 + 256, ids[i] * 4096 + 4096 <= claims.len(), ids[i] > 0;
    }
}

/// What the table left is there to read by claims that took nothing past page 0.
pub(crate) proof fn lemma_left_fresh(model: (Seq<nat>, Seq<nat>, Seq<nat>), header: &Header, contents: Seq<u8>, claims: Claims)
    requires
        shaped(model, header),
        laid_in(model, header, contents),
        claims.len() == contents.len(),
        forall|u: int| 0 <= u < claims.len() / 16 && #[trigger] claims.taken(u) ==> u < 256,
    ensures
        left(model, header, contents, claims),
{
    lemma_untaken_fresh(model.0, claims);
    lemma_untaken_fresh(model.1, claims);
    lemma_untaken_fresh(model.2, claims);
}

/// What gathering the tokens `spans` of the pages `list`, at positions `places`, from `before`
/// to `after` tells: the pages are distinct and past the header when `before` held address 0,
/// each unit of theirs is new in `after`, and `after` holds their bytes.
proof fn lemma_level(spans: Map<int, Span>, list: Seq<PageId>, id: Loc, before: Map<nat, u8>, after: Map<nat, u8>)
    requires
        held(spans, list, id),
        before.dom().contains(0),
        forall|i: int| 0 <= i < list.len() ==> before.dom().disjoint(#[trigger] reach(spans, places(list.len())[i])),
        forall|i: int, j: int| 0 <= i < j < list.len()
            ==> #[trigger] reach(spans, places(list.len())[i]).disjoint(#[trigger] reach(spans, places(list.len())[j])),
        forall|i: int, a: nat| 0 <= i < list.len() && #[trigger] reach(spans, places(list.len())[i]).contains(a)
            ==> after.dom().contains(a) && after[a] == spans[places(list.len())[i]].bytes()[a - spans[places(list.len())[i]].start()],
    ensures
        numbered(ids_of(list)),
        forall|u: int| 0 <= u && #[trigger] ids_of(list).contains((u / 256) as nat)
            ==> after.dom().contains((16 * u) as nat) && !before.dom().contains((16 * u) as nat),
        forall|j: int, k: int| 0 <= j < list.len() && 0 <= k < PAGE
            ==> #[trigger] after.dom().contains((list[j].id() * PAGE + k) as nat),
        forall|j: int, k: int| #![trigger spans[j].bytes()[k]] 0 <= j < list.len() && 0 <= k < PAGE
            ==> after[(list[j].id() * PAGE + k) as nat] == spans[j].bytes()[k],
{
    let n = list.len();
    assert forall|i: int| 0 <= i < n implies #[trigger] reach(spans, places(n)[i]) == range((list[i].id() * PAGE) as nat, PAGE as nat) by {
        assert(places(n)[i] == i);
        assert(spans.contains_key(i));
    }
    let ids = ids_of(list);
    assert forall|i: int| 0 <= i < n implies 0 < #[trigger] ids[i] <= MAX_PAGES by {
        assert(reach(spans, places(n)[i]).contains((list[i].id() * PAGE) as nat));
        assert(before.dom().disjoint(reach(spans, places(n)[i])));
        assert(!before.dom().contains((list[i].id() * PAGE) as nat));
        list[i].lemma_fits();
    }
    assert(ids.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < j < n implies ids[i] != ids[j] by {
            assert(reach(spans, places(n)[i]).contains((list[i].id() * PAGE) as nat));
            assert(reach(spans, places(n)[i]).disjoint(reach(spans, places(n)[j])));
            if ids[i] == ids[j] {
                assert(reach(spans, places(n)[j]).contains((list[i].id() * PAGE) as nat));
            }
        }
    }
    assert forall|u: int| 0 <= u && #[trigger] ids.contains((u / 256) as nat)
        implies after.dom().contains((16 * u) as nat) && !before.dom().contains((16 * u) as nat) by {
        let i = choose|i: int| 0 <= i < n && ids[i] == (u / 256) as nat;
        assert(list[i].id() * PAGE <= 16 * u < list[i].id() * PAGE + PAGE) by (nonlinear_arith)
            requires list[i].id() == u / 256, u >= 0;
        assert(reach(spans, places(n)[i]).contains((16 * u) as nat));
        assert(before.dom().disjoint(reach(spans, places(n)[i])));
    }
    assert forall|j: int, k: int| 0 <= j < n && 0 <= k < PAGE implies {
        &&& #[trigger] after.dom().contains((list[j].id() * PAGE + k) as nat)
        &&& after[(list[j].id() * PAGE + k) as nat] == spans[j].bytes()[k]
    } by {
        let a = (list[j].id() * PAGE + k) as nat;
        assert(places(n)[j] == j);
        assert(spans.contains_key(j));
        assert(reach(spans, places(n)[j]).contains(a));
        assert(a - spans[places(n)[j]].start() == k);
        assert(after.dom().contains(a));
        assert(after[a] == spans[places(n)[j]].bytes()[a - spans[places(n)[j]].start()]);
    }
    assert forall|j: int, k: int| #![trigger spans[j].bytes()[k]] 0 <= j < n && 0 <= k < PAGE
        implies after[(list[j].id() * PAGE + k) as nat] == spans[j].bytes()[k] by {
        let a = (list[j].id() * PAGE + k) as nat;
        assert(places(n)[j] == j);
        assert(spans.contains_key(j));
        assert(reach(spans, places(n)[j]).contains(a));
        assert(a - spans[places(n)[j]].start() == k);
        assert(after.dom().contains(a));
        assert(after[a] == spans[places(n)[j]].bytes()[a - spans[places(n)[j]].start()]);
    }
}

/// Pages `a`, whose units `mid` holds, and pages `b`, none of whose units it holds, share no
/// page.
proof fn lemma_apart_levels(a: Seq<nat>, b: Seq<nat>, mid: Map<nat, u8>)
    requires
        forall|v: int| 0 <= v && #[trigger] a.contains((v / 256) as nat) ==> mid.dom().contains((16 * v) as nat),
        forall|v: int| 0 <= v && #[trigger] b.contains((v / 256) as nat) ==> !mid.dom().contains((16 * v) as nat),
    ensures
        apart(a, b),
{
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() implies #[trigger] a[i] != #[trigger] b[j] by {
        let v: int = b[j] as int * 256;
        assert(v >= 0 && v / 256 == b[j]) by (nonlinear_arith) requires v == b[j] * 256, b[j] >= 0;
        assert(b.contains((v / 256) as nat));
        assert(!mid.dom().contains((16 * v) as nat));
        if a[i] == b[j] {
            assert(a.contains((v / 256) as nat));
            assert(mid.dom().contains((16 * v) as nat));
        }
    }
}

/// Pages `want`, listed by the pages whose tokens `spans` holds, are listed in any memory that
/// holds what those tokens do.
proof fn lemma_listed(spans: Map<int, Span>, parents: Seq<PageId>, fanout: int, want: Seq<PageId>, contents: Seq<u8>)
    requires
        0 < fanout <= 1024,
        lists(spans, fanout, want),
        forall|j: int| 0 <= j < parents.len() ==> #[trigger] spans[j].bytes().len() == PAGE,
        want.len() <= parents.len() * fanout,
        forall|j: int, k: int| 0 <= j < parents.len() && 0 <= k < PAGE
            ==> #[trigger] contents[parents[j].id() * PAGE + k] == spans[j].bytes()[k],
        forall|j: int| 0 <= j < parents.len() ==> #[trigger] parents[j].id() * PAGE + PAGE <= contents.len(),
    ensures
        listed(ids_of(want), ids_of(parents), fanout, contents),
{
    assert forall|j: int| 0 <= j < want.len() implies {
        let at = ids_of(parents)[j / fanout] * PAGE + 4 * (j % fanout);
        u32_of(contents.subrange(at, at + 4)) == #[trigger] ids_of(want)[j]
    } by {
        let (t, k) = (j / fanout, j % fanout);
        assert(t * fanout + k == j && 0 <= k < fanout && 0 <= t < parents.len()) by (nonlinear_arith)
            requires t == j / fanout, k == j % fanout, 0 <= j < want.len(), want.len() <= parents.len() * fanout, fanout > 0;
        assert(entry(spans[t], k) == want[j].id());
        let at = parents[t].id() * PAGE + 4 * k;
        assert(contents.subrange(at, at + 4) =~= spans[t].bytes().subrange(4 * k, 4 * k + 4)) by {
            assert forall|x: int| 0 <= x < 4 implies #[trigger] contents.subrange(at, at + 4)[x]
                == spans[t].bytes().subrange(4 * k, 4 * k + 4)[x] by {
                assert(contents[parents[t].id() * PAGE + (4 * k + x)] == spans[t].bytes()[4 * k + x]);
            }
        }
    }
}

/// The record at position `i` of the node pages whose tokens `spans` holds.
pub(crate) open spec fn record_of(spans: Map<int, Span>, i: int) -> Seq<u8> {
    let at = (i % PER_PAGE as int) * RECORD as int;
    spans[i / PER_PAGE as int].bytes().subrange(at, at + RECORD as int)
}

/// The records past the `count`th, blank in the tokens `spans` of node pages `pages`, are blank
/// in any memory that holds what those tokens do.
proof fn lemma_blank(spans: Map<int, Span>, pages: Seq<PageId>, count: nat, contents: Seq<u8>)
    requires
        count <= pages.len() * PER_PAGE < count + PER_PAGE,
        forall|i: int| count <= i < pages.len() * PER_PAGE ==> #[trigger] record_of(spans, i) == blank(),
        forall|j: int| 0 <= j < pages.len() ==> #[trigger] spans[j].bytes().len() == PAGE,
        forall|j: int, k: int| 0 <= j < pages.len() && 0 <= k < PAGE
            ==> #[trigger] contents[pages[j].id() * PAGE + k] == spans[j].bytes()[k],
    ensures
        blank_left(count, ids_of(pages), contents),
{
    let n = pages.len() as int;
    if n > 0 && count % PER_PAGE as nat != 0 {
        assert forall|x: int| (count % PER_PAGE as nat) * RECORD <= x < PAGE
            implies #[trigger] contents[ids_of(pages).last() * PAGE + x] == 0 by {
            let i = (n - 1) * 128 + x / 32;
            assert(count <= i < n * 128 && i / 128 == n - 1 && i % 128 == x / 32
                && (x / 32) * 32 + x % 32 == x && 0 <= x % 32 < 32) by (nonlinear_arith)
                requires count <= n * 128 < count + 128, count % 128 != 0, (count % 128) * 32 <= x < 4096,
                    i == (n - 1) * 128 + x / 32, n > 0;
            assert(record_of(spans, i) == blank());
            assert(record_of(spans, i)[x % 32] == 0);
            assert(contents[pages[n - 1].id() * PAGE + x] == spans[n - 1].bytes()[x]);
        }
    }
}

impl Nodes {
    /// The root, table and node pages, by number.
    pub(crate) closed spec fn model(&self) -> (Seq<nat>, Seq<nat>, Seq<nat>) {
        (ids_of(self.roots@), ids_of(self.tables@), ids_of(self.pages@))
    }

    /// Whether unit `u` lies in a page of the table.
    pub(crate) closed spec fn holds_unit(&self, u: int) -> bool {
        in_pages(self.roots@, u) || in_pages(self.tables@, u) || in_pages(self.pages@, u)
    }

    /// Gives the token of every page of the table to `into`, which held none of their bytes
    /// but held address 0. What the table is shows in its model, and any memory holding what
    /// `into` then holds holds the table.
    #[verifier::spinoff_prover]
    pub(crate) proof fn gather(tracked self, header: &Header, tracked into: &mut GhostSubmap<nat, u8>)
        requires
            self.wf(header),
            self.settled(),
            old(into).id() == header.id(),
            old(into)@.dom().contains(0),
        ensures
            final(into).id() == old(into).id(),
            forall|a: nat| #[trigger] old(into)@.dom().contains(a)
                ==> final(into)@.dom().contains(a) && final(into)@[a] == old(into)@[a],
            forall|u: int| #[trigger] unit(self.model(), u)
                ==> final(into)@.dom().contains((16 * u) as nat) && !old(into)@.dom().contains((16 * u) as nat),
            shaped(self.model(), header),
            forall|contents: Seq<u8>| agrees(final(into)@, contents) ==> #[trigger] laid_in(self.model(), header, contents),
    {
        let ghost (roots, tables, pages) = (self.roots@, self.tables@, self.pages@);
        let ghost (rs, ts, ps) = (self.root_spans@, self.table_spans@, self.page_spans@);
        let ghost (model, count, id) = (self.model(), self.count as nat, header.id());
        assert forall|i: int| count <= i < pages.len() * PER_PAGE implies #[trigger] record_of(ps, i) == blank() by {
            assert(self.record_bytes(i) == blank());
        }
        let ghost first = into@;
        let tracked Nodes { root_spans, table_spans, page_spans, .. } = self;
        let tracked root_spans = root_spans.get();
        let tracked table_spans = table_spans.get();
        let tracked page_spans = page_spans.get();
        assert(places(roots.len()).no_duplicates());
        assert(places(tables.len()).no_duplicates());
        assert(places(pages.len()).no_duplicates());
        assert forall|i: int| 0 <= i < roots.len() implies #[trigger] rs.contains_key(places(roots.len())[i]) && rs[places(roots.len())[i]].id() == id by {
            assert(places(roots.len())[i] == i);
        }
        assert forall|i: int| 0 <= i < tables.len() implies #[trigger] ts.contains_key(places(tables.len())[i]) && ts[places(tables.len())[i]].id() == id by {
            assert(places(tables.len())[i] == i);
        }
        assert forall|i: int| 0 <= i < pages.len() implies #[trigger] ps.contains_key(places(pages.len())[i]) && ps[places(pages.len())[i]].id() == id by {
            assert(places(pages.len())[i] == i);
        }
        gather_all(root_spans, places(roots.len()), into);
        let ghost one = into@;
        gather_all(table_spans, places(tables.len()), into);
        let ghost two = into@;
        gather_all(page_spans, places(pages.len()), into);
        let ghost three = into@;
        lemma_level(rs, roots, id, first, one);
        lemma_level(ts, tables, id, one, two);
        lemma_level(ps, pages, id, two, three);
        lemma_apart_levels(model.0, model.1, one);
        lemma_apart_levels(model.0, model.2, two);
        lemma_apart_levels(model.1, model.2, two);
        assert forall|u: int| #[trigger] unit(model, u)
            implies three.dom().contains((16 * u) as nat) && !first.dom().contains((16 * u) as nat) by {
            if model.0.contains((u / 256) as nat) {
            } else if model.1.contains((u / 256) as nat) {
            } else {
            }
        }
        assert forall|contents: Seq<u8>| agrees(three, contents) implies #[trigger] laid_in(model, header, contents) by {
            assert forall|j: int, k: int| 0 <= j < roots.len() && 0 <= k < PAGE
                implies #[trigger] contents[roots[j].id() * PAGE + k] == rs[j].bytes()[k] by {
                let a = (roots[j].id() * PAGE + k) as nat;
                assert(rs.contains_key(j));
                assert(one.dom().contains(a));
                assert(one[a] == rs[j].bytes()[k]);
                assert(two.dom().contains(a) && two[a] == one[a]);
                assert(three.dom().contains(a) && three[a] == two[a]);
            }
            assert forall|j: int, k: int| 0 <= j < tables.len() && 0 <= k < PAGE
                implies #[trigger] contents[tables[j].id() * PAGE + k] == ts[j].bytes()[k] by {
                let a = (tables[j].id() * PAGE + k) as nat;
                assert(ts.contains_key(j));
                assert(two.dom().contains(a));
                assert(two[a] == ts[j].bytes()[k]);
                assert(three.dom().contains(a) && three[a] == two[a]);
            }
            assert forall|j: int, k: int| 0 <= j < pages.len() && 0 <= k < PAGE
                implies #[trigger] contents[pages[j].id() * PAGE + k] == ps[j].bytes()[k] by {
                let a = (pages[j].id() * PAGE + k) as nat;
                assert(ps.contains_key(j));
                assert(three.dom().contains(a));
                assert(three[a] == ps[j].bytes()[k]);
            }
            assert forall|j: int| 0 <= j < roots.len() implies #[trigger] roots[j].id() * PAGE + PAGE <= contents.len() by {
                assert(rs.contains_key(j));
                assert(one.dom().contains((roots[j].id() * PAGE + 4095) as nat));
                assert(two.dom().contains((roots[j].id() * PAGE + 4095) as nat));
                assert(three.dom().contains((roots[j].id() * PAGE + 4095) as nat));
            }
            assert forall|j: int| 0 <= j < tables.len() implies #[trigger] tables[j].id() * PAGE + PAGE <= contents.len() by {
                assert(ts.contains_key(j));
                assert(two.dom().contains((tables[j].id() * PAGE + 4095) as nat));
                assert(three.dom().contains((tables[j].id() * PAGE + 4095) as nat));
            }
            assert forall|j: int| 0 <= j < pages.len() implies #[trigger] pages[j].id() * PAGE + PAGE <= contents.len() by {
                assert(ps.contains_key(j));
                assert(three.dom().contains((pages[j].id() * PAGE + 4095) as nat));
            }
            assert forall|j: int| 0 <= j < roots.len() implies #[trigger] rs[j].bytes().len() == PAGE by {
                assert(rs.contains_key(j));
            }
            assert forall|j: int| 0 <= j < tables.len() implies #[trigger] ts[j].bytes().len() == PAGE by {
                assert(ts.contains_key(j));
            }
            assert forall|j: int| 0 <= j < pages.len() implies #[trigger] ps[j].bytes().len() == PAGE by {
                assert(ps.contains_key(j));
            }
            lemma_listed(rs, roots, ROOT_FANOUT as int, tables, contents);
            lemma_listed(ts, tables, FANOUT as int, pages, contents);
            lemma_blank(ps, pages, count, contents);
        }
    }

    /// A unit lies in a page of the table exactly when it lies in one its model names.
    pub(crate) proof fn lemma_holds_unit(&self, u: int)
        requires
            u >= 0,
        ensures
            self.holds_unit(u) == unit(self.model(), u),
    {
        reveal(in_pages);
        lemma_in_pages(self.roots@, u);
        lemma_in_pages(self.tables@, u);
        lemma_in_pages(self.pages@, u);
    }

    /// What a checked open took for the table's three levels, one after another, lies in its
    /// pages.
    proof fn lemma_took_three(start: Claims, a: Claims, b: Claims, c: Claims, nodes: &Nodes)
        requires
            a.len() == start.len(),
            b.len() == start.len(),
            took_only(a, start, nodes.roots@),
            took_only(b, a, nodes.tables@),
            took_only(c, b, nodes.pages@),
        ensures
            forall|u: int| 0 <= u < start.len() / 16 && #[trigger] c.taken(u) ==> start.taken(u) || nodes.holds_unit(u),
    {
    }

    /// The table agrees with its tokens, its pages and the header.
    pub(crate) closed spec fn wf(&self, header: &Header) -> bool {
        let (roots, tables, pages) = (self.roots@, self.tables@, self.pages@);
        &&& header.wf()
        &&& header.value(field::NODES as int) == self.count
        &&& self.count <= MAX_NODES
        &&& self.count <= pages.len() * PER_PAGE <= self.count + PER_PAGE
        &&& pages.len() <= tables.len() * FANOUT <= pages.len() + FANOUT
        &&& tables.len() <= roots.len() * ROOT_FANOUT <= tables.len() + ROOT_FANOUT
        &&& roots.len() <= ROOTS
        &&& named(header, roots)
        &&& held(self.root_spans@, roots, header.id())
        &&& held(self.table_spans@, tables, header.id())
        &&& held(self.page_spans@, pages, header.id())
        &&& lists(self.root_spans@, ROOT_FANOUT as int, tables)
        &&& lists(self.table_spans@, FANOUT as int, pages)
        &&& forall|i: int| self.count <= i < pages.len() * PER_PAGE ==> #[trigger] self.record_bytes(i) == blank()
    }

    /// The table stays well formed under a header whose node fields are the same.
    pub(crate) proof fn lemma_keeps(&self, a: &Header, b: &Header)
        requires
            self.wf(a),
            b.wf(),
            b.id() == a.id(),
            forall|f: int| field::NODES <= f < field::NODE_ROOTS + ROOTS ==> #[trigger] b.value(f) == a.value(f),
        ensures
            self.wf(b),
    {
        assert(b.value(field::NODES as int) == a.value(field::NODES as int));
        assert forall|r: int| 0 <= r < self.roots@.len() implies #[trigger] b.value(field::NODE_ROOTS + r)
            == self.roots@[r].id() by {
            assert(a.value(field::NODE_ROOTS + r) == self.roots@[r].id());
        }
    }

    /// After one more node, with the header changed in its node count alone, the table is well
    /// formed again.
    proof fn lemma_counted(&self, before: &Nodes, a: &Header, b: &Header)
        requires
            before.wf(a),
            b.wf(),
            b.same_but(a, field::NODES as int),
            b.value(field::NODES as int) == self.count,
            self.count > before.count,
            self.count <= self.pages@.len() * PER_PAGE,
            self.count <= MAX_NODES,
            self.roots@ == before.roots@,
            self.tables@ == before.tables@,
            self.pages@ == before.pages@,
            self.root_spans == before.root_spans,
            self.table_spans == before.table_spans,
            self.page_spans == before.page_spans,
        ensures
            self.wf(b),
    {
        let pages = self.pages@;
        assert forall|r: int| 0 <= r < self.roots@.len() implies #[trigger] b.value(field::NODE_ROOTS + r)
            == self.roots@[r].id() by {
            assert(a.value(field::NODE_ROOTS + r) == self.roots@[r].id());
        }
        assert forall|i: int| self.count <= i < pages.len() * PER_PAGE implies #[trigger] self.record_bytes(i) == blank() by {
            assert(before.record_bytes(i) == blank());
        }
    }

    /// The table has no page more than its nodes need: how many there are follows from the
    /// count, which is what lets a reopened store read them back.
    pub(crate) closed spec fn settled(&self) -> bool {
        &&& self.pages@.len() * PER_PAGE < self.count + PER_PAGE
        &&& self.tables@.len() * FANOUT < self.pages@.len() + FANOUT
        &&& self.roots@.len() * ROOT_FANOUT < self.tables@.len() + ROOT_FANOUT
    }

    /// The table's sizes are within its levels.
    pub(crate) closed spec fn bounded(&self) -> bool {
        &&& self.roots@.len() <= ROOTS
        &&& self.tables@.len() <= self.roots@.len() * ROOT_FANOUT
        &&& self.pages@.len() <= self.tables@.len() * FANOUT
        &&& self.count <= MAX_NODES
    }

    /// A well-formed table is bounded.
    pub(crate) proof fn lemma_bounded(&self, header: &Header)
        requires
            self.wf(header),
        ensures
            self.bounded(),
    {
    }

    /// Pages [`Nodes::add_run`] takes: a node page when the last is full, a table page too when
    /// the last table page is, and a root page too when the last root page is.
    pub(crate) closed spec fn spec_needs(&self) -> nat {
        if self.count == self.pages@.len() * PER_PAGE {
            if self.pages@.len() == self.tables@.len() * FANOUT {
                if self.tables@.len() == self.roots@.len() * ROOT_FANOUT { 3 } else { 2 }
            } else {
                1
            }
        } else {
            0
        }
    }

    /// Root pages the table may still take.
    pub(crate) closed spec fn spec_roots_left(&self) -> nat {
        (ROOTS - self.roots@.len()) as nat
    }

    /// A node, a table and a root page at most, and the root page one of those left.
    pub(crate) proof fn lemma_needs(&self)
        requires
            self.bounded(),
        ensures
            self.spec_needs() <= 3,
            self.spec_needs() == 3 ==> self.spec_roots_left() >= 1,
            self.spec_roots_left() <= ROOTS,
    {
        if self.spec_needs() == 3 {
            let (c, p, t, r) = (self.count as int, self.pages@.len() as int, self.tables@.len() as int, self.roots@.len() as int);
            assert(r <= 31) by (nonlinear_arith)
                requires c == p * 128, p == t * 1024, t == r * 1024, c <= 0xFFFF_FFFF, r >= 0;
        }
    }

    /// How many nodes there are.
    pub(crate) closed spec fn spec_len(&self) -> nat {
        self.count as nat
    }

    /// No table reaches past [`MAX_NODES`] nodes.
    pub(crate) proof fn lemma_most(&self, header: &Header)
        requires
            self.wf(header),
        ensures
            self.spec_len() <= MAX_NODES,
    {
    }

    /// The table names the same node pages as `other`, through the same tokens: their records
    /// lie at the same places and hold the same bytes.
    pub(crate) closed spec fn same_records(&self, other: &Nodes) -> bool {
        &&& self.count == other.count
        &&& self.pages@ == other.pages@
        &&& self.page_spans@ == other.page_spans@
    }

    /// A table names the same records as itself.
    pub(crate) proof fn lemma_same_records_refl(&self)
        ensures
            self.same_records(self),
    {
    }

    /// Naming the same records is transitive.
    pub(crate) proof fn lemma_same_records_trans(&self, mid: &Nodes, other: &Nodes)
        requires
            self.same_records(mid),
            mid.same_records(other),
        ensures
            self.same_records(other),
    {
    }

    /// Tables naming the same records place and fill them alike.
    pub(crate) proof fn lemma_same_records(&self, other: &Nodes)
        requires
            self.same_records(other),
        ensures
            self.spec_len() == other.spec_len(),
            forall|i: int| #[trigger] self.spec_record_at(i) == other.spec_record_at(i),
            forall|i: int| #[trigger] self.record_bytes(i) == other.record_bytes(i),
    {
    }
}

/// Writing entry `k` of a root or table page sets it and leaves the others.
proof fn lemma_entry_written(before: Span, after: Span, k: int, value: u32)
    requires
        0 <= k < FANOUT,
        before.bytes().len() == PAGE,
        after.start() == before.start(),
        after.bytes() == written(before.bytes(), 4 * k, u32_bytes(value)),
    ensures
        after.bytes().len() == PAGE,
        entry(after, k) == value,
        forall|i: int| 0 <= i < FANOUT && i != k ==> #[trigger] entry(after, i) == entry(before, i),
{
    lemma_u32();
    let data = u32_bytes(value);
    assert(data.len() == 4);
    lemma_written_inside(before.bytes(), 4 * k, data);
    assert forall|i: int| 0 <= i < FANOUT && i != k implies #[trigger] entry(after, i) == entry(before, i) by {
        lemma_written_outside(before.bytes(), 4 * k, data, 4 * i, 4);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Nodes {
    /// The table of a store being formatted: no nodes, and no page under it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            header.wf(),
            header.value(field::NODES as int) == 0,
        ensures
            r.wf(header),
            r.spec_len() == 0,
            r.settled(),
            r.spec_roots_left() == ROOTS,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proofs read the header")
    )]
    pub(crate) fn format(header: &Header) -> Self {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {
            root_spans: Tracked(Map::tracked_empty()),
            table_spans: Tracked(Map::tracked_empty()),
            page_spans: Tracked(Map::tracked_empty())
        }
        Self {
            count: 0,
            roots: Vec::new(),
            tables: Vec::new(),
            pages: Vec::new(),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            root_spans: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            table_spans: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            page_spans: erased!(Tracked),
        }
    }

    /// How many nodes there are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_len(),
    ))]
    pub(crate) const fn len(&self) -> u64 {
        self.count
    }

    /// Pages [`Nodes::add_run`] takes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.bounded(),
        ensures
            r == self.spec_needs(),
            r <= 3,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `u64::from(usize)`: lengths below 2^24, proved"
    )]
    pub(crate) fn needs(&self) -> u64 {
        if self.count == self.pages.len() as u64 * PER_PAGE {
            if self.pages.len() as u64 == self.tables.len() as u64 * FANOUT {
                if self.tables.len() as u64 == self.roots.len() as u64 * ROOT_FANOUT {
                    3
                } else {
                    2
                }
            } else {
                1
            }
        } else {
            0
        }
    }

    /// Root pages the table may still take.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.bounded(),
        ensures
            r == self.spec_roots_left(),
            r <= ROOTS,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `u64::from(usize)`: at most 32, proved"
    )]
    pub(crate) fn roots_left(&self) -> u64 {
        ROOTS - self.roots.len() as u64
    }

    /// Adds up to `want` nodes, as many as the page the next goes in holds, returning how many:
    /// their ids follow the number of nodes before.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            old(pages).spare() >= old(self).spec_needs(),
            1 <= want,
            old(self).spec_len() + want <= MAX_NODES,
            old(self).settled(),
        ensures
            final(self).settled(),
            final(self).wf(final(header)),
            final(header).wf(),
            final(header).named() == old(header).named(),
            final(pages).wf(final(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            final(pages).spare() + old(self).spec_needs() == old(pages).spare(),
            final(self).spec_roots_left() + (if old(self).spec_needs() == 3 { 1nat } else { 0 })
                == old(self).spec_roots_left(),
            1 <= r <= want,
            old(self).spec_needs() > 0 ==> r == want || r == PER_PAGE,
            final(self).spec_len() == old(self).spec_len() + r,
            forall|i: int| old(self).spec_len() <= i < final(self).spec_len() ==> #[trigger] final(self).record_bytes(i) == blank(),
            final(header).same_outside(old(header), 0, field::NODE_ROOTS + ROOTS),
            forall|i: int| 0 <= i < old(self).spec_len() ==> #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| 0 <= i < old(self).spec_len() ==> #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `u64::from(usize)`: lengths below 2^24, proved"
    )]
    pub(crate) fn add_run<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        want: u64,
    ) -> u64 {
        let id = self.count;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost spare = pages.spare();
            let ghost (op, ot, or) = (self.pages@.len(), self.tables@.len(), self.roots@.len());
            let ghost h0 = *header;
            assert(op <= ot * FANOUT && ot <= or * ROOT_FANOUT && or <= ROOTS);
        }
        if id == self.pages.len() as u64 * PER_PAGE {
            if self.pages.len() as u64 == self.tables.len() as u64 * FANOUT {
                if self.tables.len() as u64 == self.roots.len() as u64 * ROOT_FANOUT {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(or < ROOTS) by (nonlinear_arith)
                            requires id == op * 128, op == ot * 1024, ot == or * 1024, id + want <= 0xFFFF_FFFF, want >= 1, or <= 32;
                    }
                    self.add_root(bytes, header, pages);
                }
                self.add_table(bytes, header, pages);
            }
            self.add_page(bytes, header, pages);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *header;
            let ghost mid_bytes = *bytes;
            let ghost before = *self;
            assert(before.wf(&mid));
            assert(id < before.pages@.len() * PER_PAGE);
        }
        let room = self.pages.len() as u64 * PER_PAGE - id;
        let run = if want < room { want } else { room };
        self.count = id + run;
        header.set(bytes, field::NODES, self.count);
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(&mid, header, &mid_bytes, bytes);
            self.lemma_counted(&before, &mid, header);
            let (np, nt) = (self.pages@.len(), self.tables@.len());
            if np == op {
                assert(np * PER_PAGE < self.count + PER_PAGE);
            } else {
                assert(np == op + 1 && id == op * PER_PAGE);
                assert(np * PER_PAGE < self.count + PER_PAGE && room == PER_PAGE) by (nonlinear_arith)
                    requires np == op + 1, id == op * 128, self.count == id + run, run >= 1, room == np * 128 - id;
            }
            assert forall|i: int| id <= i < self.count implies #[trigger] self.record_bytes(i) == blank() by {
                assert(before.record_bytes(i) == blank());
                assert(self.record_bytes(i) == before.record_bytes(i));
            }
            if nt != ot {
                assert(nt == ot + 1 && op == ot * FANOUT);
                assert(nt * FANOUT < np + FANOUT) by (nonlinear_arith)
                    requires nt == ot + 1, op == ot * 1024, np == op + 1;
            }
            let nr = self.roots@.len();
            if nr != or {
                assert(nr == or + 1 && ot == or * ROOT_FANOUT);
                assert(nr * ROOT_FANOUT < nt + ROOT_FANOUT) by (nonlinear_arith)
                    requires nr == or + 1, ot == or * 1024, nt == ot + 1;
            }
            assert(self.settled());
            assert(id <= op * PER_PAGE);
            assert forall|i: int| 0 <= i < id implies #[trigger] self.record_bytes(i) == old(self).record_bytes(i) by {
                assert(i / 128 < op) by (nonlinear_arith)
                    requires 0 <= i < id, id <= op * 128;
                assert(self.page_spans@[i / 128] == old(self).page_spans@[i / 128]);
            }
        }
        run
    }

    /// Adds a root page, named in the header.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            old(pages).spare() >= 1,
            old(self).pages@.len() == old(self).tables@.len() * FANOUT,
            old(self).tables@.len() == old(self).roots@.len() * ROOT_FANOUT,
            old(self).roots@.len() < ROOTS,
        ensures
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            final(pages).spare() + 1 == old(pages).spare(),
            final(self).count == old(self).count,
            final(self).pages@ == old(self).pages@,
            final(self).page_spans@ == old(self).page_spans@,
            final(self).tables@ == old(self).tables@,
            final(header).same_outside(old(header), 0, field::NODE_ROOTS + ROOTS),
            final(self).roots@.len() == old(self).roots@.len() + 1,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `u64::from(usize)`: at most 32, proved"
    )]
    fn add_root<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
    ) {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let page = pages.take(bytes, header);
        let r = self.roots.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *header;
            let ghost mid_bytes = *bytes;
        }
        header.set(bytes, field::NODE_ROOTS + r as u64, page.offset() / PAGE);
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(&mid, header, &mid_bytes, bytes);
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(page.id() as int, PAGE as int);
            self.root_spans.borrow_mut().tracked_insert(r as int, span);
        }
        self.roots.push(page);
        #[cfg(verus_keep_ghost)]
        proof! {
            let roots = self.roots@;
            assert forall|q: int| 0 <= q < roots.len() implies #[trigger] header.value(field::NODE_ROOTS + q)
                == roots[q].id() by {
                if q < r {
                    assert(mid.value(field::NODE_ROOTS + q) == old(header).value(field::NODE_ROOTS + q));
                }
            }
            assert forall|q: int| 0 <= q < roots.len() implies {
                &&& #[trigger] self.root_spans@.contains_key(q)
                &&& self.root_spans@[q].id() == header.id()
                &&& self.root_spans@[q].start() == roots[q].id() * PAGE
                &&& self.root_spans@[q].bytes().len() == PAGE
            } by {
                if q < r {
                    assert(old(self).root_spans@.contains_key(q));
                }
            }
            assert forall|a: int, k: int| 0 <= a && 0 <= k < ROOT_FANOUT && a * ROOT_FANOUT + k < self.tables@.len()
                implies #[trigger] entry(self.root_spans@[a], k) == self.tables@[a * ROOT_FANOUT + k].id() by {
                assert(a < r) by (nonlinear_arith)
                    requires a * 1024 + k < r * 1024, 0 <= k, 0 <= a;
            }
            assert(self.tables@.len() <= roots.len() * ROOT_FANOUT <= self.tables@.len() + ROOT_FANOUT);
            assert forall|i: int| self.count <= i < self.pages@.len() * PER_PAGE implies #[trigger] self.record_bytes(i) == blank() by {
                assert(old(self).record_bytes(i) == blank());
            }
            assert(header.value(field::NODES as int) == old(header).value(field::NODES as int));
        }
    }

    /// Adds a table page, listed in the last root page.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            old(pages).spare() >= 1,
            old(self).pages@.len() == old(self).tables@.len() * FANOUT,
            old(self).tables@.len() < old(self).roots@.len() * ROOT_FANOUT,
        ensures
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            final(pages).spare() + 1 == old(pages).spare(),
            final(self).count == old(self).count,
            final(self).pages@ == old(self).pages@,
            final(self).page_spans@ == old(self).page_spans@,
            final(self).roots@ == old(self).roots@,
            final(header).same_outside(old(header), 0, 3),
            final(self).tables@.len() == old(self).tables@.len() + 1,
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        clippy::indexing_slicing,
        reason = "Verus has no `u64::from(usize)` and proves the index in bounds"
    )]
    fn add_table<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
    ) {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let page = pages.take(bytes, header);
        let j = self.tables.len();
        let (r, k) = (j / ROOT_FANOUT as usize, j % ROOT_FANOUT as usize);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(j as int, ROOT_FANOUT as int);
            assert(r < self.roots@.len()) by (nonlinear_arith)
                requires j == 1024 * r + k, 0 <= k, j < self.roots@.len() * 1024;
            assert(self.root_spans@.contains_key(r as int));
            let tracked mut slot = self.root_spans.borrow_mut().tracked_remove(r as int);
            let ghost before = slot;
            let ghost mid_bytes = *bytes;
        }
        let root = self.roots[r];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut slot));
        bytes.write_u32(root.offset() + 4 * k as u64, page.get());
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(header, header, &mid_bytes, bytes);
            lemma_entry_written(before, slot, k as int, page.id() as u32);
            self.root_spans.borrow_mut().tracked_insert(r as int, slot);
            self.table_spans.borrow_mut().tracked_insert(j as int, span);
        }
        self.tables.push(page);
        #[cfg(verus_keep_ghost)]
        proof! {
            let tables = self.tables@;
            assert forall|q: int| 0 <= q < self.roots@.len() implies {
                &&& #[trigger] self.root_spans@.contains_key(q)
                &&& self.root_spans@[q].id() == header.id()
                &&& self.root_spans@[q].start() == self.roots@[q].id() * PAGE
                &&& self.root_spans@[q].bytes().len() == PAGE
            } by {
                assert(old(self).root_spans@.contains_key(q));
            }
            assert forall|u: int| 0 <= u < tables.len() implies {
                &&& #[trigger] self.table_spans@.contains_key(u)
                &&& self.table_spans@[u].id() == header.id()
                &&& self.table_spans@[u].start() == tables[u].id() * PAGE
                &&& self.table_spans@[u].bytes().len() == PAGE
            } by {
                if u < j {
                    assert(old(self).table_spans@.contains_key(u));
                    assert(tables[u] == old(self).tables@[u]);
                }
            }
            assert forall|a: int, b: int| 0 <= a && 0 <= b < ROOT_FANOUT && a * ROOT_FANOUT + b < tables.len()
                implies #[trigger] entry(self.root_spans@[a], b) == tables[a * ROOT_FANOUT + b].id() by {
                if a * ROOT_FANOUT + b == j {
                    assert(a == r && b == k) by (nonlinear_arith)
                        requires a * 1024 + b == r * 1024 + k, 0 <= b < 1024, 0 <= k < 1024;
                } else {
                    assert(a < self.roots@.len()) by (nonlinear_arith)
                        requires a * 1024 + b < j + 1, j < self.roots@.len() * 1024, 0 <= b, 0 <= a;
                    if a == r {
                        assert(b != k);
                    }
                }
            }
            assert forall|a: int, b: int| 0 <= a && 0 <= b < FANOUT && a * FANOUT + b < self.pages@.len()
                implies #[trigger] entry(self.table_spans@[a], b) == self.pages@[a * FANOUT + b].id() by {
                assert(a < j) by (nonlinear_arith)
                    requires a * 1024 + b < j * 1024, 0 <= b, 0 <= a;
            }
            assert forall|i: int| self.count <= i < self.pages@.len() * PER_PAGE implies #[trigger] self.record_bytes(i) == blank() by {
                assert(old(self).record_bytes(i) == blank());
            }
        }
    }

    /// Adds a node page, listed in the last table page.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            old(pages).spare() >= 1,
            old(self).count == old(self).pages@.len() * PER_PAGE,
            old(self).pages@.len() < old(self).tables@.len() * FANOUT,
        ensures
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            final(pages).spare() + 1 == old(pages).spare(),
            final(self).count == old(self).count,
            final(self).pages@.len() == old(self).pages@.len() + 1,
            final(self).tables@ == old(self).tables@,
            final(self).roots@ == old(self).roots@,
            forall|i: int| 0 <= i < old(self).pages@.len() ==> #[trigger] final(self).pages@[i] == old(self).pages@[i],
            forall|i: int| 0 <= i < old(self).pages@.len() ==> #[trigger] final(self).page_spans@[i] == old(self).page_spans@[i],
            final(header).same_outside(old(header), 0, 3),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        clippy::indexing_slicing,
        reason = "Verus has no `u64::from(usize)` and proves the index in bounds"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn add_page<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
    ) {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let page = pages.take_zeroed(bytes, header);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost zeroed = span;
        }
        let j = self.pages.len();
        let t = j / FANOUT as usize;
        let k = j % FANOUT as usize;
        let table = self.tables[t];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(j as int, FANOUT as int);
            assert(t < self.tables@.len()) by (nonlinear_arith)
                requires j == 1024 * t + k, 0 <= k, j < self.tables@.len() * 1024;
            assert(self.table_spans@.contains_key(t as int));
            let tracked mut slot = self.table_spans.borrow_mut().tracked_remove(t as int);
            let ghost before = slot;
            let ghost mid_bytes = *bytes;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut slot));
        bytes.write_u32(table.offset() + 4 * k as u64, page.get());
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(header, header, &mid_bytes, bytes);
            lemma_entry_written(before, slot, k as int, page.id() as u32);
            self.table_spans.borrow_mut().tracked_insert(t as int, slot);
            self.page_spans.borrow_mut().tracked_insert(j as int, span);
        }
        self.pages.push(page);
        #[cfg(verus_keep_ghost)]
        proof! {
            let pages_now = self.pages@;
            assert(pages_now.len() == j + 1);
            assert(self.count <= pages_now.len() * PER_PAGE <= self.count + PER_PAGE) by (nonlinear_arith)
                requires self.count == j * 128, pages_now.len() == j + 1;
            assert forall|i: int| 0 <= i < pages_now.len() implies {
                &&& #[trigger] self.page_spans@.contains_key(i)
                &&& self.page_spans@[i].id() == header.id()
                &&& self.page_spans@[i].start() == pages_now[i].id() * PAGE
                &&& self.page_spans@[i].bytes().len() == PAGE
            } by {
                if i < j {
                    assert(pages_now[i] == old(self).pages@[i]);
                }
            }
            assert forall|a: int, b: int| 0 <= a && 0 <= b < FANOUT && a * FANOUT + b < pages_now.len()
                implies #[trigger] entry(self.table_spans@[a], b) == pages_now[a * FANOUT + b].id() by {
                assert(a < self.tables@.len()) by (nonlinear_arith)
                    requires a * 1024 + b < j + 1, j < self.tables@.len() * 1024, 0 <= b, 0 <= a;
                if a * FANOUT + b == j {
                    assert(a == t && b == k) by (nonlinear_arith)
                        requires a * 1024 + b == t * 1024 + k, 0 <= b < 1024, 0 <= k < 1024;
                } else if a == t {
                    assert(b != k);
                }
            }
            assert forall|u: int| 0 <= u < self.tables@.len() implies {
                &&& #[trigger] self.table_spans@.contains_key(u)
                &&& self.table_spans@[u].id() == header.id()
                &&& self.table_spans@[u].start() == self.tables@[u].id() * PAGE
                &&& self.table_spans@[u].bytes().len() == PAGE
            } by {
                assert(old(self).table_spans@.contains_key(u));
            }
            assert forall|i: int| self.count <= i < pages_now.len() * PER_PAGE implies #[trigger] self.record_bytes(i) == blank() by {
                assert(i / 128 == j && 0 <= (i % 128) * 32 && (i % 128) * 32 + 32 <= 4096) by (nonlinear_arith)
                    requires self.count == j * 128, self.count <= i < (j + 1) * 128;
                assert(self.page_spans@[j as int] == zeroed);
                assert(self.record_bytes(i) =~= blank());
            }
            assert(header.value(field::NODES as int) == self.count);
            assert(self.count <= pages_now.len() * PER_PAGE <= self.count + PER_PAGE);
            assert(self.wf(header));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Nodes {
    /// Where node `id`'s record lies.
    pub(crate) closed spec fn spec_record_at(&self, id: int) -> int {
        self.pages@[id / PER_PAGE as int].id() * PAGE + (id % PER_PAGE as int) * RECORD
    }

    /// What node `id`'s record holds.
    pub(crate) closed spec fn record_bytes(&self, id: int) -> Seq<u8> {
        let at = (id % PER_PAGE as int) * RECORD as int;
        self.page_spans@[id / PER_PAGE as int].bytes().subrange(at, at + RECORD as int)
    }

    /// Node `id`'s record is [`RECORD`] bytes.
    pub(crate) proof fn lemma_record_len(&self, header: &Header, id: int)
        requires
            self.wf(header),
            0 <= id < self.spec_len(),
        ensures
            self.record_bytes(id).len() == RECORD,
            0 <= self.spec_record_at(id) <= u64::MAX,
    {
        self.lemma_record(header, id, 0, RECORD as int);
        let j = id / PER_PAGE as int;
        assert(0 <= (id % PER_PAGE as int) * RECORD) by (nonlinear_arith)
            requires 0 <= id;
        assert(0 <= self.pages@[j].id() * PAGE) by (nonlinear_arith)
            requires 0 <= self.pages@[j].id();
    }

    /// Node `id`'s record lies in its page, and the page is one the table lists.
    proof fn lemma_record(&self, header: &Header, id: int, from: int, len: int)
        requires
            self.wf(header),
            0 <= id < self.spec_len(),
            0 <= from,
            from + len <= RECORD,
            0 <= len,
        ensures
            id / (PER_PAGE as int) < self.pages@.len(),
            self.page_spans@.contains_key(id / PER_PAGE as int),
            self.page_spans@[id / PER_PAGE as int].covers(
                self.pages@[id / PER_PAGE as int].id() * PAGE + (id % PER_PAGE as int) * RECORD + from,
                len,
            ),
            self.spec_record_at(id) + RECORD <= (MAX_PAGES + 1) * PAGE,
    {
        let j = id / PER_PAGE as int;
        assert(j < self.pages@.len()) by (nonlinear_arith)
            requires id < self.count, self.count <= self.pages@.len() * 128, j == id / 128, 0 <= id;
        assert((id % 128) * 32 + from + len <= 4096) by (nonlinear_arith)
            requires 0 <= id, from + len <= 32, 0 <= from, 0 <= len;
        assert(self.page_spans@.contains_key(j));
        self.pages@[j].lemma_fits();
        assert(self.spec_record_at(id) + RECORD <= (MAX_PAGES + 1) * PAGE) by (nonlinear_arith)
            requires
                self.spec_record_at(id) == self.pages@[j].id() * 4096 + (id % 128) * 32,
                self.pages@[j].id() <= MAX_PAGES,
                0 <= id;
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Nodes {
    /// The offset of node `id`'s record.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(header): Ghost<Header>
        requires
            self.wf(&header),
            id < self.spec_len(),
        ensures
            r == self.spec_record_at(id as int),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "Verus has no `u64::from(usize)` and proves the index in bounds"
    )]
    pub(crate) fn record_at(&self, id: u64) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_record(&header, id as int, 0, RECORD as int);
        }
        self.pages[(id / PER_PAGE) as usize].offset() + id % PER_PAGE * RECORD
    }

    /// Fills `buf` with node `id`'s record, at `at`, from byte `from` on.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(header): Ghost<Header>, Ghost(id): Ghost<u64>
        requires
            self.wf(&header),
            bytes.serves(header.id()),
            id < self.spec_len(),
            at == self.spec_record_at(id as int),
            from + old(buf)@.len() <= RECORD,
        ensures
            final(buf)@ == self.record_bytes(id as int).subrange(from as int, from + old(buf)@.len()),
    ))]
    #[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the page's token is ghost: only the proofs use it"
        )
    )]
    pub(crate) fn read_record<M: Memory>(
        &self,
        bytes: &Bytes<M>,
        at: u64,
        from: usize,
        buf: &mut [u8],
    ) {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_record(&header, id as int, from as int, buf@.len() as int);
        }
        let at = at + from as u64;
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.page_spans
                .borrow()
                .tracked_borrow((id / PER_PAGE) as int)
        ));
        bytes.read(at, buf);
        #[cfg(verus_keep_ghost)]
        proof! {
            let span = self.page_spans@[(id / PER_PAGE) as int];
            let slot = (id % PER_PAGE) as int * RECORD as int;
            assert(buf@ =~= self.record_bytes(id as int).subrange(from as int, from + buf@.len()));
        }
    }

    /// Writes `data` into node `id`'s record, at `at`, from byte `from` on.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(header): Ghost<Header>, Ghost(id): Ghost<u64>
        requires
            old(self).wf(&header),
            old(bytes).serves(header.id()),
            id < old(self).spec_len(),
            at == old(self).spec_record_at(id as int),
            from + data@.len() <= RECORD,
        ensures
            final(self).wf(&header),
            final(self).settled() == old(self).settled(),
            final(self).spec_len() == old(self).spec_len(),
            final(bytes).kept(old(bytes)),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            final(self).record_bytes(id as int) == written(old(self).record_bytes(id as int), from as int, data@),
            forall|i: int| 0 <= i < old(self).spec_len() && i != id ==> #[trigger] final(self).record_bytes(i)
                == old(self).record_bytes(i),
    ))]
    #[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the page's token is ghost: only the proofs use it"
        )
    )]
    pub(crate) fn write_record<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        at: u64,
        from: usize,
        data: &[u8],
    ) {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_record(&header, id as int, from as int, data@.len() as int);
        }
        let at = at + from as u64;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost j = (id / PER_PAGE) as int;
            let tracked mut span = self.page_spans.borrow_mut().tracked_remove(j);
            let ghost was = span;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut span));
        bytes.write(at, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.page_spans.borrow_mut().tracked_insert(j, span);
            let slot = (id % PER_PAGE) as int * RECORD as int;
            let start = was.start() as int;
            assert(at - start == slot + from);
            let pages = self.pages@;
            assert forall|k: int| 0 <= k < pages.len() implies {
                &&& #[trigger] self.page_spans@.contains_key(k)
                &&& self.page_spans@[k].id() == header.id()
                &&& self.page_spans@[k].start() == pages[k].id() * PAGE
                &&& self.page_spans@[k].bytes().len() == PAGE
            } by {
                assert(old(self).page_spans@.contains_key(k));
            }
            assert(self.record_bytes(id as int) =~= written(old(self).record_bytes(id as int), from as int, data@));
            assert forall|i: int| 0 <= i < pages.len() * PER_PAGE && i != id implies #[trigger] self.record_bytes(i)
                == old(self).record_bytes(i) by {
                let k = i / PER_PAGE as int;
                assert(0 <= k < pages.len()) by (nonlinear_arith)
                    requires 0 <= i < pages.len() * 128, k == i / 128;
                if k == j {
                    let other = (i % PER_PAGE as int) * RECORD as int;
                    assert(other + 32 <= slot || slot + 32 <= other) by (nonlinear_arith)
                        requires i != id, i / 128 == id / 128, other == (i % 128) * 32, slot == (id % 128) * 32, 0 <= i, 0 <= id;
                    assert(0 <= other && other + 32 <= 4096) by (nonlinear_arith)
                        requires other == (i % 128) * 32, 0 <= i;
                    assert(self.record_bytes(i) =~= old(self).record_bytes(i));
                }
            }
            assert(self.wf(&header));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Nodes {
    /// How many node, table and root pages `count` nodes take.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            count <= MAX_NODES,
        ensures
            count <= r.0 * PER_PAGE < count + PER_PAGE,
            r.0 <= r.1 * FANOUT < r.0 + FANOUT,
            r.1 <= r.2 * ROOT_FANOUT < r.1 + ROOT_FANOUT,
            r.2 <= ROOTS,
    ))]
    #[expect(
        clippy::manual_div_ceil,
        reason = "Verus has no specification of `div_ceil`"
    )]
    fn sizes(count: u64) -> (u64, u64, u64) {
        let node_pages = (count + (PER_PAGE - 1)) / PER_PAGE;
        let table_pages = (node_pages + (FANOUT - 1)) / FANOUT;
        let root_pages = (table_pages + (ROOT_FANOUT - 1)) / ROOT_FANOUT;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(count <= node_pages * 128 < count + 128) by (nonlinear_arith)
                requires node_pages == (count + 127) / 128;
            assert(node_pages <= table_pages * 1024 < node_pages + 1024) by (nonlinear_arith)
                requires table_pages == (node_pages + 1023) / 1024;
            assert(table_pages <= root_pages * 1024 < table_pages + 1024) by (nonlinear_arith)
                requires root_pages == (table_pages + 1023) / 1024;
            assert(root_pages <= 32) by (nonlinear_arith)
                requires count <= 0xFFFF_FFFF, node_pages == (count + 127) / 128,
                    table_pages == (node_pages + 1023) / 1024, root_pages == (table_pages + 1023) / 1024;
        }
        (node_pages, table_pages, root_pages)
    }

    /// The table of a store being reopened, given what the store saved of it: the count and the
    /// root pages come from the header, the table and node pages from the root and table pages.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<Nodes>
        requires
            saved.wf(header),
            saved.settled(),
            bytes.serves(header.id()),
        ensures
            r.wf(header),
            r.settled(),
            r.spec_len() == saved.spec_len(),
            r.same_records(&saved),
    ))]
    pub(crate) fn reopen<M: Memory>(bytes: &Bytes<M>, header: &Header) -> Self {
        let count = header.get(bytes, field::NODES);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = saved;
            let ghost (pl, tl, rl) = (s.pages@.len(), s.tables@.len(), s.roots@.len());
        }
        let (node_pages, table_pages, root_pages) = Self::sizes(count);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(node_pages == pl) by (nonlinear_arith)
                requires count <= pl * 128, pl * 128 < count + 128, count <= node_pages * 128 < count + 128;
            assert(table_pages == tl) by (nonlinear_arith)
                requires pl <= tl * 1024, tl * 1024 < pl + 1024, node_pages == pl,
                    node_pages <= table_pages * 1024 < node_pages + 1024;
            assert(root_pages == rl) by (nonlinear_arith)
                requires tl <= rl * 1024, rl * 1024 < tl + 1024, table_pages == tl,
                    table_pages <= root_pages * 1024 < table_pages + 1024;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&saved));
        let roots = Self::read_roots(bytes, header, root_pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < roots@.len() implies #[trigger] roots@[i] == s.roots@[i] by {
                PageId::lemma_numbered(roots@[i], s.roots@[i]);
            }
            assert(roots@ =~= s.roots@);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(saved.root_spans.borrow()), Ghost(*header), Ghost(s.tables@));
        let tables = Self::read_list(bytes, &roots, ROOT_FANOUT, table_pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < tables@.len() implies #[trigger] tables@[i] == s.tables@[i] by {
                PageId::lemma_numbered(tables@[i], s.tables@[i]);
            }
            assert(tables@ =~= s.tables@);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(saved.table_spans.borrow()), Ghost(*header), Ghost(s.pages@));
        let pages = Self::read_list(bytes, &tables, FANOUT, node_pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < pages@.len() implies #[trigger] pages@[i] == s.pages@[i] by {
                PageId::lemma_numbered(pages@[i], s.pages@[i]);
            }
            assert(pages@ =~= s.pages@);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked Nodes { root_spans: Tracked(root_spans), table_spans: Tracked(table_spans), page_spans: Tracked(page_spans), .. } = saved;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Tracked(root_spans),
            Tracked(table_spans),
            Tracked(page_spans)
        );
        let r = Self::assemble(count, roots, tables, pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| r.count <= i < r.pages@.len() * PER_PAGE implies #[trigger] r.record_bytes(i) == blank() by {
                assert(s.record_bytes(i) == blank());
            }
        }
        r
    }

    /// The root pages the header names, the first `count`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<&Nodes>
        requires
            saved.wf(header),
            bytes.serves(header.id()),
            count == saved.roots@.len(),
        ensures
            r@.len() == count,
            forall|i: int| 0 <= i < count ==> #[trigger] r@[i].id() == saved.roots@[i].id(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus proves each root below u32::MAX"
    )]
    fn read_roots<M: Memory>(bytes: &Bytes<M>, header: &Header, count: u64) -> Vec<PageId> {
        let mut roots: Vec<PageId> = Vec::new();
        let mut r: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                saved.wf(header),
                bytes.serves(header.id()),
                count == saved.roots@.len(),
                r <= count,
                roots@.len() == r,
                forall|i: int| 0 <= i < r ==> #[trigger] roots@[i].id() == saved.roots@[i].id(),
            decreases count - r,
        ))]
        while r < count {
            #[cfg(verus_keep_ghost)]
            proof! {
                saved.roots@[r as int].lemma_fits();
                assert(header.value(field::NODE_ROOTS + r) == saved.roots@[r as int].id());
            }
            let id = header.get(bytes, field::NODE_ROOTS + r);
            roots.push(PageId::new(id as u32));
            r += 1;
        }
        roots
    }

    /// The first `count` pages that the pages `parents` list, `fanout` to a page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(spans): Tracked<&Map<int, Span>>, Ghost(header): Ghost<Header>, Ghost(list): Ghost<Seq<PageId>>
        requires
            bytes.serves(header.id()),
            held(*spans, parents@, header.id()),
            lists(*spans, fanout as int, list),
            fanout == FANOUT || fanout == ROOT_FANOUT,
            count == list.len(),
            count <= parents@.len() * fanout,
        ensures
            r@.len() == count,
            forall|i: int| 0 <= i < count ==> #[trigger] r@[i].id() == list[i].id(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn read_list<M: Memory>(
        bytes: &Bytes<M>,
        parents: &[PageId],
        fanout: u64,
        count: u64,
    ) -> Vec<PageId> {
        let mut out: Vec<PageId> = Vec::new();
        let mut j: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                bytes.serves(header.id()),
                held(*spans, parents@, header.id()),
                lists(*spans, fanout as int, list),
                fanout == FANOUT || fanout == ROOT_FANOUT,
                count == list.len(),
                count <= parents@.len() * fanout,
                j <= count,
                out@.len() == j,
                forall|i: int| 0 <= i < j ==> #[trigger] out@[i].id() == list[i].id(),
            decreases count - j,
        ))]
        while j < count {
            let t = j / fanout;
            let k = j % fanout;
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(j as int, fanout as int);
                assert(t < parents@.len() && t * fanout + k == j) by (nonlinear_arith)
                    requires j == fanout * t + k, 0 <= k, j < count, count <= parents@.len() * fanout, fanout > 0;
                assert(spans.contains_key(t as int));
            }
            let parent = parents[t as usize];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(spans.tracked_borrow(t as int)));
            let page = bytes.read_u32(parent.offset() + 4 * k);
            #[cfg(verus_keep_ghost)]
            proof! {
                let span = spans[t as int];
                assert(span.at(parent.id() * PAGE + 4 * k, 4) == span.bytes().subrange(4 * k, 4 * k + 4));
                assert(entry(span, k as int) == list[t * fanout + k].id());
            }
            out.push(PageId::new(page));
            j += 1;
        }
        out
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Nodes {
    /// The table of a memory opened with nothing saved: the count and the root pages from the
    /// header, the table and node pages from the root and table pages, taking each page's token
    /// from `claims`. `None` when there are more nodes than ids reach, or a page is named twice,
    /// is the header, or is held elsewhere.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(model): Ghost<(Seq<nat>, Seq<nat>, Seq<nat>)>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(nodes) ==> nodes.wf(header) && nodes.settled(),
            r matches Some(nodes) ==> forall|u: int| 0 <= u < old(claims).len() / 16 && #[trigger] final(claims).taken(u)
                ==> old(claims).taken(u) || nodes.holds_unit(u),
            left(model, header, bytes.contents(), *old(claims)) ==> (r matches Some(nodes) && nodes.model() == model),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(crate) fn check<M: Memory>(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
    ) -> Option<Self> {
        let count = header.get(bytes, field::NODES);
        if count > MAX_NODES {
            return None;
        }
        let (node_pages, table_pages, root_pages) = Self::sizes(count);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut root_spans: Map<int, Span> = Map::tracked_empty();
            let tracked mut table_spans: Map<int, Span> = Map::tracked_empty();
            let tracked mut page_spans: Map<int, Span> = Map::tracked_empty();
            let ghost start = *claims;
            let ghost ok = left(model, header, bytes.contents(), start);
            let ghost (want_roots, want_tables, want_pages) = model;
            if ok {
                lemma_one_multiple(count as int, PER_PAGE as int, node_pages as int, want_pages.len() as int);
                lemma_one_multiple(node_pages as int, FANOUT as int, table_pages as int, want_tables.len() as int);
                lemma_one_multiple(table_pages as int, ROOT_FANOUT as int, root_pages as int, want_roots.len() as int);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut root_spans), Ghost(want_roots));
        let roots = Self::check_roots(bytes, header, claims, root_pages);
        let roots = roots?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost after_roots = *claims;
            if ok {
                lemma_apart_of(roots@, want_roots, want_tables);
                lemma_apart_of(roots@, want_roots, want_pages);
                lemma_untaken_after(*claims, start, roots@, want_tables);
                lemma_untaken_after(*claims, start, roots@, want_pages);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(*header),
            Tracked(&root_spans),
            Tracked(&mut table_spans),
            Ghost(want_tables)
        );
        let tables = Self::check_list(bytes, claims, &roots, ROOT_FANOUT, table_pages);
        let tables = tables?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost after_tables = *claims;
            if ok {
                lemma_apart_of(tables@, want_tables, want_pages);
                lemma_untaken_after(*claims, after_roots, tables@, want_pages);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(*header),
            Tracked(&table_spans),
            Tracked(&mut page_spans),
            Ghost(want_pages)
        );
        let pages = Self::check_list(bytes, claims, &tables, FANOUT, node_pages);
        let pages = pages?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(*header), Tracked(&page_spans));
        let blank = Self::blank_tail(bytes, count, &pages);
        if !blank {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Tracked(root_spans),
            Tracked(table_spans),
            Tracked(page_spans)
        );
        let nodes = Self::assemble(count, roots, tables, pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            Self::lemma_took_three(start, after_roots, after_tables, *claims, &nodes);
        }
        Some(nodes)
    }

    /// Whether the records past the `count`th in its page, the last of `pages`, hold zeros, as a
    /// well-formed table's do.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(header): Ghost<Header>, Tracked(spans): Tracked<&Map<int, Span>>
        requires
            bytes.serves(header.id()),
            count <= pages@.len() * PER_PAGE < count + PER_PAGE,
            forall|j: int| 0 <= j < pages@.len() ==> {
                &&& #[trigger] spans.contains_key(j)
                &&& spans[j].id() == header.id()
                &&& spans[j].start() == pages@[j].id() * PAGE
                &&& spans[j].bytes().len() == PAGE
            },
        ensures
            r ==> forall|i: int| count <= i < pages@.len() * PER_PAGE ==> #[trigger] spans[i / PER_PAGE as int].bytes()
                .subrange((i % PER_PAGE as int) * RECORD as int, (i % PER_PAGE as int) * RECORD as int + RECORD as int) == blank(),
            blank_left(count as nat, ids_of(pages@), bytes.contents()) ==> r,
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus has no `usize::try_from(u64)`: below 4096, proved"
    )]
    fn blank_tail<M: Memory>(bytes: &Bytes<M>, count: u64, pages: &[PageId]) -> bool {
        let used = count % PER_PAGE;
        let Some(last) = pages.last() else {
            return true;
        };
        if used == 0 {
            return true;
        }
        let from = (used * RECORD) as usize;
        let mut tail = [0; PAGE_LEN];
        let Some(part) = tail.get_mut(from..) else {
            return true;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost j = pages@.len() - 1;
            assert(spans.contains_key(j));
            let ghost span = spans[j];
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(spans.tracked_borrow(j)));
        bytes.read(last.offset() + from as u64, part);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ok = blank_left(count as nat, ids_of(pages@), bytes.contents());
            if ok {
                let at = last.id() * PAGE + from;
                bytes.lemma_contents();
                bytes.lemma_holds(spans.tracked_borrow(j), at, part@.len() as int);
                assert(part@ == span.at(at, part@.len() as int));
                assert(part@ == bytes.contents().subrange(at, at + part@.len()));
                assert(ids_of(pages@).last() == last.id());
                assert forall|x: int| 0 <= x < part@.len() implies #[trigger] part@[x] == 0 by {
                    assert(part@[x] == bytes.contents()[at + x]);
                    assert(bytes.contents()[last.id() * PAGE + (from + x)] == 0);
                }
            }
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= part@.len(),
                forall|x: int| 0 <= x < k ==> #[trigger] part@[x] == 0,
                ok == blank_left(count as nat, ids_of(pages@), bytes.contents()),
                ok ==> forall|x: int| 0 <= x < part@.len() ==> #[trigger] part@[x] == 0,
            decreases part@.len() - k,
        ))]
        while k < part.len() {
            if part.get(k) != Some(&0) {
                return false;
            }
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| count <= i < pages@.len() * PER_PAGE implies #[trigger] spans[i / PER_PAGE as int].bytes()
                .subrange((i % PER_PAGE as int) * RECORD as int, (i % PER_PAGE as int) * RECORD as int + RECORD as int) == blank() by {
                let at = (i % PER_PAGE as int) * RECORD as int;
                assert(i / 128 == j && from <= at && at + 32 <= 4096) by (nonlinear_arith)
                    requires count <= i < (j + 1) * 128, count < (j + 1) * 128, j * 128 <= count,
                        used == count % 128, used != 0, from == used * 32, at == (i % 128) * 32;
                let got = span.bytes().subrange(at, at + RECORD as int);
                assert forall|x: int| 0 <= x < 32 implies #[trigger] got[x] == blank()[x] by {
                    assert(span.bytes()[at + x] == part@[at + x - from]);
                }
                assert(got.len() == blank().len());
                assert(got =~= blank());
            }
        }
        true
    }

    /// The table of its parts.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(root_spans): Tracked<Map<int, Span>>, Tracked(table_spans): Tracked<Map<int, Span>>, Tracked(page_spans): Tracked<Map<int, Span>>
        ensures
            r.count == count,
            r.roots@ == roots@,
            r.tables@ == tables@,
            r.pages@ == pages@,
            r.root_spans@ == root_spans,
            r.table_spans@ == table_spans,
            r.page_spans@ == page_spans,
    ))]
    fn assemble(count: u64, roots: Vec<PageId>, tables: Vec<PageId>, pages: Vec<PageId>) -> Self {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {root_spans: Tracked(root_spans), table_spans: Tracked(table_spans), page_spans: Tracked(page_spans)}
        Self {
            count,
            roots,
            tables,
            pages,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            root_spans: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            table_spans: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            page_spans: erased!(Tracked),
        }
    }

    /// The first `count` root pages the header names, taking each page's token from `claims`
    /// into `spans`, empty; `None` when one cannot be taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(spans): Tracked<&mut Map<int, Span>>, Ghost(want): Ghost<Seq<nat>>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
            count <= ROOTS,
            *old(spans) == Map::<int, Span>::empty(),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(roots) ==> took_only(*final(claims), *old(claims), roots@),
            want.len() == count && untaken(*old(claims), want, 0)
                && (forall|i: int| 0 <= i < count ==> #[trigger] header.value(field::NODE_ROOTS + i) == want[i])
                ==> (r matches Some(roots) && ids_of(roots@) == want),
            r matches Some(roots) ==> {
                &&& roots@.len() == count
                &&& held(*final(spans), roots@, header.id())
                &&& named(header, roots@)
            },
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "checked below u32::MAX"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn check_roots<M: Memory>(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        count: u64,
    ) -> Option<Vec<PageId>> {
        let mut roots: Vec<PageId> = Vec::new();
        let mut r: u64 = 0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *claims;
            let ghost ok = want.len() == count && untaken(start, want, 0)
                && (forall|i: int| 0 <= i < count ==> #[trigger] header.value(field::NODE_ROOTS + i) == want[i]);
            reveal(in_pages);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                count <= ROOTS,
                r <= count,
                roots@.len() == r,
                held(*spans, roots@, header.id()),
                named(header, roots@),
                start == *old(claims),
                claims.len() == start.len(),
                ok == (want.len() == count && untaken(start, want, 0)
                    && (forall|i: int| 0 <= i < count ==> #[trigger] header.value(field::NODE_ROOTS + i) == want[i])),
                took_only(*claims, start, roots@),
                ok ==> ids_of(roots@) == want.take(r as int),
                ok ==> untaken(*claims, want, r as int),
            decreases count - r,
        ))]
        while r < count {
            let id = header.get(bytes, field::NODE_ROOTS + r);
            #[cfg(verus_keep_ghost)]
            proof! {
                if ok {
                    lemma_untaken(*claims, want, r as int, r as int, r as int);
                    assert(id == want[r as int]);
                }
            }
            if id > MAX_PAGES {
                return None;
            }
            let page = PageId::new(id as u32);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost was = *claims;
                if ok {
                    assert(claims.fits((id * PAGE) as int, PAGE as int));
                }
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let claimed = claims.claim(page.offset(), PAGE);
            if !claimed {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((id * PAGE) / 16 == id * 256 && (id * PAGE + PAGE) / 16 == id * 256 + 256) by (nonlinear_arith);
                lemma_took_more(*claims, was, start, roots@, page);
                if ok {
                    lemma_untaken_on(*claims, was, want, r as int);
                    assert(ids_of(roots@.push(page)) =~= ids_of(roots@).push(id as nat));
                    assert(want.take(r + 1) =~= want.take(r as int).push(want[r as int]));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = roots@;
                spans.tracked_insert(r as int, span);
            }
            roots.push(page);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < roots@.len() implies #[trigger] header.value(field::NODE_ROOTS + i)
                    == roots@[i].id() by {
                    if i < r {
                        assert(roots@[i] == before[i]);
                    }
                }
                assert forall|i: int| 0 <= i < roots@.len() implies {
                    &&& #[trigger] spans.contains_key(i)
                    &&& spans[i].id() == header.id()
                    &&& spans[i].start() == roots@[i].id() * PAGE
                    &&& spans[i].bytes().len() == PAGE
                } by {
                    if i < r {
                        assert(roots@[i] == before[i]);
                    }
                }
            }
            r += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                assert(want.take(count as int) =~= want);
            }
        }
        Some(roots)
    }

    /// The first `count` pages that the pages `parents` list, `fanout` to a page, taking each
    /// page's token from `claims` into `spans`, empty; `None` when one cannot be taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(header): Ghost<Header>, Tracked(parent_spans): Tracked<&Map<int, Span>>, Tracked(spans): Tracked<&mut Map<int, Span>>, Ghost(want): Ghost<Seq<nat>>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
            fanout == FANOUT || fanout == ROOT_FANOUT,
            count <= parents@.len() * fanout,
            held(*parent_spans, parents@, header.id()),
            *old(spans) == Map::<int, Span>::empty(),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(list) ==> {
                &&& list@.len() == count
                &&& held(*final(spans), list@, header.id())
                &&& lists(*parent_spans, fanout as int, list@)
            },
            r matches Some(list) ==> took_only(*final(claims), *old(claims), list@),
            listed(want, ids_of(parents@), fanout as int, bytes.contents()) && want.len() == count && untaken(*old(claims), want, 0)
                ==> (r matches Some(list) && ids_of(list@) == want),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn check_list<M: Memory>(
        bytes: &Bytes<M>,
        claims: &mut Claims,
        parents: &[PageId],
        fanout: u64,
        count: u64,
    ) -> Option<Vec<PageId>> {
        let mut list: Vec<PageId> = Vec::new();
        let mut j: u64 = 0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *claims;
            let ghost ok = listed(want, ids_of(parents@), fanout as int, bytes.contents()) && want.len() == count && untaken(start, want, 0);
            reveal(in_pages);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                fanout == FANOUT || fanout == ROOT_FANOUT,
                count <= parents@.len() * fanout,
                held(*parent_spans, parents@, header.id()),
                j <= count,
                list@.len() == j,
                held(*spans, list@, header.id()),
                forall|i: int| 0 <= i < j ==> #[trigger] entry(parent_spans[i / fanout as int], i % fanout as int) == list@[i].id(),
                start == *old(claims),
                claims.len() == start.len(),
                ok == (listed(want, ids_of(parents@), fanout as int, bytes.contents()) && want.len() == count && untaken(start, want, 0)),
                took_only(*claims, start, list@),
                ok ==> ids_of(list@) == want.take(j as int),
                ok ==> untaken(*claims, want, j as int),
            decreases count - j,
        ))]
        while j < count {
            let t = j / fanout;
            let k = j % fanout;
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(j as int, fanout as int);
                assert(t < parents@.len()) by (nonlinear_arith)
                    requires j == fanout * t + k, 0 <= k, j < count, count <= parents@.len() * fanout, fanout > 0;
                assert(parent_spans.contains_key(t as int));
            }
            let parent = parents[t as usize];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(parent_spans.tracked_borrow(t as int)));
            let id = bytes.read_u32(parent.offset() + 4 * k);
            let page = PageId::new(id);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost span = parent_spans[t as int];
                assert(span.at(parent.id() * PAGE + 4 * k, 4) == span.bytes().subrange(4 * k, 4 * k + 4));
                let ghost was = *claims;
                if ok {
                    bytes.lemma_holds(parent_spans.tracked_borrow(t as int), parent.id() * PAGE + 4 * k, 4);
                    assert(id == want[j as int]);
                    lemma_untaken(*claims, want, j as int, j as int, j as int);
                    assert(claims.fits((id * PAGE) as int, PAGE as int));
                }
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let claimed = claims.claim(page.offset(), PAGE);
            if !claimed {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((id * PAGE) / 16 == id * 256 && (id * PAGE + PAGE) / 16 == id * 256 + 256) by (nonlinear_arith);
                lemma_took_more(*claims, was, start, list@, page);
                if ok {
                    lemma_untaken_on(*claims, was, want, j as int);
                    assert(ids_of(list@.push(page)) =~= ids_of(list@).push(id as nat));
                    assert(want.take(j + 1) =~= want.take(j as int).push(want[j as int]));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = list@;
                spans.tracked_insert(j as int, span);
            }
            list.push(page);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < list@.len() implies {
                    &&& #[trigger] spans.contains_key(i)
                    &&& spans[i].id() == header.id()
                    &&& spans[i].start() == list@[i].id() * PAGE
                    &&& spans[i].bytes().len() == PAGE
                } by {
                    if i < j {
                        assert(list@[i] == before[i]);
                    }
                }
                assert forall|i: int| 0 <= i < list@.len() implies #[trigger] entry(parent_spans[i / fanout as int], i % fanout as int)
                    == list@[i].id() by {
                    if i < j {
                        assert(list@[i] == before[i]);
                    }
                }
            }
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|t: int, k: int| 0 <= t && 0 <= k < fanout && t * fanout + k < count
                implies #[trigger] entry(parent_spans[t], k) == list@[t * fanout + k].id() by {
                let i = t * fanout + k;
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, fanout as int, t, k);
            }
            if ok {
                assert(want.take(count as int) =~= want);
            }
        }
        Some(list)
    }
}

#[cfg(test)]
impl Nodes {
    /// The node pages, in order.
    pub(crate) fn page_ids(&self) -> &[PageId] {
        &self.pages
    }
}
