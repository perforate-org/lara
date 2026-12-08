//! The node table: where each node's record lies.
//!
//! Node records are [`RECORD`] bytes, [`PER_PAGE`] to a node page, in node id order. The table is
//! two levels of pages of little-endian `u32` page numbers: the root (the header names it) lists
//! up to 1024 table pages, and each table page lists up to 1024 node pages, in order. The store
//! keeps a copy of both levels in the heap, read when it opens, so finding a record reads no
//! table page.
//!
//! # Proof
//!
//! Checked by Verus (`just verus-next`): `Nodes::wf` says the table holds the token of the root,
//! of each table page and of each node page, the root and table pages list what the heap copy
//! does, and there are as many node pages as the nodes need. [`Nodes::add`] keeps it.

use super::bytes::Bytes;
use super::header::{Header, PAGE, field};
use super::pages::{PageId, Pages};
#[cfg(verus_keep_ghost)]
use crate::le::{lemma_u32, u32_bytes, u32_of};
use alloc::vec::Vec;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::span::{Span, lemma_written_inside, lemma_written_outside, take};

/// Bytes of a node record: 24 of edge heads ([`crate::record`]), then 8 for node labels.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const RECORD: u64 = 32;

/// Node records per node page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const PER_PAGE: u64 = 128;
const _: () = assert!(PER_PAGE == PAGE / RECORD);

/// [`RECORD`] as a length.
pub(crate) const RECORD_LEN: usize = 32;
const _: () = assert!(RECORD < 256 && RECORD_LEN.to_le_bytes()[0] == RECORD.to_le_bytes()[0]);

/// Entries per root or table page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const FANOUT: u64 = 1024;

/// Nodes past which ids do not reach: every entry of every table page names a node page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX_NODES: u64 = FANOUT * FANOUT * PER_PAGE;

/// The node table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Nodes {
    /// How many nodes there are.
    count: u64,
    /// The root page.
    root: PageId,
    /// The table pages, in order.
    tables: Vec<PageId>,
    /// The node pages, in order.
    pages: Vec<PageId>,
    #[cfg(verus_keep_ghost)]
    root_span: Tracked<Span>,
    /// The token of each table page, by position.
    #[cfg(verus_keep_ghost)]
    table_spans: Tracked<Map<int, Span>>,
    /// The token of each node page, by position.
    #[cfg(verus_keep_ghost)]
    page_spans: Tracked<Map<int, Span>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Entry `k` of a root or table page whose token is `span`.
pub(crate) open spec fn entry(span: Span, k: int) -> u32 {
    u32_of(span.bytes().subrange(4 * k, 4 * k + 4))
}

impl Nodes {
    /// The table agrees with its tokens, its pages and the header.
    pub(crate) closed spec fn wf(&self, header: &Header) -> bool {
        let tables = self.tables@;
        let pages = self.pages@;
        &&& header.wf()
        &&& header.value(field::NODES as int) == self.count
        &&& header.value(field::NODE_ROOT as int) == self.root.id()
        &&& self.root_span@.id() == header.id()
        &&& self.root_span@.start() == self.root.id() * PAGE
        &&& self.root_span@.bytes().len() == PAGE
        &&& self.count <= pages.len() * PER_PAGE <= self.count + PER_PAGE
        &&& pages.len() <= tables.len() * FANOUT <= pages.len() + FANOUT
        &&& tables.len() <= FANOUT
        &&& forall|t: int| 0 <= t < tables.len() ==> {
            &&& #[trigger] self.table_spans@.contains_key(t)
            &&& self.table_spans@[t].id() == header.id()
            &&& self.table_spans@[t].start() == tables[t].id() * PAGE
            &&& self.table_spans@[t].bytes().len() == PAGE
            &&& entry(self.root_span@, t) == tables[t].id()
        }
        &&& forall|j: int| 0 <= j < pages.len() ==> {
            &&& #[trigger] self.page_spans@.contains_key(j)
            &&& self.page_spans@[j].id() == header.id()
            &&& self.page_spans@[j].start() == pages[j].id() * PAGE
            &&& self.page_spans@[j].bytes().len() == PAGE
        }
        &&& forall|t: int, k: int| 0 <= t < tables.len() && 0 <= k < FANOUT && t * FANOUT + k < pages.len()
            ==> #[trigger] entry(self.table_spans@[t], k) == pages[t * FANOUT + k].id()
    }

    /// The table stays well formed under a header whose node fields are the same.
    pub(crate) proof fn lemma_keeps(&self, a: &Header, b: &Header)
        requires
            self.wf(a),
            b.wf(),
            b.id() == a.id(),
            b.value(field::NODES as int) == a.value(field::NODES as int),
            b.value(field::NODE_ROOT as int) == a.value(field::NODE_ROOT as int),
        ensures
            self.wf(b),
    {
        let (tables, pages) = (self.tables@, self.pages@);
        assert forall|t: int| 0 <= t < tables.len() implies #[trigger] self.table_spans@.contains_key(t)
            && self.table_spans@[t].id() == b.id() by {
            assert(self.table_spans@.contains_key(t));
        }
        assert forall|j: int| 0 <= j < pages.len() implies #[trigger] self.page_spans@.contains_key(j)
            && self.page_spans@[j].id() == b.id() by {
            assert(self.page_spans@.contains_key(j));
        }
    }

    /// The table's sizes are within its two levels.
    pub(crate) closed spec fn bounded(&self) -> bool {
        &&& self.tables@.len() <= FANOUT
        &&& self.pages@.len() <= self.tables@.len() * FANOUT
    }

    /// A well-formed table is bounded.
    pub(crate) proof fn lemma_bounded(&self, header: &Header)
        requires
            self.wf(header),
        ensures
            self.bounded(),
    {
    }

    /// Pages [`Nodes::add`] takes: a node page when the last is full, and a table page too when
    /// the last table page is.
    pub(crate) closed spec fn spec_needs(&self) -> nat {
        if self.count == self.pages@.len() * PER_PAGE {
            if self.pages@.len() == self.tables@.len() * FANOUT { 2 } else { 1 }
        } else {
            0
        }
    }

    /// How many nodes there are.
    pub(crate) closed spec fn spec_len(&self) -> nat {
        self.count as nat
    }
}

/// Writing entry `k` of a root or table page sets it and leaves the others.
proof fn lemma_entry_written(before: Span, after: Span, k: int, value: u32)
    requires
        0 <= k < FANOUT,
        before.bytes().len() == PAGE,
        after.start() == before.start(),
        after.bytes() == super::span::written(before.bytes(), 4 * k, u32_bytes(value)),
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
    /// The table of a store being formatted: no nodes, a root page and nothing under it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(header).wf(),
            old(pages).wf(old(header), old(bytes)),
            old(pages).spare() >= 1,
            old(header).value(field::NODES as int) == 0,
        ensures
            r.wf(final(header)),
            final(header).wf(),
            r.spec_len() == 0,
            final(pages).wf(final(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            final(pages).spare() + 1 == old(pages).spare(),
            final(header).same_outside(old(header), 0, field::NODE_ROOT + 1),
    ))]
    pub(crate) fn format<M: Memory>(
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
    ) -> Self {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let root = pages.take(bytes, header);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *header;
            let ghost mid_bytes = *bytes;
        }
        header.set(bytes, field::NODE_ROOT, root.offset() / PAGE);
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(&mid, header, &mid_bytes, bytes);
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(root.id() as int, PAGE as int);
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {
            root_span: Tracked(span),
            table_spans: Tracked(Map::tracked_empty()),
            page_spans: Tracked(Map::tracked_empty())
        }
        Self {
            count: 0,
            root,
            tables: Vec::new(),
            pages: Vec::new(),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            root_span: erased!(Tracked),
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

    /// Pages [`Nodes::add`] takes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.bounded(),
        ensures
            r == self.spec_needs(),
            r <= 2,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `u64::from(usize)`: lengths below 2^20, proved"
    )]
    pub(crate) fn needs(&self) -> u64 {
        if self.count == self.pages.len() as u64 * PER_PAGE {
            if self.pages.len() as u64 == self.tables.len() as u64 * FANOUT {
                2
            } else {
                1
            }
        } else {
            0
        }
    }

    /// Adds a node, returning its id: the number of nodes before.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            old(pages).spare() >= old(self).spec_needs(),
            old(self).spec_len() < MAX_NODES,
        ensures
            final(self).wf(final(header)),
            final(header).wf(),
            final(pages).wf(final(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            final(pages).spare() + old(self).spec_needs() == old(pages).spare(),
            r == old(self).spec_len(),
            final(self).spec_len() == old(self).spec_len() + 1,
            final(header).same_outside(old(header), 0, field::NODES + 1),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `u64::from(usize)`: lengths below 2^20, proved"
    )]
    pub(crate) fn add<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
    ) -> u64 {
        let id = self.count;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost spare = pages.spare();
        }
        if id == self.pages.len() as u64 * PER_PAGE {
            if self.pages.len() as u64 == self.tables.len() as u64 * FANOUT {
                self.add_table(bytes, header, pages);
            }
            self.add_page(bytes, header, pages);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *header;
            let ghost mid_bytes = *bytes;
        }
        self.count = id + 1;
        header.set(bytes, field::NODES, self.count);
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(&mid, header, &mid_bytes, bytes);
        }
        id
    }

    /// Adds a table page, listed in the root.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            old(pages).spare() >= 1,
            old(self).pages@.len() == old(self).tables@.len() * FANOUT,
            old(self).tables@.len() < FANOUT,
        ensures
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            final(pages).spare() + 1 == old(pages).spare(),
            final(self).count == old(self).count,
            final(self).pages@ == old(self).pages@,
            final(header).same_outside(old(header), 0, 3),
            final(self).tables@.len() == old(self).tables@.len() + 1,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `u64::from(usize)`: lengths below 2^20, proved"
    )]
    fn add_table<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
    ) {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let page = pages.take(bytes, header);
        let t = self.tables.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.root_span@;
            let ghost mid_bytes = *bytes;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.root_span.borrow_mut()));
        bytes.write_u32(self.root.offset() + 4 * t as u64, page.get());
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(header, header, &mid_bytes, bytes);
            lemma_entry_written(before, self.root_span@, t as int, page.id() as u32);
            self.table_spans.borrow_mut().tracked_insert(t as int, span);
        }
        self.tables.push(page);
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
            final(header).same_outside(old(header), 0, 3),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        clippy::indexing_slicing,
        reason = "Verus has no `u64::from(usize)` and proves the index in bounds"
    )]
    fn add_page<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
    ) {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let page = pages.take(bytes, header);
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
            assert forall|a: int, b: int| 0 <= a < self.tables@.len() && 0 <= b < FANOUT && a * FANOUT + b < pages_now.len()
                implies #[trigger] entry(self.table_spans@[a], b) == pages_now[a * FANOUT + b].id() by {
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
                &&& entry(self.root_span@, u) == self.tables@[u].id()
            } by {
                assert(old(self).table_spans@.contains_key(u));
            }
            assert(self.wf(header));
        }
    }
}

/// Where node records lie, for the graph's unproved reads and writes.
impl Nodes {
    /// The offset of node `id`'s record, if there is such a node.
    pub(crate) fn record(&self, id: u64) -> Option<u64> {
        if id >= self.count {
            return None;
        }
        let page = self.pages.get(usize::try_from(id / PER_PAGE).ok()?)?;
        Some(page.offset() + id % PER_PAGE * RECORD)
    }
}

/// Reopening ([`super::open`]): trusted to be the table a store wrote.
impl Nodes {
    /// The table of a store being reopened, from the header and the pages it lists.
    pub(crate) fn adopt(count: u64, root: PageId, tables: Vec<PageId>, pages: Vec<PageId>) -> Self {
        Self {
            count,
            root,
            tables,
            pages,
            #[cfg(verus_keep_ghost)]
            root_span: Tracked::assume_new(),
            #[cfg(verus_keep_ghost)]
            table_spans: Tracked::assume_new(),
            #[cfg(verus_keep_ghost)]
            page_spans: Tracked::assume_new(),
        }
    }
}

#[cfg(test)]
impl Nodes {
    /// The node pages, in order.
    pub(crate) fn page_ids(&self) -> &[PageId] {
        &self.pages
    }
}
