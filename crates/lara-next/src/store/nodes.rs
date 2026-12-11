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
//! does, and there are as many node pages as the nodes need. [`Nodes::add_run`] keeps it.

use super::bytes::Bytes;
use super::claims::Claims;
use super::header::{Header, PAGE, field};
use super::pages::{MAX_PAGES, PAGE_LEN, PageId, Pages};
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u32_bytes, u32_of};
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::span::{Span, lemma_written_inside, lemma_written_outside, take, written};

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

/// A record of zeros: what a new node's record holds, and every record past the last node's in
/// its page.
pub(crate) open spec fn blank() -> Seq<u8> {
    Seq::new(RECORD as nat, |_i: int| 0u8)
}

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
        &&& forall|i: int| self.count <= i < pages.len() * PER_PAGE ==> #[trigger] self.record_bytes(i) == blank()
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
            self.root == before.root,
            self.tables@ == before.tables@,
            self.pages@ == before.pages@,
            self.root_span == before.root_span,
            self.table_spans == before.table_spans,
            self.page_spans == before.page_spans,
        ensures
            self.wf(b),
    {
        assert(b.value(field::NODE_ROOT as int) == a.value(field::NODE_ROOT as int));
        let (tables, pages) = (self.tables@, self.pages@);
        assert forall|t: int| 0 <= t < tables.len() implies #[trigger] self.table_spans@.contains_key(t)
            && self.table_spans@[t].id() == b.id() by {
            assert(before.table_spans@.contains_key(t));
        }
        assert forall|j: int| 0 <= j < pages.len() implies #[trigger] self.page_spans@.contains_key(j)
            && self.page_spans@[j].id() == b.id() by {
            assert(before.page_spans@.contains_key(j));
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

    /// Pages [`Nodes::add_run`] takes: a node page when the last is full, and a table page too when
    /// the last table page is.
    pub(crate) closed spec fn spec_needs(&self) -> nat {
        if self.count == self.pages@.len() * PER_PAGE {
            if self.pages@.len() == self.tables@.len() * FANOUT { 2 } else { 1 }
        } else {
            0
        }
    }

    /// A node page and a table page at most.
    pub(crate) proof fn lemma_needs(&self)
        ensures
            self.spec_needs() <= 2,
    {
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
        let pl = self.pages@.len();
        let tl = self.tables@.len();
        assert(self.count <= MAX_NODES) by (nonlinear_arith)
            requires self.count <= pl * 128, pl <= tl * 1024, tl <= 1024;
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
            r.settled(),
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

    /// Pages [`Nodes::add_run`] takes.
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
            final(pages).wf(final(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            final(pages).spare() + old(self).spec_needs() == old(pages).spare(),
            1 <= r <= want,
            old(self).spec_needs() > 0 ==> r == want || r == PER_PAGE,
            final(self).spec_len() == old(self).spec_len() + r,
            forall|i: int| old(self).spec_len() <= i < final(self).spec_len() ==> #[trigger] final(self).record_bytes(i) == blank(),
            final(header).same_outside(old(header), 0, field::NODES + 1),
            forall|i: int| 0 <= i < old(self).spec_len() ==> #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| 0 <= i < old(self).spec_len() ==> #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `u64::from(usize)`: lengths below 2^20, proved"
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
            let ghost (op, ot) = (self.pages@.len(), self.tables@.len());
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
            final(self).page_spans@ == old(self).page_spans@,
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
        #[cfg(verus_keep_ghost)]
        proof! {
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
    /// The table of a store being reopened, given what the store saved of it: the count and the
    /// root come from the header, the table and node pages from the root and table pages.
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
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus proves the root below u32::MAX"
    )]
    pub(crate) fn reopen<M: Memory>(bytes: &Bytes<M>, header: &Header) -> Self {
        let count = header.get(bytes, field::NODES);
        let root = PageId::new(header.get(bytes, field::NODE_ROOT) as u32);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = saved;
            let ghost (pl, tl) = (s.pages@.len(), s.tables@.len());
            s.root.lemma_fits();
            assert(header.value(field::NODE_ROOT as int) == s.root.id());
            assert(count <= MAX_NODES) by (nonlinear_arith)
                requires count <= pl * 128, pl <= tl * 1024, tl <= 1024;
        }
        #[expect(
            clippy::manual_div_ceil,
            reason = "Verus has no specification of `div_ceil`"
        )]
        let node_pages = (count + (PER_PAGE - 1)) / PER_PAGE;
        #[expect(
            clippy::manual_div_ceil,
            reason = "Verus has no specification of `div_ceil`"
        )]
        let table_pages = (node_pages + (FANOUT - 1)) / FANOUT;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(node_pages == pl) by (nonlinear_arith)
                requires count <= pl * 128, pl * 128 < count + 128, node_pages == (count + 127) / 128;
            assert(table_pages == tl) by (nonlinear_arith)
                requires pl <= tl * 1024, tl * 1024 < pl + 1024, table_pages == (pl + 1023) / 1024;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&saved), Ghost(*header));
        let tables = Self::read_tables(bytes, root, table_pages);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&saved), Ghost(*header));
        let pages = Self::read_pages(bytes, &tables, node_pages);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked Nodes { root_span: Tracked(root_span), table_spans: Tracked(table_spans), page_spans: Tracked(page_spans), .. } = saved;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Tracked(root_span),
            Tracked(table_spans),
            Tracked(page_spans)
        );
        let r = Self::assemble(count, root, tables, pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            let (tables, pages) = (r.tables@, r.pages@);
            assert forall|u: int| 0 <= u < tables.len() implies {
                &&& #[trigger] r.table_spans@.contains_key(u)
                &&& r.table_spans@[u].id() == header.id()
                &&& r.table_spans@[u].start() == tables[u].id() * PAGE
                &&& r.table_spans@[u].bytes().len() == PAGE
                &&& entry(r.root_span@, u) == tables[u].id()
            } by {
                assert(s.table_spans@.contains_key(u));
            }
            assert forall|i: int| 0 <= i < pages.len() implies {
                &&& #[trigger] r.page_spans@.contains_key(i)
                &&& r.page_spans@[i].id() == header.id()
                &&& r.page_spans@[i].start() == pages[i].id() * PAGE
                &&& r.page_spans@[i].bytes().len() == PAGE
            } by {
                assert(s.page_spans@.contains_key(i));
            }
            assert forall|a: int, b: int| 0 <= a < tables.len() && 0 <= b < FANOUT && a * FANOUT + b < pages.len()
                implies #[trigger] entry(r.table_spans@[a], b) == pages[a * FANOUT + b].id() by {
                assert(entry(s.table_spans@[a], b) == s.pages@[a * FANOUT + b].id());
            }
            assert forall|i: int| 0 <= i < pages.len() implies #[trigger] pages[i] == s.pages@[i] by {
                PageId::lemma_numbered(pages[i], s.pages@[i]);
            }
            assert(pages =~= s.pages@);
            assert forall|i: int| r.count <= i < pages.len() * PER_PAGE implies #[trigger] r.record_bytes(i) == blank() by {
                assert(s.record_bytes(i) == blank());
            }
        }
        r
    }

    /// The table pages the root lists, the first `count`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<&Nodes>, Ghost(header): Ghost<Header>
        requires
            saved.wf(&header),
            bytes.serves(header.id()),
            root.id() == saved.root.id(),
            count == saved.tables@.len(),
        ensures
            r@.len() == count,
            forall|i: int| 0 <= i < count ==> #[trigger] r@[i].id() == saved.tables@[i].id(),
    ))]
    fn read_tables<M: Memory>(bytes: &Bytes<M>, root: PageId, count: u64) -> Vec<PageId> {
        let table_pages = count;
        let mut tables: Vec<PageId> = Vec::new();
        let mut t: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                saved.wf(&header),
                bytes.serves(header.id()),
                root.id() == saved.root.id(),
                table_pages == saved.tables@.len(),
                t <= table_pages,
                tables@.len() == t,
                forall|i: int| 0 <= i < t ==> #[trigger] tables@[i].id() == saved.tables@[i].id(),
            decreases table_pages - t,
        ))]
        while t < table_pages {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(saved.root_span.borrow()));
            let page = bytes.read_u32(root.offset() + 4 * t);
            #[cfg(verus_keep_ghost)]
            proof! {
                let span = saved.root_span@;
                assert(saved.table_spans@.contains_key(t as int));
                assert(span.at(root.id() * PAGE + 4 * t, 4) == span.bytes().subrange(4 * t, 4 * t + 4));
                assert(entry(span, t as int) == saved.tables@[t as int].id());
            }
            tables.push(PageId::new(page));
            t += 1;
        }
        tables
    }

    /// The node pages the table pages `tables` list, the first `count`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<&Nodes>, Ghost(header): Ghost<Header>
        requires
            saved.wf(&header),
            bytes.serves(header.id()),
            tables@.len() == saved.tables@.len(),
            forall|i: int| 0 <= i < tables@.len() ==> #[trigger] tables@[i].id() == saved.tables@[i].id(),
            count == saved.pages@.len(),
        ensures
            r@.len() == count,
            forall|i: int| 0 <= i < count ==> #[trigger] r@[i].id() == saved.pages@[i].id(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "Verus proves the lengths below 2^20 and every index in bounds"
    )]
    fn read_pages<M: Memory>(bytes: &Bytes<M>, tables: &[PageId], count: u64) -> Vec<PageId> {
        let node_pages = count;
        let mut pages: Vec<PageId> = Vec::new();
        let mut j: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                saved.wf(&header),
                bytes.serves(header.id()),
                tables@.len() == saved.tables@.len(),
                forall|i: int| 0 <= i < tables@.len() ==> #[trigger] tables@[i].id() == saved.tables@[i].id(),
                node_pages == saved.pages@.len(),
                j <= node_pages,
                pages@.len() == j,
                forall|i: int| 0 <= i < j ==> #[trigger] pages@[i].id() == saved.pages@[i].id(),
            decreases node_pages - j,
        ))]
        while j < node_pages {
            let t = j / FANOUT;
            let k = j % FANOUT;
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(j as int, FANOUT as int);
                assert(t < saved.tables@.len()) by (nonlinear_arith)
                    requires j == 1024 * t + k, 0 <= k, j < saved.pages@.len(), saved.pages@.len() <= saved.tables@.len() * 1024;
                assert(saved.table_spans@.contains_key(t as int));
            }
            let table = tables[t as usize];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(saved.table_spans.borrow().tracked_borrow(t as int)));
            let page = bytes.read_u32(table.offset() + 4 * k);
            #[cfg(verus_keep_ghost)]
            proof! {
                let span = saved.table_spans@[t as int];
                assert(span.at(table.id() * PAGE + 4 * k, 4) == span.bytes().subrange(4 * k, 4 * k + 4));
                assert(entry(span, k as int) == saved.pages@[t * FANOUT + k].id());
            }
            pages.push(PageId::new(page));
            j += 1;
        }
        pages
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Nodes {
    /// The table of a memory opened with nothing saved: the count and the root from the header,
    /// the table and node pages from the root and table pages, taking each page's token from
    /// `claims`. `None` when there are more nodes than ids reach, or a page is named twice, is
    /// the header, or is held elsewhere.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(nodes) ==> nodes.wf(header) && nodes.settled(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "checked below u32::MAX"
    )]
    pub(crate) fn check<M: Memory>(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
    ) -> Option<Self> {
        let count = header.get(bytes, field::NODES);
        let root_at = header.get(bytes, field::NODE_ROOT);
        if count > MAX_NODES || root_at > MAX_PAGES {
            return None;
        }
        let root = PageId::new(root_at as u32);
        #[expect(
            clippy::manual_div_ceil,
            reason = "Verus has no specification of `div_ceil`"
        )]
        let node_pages = (count + (PER_PAGE - 1)) / PER_PAGE;
        #[expect(
            clippy::manual_div_ceil,
            reason = "Verus has no specification of `div_ceil`"
        )]
        let table_pages = (node_pages + (FANOUT - 1)) / FANOUT;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(count <= node_pages * 128 < count + 128) by (nonlinear_arith)
                requires node_pages == (count + 127) / 128;
            assert(node_pages <= table_pages * 1024 < node_pages + 1024) by (nonlinear_arith)
                requires table_pages == (node_pages + 1023) / 1024;
            assert(table_pages <= 1024) by (nonlinear_arith)
                requires count <= 134217728, node_pages == (count + 127) / 128, table_pages == (node_pages + 1023) / 1024;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(root_span)))]
        let claimed = claims.claim(root.offset(), PAGE);
        if !claimed {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut table_spans: Map<int, Span> = Map::tracked_empty();
            let tracked mut page_spans: Map<int, Span> = Map::tracked_empty();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&root_span), Tracked(&mut table_spans));
        let tables = Self::check_tables(bytes, header, claims, root, table_pages)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&table_spans), Tracked(&mut page_spans));
        let pages = Self::check_pages(bytes, header, claims, &tables, node_pages)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(*header), Tracked(&page_spans));
        let blank = Self::blank_tail(bytes, count, &pages);
        if !blank {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Tracked(root_span),
            Tracked(table_spans),
            Tracked(page_spans)
        );
        let nodes = Self::assemble(count, root, tables, pages);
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
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= part@.len(),
                forall|x: int| 0 <= x < k ==> #[trigger] part@[x] == 0,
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(root_span): Tracked<Span>, Tracked(table_spans): Tracked<Map<int, Span>>, Tracked(page_spans): Tracked<Map<int, Span>>
        ensures
            r.count == count,
            r.root == root,
            r.tables@ == tables@,
            r.pages@ == pages@,
            r.root_span@ == root_span,
            r.table_spans@ == table_spans,
            r.page_spans@ == page_spans,
    ))]
    fn assemble(count: u64, root: PageId, tables: Vec<PageId>, pages: Vec<PageId>) -> Self {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {root_span: Tracked(root_span), table_spans: Tracked(table_spans), page_spans: Tracked(page_spans)}
        Self {
            count,
            root,
            tables,
            pages,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            root_span: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            table_spans: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            page_spans: erased!(Tracked),
        }
    }

    /// The first `count` table pages the root lists, taking each page's token from `claims` into
    /// `spans`, empty; `None` when one cannot be taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(root_span): Tracked<&Span>, Tracked(spans): Tracked<&mut Map<int, Span>>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
            root_span.id() == header.id(),
            root_span.start() == root.id() * PAGE,
            root_span.bytes().len() == PAGE,
            count <= FANOUT,
            *old(spans) == Map::<int, Span>::empty(),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(tables) ==> {
                &&& tables@.len() == count
                &&& forall|t: int| 0 <= t < count ==> {
                    &&& #[trigger] final(spans).contains_key(t)
                    &&& final(spans)[t].id() == header.id()
                    &&& final(spans)[t].start() == tables@[t].id() * PAGE
                    &&& final(spans)[t].bytes().len() == PAGE
                    &&& entry(*root_span, t) == tables@[t].id()
                }
            },
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proofs read the header")
    )]
    fn check_tables<M: Memory>(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        root: PageId,
        count: u64,
    ) -> Option<Vec<PageId>> {
        let mut tables: Vec<PageId> = Vec::new();
        let mut t: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                root_span.id() == header.id(),
                root_span.start() == root.id() * PAGE,
                root_span.bytes().len() == PAGE,
                count <= FANOUT,
                t <= count,
                tables@.len() == t,
                forall|u: int| 0 <= u < t ==> {
                    &&& #[trigger] spans.contains_key(u)
                    &&& spans[u].id() == header.id()
                    &&& spans[u].start() == tables@[u].id() * PAGE
                    &&& spans[u].bytes().len() == PAGE
                    &&& entry(*root_span, u) == tables@[u].id()
                },
            decreases count - t,
        ))]
        while t < count {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(root_span));
            let id = bytes.read_u32(root.offset() + 4 * t);
            let page = PageId::new(id);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(root_span.at(root.id() * PAGE + 4 * t, 4) == root_span.bytes().subrange(4 * t, 4 * t + 4));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let claimed = claims.claim(page.offset(), PAGE);
            if !claimed {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                spans.tracked_insert(t as int, span);
            }
            tables.push(page);
            t += 1;
        }
        Some(tables)
    }

    /// The first `count` node pages the table pages `tables` list, taking each page's token from
    /// `claims` into `spans`, empty; `None` when one cannot be taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(table_spans): Tracked<&Map<int, Span>>, Tracked(spans): Tracked<&mut Map<int, Span>>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
            count <= tables@.len() * FANOUT,
            tables@.len() <= FANOUT,
            forall|t: int| 0 <= t < tables@.len() ==> {
                &&& #[trigger] table_spans.contains_key(t)
                &&& table_spans[t].id() == header.id()
                &&& table_spans[t].start() == tables@[t].id() * PAGE
                &&& table_spans[t].bytes().len() == PAGE
            },
            *old(spans) == Map::<int, Span>::empty(),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(pages) ==> {
                &&& pages@.len() == count
                &&& forall|j: int| 0 <= j < count ==> {
                    &&& #[trigger] final(spans).contains_key(j)
                    &&& final(spans)[j].id() == header.id()
                    &&& final(spans)[j].start() == pages@[j].id() * PAGE
                    &&& final(spans)[j].bytes().len() == PAGE
                }
                &&& forall|t: int, k: int| 0 <= t < tables@.len() && 0 <= k < FANOUT && t * FANOUT + k < count
                    ==> #[trigger] entry(table_spans[t], k) == pages@[t * FANOUT + k].id()
            },
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "Verus proves the lengths below 2^20 and every index in bounds"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proofs read the header")
    )]
    fn check_pages<M: Memory>(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        tables: &[PageId],
        count: u64,
    ) -> Option<Vec<PageId>> {
        let mut pages: Vec<PageId> = Vec::new();
        let mut j: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                count <= tables@.len() * FANOUT,
                tables@.len() <= FANOUT,
                forall|t: int| 0 <= t < tables@.len() ==> {
                    &&& #[trigger] table_spans.contains_key(t)
                    &&& table_spans[t].id() == header.id()
                    &&& table_spans[t].start() == tables@[t].id() * PAGE
                    &&& table_spans[t].bytes().len() == PAGE
                },
                j <= count,
                pages@.len() == j,
                forall|i: int| 0 <= i < j ==> {
                    &&& #[trigger] spans.contains_key(i)
                    &&& spans[i].id() == header.id()
                    &&& spans[i].start() == pages@[i].id() * PAGE
                    &&& spans[i].bytes().len() == PAGE
                    &&& entry(table_spans[i / 1024], i % 1024) == pages@[i].id()
                },
            decreases count - j,
        ))]
        while j < count {
            let t = j / FANOUT;
            let k = j % FANOUT;
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(j as int, FANOUT as int);
                assert(t < tables@.len()) by (nonlinear_arith)
                    requires j == 1024 * t + k, 0 <= k, j < count, count <= tables@.len() * 1024;
                assert(table_spans.contains_key(t as int));
            }
            let table = tables[t as usize];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(table_spans.tracked_borrow(t as int)));
            let id = bytes.read_u32(table.offset() + 4 * k);
            let page = PageId::new(id);
            #[cfg(verus_keep_ghost)]
            proof! {
                let span = table_spans[t as int];
                assert(span.at(table.id() * PAGE + 4 * k, 4) == span.bytes().subrange(4 * k, 4 * k + 4));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let claimed = claims.claim(page.offset(), PAGE);
            if !claimed {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                spans.tracked_insert(j as int, span);
            }
            pages.push(page);
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|t: int, k: int| 0 <= t < tables@.len() && 0 <= k < FANOUT && t * FANOUT + k < count
                implies #[trigger] entry(table_spans[t], k) == pages@[t * FANOUT + k].id() by {
                let i = t * 1024 + k;
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, 1024, t, k);
                assert(spans.contains_key(i));
            }
        }
        Some(pages)
    }
}

#[cfg(test)]
impl Nodes {
    /// The node pages, in order.
    pub(crate) fn page_ids(&self) -> &[PageId] {
        &self.pages
    }
}
