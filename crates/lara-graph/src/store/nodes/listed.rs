//! Where the node table a store saved lies, as reopening it reads the header and the memory:
//! the root pages the header names, the table pages they list and the node pages those list,
//! each a page the store made.

use super::*;

verus! {

/// `n` divided by `d`, rounded up.
pub(crate) open spec fn up(n: int, d: int) -> int {
    (n + d - 1) / d
}

/// The node pages a store of `nodes` nodes lists.
pub(crate) open spec fn node_pages_of(nodes: int) -> int {
    up(nodes, PER_PAGE as int)
}

/// The node table pages a store of `nodes` nodes lists.
pub(crate) open spec fn table_pages_of(nodes: int) -> int {
    up(node_pages_of(nodes), FANOUT as int)
}

/// The root pages a store of `nodes` nodes lists.
pub(crate) open spec fn root_pages_of(nodes: int) -> int {
    up(table_pages_of(nodes), ROOT_FANOUT as int)
}

/// Page `id` is one the store made of `minted`, past the header's.
pub(crate) open spec fn made(id: int, minted: int) -> bool {
    1 <= id < minted
}

/// The page id at byte `at` of `contents`.
pub(crate) open spec fn id_at(contents: Seq<u8>, at: int) -> int {
    u32_of(contents.subrange(at, at + 4)) as int
}

/// Node table page `t`, as the root pages in `contents` list it.
pub(crate) open spec fn table_at(contents: Seq<u8>, t: int) -> int {
    id_at(contents, field_at(contents, field::NODE_ROOTS + t / ROOT_FANOUT as int) * PAGE + 4 * (t % ROOT_FANOUT as int))
}

/// Node page `j`, as the node table pages in `contents` list it.
pub(crate) open spec fn node_page_at(contents: Seq<u8>, j: int) -> int {
    id_at(contents, table_at(contents, j / FANOUT as int) * PAGE + 4 * (j % FANOUT as int))
}

/// What a reopening reads of the node table in `contents`: as few nodes as the store holds,
/// as many root pages as the header names, and the root, table and node pages it reads, each
/// one the store made.
pub(crate) open spec fn readable(contents: Seq<u8>) -> bool {
    let minted = field_at(contents, field::MINTED as int) as int;
    let nodes = field_at(contents, field::NODES as int) as int;
    &&& nodes <= MAX_NODES
    &&& root_pages_of(nodes) <= ROOTS
    &&& forall|r: int| 0 <= r < root_pages_of(nodes)
        ==> made(#[trigger] field_at(contents, field::NODE_ROOTS + r) as int, minted)
    &&& forall|t: int| 0 <= t < table_pages_of(nodes) ==> made(#[trigger] table_at(contents, t), minted)
    &&& forall|j: int| 0 <= j < node_pages_of(nodes) ==> made(#[trigger] node_page_at(contents, j), minted)
    &&& node_pages_of(nodes) < minted
}

/// Pages listed once each, all made of `minted`, are fewer than `minted`.
pub(crate) proof fn lemma_few_pages(list: Seq<PageId>, minted: int)
    requires
        distinct_pages(list),
        1 <= minted,
        forall|j: int| 0 <= j < list.len() ==> made(#[trigger] list[j].id() as int, minted),
    ensures
        list.len() < minted,
{
    let ids = list.map_values(|p: PageId| p.id() as int);
    assert(ids.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < ids.len() && 0 <= b < ids.len() && a != b
            implies ids[a] != ids[b] by {
            if a < b {
                assert(list[a].id() != list[b].id());
            } else {
                assert(list[b].id() != list[a].id());
            }
        }
    }
    ids.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(1, minted);
    assert forall|x: int| ids.to_set().contains(x) implies vstd::set_lib::set_int_range(1, minted).contains(x) by {
        let j = choose|j: int| 0 <= j < ids.len() && ids[j] == x;
        assert(made(list[j].id() as int, minted));
    }
    vstd::set_lib::lemma_len_subset(ids.to_set(), vstd::set_lib::set_int_range(1, minted));
}

/// Rounding up keeps order: what `n` items need of units of `d` is at most `m` once `n` fit in
/// `m` of them.
proof fn lemma_up_within(n: int, d: int, m: int)
    requires
        0 <= n <= m * d,
        0 < d,
        0 <= m,
    ensures
        up(n, d) <= m,
{
    assert(up(n, d) <= m) by (nonlinear_arith)
        requires 0 <= n <= m * d, 0 < d, 0 <= m;
}

/// Entry `t` of lists of `d` entries each is entry `t % d` of list `t / d`.
proof fn lemma_split(t: int, d: int)
    requires
        0 <= t,
        0 < d,
    ensures
        0 <= t % d < d,
        t / d >= 0,
        (t / d) * d + t % d == t,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t, d);
    vstd::arithmetic::div_mod::lemma_mod_bound(t, d);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(t, d);
    assert((t / d) * d == d * (t / d)) by (nonlinear_arith);
}

/// `h1` and `p1` are `h0` and `p0` as a proof that borrowed them left them: the same header
/// fields and name, and the allocator as well formed under `header` with the same pages.
pub(crate) open spec fn still<M: Memory>(h0: Header, h1: Header, p0: Pages, p1: Pages, header: &Header, bytes: &Bytes<M>) -> bool {
    &&& h1.wf()
    &&& h1.id() == h0.id()
    &&& h1.named() == h0.named()
    &&& forall|f: int| #[trigger] h1.value(f) == h0.value(f)
    &&& p1.wf(header, bytes)
    &&& p1.spare() == p0.spare()
    &&& p1.free_list() == p0.free_list()
}

impl Nodes {
    /// A page of the table whose token `t` the table holds is one the store made.
    proof fn lemma_made<M: Memory>(
        header: &Header,
        tracked head: &mut Header,
        tracked pages: &mut Pages,
        tracked bytes: &Bytes<M>,
        tracked t: &Span,
        id: nat,
    )
        requires
            old(head).wf(),
            old(head).id() == header.id(),
            old(pages).wf(header, bytes),
            t.id() == header.id(),
            t.start() == id * PAGE,
            t.bytes().len() == PAGE,
        ensures
            still(*old(head), *final(head), *old(pages), *final(pages), header, bytes),
            made(id as int, header.value(field::MINTED as int) as int),
    {
        pages.lemma_minted(header, bytes, t);
        head.lemma_past(t);
        let minted = header.value(field::MINTED as int) as int;
        assert(made(id as int, minted)) by (nonlinear_arith)
            requires id * 4096 + 4096 <= minted * 4096, id * 4096 >= 1024;
    }

    /// The first `n` root pages are pages the store made.
    proof fn lemma_roots_made<M: Memory>(
        tracked &self,
        header: &Header,
        tracked head: &mut Header,
        tracked pages: &mut Pages,
        tracked bytes: &Bytes<M>,
        n: int,
    )
        requires
            self.wf(header),
            old(head).wf(),
            old(head).id() == header.id(),
            old(pages).wf(header, bytes),
            0 <= n <= self.roots@.len(),
        ensures
            still(*old(head), *final(head), *old(pages), *final(pages), header, bytes),
            forall|r: int| 0 <= r < n ==> made(#[trigger] self.roots@[r].id() as int, header.value(field::MINTED as int) as int),
        decreases n,
    {
        if n > 0 {
            self.lemma_roots_made(header, head, pages, bytes, n - 1);
            let r = n - 1;
            let tracked t = self.root_spans.borrow().tracked_borrow(r);
            Self::lemma_made(header, head, pages, bytes, t, self.roots@[r].id());
        }
    }

    /// The first `n` table pages are pages the store made, listed where the root pages in the
    /// memory list them.
    proof fn lemma_tables_made<M: Memory>(
        tracked &self,
        header: &Header,
        tracked head: &mut Header,
        tracked pages: &mut Pages,
        tracked bytes: &Bytes<M>,
        n: int,
    )
        requires
            self.wf(header),
            old(head).wf(),
            old(head).id() == header.id(),
            old(pages).wf(header, bytes),
            bytes.wf(),
            bytes.id() == header.id(),
            forall|f: int| 0 <= f < FIELDS ==> #[trigger] header.value(f) == field_at(bytes.contents(), f),
            0 <= n <= self.tables@.len(),
        ensures
            still(*old(head), *final(head), *old(pages), *final(pages), header, bytes),
            forall|t: int| 0 <= t < n ==> {
                &&& made(#[trigger] self.tables@[t].id() as int, header.value(field::MINTED as int) as int)
                &&& table_at(bytes.contents(), t) == self.tables@[t].id()
            },
        decreases n,
    {
        if n > 0 {
            self.lemma_tables_made(header, head, pages, bytes, n - 1);
            let t = n - 1;
            let tracked span = self.table_spans.borrow().tracked_borrow(t);
            Self::lemma_made(header, head, pages, bytes, span, self.tables@[t].id());
            let (r, k) = (t / ROOT_FANOUT as int, t % ROOT_FANOUT as int);
            lemma_split(t, ROOT_FANOUT as int);
            assert(r < self.roots@.len()) by (nonlinear_arith)
                requires r * 1024 + k == t, t < self.tables@.len(), self.tables@.len() <= self.roots@.len() * 1024, 0 <= k;
            assert(entry(self.root_spans@[r], k) == self.tables@[r * ROOT_FANOUT + k].id());
            assert(self.root_spans@.contains_key(r));
            let tracked root = self.root_spans.borrow().tracked_borrow(r);
            let at = self.roots@[r].id() * PAGE + 4 * k;
            bytes.lemma_holds(root, at, 4);
            assert(root.at(at, 4) =~= root.bytes().subrange(4 * k, 4 * k + 4));
            assert(header.value(field::NODE_ROOTS + r) == self.roots@[r].id());
        }
    }

    /// The first `n` node pages are pages the store made, listed where the table pages in the
    /// memory list them.
    proof fn lemma_pages_made<M: Memory>(
        tracked &self,
        header: &Header,
        tracked head: &mut Header,
        tracked pages: &mut Pages,
        tracked bytes: &Bytes<M>,
        n: int,
    )
        requires
            self.wf(header),
            old(head).wf(),
            old(head).id() == header.id(),
            old(pages).wf(header, bytes),
            bytes.wf(),
            bytes.id() == header.id(),
            forall|t: int| 0 <= t < self.tables@.len() ==> #[trigger] table_at(bytes.contents(), t) == self.tables@[t].id(),
            0 <= n <= self.pages@.len(),
        ensures
            still(*old(head), *final(head), *old(pages), *final(pages), header, bytes),
            forall|j: int| 0 <= j < n ==> {
                &&& made(#[trigger] self.pages@[j].id() as int, header.value(field::MINTED as int) as int)
                &&& node_page_at(bytes.contents(), j) == self.pages@[j].id()
            },
        decreases n,
    {
        if n > 0 {
            self.lemma_pages_made(header, head, pages, bytes, n - 1);
            let j = n - 1;
            let tracked span = self.page_spans.borrow().tracked_borrow(j);
            Self::lemma_made(header, head, pages, bytes, span, self.pages@[j].id());
            let (t, k) = (j / FANOUT as int, j % FANOUT as int);
            lemma_split(j, FANOUT as int);
            assert(t < self.tables@.len()) by (nonlinear_arith)
                requires t * 1024 + k == j, j < self.pages@.len(), self.pages@.len() <= self.tables@.len() * 1024, 0 <= k;
            assert(entry(self.table_spans@[t], k) == self.pages@[t * FANOUT + k].id());
            assert(self.table_spans@.contains_key(t));
            let tracked table = self.table_spans.borrow().tracked_borrow(t);
            let at = self.tables@[t].id() * PAGE + 4 * k;
            bytes.lemma_holds(table, at, 4);
            assert(table.at(at, 4) =~= table.bytes().subrange(4 * k, 4 * k + 4));
        }
    }

    /// What a reopening reads of the node table in the memory is there: the table's own pages,
    /// each one the store made, listed as the table lists them.
    pub(crate) proof fn lemma_readable<M: Memory>(
        tracked &self,
        header: &Header,
        tracked head: &mut Header,
        tracked pages: &mut Pages,
        tracked bytes: &Bytes<M>,
    )
        requires
            self.wf(header),
            old(head).wf(),
            old(head).id() == header.id(),
            old(pages).wf(header, bytes),
            bytes.wf(),
            bytes.id() == header.id(),
            forall|f: int| 0 <= f < FIELDS ==> #[trigger] header.value(f) == field_at(bytes.contents(), f),
            1 <= header.value(field::MINTED as int),
        ensures
            still(*old(head), *final(head), *old(pages), *final(pages), header, bytes),
            readable(bytes.contents()),
    {
        let ghost (h0, p0) = (*head, *pages);
        let (roots, tables, ps) = (self.roots@, self.tables@, self.pages@);
        self.lemma_roots_made(header, head, pages, bytes, roots.len() as int);
        let ghost (h1, p1) = (*head, *pages);
        self.lemma_tables_made(header, head, pages, bytes, tables.len() as int);
        let ghost (h2, p2) = (*head, *pages);
        self.lemma_pages_made(header, head, pages, bytes, ps.len() as int);
        let contents = bytes.contents();
        let count = header.value(field::NODES as int) as int;
        let minted = header.value(field::MINTED as int) as int;
        lemma_up_within(count, PER_PAGE as int, ps.len() as int);
        lemma_up_within(ps.len() as int, FANOUT as int, tables.len() as int);
        lemma_up_within(node_pages_of(count), FANOUT as int, tables.len() as int);
        lemma_up_within(tables.len() as int, ROOT_FANOUT as int, roots.len() as int);
        lemma_up_within(table_pages_of(count), ROOT_FANOUT as int, roots.len() as int);
        assert forall|r: int| 0 <= r < root_pages_of(count)
            implies made(#[trigger] field_at(contents, field::NODE_ROOTS + r) as int, minted) by {
            assert(header.value(field::NODE_ROOTS + r) == roots[r].id());
        }
        assert forall|t: int| 0 <= t < table_pages_of(count) implies made(#[trigger] table_at(contents, t), minted) by {
            assert(made(tables[t].id() as int, minted));
        }
        assert forall|j: int| 0 <= j < node_pages_of(count) implies made(#[trigger] node_page_at(contents, j), minted) by {
            assert(made(ps[j].id() as int, minted));
        }
        assert(distinct_pages(ps));
        lemma_few_pages(ps, minted);
    }
}

} // verus!
