//! Checking a node table read from bytes nothing vouches for, for [`super`].

#[cfg(verus_keep_ghost)]
use super::*;
use super::{FANOUT, MAX_NODES, Nodes, PER_PAGE, RECORD, ROOT_FANOUT};
use crate::store::bytes::Bytes;
use crate::store::claims::Claims;
use crate::store::header::{Header, PAGE, field};
use crate::store::memory::Memory;
use crate::store::pages::{MAX_PAGES, PAGE_LEN, PageId};
use alloc::vec::Vec;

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
        proof! {
            let ghost before = page_spans;
            lemma_pages_apart(&mut page_spans, pages@, header.id());
            assert forall|i: int| count <= i < pages@.len() * PER_PAGE implies #[trigger] page_spans[i / PER_PAGE as int].bytes()
                == before[i / PER_PAGE as int].bytes() by {
                assert(0 <= i / 128 < pages@.len()) by (nonlinear_arith)
                    requires count <= i, i < pages@.len() * 128, count >= 0;
            }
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
    pub(super) fn assemble(
        count: u64,
        roots: Vec<PageId>,
        tables: Vec<PageId>,
        pages: Vec<PageId>,
    ) -> Self {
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
        // Bound: capped: the root pages, at most `ROOTS`, as `open` checks.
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
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the pages listed are untaken whenever the table was left whole"
    )]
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
        // Bound: nodes: the node pages, fewer than the pages made, as `open` checks.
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
