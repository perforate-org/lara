//! What a saved node table tells a checked open: gathering the tokens of its pages shows they
//! are distinct, past the header and hold what the table says, so [`super::Nodes::check`] takes
//! them back.

use super::*;

verus! {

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
        forall|u: int, a: nat| 0 <= u && #[trigger] ids_of(list).contains((u / 256) as nat) && #[trigger] in_unit(u, a)
            ==> after.dom().contains(a) && !before.dom().contains(a),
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
    assert forall|u: int, a: nat| 0 <= u && #[trigger] ids.contains((u / 256) as nat) && #[trigger] in_unit(u, a)
        implies after.dom().contains(a) && !before.dom().contains(a) by {
        let i = choose|i: int| 0 <= i < n && ids[i] == (u / 256) as nat;
        assert(list[i].id() * PAGE <= a < list[i].id() * PAGE + PAGE) by (nonlinear_arith)
            requires list[i].id() == u / 256, u >= 0, 16 * u <= a < 16 * u + 16;
        assert(reach(spans, places(n)[i]).contains(a));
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
            forall|u: int, a: nat| #[trigger] unit(self.model(), u) && #[trigger] in_unit(u, a)
                ==> final(into)@.dom().contains(a) && !old(into)@.dom().contains(a),
            shaped(self.model(), header),
            forall|contents: Seq<u8>| agrees(final(into)@, contents) ==> #[trigger] laid_in(self.model(), header, contents),
            forall|contents: Seq<u8>| agrees(final(into)@, contents) ==> #[trigger] self.records_in(contents),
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
        assert forall|u: int, a: nat| #[trigger] unit(model, u) && #[trigger] in_unit(u, a)
            implies three.dom().contains(a) && !first.dom().contains(a) by {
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
        assert forall|contents: Seq<u8>| agrees(three, contents) implies #[trigger] self.records_in(contents) by {
            assert forall|i: int| 0 <= i < count implies #[trigger] self.spec_record_at(i) == record_place(model.2, i) by {
                self.lemma_record(header, i, 0, RECORD as int);
            }
            assert forall|i: int| 0 <= i < count implies #[trigger] self.record_bytes(i)
                == contents.subrange(record_place(model.2, i), record_place(model.2, i) + RECORD) by {
                self.lemma_record(header, i, 0, RECORD as int);
                let j = i / PER_PAGE as int;
                let at = (i % PER_PAGE as int) * RECORD as int;
                assert(0 <= at && at + RECORD <= PAGE) by (nonlinear_arith)
                    requires at == (i % PER_PAGE as int) * RECORD as int, 0 <= i;
                assert(ps.contains_key(j));
                assert(model.2[j] == pages[j].id());
                assert(record_place(model.2, i) == pages[j].id() * PAGE + at);
                assert(three.dom().contains((pages[j].id() * PAGE + 4095) as nat));
                assert forall|k: int| 0 <= k < RECORD implies #[trigger] self.record_bytes(i)[k]
                    == contents.subrange(record_place(model.2, i), record_place(model.2, i) + RECORD)[k] by {
                    let a = (pages[j].id() * PAGE + (at + k)) as nat;
                    assert(three.dom().contains(a));
                    assert(three[a] == ps[j].bytes()[at + k]);
                }
                assert(self.record_bytes(i) =~= contents.subrange(record_place(model.2, i), record_place(model.2, i) + RECORD));
            }
        }
    }
}

} // verus!
