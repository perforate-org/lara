//! What a graph saved passes the header check a reopening makes: its counts agree with its
//! nodes, its two roots are pages the store minted, and so are the label table's pages.

use super::Kept;
use crate::graph::count::{lemma_in_states_most, lemma_loops_most};
use crate::labels::{TABLE_PAGES, listed};
use crate::store::memory::Memory;
use crate::store::{GRAPH_AREA, GRAPH_ROOTS, PAGE, Saved, Span, Store, graph_ok, minted_in, view};
use vstd::prelude::*;

verus! {

/// The pages of the first `n` that `area` lists, each held as a whole page in `tokens`, lie below
/// those minted in the memory holding `contents`.
proof fn lemma_listed_minted<M: Memory>(
    tracked saved: &mut Saved,
    store: &Store<M>,
    contents: Seq<u8>,
    tracked tokens: &Map<int, Span>,
    area: Seq<u8>,
    n: int,
)
    requires
        old(saved).holds(contents),
        old(saved).was(store),
        0 <= n <= TABLE_PAGES,
        forall|k: int| 0 <= k < TABLE_PAGES && #[trigger] listed(area, k) != 0 ==> {
            &&& tokens.contains_key(k)
            &&& tokens[k].id() == old(saved).id()
            &&& tokens[k].start() == listed(area, k) * PAGE
            &&& tokens[k].bytes().len() == PAGE
        },
    ensures
        final(saved).holds(contents),
        final(saved).was(store),
        final(saved).id() == old(saved).id(),
        final(saved).model() == old(saved).model(),
        final(saved).owned() == old(saved).owned(),
        forall|k: int| 0 <= k < n && #[trigger] listed(area, k) != 0 ==> listed(area, k) < minted_in(contents),
    decreases n,
{
    if n > 0 {
        lemma_listed_minted(saved, store, contents, tokens, area, n - 1);
        let k = n - 1;
        if listed(area, k) != 0 {
            let tracked t = tokens.tracked_borrow(k);
            saved.lemma_minted(store, contents, t);
            let p = listed(area, k) as int;
            let m = minted_in(contents) as int;
            assert(p * PAGE + PAGE <= m * PAGE);
            assert(p < m) by (nonlinear_arith)
                requires
                    p * 4096 + 4096 <= m * 4096,
            ;
        }
    }
}

/// A page's offset `r`, not 0, whose page ends by `m` pages, is of a page from 1 to below `m`.
proof fn lemma_page_below(r: int, m: int)
    requires
        r != 0,
        r % PAGE as int == 0,
        0 <= r,
        r + PAGE <= m * PAGE,
    ensures
        1 <= r / PAGE as int,
        (r / PAGE as int) < m,
{
    assert(r % 4096 == 0 && r > 0 && r + 4096 <= m * 4096 ==> 1 <= r / 4096 && r / 4096 < m) by (nonlinear_arith);
}

impl<M: Memory> Kept<M> {
    /// The memory the graph saved passes the header check a reopening makes ([`graph_ok`]).
    /// Showing it borrows the tokens the graph kept beside the store's, which `self` keeps.
    pub(in crate::graph) proof fn lemma_opens(tracked &mut self, memory: &M)
        requires
            old(self).holds(memory),
        ensures
            final(self).holds(memory),
            final(self).store == old(self).store,
            final(self).labels == old(self).labels,
            final(self).heads == old(self).heads,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).spills == old(self).spills,
            graph_ok(view(memory)),
    {
        let ghost contents = view(memory);
        let ghost store = self.store;
        let ghost id = store.id();
        self.saved.lemma_id(&store, contents);
        self.saved.lemma_fields(&store, contents);
        if store.tally_fields().3 == 0 {
            lemma_in_states_most(&store, store.nodes());
            lemma_loops_most(self.undirected());
        }
        self.postings.lemma_slot_of(&store);
        self.postings.lemma_slot(id);
        self.postings.lemma_root(&store);
        self.columns.lemma_slot_of(&store);
        self.columns.lemma_slot(id);
        self.columns.lemma_root(&store);
        self.labels.lemma_page_zero(id);
        self.labels.lemma_listed(id);
        let tracked slots = (self.index.0.tracked_borrow(-2), self.values.0.tracked_borrow(-2));
        self.saved.lemma_agree(contents, slots.0);
        self.saved.lemma_agree(contents, slots.1);
        assert(slots.0.bytes() =~= contents.subrange(GRAPH_ROOTS as int, GRAPH_ROOTS + 8));
        assert(slots.1.bytes() =~= contents.subrange(GRAPH_ROOTS + 8, GRAPH_ROOTS + 16));
        let m = minted_in(contents) as int;
        let roots = (self.postings.root_of() as int, self.columns.root_of() as int);
        if roots.0 != 0 {
            let tracked page = self.index.0.tracked_borrow(-1);
            self.saved.lemma_minted(&store, contents, page);
            lemma_page_below(roots.0, m);
        }
        if roots.1 != 0 {
            let tracked page = self.values.0.tracked_borrow(-1);
            self.saved.lemma_minted(&store, contents, page);
            lemma_page_below(roots.1, m);
        }
        let tracked area = self.tokens.tracked_borrow(-1);
        self.saved.lemma_agree(contents, area);
        let ghost bytes = area.bytes();
        lemma_listed_minted(&mut self.saved, &store, contents, &self.tokens, bytes, TABLE_PAGES as int);
        assert forall|k: int| 0 <= k < TABLE_PAGES implies
            #[trigger] crate::store::label_page(contents, k) == listed(bytes, k) as int by {
            let at = GRAPH_AREA + crate::store::LABEL_LIST + 4 * k;
            assert(contents.subrange(at, at + 4) =~= bytes.subrange(1984 + 4 * k, 1984 + 4 * k + 4));
        }
    }
}

} // verus!
