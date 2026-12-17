//! The steps of a checked open of a memory a graph saved: each check finds what the graph left
//! where it left it, free, and takes only its own.

use crate::edge::Label;
use crate::graph::Kept;
use crate::graph::kept::left::{holds_unit, left_free, lemma_left_free, lemma_left_start, took_in};
use crate::graph::kept::{held, in_page_zero, maps};
use crate::labels::{TABLE_PAGES, in_table, table_byte, table_left};
use crate::store::memory::Memory;
use crate::store::{GRAPH_AREA, Marks, PAGE, Span, Store, minted_in, parts_unit, reach, view};
use vstd::prelude::*;

verus! {

/// A store opened from memory `memory` a graph saved, with marks `m0`, holds the saved store's
/// nodes, leaves free every token the graph kept past page 0 and every byte it owned, and leaves
/// the label table to read back from page 0's area token `area`.
pub(super) proof fn lemma_opened<M: Memory>(k: Kept<M>, memory: &M, s0: &Store<M>, m0: Marks, area: Span)
    requires
        k.holds(memory),
        k.apart_in(view(memory)),
        s0.wf(),
        s0.model() == k.saved.model(),
        s0.read_from(view(memory)),
        m0.len() == view(memory).len(),
        m0.len() % 16 == 0,
        forall|u: int| 0 <= u < m0.len() / 16 && #[trigger] m0.taken(u)
            ==> u < 256 || parts_unit(k.saved.model(), minted_in(view(memory)), u),
        area.start() == GRAPH_AREA,
        area.bytes() == view(memory).subrange(GRAPH_AREA as int, PAGE as int),
    ensures
        left_free(maps(k), k.saved.id(), k.saved.owned(), 0, m0),
        table_left(area.bytes(), m0),
        area.bytes() == k.labels.tokens()[-1].bytes(),
        s0.nodes() == k.store.nodes(),
        forall|i: int| 0 <= i < s0.nodes() ==> #[trigger] s0.spec_record_at(i) == k.store.spec_record_at(i)
            && s0.record_bytes(i) == k.store.record_bytes(i),
        s0.tally_fields() == k.store.tally_fields(),
        s0.census_fields() == k.store.census_fields(),
{
    let contents = view(memory);
    let ms = maps(k);
    let id = k.saved.id();
    let model = k.saved.model();
    s0.lemma_read_alike(&k.store, contents);
    lemma_left_start(ms, id, k.saved.owned(), m0, model, minted_in(contents));
    let kl = k.labels;
    kl.lemma_page_zero(id);
    assert(ms[0] == kl.tokens());
    assert forall|j: int, a: nat| kl.tokens().contains_key(j) && kl.tokens()[j].id() == id && j >= 0
        && #[trigger] reach(kl.tokens(), j).contains(a) implies m0.free_at(a as int) by {
        assert(held(ms, id, 0, j) && !in_page_zero(0, j));
    }
    assert forall|i: int, j: int| kl.tokens().contains_key(i) && kl.tokens().contains_key(j) && i != j
        && kl.tokens()[i].id() == id && kl.tokens()[j].id() == id
        implies #[trigger] reach(kl.tokens(), i).disjoint(#[trigger] reach(kl.tokens(), j)) by {
        assert(held(ms, id, 0, i) && held(ms, id, 0, j));
    }
    kl.lemma_table_left(id, m0);
    let t = kl.tokens()[-1];
    assert(held(ms, id, 0, -1));
    assert(ms[0][-1] == t);
    assert(reach(ms[0], -1).contains((PAGE - 1) as nat));
    assert(area.bytes().len() == t.bytes().len());
    assert forall|i: int| 0 <= i < t.bytes().len() implies #[trigger] t.bytes()[i] == area.bytes()[i] by {
        let a = (GRAPH_AREA + i) as nat;
        assert(reach(ms[0], -1).contains(a));
        assert(contents[a as int] == t.bytes()[a - t.start()]);
    }
    assert(area.bytes() =~= t.bytes());
}

/// The label table read back from a memory a graph saved says of every label what the graph's
/// did, and leaves free every token past it and every byte the graph owned.
pub(super) proof fn lemma_labels_read<M: Memory>(
    k: Kept<M>,
    memory: &M,
    m0: Marks,
    m1: Marks,
    area: Span,
    labels: &crate::labels::Labels,
)
    requires
        k.holds(memory),
        k.apart_in(view(memory)),
        left_free(maps(k), k.saved.id(), k.saved.owned(), 0, m0),
        area.bytes() == k.labels.tokens()[-1].bytes(),
        m0.len() % 16 == 0,
        m1.len() == m0.len(),
        labels.wf(),
        forall|l: Label| #[trigger] labels.entry_of(l) == table_byte(area.bytes(), view(memory), l.number() as int),
        forall|u: int| 0 <= u < m0.len() / 16 && #[trigger] m1.taken(u)
            ==> m0.taken(u) || in_table(area.bytes(), TABLE_PAGES as int, u),
    ensures
        left_free(maps(k), k.saved.id(), k.saved.owned(), 1, m1),
        forall|l: Label| #[trigger] labels.width_of(l) == k.labels.width_of(l),
        forall|l: Label| #[trigger] labels.used(l) == k.labels.used(l),
{
    let contents = view(memory);
    let ms = maps(k);
    let id = k.saved.id();
    let kl = k.labels;
    assert(ms[0] == kl.tokens());
    assert forall|j: int| 0 <= j < TABLE_PAGES && #[trigger] kl.tokens().contains_key(j) && kl.tokens()[j].id() == id
        && kl.tokens()[j].bytes().len() > 0 implies kl.tokens()[j].end() <= contents.len()
        && kl.tokens()[j].bytes() == contents.subrange(kl.tokens()[j].start() as int, kl.tokens()[j].end() as int) by {
        let t = kl.tokens()[j];
        assert(held(ms, id, 0, j));
        assert(ms[0][j] == t);
        assert(reach(ms[0], j).contains((t.end() - 1) as nat));
        assert forall|i: int| 0 <= i < t.bytes().len()
            implies #[trigger] t.bytes()[i] == contents.subrange(t.start() as int, t.end() as int)[i] by {
            let a = (t.start() + i) as nat;
            assert(reach(ms[0], j).contains(a));
            assert(contents[a as int] == t.bytes()[a - t.start()]);
        }
        assert(t.bytes() =~= contents.subrange(t.start() as int, t.end() as int));
    }
    kl.lemma_read_back(id, contents);
    assert forall|l: Label| #[trigger] labels.entry_of(l) == kl.entry_of(l) by {
        assert(kl.entry_of(l) == table_byte(kl.tokens()[-1].bytes(), contents, l.number() as int));
    }
    labels.lemma_same_entries(&kl);
    assert forall|u: int| 0 <= u < m0.len() / 16 && #[trigger] m1.taken(u) && !m0.taken(u)
        implies exists|t: int, j: int| 0 <= t < 1 && held(ms, id, t, j) && !in_page_zero(t, j)
            && #[trigger] holds_unit(ms[t][j], u) by {
        let j = kl.lemma_table_unit(id, u);
        assert(held(ms, id, 0, j) && !in_page_zero(0, j) && holds_unit(ms[0][j], u));
    }
    assert(took_in(ms, id, m0, m1, 0, 1));
    lemma_left_free(ms, id, k.saved.owned(), m0, m1, 0, 1);
}

} // verus!
