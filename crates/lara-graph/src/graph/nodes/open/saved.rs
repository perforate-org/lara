//! The steps of a checked open of a memory a graph saved: each check finds what the graph left
//! where it left it, free, and takes only its own.

use crate::bucket::Head;
use crate::edge::Direction;
use crate::edge::Label;
use crate::graph::Kept;
use crate::graph::count::{in_state, lemma_in_state_same};
use crate::graph::kept::left::{holds_unit, left_free, lemma_left_free, lemma_left_start, took_in};
use crate::graph::kept::{held, in_page_zero, maps};
use crate::graph::model::{
    Edge, alive, gone, half, is_at, labeled, labels_at, lemma_labels_kept, lemma_listed_owned,
    lemma_set_owned, lemma_store_kept, listed_at, mark_of, set_at, sound, undirected_ok, whole,
    width_at, word_of, word_ok,
};
use crate::graph::nodes::buckets::{lemma_half_ends, nodes_left};
use crate::graph::nodes::check::{in_spill, in_spills, node_left, spills_left};
use crate::graph::nodes::inline::is_inline;
use crate::graph::nodes::spill::{class_of, spilled_at};
use crate::labels::{TABLE_PAGES, in_table, table_byte, table_left};
use crate::node::NodeState;
use crate::store::memory::Memory;
use crate::store::{
    GRAPH_AREA, Marks, PAGE, SLAB_CLASSES, Span, Store, agrees, lemma_rebased, minted_in,
    parts_unit, reach, rebased, size_of, view,
};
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

/// The labels' extents a graph kept, as of the authority of the bytes `store` owns: what a check
/// of the memory opened again takes of them.
pub(super) open spec fn spills_as<M: Memory>(k: Kept<M>, store: &Store<M>) -> Map<int, Span> {
    k.spills.map_values(|t: Span| rebased(t, store.owned_token()))
}

/// A store opened again from a memory a graph saved, past its label table, leaves every node's
/// labels as the graph did, where nothing took them, each extent within the token the graph kept.
pub(super) proof fn lemma_spills_left<M: Memory>(k: Kept<M>, memory: &M, s1: &Store<M>, m1: Marks)
    requires
        k.holds(memory),
        k.apart_in(view(memory)),
        left_free(maps(k), k.saved.id(), k.saved.owned(), 1, m1),
        s1.wf(),
        m1.spares(s1.owned()),
        agrees(s1.owned(), view(memory)),
        s1.nodes() == k.store.nodes(),
        forall|i: int| 0 <= i < s1.nodes() ==> #[trigger] s1.record_bytes(i) == k.store.record_bytes(i),
    ensures
        spills_left(s1, spills_as(k, s1), m1, view(memory)),
        forall|n: int, u: int| 0 <= n < s1.nodes() && #[trigger] in_spill(s1, n, u)
            ==> held(maps(k), k.saved.id(), 1, n) && holds_unit(maps(k)[1][n], u),
        forall|n: int| 0 <= n < s1.nodes() && !is_inline(#[trigger] word_of(s1, n))
            ==> spills_as(k, s1)[n].bytes() == k.spills[n].bytes(),
{
    let contents = view(memory);
    let ms = maps(k);
    let id = k.saved.id();
    let sp = spills_as(k, s1);
    s1.lemma_owned_token();
    assert(ms[1] == k.spills);
    assert forall|n: int| 0 <= n < s1.nodes() implies {
        &&& #[trigger] node_left(s1, sp, n, m1, contents)
        &&& !is_inline(word_of(s1, n)) ==> {
            &&& held(ms, id, 1, n)
            &&& sp[n].bytes() == k.spills[n].bytes()
            &&& k.spills[n].start() == spilled_at(word_of(s1, n))
            &&& k.spills[n].bytes().len() == size_of(class_of(word_of(s1, n)))
        }
    } by {
        assert(s1.record_bytes(n) == k.store.record_bytes(n));
        let w = word_of(s1, n);
        assert(w == word_of(&k.store, n));
        assert(labels_at(&k.store, k.spills, n));
        assert(word_ok(k.store.id(), k.spills, n, w));
        if !is_inline(w) {
            let t = k.spills[n];
            let c = class_of(w);
            assert(held(ms, id, 1, n));
            let r = rebased(t, s1.owned_token());
            lemma_rebased(t, s1.owned_token());
            assert(sp[n] == r);
            assert forall|a: int| t.start() <= a < t.start() + t.bytes().len() implies {
                &&& #[trigger] m1.free_at(a)
                &&& a < contents.len()
                &&& contents[a] == t.bytes()[a - t.start()]
                &&& s1.owned().dom().contains(a as nat)
                &&& s1.owned()[a as nat] == contents[a]
            } by {
                assert(reach(ms[1], n).contains(a as nat));
            }
            assert(r.bytes() =~= t.bytes()) by {
                assert forall|i: int| 0 <= i < t.bytes().len() implies #[trigger] r.bytes()[i] == t.bytes()[i] by {
                    assert(m1.free_at(t.start() + i));
                }
            }
            let at = spilled_at(w);
            let len = size_of(c);
            assert(len % 16 == 0 && len > 0 && len <= 4096) by {
                assert(0 <= c <= SLAB_CLASSES);
            }
            assert(at <= 0xffff_ffff_ffff_ffffu64 / 65536 * 16) by (nonlinear_arith)
                requires at == (w / 65536) as int * 16, w <= 0xffff_ffff_ffff_ffffu64;
            m1.lemma_fits(at, len as int);
            assert(m1.free_at(at + len - 1));
            assert(contents.subrange(at, at + len) =~= t.bytes()) by {
                assert forall|i: int| 0 <= i < len implies #[trigger] contents.subrange(at, at + len)[i] == t.bytes()[i] by {
                    assert(m1.free_at(at + i));
                }
            }
        }
    }
    assert forall|n: int, m: int, u: int| 0 <= n < s1.nodes() && 0 <= m < s1.nodes() && n != m
        && #[trigger] in_spill(s1, n, u) implies !#[trigger] in_spill(s1, m, u) by {
        assert(node_left(s1, sp, n, m1, contents));
        assert(node_left(s1, sp, m, m1, contents));
        if in_spill(s1, m, u) {
            let a = (16 * u) as nat;
            assert(reach(ms[1], n).contains(a));
            assert(reach(ms[1], m).contains(a));
            assert(reach(ms[1], n).disjoint(reach(ms[1], m)));
        }
    }
    assert forall|n: int, u: int| 0 <= n < s1.nodes() && #[trigger] in_spill(s1, n, u)
        implies held(ms, id, 1, n) && holds_unit(ms[1][n], u) by {
        assert(node_left(s1, sp, n, m1, contents));
    }
    assert forall|n: int| 0 <= n < s1.nodes() && !is_inline(#[trigger] word_of(s1, n))
        implies sp[n].bytes() == k.spills[n].bytes() by {
        assert(node_left(s1, sp, n, m1, contents));
    }
}

/// Checking the nodes' labels takes only units of the extents the graph kept of them, and so
/// leaves free every token past them and every byte the graph owned.
pub(super) proof fn lemma_spills_took<M: Memory>(k: Kept<M>, memory: &M, s1: &Store<M>, m1: Marks, m2: Marks)
    requires
        k.apart_in(view(memory)),
        left_free(maps(k), k.saved.id(), k.saved.owned(), 1, m1),
        m1.len() % 16 == 0,
        m2.len() == m1.len(),
        forall|n: int, u: int| 0 <= n < s1.nodes() && #[trigger] in_spill(s1, n, u)
            ==> held(maps(k), k.saved.id(), 1, n) && holds_unit(maps(k)[1][n], u),
        forall|u: int| 0 <= u < m1.len() / 16 && #[trigger] m2.taken(u) ==> m1.taken(u) || in_spills(s1, u),
    ensures
        left_free(maps(k), k.saved.id(), k.saved.owned(), 2, m2),
{
    let ms = maps(k);
    let id = k.saved.id();
    assert forall|u: int| 0 <= u < m1.len() / 16 && #[trigger] m2.taken(u) && !m1.taken(u)
        implies exists|t: int, j: int| 1 <= t < 2 && held(ms, id, t, j) && !in_page_zero(t, j)
            && #[trigger] holds_unit(ms[t][j], u) by {
        assert(in_spills(s1, u));
        let n = choose|n: int| 0 <= n < s1.nodes() && #[trigger] in_spill(s1, n, u);
        assert(held(ms, id, 1, n) && !in_page_zero(1, n) && holds_unit(ms[1][n], u));
    }
    assert(took_in(ms, id, m1, m2, 1, 2));
    lemma_left_free(ms, id, k.saved.owned(), m1, m2, 1, 2);
}

/// A store opened again from a memory a graph saved, past its index and columns, with the label
/// table read back, holds the graph's nodes as it did, their lists and buckets left free.
pub(super) proof fn lemma_nodes_left<M: Memory>(k: Kept<M>, memory: &M, s: &Store<M>, marks: Marks, labels: &crate::labels::Labels)
    requires
        k.holds(memory),
        k.apart_in(view(memory)),
        left_free(maps(k), k.saved.id(), k.saved.owned(), 6, marks),
        s.wf(),
        marks.spares(s.owned()),
        agrees(s.owned(), view(memory)),
        s.nodes() == k.store.nodes(),
        s.nodes() < usize::MAX,
        forall|i: int| 0 <= i < s.nodes() ==> #[trigger] s.spec_record_at(i) == k.store.spec_record_at(i)
            && s.record_bytes(i) == k.store.record_bytes(i),
        labels.wf(),
        forall|l: Label| #[trigger] labels.width_of(l) == k.labels.width_of(l),
        forall|l: Label| #[trigger] labels.used(l) == k.labels.used(l),
    ensures
        nodes_left(s, labels, k.heads, marks),
        forall|d: Direction| #[trigger] half(s, labels, k.heads, d) == half(&k.store, &k.labels, k.heads, d),
        forall|st: NodeState| #[trigger] in_state(s, s.nodes(), st) == in_state(&k.store, s.nodes(), st),
{
    let contents = view(memory);
    let (ks, kl, kh) = (k.store, k.labels, k.heads);
    assert(whole(&ks, &kl, kh));
    assert forall|a: nat| #[trigger] ks.owned().dom().contains(a)
        implies s.owned().dom().contains(a) && s.owned()[a] == ks.owned()[a] by {
        assert(marks.free_at(a as int));
    }
    assert(ks.owned() <= s.owned());
    assert forall|i: int| 0 <= i < ks.nodes() implies #[trigger] s.spec_record_at(i) == ks.spec_record_at(i) by {}
    assert forall|i: int| 0 <= i < ks.nodes() implies #[trigger] crate::record::same_front(s.record_bytes(i), ks.record_bytes(i)) by {
        assert(s.spec_record_at(i) == ks.spec_record_at(i));
    }
    lemma_store_kept(s, &ks, &kl, kh);
    assert forall|m: int, j: int| is_at(kh, m, j) implies #[trigger] width_at(labels, kh, m, j) == width_at(&kl, kh, m, j) by {}
    lemma_labels_kept(s, labels, &kl, kh);
    let out = half(s, labels, kh, Direction::Outgoing);
    let und = half(s, labels, kh, Direction::Undirected);
    assert(out == half(&ks, &kl, kh, Direction::Outgoing));
    assert(half(s, labels, kh, Direction::Incoming) == half(&ks, &kl, kh, Direction::Incoming));
    assert(und == half(&ks, &kl, kh, Direction::Undirected));
    assert forall|n: int, i: int| is_at(kh, n, i) implies #[trigger] labels.used(kh[n][i].spec_key().label_of()) by {
        assert(kl.used(kh[n][i].spec_key().label_of()));
    }
    assert(labeled(labels, kh));
    assert forall|n: int| 0 <= n < ks.nodes() implies #[trigger] gone(s, n) == gone(&ks, n) by {
        assert(s.spec_record_at(n) == ks.spec_record_at(n));
        assert(mark_of(s, n) == mark_of(&ks, n));
    }
    assert forall|x: Edge| #[trigger] out.count(x) > 0 implies !gone(s, x.0 as int) && !gone(s, x.2 as int) by {
        lemma_half_ends(s, labels, kh, Direction::Outgoing, x);
        lemma_half_ends(s, labels, kh, Direction::Incoming, x);
        assert(gone(s, x.0 as int) == gone(&ks, x.0 as int));
        assert(gone(s, x.2 as int) == gone(&ks, x.2 as int));
    }
    assert(alive(s, out));
    assert forall|d: Direction| #[trigger] half(s, labels, kh, d) == half(&ks, &kl, kh, d) by {
        assert(half(s, labels, kh, d) == half(s, &kl, kh, d));
    }
    assert forall|st: NodeState| #[trigger] in_state(s, s.nodes(), st) == in_state(&ks, s.nodes(), st) by {
        assert forall|m: int| 0 <= m < s.nodes() implies NodeState::of_mark(#[trigger] mark_of(s, m))
            == NodeState::of_mark(mark_of(&ks, m)) by {
            assert(s.spec_record_at(m) == ks.spec_record_at(m));
        }
        lemma_in_state_same(s, &ks, s.nodes(), st);
    }
    assert(undirected_ok(&ks, und));
    assert forall|x: Edge| #[trigger] und.count(x) > 0 implies !gone(s, x.0 as int) && !gone(s, x.2 as int) by {
        assert(gone(s, x.0 as int) == gone(&ks, x.0 as int));
        assert(gone(s, x.2 as int) == gone(&ks, x.2 as int));
    }
    assert(undirected_ok(s, und));
    assert(sound(s, labels, kh));
    assert(whole(s, labels, kh));
    assert forall|m: int, a: int| 0 <= m < kh.len() && #[trigger] listed_at(s, m, a) implies marks.free_at(a) by {
        assert(listed_at(&ks, m, a));
        lemma_listed_owned(&ks, &kl, kh, m, a);
        assert(ks.owned().dom().contains(a as nat));
    }
    assert forall|m: int, i: int, x: nat| is_at(kh, m, i) && #[trigger] set_at(s, kh, m, i).contains(x)
        implies marks.free_at(x as int) by {
        assert(set_at(&ks, kh, m, i).contains(x));
        lemma_set_owned(&ks, &kl, kh, m, i);
        assert(ks.owned().dom().contains(x));
    }
}

} // verus!
