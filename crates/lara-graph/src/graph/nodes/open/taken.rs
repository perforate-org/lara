//! What a checked open of a memory a graph saved finds of the pages and extents an index of the
//! graph held aside, the label postings or the columns: two maps of tokens, the second's past
//! the first's in what the graph kept, read back as the graph left them.

use crate::graph::Kept;
use crate::graph::kept::left::{holds_unit, left_free, lemma_left_free, took_in};
use crate::graph::kept::{held, in_page_zero, maps};
use crate::graph::model::indexed::{has_label, index_by, indexed, with_label};
use crate::graph::model::{node_labels, word_of};
use crate::graph::nodes::inline::is_inline;
use crate::node::aside::{
    apart, free_of, free_token, held_from, in_some, in_token, joined, lemma_joined, took_within,
    whole_units, within,
};
use crate::node::columns::Columns;
use crate::node::postings::Postings;
use crate::node::postings::check::held_below;
use crate::store::memory::Memory;
use crate::store::{GRAPH_ROOTS, Marks, Span, Store, agrees, lemma_rebased, reach, rebased, view};
use vstd::prelude::*;
use vstd::resource::Loc;

verus! {

/// Tokens `named` are among the graph's maps `t` and `t + 1`, of its authority, in whole units
/// but for the root's slot under key -2 of the first, which they hold.
pub(super) open spec fn named_in<M>(k: Kept<M>, named: (Map<int, Span>, Map<int, Span>), t: int) -> bool {
    &&& t == 2 || t == 4
    &&& named.0.contains_key(-2)
    &&& within(named.0, maps(k)[t])
    &&& within(named.1, maps(k)[t + 1])
    &&& forall|j: int| #[trigger] named.0.contains_key(j) ==> named.0[j].id() == k.saved.id()
    &&& forall|j: int| #[trigger] named.1.contains_key(j) ==> named.1[j].id() == k.saved.id()
    &&& forall|j: int| #[trigger] named.0.contains_key(j) && j != -2 ==> whole_units(named.0[j])
    &&& forall|j: int| #[trigger] named.1.contains_key(j) ==> whole_units(named.1[j])
}

/// Tokens `re` are `named` under the same keys, of authority `id`, where and what they are.
pub(super) open spec fn alike(re: (Map<int, Span>, Map<int, Span>), named: (Map<int, Span>, Map<int, Span>), id: Loc) -> bool {
    &&& re.0.dom() == named.0.dom()
    &&& re.1.dom() == named.1.dom()
    &&& forall|j: int| #[trigger] re.0.contains_key(j) ==> {
        &&& re.0[j].id() == id
        &&& re.0[j].start() == named.0[j].start()
        &&& re.0[j].bytes() == named.0[j].bytes()
    }
    &&& forall|j: int| #[trigger] re.1.contains_key(j) ==> {
        &&& re.1[j].id() == id
        &&& re.1[j].start() == named.1[j].start()
        &&& re.1[j].bytes() == named.1[j].bytes()
    }
}

/// A token of the graph's map `t` under key `j`, held and past page 0, is free in `marks`, holds
/// what memory bytes `contents` do, and they hold it whole.
proof fn lemma_token_free<M: Memory>(k: Kept<M>, contents: Seq<u8>, marks: Marks, from: int, t: int, j: int)
    requires
        k.apart_in(contents),
        left_free(maps(k), k.saved.id(), k.saved.owned(), from, marks),
        from <= t,
        held(maps(k), k.saved.id(), t, j),
        !in_page_zero(t, j),
    ensures
        maps(k)[t][j].bytes().len() > 0 ==> maps(k)[t][j].end() <= contents.len(),
        forall|a: int| maps(k)[t][j].start() <= a < maps(k)[t][j].end() ==> {
            &&& #[trigger] marks.free_at(a)
            &&& contents[a] == maps(k)[t][j].bytes()[a - maps(k)[t][j].start()]
        },
{
    let s = maps(k)[t][j];
    assert forall|a: int| s.start() <= a < s.end() implies {
        &&& #[trigger] marks.free_at(a)
        &&& contents[a] == s.bytes()[a - s.start()]
    } by {
        assert(reach(maps(k)[t], j).contains(a as nat));
    }
    if s.bytes().len() > 0 {
        assert(reach(maps(k)[t], j).contains((s.end() - 1) as nat));
    }
}

/// The tokens a graph kept of an index, read again over the bytes a store opened from its
/// memory owns, hold what they did.
pub(super) proof fn lemma_rebased_bytes<M: Memory>(
    k: Kept<M>,
    memory: &M,
    s: &Store<M>,
    marks: Marks,
    t: int,
    named: (Map<int, Span>, Map<int, Span>),
)
    requires
        k.apart_in(view(memory)),
        left_free(maps(k), k.saved.id(), k.saved.owned(), t, marks),
        s.wf(),
        marks.spares(s.owned()),
        agrees(s.owned(), view(memory)),
        named_in(k, named, t),
    ensures
        forall|j: int| #[trigger] named.0.contains_key(j) && j != -2
            ==> rebased(named.0[j], s.owned_token()).bytes() == named.0[j].bytes(),
        forall|j: int| #[trigger] named.1.contains_key(j)
            ==> rebased(named.1[j], s.owned_token()).bytes() == named.1[j].bytes(),
{
    let contents = view(memory);
    s.lemma_owned_token();
    assert forall|j: int| #[trigger] named.0.contains_key(j) && j != -2
        implies rebased(named.0[j], s.owned_token()).bytes() == named.0[j].bytes() by {
        let n = named.0[j];
        assert(held(maps(k), k.saved.id(), t, j));
        lemma_token_free(k, contents, marks, t, t, j);
        lemma_rebased(n, s.owned_token());
        assert forall|i: int| 0 <= i < n.bytes().len()
            implies #[trigger] rebased(n, s.owned_token()).bytes()[i] == n.bytes()[i] by {
            assert(marks.free_at(n.start() + i));
        }
        assert(rebased(n, s.owned_token()).bytes() =~= n.bytes());
    }
    assert forall|j: int| #[trigger] named.1.contains_key(j)
        implies rebased(named.1[j], s.owned_token()).bytes() == named.1[j].bytes() by {
        let n = named.1[j];
        assert(held(maps(k), k.saved.id(), t + 1, j));
        lemma_token_free(k, contents, marks, t, t + 1, j);
        lemma_rebased(n, s.owned_token());
        assert forall|i: int| 0 <= i < n.bytes().len()
            implies #[trigger] rebased(n, s.owned_token()).bytes()[i] == n.bytes()[i] by {
            assert(marks.free_at(n.start() + i));
        }
        assert(rebased(n, s.owned_token()).bytes() =~= n.bytes());
    }
}

/// The token in `re` under joined key `x` is the graph's in map `t` or `t + 1`, held and past
/// page 0, where and what it is.
spec fn twin(t: int, x: (int, int)) -> (int, int) {
    (t + x.0, x.1)
}

/// What [`twin`] names.
proof fn lemma_twin<M: Memory>(
    k: Kept<M>,
    t: int,
    named: (Map<int, Span>, Map<int, Span>),
    re: (Map<int, Span>, Map<int, Span>),
    id: Loc,
    x: (int, int),
)
    requires
        named_in(k, named, t),
        alike(re, named, id),
        joined(re.0, re.1).contains_key(x),
    ensures
        held(maps(k), k.saved.id(), twin(t, x).0, twin(t, x).1),
        !in_page_zero(twin(t, x).0, twin(t, x).1),
        maps(k)[twin(t, x).0][twin(t, x).1].start() == joined(re.0, re.1)[x].start(),
        maps(k)[twin(t, x).0][twin(t, x).1].bytes() == joined(re.0, re.1)[x].bytes(),
        whole_units(joined(re.0, re.1)[x]),
        joined(re.0, re.1)[x].id() == id,
{
    lemma_joined(re.0, re.1);
    if x.0 == 0 {
        assert(named.0.contains_key(x.1));
    } else {
        assert(named.1.contains_key(x.1));
    }
}

/// An index the graph kept, read again as `re` over the bytes a store opened from its memory
/// owns, is apart and free in `marks` where the graph's maps `t` and `t + 1` were left free.
pub(super) proof fn lemma_held_from<M: Memory>(
    k: Kept<M>,
    memory: &M,
    marks: Marks,
    t: int,
    named: (Map<int, Span>, Map<int, Span>),
    re: (Map<int, Span>, Map<int, Span>),
    slot: Span,
    id: Loc,
)
    requires
        k.apart_in(view(memory)),
        left_free(maps(k), k.saved.id(), k.saved.owned(), t, marks),
        marks.len() <= u64::MAX,
        named_in(k, named, t),
        alike(re, named, id),
        slot.id() == id,
        slot.start() == named.0[-2].start(),
        slot.bytes() == named.0[-2].bytes(),
    ensures
        held_from(re, slot, marks, view(memory)),
{
    let contents = view(memory);
    let ms = maps(k);
    let jr = joined(re.0, re.1);
    lemma_joined(re.0, re.1);
    assert forall|a: (int, int), b: (int, int), u: int| #![trigger in_token(jr[a], u), in_token(jr[b], u)]
        jr.contains_key(a) && jr.contains_key(b) && a != b && in_token(jr[a], u) implies !in_token(jr[b], u) by {
        if in_token(jr[b], u) {
            lemma_twin(k, t, named, re, id, a);
            lemma_twin(k, t, named, re, id, b);
            let (ta, ka) = twin(t, a);
            let (tb, kb) = twin(t, b);
            let byte = (16 * u) as nat;
            assert(reach(ms[ta], ka).contains(byte));
            assert(reach(ms[tb], kb).contains(byte));
            assert(reach(ms[ta], ka).disjoint(reach(ms[tb], kb)));
        }
    }
    assert(apart(jr));
    assert forall|x: (int, int)| #[trigger] jr.contains_key(x) && !Set::<(int, int)>::empty().contains(x)
        implies free_token(jr[x], marks, contents) by {
        lemma_twin(k, t, named, re, id, x);
        let (tx, kx) = twin(t, x);
        let r = jr[x];
        lemma_token_free(k, contents, marks, t, tx, kx);
        assert(marks.free_at(r.end() - 1));
        marks.lemma_fits(r.start() as int, r.bytes().len() as int);
        assert(r.bytes() =~= contents.subrange(r.start() as int, r.end() as int)) by {
            assert forall|i: int| 0 <= i < r.bytes().len()
                implies #[trigger] r.bytes()[i] == contents.subrange(r.start() as int, r.end() as int)[i] by {
                assert(marks.free_at(r.start() + i));
            }
        }
    }
    assert(free_of(jr, Set::empty(), marks, contents));
}

/// Checking an index that took only units of `re`'s tokens leaves free what the graph kept past
/// its maps `t` and `t + 1`, and every byte it owned.
pub(super) proof fn lemma_index_took<M: Memory>(
    k: Kept<M>,
    memory: &M,
    before: Marks,
    after: Marks,
    t: int,
    named: (Map<int, Span>, Map<int, Span>),
    re: (Map<int, Span>, Map<int, Span>),
    id: Loc,
)
    requires
        k.apart_in(view(memory)),
        left_free(maps(k), k.saved.id(), k.saved.owned(), t, before),
        before.len() % 16 == 0,
        named_in(k, named, t),
        alike(re, named, id),
        took_within(before, after, joined(re.0, re.1)),
    ensures
        left_free(maps(k), k.saved.id(), k.saved.owned(), t + 2, after),
{
    let ms = maps(k);
    let kid = k.saved.id();
    let jr = joined(re.0, re.1);
    assert forall|u: int| 0 <= u < before.len() / 16 && #[trigger] after.taken(u) && !before.taken(u)
        implies exists|s: int, j: int| t <= s < t + 2 && held(ms, kid, s, j) && !in_page_zero(s, j)
            && #[trigger] holds_unit(ms[s][j], u) by {
        assert(in_some(jr, u));
        let x = choose|x: (int, int)| jr.contains_key(x) && #[trigger] in_token(jr[x], u);
        lemma_twin(k, t, named, re, id, x);
        lemma_joined(re.0, re.1);
        let (s, j) = twin(t, x);
        assert(holds_unit(ms[s][j], u));
    }
    assert(took_in(ms, kid, before, after, t, t + 2));
    lemma_left_free(ms, kid, k.saved.owned(), before, after, t, t + 2);
}

/// The token of a root's slot that page 0 holds at `at`, read from memory bytes `contents`,
/// holds what the graph kept of it in map `t`.
proof fn lemma_slot_read<M: Memory>(k: Kept<M>, contents: Seq<u8>, t: int, at: int, slot: Span)
    requires
        k.apart_in(contents),
        held(maps(k), k.saved.id(), t, -2),
        maps(k)[t][-2].start() == at,
        maps(k)[t][-2].bytes().len() == 8,
        slot.bytes() == contents.subrange(at, at + 8),
    ensures
        slot.bytes() == maps(k)[t][-2].bytes(),
{
    let ms = maps(k);
    let r = ms[t][-2];
    assert(reach(ms[t], -2).contains((at + 7) as nat));
    assert(slot.bytes() =~= r.bytes()) by {
        assert forall|i: int| 0 <= i < 8 implies #[trigger] slot.bytes()[i] == r.bytes()[i] by {
            let a = (at + i) as nat;
            assert(reach(ms[t], -2).contains(a));
            assert(contents[a as int] == r.bytes()[a - r.start()]);
            assert(slot.bytes()[i] == contents[a as int]);
        }
    }
}

/// Postings that say which of `nodes` nodes have each label, as `marked` does, hold as many of
/// each as they count.
proof fn lemma_counted(p: &Postings, nodes: nat, marked: spec_fn(int, int) -> bool)
    requires
        index_by(p, nodes, marked),
        nodes <= 0x1_0000_0000,
    ensures
        forall|l: int| 0 <= l < 65536 ==> #[trigger] held_below(p, l, 0x1_0000_0000).len() == p.spec_count(l),
{
    assert forall|l: int| 0 <= l < 65536 implies #[trigger] held_below(p, l, 0x1_0000_0000).len() == p.spec_count(l) by {
        assert(held_below(p, l, 0x1_0000_0000) =~= with_label(nodes, marked, l));
    }
}

/// The label postings a graph kept, those it names, read again over the bytes a store opened
/// from its memory owns, with `slot` the token of their root's slot.
pub(super) open spec fn index_as<M: Memory>(k: Kept<M>, s: &Store<M>, slot: Span) -> Postings {
    k.postings.named().rebased_to(s.owned_token(), slot)
}

/// A store opened again from a memory a graph saved, past its labels, leaves the label postings
/// the graph kept for a check to take, from the root's slot on.
pub(super) proof fn lemma_index_left<M: Memory>(k: Kept<M>, memory: &M, s: &Store<M>, marks: Marks, slot: Span)
    requires
        k.holds(memory),
        k.apart_in(view(memory)),
        left_free(maps(k), k.saved.id(), k.saved.owned(), 2, marks),
        s.wf(),
        s.nodes() == k.store.nodes(),
        marks.spares(s.owned()),
        agrees(s.owned(), view(memory)),
        marks.len() <= u64::MAX,
        slot.id() == s.id(),
        slot.start() == GRAPH_ROOTS,
        slot.bytes() == view(memory).subrange(GRAPH_ROOTS as int, GRAPH_ROOTS + 8),
    ensures
        Postings::left_for(&index_as(k, s, slot), slot, s.id(), marks, view(memory)),
        named_in(k, k.postings.named().parts(), 2),
        alike(index_as(k, s, slot).parts(), k.postings.named().parts(), s.id()),
        index_as(k, s, slot).held_tokens() == joined(index_as(k, s, slot).parts().0, index_as(k, s, slot).parts().1),
        forall|l: int| 0 <= l < 65536 ==> #[trigger] held_below(&index_as(k, s, slot), l, 0x1_0000_0000)
            == held_below(&k.postings, l, 0x1_0000_0000),
        forall|l: int| 0 <= l < 65536 ==> #[trigger] index_as(k, s, slot).spec_count(l) == k.postings.spec_count(l),
{
    let contents = view(memory);
    let ms = maps(k);
    let id = k.saved.id();
    let p = k.postings;
    let kp = p.named();
    let map = s.owned_token();
    let re = index_as(k, s, slot);
    s.lemma_owned_token();
    assert(indexed(&k.store, k.spills, &p));
    p.lemma_named(&k.store);
    kp.lemma_slot_of(&k.store);
    kp.lemma_slot(k.store.id());
    assert(ms[2] == p.parts().0 && ms[3] == p.parts().1);
    assert(named_in(k, kp.parts(), 2));
    lemma_rebased_bytes(k, memory, s, marks, 2, kp.parts());
    assert(held(ms, id, 2, -2));
    lemma_slot_read(k, contents, 2, GRAPH_ROOTS as int, slot);
    kp.lemma_rebased_to(k.store.id(), map, slot);
    assert(alike(re.parts(), kp.parts(), s.id()));
    lemma_held_from(k, memory, marks, 2, kp.parts(), re.parts(), slot, s.id());
    s.lemma_most_nodes();
    lemma_counted(&p, k.store.nodes(), has_label(&k.store, k.spills));
    assert forall|l: int| 0 <= l < 65536 implies #[trigger] held_below(&re, l, 0x1_0000_0000).len() == re.spec_count(l) by {
        assert(held_below(&re, l, 0x1_0000_0000) == held_below(&kp, l, 0x1_0000_0000));
        assert(held_below(&kp, l, 0x1_0000_0000) == held_below(&p, l, 0x1_0000_0000));
        assert(re.spec_count(l) == kp.spec_count(l));
        assert(kp.spec_count(l) == p.spec_count(l));
    }
    assert forall|l: int| 0 <= l < 65536 implies #[trigger] held_below(&re, l, 0x1_0000_0000)
        == held_below(&p, l, 0x1_0000_0000) && re.spec_count(l) == p.spec_count(l) by {
        assert(held_below(&re, l, 0x1_0000_0000) == held_below(&kp, l, 0x1_0000_0000));
        assert(re.spec_count(l) == kp.spec_count(l));
    }
    re.lemma_held_tokens();
    Postings::lemma_left_for(&re, slot, s.id(), marks, contents);
}

/// The columns a graph kept, those it names, read again over the bytes a store opened from its
/// memory owns, with `slot` the token of their root's slot.
pub(super) open spec fn values_as<M: Memory>(k: Kept<M>, s: &Store<M>, slot: Span) -> Columns {
    k.columns.named().rebased_to(s.owned_token(), slot)
}

/// A store opened again from a memory a graph saved, past its label postings, leaves the columns
/// the graph kept for a check to take, from the root's slot on.
pub(super) proof fn lemma_values_left<M: Memory>(k: Kept<M>, memory: &M, s: &Store<M>, marks: Marks, slot: Span)
    requires
        k.holds(memory),
        k.apart_in(view(memory)),
        left_free(maps(k), k.saved.id(), k.saved.owned(), 4, marks),
        s.wf(),
        marks.spares(s.owned()),
        agrees(s.owned(), view(memory)),
        marks.len() <= u64::MAX,
        slot.id() == s.id(),
        slot.start() == GRAPH_ROOTS + 8,
        slot.bytes() == view(memory).subrange(GRAPH_ROOTS + 8, GRAPH_ROOTS + 16),
    ensures
        Columns::left_for(&values_as(k, s, slot), slot, s.id(), marks, view(memory)),
        named_in(k, k.columns.named().parts(), 4),
        alike(values_as(k, s, slot).parts(), k.columns.named().parts(), s.id()),
        values_as(k, s, slot).held_tokens() == joined(values_as(k, s, slot).parts().0, values_as(k, s, slot).parts().1),
{
    let contents = view(memory);
    let ms = maps(k);
    let id = k.store.id();
    let c = k.columns;
    let kc = c.named();
    let map = s.owned_token();
    let re = values_as(k, s, slot);
    s.lemma_owned_token();
    c.lemma_named(id);
    kc.lemma_slot_of(&k.store);
    kc.lemma_slot(id);
    assert(ms[4] == c.parts().0 && ms[5] == c.parts().1);
    assert(named_in(k, kc.parts(), 4));
    lemma_rebased_bytes(k, memory, s, marks, 4, kc.parts());
    assert(held(ms, k.saved.id(), 4, -2));
    lemma_slot_read(k, contents, 4, GRAPH_ROOTS + 8, slot);
    kc.lemma_rebased_to(id, map, slot);
    assert(alike(re.parts(), kc.parts(), s.id()));
    lemma_held_from(k, memory, marks, 4, kc.parts(), re.parts(), slot, s.id());
    re.lemma_held_tokens();
    Columns::lemma_left_for(&re, slot, s.id(), marks, contents);
}

/// Postings that say of every label what a graph's did, over a store whose nodes have the
/// graph's labels, `spills` holding what the graph's did where they are spilled, say which of its
/// nodes have each label.
pub(super) proof fn lemma_index_alike<M: Memory>(k: Kept<M>, memory: &M, p: &Postings, s: &Store<M>, spills: Map<int, Span>)
    requires
        k.holds(memory),
        forall|l: int| 0 <= l < 65536 ==> #[trigger] held_below(p, l, 0x1_0000_0000) == held_below(&k.postings, l, 0x1_0000_0000),
        forall|l: int| 0 <= l < 65536 ==> #[trigger] p.spec_count(l) == k.postings.spec_count(l),
        s.nodes() == k.store.nodes(),
        forall|n: int| 0 <= n < s.nodes() ==> #[trigger] word_of(s, n) == word_of(&k.store, n),
        forall|n: int| 0 <= n < s.nodes() && !is_inline(#[trigger] word_of(s, n)) ==> spills[n].bytes() == k.spills[n].bytes(),
    ensures
        index_by(p, s.nodes(), has_label(s, spills)),
{
    let (ks, kp) = (k.store, k.postings);
    let now = has_label(s, spills);
    let was = has_label(&ks, k.spills);
    assert(indexed(&ks, k.spills, &kp));
    assert forall|n: int, l: int| 0 <= n < s.nodes() implies #[trigger] now(n, l) == was(n, l) by {
        assert(word_of(s, n) == word_of(&ks, n));
        if !is_inline(word_of(s, n)) {
            assert(spills[n].bytes() == k.spills[n].bytes());
        }
        assert(node_labels(s, spills, n) == node_labels(&ks, k.spills, n));
    }
    assert forall|l: int, n: int| 0 <= l < 65536 && 0 <= n < 0x1_0000_0000
        implies #[trigger] p.has(l, n) == (n < s.nodes() && now(n, l)) by {
        assert(held_below(p, l, 0x1_0000_0000).contains(n) == p.has(l, n));
        assert(held_below(&kp, l, 0x1_0000_0000).contains(n) == kp.has(l, n));
        assert(kp.has(l, n) == (n < ks.nodes() && was(n, l)));
        if n < s.nodes() {
            assert(now(n, l) == was(n, l));
        }
    }
    assert forall|l: int| 0 <= l < 65536 implies #[trigger] p.spec_count(l) as int == with_label(s.nodes(), now, l).len() by {
        assert(with_label(s.nodes(), now, l) =~= with_label(ks.nodes(), was, l)) by {
            assert forall|n: int| #[trigger] with_label(s.nodes(), now, l).contains(n) == with_label(ks.nodes(), was, l).contains(n) by {
                if 0 <= n < s.nodes() {
                    assert(now(n, l) == was(n, l));
                }
            }
        }
        assert(kp.spec_count(l) as int == with_label(ks.nodes(), was, l).len());
    }
}

} // verus!
