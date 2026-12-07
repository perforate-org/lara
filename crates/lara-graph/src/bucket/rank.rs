//! Rank: how an edge's two halves find each other.
//!
//! An edge's halves sit in two buckets, and neither records where the other is. The other half of
//! an entry to `v` in `u`'s bucket is the entry to `u` in `v`'s opposite bucket with the same
//! **rank**: as many entries to `u` before it as there are entries to `v` before the first half.
//! This holds because every bucket keeps its entries to each node in the order their edges were
//! added:
//!
//! - an append goes after every position;
//! - an insert into a hole takes one after every live entry to the same node ([`reusable_hole`]);
//! - a removal leaves a tombstone, which ranks nothing;
//! - compaction keeps the live entries in their order (`compact`).
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). The model reads a bucket as its stored words (zero for a hole,
//! see `descriptor::TOMBSTONE`) and gives every live entry the ghost id of its edge, ids growing
//! in the order edges are added. Two buckets are *paired* for `u` and `v` when both keep the ids of
//! each node's entries increasing and `u`'s entries to `v` carry the same ids, in the same order,
//! as `v`'s entries to `u`. Proved:
//!
//! - `lemma_counterpart_by_rank`: in paired buckets, two halves belong to the same edge exactly
//!   when their ranks are equal. This is what `edge::other_half` relies on.
//! - `lemma_insert_keeps_pairs`, `lemma_remove_keeps_pairs` and `lemma_repacked_keeps_pairs`:
//!   adding an edge (at the end or in a hole after the last entry to the same node), removing one,
//!   and any rewrite that keeps the live entries in order (compaction) leave the buckets paired,
//!   and leave every other node's entries as they were.
//! - [`reusable_hole`] returns the first hole after the last entry to its target, or none; and
//!   [`extend_hole`], fed a bucket's slot bytes a window at a time in order, returns the same
//!   (`answers`), each slot read as the word `slot_word` names.
//! - The rank and the selection that pair halves are computed as the model counts them
//!   (`slots::scan::words`: `count_word` counts a window's entries to a node, and `nth_word` finds
//!   the entry with a given number of others to its node before it, or tells how many are left to
//!   skip after the window). `lemma_rank_counts` there makes the count before an entry its rank.
//!
//! Trusted, not proved: that the words read are the bucket's (`word_of` reads the word `slot_word`
//! names, and the reads `slots::scan::words` lists), that a paged bucket's target index counts
//! its blocks' entries to a node, and that compaction collects the live entries in position order.
//! The graph-level bookkeeping (both halves added and removed together) is the model's premise.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::bucket::descriptor::TOMBSTONE;

#[cfg(verus_keep_ghost)]
verus! {

/// A slot as the model sees it: its stored word (zero for a hole) and the id of the edge it is
/// a half of.
pub(crate) struct Entry {
    pub(crate) word: u32,
    pub(crate) id: nat,
}

/// The ids of the entries to `t`, in position order.
pub(crate) open spec fn ids_to(s: Seq<Entry>, t: u32) -> Seq<nat>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let rest = ids_to(s.drop_last(), t);
        if s.last().word == t {
            rest.push(s.last().id)
        } else {
            rest
        }
    }
}

/// The live entries, in position order.
pub(crate) open spec fn live(s: Seq<Entry>) -> Seq<Entry>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let rest = live(s.drop_last());
        if s.last().word != 0 {
            rest.push(s.last())
        } else {
            rest
        }
    }
}

pub(crate) open spec fn increasing(q: Seq<nat>) -> bool {
    forall|i: int, j: int| 0 <= i < j < q.len() ==> q[i] < q[j]
}

/// Every node's entries keep their edges' order.
pub(crate) open spec fn ordered(s: Seq<Entry>) -> bool {
    forall|t: u32| t != 0 ==> #[trigger] increasing(ids_to(s, t))
}

/// Entries to the same node before position `i`.
pub(crate) open spec fn rank(s: Seq<Entry>, i: int) -> nat {
    ids_to(s.take(i), s[i].word).len()
}

/// `su`, `u`'s bucket, and `sv`, `v`'s opposite one, hold the halves of the same edges between
/// them, in the same order.
pub(crate) open spec fn paired(su: Seq<Entry>, u: u32, sv: Seq<Entry>, v: u32) -> bool {
    ordered(su) && ordered(sv) && ids_to(su, v) == ids_to(sv, u)
}

/// `s` with the half `(t, x)` at `i`: appended at `i == s.len()`, else into the hole there.
pub(crate) open spec fn placed(s: Seq<Entry>, i: int, t: u32, x: nat) -> Seq<Entry> {
    if i == s.len() {
        s.push(Entry { word: t, id: x })
    } else {
        s.update(i, Entry { word: t, id: x })
    }
}

/// `s` with a tombstone at `i`.
pub(crate) open spec fn tombstoned(s: Seq<Entry>, i: int) -> Seq<Entry> {
    s.update(i, Entry { word: 0, id: s[i].id })
}

/// Where an insert of an edge to `t` may go: the end, or a hole with no entry to `t` after it.
pub(crate) open spec fn may_place(s: Seq<Entry>, i: int, t: u32) -> bool {
    i == s.len() || (0 <= i < s.len() && s[i].word == 0 && forall|j: int|
        i < j < s.len() ==> #[trigger] s[j].word != t)
}

/// `x` follows every id of the entries to `t`.
pub(crate) open spec fn after_all(s: Seq<Entry>, t: u32, x: nat) -> bool {
    forall|k: int| 0 <= k < ids_to(s, t).len() ==> #[trigger] ids_to(s, t)[k] < x
}

/// The hole at `j` of `w` may take an entry to `t`: none follows it.
pub(crate) open spec fn fills_after(w: Seq<u32>, t: u32, j: int) -> bool {
    0 <= j < w.len() && w[j] == 0 && forall|k: int| j < k < w.len() ==> #[trigger] w[k] != t
}

// --- sequences ----------------------------------------------------------------------------------

proof fn lemma_ids_to_add(a: Seq<Entry>, b: Seq<Entry>, t: u32)
    ensures
        ids_to(a + b, t) == ids_to(a, t) + ids_to(b, t),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(ids_to(a, t) + ids_to(b, t) =~= ids_to(a, t));
    } else {
        lemma_ids_to_add(a, b.drop_last(), t);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        if b.last().word == t {
            assert(ids_to(a, t) + ids_to(b.drop_last(), t).push(b.last().id) =~= (ids_to(a, t)
                + ids_to(b.drop_last(), t)).push(b.last().id));
        }
    }
}

proof fn lemma_live_add(a: Seq<Entry>, b: Seq<Entry>)
    ensures
        live(a + b) == live(a) + live(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(live(a) + live(b) =~= live(a));
    } else {
        lemma_live_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        if b.last().word != 0 {
            assert(live(a) + live(b.drop_last()).push(b.last()) =~= (live(a) + live(
                b.drop_last())).push(b.last()));
        }
    }
}

proof fn lemma_single(e: Entry, t: u32)
    ensures
        ids_to(seq![e], t) == (if e.word == t { seq![e.id] } else { Seq::<nat>::empty() }),
        live(seq![e]) == (if e.word != 0 { seq![e] } else { Seq::<Entry>::empty() }),
{
    reveal_with_fuel(ids_to, 2);
    reveal_with_fuel(live, 2);
    assert(seq![e].drop_last() =~= Seq::<Entry>::empty());
    assert(seq![e].last() == e);
    assert(Seq::<nat>::empty().push(e.id) =~= seq![e.id]);
    assert(Seq::<Entry>::empty().push(e) =~= seq![e]);
}

/// No entry to `t`: no ids.
proof fn lemma_none_to(s: Seq<Entry>, t: u32)
    requires
        forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j].word != t,
    ensures
        ids_to(s, t) == Seq::<nat>::empty(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_none_to(s.drop_last(), t);
    }
}

/// The ids to a node depend on the live entries alone.
proof fn lemma_ids_to_live(s: Seq<Entry>, t: u32)
    requires
        t != 0,
    ensures
        ids_to(live(s), t) == ids_to(s, t),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_ids_to_live(s.drop_last(), t);
        let rest = live(s.drop_last());
        if s.last().word != 0 {
            assert(rest.push(s.last()).drop_last() =~= rest);
        }
    }
}

/// `s` around position `i`: before it, it, after it.
proof fn lemma_split(s: Seq<Entry>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        s =~= s.take(i) + seq![s[i]] + s.skip(i + 1),
{
}

/// The ids to `t` around position `i`, which holds an entry to `t`.
proof fn lemma_ids_around(s: Seq<Entry>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        ids_to(s, s[i].word) == ids_to(s.take(i), s[i].word) + seq![s[i].id] + ids_to(
            s.skip(i + 1),
            s[i].word,
        ),
{
    let t = s[i].word;
    lemma_split(s, i);
    lemma_ids_to_add(s.take(i) + seq![s[i]], s.skip(i + 1), t);
    lemma_ids_to_add(s.take(i), seq![s[i]], t);
    lemma_single(s[i], t);
}

/// The entry at `i` is its node's entry number `rank(s, i)`.
proof fn lemma_rank_index(s: Seq<Entry>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        rank(s, i) < ids_to(s, s[i].word).len(),
        ids_to(s, s[i].word)[rank(s, i) as int] == s[i].id,
{
    lemma_ids_around(s, i);
}

proof fn lemma_increasing_unique(q: Seq<nat>, a: int, b: int)
    requires
        increasing(q),
        0 <= a < q.len(),
        0 <= b < q.len(),
        q[a] == q[b],
    ensures
        a == b,
{
}

// --- one bucket ---------------------------------------------------------------------------------

/// An entry to `t` placed where an insert may put it, with an id after the others: the ids to
/// `t` gain it last, and no other node's change.
proof fn lemma_place(s: Seq<Entry>, i: int, t: u32, x: nat)
    requires
        t != 0,
        may_place(s, i, t),
        after_all(s, t, x),
    ensures
        ids_to(placed(s, i, t, x), t) == ids_to(s, t).push(x),
        forall|r: u32|
            r != 0 && r != t ==> #[trigger] ids_to(placed(s, i, t, x), r) == ids_to(s, r),
        ordered(s) ==> ordered(placed(s, i, t, x)),
{
    let e = Entry { word: t, id: x };
    let s2 = placed(s, i, t, x);
    if i == s.len() {
        assert(s2.drop_last() =~= s);
    } else {
        lemma_split(s, i);
        assert(s2 =~= s.take(i) + seq![e] + s.skip(i + 1));
        assert forall|r: u32| r != 0 implies #[trigger] ids_to(s2, r) == ids_to(s.take(i), r)
            + ids_to(seq![e], r) + ids_to(s.skip(i + 1), r) && ids_to(s, r) == ids_to(
            s.take(i),
            r,
        ) + ids_to(seq![s[i]], r) + ids_to(s.skip(i + 1), r) by {
            lemma_ids_to_add(s.take(i) + seq![e], s.skip(i + 1), r);
            lemma_ids_to_add(s.take(i), seq![e], r);
            lemma_ids_to_add(s.take(i) + seq![s[i]], s.skip(i + 1), r);
            lemma_ids_to_add(s.take(i), seq![s[i]], r);
        }
        lemma_single(e, t);
        lemma_single(s[i], t);
        assert forall|j: int| 0 <= j < s.skip(i + 1).len() implies #[trigger] s.skip(i + 1)[j].word
            != t by {
            assert(s.skip(i + 1)[j] == s[i + 1 + j]);
        }
        lemma_none_to(s.skip(i + 1), t);
        assert(ids_to(s2, t) =~= ids_to(s, t).push(x));
        assert forall|r: u32| r != 0 && r != t implies #[trigger] ids_to(s2, r) == ids_to(s, r) by {
            lemma_single(e, r);
            lemma_single(s[i], r);
            assert(ids_to(s2, r) =~= ids_to(s, r));
        }
    }
    if ordered(s) {
        assert forall|r: u32| r != 0 implies #[trigger] increasing(ids_to(s2, r)) by {
            if r != t {
                assert(increasing(ids_to(s, r)));
            } else {
                assert(increasing(ids_to(s, t)));
            }
        }
    }
}

/// A tombstone at an entry to `t`: its id leaves the ids to `t`, and no other node's change.
proof fn lemma_tombstone(s: Seq<Entry>, i: int)
    requires
        0 <= i < s.len(),
        s[i].word != 0,
    ensures
        ids_to(tombstoned(s, i), s[i].word) == ids_to(s, s[i].word).remove(rank(s, i) as int),
        forall|r: u32|
            r != 0 && r != s[i].word ==> #[trigger] ids_to(tombstoned(s, i), r) == ids_to(s, r),
        ordered(s) ==> ordered(tombstoned(s, i)),
{
    let t = s[i].word;
    let h = Entry { word: 0, id: s[i].id };
    let s2 = tombstoned(s, i);
    lemma_split(s, i);
    assert(s2 =~= s.take(i) + seq![h] + s.skip(i + 1));
    assert forall|r: u32| r != 0 implies #[trigger] ids_to(s2, r) == ids_to(s.take(i), r) + ids_to(
        seq![h],
        r,
    ) + ids_to(s.skip(i + 1), r) && ids_to(s, r) == ids_to(s.take(i), r) + ids_to(seq![s[i]], r)
        + ids_to(s.skip(i + 1), r) by {
        lemma_ids_to_add(s.take(i) + seq![h], s.skip(i + 1), r);
        lemma_ids_to_add(s.take(i), seq![h], r);
        lemma_ids_to_add(s.take(i) + seq![s[i]], s.skip(i + 1), r);
        lemma_ids_to_add(s.take(i), seq![s[i]], r);
        lemma_single(h, r);
        lemma_single(s[i], r);
    }
    let a = ids_to(s.take(i), t);
    let b = ids_to(s.skip(i + 1), t);
    lemma_ids_around(s, i);
    lemma_ids_to_add(s.take(i) + seq![h], s.skip(i + 1), t);
    lemma_ids_to_add(s.take(i), seq![h], t);
    lemma_single(h, t);
    assert(ids_to(s, t) == a + seq![s[i].id] + b);
    assert(ids_to(s2, t) =~= a + b);
    assert((a + seq![s[i].id] + b).remove(a.len() as int) =~= a + b);
    assert forall|r: u32| r != 0 && r != t implies #[trigger] ids_to(s2, r) == ids_to(s, r) by {
        lemma_single(h, r);
        lemma_single(s[i], r);
        assert(ids_to(s2, r) =~= ids_to(s, r));
    }
    if ordered(s) {
        assert forall|r: u32| r != 0 implies #[trigger] increasing(ids_to(s2, r)) by {
            if r != t {
                assert(increasing(ids_to(s, r)));
            } else {
                let q = a + seq![s[i].id] + b;
                assert(increasing(q));
                assert forall|p: int, n: int| 0 <= p < n < (a + b).len() implies (a + b)[p] < (a
                    + b)[n] by {
                    let p2 = if p < a.len() { p } else { p + 1 };
                    let n2 = if n < a.len() { n } else { n + 1 };
                    assert((a + b)[p] == q[p2]);
                    assert((a + b)[n] == q[n2]);
                }
            }
        }
    }
}

// --- paired buckets ------------------------------------------------------------------------------

/// The halves of one edge are the entries of equal rank.
pub(crate) proof fn lemma_counterpart_by_rank(su: Seq<Entry>, u: u32, sv: Seq<Entry>, v: u32, iu: int, iv: int)
    requires
        u != 0,
        v != 0,
        paired(su, u, sv, v),
        0 <= iu < su.len(),
        su[iu].word == v,
        0 <= iv < sv.len(),
        sv[iv].word == u,
    ensures
        su[iu].id == sv[iv].id <==> rank(su, iu) == rank(sv, iv),
{
    lemma_rank_index(su, iu);
    lemma_rank_index(sv, iv);
    assert(increasing(ids_to(su, v)));
    if su[iu].id == sv[iv].id {
        lemma_increasing_unique(ids_to(su, v), rank(su, iu) as int, rank(sv, iv) as int);
    }
}

/// Adding an edge between `u` and `v`, a half in each bucket, keeps them paired and every other
/// node's entries as they were.
pub(crate) proof fn lemma_insert_keeps_pairs(
    su: Seq<Entry>,
    u: u32,
    sv: Seq<Entry>,
    v: u32,
    iu: int,
    iv: int,
    x: nat,
)
    requires
        u != 0,
        v != 0,
        paired(su, u, sv, v),
        may_place(su, iu, v),
        may_place(sv, iv, u),
        after_all(su, v, x),
    ensures
        paired(placed(su, iu, v, x), u, placed(sv, iv, u, x), v),
        forall|r: u32| r != 0 && r != v ==> #[trigger] ids_to(placed(su, iu, v, x), r) == ids_to(su, r),
        forall|r: u32| r != 0 && r != u ==> #[trigger] ids_to(placed(sv, iv, u, x), r) == ids_to(sv, r),
{
    lemma_place(su, iu, v, x);
    lemma_place(sv, iv, u, x);
}

/// Removing an edge, its half of equal id in each bucket, keeps them paired and every other
/// node's entries as they were.
pub(crate) proof fn lemma_remove_keeps_pairs(
    su: Seq<Entry>,
    u: u32,
    sv: Seq<Entry>,
    v: u32,
    iu: int,
    iv: int,
)
    requires
        u != 0,
        v != 0,
        paired(su, u, sv, v),
        0 <= iu < su.len(),
        su[iu].word == v,
        0 <= iv < sv.len(),
        sv[iv].word == u,
        su[iu].id == sv[iv].id,
    ensures
        paired(tombstoned(su, iu), u, tombstoned(sv, iv), v),
        forall|r: u32| r != 0 && r != v ==> #[trigger] ids_to(tombstoned(su, iu), r) == ids_to(su, r),
        forall|r: u32| r != 0 && r != u ==> #[trigger] ids_to(tombstoned(sv, iv), r) == ids_to(sv, r),
{
    lemma_counterpart_by_rank(su, u, sv, v, iu, iv);
    lemma_tombstone(su, iu);
    lemma_tombstone(sv, iv);
}

/// A rewrite of `su` that keeps its live entries in order (compaction) keeps it paired, and keeps
/// every node's entries.
pub(crate) proof fn lemma_repacked_keeps_pairs(su: Seq<Entry>, u: u32, sv: Seq<Entry>, v: u32, s2: Seq<Entry>)
    requires
        v != 0,
        paired(su, u, sv, v),
        live(s2) == live(su),
    ensures
        paired(s2, u, sv, v),
        forall|r: u32| r != 0 ==> #[trigger] ids_to(s2, r) == ids_to(su, r),
{
    assert forall|r: u32| r != 0 implies #[trigger] ids_to(s2, r) == ids_to(su, r) by {
        lemma_ids_to_live(s2, r);
        lemma_ids_to_live(su, r);
    }
    assert forall|r: u32| r != 0 implies #[trigger] increasing(ids_to(s2, r)) by {
        assert(ids_to(s2, r) == ids_to(su, r));
    }
}

/// Replacing `s[lo..hi]` with entries of the same live order keeps the live order of `s`.
pub(crate) proof fn lemma_replaced_keeps_live(s: Seq<Entry>, lo: int, hi: int, r: Seq<Entry>)
    requires
        0 <= lo <= hi <= s.len(),
        live(r) == live(s.subrange(lo, hi)),
    ensures
        live(s.take(lo) + r + s.skip(hi)) == live(s),
{
    assert(s =~= s.take(lo) + s.subrange(lo, hi) + s.skip(hi));
    lemma_live_add(s.take(lo) + r, s.skip(hi));
    lemma_live_add(s.take(lo), r);
    lemma_live_add(s.take(lo) + s.subrange(lo, hi), s.skip(hi));
    lemma_live_add(s.take(lo), s.subrange(lo, hi));
}

/// Holes have no live entries.
pub(crate) proof fn lemma_holes_live(s: Seq<Entry>)
    requires
        forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j].word == 0,
    ensures
        live(s) == Seq::<Entry>::empty(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_holes_live(s.drop_last());
    }
}

/// The live entries of `s` are live, so packing them (holes after) keeps the live order.
pub(crate) proof fn lemma_packed_live(s: Seq<Entry>, holes: Seq<Entry>)
    requires
        forall|j: int| 0 <= j < holes.len() ==> #[trigger] holes[j].word == 0,
    ensures
        live(live(s) + holes) == live(s),
    decreases s.len(),
{
    lemma_holes_live(holes);
    lemma_live_add(live(s), holes);
    lemma_live_idempotent(s);
    assert(live(s) + Seq::<Entry>::empty() =~= live(s));
}

proof fn lemma_live_idempotent(s: Seq<Entry>)
    ensures
        live(live(s)) == live(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_live_idempotent(s.drop_last());
        let rest = live(s.drop_last());
        if s.last().word != 0 {
            assert(rest.push(s.last()).drop_last() =~= rest);
        }
    }
}

/// `h` is what [`reusable_hole`] answers for `w` and `t`: the first hole that may take an entry
/// to `t`, or `None` when no hole may.
pub(crate) open spec fn answers(w: Seq<u32>, t: u32, h: Option<usize>) -> bool {
    match h {
        Some(i) => fills_after(w, t, i as int) && forall|j: int|
            0 <= j < i ==> !#[trigger] fills_after(w, t, j),
        None => forall|j: int| 0 <= j < w.len() ==> !#[trigger] fills_after(w, t, j),
    }
}

/// A word after `w` changes which holes may take an entry to `t` only by being one or by being
/// `t`: the forward step [`extend_hole`] takes.
proof fn lemma_answers_push(w: Seq<u32>, t: u32, h: Option<usize>, x: u32)
    requires
        t != 0,
        answers(w, t, h),
        w.len() < usize::MAX,
    ensures
        answers(
            w.push(x),
            t,
            if x == 0 {
                if h is Some { h } else { Some(w.len() as usize) }
            } else if x == t {
                None
            } else {
                h
            },
        ),
{
    let v = w.push(x);
    // Before the new word, a hole fills after in `v` as in `w`, unless the word is `t`.
    assert forall|j: int| 0 <= j < w.len() && x != t implies #[trigger] fills_after(v, t, j)
        == fills_after(w, t, j) by {
        if fills_after(w, t, j) {
            assert forall|k: int| j < k < v.len() implies #[trigger] v[k] != t by {
                if k < w.len() {
                    assert(v[k] == w[k]);
                }
            }
        }
        if fills_after(v, t, j) {
            assert forall|k: int| j < k < w.len() implies #[trigger] w[k] != t by {
                assert(v[k] == w[k]);
            }
        }
    }
    if x == t {
        assert forall|j: int| 0 <= j < v.len() implies !#[trigger] fills_after(v, t, j) by {
            if j < w.len() {
                assert(v[w.len() as int] == t);
            }
        }
    }
}

} // verus!

/// The hole an insert of an edge to `target` (its stored word) may fill in `words`: the first
/// after every live entry to `target`, so that entries to the same node keep their order. `None`
/// when there is no such hole.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        target != TOMBSTONE,
    ensures
        match r {
            Some(i) => fills_after(words@, target, i as int) && forall|j: int|
                0 <= j < i ==> !#[trigger] fills_after(words@, target, j),
            None => forall|j: int| 0 <= j < words@.len() ==> !#[trigger] fills_after(words@, target, j),
        },
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
pub(crate) fn reusable_hole(words: &[u32], target: u32) -> Option<usize> {
    let mut hole = None;
    let mut i = words.len();
    // Backwards from the end, up to the last entry to `target`: the last hole seen is the first.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= words@.len(),
            forall|j: int| i <= j < words@.len() ==> #[trigger] words@[j] != target,
            match hole {
                Some(h) => i <= h < words@.len() && words@[h as int] == 0 && forall|j: int|
                    i <= j < h ==> #[trigger] words@[j] != 0,
                None => forall|j: int| i <= j < words@.len() ==> #[trigger] words@[j] != 0,
            },
        decreases i,
    ))]
    while i > 0 && words[i - 1] != target {
        i -= 1;
        if words[i] == TOMBSTONE {
            hole = Some(i);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < i implies !#[trigger] fills_after(words@, target, j) by {
            if j < i - 1 {
                assert(words@[i - 1] == target);
            }
        }
    }
    hole
}

#[cfg(verus_keep_ghost)]
verus! {

/// The word stored slot bytes `s` hold, little-endian.
pub(crate) uninterp spec fn slot_word(s: [u8; 4]) -> u32;

/// The words stored slots `s` hold.
pub(crate) open spec fn slot_words(s: Seq<[u8; 4]>) -> Seq<u32> {
    s.map_values(|x: [u8; 4]| slot_word(x))
}

} // verus!

/// The word `slot` holds. Trusted: a definition of `slot_word`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == slot_word(slot),
))]
#[inline]
pub(crate) const fn word_of(slot: [u8; 4]) -> u32 {
    u32::from_le_bytes(slot)
}

/// [`reusable_hole`] for slots given a window at a time, in order, as the memory stores them:
/// the answer `hole` for the `seen` words before `slots`, carried on to them. A run is searched
/// a stack window at a time so, its bytes read straight in.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        target != TOMBSTONE,
        seen + slots@.len() <= usize::MAX,
    ensures
        forall|w: Seq<u32>| w.len() == seen && #[trigger] answers(w, target, hole)
            ==> answers(w + slot_words(slots@), target, r),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
pub(crate) fn extend_hole(
    hole: Option<usize>,
    seen: usize,
    slots: &[[u8; 4]],
    target: u32,
) -> Option<usize> {
    let mut hole = hole;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = hole;
        let ghost words = slot_words(slots@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= slots@.len(),
            words == slot_words(slots@),
            target != TOMBSTONE,
            seen + slots@.len() <= usize::MAX,
            forall|w: Seq<u32>| w.len() == seen && #[trigger] answers(w, target, start)
                ==> answers(w + words.take(i as int), target, hole),
        decreases slots@.len() - i,
    ))]
    while i < slots.len() {
        let word = word_of(slots[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words[i as int] == word);
            assert forall|w: Seq<u32>| w.len() == seen && #[trigger] answers(w, target, start)
                implies answers(w + words.take(i + 1), target,
                    if word == TOMBSTONE {
                        if hole is Some { hole } else { Some((seen + i) as usize) }
                    } else if word == target { None } else { hole }) by {
                let p = w + words.take(i as int);
                assert(p.push(word) =~= w + words.take(i + 1));
                lemma_answers_push(p, target, hole, word);
            }
        }
        if word == TOMBSTONE {
            if hole.is_none() {
                hole = Some(seen + i);
            }
        } else if word == target {
            hole = None;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(words.take(i as int) =~= words);
    }
    hole
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    #[test]
    fn a_hole_searched_a_window_at_a_time_is_the_whole_search() {
        // Words over {hole, target, other}, every sequence up to seven long, in windows of
        // each size.
        let (target, other) = (7, 9);
        for len in 0..=7u32 {
            for code in 0..3u32.pow(len) {
                let words: Vec<u32> = (0..len)
                    .map(|i| match code / 3u32.pow(i) % 3 {
                        0 => TOMBSTONE,
                        1 => target,
                        _ => other,
                    })
                    .collect();
                for window in 1..=3 {
                    assert_eq!(
                        windowed(&words, window, target),
                        reusable_hole(&words, target),
                        "{words:?} by {window}"
                    );
                }
            }
        }
    }

    /// [`extend_hole`] over `words`, `window` at a time.
    fn windowed(words: &[u32], window: usize, target: u32) -> Option<usize> {
        let slots: Vec<[u8; 4]> = words.iter().map(|w| w.to_le_bytes()).collect();
        let (mut hole, mut seen) = (None, 0);
        for chunk in slots.chunks(window) {
            hole = extend_hole(hole, seen, chunk, target);
            seen += chunk.len();
        }
        hole
    }
}
