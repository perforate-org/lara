//! What the checks of a checked open leave free of what a graph saved: each takes units only of
//! the tokens it reads back, so every other token's bytes, and every byte the graph owned, stay
//! free for the checks after it.

use super::{held, in_page_zero};
use crate::store::{Marks, PAGE, PartsModel, Span, in_unit, parts_unit, reach};
use vstd::prelude::*;
use vstd::resource::Loc;

verus! {

/// Every byte past page 0 of the tokens of maps `from` on of `ms` of authority `id`, and every
/// byte of `owned`, is free in `marks`.
pub(in crate::graph) open spec fn left_free(ms: Seq<Map<int, Span>>, id: Loc, owned: Map<nat, u8>, from: int, marks: Marks) -> bool {
    &&& forall|t: int, k: int, a: nat| from <= t && held(ms, id, t, k) && !in_page_zero(t, k)
        && #[trigger] reach(ms[t], k).contains(a) ==> marks.free_at(a as int)
    &&& forall|a: nat| #[trigger] owned.dom().contains(a) ==> marks.free_at(a as int)
}

/// Token `s` holds unit `u` whole.
pub(in crate::graph) open spec fn holds_unit(s: Span, u: int) -> bool {
    s.start() <= 16 * u && 16 * u + 16 <= s.end()
}

/// Every unit taken from `before` to `after` lies whole in a token past page 0 of maps `from` to
/// `to` of `ms`.
pub(in crate::graph) open spec fn took_in(ms: Seq<Map<int, Span>>, id: Loc, before: Marks, after: Marks, from: int, to: int) -> bool {
    &&& after.len() == before.len()
    &&& forall|u: int| 0 <= u < before.len() / 16 && #[trigger] after.taken(u) && !before.taken(u)
        ==> exists|t: int, k: int| from <= t < to && held(ms, id, t, k) && !in_page_zero(t, k) && #[trigger] holds_unit(ms[t][k], u)
}

/// Taking only units of the tokens of maps `from` to `to` leaves free what was of the maps
/// after, and the bytes owned.
pub(in crate::graph) proof fn lemma_left_free(
    ms: Seq<Map<int, Span>>,
    id: Loc,
    owned: Map<nat, u8>,
    before: Marks,
    after: Marks,
    from: int,
    to: int,
)
    requires
        left_free(ms, id, owned, from, before),
        took_in(ms, id, before, after, from, to),
        from <= to,
        before.len() % 16 == 0,
        forall|t: int, k: int, s: int, j: int| held(ms, id, t, k) && held(ms, id, s, j) && (t != s || k != j)
            ==> #[trigger] reach(ms[t], k).disjoint(#[trigger] reach(ms[s], j)),
        forall|t: int, k: int, a: nat| held(ms, id, t, k) && #[trigger] reach(ms[t], k).contains(a)
            ==> !owned.dom().contains(a),
    ensures
        left_free(ms, id, owned, to, after),
{
    assert forall|t: int, k: int, a: nat| to <= t && held(ms, id, t, k) && !in_page_zero(t, k)
        && #[trigger] reach(ms[t], k).contains(a) implies after.free_at(a as int) by {
        assert(before.free_at(a as int));
        let u = a as int / 16;
        if after.taken(u) {
            assert(u < before.len() / 16);
            let (s, j) = choose|s: int, j: int| from <= s < to && held(ms, id, s, j) && !in_page_zero(s, j)
                && #[trigger] holds_unit(ms[s][j], u);
            assert(reach(ms[s], j).contains(a));
            assert(reach(ms[t], k).disjoint(reach(ms[s], j)));
        }
    }
    assert forall|a: nat| #[trigger] owned.dom().contains(a) implies after.free_at(a as int) by {
        assert(before.free_at(a as int));
        let u = a as int / 16;
        if after.taken(u) {
            assert(u < before.len() / 16);
            let (s, j) = choose|s: int, j: int| from <= s < to && held(ms, id, s, j) && !in_page_zero(s, j)
                && #[trigger] holds_unit(ms[s][j], u);
            assert(reach(ms[s], j).contains(a));
        }
    }
}

/// A store opened from a memory a graph saved took, past page 0, only its parts' units: every
/// token the graph kept past page 0, and every byte it owned, lies in no such unit.
pub(in crate::graph) proof fn lemma_left_start(
    ms: Seq<Map<int, Span>>,
    id: Loc,
    owned: Map<nat, u8>,
    marks: Marks,
    model: PartsModel,
    minted: nat,
)
    requires
        marks.len() % 16 == 0,
        forall|u: int| 0 <= u < marks.len() / 16 && #[trigger] marks.taken(u) ==> u < 256 || parts_unit(model, minted, u),
        forall|t: int, k: int, a: nat| held(ms, id, t, k) && !in_page_zero(t, k) && #[trigger] reach(ms[t], k).contains(a)
            ==> PAGE <= a < marks.len() && forall|u: int| #[trigger] in_unit(u, a) ==> !parts_unit(model, minted, u),
        forall|a: nat| #[trigger] owned.dom().contains(a)
            ==> PAGE <= a < marks.len() && forall|u: int| #[trigger] in_unit(u, a) ==> !parts_unit(model, minted, u),
    ensures
        left_free(ms, id, owned, 0, marks),
{
    assert forall|t: int, k: int, a: nat| 0 <= t && held(ms, id, t, k) && !in_page_zero(t, k)
        && #[trigger] reach(ms[t], k).contains(a) implies marks.free_at(a as int) by {
        let u = a as int / 16;
        assert(in_unit(u, a));
        assert(u < marks.len() / 16);
    }
    assert forall|a: nat| #[trigger] owned.dom().contains(a) implies marks.free_at(a as int) by {
        let u = a as int / 16;
        assert(in_unit(u, a));
        assert(u < marks.len() / 16);
    }
}

} // verus!
