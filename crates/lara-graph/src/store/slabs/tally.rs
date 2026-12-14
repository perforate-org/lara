//! How the entries of [`super::counts::Counts`] tie to the free lists: what lets the slabs
//! free a whole page the moment the last of its extents is freed.
//!
//! A slot is where one of a class's extents lies on its page: past the front bytes, a whole
//! number of extents in. A page whose entry counts all but one of its slots, the last of them
//! about to be freed, has every other slot on the class's free list
//! ([`lemma_all_held`]): the slots held are distinct, and there are no more slots than that.

#[cfg(verus_keep_ghost)]
use super::super::header::PAGE;
#[cfg(verus_keep_ghost)]
use super::counts::page_of;
#[cfg(verus_keep_ghost)]
use super::fronts::front_of;
#[cfg(verus_keep_ghost)]
use super::{SLAB_CLASSES, lemma_page_divides, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Whether `o` is where an extent of class `c` lies on its page.
pub(crate) open spec fn slot(c: int, o: u64) -> bool {
    let within = o as int % PAGE as int;
    &&& within >= front_of(c)
    &&& (within - front_of(c)) % (size_of(c) as int) == 0
}

/// How many extents of class `c` a page holds.
pub(crate) open spec fn per_of(c: int) -> int {
    PAGE as int / size_of(c) as int
}

/// Where the `k`-th extent of class `c` lies on page `p`.
pub(crate) open spec fn slot_at(c: int, p: int, k: int) -> int {
    p * PAGE + front_of(c) + k * size_of(c)
}

/// The slots of class `c` on page `p` that `list` holds.
pub(crate) open spec fn held_on(list: Seq<u64>, c: int, p: int) -> Set<u64> {
    list.to_set().filter(|o: u64| slot(c, o) && page_of(o) == p)
}

/// The first `n` slots of class `c` on page `p`.
spec fn slots(c: int, p: int, n: int) -> Set<u64>
    decreases n,
{
    if n <= 0 {
        Set::empty()
    } else {
        slots(c, p, n - 1).insert(slot_at(c, p, n - 1) as u64)
    }
}

/// A page of class `c` is its front bytes and its extents, and its slots lie within it.
pub(crate) proof fn lemma_slot_at(c: int, p: int, k: int)
    requires
        0 <= c < SLAB_CLASSES,
        0 <= p < 0x1_0000_0000,
        0 <= k < per_of(c),
    ensures
        per_of(c) * size_of(c) + front_of(c) == PAGE,
        p * PAGE <= slot_at(c, p, k),
        slot_at(c, p, k) + size_of(c) <= (p + 1) * PAGE,
        slot_at(c, p, k) <= u64::MAX,
        slot(c, slot_at(c, p, k) as u64),
        page_of(slot_at(c, p, k) as u64) == p,
{
    lemma_page_divides(c);
    let (size, front, per) = (size_of(c) as int, front_of(c) as int, per_of(c));
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(PAGE as int, size);
    assert(per * size + front == PAGE) by (nonlinear_arith)
        requires
            PAGE as int == size * per + front,
    ;
    assert(0 <= k * size && k * size + size <= per * size) by (nonlinear_arith)
        requires
            0 <= k < per,
            size > 0,
    ;
    let within = front + k * size;
    let o = slot_at(c, p, k);
    assert(o == PAGE as int * p + within) by (nonlinear_arith)
        requires
            o == p * PAGE + front + k * size,
            within == front + k * size,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(o, PAGE as int, p, within);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k, size);
    assert(p * PAGE <= 0x1_0000_0000 * 4096 && (p + 1) * PAGE == p * PAGE + PAGE) by (nonlinear_arith)
        requires
            0 <= p < 0x1_0000_0000,
            PAGE == 4096,
    ;
}

/// A slot of class `c` is one of its page's slots by number.
pub(crate) proof fn lemma_slot_index(c: int, o: u64) -> (k: int)
    requires
        0 <= c < SLAB_CLASSES,
        slot(c, o),
    ensures
        0 <= k < per_of(c),
        o == slot_at(c, page_of(o), k),
{
    lemma_page_divides(c);
    let (size, front, per) = (size_of(c) as int, front_of(c) as int, per_of(c));
    let (p, within) = (o as int / PAGE as int, o as int % PAGE as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(o as int, PAGE as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(PAGE as int, size);
    let d = within - front;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d, size);
    let k = d / size;
    assert(0 <= k < per) by (nonlinear_arith)
        requires
            d == size * k,
            0 <= d,
            d + front < PAGE,
            PAGE as int == size * per + front,
            size > 0,
    ;
    assert(o == p * PAGE + front + k * size) by (nonlinear_arith)
        requires
            o == PAGE as int * p + within,
            within - front == size * k,
    ;
    k
}

/// The first `n` slots of a page are `n`, and are the slots numbered below `n`.
proof fn lemma_slots(c: int, p: int, n: int)
    requires
        0 <= c < SLAB_CLASSES,
        0 <= p < 0x1_0000_0000,
        0 <= n <= per_of(c),
    ensures
        slots(c, p, n).len() == n,
        forall|k: int| 0 <= k < n ==> slots(c, p, n).contains(#[trigger] slot_at(c, p, k) as u64),
        forall|o: u64| #[trigger] slots(c, p, n).contains(o) ==> exists|k: int| 0 <= k < n && o == slot_at(c, p, k),
    decreases n,
{
    broadcast use vstd::set::group_set_lemmas;
    if n > 0 {
        lemma_slots(c, p, n - 1);
        let last = slot_at(c, p, n - 1) as u64;
        lemma_slot_at(c, p, n - 1);
        assert(!slots(c, p, n - 1).contains(last)) by {
            if slots(c, p, n - 1).contains(last) {
                let k = choose|k: int| 0 <= k < n - 1 && last == slot_at(c, p, k);
                lemma_page_divides(c);
                assert(false) by (nonlinear_arith)
                    requires
                        k * size_of(c) == (n - 1) * size_of(c),
                        k < n - 1,
                        size_of(c) > 0,
                ;
            }
        }
        assert forall|k: int| 0 <= k < n implies slots(c, p, n).contains(#[trigger] slot_at(c, p, k) as u64) by {
            if k < n - 1 {
                assert(slots(c, p, n - 1).contains(slot_at(c, p, k) as u64));
            }
        }
        assert forall|o: u64| #[trigger] slots(c, p, n).contains(o) implies exists|k: int| 0 <= k < n && o == slot_at(c, p, k) by {
            if o == last {
                assert(o == slot_at(c, p, n - 1));
            } else {
                assert(slots(c, p, n - 1).contains(o));
                let k = choose|k: int| 0 <= k < n - 1 && o == slot_at(c, p, k);
                assert(0 <= k < n && o == slot_at(c, p, k));
            }
        }
    }
}

/// With all but one of the slots of class `c` on page `p` held by `list`, and `x` a slot of
/// the page that `list` does not hold, every other slot of the page is held.
pub(crate) proof fn lemma_all_held(list: Seq<u64>, c: int, p: int, x: u64)
    requires
        0 <= c < SLAB_CLASSES,
        0 <= p < 0x1_0000_0000,
        held_on(list, c, p).len() + 1 == per_of(c),
        slot(c, x),
        page_of(x) == p,
        !list.contains(x),
    ensures
        forall|k: int| 0 <= k < per_of(c) ==> slot_at(c, p, k) == x || list.contains(#[trigger] slot_at(c, p, k) as u64),
{
    broadcast use vstd::set::group_set_lemmas;
    list.to_set_ensures();
    let held = held_on(list, c, p);
    let (all, with) = (slots(c, p, per_of(c)), held.insert(x));
    lemma_slots(c, p, per_of(c));
    assert(!held.contains(x));
    assert(with.subset_of(all)) by {
        assert forall|o: u64| with.contains(o) implies all.contains(o) by {
            let k = lemma_slot_index(c, o);
            assert(all.contains(slot_at(c, p, k) as u64));
        }
    }
    vstd::set_lib::lemma_subset_equality(with, all);
    assert forall|k: int| 0 <= k < per_of(c) implies slot_at(c, p, k) == x || list.contains(#[trigger] slot_at(c, p, k) as u64) by {
        let o = slot_at(c, p, k) as u64;
        lemma_slot_at(c, p, k);
        assert(all.contains(o));
        assert(with.contains(o));
        if o != x {
            assert(held.contains(o));
        }
    }
}

} // verus!
