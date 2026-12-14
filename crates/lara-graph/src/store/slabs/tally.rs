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
use super::counts::{Added, Counts, Fronting, Seen, page_of, tracked};
#[cfg(verus_keep_ghost)]
use super::fronts::{Fronts, front_of};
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

/// Which of its page's extents of class `c` the one at slot `o` is.
pub(crate) open spec fn index_of(c: int, o: u64) -> int {
    (o as int % PAGE as int - front_of(c)) / (size_of(c) as int)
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
        index_of(c, slot_at(c, p, k) as u64) == k,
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
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(k, size);
    assert(within - front == size * k) by (nonlinear_arith)
        requires
            within == front + k * size,
    ;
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
        k == index_of(c, o),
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

/// Whether the entries count all of class `c`'s free list.
pub(crate) open spec fn all(seen: Seq<Seen>, c: int) -> bool {
    0 <= c < SLAB_CLASSES && seen[c] == Seen::All
}

/// The entries agree with the free lists `lists` and the pages with front bytes `fronts`: a
/// tracked page whose entry is of a class counted in full counts the slots of that class the
/// class's list holds on it; such a class's list holds slots on the pages whose entries are
/// of the class alone; and a page marked fronted is on its class's list of pages with front
/// bytes.
#[verifier::opaque]
pub(crate) closed spec fn tallied(lists: Seq<Seq<u64>>, seen: Seq<Seen>, counts: Counts, fronts: Fronts) -> bool {
    &&& counts.wf()
    &&& forall|p: int| #![trigger counts.entry(p)] 0 <= p < 0x1_0000_0000 && all(seen, counts.class(p))
        ==> held_on(lists[counts.class(p)], counts.class(p), p).len() == counts.count(p)
    &&& forall|c: int, o: u64| #![trigger lists[c].contains(o)] all(seen, c) && lists[c].contains(o) && slot(c, o) && tracked(o)
        ==> counts.class(page_of(o)) == c
    &&& forall|p: int| #![trigger counts.entry(p)] 0 <= p < 0x1_0000_0000 && counts.fronted(p)
        ==> 0 <= counts.class(p) < SLAB_CLASSES && fronts.holds(counts.class(p), (p * PAGE) as u64)
}

/// `after` is `before` with `x` taken from class `c`'s list, where it was.
pub(crate) open spec fn without(after: Seq<Seq<u64>>, before: Seq<Seq<u64>>, c: int, x: u64) -> bool {
    &&& after.len() == before.len()
    &&& forall|k: int| 0 <= k < before.len() && k != c ==> #[trigger] after[k] == before[k]
    &&& forall|o: u64| #[trigger] after[c].contains(o) == (before[c].contains(o) && o != x)
}

/// Entries that count nothing agree with any lists, with no class counted in full.
pub(crate) proof fn lemma_tally_none(lists: Seq<Seq<u64>>, seen: Seq<Seen>, counts: Counts, fronts: Fronts)
    requires
        counts.wf(),
        forall|p: int| #[trigger] counts.entry(p) == 0,
        forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] seen[c] == Seen::Some,
    ensures
        tallied(lists, seen, counts, fronts),
{
    reveal(tallied);
}

/// The entries agree still when a class is no longer counted in full.
pub(crate) proof fn lemma_tally_less(lists: Seq<Seq<u64>>, seen: Seq<Seen>, counts: Counts, fronts: Fronts, t: int)
    requires
        tallied(lists, seen, counts, fronts),
        0 <= t < seen.len(),
    ensures
        tallied(lists, seen.update(t, Seen::Some), counts, fronts),
{
    reveal(tallied);
    let less = seen.update(t, Seen::Some);
    assert forall|c: int| all(less, c) implies all(seen, c) by {}
}

/// The entries agree after an extent leaves class `c`'s list, once the entries no longer
/// count it if they did: if the class is counted in full and the extent is a slot.
pub(crate) proof fn lemma_tally_taken(
    lists: Seq<Seq<u64>>,
    after: Seq<Seq<u64>>,
    seen: Seq<Seen>,
    counts: Counts,
    now: Counts,
    fronts: Fronts,
    c: int,
    x: u64,
)
    requires
        tallied(lists, seen, counts, fronts),
        0 <= c < SLAB_CLASSES,
        lists.len() == SLAB_CLASSES,
        without(after, lists, c, x),
        lists[c].contains(x),
        if all(seen, c) && slot(c, x) {
            now.removed(&counts, x)
        } else {
            now == counts
        },
    ensures
        tallied(after, seen, now, fronts),
{
    reveal(tallied);
    broadcast use vstd::set::group_set_lemmas;
    let p = page_of(x);
    let counted = all(seen, c) && slot(c, x);
    lists[c].to_set_ensures();
    after[c].to_set_ensures();
    if counted && tracked(x) {
        assert(counts.class(p) == c);
        assert(held_on(lists[c], c, p).contains(x));
        assert(counts.count(p) > 0);
    }
    assert forall|q: int| #![trigger now.entry(q)] 0 <= q < 0x1_0000_0000 && all(seen, now.class(q))
        implies held_on(after[now.class(q)], now.class(q), q).len() == now.count(q) by {
        let t = now.class(q);
        assert(now.class(q) == counts.class(q));
        assert(counts.entry(q) == counts.entry(q));
        if t != c {
            assert(after[t] == lists[t]);
        } else if q == p && counted {
            assert(held_on(after[c], c, q) =~= held_on(lists[c], c, q).remove(x));
        } else {
            assert(held_on(after[c], c, q) =~= held_on(lists[c], c, q));
        }
    }
    assert forall|k: int, o: u64| #![trigger after[k].contains(o)] all(seen, k) && after[k].contains(o) && slot(k, o) && tracked(o)
        implies now.class(page_of(o)) == k by {
        assert(lists[k].contains(o));
        assert(counts.entry(page_of(o)) == counts.entry(page_of(o)));
    }
    assert forall|q: int| #![trigger now.entry(q)] 0 <= q < 0x1_0000_0000 && now.fronted(q)
        implies 0 <= now.class(q) < SLAB_CLASSES && fronts.holds(now.class(q), (q * PAGE) as u64) by {
        assert(counts.entry(q) == counts.entry(q));
    }
}

/// `after` is `before` with `x`, which was not there, put on class `c`'s list.
pub(crate) open spec fn with(after: Seq<Seq<u64>>, before: Seq<Seq<u64>>, c: int, x: u64) -> bool {
    &&& after.len() == before.len()
    &&& forall|k: int| 0 <= k < before.len() && k != c ==> #[trigger] after[k] == before[k]
    &&& forall|o: u64| #[trigger] after[c].contains(o) == (before[c].contains(o) || o == x)
    &&& !before[c].contains(x)
}

/// The entries agree after an extent they do not count joins class `c`'s list: the class is
/// not counted in full, or the extent is no slot or lies past the pages tracked.
pub(crate) proof fn lemma_tally_uncounted(
    lists: Seq<Seq<u64>>,
    after: Seq<Seq<u64>>,
    seen: Seq<Seen>,
    counts: Counts,
    fronts: Fronts,
    c: int,
    x: u64,
)
    requires
        tallied(lists, seen, counts, fronts),
        0 <= c < SLAB_CLASSES,
        lists.len() == SLAB_CLASSES,
        with(after, lists, c, x),
        !(all(seen, c) && slot(c, x) && tracked(x)),
    ensures
        tallied(after, seen, counts, fronts),
{
    reveal(tallied);
    broadcast use vstd::set::group_set_lemmas;
    lists[c].to_set_ensures();
    after[c].to_set_ensures();
    assert forall|q: int| #![trigger counts.entry(q)] 0 <= q < 0x1_0000_0000 && all(seen, counts.class(q))
        implies held_on(after[counts.class(q)], counts.class(q), q).len() == counts.count(q) by {
        let t = counts.class(q);
        if t != c {
            assert(after[t] == lists[t]);
        } else {
            assert(held_on(after[c], c, q) =~= held_on(lists[c], c, q));
        }
    }
    assert forall|k: int, o: u64| #![trigger after[k].contains(o)] all(seen, k) && after[k].contains(o) && slot(k, o) && tracked(o)
        implies counts.class(page_of(o)) == k by {
        assert(lists[k].contains(o));
    }
}

/// The entries agree after a slot of class `c`, counted in full, joins the class's list and
/// the entries count it, the class it displaced on its page, if any, no longer counted in
/// full.
pub(crate) proof fn lemma_tally_given(
    lists: Seq<Seq<u64>>,
    after: Seq<Seq<u64>>,
    seen: Seq<Seen>,
    counts: Counts,
    now: Counts,
    fronts: Fronts,
    c: int,
    x: u64,
    r: Added,
)
    requires
        tallied(lists, seen, counts, fronts),
        0 <= c < SLAB_CLASSES,
        lists.len() == SLAB_CLASSES,
        with(after, lists, c, x),
        all(seen, c),
        slot(c, x),
        tracked(x),
        now.added(&counts, x, c, r),
        r != Added::Full,
        match r {
            Added::Displaced(other) => !all(seen, other as int),
            _ => true,
        },
    ensures
        tallied(after, seen, now, fronts),
{
    reveal(tallied);
    broadcast use vstd::set::group_set_lemmas;
    let p = page_of(x);
    lists[c].to_set_ensures();
    after[c].to_set_ensures();
    let was = held_on(lists[c], c, p);
    assert(counts.entry(p) == counts.entry(p));
    let joined = r == Added::Joined || (r == Added::Began && counts.class(p) == c);
    if !joined {
        // No slot of the class was on the page: its entry was another class's.
        assert(was =~= Set::<u64>::empty()) by {
            assert forall|o: u64| !was.contains(o) by {
                if was.contains(o) {
                    assert(lists[c].contains(o));
                    assert(tracked(o));
                }
            }
        }
    } else if r == Added::Began {
        was.lemma_len0_is_empty();
    }
    assert forall|q: int| #![trigger now.entry(q)] 0 <= q < 0x1_0000_0000 && all(seen, now.class(q))
        implies held_on(after[now.class(q)], now.class(q), q).len() == now.count(q) by {
        let t = now.class(q);
        assert(counts.entry(q) == counts.entry(q));
        if q == p {
            assert(held_on(after[c], c, p) =~= was.insert(x));
        } else if t != c {
            assert(after[t] == lists[t]);
        } else {
            assert(held_on(after[c], c, q) =~= held_on(lists[c], c, q));
        }
    }
    assert forall|k: int, o: u64| #![trigger after[k].contains(o)] all(seen, k) && after[k].contains(o) && slot(k, o) && tracked(o)
        implies now.class(page_of(o)) == k by {
        let q = page_of(o);
        assert(counts.entry(q) == counts.entry(q));
        if !(k == c && o == x) {
            assert(lists[k].contains(o));
            if q == p && k != c {
                // The page's entry was of class `k`, counted in full, and counted nothing.
                lists[k].to_set_ensures();
                assert(held_on(lists[k], k, p).contains(o));
            }
        }
    }
    assert forall|q: int| #![trigger now.entry(q)] 0 <= q < 0x1_0000_0000 && now.fronted(q)
        implies 0 <= now.class(q) < SLAB_CLASSES && fronts.holds(now.class(q), (q * PAGE) as u64) by {
        assert(counts.entry(q) == counts.entry(q));
    }
}

/// The entries agree after a page joins class `c`'s list of pages with front bytes and is
/// marked so, the class it displaced on the page, if any, no longer counted in full.
pub(crate) proof fn lemma_tally_fronted(
    lists: Seq<Seq<u64>>,
    seen: Seq<Seen>,
    counts: Counts,
    now: Counts,
    fronts: Fronts,
    linked: Fronts,
    c: int,
    page: u64,
    r: Fronting,
)
    requires
        tallied(lists, seen, counts, fronts),
        0 <= c < SLAB_CLASSES,
        page % PAGE == 0,
        forall|k: int, q: u64| fronts.holds(k, q) ==> #[trigger] linked.holds(k, q),
        linked.holds(c, page),
        now.marked(&counts, page, c, r),
        match r {
            Fronting::Displaced(other) => !all(seen, other as int),
            _ => true,
        },
    ensures
        tallied(lists, seen, now, linked),
{
    reveal(tallied);
    broadcast use vstd::set::group_set_lemmas;
    let p = page_of(page);
    assert(counts.entry(p) == counts.entry(p));
    assert(p * PAGE == page) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(page as int, PAGE as int);
    }
    assert forall|q: int| #![trigger now.entry(q)] 0 <= q < 0x1_0000_0000 && all(seen, now.class(q))
        implies held_on(lists[now.class(q)], now.class(q), q).len() == now.count(q) by {
        assert(counts.entry(q) == counts.entry(q));
        if q == p && tracked(page) && counts.class(p) != c {
            let held = held_on(lists[c], c, p);
            lists[c].to_set_ensures();
            assert(held =~= Set::<u64>::empty()) by {
                assert forall|o: u64| !held.contains(o) by {
                    if held.contains(o) {
                        assert(lists[c].contains(o));
                        assert(tracked(o));
                    }
                }
            }
        }
    }
    assert forall|k: int, o: u64| #![trigger lists[k].contains(o)] all(seen, k) && lists[k].contains(o) && slot(k, o) && tracked(o)
        implies now.class(page_of(o)) == k by {
        let q = page_of(o);
        assert(counts.entry(q) == counts.entry(q));
        if q == p && k != c && tracked(page) {
            lists[k].to_set_ensures();
            assert(held_on(lists[k], k, p).contains(o));
        }
    }
    assert forall|q: int| #![trigger now.entry(q)] 0 <= q < 0x1_0000_0000 && now.fronted(q)
        implies 0 <= now.class(q) < SLAB_CLASSES && linked.holds(now.class(q), (q * PAGE) as u64) by {
        assert(counts.entry(q) == counts.entry(q));
        if q != p || !tracked(page) {
            assert(fronts.holds(counts.class(q), (q * PAGE) as u64));
        }
    }
}

/// The entries agree after every slot of class `c` on page `p`, whose entry was the class's,
/// has left the class's list, the page's entry counts nothing and is unmarked, and the page
/// may have left the class's list of pages with front bytes.
pub(crate) proof fn lemma_tally_gone(
    lists: Seq<Seq<u64>>,
    after: Seq<Seq<u64>>,
    seen: Seq<Seen>,
    counts: Counts,
    now: Counts,
    fronts: Fronts,
    left: Fronts,
    c: int,
    p: int,
)
    requires
        tallied(lists, seen, counts, fronts),
        0 <= c < SLAB_CLASSES,
        lists.len() == SLAB_CLASSES,
        0 <= p < 0x1_0000_0000,
        counts.class(p) == c,
        after.len() == lists.len(),
        forall|k: int| 0 <= k < lists.len() && k != c ==> #[trigger] after[k] == lists[k],
        forall|o: u64| #[trigger] after[c].contains(o) == (lists[c].contains(o) && !(slot(c, o) && page_of(o) == p)),
        now.wf(),
        now.same_but(&counts, p),
        now.count(p) == 0,
        !now.fronted(p),
        forall|k: int, q: u64| 0 <= k < SLAB_CLASSES && fronts.holds(k, q) && !(k == c && q == p * PAGE) ==> #[trigger] left.holds(k, q),
    ensures
        tallied(after, seen, now, left),
{
    reveal(tallied);
    broadcast use vstd::set::group_set_lemmas;
    lists[c].to_set_ensures();
    after[c].to_set_ensures();
    assert(counts.entry(p) == counts.entry(p));
    assert forall|q: int| #![trigger now.entry(q)] 0 <= q < 0x1_0000_0000 && all(seen, now.class(q))
        implies held_on(after[now.class(q)], now.class(q), q).len() == now.count(q) by {
        let t = now.class(q);
        assert(counts.entry(q) == counts.entry(q));
        let held = held_on(after[t], t, q);
        if q == p {
            after[t].to_set_ensures();
            assert(held =~= Set::<u64>::empty()) by {
                assert forall|o: u64| !held.contains(o) by {
                    if held.contains(o) && t != c {
                        assert(lists[t].contains(o));
                        assert(tracked(o));
                    }
                }
            }
        } else if t != c {
            assert(after[t] == lists[t]);
        } else {
            assert(held =~= held_on(lists[c], c, q));
        }
    }
    assert forall|k: int, o: u64| #![trigger after[k].contains(o)] all(seen, k) && after[k].contains(o) && slot(k, o) && tracked(o)
        implies now.class(page_of(o)) == k by {
        assert(lists[k].contains(o));
        assert(counts.entry(page_of(o)) == counts.entry(page_of(o)));
    }
    assert forall|q: int| #![trigger now.entry(q)] 0 <= q < 0x1_0000_0000 && now.fronted(q)
        implies 0 <= now.class(q) < SLAB_CLASSES && left.holds(now.class(q), (q * PAGE) as u64) by {
        assert(counts.entry(q) == counts.entry(q));
        assert(q != p);
        assert((q * PAGE) as u64 != p * PAGE) by (nonlinear_arith)
            requires
                0 <= q < 0x1_0000_0000,
                0 <= p < 0x1_0000_0000,
                q != p,
                PAGE == 4096,
        ;
        assert(fronts.holds(counts.class(q), (q * PAGE) as u64));
    }
}

/// Entries that count nothing agree with lists that hold nothing.
pub(crate) proof fn lemma_tally_empty(lists: Seq<Seq<u64>>, seen: Seq<Seen>, counts: Counts, fronts: Fronts)
    requires
        counts.wf(),
        forall|p: int| #[trigger] counts.entry(p) == 0,
        forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] lists[c] == Seq::<u64>::empty(),
    ensures
        tallied(lists, seen, counts, fronts),
{
    reveal(tallied);
    broadcast use vstd::set::group_set_lemmas;
    assert forall|p: int| #![trigger counts.entry(p)] 0 <= p < 0x1_0000_0000 && all(seen, counts.class(p))
        implies held_on(lists[counts.class(p)], counts.class(p), p).len() == counts.count(p) by {
        let list = lists[counts.class(p)];
        list.to_set_ensures();
        assert(held_on(list, counts.class(p), p) =~= Set::<u64>::empty());
    }
}

/// Entries that say what others do agree with what those agree with.
pub(crate) proof fn lemma_tally_same(lists: Seq<Seq<u64>>, seen: Seq<Seen>, counts: Counts, now: Counts, fronts: Fronts)
    requires
        tallied(lists, seen, counts, fronts),
        now.wf(),
        forall|p: int| #[trigger] now.entry(p) == counts.entry(p),
    ensures
        tallied(lists, seen, now, fronts),
{
    reveal(tallied);
    assert forall|p: int| #![trigger now.entry(p)] 0 <= p < 0x1_0000_0000 && all(seen, now.class(p)) implies held_on(
        lists[now.class(p)],
        now.class(p),
        p,
    ).len() == now.count(p) by {
        assert(now.entry(p) == counts.entry(p));
    }
    assert forall|c: int, o: u64|
        #![trigger lists[c].contains(o)]
        all(seen, c) && lists[c].contains(o) && slot(c, o) && tracked(o) implies now.class(page_of(o)) == c by {
        assert(now.entry(page_of(o)) == counts.entry(page_of(o)));
    }
    assert forall|p: int| #![trigger now.entry(p)] 0 <= p < 0x1_0000_0000 && now.fronted(p) implies 0 <= now.class(p)
        < SLAB_CLASSES && fronts.holds(now.class(p), (p * PAGE) as u64) by {
        assert(now.entry(p) == counts.entry(p));
    }
}

/// A page whose entry counts as many extents of class `c`, counted in full, as a page holds
/// has every one of its slots on the class's list, and, marked fronted, is on the class's
/// list of pages with front bytes.
pub(crate) proof fn lemma_tally_whole(lists: Seq<Seq<u64>>, seen: Seq<Seen>, counts: Counts, fronts: Fronts, c: int, p: int)
    requires
        tallied(lists, seen, counts, fronts),
        all(seen, c),
        0 <= p < 0x1_0000_0000,
        counts.class(p) == c,
        counts.count(p) == per_of(c),
    ensures
        forall|k: int| 0 <= k < per_of(c) ==> lists[c].contains(#[trigger] slot_at(c, p, k) as u64),
        counts.fronted(p) ==> fronts.holds(c, (p * PAGE) as u64),
{
    reveal(tallied);
    broadcast use vstd::set::group_set_lemmas;
    let list = lists[c];
    list.to_set_ensures();
    let _ = counts.entry(p);
    let held = held_on(list, c, p);
    let every = slots(c, p, per_of(c));
    lemma_slots(c, p, per_of(c));
    assert(held.subset_of(every)) by {
        assert forall|o: u64| held.contains(o) implies every.contains(o) by {
            let k = lemma_slot_index(c, o);
            assert(every.contains(slot_at(c, p, k) as u64));
        }
    }
    vstd::set_lib::lemma_subset_equality(held, every);
    assert forall|k: int| 0 <= k < per_of(c) implies list.contains(#[trigger] slot_at(c, p, k) as u64) by {
        assert(every.contains(slot_at(c, p, k) as u64));
        assert(held.contains(slot_at(c, p, k) as u64));
    }
}

/// The entries agree with lists that differ in the list of a class not counted in full.
pub(crate) proof fn lemma_tally_relisted(
    lists: Seq<Seq<u64>>,
    other: Seq<Seq<u64>>,
    seen: Seq<Seen>,
    counts: Counts,
    fronts: Fronts,
    c: int,
)
    requires
        tallied(lists, seen, counts, fronts),
        !all(seen, c),
        other.len() == lists.len(),
        lists.len() == SLAB_CLASSES,
        forall|k: int| 0 <= k < lists.len() && k != c ==> #[trigger] other[k] == lists[k],
    ensures
        tallied(other, seen, counts, fronts),
{
    reveal(tallied);
    assert forall|p: int| #![trigger counts.entry(p)] 0 <= p < 0x1_0000_0000 && all(seen, counts.class(p)) implies held_on(
        other[counts.class(p)],
        counts.class(p),
        p,
    ).len() == counts.count(p) by {
        assert(other[counts.class(p)] == lists[counts.class(p)]);
    }
    assert forall|k: int, o: u64|
        #![trigger other[k].contains(o)]
        all(seen, k) && other[k].contains(o) && slot(k, o) && tracked(o) implies counts.class(page_of(o)) == k by {
        assert(other[k] == lists[k]);
        assert(lists[k].contains(o));
    }
}

/// Entries wiped of class `c` agree with the lists with `c`'s list emptied, and `c` counted in
/// full: what counting a class's list from nothing starts from.
pub(crate) proof fn lemma_tally_adopted(
    lists: Seq<Seq<u64>>,
    seen: Seq<Seen>,
    counts: Counts,
    wiped: Counts,
    fronts: Fronts,
    c: int,
)
    requires
        tallied(lists, seen, counts, fronts),
        0 <= c < SLAB_CLASSES,
        lists.len() == SLAB_CLASSES,
        seen.len() == SLAB_CLASSES,
        wiped.wf(),
        forall|p: int| #[trigger] wiped.entry(p) == (if counts.class(p) == c { 0 } else { counts.entry(p) }),
    ensures
        tallied(lists.update(c, Seq::<u64>::empty()), seen.update(c, Seen::All), wiped, fronts),
{
    reveal(tallied);
    broadcast use vstd::set::group_set_lemmas;
    let after = lists.update(c, Seq::<u64>::empty());
    let now = seen.update(c, Seen::All);
    assert forall|p: int| #![trigger wiped.entry(p)] 0 <= p < 0x1_0000_0000 && all(now, wiped.class(p)) implies held_on(
        after[wiped.class(p)],
        wiped.class(p),
        p,
    ).len() == wiped.count(p) by {
        let _ = counts.entry(p);
        let k = wiped.class(p);
        let held = held_on(after[k], k, p);
        after[k].to_set_ensures();
        if counts.class(p) == c {
            assert(k == 0 && wiped.count(p) == 0);
            assert(held =~= Set::<u64>::empty()) by {
                assert forall|o: u64| !held.contains(o) by {
                    if held.contains(o) {
                        assert(after[k].contains(o));
                        assert(k != c);
                        assert(lists[k].contains(o));
                        assert(tracked(o));
                        assert(counts.class(page_of(o)) == k);
                    }
                }
            }
        } else {
            assert(wiped.entry(p) == counts.entry(p));
            assert(after[k] == lists[k]);
        }
    }
    assert forall|k: int, o: u64|
        #![trigger after[k].contains(o)]
        all(now, k) && after[k].contains(o) && slot(k, o) && tracked(o) implies wiped.class(page_of(o)) == k by {
        if k == c {
            assert(after[k] =~= Seq::<u64>::empty());
        } else {
            assert(lists[k].contains(o));
            assert(wiped.entry(page_of(o)) == counts.entry(page_of(o)));
        }
    }
    assert forall|p: int| #![trigger wiped.entry(p)] 0 <= p < 0x1_0000_0000 && wiped.fronted(p) implies 0 <= wiped.class(p)
        < SLAB_CLASSES && fronts.holds(wiped.class(p), (p * PAGE) as u64) by {
        let _ = counts.entry(p);
    }
}

} // verus!
