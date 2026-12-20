//! Where a walk in ascending order stops: why it did, and what it handed out when it stopped
//! past the last target asked for.

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::edge::Order;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// No target in `log` is above `till`.
pub(crate) open spec fn beneath(log: Seq<(u32, Seq<u8>)>, till: int) -> bool {
    forall|i: int| 0 <= i < log.len() ==> #[trigger] log[i].0 <= till
}

/// Where a walk that stops past `till` stands: when it stopped there (`past`), the last edge in
/// `log`, the first above `till`, was not handed out and none before it goes above; otherwise
/// none goes above.
pub(crate) open spec fn under(log: Seq<(u32, Seq<u8>)>, till: int, past: bool) -> bool {
    if past {
        &&& log.len() > 0
        &&& log.last().0 > till
        &&& beneath(log.drop_last(), till)
    } else {
        beneath(log, till)
    }
}

/// How many of `es` are edge `e`, if its target lies within `span`; none otherwise.
pub(crate) open spec fn kept_in(es: Seq<(u32, Seq<u8>)>, span: (int, int), e: (u32, Seq<u8>)) -> nat {
    if span.0 <= e.0 <= span.1 { es.to_multiset().count(e) } else { 0 }
}

/// Whether target `t` comes before target `last` in `order`.
pub(crate) open spec fn before(order: Order, t: int, last: int) -> bool {
    match order {
        Order::Ascending => t < last,
        Order::Descending => t > last,
    }
}

/// `log` holds the edges of `es` within `span`, each as often as `es` does, or, when the walk
/// was stopped, none more often, and those before the last one's target in `order` as often.
pub(crate) open spec fn handed_within(log: Seq<(u32, Seq<u8>)>, es: Seq<(u32, Seq<u8>)>, span: (int, int), stopped: bool, order: Order) -> bool {
    &&& forall|i: int| 0 <= i < log.len() ==> span.0 <= #[trigger] log[i].0 <= span.1
    &&& if stopped {
        &&& log.len() > 0
        &&& forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) <= kept_in(es, span, e)
            && (before(order, e.0 as int, log.last().0 as int) ==> log.to_multiset().count(e) == kept_in(es, span, e))
    } else {
        forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) == kept_in(es, span, e)
    }
}

/// [`rising_from`] for the edges of `es` within `span`: `log` ascends within it and holds
/// them as [`handed_within`] says.
pub(crate) open spec fn rising_within(log: Seq<(u32, Seq<u8>)>, es: Seq<(u32, Seq<u8>)>, span: (int, int), stopped: bool) -> bool {
    &&& ordered(targets(log))
    &&& handed_within(log, es, span, stopped, Order::Ascending)
}

/// A walk from `span.0` that stops past `span.1` hands out the edges of `es` within `span`:
/// those its log holds, but for the last when it stopped past `span.1`.
pub(crate) proof fn lemma_within(log: Seq<(u32, Seq<u8>)>, es: Seq<(u32, Seq<u8>)>, span: (int, int), stopped: bool, past: bool)
    requires
        rising_from(log, es, span.0, stopped),
        under(log, span.1, past),
        past ==> stopped,
    ensures
        rising_within(if past { log.drop_last() } else { log }, es, span, stopped && !past),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    if past {
        let calls = log.drop_last();
        let last = log.last();
        assert(log =~= calls.push(last));
        assert(log.to_multiset() == calls.to_multiset().insert(last));
        assert forall|a: int, b: int| 0 <= a <= b < calls.len() implies #[trigger] targets(calls)[a] <= #[trigger] targets(calls)[b] by {
            assert(targets(log)[a] <= targets(log)[b]);
        }
        assert forall|i: int| 0 <= i < calls.len() implies span.0 <= #[trigger] calls[i].0 <= span.1 by {
            assert(calls[i] == log[i]);
        }
        assert forall|e: (u32, Seq<u8>)| #[trigger] calls.to_multiset().count(e) == kept_in(es, span, e) by {
            if e.0 <= span.1 {
                assert(e != last);
                assert(log.to_multiset().count(e) == calls.to_multiset().count(e));
            } else if calls.to_multiset().count(e) > 0 {
                assert(calls.contains(e));
                let j = choose|j: int| 0 <= j < calls.len() && calls[j] == e;
                assert(calls[j].0 <= span.1);
            }
        }
    } else {
        assert forall|e: (u32, Seq<u8>)| e.0 > span.1 implies #[trigger] log.to_multiset().count(e) == 0 by {
            if log.to_multiset().count(e) > 0 {
                assert(log.contains(e));
                let j = choose|j: int| 0 <= j < log.len() && log[j] == e;
                assert(log[j].0 <= span.1);
            }
        }
        if stopped {
            assert forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) <= kept_in(es, span, e)
                && (e.0 < log.last().0 ==> log.to_multiset().count(e) == kept_in(es, span, e)) by {
                assert(log.last() == log[log.len() - 1]);
            }
        }
    }
}

} // verus!

/// Why a walk stopped: `f` broke, or it came to an edge above the last target asked for, which
/// it did not hand out.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Halt<B> {
    /// `f` broke with this value.
    Broke(B),
    /// The next edge went past the last target asked for.
    Past,
}

/// The value `f` broke with, if that is why the walk stopped.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some == (halt matches Some(Halt::Broke(_))),
))]
pub(crate) fn broke<B>(halt: Option<Halt<B>>) -> Option<B> {
    match halt {
        Some(Halt::Broke(stop)) => Some(stop),
        Some(Halt::Past) | None => None,
    }
}
