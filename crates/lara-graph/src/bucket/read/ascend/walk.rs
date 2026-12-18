//! A walk in ascending order and where it hands its edges: the sink, the last target asked for,
//! and, for the proofs, every edge the walk came to, the one past the last target included.

use super::Halt;
#[cfg(verus_keep_ghost)]
use super::beneath;
use crate::bucket::read::sink::Until;
use crate::edge::NodeId;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The edges of `log` the walk handed out: those to `till` or below.
pub(crate) open spec fn handed(log: Seq<(u32, Seq<u8>)>, till: int) -> Seq<(u32, Seq<u8>)>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        let rest = handed(log.drop_last(), till);
        if log.last().0 <= till { rest.push(log.last()) } else { rest }
    }
}

/// An edge noted after `log` is handed out if it goes to `till` or below.
proof fn lemma_handed_push(log: Seq<(u32, Seq<u8>)>, e: (u32, Seq<u8>), till: int)
    ensures
        handed(log.push(e), till) == if e.0 <= till { handed(log, till).push(e) } else { handed(log, till) },
{
    assert(log.push(e).drop_last() =~= log);
}

/// A log with no target above `till` was handed out whole.
pub(crate) proof fn lemma_handed_all(log: Seq<(u32, Seq<u8>)>, till: int)
    requires
        beneath(log, till),
    ensures
        handed(log, till) == log,
    decreases log.len(),
{
    if log.len() > 0 {
        assert(beneath(log.drop_last(), till)) by {
            assert forall|i: int| 0 <= i < log.drop_last().len() implies #[trigger] log.drop_last()[i].0 <= till by {
                assert(log.drop_last()[i] == log[i]);
            }
        }
        lemma_handed_all(log.drop_last(), till);
        assert(log.last() == log[log.len() - 1]);
        assert(log.drop_last().push(log.last()) =~= log);
    }
}

} // verus!

/// A walk's sink, the last target it hands out, and what it came to.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(S))]
pub(crate) struct Walk<S> {
    /// Takes the edges handed out.
    sink: S,
    /// The last target the walk hands out.
    #[cfg(verus_keep_ghost)]
    till: Ghost<u32>,
    /// Every edge the walk came to, in turn.
    #[cfg(verus_keep_ghost)]
    log: Ghost<Seq<(u32, Seq<u8>)>>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<S: crate::bucket::read::sink::Seen> Walk<S> {
    /// Every edge the walk came to, in turn.
    pub(crate) closed spec fn noted(&self) -> Seq<(u32, Seq<u8>)> {
        self.log@
    }

    /// The last target the walk hands out.
    pub(crate) closed spec fn till(&self) -> u32 {
        self.till@
    }

    /// The sink is as its kind keeps it and took the edges noted to the last target or below.
    pub(crate) closed spec fn ok(&self) -> bool {
        &&& self.sink.ok()
        &&& self.sink@ == handed(self.log@, self.till@ as int)
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<S: crate::bucket::read::sink::Seen> Walk<S> {
    /// A walk that hands `sink` the edges to `till` or below; it has come to none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(till): Ghost<u32>
        requires
            sink.ok(),
            sink@.len() == 0,
        ensures
            r.ok(),
            r.noted().len() == 0,
            r.till() == till,
    ))]
    pub(crate) fn new(sink: S) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(sink@ =~= handed(Seq::empty(), till as int));
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {till: Ghost(till), log: Ghost(Seq::empty())}
        Self {
            sink,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            till: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            log: erased!(Ghost),
        }
    }

    /// The sink, which took the edges the walk handed out.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.ok(),
        ensures
            r.ok(),
            r@ == handed(self.noted(), self.till() as int),
    ))]
    pub(crate) fn sink(self) -> S {
        self.sink
    }

    /// Hands the edge to `t` with `value` to the sink, unless `t` is past `till`, the last
    /// target; notes it either way.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).ok(),
            till == old(self).till(),
        ensures
            final(self).ok(),
            final(self).till() == old(self).till(),
            final(self).noted() == old(self).noted().push((t, value@)),
            (r matches ControlFlow::Break(Halt::Past)) == (t > till),
    ))]
    #[inline]
    pub(super) fn hand<B>(&mut self, t: u32, value: &[u8], till: u32) -> ControlFlow<Halt<B>>
    where
        S: Until<B>,
    {
        if t > till {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost((t, value@)));
            self.passed();
            return ControlFlow::Break(Halt::Past);
        }
        match self.take(t, value) {
            ControlFlow::Break(stop) => ControlFlow::Break(Halt::Broke(stop)),
            ControlFlow::Continue(()) => ControlFlow::Continue(()),
        }
    }

    /// Hands the sink the edge to `t`, at most the last target, with `value`, and notes it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).ok(),
            t <= old(self).till(),
        ensures
            final(self).ok(),
            final(self).till() == old(self).till(),
            final(self).noted() == old(self).noted().push((t, value@)),
    ))]
    #[inline]
    pub(super) fn take<B>(&mut self, t: u32, value: &[u8]) -> ControlFlow<B>
    where
        S: Until<B>,
    {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_handed_push(self.log@, (t, value@), self.till@ as int);
            self.log@ = self.log@.push((t, value@));
        }
        self.sink.meet(NodeId::new(t), value)
    }

    /// Notes the edge `e`, past the last target, which the sink does not take.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(e): Ghost<(u32, Seq<u8>)>
        requires
            old(self).ok(),
            e.0 > old(self).till(),
        ensures
            final(self).ok(),
            final(self).till() == old(self).till(),
            final(self).noted() == old(self).noted().push(e),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::unused_self, reason = "the walk's note is the proof's")
    )]
    #[inline]
    pub(super) fn passed(&mut self) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_handed_push(self.log@, e, self.till@ as int);
            self.log@ = self.log@.push(e);
        }
    }
}
