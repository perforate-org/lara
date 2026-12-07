//! The extents a store has allocated since a mark, so that a write that fails after many
//! allocations, too many to undo one by one, can give them all back.
//!
//! # Proof
//!
//! Checked by Verus with the store (`directory`): what a journal notes (`notes`) is what each
//! call says, and the store's well-formedness includes that every extent an open journal notes is
//! one it holds, each once (`directory::noted`). Giving them back is `txn::give_back`, the
//! transactions' own rollback.

use super::Extent;
#[cfg(verus_keep_ghost)]
use super::allocator::model::key;
use alloc::boxed::Box;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// While open, the extents allocated and not released since it opened. Boxed, so that a store
/// carries one word for it: a wider field cost reads that never journal up to 1%.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Journal(Option<Box<Held>>);

/// What an open journal holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Held {
    /// In the order they were allocated. A bulk load releases few extents, mostly ones it has
    /// just allocated, so a release looks from the end.
    extents: Vec<Extent>,
}

/// How a journaled write ends.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Settle {
    /// It succeeded: its allocations stay.
    Keep,
    /// It failed: every extent it allocated and still holds goes back.
    GiveBack,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Journal {
    /// The extents an open journal notes, in order; `None` when it is closed.
    pub(super) closed spec fn notes(&self) -> Option<Seq<Extent>> {
        match self.0 {
            Some(held) => Some(held.extents@),
            None => None,
        }
    }
}

/// No two extents of `s` share a key.
pub(super) open spec fn distinct(s: Seq<Extent>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> key(#[trigger] s[i]) != key(#[trigger] s[j])
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Journal {
    /// A journal not open.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.notes() == None::<Seq<Extent>>,
    ))]
    pub(super) const fn closed() -> Self {
        Self(None)
    }

    /// Opens the journal, empty.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).notes() == Some(Seq::<Extent>::empty()),
    ))]
    pub(super) fn open(&mut self) {
        self.0 = Some(Box::new(Held {
            extents: Vec::new(),
        }));
    }

    /// Closes the journal, returning the extents it notes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            final(self).notes() == None::<Seq<Extent>>,
            r@ == match old(self).notes() {
                Some(s) => s,
                None => Seq::<Extent>::empty(),
            },
    ))]
    pub(super) fn close(&mut self) -> Vec<Extent> {
        match self.0.take() {
            Some(held) => held.extents,
            None => Vec::new(),
        }
    }

    /// Notes `extent`, just allocated, while the journal is open.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).notes() == match old(self).notes() {
                Some(s) => Some(s.push(extent)),
                None => None::<Seq<Extent>>,
            },
    ))]
    pub(super) fn allocated(&mut self, extent: Extent) {
        if let Some(held) = &mut self.0 {
            held.extents.push(extent);
        }
    }

    /// Forgets `extent`, just released, while the journal is open: what it notes after is what it
    /// noted, less the extent of `extent`'s key.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).notes() matches Some(s) ==> distinct(s),
        ensures
            match (old(self).notes(), final(self).notes()) {
                (Some(s), Some(t)) => distinct(t)
                    && (forall|i: int| 0 <= i < t.len() ==> key(#[trigger] t[i]) != key(extent)
                        && exists|j: int| 0 <= j < s.len() && s[j] == t[i]),
                (None, None) => true,
                _ => false,
            },
    ))]
    pub(super) fn released(&mut self, extent: Extent) {
        if let Some(held) = &mut self.0 {
            held.forget(extent);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Held {
    /// Forgets the extent of `extent`'s key, if it was allocated while the journal was open. Out
    /// of line: outside a bulk load, a release pays for the journal's check alone.
    #[cold]
    #[inline(never)]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            distinct(old(self).extents@),
        ensures
            distinct(final(self).extents@),
            forall|i: int| 0 <= i < final(self).extents@.len() ==> key(#[trigger] final(self).extents@[i]) != key(extent)
                && exists|j: int| 0 <= j < old(self).extents@.len() && old(self).extents@[j] == final(self).extents@[i],
    ))]
    fn forget(&mut self, extent: Extent) {
        let mut i = self.extents.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.extents@.len(),
                self.extents@ == old(self).extents@,
                distinct(self.extents@),
                forall|j: int| i <= j < self.extents@.len() ==> key(#[trigger] self.extents@[j]) != key(extent),
            decreases i,
        ))]
        while i > 0 {
            i -= 1;
            let found = match self.extents.get(i) {
                Some(&e) => same_key(e, extent),
                None => false,
            };
            if found {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s = self.extents@;
                }
                self.extents.swap_remove(i);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let t = self.extents@;
                    let n = s.len() - 1;
                    assert forall|a: int| 0 <= a < t.len() implies key(#[trigger] t[a]) != key(extent)
                        && exists|j: int| 0 <= j < s.len() && s[j] == t[a] by {
                        if a == i {
                            assert(t[a] == s[n]);
                            assert(key(s[n]) != key(s[i as int]));
                        } else {
                            assert(t[a] == s[a]);
                            assert(key(s[a]) != key(s[i as int]));
                        }
                    }
                    assert forall|a: int, b: int| 0 <= a < b < t.len() implies key(#[trigger] t[a]) != key(#[trigger] t[b]) by {
                        let x = if a == i { n } else { a };
                        let y = if b == i { n } else { b };
                        assert(t[a] == s[x]);
                        assert(t[b] == s[y]);
                    }
                }
                return;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int| 0 <= a < self.extents@.len() implies key(#[trigger] self.extents@[a]) != key(extent)
                && exists|j: int| 0 <= j < old(self).extents@.len() && old(self).extents@[j] == self.extents@[a] by {
                assert(old(self).extents@[a] == self.extents@[a]);
            }
        }
    }
}

/// Whether `a` and `b` name one extent: one page, class and index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (key(a) == key(b)),
))]
fn same_key(a: Extent, b: Extent) -> bool {
    a.page().0 == b.page().0 && a.class().id() == b.class().id() && a.index() == b.index()
}
