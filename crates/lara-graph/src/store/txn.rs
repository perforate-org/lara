//! Scoped allocation for multi-step updates.
//!
//! An update that allocates several extents and moves data must either finish or leave the
//! allocator as it was. [`SpanTxn`] makes the two easy mistakes impossible:
//!
//! - **Leaking a new extent on failure.** Extents allocated through the transaction go back to
//!   the allocator when it is dropped without [`SpanTxn::commit`].
//!
//! An update that moves data out of an old extent releases it itself, after copying: nothing
//! after the allocations can fail, so the old extent never needs to outlive the transaction.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`), for any [`Allocator`] that keeps its specs: an allocator holds
//! a set of extents (`held`), which allocating grows by a new one and releasing shrinks by that
//! one. Proved: what the allocator holds, less the extents the transaction took, stays as it was
//! at [`SpanTxn::begin`] through every [`SpanTxn::allocate`], failed or not (`take`); the
//! rollback releases each extent the transaction took, each held and once, which leaves the
//! allocator holding just that (`give_back`). So a transaction dropped without a commit leaves
//! the allocator holding what it held at its start.
//!
//! Trusted, not proved: that the transaction's fields change only through these calls (they are
//! private, and the struct, holding a mutable borrow, is outside what Verus checks), and that each
//! request meets the allocator's precondition (`admits`), which the unverified callers pass.

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// An extent's name to its allocator: the page store's key (page, class, index).
pub(crate) type Token = (u32, u8, u16);

/// Whether `a` is well formed: what every call needs and keeps.
pub(crate) uninterp spec fn sound<A: ?Sized>(a: &A) -> bool;

/// The extents `a` has handed out and not taken back.
pub(crate) uninterp spec fn held<A: ?Sized>(a: &A) -> ISet<Token>;

/// What extent `e` is called in what its allocator holds.
pub(crate) uninterp spec fn token<E>(e: E) -> Token;

/// Whether `request` is one an allocator serves.
pub(crate) uninterp spec fn admits<R>(request: R) -> bool;

/// The names of the extents in `s`.
pub(crate) open spec fn tokens<A: Allocator + ?Sized>(s: Seq<A::Extent>) -> ISet<Token> {
    ISet::new(|t: Token| exists|i: int| 0 <= i < s.len() && #[trigger] token(s[i]) == t)
}

/// `a` is well formed and holds each extent of `s`, no two of them the same.
pub(crate) open spec fn kept<A: Allocator + ?Sized>(a: &A, s: Seq<A::Extent>) -> bool {
    &&& sound(a)
    &&& forall|i: int| 0 <= i < s.len() ==> held(a).contains(#[trigger] token(s[i]))
    &&& forall|i: int, j: int|
        0 <= i < j < s.len() ==> #[trigger] token(s[i]) != #[trigger] token(s[j])
}

/// What `a` holds besides the extents of `s`.
pub(crate) open spec fn rest<A: Allocator + ?Sized>(a: &A, s: Seq<A::Extent>) -> ISet<Token> {
    held(a).difference(tokens::<A>(s))
}

} // verus!

/// A source of extents. Releasing must not fail: it runs in `Drop`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait Allocator {
    type Request;
    type Extent: Copy;
    type Error;

    /// A new extent, held from now on; on failure, nothing changes in what is held.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(old(self)),
            admits(request),
        ensures
            sound(final(self)),
            match r {
                Ok(e) => {
                    &&& !held(old(self)).contains(token(e))
                    &&& held(final(self)) == held(old(self)).insert(token(e))
                },
                Err(_) => held(final(self)) == held(old(self)),
            },
    ))]
    fn allocate(&mut self, request: Self::Request) -> Result<Self::Extent, Self::Error>;

    /// Takes back a held extent.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(old(self)),
            held(old(self)).contains(token(extent)),
        ensures
            sound(final(self)),
            held(final(self)) == held(old(self)).remove(token(extent)),
    ))]
    fn release(&mut self, extent: Self::Extent);
}

/// An update in progress. Commit it, or every extent it allocated is released.
#[must_use = "dropping a transaction rolls back its allocations"]
pub(crate) struct SpanTxn<'a, A: Allocator> {
    allocator: &'a mut A,
    acquired: Vec<A::Extent>,
}

impl<'a, A: Allocator> SpanTxn<'a, A> {
    pub(crate) fn begin(allocator: &'a mut A) -> Self {
        Self {
            allocator,
            acquired: Vec::new(),
        }
    }

    pub(crate) fn allocate(&mut self, request: A::Request) -> Result<A::Extent, A::Error> {
        take(self.allocator, &mut self.acquired, request)
    }

    /// Keeps every allocation.
    pub(crate) fn commit(mut self) {
        self.acquired.clear();
    }
}

impl<A: Allocator> Drop for SpanTxn<'_, A> {
    fn drop(&mut self) {
        give_back(self.allocator, &mut self.acquired);
    }
}

/// Allocates through `allocator`, noting the extent in `acquired`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        kept(old(allocator), old(acquired)@),
        admits(request),
    ensures
        kept(final(allocator), final(acquired)@),
        rest(final(allocator), final(acquired)@) == rest(old(allocator), old(acquired)@),
        r matches Ok(e) ==> final(acquired)@ == old(acquired)@.push(e),
        r is Err ==> final(acquired)@ == old(acquired)@,
))]
fn take<A: Allocator>(
    allocator: &mut A,
    acquired: &mut Vec<A::Extent>,
    request: A::Request,
) -> Result<A::Extent, A::Error> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = acquired@;
    }
    let extent = allocator.allocate(request)?;
    acquired.push(extent);
    #[cfg(verus_keep_ghost)]
    proof! {
        let t = token(extent);
        assert(acquired@[s0.len() as int] == extent);
        assert forall|i: int| 0 <= i < s0.len() implies #[trigger] token(acquired@[i]) != t by {
            assert(acquired@[i] == s0[i]);
        }
        assert(tokens::<A>(acquired@) =~= tokens::<A>(s0).insert(t)) by {
            assert forall|x: Token| tokens::<A>(s0).insert(t).contains(x)
                implies tokens::<A>(acquired@).contains(x) by {
                if x == t {
                    assert(token(acquired@[s0.len() as int]) == x);
                } else {
                    let i = choose|i: int| 0 <= i < s0.len() && #[trigger] token(s0[i]) == x;
                    assert(acquired@[i] == s0[i]);
                }
            }
            assert forall|x: Token| tokens::<A>(acquired@).contains(x)
                implies tokens::<A>(s0).insert(t).contains(x) by {
                let i = choose|i: int| 0 <= i < acquired@.len() && #[trigger] token(acquired@[i]) == x;
                if i < s0.len() {
                    assert(acquired@[i] == s0[i]);
                }
            }
        }
        assert(rest(allocator, acquired@) =~= rest(old(allocator), s0));
    }
    Ok(extent)
}

/// Releases the extents of `acquired`, last first, emptying it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        kept(old(allocator), old(acquired)@),
    ensures
        sound(final(allocator)),
        final(acquired)@.len() == 0,
        held(final(allocator)) == rest(old(allocator), old(acquired)@),
))]
#[expect(
    clippy::while_let_loop,
    reason = "the proof names the list before each pop, which a `while let` condition leaves unnamed"
)]
fn give_back<A: Allocator>(allocator: &mut A, acquired: &mut Vec<A::Extent>) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            kept(allocator, acquired@),
            rest(allocator, acquired@) == rest(old(allocator), old(acquired)@),
        ensures
            acquired@.len() == 0,
        decreases acquired@.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = acquired@;
            let ghost h0 = held(allocator);
        }
        match acquired.pop() {
            Some(extent) => {
                allocator.release(extent);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let n = s0.len() - 1;
                    let t = token(extent);
                    assert(s0[n] == extent);
                    assert forall|i: int| 0 <= i < acquired@.len()
                        implies held(allocator).contains(#[trigger] token(acquired@[i])) by {
                        assert(acquired@[i] == s0[i]);
                        assert(token(s0[i]) != token(s0[n]));
                    }
                    assert forall|i: int, j: int| 0 <= i < j < acquired@.len()
                        implies #[trigger] token(acquired@[i]) != #[trigger] token(acquired@[j]) by {
                        assert(acquired@[i] == s0[i]);
                        assert(acquired@[j] == s0[j]);
                    }
                    assert(tokens::<A>(s0) =~= tokens::<A>(acquired@).insert(t)) by {
                        assert forall|x: Token| tokens::<A>(acquired@).insert(t).contains(x)
                            implies tokens::<A>(s0).contains(x) by {
                            if x == t {
                                assert(token(s0[n]) == x);
                            } else {
                                let i = choose|i: int| 0 <= i < acquired@.len() && #[trigger] token(acquired@[i]) == x;
                                assert(acquired@[i] == s0[i]);
                            }
                        }
                        assert forall|x: Token| tokens::<A>(s0).contains(x)
                            implies tokens::<A>(acquired@).insert(t).contains(x) by {
                            let i = choose|i: int| 0 <= i < s0.len() && #[trigger] token(s0[i]) == x;
                            if i < n {
                                assert(acquired@[i] == s0[i]);
                            }
                        }
                    }
                    assert forall|i: int| 0 <= i < acquired@.len()
                        implies #[trigger] token(acquired@[i]) != t by {
                        assert(acquired@[i] == s0[i]);
                    }
                    assert(!tokens::<A>(acquired@).contains(t));
                    assert(rest(allocator, acquired@) =~= h0.difference(tokens::<A>(s0)));
                }
            }
            None => break,
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(tokens::<A>(acquired@) =~= ISet::<Token>::empty());
        assert(held(allocator) =~= rest(allocator, acquired@));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bump allocator over integers that records releases.
    #[derive(Default)]
    struct Bump {
        next: u32,
        released: Vec<u32>,
    }

    #[derive(Debug, PartialEq, Eq)]
    struct Full;

    impl Allocator for Bump {
        type Request = ();
        type Extent = u32;
        type Error = Full;

        fn allocate(&mut self, (): ()) -> Result<u32, Full> {
            if self.next >= 3 {
                return Err(Full);
            }
            self.next += 1;
            Ok(self.next - 1)
        }

        fn release(&mut self, extent: u32) {
            self.released.push(extent);
        }
    }

    #[test]
    fn commit_keeps_new_extents() {
        let mut bump = Bump::default();
        let mut txn = SpanTxn::begin(&mut bump);
        assert_eq!(txn.allocate(()), Ok(0));
        txn.commit();
        assert_eq!(bump.released, []);
    }

    #[test]
    fn drop_without_commit_rolls_back_allocations() {
        let mut bump = Bump::default();
        {
            let mut txn = SpanTxn::begin(&mut bump);
            txn.allocate(()).unwrap();
            txn.allocate(()).unwrap();
        }
        assert_eq!(bump.released, [1, 0]);
    }

    #[test]
    fn failed_allocation_rolls_back_earlier_ones() {
        let mut bump = Bump {
            next: 2,
            ..Bump::default()
        };
        let result = (|| {
            let mut txn = SpanTxn::begin(&mut bump);
            txn.allocate(())?;
            txn.allocate(())?;
            txn.commit();
            Ok::<(), Full>(())
        })();
        assert_eq!(result, Err(Full));
        assert_eq!(bump.released, [2]);
    }
}
