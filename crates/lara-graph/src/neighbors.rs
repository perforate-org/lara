//! What a read of neighbors hands back: node ids kept as the two or four little-endian bytes
//! each that the store holds them in, so that a read copies a run of them in one go and a caller
//! turns each into a [`NodeId`] only as it walks them. Those of two bytes come first; once a run
//! of four comes, all after it are kept in four.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::PartialEqSpecImpl;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

use alloc::vec::Vec;

use crate::edge::NodeId;
use crate::store::ids::{Ids, Targets};

#[cfg(verus_keep_ghost)]
verus! {

/// How many of `ts` are `n`.
pub(crate) open spec fn at_node(ts: Seq<u32>, n: int) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        at_node(ts.drop_last(), n) + if ts.last() == n { 1nat } else { 0nat }
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// The numbers that `bytes` spell: two bytes each up to byte `short`, then four each.
pub(crate) open spec fn spell(bytes: Seq<u8>, short: int) -> Seq<u32> {
    Ids::Short.all(bytes.take(short)) + Ids::Long.all(bytes.skip(short))
}

/// `bytes` hold whole numbers both up to byte `short` and after it.
spec fn whole(bytes: Seq<u8>, short: int) -> bool {
    &&& 0 <= short <= bytes.len()
    &&& short % 2 == 0
    &&& (bytes.len() - short) % 4 == 0
}

/// Numbers appended as wide as they are: `more`, in `ids` each, to `bytes`, whose numbers of two
/// bytes end at `short.0`, and at `short.1` after.
proof fn lemma_appended(bytes: Seq<u8>, short: (int, int), more: Seq<u8>, ids: Ids)
    requires
        whole(bytes, short.0),
        more.len() == ids.off(ids.all(more).len() as int),
        ids is Short ==> short.0 == bytes.len(),
        short.1 == if ids is Short { (bytes.len() + more.len()) as int } else { short.0 },
    ensures
        whole(bytes + more, short.1),
        spell(bytes + more, short.1) == spell(bytes, short.0) + ids.all(more),
{
    let after = bytes + more;
    let none = Ids::Long.all(Seq::<u8>::empty());
    assert(none =~= Seq::<u32>::empty());
    if ids is Short {
        Ids::Short.lemma_joined(bytes, bytes.len() as int / 2, more);
        assert(after.take(short.1) =~= after);
        assert(after.skip(short.1) =~= Seq::<u8>::empty());
        assert(bytes.take(short.0) =~= bytes);
        assert(bytes.skip(short.0) =~= Seq::<u8>::empty());
    } else {
        let long = bytes.skip(short.0);
        Ids::Long.lemma_joined(long, long.len() as int / 4, more);
        assert(after.take(short.0) =~= bytes.take(short.0));
        assert(after.skip(short.0) =~= long + more);
    }
    assert(spell(after, short.1) =~= spell(bytes, short.0) + ids.all(more));
}

} // verus!

/// Node ids, in the order a read found them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct Neighbors {
    /// The nodes' bytes, least significant first: two for each of the first nodes, then four for
    /// each of the rest.
    bytes: Vec<u8>,
    /// How many of the bytes are of the nodes kept in two.
    short: usize,
}

/// Walks [`Neighbors`] in order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct Iter<'a> {
    /// The bytes of the nodes not yet walked that are kept in two each.
    short: &'a [u8],
    /// The bytes of the nodes after those, kept in four each.
    long: &'a [u8],
}

#[cfg(verus_keep_ghost)]
verus! {

impl View for Neighbors {
    type V = Seq<u32>;

    /// The nodes' numbers.
    closed spec fn view(&self) -> Seq<u32> {
        spell(self.bytes@, self.short as int)
    }
}

impl Neighbors {
    /// The bytes hold whole nodes.
    #[verifier::type_invariant]
    closed spec fn whole(self) -> bool {
        whole(self.bytes@, self.short as int)
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Neighbors {
    /// No nodes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == Seq::<u32>::empty(),
    ))]
    #[must_use]
    pub const fn new() -> Self {
        let r = Self {
            bytes: Vec::new(),
            short: 0,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r@ =~= Seq::<u32>::empty());
        }
        r
    }

    /// How many nodes there are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self@.len(),
    ))]
    #[must_use]
    pub fn len(&self) -> usize {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(self);
        }
        self.short / 2 + (self.bytes.len() - self.short) / 4
    }

    /// Whether there are no nodes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self@.len() == 0),
    ))]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(self);
        }
        self.bytes.is_empty()
    }

    /// The node at `index`, if there are more than `index`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(n) ==> n.number() == self@[index as int],
            r is Some <==> index < self@.len(),
    ))]
    #[must_use]
    pub fn get(&self, index: usize) -> Option<NodeId> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(self);
        }
        let _len = self.bytes.len();
        let first = self.short / 2;
        #[cfg(verus_keep_ghost)]
        proof! {
            Ids::Short.lemma_part(self.bytes@, 0, first as int);
            assert(self.bytes@.subrange(0, self.short as int) =~= self.bytes@.take(self.short as int));
        }
        if index < first {
            return Some(NodeId::new(Ids::Short.key(&self.bytes, index)));
        }
        if index < self.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                let (at, k) = (self.short as int, index - first);
                assert(crate::store::le::window(self.bytes@, at + 4 * k, 4)
                    =~= self.bytes@.skip(at).subrange(4 * k, 4 * k + 4));
            }
            Some(NodeId::new(
                Ids::Long.at(&self.bytes, self.short + (index - first) * 4),
            ))
        } else {
            None
        }
    }

    /// The nodes, in order.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.remaining().map_values(|n: NodeId| n.number()) == self@,
    ))]
    #[must_use]
    pub fn iter(&self) -> Iter<'_> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(self);
        }
        let (short, long) = self.bytes.as_slice().split_at(self.short);
        let r = Iter { short, long };
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use NodeId::lemma_number;
            assert(r.remaining().map_values(|n: NodeId| n.number()) =~= self@);
        }
        r
    }

    /// How many of the nodes are node `node`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == at_node(self@, node as int),
            r <= self@.len(),
    ))]
    pub(crate) fn count_of(&self, node: u64) -> u64 {
        let mut count: u64 = 0;
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= self@.len(),
            count == at_node(self@.take(k as int), node as int),
            count <= k,
        decreases self@.len() - k,
        ))]
        while k < self.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self@.take(k as int + 1).drop_last() =~= self@.take(k as int));
            }
            match self.get(k) {
                Some(m) if u64::from(m.id()) == node => count += 1,
                _ => {}
            }
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self@.take(self@.len() as int) =~= self@);
        }
        count
    }

    /// Drops every node.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self)@ == Seq::<u32>::empty(),
    ))]
    pub(crate) fn clear(&mut self) {
        let (mut bytes, _) = self.take();
        bytes.clear();
        *self = Self { bytes, short: 0 };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self@ =~= Seq::<u32>::empty());
        }
    }

    /// Makes room for `more` nodes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self)@ == old(self)@,
    ))]
    pub(crate) fn reserve(&mut self, more: usize) {
        let (mut bytes, short) = self.take();
        bytes.reserve(more.saturating_mul(4));
        *self = Self { bytes, short };
    }

    /// Appends `targets`, as wide as they are, but in four bytes each once some are.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            targets.whole(),
        ensures
            final(self)@ == old(self)@ + targets@,
    ))]
    #[inline]
    pub(crate) fn append(&mut self, targets: Targets<'_>) {
        let (words, ids) = targets.parts();
        let (mut bytes, mut short) = self.take();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = bytes@;
        }
        if matches!(ids, Ids::Short) && short < bytes.len() {
            lengthen(&mut bytes, targets);
            #[cfg(verus_keep_ghost)]
            proof! {
                let more = bytes@.skip(before.len() as int);
                assert(bytes@ =~= before + more);
                lemma_appended(before, (short as int, short as int), more, Ids::Long);
            }
        } else {
            bytes.extend_from_slice(words);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(bytes@ =~= before + words@);
            }
            if matches!(ids, Ids::Short) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_appended(before, (short as int, bytes@.len() as int), words@, ids);
                }
                short = bytes.len();
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_appended(before, (short as int, short as int), words@, ids);
                }
            }
        }
        *self = Self { bytes, short };
    }

    /// Takes the bytes out, leaving no nodes: the type's rule on its bytes holds only of the
    /// whole, so edits go through an owned copy.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            spell(r.0@, r.1 as int) == old(self)@,
            whole(r.0@, r.1 as int),
    ))]
    fn take(&mut self) -> (Vec<u8>, usize) {
        let mut taken = Self::new();
        core::mem::swap(self, &mut taken);
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&taken);
        }
        (taken.bytes, taken.short)
    }
}

/// Appends `targets` to `long`, in four bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        targets.whole(),
    ensures
        final(long)@.len() == old(long)@.len() + 4 * targets@.len(),
        final(long)@.take(old(long)@.len() as int) == old(long)@,
        Ids::Long.all(final(long)@.skip(old(long)@.len() as int)) == targets@,
))]
fn lengthen(long: &mut Vec<u8>, targets: Targets<'_>) {
    let mut room = [0_u8; 256];
    let mut rest = targets;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = long@;
        let ghost mut put: Seq<u8> = Seq::empty();
        assert(long@ =~= before + put);
        assert(Ids::Long.all(put) + rest@ =~= targets@);
    }
    // Bound: slice: the targets left get fewer.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rest.whole(),
            long@ == before + put,
            put.len() == 4 * Ids::Long.all(put).len(),
            Ids::Long.all(put) + rest@ == targets@,
        ensures
            long@ == before + put,
            put.len() == 4 * Ids::Long.all(put).len(),
            Ids::Long.all(put) == targets@,
        decreases rest@.len(),
    ))]
    loop {
        let left = rest.len();
        if left == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(Ids::Long.all(put) =~= targets@);
            }
            break;
        }
        let n = if left < 64 { left } else { 64 };
        let Some(out) = room.get_mut(..n * 4) else {
            break;
        };
        let part = rest.part(0, n);
        part.spell_long(out);
        long.extend_from_slice(out);
        #[cfg(verus_keep_ghost)]
        proof! {
            Ids::Long.lemma_joined(put, put.len() as int / 4, out@);
            assert(long@ =~= before + (put + out@));
            let next = rest@.subrange(n as int, left as int);
            assert(Ids::Long.all(put + out@) + next =~= Ids::Long.all(put) + rest@);
            put = put + out@;
        }
        rest = rest.part(n, left - n);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(long@.take(before.len() as int) =~= before);
        assert(long@.skip(before.len() as int) =~= put);
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Reads are the same when they found the same nodes, whichever bytes keep them.
impl PartialEqSpecImpl for Neighbors {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Self) -> bool {
        self@ == other@
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PartialEq for Neighbors {
    fn eq(&self, other: &Self) -> bool {
        let len = self.len();
        if len != other.len() {
            return false;
        }
        let mut k = 0;
        // Bound: slice: `k` rises to the length of what was read.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= len,
                len == self@.len(),
                len == other@.len(),
                self@.take(k as int) == other@.take(k as int),
            decreases len - k,
        ))]
        while k < len {
            match (self.get(k), other.get(k)) {
                (Some(a), Some(b)) if a.id() == b.id() => {}
                _ => return false,
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self@.take(k as int + 1) =~= self@.take(k as int).push(self@[k as int]));
                assert(other@.take(k as int + 1) =~= other@.take(k as int).push(other@[k as int]));
            }
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self@.take(len as int) =~= self@);
            assert(other@.take(len as int) =~= other@);
        }
        true
    }
}

impl Eq for Neighbors {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Clone for Neighbors {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == self@,
    ))]
    fn clone(&self) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(self);
        }
        let bytes = self.bytes.clone();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= self.bytes@);
        }
        Self {
            bytes,
            short: self.short,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Neighbors {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == Seq::<u32>::empty(),
    ))]
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<'a> Iter<'a> {
    /// The bytes left hold whole nodes.
    #[verifier::type_invariant]
    closed spec fn whole(self) -> bool {
        self.short@.len() % 2 == 0 && self.long@.len() % 4 == 0
    }

    /// The numbers of the nodes not yet walked.
    pub(crate) closed spec fn left(self) -> Seq<u32> {
        Ids::Short.all(self.short@) + Ids::Long.all(self.long@)
    }

    /// The nodes not yet walked.
    pub closed spec fn ahead(self) -> Seq<NodeId> {
        self.left().map_values(|n: u32| NodeId::numbered(n))
    }
}


} // verus!

#[cfg(verus_keep_ghost)]
walks_ahead!(Iter<'a>, 'a);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Iterator for Iter<'_> {
    type Item = NodeId;

    #[inline]
    fn next(&mut self) -> Option<NodeId> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&*self);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.ahead();
        }
        let (short, long) = (
            Targets::new(self.short, Ids::Short),
            Targets::new(self.long, Ids::Long),
        );
        let number = if let Some((number, rest)) = short.split_first() {
            self.short = rest.parts().0;
            number
        } else if let Some((number, rest)) = long.split_first() {
            self.long = rest.parts().0;
            number
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.ahead().len() == 0);
            }
            return None;
        };
        let n = NodeId::new(number);
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_number(number);
            NodeId::lemma_numbered(n, NodeId::numbered(number));
            assert(was.len() > 0);
            assert(was[0] == NodeId::numbered(number));
            assert(self.ahead() =~= was.drop_first());
        }
        Some(n)
    }

    #[cfg(not(verus_keep_ghost))]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.left_count();
        (left, Some(left))
    }

    /// Passes over `n` nodes at once, so that `skip` reaches a run of a list without walking to it.
    #[cfg(not(verus_keep_ghost))]
    #[inline]
    fn nth(&mut self, n: usize) -> Option<NodeId> {
        self.pass(n);
        self.next()
    }

    #[cfg(not(verus_keep_ghost))]
    #[inline]
    fn fold<B, F: FnMut(B, NodeId) -> B>(self, init: B, mut f: F) -> B {
        let first = Targets::new(self.short, Ids::Short)
            .fold(init, |acc, number| f(acc, NodeId::new(number)));
        Targets::new(self.long, Ids::Long).fold(first, |acc, number| f(acc, NodeId::new(number)))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Iter<'_> {
    /// How many nodes are left to walk: what `size_hint` says, exactly.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.ahead().len(),
    ))]
    #[cfg_attr(
        verus_keep_ghost,
        expect(dead_code, reason = "`size_hint` calls it, outside the proofs")
    )]
    fn left_count(&self) -> usize {
        self.short.len() / 2 + self.long.len() / 4
    }

    /// Passes over `n` nodes, or all there are left.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).ahead() == old(self).ahead().skip(
                if n < old(self).ahead().len() { n as int } else { old(self).ahead().len() as int },
            ),
    ))]
    #[cfg_attr(
        verus_keep_ghost,
        expect(dead_code, reason = "`nth` calls it, outside the proofs")
    )]
    #[inline]
    fn pass(&mut self, n: usize) {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&*self);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.ahead();
        }
        let (short, long) = (
            Targets::new(self.short, Ids::Short),
            Targets::new(self.long, Ids::Long),
        );
        let (first, second) = (short.len(), long.len());
        let a = if n < first { n } else { first };
        let b = if n - a < second { n - a } else { second };
        let (narrow, wide) = (short.part(a, first - a), long.part(b, second - b));
        self.short = narrow.parts().0;
        self.long = wide.parts().0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.ahead() =~= was.skip(a + b));
        }
    }
}

/// The size of a walk of [`Neighbors`]: the nodes left, exactly.
#[cfg(not(verus_keep_ghost))]
impl ExactSizeIterator for Iter<'_> {}

#[cfg(not(verus_keep_ghost))]
impl core::iter::FusedIterator for Iter<'_> {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> IntoIterator for &'a Neighbors {
    type Item = NodeId;
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

/// Walks [`Neighbors`] in order, owning them: what `for n in g.neighbors(..)` walks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct IntoIter {
    /// The nodes.
    of: Neighbors,
    /// How many have been walked.
    walked: usize,
}

#[cfg(verus_keep_ghost)]
verus! {

impl IntoIter {
    /// No more nodes walked than there are.
    #[verifier::type_invariant]
    closed spec fn within(self) -> bool {
        self.walked <= self.of@.len()
    }

    /// The nodes not yet walked.
    pub closed spec fn ahead(self) -> Seq<NodeId> {
        self.of@.subrange(self.walked as int, self.of@.len() as int).map_values(|n: u32| NodeId::numbered(n))
    }
}


} // verus!

#[cfg(verus_keep_ghost)]
walks_ahead!(IntoIter);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Iterator for IntoIter {
    type Item = NodeId;

    fn next(&mut self) -> Option<NodeId> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            use_type_invariant(&*self);
            let ghost was = self.ahead();
        }
        let next = self.of.get(self.walked);
        if let Some(_n) = next {
            if self.walked < self.of.len() {
                self.walked += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                NodeId::lemma_number(_n.number());
                NodeId::lemma_numbered(_n, NodeId::numbered(_n.number()));
                assert(was.len() > 0);
                assert(self.ahead() =~= was.drop_first());
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(was.len() == 0);
            }
        }
        next
    }

    #[cfg(not(verus_keep_ghost))]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.left_count();
        (left, Some(left))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl IntoIter {
    /// How many nodes are left to walk: what `size_hint` says, exactly.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.ahead().len(),
    ))]
    #[cfg_attr(
        verus_keep_ghost,
        expect(dead_code, reason = "`size_hint` calls it, outside the proofs")
    )]
    fn left_count(&self) -> usize {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(self);
        }
        self.of.len().saturating_sub(self.walked)
    }
}

#[cfg(not(verus_keep_ghost))]
impl ExactSizeIterator for IntoIter {}

#[cfg(not(verus_keep_ghost))]
impl core::iter::FusedIterator for IntoIter {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl IntoIterator for Neighbors {
    type Item = NodeId;
    type IntoIter = IntoIter;

    fn into_iter(self) -> IntoIter {
        IntoIter {
            of: self,
            walked: 0,
        }
    }
}
