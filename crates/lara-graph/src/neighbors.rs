//! What a read of neighbors hands back: node ids kept as the four little-endian bytes each that
//! the store holds them in, so that a read copies a run of them in one go and a caller turns
//! each into a [`NodeId`] only as it walks them.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

use alloc::vec::Vec;

use crate::edge::NodeId;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::u32_of;

/// Specifies a walk over neighbours by its `ahead()`: it yields exactly those
/// nodes, in order, then stops.
#[cfg(verus_keep_ghost)]
macro_rules! walks_ahead {
    ($walk:ty $(, $lt:lifetime)?) => {
        verus! {
            impl$(<$lt>)? vstd::std_specs::iter::IteratorSpecImpl for $walk {
                open spec fn obeys_prophetic_iter_laws(&self) -> bool {
                    true
                }

                /// The nodes not yet walked.
                open spec fn remaining(&self) -> Seq<NodeId> {
                    self.ahead()
                }

                open spec fn will_return_none(&self) -> bool {
                    true
                }

                /// The nodes not yet walked.
                open spec fn decrease(&self) -> Option<nat> {
                    Some(self.ahead().len())
                }

                open spec fn peek(&self, index: int) -> Option<NodeId> {
                    None
                }
            }
        }
    };
}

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

/// The numbers that `bytes` spell, four bytes each, least significant first.
pub(crate) open spec fn words(bytes: Seq<u8>) -> Seq<u32> {
    Seq::new(bytes.len() / 4, |k: int| u32_of(bytes.subrange(4 * k, 4 * k + 4)))
}

/// The numbers that two runs of whole words spell, one after the other, are the first run's and
/// then the second's.
pub(crate) proof fn lemma_words_concat(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() % 4 == 0,
        b.len() % 4 == 0,
    ensures
        words(a + b) == words(a) + words(b),
{
    let whole = words(a + b);
    let parts = words(a) + words(b);
    assert(whole.len() == parts.len());
    assert forall|k: int| 0 <= k < whole.len() implies whole[k] == parts[k] by {
        if k < a.len() / 4 {
            assert((a + b).subrange(4 * k, 4 * k + 4) =~= a.subrange(4 * k, 4 * k + 4));
        } else {
            let j = k - a.len() / 4;
            assert((a + b).subrange(4 * k, 4 * k + 4) =~= b.subrange(4 * j, 4 * j + 4));
        }
    }
    assert(whole =~= parts);
}

} // verus!

/// Node ids, in the order a read found them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct Neighbors {
    /// Four bytes for each node, least significant first.
    bytes: Vec<u8>,
}

/// Walks [`Neighbors`] in order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct Iter<'a> {
    /// The bytes of the nodes not yet walked.
    rest: &'a [u8],
}

#[cfg(verus_keep_ghost)]
verus! {

impl View for Neighbors {
    type V = Seq<u32>;

    /// The nodes' numbers.
    closed spec fn view(&self) -> Seq<u32> {
        words(self.bytes@)
    }
}

impl Neighbors {
    /// The bytes hold whole nodes.
    #[verifier::type_invariant]
    closed spec fn whole(self) -> bool {
        self.bytes@.len() % 4 == 0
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
        let r = Self { bytes: Vec::new() };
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
        self.bytes.len() / 4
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
        if index < self.bytes.len() / 4 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(le::window(self.bytes@, 4 * index as int, 4)
                    =~= self.bytes@.subrange(4 * index as int, 4 * index as int + 4));
            }
            Some(NodeId::new(le::u32_at(&self.bytes, index * 4)))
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
        let r = Iter {
            rest: self.bytes.as_slice(),
        };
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
        let mut bytes = self.take();
        bytes.clear();
        *self = Self { bytes };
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
        let mut bytes = self.take();
        bytes.reserve(more.saturating_mul(4));
        *self = Self { bytes };
    }

    /// Appends the nodes that `words` spell, four bytes each.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            words@.len() % 4 == 0,
        ensures
            final(self)@ == old(self)@ + self::words(words@),
    ))]
    pub(crate) fn append(&mut self, words: &[u8]) {
        let mut bytes = self.take();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = bytes@;
        }
        bytes.extend_from_slice(words);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= before + words@);
            lemma_words_concat(before, words@);
        }
        *self = Self { bytes };
    }

    /// Takes the bytes out, leaving no nodes: the type's rule on its bytes holds only of the
    /// whole, so edits go through an owned copy.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            words(r@) == old(self)@,
            r@.len() % 4 == 0,
    ))]
    fn take(&mut self) -> Vec<u8> {
        let mut taken = Self::new();
        core::mem::swap(self, &mut taken);
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&taken);
        }
        taken.bytes
    }
}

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
        Self { bytes }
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
        self.rest@.len() % 4 == 0
    }

    /// The numbers of the nodes not yet walked.
    pub(crate) closed spec fn left(self) -> Seq<u32> {
        words(self.rest@)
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
        match self.rest.split_at_checked(4) {
            Some((word, tail)) => {
                let number = le::u32_at(word, 0);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost whole = self.rest@;
                    assert(whole =~= whole.subrange(0, 4) + tail@);
                    lemma_words_concat(whole.subrange(0, 4), tail@);
                    assert(le::window(whole.subrange(0, 4), 0, 4) =~= whole.subrange(0, 4));
                    assert(words(whole.subrange(0, 4)) =~= seq![number]);
                    let ghost was = self.ahead();
                    assert(was.len() > 0);
                    assert(was[0] == NodeId::numbered(number));
                }
                self.rest = tail;
                let n = NodeId::new(number);
                #[cfg(verus_keep_ghost)]
                proof! {
                    NodeId::lemma_number(number);
                    NodeId::lemma_numbered(n, NodeId::numbered(number));
                    assert(self.ahead() =~= was.drop_first());
                }
                Some(n)
            }
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(self.ahead().len() == 0);
                }
                None
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.left_count();
        (left, Some(left))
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
        self.rest.len() / 4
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
