//! What a search in a bucket asks for, and where in the bucket an edge is.
//!
//! Many of the parallel edges between two nodes go in one walk over them: each edge met is looked
//! up in a [`Bag`] of the values to remove, rather than each value sought among the edges. The
//! values are chained by a hash of theirs, so that a look-up reads the few of one chain, unless
//! values were chosen to share it.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`Bag::holds`] and [`Bag::take`] say and change what
//! `Bag::rest` is, the multiset of the values yet to be taken.

use crate::store::ids::Ids;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u64_of, window};
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Which edges a search finds: any to the target, or only one carrying a value too.
///
/// An edge's two halves are found apart, at each end; with parallel edges of differing values,
/// the second half is looked up by the value the first carries, so that both are of one edge.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Want<'a> {
    /// Any edge to the target.
    Target,
    /// An edge to the target carrying this value: a reference to the slice, so that a search is a
    /// tag and one pointer, which calls pass in registers.
    Edge(&'a &'a [u8]),
    /// An edge to the target carrying a value of these.
    Among(&'a Bag<'a>),
}

#[cfg(verus_keep_ghost)]
verus! {

impl Want<'_> {
    /// Edge `e` is one the search for `target` finds.
    pub(crate) open spec fn admits(self, e: (u32, Seq<u8>), target: u32) -> bool {
        &&& e.0 == target
        &&& self.accepts(e.1)
    }

    /// An edge to the target carrying `value` is one the search finds.
    pub(crate) open spec fn accepts(self, value: Seq<u8>) -> bool {
        match self {
            Want::Target => true,
            Want::Edge(v) => value == v@,
            Want::Among(bag) => bag.rest().count(value) > 0,
        }
    }

    /// How many bytes a value sought has.
    pub(crate) open spec fn width_of(self) -> int {
        match self {
            Want::Target => 0,
            Want::Edge(v) => v@.len() as int,
            Want::Among(bag) => bag.width_of(),
        }
    }

    /// The values sought, if any, are `width` bytes.
    pub(crate) open spec fn wide(self, width: int) -> bool {
        &&& !(self is Target) ==> self.width_of() == width
        &&& self matches Want::Among(bag) ==> bag.wf()
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Want<'a> {
    /// How many bytes a value it admits has; 0 when it asks for none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.width_of(),
    ))]
    #[inline]
    pub(crate) const fn width(self) -> usize {
        match self {
            Want::Target => 0,
            Want::Edge(v) => v.len(),
            Want::Among(bag) => bag.width(),
        }
    }

    /// Whether an edge to the target carrying `value` is one it admits.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self matches Want::Among(bag) ==> bag.wf(),
        ensures
            r == self.accepts(value@),
    ))]
    #[inline]
    pub(super) fn takes(self, value: &[u8]) -> bool {
        match self {
            Want::Target => true,
            Want::Edge(v) => le::same(value, v),
            Want::Among(bag) => bag.holds(value),
        }
    }

    /// The search for an edge carrying `value`. Without a value any edge to the target is the
    /// one, and a search for the target alone finds the last, which moves the fewest when removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (if value@.len() == 0 { Want::Target } else { Want::Edge(value) }),
    ))]
    pub(crate) fn carrying(value: &'a &'a [u8]) -> Self {
        if value.is_empty() {
            Want::Target
        } else {
            Want::Edge(value)
        }
    }
}

/// Where an edge was removed from a bucket, for the bucket to check whether it shrinks there.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(crate) enum Removed {
    /// At this spot, whose leaf a hub still lists.
    At(Spot),
    /// An edge to this target.
    To(u32),
}

/// Where one edge of a bucket is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(crate) enum Spot {
    /// At this index of an inline or array bucket.
    Index(u32),
    /// In a hub's leaf.
    Leaf {
        /// The directory listing the leaf.
        directory: u64,
        /// The leaf's entry in it.
        entry: u32,
        /// The leaf page's offset.
        leaf: u64,
        /// How wide the leaf's targets are.
        ids: Ids,
        /// The edge's index in the leaf.
        index: u32,
    },
}

#[cfg(verus_keep_ghost)]
verus! {

impl Spot {
    /// The spot one edge earlier in the same run, if there is one.
    pub(crate) open spec fn earlier_of(self) -> Option<Spot> {
        match self {
            Spot::Index(i) => if i > 0 { Some(Spot::Index((i - 1) as u32)) } else { None },
            Spot::Leaf { directory, entry, leaf, ids, index } => if index > 0 {
                Some(Spot::Leaf { directory, entry, leaf, ids, index: (index - 1) as u32 })
            } else {
                None
            },
        }
    }

    /// The edge's index in its run.
    pub(crate) open spec fn at(self) -> int {
        match self {
            Spot::Index(i) => i as int,
            Spot::Leaf { index, .. } => index as int,
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Spot {
    /// The index in an inline or array bucket, if the spot is in one.
    #[inline]
    pub(crate) const fn index(self) -> Option<u32> {
        match self {
            Self::Index(i) => Some(i),
            Self::Leaf { .. } => None,
        }
    }

    /// The spot one edge earlier in the same run, if there is one: after the edge at a spot is
    /// removed, the one before it is still where it was.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.earlier_of(),
    ))]
    #[inline]
    pub(crate) const fn earlier(self) -> Option<Self> {
        match self {
            Self::Index(i) => match i.checked_sub(1) {
                Some(i) => Some(Self::Index(i)),
                None => None,
            },
            Self::Leaf {
                directory,
                entry,
                leaf,
                ids,
                index,
            } => match index.checked_sub(1) {
                Some(index) => Some(Self::Leaf {
                    directory,
                    entry,
                    leaf,
                    ids,
                    index,
                }),
                None => None,
            },
        }
    }
}

/// No value: the end of a chain.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const END: usize = usize::MAX;

/// Values yet to be taken, the same one as often as it was given.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Bag<'a> {
    /// The values given.
    values: &'a [&'a [u8]],
    /// The first value of each chain: where it is among those given.
    firsts: Vec<usize>,
    /// The value after each in its chain.
    nexts: Vec<usize>,
    /// How many bytes each has.
    width: usize,
    /// How many are yet to be taken.
    left: usize,
    /// The values of each chain, in its order.
    #[cfg(verus_keep_ghost)]
    chains: Ghost<Seq<Seq<int>>>,
    /// The values yet to be taken.
    #[cfg(verus_keep_ghost)]
    rest: Ghost<Multiset<Seq<u8>>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The values given, as often as each is.
pub open spec fn values_in(values: Seq<&[u8]>) -> Multiset<Seq<u8>> {
    values.map_values(|v: &[u8]| v@).to_multiset()
}

/// The hash `h` once `word` is taken into it.
spec fn step_spec(h: u64, word: u64) -> u64 {
    let x = vstd::wrapping::u64_specs::wrapping_mul(h ^ word, MIX);
    x ^ (x >> 32)
}

/// The hash `h` once the bytes of `value` from `at` on are taken into it.
spec fn hash_from(value: Seq<u8>, at: int, h: u64) -> u64
    decreases value.len() - at,
{
    if at + 8 <= value.len() {
        hash_from(value, at + 8, step_spec(h, u64_of(window(value, at, 8))))
    } else if at < value.len() {
        hash_from(value, at + 1, step_spec(h, value[at] as u64))
    } else {
        h
    }
}

/// Which of `chains` chains `value` is in.
spec fn chain_spec(value: Seq<u8>, chains: usize) -> usize {
    hash_from(value, 0, SEED) as usize & (chains - 1) as usize
}

/// What the values at `chain` among `values` are, in order.
spec fn named(values: Seq<&[u8]>, chain: Seq<int>) -> Seq<Seq<u8>> {
    chain.map_values(|i: int| values[i]@)
}

/// Chain `c`, which begins at `first` and goes on as `nexts` says, is `chain`: the values from the
/// last given to the first, each with the hash of the chain.
spec fn linked(values: Seq<&[u8]>, nexts: Seq<usize>, first: usize, chain: Seq<int>, c: int, chains: usize) -> bool {
    &&& first as int == at_or_end(chain, 0)
    &&& forall|k: int| 0 <= k < chain.len() ==> {
        &&& 0 <= #[trigger] chain[k] < nexts.len()
        &&& chain_spec(values[chain[k]]@, chains) == c
        &&& nexts[chain[k]] as int == at_or_end(chain, k + 1)
    }
    &&& forall|j: int, k: int| 0 <= j < k < chain.len() ==> chain[j] > chain[k]
}

/// What `chain` has at `k`, or the end.
#[verifier::opaque]
spec fn at_or_end(chain: Seq<int>, k: int) -> int {
    if k < chain.len() { chain[k] } else { END as int }
}

/// The chains of `values` are `chains`, and together hold `rest`.
spec fn chained(values: Seq<&[u8]>, nexts: Seq<usize>, firsts: Seq<usize>, chains: Seq<Seq<int>>, rest: Multiset<Seq<u8>>) -> bool {
    &&& 0 < firsts.len() <= usize::MAX
    &&& chains.len() == firsts.len()
    &&& nexts.len() <= values.len() <= usize::MAX
    &&& forall|c: int| 0 <= c < chains.len() ==> linked(values, nexts, firsts[c], #[trigger] chains[c], c, firsts.len() as usize)
    &&& forall|v: Seq<u8>| #[trigger] rest.count(v)
        == named(values, chains[chain_spec(v, firsts.len() as usize) as int]).to_multiset().count(v)
}

/// A chain is one of the `chains` there are.
proof fn lemma_chain(value: Seq<u8>, chains: usize)
    requires
        chains > 0,
    ensures
        chain_spec(value, chains) < chains,
{
    let (h, m) = (hash_from(value, 0, SEED) as usize, (chains - 1) as usize);
    assert(h & m <= m) by (bit_vector);
}

/// Chain `c` with value `i`, later than any in it, put first.
proof fn lemma_linked_first(values: Seq<&[u8]>, nexts: Seq<usize>, first: usize, chain: Seq<int>, c: int, n: usize)
    requires
        linked(values, nexts, first, chain, c, n),
        nexts.len() < END,
        chain_spec(values[nexts.len() as int]@, n) == c,
    ensures
        linked(values, nexts.push(first), nexts.len() as usize, chain.insert(0, nexts.len() as int), c, n),
{
    let (after, longer) = (nexts.push(first), chain.insert(0, nexts.len() as int));
    assert(at_or_end(longer, 0) == nexts.len()) by {
        reveal(at_or_end);
    }
    assert forall|k: int| 0 <= k < longer.len() implies {
        &&& 0 <= #[trigger] longer[k] < after.len()
        &&& chain_spec(values[longer[k]]@, n) == c
        &&& after[longer[k]] as int == at_or_end(longer, k + 1)
    } by {
        assert(at_or_end(longer, k + 1) == at_or_end(chain, k)) by {
            reveal(at_or_end);
        }
        if k > 0 {
            assert(longer[k] == chain[k - 1]);
        }
    }
    assert forall|j: int, k: int| 0 <= j < k < longer.len() implies longer[j] > longer[k] by {
        assert(longer[k] == chain[k - 1]);
        if j > 0 {
            assert(longer[j] == chain[j - 1]);
        }
    }
}

/// A chain none of whose values had what follows it changed stays as it was.
proof fn lemma_linked_kept(values: Seq<&[u8]>, nexts: Seq<usize>, after: Seq<usize>, first: usize, chain: Seq<int>, c: int, n: usize)
    requires
        linked(values, nexts, first, chain, c, n),
        nexts.len() <= after.len(),
        forall|k: int| 0 <= k < chain.len() ==> after[#[trigger] chain[k]] == nexts[chain[k]],
    ensures
        linked(values, after, first, chain, c, n),
{
}

/// Chain `c` without the value at `k`: what led to it leads to what follows it.
proof fn lemma_linked_cut(values: Seq<&[u8]>, before: (Seq<usize>, usize), after: (Seq<usize>, usize), chain: Seq<int>, k: int, c: int, n: usize)
    requires
        linked(values, before.0, before.1, chain, c, n),
        0 <= k < chain.len(),
        k == 0 ==> after == (before.0, before.0[chain[k]]),
        k > 0 ==> after == (before.0.update(chain[k - 1], before.0[chain[k]]), before.1),
    ensures
        linked(values, after.0, after.1, chain.remove(k), c, n),
{
    let shorter = chain.remove(k);
    assert(chain[k] == chain[k]);
    assert(after.1 as int == at_or_end(shorter, 0)) by {
        reveal(at_or_end);
    }
    assert forall|j: int| 0 <= j < shorter.len() implies {
        &&& 0 <= #[trigger] shorter[j] < after.0.len()
        &&& chain_spec(values[shorter[j]]@, n) == c
        &&& after.0[shorter[j]] as int == at_or_end(shorter, j + 1)
    } by {
        let was = if j < k { j } else { j + 1 };
        assert(shorter[j] == chain[was]);
        assert(at_or_end(shorter, j + 1) == at_or_end(chain, if j + 1 < k { j + 1 } else { j + 2 })) by {
            reveal(at_or_end);
        }
        if k > 0 && was != k - 1 {
            assert(chain[was] != chain[k - 1]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < shorter.len() implies shorter[i] > shorter[j] by {
        assert(shorter[i] == chain[if i < k { i } else { i + 1 }]);
        assert(shorter[j] == chain[if j < k { j } else { j + 1 }]);
    }
}

/// One more value, put before the first of its chain.
proof fn lemma_pushed(values: Seq<&[u8]>, nexts: Seq<usize>, firsts: Seq<usize>, chains: Seq<Seq<int>>, rest: Multiset<Seq<u8>>)
    requires
        chained(values, nexts, firsts, chains, rest),
        nexts.len() < values.len(),
    ensures
        ({
            let i = nexts.len() as int;
            let c = chain_spec(values[i]@, firsts.len() as usize) as int;
            chained(values, nexts.push(firsts[c]), firsts.update(c, i as usize), chains.update(c, chains[c].insert(0, i)), rest.insert(values[i]@))
        }),
{
    let i = nexts.len() as int;
    let n = firsts.len() as usize;
    let c = chain_spec(values[i]@, n) as int;
    lemma_chain(values[i]@, n);
    let after = nexts.push(firsts[c]);
    let grown = chains.update(c, chains[c].insert(0, i));
    assert forall|d: int| 0 <= d < grown.len() implies linked(values, after, firsts.update(c, i as usize)[d], #[trigger] grown[d], d, n) by {
        assert(linked(values, nexts, firsts[d], chains[d], d, n));
        if d == c {
            lemma_linked_first(values, nexts, firsts[c], chains[c], c, n);
        } else {
            lemma_linked_kept(values, nexts, after, firsts[d], chains[d], d, n);
        }
    }
    let (names, more) = (named(values, chains[c]), rest.insert(values[i]@));
    assert(named(values, grown[c]) =~= names.insert(0, values[i]@));
    vstd::seq_lib::to_multiset_insert(names, 0, values[i]@);
    assert forall|v: Seq<u8>| #[trigger] more.count(v)
        == named(values, grown[chain_spec(v, n) as int]).to_multiset().count(v) by {
        broadcast use vstd::multiset::group_multiset_axioms;
        lemma_chain(v, n);
        assert(rest.count(v) == named(values, chains[chain_spec(v, n) as int]).to_multiset().count(v));
    }
}

/// The value at `at.1` in chain `at.0` taken out.
proof fn lemma_unlinked(before: (Seq<usize>, Seq<usize>), after: (Seq<usize>, Seq<usize>), values: Seq<&[u8]>, chains: Seq<Seq<int>>, rest: Multiset<Seq<u8>>, at: (int, int))
    requires
        chained(values, before.0, before.1, chains, rest),
        0 <= at.0 < chains.len(),
        0 <= at.1 < chains[at.0].len(),
        ({
            let (c, k) = at;
            let next = before.0[chains[c][k]];
            if k == 0 {
                after.0 == before.0 && after.1 == before.1.update(c, next)
            } else {
                after.0 == before.0.update(chains[c][k - 1], next) && after.1 == before.1
            }
        }),
    ensures
        chained(values, after.0, after.1, chains.update(at.0, chains[at.0].remove(at.1)), rest.remove(values[chains[at.0][at.1]]@)),
        rest.count(values[chains[at.0][at.1]]@) > 0,
{
    let (c, k) = at;
    let n = before.1.len() as usize;
    let chain = chains[c];
    let taken = values[chain[k]]@;
    let cut = chains.update(c, chain.remove(k));
    assert(linked(values, before.0, before.1[c], chain, c, n));
    assert(chain_spec(taken, n) == c);
    assert forall|d: int| 0 <= d < cut.len() implies linked(values, after.0, after.1[d], #[trigger] cut[d], d, n) by {
        assert(linked(values, before.0, before.1[d], chains[d], d, n));
        if d == c {
            lemma_linked_cut(values, (before.0, before.1[c]), (after.0, after.1[c]), chain, k, c, n);
        } else {
            assert forall|j: int| 0 <= j < chains[d].len() implies after.0[#[trigger] chains[d][j]] == before.0[chains[d][j]] by {
                if k > 0 {
                    assert(chain_spec(values[chain[k - 1]]@, n) == c);
                    assert(chain_spec(values[chains[d][j]]@, n) == d);
                }
            }
            lemma_linked_kept(values, before.0, after.0, before.1[d], chains[d], d, n);
        }
    }
    let (names, fewer) = (named(values, chain), rest.remove(taken));
    assert(named(values, cut[c]) =~= names.remove(k));
    assert(names[k] == taken);
    names.to_multiset_ensures();
    vstd::seq_lib::to_multiset_remove(names, k);
    assert(names.contains(taken));
    assert(rest.count(taken) == names.to_multiset().count(taken));
    assert forall|v: Seq<u8>| #[trigger] fewer.count(v)
        == named(values, cut[chain_spec(v, n) as int]).to_multiset().count(v) by {
        broadcast use vstd::multiset::group_multiset_axioms;
        lemma_chain(v, n);
        assert(rest.count(v) == named(values, chains[chain_spec(v, n) as int]).to_multiset().count(v));
    }
}

/// Where a walk of a chain of names is: none of the first `k` is `value`.
spec fn passed(names: Seq<Seq<u8>>, k: int, value: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < k ==> #[trigger] names[j] != value
}

/// A walk stepped from `k`, whose next value is where the chain says.
proof fn lemma_step(values: Seq<&[u8]>, nexts: Seq<usize>, first: usize, chain: Seq<int>, c: int, n: usize, k: int, at: usize)
    requires
        linked(values, nexts, first, chain, c, n),
        nexts.len() <= END,
        0 <= k <= chain.len(),
        at as int == at_or_end(chain, k),
        at != END,
    ensures
        k < chain.len(),
        chain[k] == at,
        at < nexts.len(),
        nexts[at as int] as int == at_or_end(chain, k + 1),
        named(values, chain)[k] == values[at as int]@,
{
    reveal(at_or_end);
}

/// A walk that came to the end of a chain passed all of it.
proof fn lemma_ended(nexts: Seq<usize>, chain: Seq<int>, k: int)
    requires
        0 <= k <= chain.len(),
        at_or_end(chain, k) == END,
        nexts.len() <= END,
        forall|j: int| 0 <= j < chain.len() ==> 0 <= #[trigger] chain[j] < nexts.len(),
    ensures
        k == chain.len(),
{
    reveal(at_or_end);
}

/// A value passed over in a whole chain is not in it.
proof fn lemma_not_in(names: Seq<Seq<u8>>, value: Seq<u8>)
    requires
        passed(names, names.len() as int, value),
    ensures
        names.to_multiset().count(value) == 0,
{
    names.to_multiset_ensures();
    assert(!names.contains(value));
}

/// A value at `k` in a chain is in it.
proof fn lemma_in(names: Seq<Seq<u8>>, k: int)
    requires
        0 <= k < names.len(),
    ensures
        names.to_multiset().count(names[k]) > 0,
{
    names.to_multiset_ensures();
    assert(names.contains(names[k]));
}

impl Bag<'_> {
    /// The bag's chains are right, and hold what is yet to be taken.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& chained(self.values@, self.nexts@, self.firsts@, self.chains@, self.rest@)
        &&& self.left == self.rest@.len()
        &&& forall|i: int| 0 <= i < self.values@.len() ==> (#[trigger] self.values@[i])@.len() == self.width
    }

    /// The values yet to be taken.
    pub(crate) closed spec fn rest(&self) -> Multiset<Seq<u8>> {
        self.rest@
    }

    /// How many bytes each value has.
    pub(crate) closed spec fn width_of(&self) -> int {
        self.width as int
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Bag<'a> {
    /// A bag of `values`, each of `width` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            forall|i: int| 0 <= i < values@.len() ==> (#[trigger] values@[i])@.len() == width,
        ensures
            r.wf(),
            r.rest() == values_in(values@),
            r.width_of() == width,
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    pub(crate) fn new(values: &'a [&'a [u8]], width: usize) -> Self {
        let chains = chains_for(values.len());
        let mut firsts = vec![END; chains];
        let mut nexts = Vec::with_capacity(values.len());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mut lists = Seq::new(chains as nat, |c: int| Seq::<int>::empty());
            let ghost mut rest = Multiset::<Seq<u8>>::empty();
            assert(nexts@ =~= Seq::<usize>::empty());
            assert forall|v: Seq<u8>| #[trigger] rest.count(v)
                == named(values@, lists[chain_spec(v, chains) as int]).to_multiset().count(v) by {
                lemma_chain(v, chains);
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(named(values@, lists[chain_spec(v, chains) as int]) =~= Seq::<Seq<u8>>::empty());
                lemma_not_in(Seq::empty(), v);
            }
            assert(values_in(values@.take(0)) =~= rest) by {
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(values@.take(0).map_values(|v: &[u8]| v@) =~= Seq::<Seq<u8>>::empty());
                assert forall|v: Seq<u8>| Seq::<Seq<u8>>::empty().to_multiset().count(v) == 0 by {
                    lemma_not_in(Seq::empty(), v);
                }
            }
            assert(forall|c: int| 0 <= c < chains ==> at_or_end(#[trigger] lists[c], 0) == END) by {
                reveal(at_or_end);
            }
        }
        // Bound: slice: the values given.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                chains > 0,
                firsts@.len() == chains,
                nexts@.len() <= values@.len(),
                chained(values@, nexts@, firsts@, lists, rest),
                rest == values_in(values@.take(nexts@.len() as int)),
                rest.len() == nexts@.len(),
            decreases values@.len() - nexts@.len(),
        ))]
        while nexts.len() < values.len() {
            let i = nexts.len();
            let c = chain(values[i], chains);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_chain(values@[i as int]@, chains);
                lemma_pushed(values@, nexts@, firsts@, lists, rest);
                broadcast use vstd::multiset::group_multiset_axioms;
                let name = |v: &[u8]| v@;
                let names = values@.take(i as int).map_values(name);
                names.to_multiset_ensures();
                assert(values@.take(i + 1).map_values(name) =~= names.push(values@[i as int]@));
                lists = lists.update(c as int, lists[c as int].insert(0, i as int));
                rest = rest.insert(values@[i as int]@);
            }
            nexts.push(firsts[c]);
            firsts[c] = i;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(values@.take(values@.len() as int) =~= values@);
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {chains: Ghost(lists), rest: Ghost(rest)}
        Self {
            values,
            firsts,
            nexts,
            width,
            left: values.len(),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            chains: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            rest: erased!(Ghost),
        }
    }

    /// Whether every value was taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == (self.rest().len() == 0),
    ))]
    #[inline]
    pub(crate) const fn is_empty(&self) -> bool {
        self.left == 0
    }

    /// How many bytes each value has.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.width_of(),
    ))]
    #[inline]
    pub(crate) const fn width(&self) -> usize {
        self.width
    }

    /// Whether `value` is one yet to be taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == (self.rest().count(value@) > 0),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    pub(crate) fn holds(&self, value: &[u8]) -> bool {
        let c = chain(value, self.firsts.len());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_chain(value@, self.firsts@.len() as usize);
            let ghost list = self.chains@[c as int];
            let ghost names = named(self.values@, list);
            let ghost mut k: int = 0;
            assert(linked(self.values@, self.nexts@, self.firsts@[c as int], list, c as int, self.firsts@.len() as usize));
        }
        let mut at = self.firsts[c];
        // Bound: argument: the values given, each after the next in a chain.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                0 <= k <= list.len(),
                at as int == at_or_end(list, k),
                linked(self.values@, self.nexts@, self.firsts@[c as int], list, c as int, self.firsts@.len() as usize),
                names == named(self.values@, list),
                self.rest().count(value@) == names.to_multiset().count(value@),
                names.len() == list.len(),
                passed(names, k, value@),
            decreases list.len() - k,
        ))]
        while at != END {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_step(self.values@, self.nexts@, self.firsts@[c as int], list, c as int, self.firsts@.len() as usize, k, at);
            }
            if le::same(self.values[at], value) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_in(names, k);
                }
                return true;
            }
            at = self.nexts[at];
            #[cfg(verus_keep_ghost)]
            proof! {
                k = k + 1;
                assert(passed(names, k, value@));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_ended(self.nexts@, list, k);
            lemma_not_in(names, value@);
        }
        false
    }

    /// Takes one `value` out, if there is one yet to be taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).width_of() == old(self).width_of(),
            final(self).rest() == old(self).rest().remove(value@),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    pub(crate) fn take(&mut self, value: &[u8]) {
        let c = chain(value, self.firsts.len());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_chain(value@, self.firsts@.len() as usize);
            let ghost list = self.chains@[c as int];
            let ghost names = named(self.values@, list);
            let ghost mut k: int = 0;
            assert(linked(self.values@, self.nexts@, self.firsts@[c as int], list, c as int, self.firsts@.len() as usize));
        }
        let mut before = END;
        let mut at = self.firsts[c];
        // Bound: argument: the values given, each after the next in a chain.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == *old(self),
                self.wf(),
                c < self.firsts@.len(),
                list == self.chains@[c as int],
                0 <= k <= list.len(),
                at as int == at_or_end(list, k),
                before as int == if k > 0 { list[k - 1] } else { END as int },
                linked(self.values@, self.nexts@, self.firsts@[c as int], list, c as int, self.firsts@.len() as usize),
                names == named(self.values@, list),
                self.rest().count(value@) == names.to_multiset().count(value@),
                names.len() == list.len(),
                passed(names, k, value@),
            decreases list.len() - k,
        ))]
        while at != END {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_step(self.values@, self.nexts@, self.firsts@[c as int], list, c as int, self.firsts@.len() as usize, k, at);
            }
            let next = self.nexts[at];
            if le::same(self.values[at], value) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost was = (self.nexts@, self.firsts@);
                }
                if before == END {
                    self.firsts[c] = next;
                } else {
                    self.nexts[before] = next;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_unlinked(was, (self.nexts@, self.firsts@), self.values@, self.chains@, self.rest@, (c as int, k));
                    self.chains@ = self.chains@.update(c as int, list.remove(k));
                    self.rest@ = self.rest@.remove(value@);
                    broadcast use vstd::multiset::group_multiset_axioms;
                }
                self.left -= 1;
                return;
            }
            before = at;
            at = next;
            #[cfg(verus_keep_ghost)]
            proof! {
                k = k + 1;
                assert(passed(names, k, value@));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            lemma_ended(self.nexts@, list, k);
            lemma_not_in(names, value@);
            assert(self.rest@.remove(value@) =~= self.rest@);
        }
    }
}

/// How many chains `values` values are put in: a power of two, no fewer than there are values
/// unless half of all numbers is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r > 0,
))]
fn chains_for(values: usize) -> usize {
    let mut chains = 1;
    // Bound: constant: it doubles up to half the largest `usize`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < chains,
        decreases usize::MAX - chains,
    ))]
    while chains < values && chains <= usize::MAX / 2 {
        chains *= 2;
    }
    chains
}

/// Which of `chains` chains, a power of two, `value` is in.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        chains > 0,
    ensures
        r == chain_spec(value@, chains),
))]
#[expect(
    clippy::indexing_slicing,
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus proves the index in bounds; a hash cut short is one still"
)]
#[inline]
fn chain(value: &[u8], chains: usize) -> usize {
    let mut h = SEED;
    let mut at = 0;
    // Bound: slice: the bytes of the value.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= value@.len(),
            hash_from(value@, at as int, h) == hash_from(value@, 0, SEED),
        decreases value@.len() - at,
    ))]
    while at < value.len() {
        if value.len() - at >= 8 {
            h = step(h, le::u64_at(value, at));
            at += 8;
        } else {
            h = step(h, u64::from(value[at]));
            at += 1;
        }
    }
    h as usize & (chains - 1)
}

/// What a hash begins as.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SEED: u64 = 0x9e37_79b9_7f4a_7c15;

/// An odd number of many bits, to spread a word over a hash.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MIX: u64 = 0xbf58_476d_1ce4_e5b9;

/// The hash `h` once `word` is taken into it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == step_spec(h, word),
))]
#[inline]
const fn step(h: u64, word: u64) -> u64 {
    let x = (h ^ word).wrapping_mul(MIX);
    x ^ (x >> 32)
}
