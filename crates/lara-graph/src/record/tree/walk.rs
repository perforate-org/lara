//! Reading a tree's heads in order: a walk that keeps the leaf it is in and the heads read of it
//! last, several at once.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Leaf, STRIDE, leaf};
use crate::bucket::{Bucket, FULL, Head, Place, Slot, key_in, peek_count};
use crate::edge::Key;
#[cfg(verus_keep_ghost)]
use crate::record::held;
use crate::store::memory::Memory;
use crate::store::{Store, le};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How many heads a walk reads at once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const HEADS: usize = 14;

/// The bytes from one head of a leaf to the next.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "a constant that fits"
)]
const STEP: usize = STRIDE as usize;

/// A walk over a tree's heads, in one of its leaves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::record) struct Walk {
    /// The leaf's number.
    k: u16,
    /// How many heads the leaves before it hold.
    before: u32,
    /// The leaf, as the directory names it.
    leaf: Leaf,
    /// The first of its heads in hand.
    from: usize,
    /// How many are.
    got: usize,
    /// Their bytes.
    bytes: [u8; HEADS * STEP],
}

#[cfg(verus_keep_ghost)]
verus! {

impl Walk {
    /// The walk is in a leaf of the tree of `leaves` leaves whose directory `store` holds at
    /// `dir`, with heads of that leaf in hand.
    pub(in crate::record) closed spec fn on<M: Memory>(self, store: &Store<M>, dir: int, leaves: int) -> bool {
        let d = dir_bytes(store.owned(), dir);
        &&& self.k < leaves
        &&& self.before == start(d, self.k as int)
        &&& is_entry(self.leaf, d, self.k as int)
        &&& self.got <= HEADS
        &&& self.from + self.got <= self.leaf.count
        &&& forall|x: int| 0 <= x < self.got * STEP
            ==> #[trigger] self.bytes@[x] == store.owned()[(self.leaf.base + self.from * STEP + x) as nat]
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Walk {
    /// Where the tree's head `i` is, and its bytes, `walk` moving to its leaf.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            dir_ok(store, tree.0 as int, tree.1 as int),
            i < start(dir_bytes(store.owned(), tree.0 as int), tree.1 as int),
            *old(walk) matches Some(w) ==> w.on(store, tree.0 as int, tree.1 as int),
        ensures
            *final(walk) matches Some(w) ==> w.on(store, tree.0 as int, tree.1 as int),
            r matches Some((at, near))
                && tree_places(dir_bytes(store.owned(), tree.0 as int), tree.1 as int)[i as int] == (Place::Listed { at })
                && store.owns(at as int, FULL as int)
                && near@ == bytes_of(store.owned(), at as nat, FULL as nat),
    ))]
    fn head<'a, M: Memory>(
        walk: &'a mut Option<Self>,
        store: &Store<M>,
        tree: (u64, u16),
        i: u32,
    ) -> Option<(u64, &'a [u8])> {
        let (dir, leaves) = tree;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost d = dir_bytes(store.owned(), dir as int);
            lemma_start_most(d, leaves as int);
        }
        let starts = match walk {
            Some(w) => i < w.before,
            None => true,
        };
        if starts {
            *walk = Some(Self {
                k: 0,
                before: 0,
                leaf: leaf(store, dir, 0),
                from: 0,
                got: 0,
                bytes: [0; HEADS * STEP],
            });
        }
        let Some(w) = walk else {
            return None;
        };
        // Bound: constant: a tree's leaves are counted in a u16.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf(),
                dir_ok(store, dir as int, leaves as int),
                d == dir_bytes(store.owned(), dir as int),
                i < start(d, leaves as int),
                w.on(store, dir as int, leaves as int),
                w.before <= i,
            decreases leaves - w.k,
        ))]
        while i - w.before >= u32::from(w.leaf.count) {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_start_most(d, w.k + 1);
                lemma_start_most(d, w.k as int);
            }
            if w.k + 1 >= leaves {
                return None;
            }
            w.before += u32::from(w.leaf.count);
            w.k += 1;
            w.leaf = leaf(store, dir, w.k);
            w.from = 0;
            w.got = 0;
        }
        let j = usize::try_from(i - w.before).ok()?;
        let at = w.leaf.base + u64::from(i - w.before) * STRIDE;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_tree_entry(d, leaves as int, w.k as int, j as int);
            lemma_leaf_base(d, w.k as int);
            lemma_in_page(j as int);
        }
        if j < w.from || j >= w.from + w.got {
            let left = usize::from(w.leaf.count) - j;
            let got = if left < HEADS { left } else { HEADS };
            let part = w.bytes.get_mut(..got * STEP)?;
            store.read(at, part);
            w.from = j;
            w.got = got;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|x: int| 0 <= x < got * STEP
                    implies #[trigger] w.bytes@[x] == store.owned()[(w.leaf.base + w.from * STEP + x) as nat] by {
                    assert(w.bytes@[x] == bytes_of(store.owned(), at as nat, (got * STEP) as nat)[x]);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(w.on(store, dir as int, leaves as int));
            assert((j - w.from) * STEP + FULL <= w.got * STEP);
        }
        let near = le::slice(&w.bytes, (j - w.from) * STEP, FULL);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(near@.len() == FULL);
            assert forall|y: int| 0 <= y < FULL implies #[trigger] near@[y] == store.owned()[(at + y) as nat] by {
                assert(near@[y] == w.bytes@[(j - w.from) * STEP + y]);
            }
            assert(near@ =~= bytes_of(store.owned(), at as nat, FULL as nat));
        }
        Some((at, near))
    }

    /// The bucket of the tree's head `i`, if one is held there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            dir_ok(store, tree.0 as int, tree.1 as int),
            i < start(dir_bytes(store.owned(), tree.0 as int), tree.1 as int),
            *old(walk) matches Some(w) ==> w.on(store, tree.0 as int, tree.1 as int),
        ensures
            *final(walk) matches Some(w) ==> w.on(store, tree.0 as int, tree.1 as int),
            r matches Some(b) ==> b.place_of() == tree_places(dir_bytes(store.owned(), tree.0 as int), tree.1 as int)[i as int]
                && forall|node: int| #[trigger] held(store, node, b),
            r is None ==> forall|b: Bucket, node: int| b.place_of()
                == tree_places(dir_bytes(store.owned(), tree.0 as int), tree.1 as int)[i as int]
                ==> !#[trigger] held(store, node, b),
    ))]
    pub(in crate::record) fn step<M: Memory>(
        walk: &mut Option<Self>,
        store: &Store<M>,
        tree: (u64, u16),
        i: u32,
    ) -> Option<Bucket> {
        let (at, near) = Self::head(walk, store, tree, i)?;
        let head = Head::decode(Slot::Full, near)?;
        Some(Bucket::new(Place::Listed { at }, head))
    }

    /// The key and edge count of the tree's head `i`, if one is held there, with no head
    /// decoded.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            dir_ok(store, tree.0 as int, tree.1 as int),
            i < start(dir_bytes(store.owned(), tree.0 as int), tree.1 as int),
            *old(walk) matches Some(w) ==> w.on(store, tree.0 as int, tree.1 as int),
        ensures
            *final(walk) matches Some(w) ==> w.on(store, tree.0 as int, tree.1 as int),
            r matches Some(found) ==> forall|b: Bucket, node: int| b.place_of()
                == tree_places(dir_bytes(store.owned(), tree.0 as int), tree.1 as int)[i as int]
                && #[trigger] held(store, node, b) ==> found == (b.head_of().spec_key(), b.head_of().count_spec()),
            r is None ==> forall|b: Bucket, node: int| b.place_of()
                == tree_places(dir_bytes(store.owned(), tree.0 as int), tree.1 as int)[i as int]
                ==> !#[trigger] held(store, node, b),
    ))]
    pub(in crate::record) fn peek<M: Memory>(
        walk: &mut Option<Self>,
        store: &Store<M>,
        tree: (u64, u16),
        i: u32,
    ) -> Option<(Key, u32)> {
        let (_, near) = Self::head(walk, store, tree, i)?;
        let key = key_in(near)?;
        Some((key, peek_count(near)))
    }
}
