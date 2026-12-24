//! A node's heads past one list: leaves of up to [`MOST`] heads, a page each, and a directory
//! page naming them in key order.
//!
//! A directory entry is 8 bytes: a word holding the rank of its leaf's first head (its low 3
//! bytes) and how many heads the leaf holds (its top byte), then the leaf's page number.

mod check;
#[cfg(verus_keep_ghost)]
mod grow;
mod walk;

pub(super) use check::checked as checked_tree;
#[cfg(verus_keep_ghost)]
mod merged;
#[cfg(verus_keep_ghost)]
mod model;
#[cfg(verus_keep_ghost)]
mod node;
pub(super) mod take;
#[cfg(verus_keep_ghost)]
mod taken;

use super::extent::{put_entry, rank, rank_at};
use super::{MOST, STRIDE};
#[cfg(verus_keep_ghost)]
use super::{entries, lacks, lemma_kept, lemma_rank_at, lemma_splits, ordered, rank_of, splits};
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::bucket::{FULL, Place, Slot};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u32_bytes, window};
use crate::store::memory::Memory;
use crate::store::{Class, PAGE, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, lemma_inside, lemma_window};
#[cfg(verus_keep_ghost)]
pub(crate) use grow::lemma_in_page;
#[cfg(verus_keep_ghost)]
use grow::{
    grew_page, lemma_copy_kept, lemma_grew_page, lemma_own_leaf, lemma_put_in, lemma_split_leaf,
};
#[cfg(verus_keep_ghost)]
pub(crate) use model::lemma_dir_kept as lemma_dir_same;
#[cfg(verus_keep_ghost)]
pub(crate) use model::{
    dir_bytes, dir_ok, grew_tree, holds, in_leaves, in_tree, leaf_base, leaf_count, leaf_places,
    leaf_rank, leaves_ok, lemma_holds_at, lemma_leaf_base, lemma_pages_apart, lemma_start,
    lemma_start_most, lemma_tree_at, lemma_tree_entry, start, tree_places,
};
#[cfg(verus_keep_ghost)]
use model::{
    leaf_heads, leaf_word, lemma_dir_kept, lemma_entries_kept, lemma_grew_in_place,
    lemma_grew_trans, lemma_leaf_rises, lemma_ordered_leaf, lemma_page_number, lemma_where,
    same_leaf, wrote_within,
};
#[cfg(verus_keep_ghost)]
pub(crate) use model::{lemma_holds_same, lemma_submap};
#[cfg(verus_keep_ghost)]
pub(crate) use node::{
    lemma_holds_of, lemma_moves_self, lemma_tree_made, lemma_tree_place, lemma_tree_unmade,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
pub(in crate::record) use walk::Walk;

/// The class byte of a record whose heads are in a tree.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const TREE: u8 = 15;

/// Bytes of a directory entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ENTRY: u64 = 8;

/// The most leaves a directory names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LEAVES: u16 = 512;

/// Heads a full leaf keeps when it splits in the middle.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const HALF: u8 = MOST / 2;

/// A directory entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Leaf {
    rank: u32,
    count: u8,
    base: u64,
}

/// A tree: its directory's page and how many leaves it names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Tree {
    dir: u64,
    leaves: u16,
}

/// Entry `k` of a tree's directory, read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Entry {
    k: u16,
    leaf: Leaf,
}

#[cfg(verus_keep_ghost)]
verus! {

/// `leaf` is entry `k` of the directory `d`.
spec fn is_entry(leaf: Leaf, d: Seq<u8>, k: int) -> bool {
    &&& leaf.rank as int == leaf_rank(d, k)
    &&& leaf.count as int == leaf_count(d, k)
    &&& leaf.base as int == leaf_base(d, k)
}

/// Where a head of `key` goes among `heads`.
pub(crate) open spec fn split_at(heads: Seq<Head>, key: crate::edge::Key) -> int {
    choose|p: int| splits(heads, key, p)
}

/// There is one place a head of a key goes.
pub(crate) proof fn lemma_split_at(heads: Seq<Head>, key: crate::edge::Key, p: int)
    requires
        splits(heads, key, p),
    ensures
        split_at(heads, key) == p,
{
    let q = split_at(heads, key);
    assert(splits(heads, key, q));
    if q < p {
        assert(rank_of(heads[q].spec_key()) > rank_of(key));
        assert(rank_of(heads[q].spec_key()) < rank_of(key));
    } else if p < q {
        assert(rank_of(heads[p].spec_key()) > rank_of(key));
        assert(rank_of(heads[p].spec_key()) < rank_of(key));
    }
}

/// The tree at `dir` of `n` leaves in `after` holds `heads` with `fresh` put at `p` among them,
/// where its key goes, at `at`.
pub(crate) open spec fn put_as<M: Memory>(after: &Store<M>, dir: int, n: int, heads: Seq<Head>, fresh: Head, at: u64, p: int) -> bool {
    &&& splits(heads, fresh.spec_key(), p)
    &&& holds(after, dir, n, heads.insert(p, fresh))
    &&& tree_places(dir_bytes(after.owned(), dir), n)[p] == (Place::Listed { at })
}

} // verus!

/// Entry `k` of the directory at `dir`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(dir as int, PAGE as int),
        k < LEAVES,
    ensures
        is_entry(r, dir_bytes(store.owned(), dir as int), k as int),
))]
#[expect(clippy::as_conversions, reason = "the top byte of a word")]
fn leaf<M: Memory>(store: &Store<M>, dir: u64, k: u16) -> Leaf {
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(dir as int, PAGE as int);
    }
    let at = dir + u64::from(k) * ENTRY;
    let mut bytes = [0; 8];
    store.read(at, &mut bytes);
    let word = le::u32_at(&bytes, 0);
    let page = le::u32_at(&bytes, 4);
    #[cfg(verus_keep_ghost)]
    proof! {
        let d = dir_bytes(store.owned(), dir as int);
        assert(window(bytes@, 0, 4) =~= window(d, 8 * k, 4));
        assert(window(bytes@, 4, 4) =~= window(d, 8 * k + 4, 4));
        assert(word >> 24u32 <= 255) by (bit_vector);
    }
    Leaf {
        rank: word & 0x00FF_FFFF,
        count: (word >> 24) as u8,
        base: u64::from(page) * PAGE,
    }
}

/// Writes entry `k` of the directory at `dir`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(dir as int, PAGE as int),
        k < LEAVES,
        leaf.rank < 0x100_0000,
        leaf.base % PAGE == 0,
        leaf.base / PAGE <= u32::MAX,
    ensures
        wrote_within(final(store), old(store), dir + ENTRY * k, dir + ENTRY * k + ENTRY),
        is_entry(leaf, dir_bytes(final(store).owned(), dir as int), k as int),
        forall|m: int| 0 <= m < LEAVES && m != k
            ==> #[trigger] same_leaf(dir_bytes(final(store).owned(), dir as int), m, dir_bytes(old(store).owned(), dir as int), m),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "a page number below u32::MAX: required"
)]
fn put_leaf<M: Memory>(store: &mut Store<M>, dir: u64, k: u16, leaf: Leaf) {
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(dir as int, PAGE as int);
    }
    let rank = leaf.rank;
    let count = u32::from(leaf.count);
    let word = rank | count << 24;
    let page = (leaf.base / PAGE) as u32;
    let mut bytes = [0; 8];
    le::put_u32(&mut bytes, 0, word);
    le::put_u32(&mut bytes, 4, page);
    let at = dir + u64::from(k) * ENTRY;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
        let ghost d0 = dir_bytes(before, dir as int);
    }
    store.write(at, &bytes);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32();
        let d1 = dir_bytes(store.owned(), dir as int);
        assert(bytes@ =~= u32_bytes(word) + u32_bytes(page));
        assert(window(d1, 8 * k, 4) =~= u32_bytes(word));
        assert(window(d1, 8 * k + 4, 4) =~= u32_bytes(page));
        assert(word & 0xFF_FFFF == rank && word >> 24u32 == count) by (bit_vector)
            requires word == rank | count << 24u32, rank < 0x100_0000, count <= 255;
        assert(page as int * PAGE == leaf.base) by (nonlinear_arith)
            requires page as int == leaf.base / 4096, leaf.base % 4096 == 0, PAGE == 4096;
        assert forall|m: int| 0 <= m < LEAVES && m != k implies #[trigger] same_leaf(d1, m, d0, m) by {
            assert(window(d1, 8 * m, 4) =~= window(d0, 8 * m, 4));
            assert(window(d1, 8 * m + 4, 4) =~= window(d0, 8 * m + 4, 4));
        }
    }
}

/// Moves the directory's entries from `at` to `leaves` one entry on.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(dir as int, PAGE as int),
        at <= leaves < LEAVES,
    ensures
        wrote_within(final(store), old(store), dir + ENTRY * at + ENTRY, dir + ENTRY * leaves + ENTRY),
        forall|m: int| 0 <= m < at
            ==> #[trigger] same_leaf(dir_bytes(final(store).owned(), dir as int), m, dir_bytes(old(store).owned(), dir as int), m),
        forall|m: int| at < m <= leaves
            ==> #[trigger] same_leaf(dir_bytes(final(store).owned(), dir as int), m, dir_bytes(old(store).owned(), dir as int), m - 1),
))]
fn open_entry<M: Memory>(store: &mut Store<M>, dir: u64, leaves: u16, at: u16) {
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(dir as int, PAGE as int);
    }
    let mut bytes = [0; 4096];
    let Some(moved) = bytes.get_mut(..usize::from(leaves - at) * 8) else {
        return;
    };
    let from = dir + u64::from(at) * ENTRY;
    store.read(from, moved);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
        let ghost d0 = dir_bytes(before, dir as int);
    }
    store.write(from + ENTRY, moved);
    #[cfg(verus_keep_ghost)]
    proof! {
        let d1 = dir_bytes(store.owned(), dir as int);
        assert forall|m: int| 0 <= m < at implies #[trigger] same_leaf(d1, m, d0, m) by {
            assert(window(d1, 8 * m, 4) =~= window(d0, 8 * m, 4));
            assert(window(d1, 8 * m + 4, 4) =~= window(d0, 8 * m + 4, 4));
        }
        assert forall|m: int| at < m <= leaves implies #[trigger] same_leaf(d1, m, d0, m - 1) by {
            assert(window(d1, 8 * m, 4) =~= window(d0, 8 * (m - 1), 4));
            assert(window(d1, 8 * m + 4, 4) =~= window(d0, 8 * (m - 1) + 4, 4));
        }
    }
}

/// The leaf a key of `rank` belongs in: the last whose first head ranks no higher, or the first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        holds(store, dir as int, leaves as int, heads),
    ensures
        r < leaves,
        r == 0 || leaf_rank(dir_bytes(store.owned(), dir as int), r as int) <= rank,
        r + 1 == leaves || leaf_rank(dir_bytes(store.owned(), dir as int), r + 1) > rank,
))]
fn leaf_for<M: Memory>(store: &Store<M>, dir: u64, leaves: u16, rank: u32) -> u16 {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost d = dir_bytes(store.owned(), dir as int);
    }
    let mut lo: u16 = 1;
    let mut hi: u16 = leaves;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            holds(store, dir as int, leaves as int, heads),
            d == dir_bytes(store.owned(), dir as int),
            1 <= lo <= hi <= leaves,
            forall|m: int| 1 <= m < lo ==> #[trigger] leaf_rank(d, m) <= rank,
            forall|m: int| hi <= m < leaves ==> #[trigger] leaf_rank(d, m) > rank,
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if leaf(store, dir, mid).rank <= rank {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|m: int| 1 <= m < mid + 1 implies #[trigger] leaf_rank(d, m) <= rank by {
                    if m < mid {
                        lemma_leaf_rises(store, dir as int, leaves as int, heads, m, mid as int);
                    }
                }
            }
            lo = mid + 1;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|m: int| mid <= m < leaves implies #[trigger] leaf_rank(d, m) > rank by {
                    if m > mid {
                        lemma_leaf_rises(store, dir as int, leaves as int, heads, mid as int, m);
                    }
                }
            }
            hi = mid;
        }
    }
    lo - 1
}

/// Where the head of a key of `rank` is in the tree at `dir`, if it is there: the place of the
/// only head that can rank so.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        holds(store, dir as int, leaves as int, heads),
    ensures
        r matches Some(at) ==> exists|g: int| 0 <= g < heads.len()
            && #[trigger] tree_places(dir_bytes(store.owned(), dir as int), leaves as int)[g] == (Place::Listed { at })
            && forall|h: int| 0 <= h < heads.len() && h != g ==> #[trigger] rank_of(heads[h].spec_key()) != rank,
        r is None ==> forall|h: int| 0 <= h < heads.len() ==> #[trigger] rank_of(heads[h].spec_key()) != rank,
))]
pub(super) fn find<M: Memory>(store: &Store<M>, dir: u64, leaves: u16, rank: u32) -> Option<u64> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let (at, i) = locate(store, dir, leaves, rank);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost d = dir_bytes(store.owned(), dir as int);
        let ghost f = start(d, at.k as int);
        lemma_start(d, at.k as int, leaves as int);
        assert(ordered(heads));
        assert forall|h: int| 0 <= h < heads.len() && h != f + i && rank_of(heads[h].spec_key()) == rank
            implies false by {
            if f + i < h < f + at.leaf.count {
                assert(rank_of(heads[f + i].spec_key()) < rank_of(heads[h].spec_key()));
            }
        }
    }
    if i < at.leaf.count {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_tree_entry(d, leaves as int, at.k as int, i as int);
        }
        return Some(at.leaf.base + u64::from(i) * STRIDE);
    }
    None
}

/// The leaf a key of `rank` belongs in, read, and how many of its heads rank lower.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        holds(store, dir as int, leaves as int, heads),
    ensures
        r.0.k < leaves,
        is_entry(r.0.leaf, dir_bytes(store.owned(), dir as int), r.0.k as int),
        r.1 <= r.0.leaf.count,
        start(dir_bytes(store.owned(), dir as int), r.0.k + 1)
            == start(dir_bytes(store.owned(), dir as int), r.0.k as int) + r.0.leaf.count,
        start(dir_bytes(store.owned(), dir as int), r.0.k + 1) <= heads.len(),
        forall|g: int| 0 <= g < start(dir_bytes(store.owned(), dir as int), r.0.k as int) + r.1
            ==> #[trigger] rank_of(heads[g].spec_key()) < rank,
        forall|g: int| start(dir_bytes(store.owned(), dir as int), r.0.k as int) + r.1 <= g < heads.len()
            ==> #[trigger] rank_of(heads[g].spec_key()) >= rank,
        forall|g: int| start(dir_bytes(store.owned(), dir as int), r.0.k + 1) <= g < heads.len()
            ==> #[trigger] rank_of(heads[g].spec_key()) > rank,
))]
fn locate<M: Memory>(store: &Store<M>, dir: u64, leaves: u16, rank: u32) -> (Entry, u8) {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let k = leaf_for(store, dir, leaves, rank);
    let found = leaf(store, dir, k);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost d = dir_bytes(store.owned(), dir as int);
        let ghost f = start(d, k as int);
        let ghost hs = leaf_heads(d, heads, k as int);
        lemma_where(store, dir as int, leaves as int, heads, k as int, rank as int);
        lemma_start(d, k as int, leaves as int);
        lemma_leaf_base(d, k as int);
        assert(entries(store, leaf_base(d, k as int), hs));
        lemma_ordered_leaf(heads, f, found.count as int);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(hs));
    let i = super::extent::seek(store, found.base, found.count, rank);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|g: int| f <= g < f + i implies #[trigger] rank_of(heads[g].spec_key()) < rank by {
            assert(heads[g] == hs[g - f]);
        }
        assert forall|g: int| f + i <= g < f + found.count implies #[trigger] rank_of(heads[g].spec_key()) >= rank by {
            assert(heads[g] == hs[g - f]);
        }
    }
    (Entry { k, leaf: found }, i)
}

/// Where the first leaf of the directory at `dir` is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(dir as int, PAGE as int),
    ensures
        r as int == leaf_base(dir_bytes(store.owned(), dir as int), 0),
))]
pub(super) fn first_leaf<M: Memory>(store: &Store<M>, dir: u64) -> u64 {
    leaf(store, dir, 0).base
}

/// Where the tree's last head is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        dir_ok(store, dir as int, leaves as int),
        0 < start(dir_bytes(store.owned(), dir as int), leaves as int),
    ensures
        r matches Some(at) && tree_places(dir_bytes(store.owned(), dir as int), leaves as int)
            [start(dir_bytes(store.owned(), dir as int), leaves as int) - 1] == (Place::Listed { at }),
))]
pub(super) fn last<M: Memory>(store: &Store<M>, dir: u64, leaves: u16) -> Option<u64> {
    let k = leaves.checked_sub(1)?;
    let found = leaf(store, dir, k);
    let j = found.count.checked_sub(1)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        let d = dir_bytes(store.owned(), dir as int);
        lemma_tree_entry(d, leaves as int, k as int, j as int);
        lemma_leaf_base(d, k as int);
    }
    Some(found.base + u64::from(j) * STRIDE)
}

/// Where the tree's head `i` is, counting across its leaves: none when its leaves hold fewer,
/// which only a record the graph did not write (opened on trust) can claim.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        dir_ok(store, dir as int, leaves as int),
        i < start(dir_bytes(store.owned(), dir as int), leaves as int),
    ensures
        r matches Some(at)
            && tree_places(dir_bytes(store.owned(), dir as int), leaves as int)[i as int] == (Place::Listed { at }),
))]
pub(super) fn nth<M: Memory>(store: &Store<M>, dir: u64, leaves: u16, i: u32) -> Option<u64> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost d = dir_bytes(store.owned(), dir as int);
    }
    let mut before: u32 = 0;
    let mut k: u16 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            dir_ok(store, dir as int, leaves as int),
            d == dir_bytes(store.owned(), dir as int),
            i < start(d, leaves as int),
            k <= leaves,
            before == start(d, k as int),
            before <= i,
        decreases leaves - k,
    ))]
    while k < leaves {
        let found = leaf(store, dir, k);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_start_most(d, k + 1);
        }
        let after = before + u32::from(found.count);
        if i < after {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_tree_entry(d, leaves as int, k as int, (i - before) as int);
                lemma_leaf_base(d, k as int);
            }
            return Some(found.base + u64::from(i - before) * STRIDE);
        }
        before = after;
        k += 1;
    }
    None
}

/// A directory naming the full list at `base`, holding `heads`, as its one leaf, at a new page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        heads.len() == MOST,
        entries(old(store), base as int, heads),
        ordered(heads),
        base % PAGE == 0,
        old(store).owns(base as int, PAGE as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        old(store).owned() <= final(store).owned(),
        forall|a: nat| r <= a < r + PAGE ==> !#[trigger] old(store).owned().contains_key(a),
        holds(final(store), r as int, 1, heads),
        leaf_base(dir_bytes(final(store).owned(), r as int), 0) == base,
))]
pub(super) fn plant<M: Memory>(store: &mut Store<M>, base: u64) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        store.lemma_bounded(base as int, PAGE as int);
        lemma_page_number(base as int);
    }
    let dir = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
        lemma_in_page(MOST as int);
        assert forall|a: nat| base <= a < base + STRIDE * heads.len()
            implies #[trigger] s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a] by {
            assert(s0.owned().dom().contains(a));
        }
        lemma_entries_kept(&s1, &s0, base as int, heads);
        assert(heads[0].fits(Slot::Full));
        lemma_rank_at(heads[0], s1.owned(), base as nat);
    }
    let rank = rank_at(store, base);
    put_leaf(
        store,
        dir,
        0,
        Leaf {
            rank,
            count: MOST,
            base,
        },
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        let d = dir_bytes(store.owned(), dir as int);
        assert(s0.owned().contains_key(base as nat));
        lemma_pages_apart(base as int, dir as int);
        assert forall|a: nat| base <= a < base + STRIDE * heads.len()
            implies #[trigger] store.owned().contains_key(a) && store.owned()[a] == s1.owned()[a] by {
            assert(s0.owned().dom().contains(a));
        }
        lemma_entries_kept(store, &s1, base as int, heads);
        assert(leaf_heads(d, heads, 0) =~= heads);
        assert(start(d, 1) == MOST);
        assert forall|a: nat| base <= a < base + PAGE implies #[trigger] store.owned().dom().contains(a) by {
            assert(s0.owned().dom().contains(a));
        }
        assert forall|a: nat| #[trigger] s0.owned().contains_key(a) implies store.owned().contains_key(a)
            && store.owned()[a] == s0.owned()[a] by {}
        assert(s0.owned() <= store.owned());
    }
    dir
}

/// Puts `fresh` into the leaf of `tree` read `at`, which has room, at its entry `i`; returns
/// where it went.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        holds(old(store), tree.dir as int, tree.leaves as int, heads),
        at.k < tree.leaves,
        is_entry(at.leaf, dir_bytes(old(store).owned(), tree.dir as int), at.k as int),
        at.leaf.count < MOST,
        i <= at.leaf.count,
        splits(heads, fresh.spec_key(), start(dir_bytes(old(store).owned(), tree.dir as int), at.k as int) + i),
        fresh.fits(Slot::Full),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        grew_tree(final(store), old(store), tree.dir as int, tree.leaves as int, tree.leaves as int),
        put_as(final(store), tree.dir as int, tree.leaves as int, heads, *fresh, r,
            start(dir_bytes(old(store).owned(), tree.dir as int), at.k as int) + i),
))]
fn put_in<M: Memory>(store: &mut Store<M>, tree: Tree, at: Entry, i: u8, fresh: &Head) -> u64 {
    let dir = tree.dir;
    let k = at.k;
    let leaf = at.leaf;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost leaves = tree.leaves;
        let ghost s0 = *store;
        let ghost d0 = dir_bytes(s0.owned(), dir as int);
        lemma_leaf_base(d0, k as int);
        lemma_in_page(MOST as int);
        assert forall|a: nat| leaf.base <= a < leaf.base + PAGE implies #[trigger] s0.owned().dom().contains(a) by {}
    }
    let went = put_entry(store, (leaf.base, leaf.count), i, fresh);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
        lemma_pages_apart(leaf.base as int, dir as int);
        lemma_dir_kept(s1.owned(), s0.owned(), dir as int);
    }
    let mut grown = leaf;
    grown.count += 1;
    if i == 0 {
        grown.rank = rank(fresh.key());
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_page_number(leaf.base as int);
        assert(leaf.rank < 0x100_0000) by {
            let w = leaf_word(d0, k as int);
            assert(w & 0xFF_FFFF < 0x100_0000) by (bit_vector);
        }
    }
    put_leaf(store, dir, k, grown);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: nat| s1.owned().contains_key(a) && !(dir <= a < dir + PAGE)
            implies #[trigger] store.owned()[a] == s1.owned()[a] by {}
        lemma_put_in(&s0, &s1, store, (dir as int, leaves as int, k as int), heads, *fresh, i as int);
        lemma_grew_in_place(store, &s0, (dir as int, leaves as int, k as int));
    }
    went
}

/// Copies the heads of the full leaf at `base` from `s` on to a page it takes, whose offset it
/// returns.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(page =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(store).owns(base as int, PAGE as int),
        base + PAGE <= u64::MAX,
        1 <= s < MOST,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        page % PAGE == 0,
        page + PAGE <= 0x1000_0000_0000,
        forall|a: nat| page <= a < page + PAGE ==> !#[trigger] old(store).owned().contains_key(a),
        forall|a: nat| page <= a < page + PAGE ==> #[trigger] final(store).owned().dom().contains(a),
        final(store).owns(page as int, PAGE as int),
        forall|a: nat| #[trigger] old(store).owned().contains_key(a)
            ==> final(store).owned().contains_key(a) && final(store).owned()[a] == old(store).owned()[a],
        forall|j: int| 0 <= j < MOST - s ==> #[trigger] bytes_of(final(store).owned(), (page + STRIDE * j) as nat, FULL as nat)
            == bytes_of(old(store).owned(), (base + STRIDE * (s + j)) as nat, FULL as nat),
))]
fn copy_tail<M: Memory>(store: &mut Store<M>, base: u64, s: u8) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        lemma_in_page(MOST as int);
        assert forall|a: nat| base <= a < base + PAGE implies #[trigger] s0.owned().dom().contains(a) by {}
    }
    let page = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
        store.lemma_bounded(page as int, PAGE as int);
        lemma_submap(s1.owned(), s0.owned());
        let ghost n = (STRIDE * (MOST - s)) as nat;
        let ghost from = (base + STRIDE * s) as nat;
        assert(STRIDE * s + STRIDE * (MOST - s) == STRIDE * MOST) by (nonlinear_arith);
        assert forall|a: nat| from <= a < from + n implies #[trigger] s0.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a] by {
            assert(s0.owned().dom().contains(a));
            assert(s1.owned().contains_key(a));
        }
        assert forall|a: nat| from <= a < from + n implies #[trigger] s1.owned().dom().contains(a) by {
            assert(s0.owned().dom().contains(a));
            assert(s1.owned().contains_key(a));
        }
    }
    let mut moved = [0; 4096];
    let Some(upper) = moved.get_mut(..usize::from(MOST - s) * 24) else {
        return page;
    };
    store.read(base + u64::from(s) * STRIDE, upper);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        lemma_kept(s1.owned(), s0.owned(), from, n);
    }
    store.write(page, upper);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < MOST - s implies #[trigger] bytes_of(store.owned(), (page + STRIDE * j) as nat, FULL as nat)
            == bytes_of(s0.owned(), (base + STRIDE * (s + j)) as nat, FULL as nat) by {
            lemma_in_page(j);
            assert(STRIDE * j + FULL <= STRIDE * (MOST - s)) by (nonlinear_arith)
                requires 0 <= j < MOST - s, STRIDE == 24, FULL == 23;
            assert(STRIDE * (s + j) == STRIDE * s + STRIDE * j) by (nonlinear_arith);
            lemma_inside(s1.owned(), page as int, upper@, STRIDE * j, FULL as int);
            lemma_window(s0.owned(), from, n, (STRIDE * j) as nat, FULL as nat);
        }
        assert forall|a: nat| #[trigger] s0.owned().contains_key(a)
            implies store.owned().contains_key(a) && store.owned()[a] == s0.owned()[a] by {
            assert(s1.owned().contains_key(a));
        }
    }
    page
}

/// Splits the full leaf of `tree` read `at` at `s`: its heads from there on go to a new leaf
/// after it, whose entry it returns.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        holds(old(store), tree.dir as int, tree.leaves as int, heads),
        at.k < tree.leaves < LEAVES,
        is_entry(at.leaf, dir_bytes(old(store).owned(), tree.dir as int), at.k as int),
        at.leaf.count == MOST,
        1 <= s < MOST,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        grew_tree(final(store), old(store), tree.dir as int, tree.leaves as int, tree.leaves + 1),
        holds(final(store), tree.dir as int, tree.leaves + 1, heads),
        is_entry(Leaf { rank: at.leaf.rank, count: s, base: at.leaf.base }, dir_bytes(final(store).owned(), tree.dir as int), at.k as int),
        is_entry(r, dir_bytes(final(store).owned(), tree.dir as int), at.k + 1),
        r.count == MOST - s,
        start(dir_bytes(final(store).owned(), tree.dir as int), at.k as int) == start(dir_bytes(old(store).owned(), tree.dir as int), at.k as int),
        start(dir_bytes(final(store).owned(), tree.dir as int), at.k + 1) == start(dir_bytes(old(store).owned(), tree.dir as int), at.k as int) + s,
))]
fn split<M: Memory>(store: &mut Store<M>, tree: Tree, at: Entry, s: u8) -> Leaf {
    let dir = tree.dir;
    let leaves = tree.leaves;
    let k = at.k;
    let left = at.leaf;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost d0 = dir_bytes(s0.owned(), dir as int);
        let ghost f = start(d0, k as int);
        lemma_leaf_base(d0, k as int);
        lemma_in_page(MOST as int);
        assert forall|a: nat| left.base <= a < left.base + PAGE implies #[trigger] s0.owned().dom().contains(a) by {}
    }
    let page = copy_tail(store, left.base, s);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s2 = *store;
        let ghost hs = leaf_heads(d0, heads, k as int);
        assert(entries(&s0, left.base as int, hs));
        lemma_start(d0, k as int, leaves as int);
        lemma_start(d0, k + 1, leaves as int);
        assert(hs[s as int] == heads[f + s]);
        assert(hs[s as int].fits(Slot::Full));
        assert(heads[f + s].written(Slot::Full, bytes_of(s2.owned(), page as nat, FULL as nat))) by {
            assert((page + STRIDE * 0) as nat == page as nat);
            assert(bytes_of(s2.owned(), (page + STRIDE * 0) as nat, FULL as nat)
                == bytes_of(s0.owned(), (left.base + STRIDE * (s + 0)) as nat, FULL as nat));
        }
        lemma_rank_at(heads[f + s], s2.owned(), page as nat);
    }
    let rank = rank_at(store, page);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a] by {
            assert(s0.owned().dom().contains(a));
        }
        lemma_dir_kept(s2.owned(), s0.owned(), dir as int);
        assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s2.owned().dom().contains(a) by {
            assert(s2.owned().contains_key(a));
        }
        lemma_page_number(left.base as int);
        lemma_page_number(page as int);
        assert(left.rank < 0x100_0000) by {
            let w = leaf_word(d0, k as int);
            assert(w & 0xFF_FFFF < 0x100_0000) by (bit_vector);
        }
    }
    open_entry(store, dir, leaves, k + 1);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s3 = *store;
    }
    put_leaf(
        store,
        dir,
        k,
        Leaf {
            rank: left.rank,
            count: s,
            base: left.base,
        },
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s4 = *store;
    }
    let right = Leaf {
        rank,
        count: MOST - s,
        base: page,
    };
    put_leaf(store, dir, k + 1, right);
    #[cfg(verus_keep_ghost)]
    proof! {
        let d3 = dir_bytes(s3.owned(), dir as int);
        let d4 = dir_bytes(s4.owned(), dir as int);
        let d5 = dir_bytes(store.owned(), dir as int);
        assert forall|m: int| 0 <= m < k implies #[trigger] same_leaf(d5, m, d0, m) by {
            assert(same_leaf(d5, m, d4, m));
            assert(same_leaf(d4, m, d3, m));
            assert(same_leaf(d3, m, d0, m));
        }
        assert forall|m: int| k + 1 < m <= leaves implies #[trigger] same_leaf(d5, m, d0, m - 1) by {
            assert(same_leaf(d5, m, d4, m));
            assert(same_leaf(d4, m, d3, m));
            assert(same_leaf(d3, m, d0, m - 1));
        }
        assert(same_leaf(d5, k as int, d4, k as int));
        assert forall|a: nat| s2.owned().contains_key(a) && !(dir <= a < dir + PAGE)
            implies #[trigger] store.owned()[a] == s2.owned()[a] by {}
        lemma_copy_kept(&s0, &s2, store, dir as int, page as int, left.base as int, s as int);
        lemma_split_leaf(&s0, store, (dir as int, leaves as int, k as int), heads, s as int, page as int);
        lemma_grew_page(store, &s0, (dir as int, leaves as int, leaves + 1), page as int);
    }
    right
}

/// Puts `fresh`, whose key ranks `rank`, into a leaf of its own after leaf `k` of `tree`; returns
/// where it went, the first byte of a new page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        holds(old(store), tree.dir as int, tree.leaves as int, heads),
        k < tree.leaves < LEAVES,
        splits(heads, fresh.spec_key(), start(dir_bytes(old(store).owned(), tree.dir as int), k + 1)),
        fresh.fits(Slot::Full),
        rank == rank_of(fresh.spec_key()),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        grew_tree(final(store), old(store), tree.dir as int, tree.leaves as int, tree.leaves + 1),
        put_as(final(store), tree.dir as int, tree.leaves + 1, heads, *fresh, r,
            start(dir_bytes(old(store).owned(), tree.dir as int), k + 1)),
))]
fn own_leaf<M: Memory>(store: &mut Store<M>, tree: Tree, k: u16, fresh: &Head, rank: u32) -> u64 {
    let dir = tree.dir;
    let leaves = tree.leaves;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost d0 = dir_bytes(s0.owned(), dir as int);
    }
    let page = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
        store.lemma_bounded(page as int, PAGE as int);
        lemma_page_number(page as int);
        assert(s0.owned().dom().contains(dir as nat));
        assert(!s0.owned().contains_key(page as nat));
        lemma_pages_apart(page as int, dir as int);
        lemma_submap(s1.owned(), s0.owned());
    }
    let at = put_entry(store, (page, 0), 0, fresh);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s2 = *store;
        assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a] by {
            assert(s0.owned().dom().contains(a));
            assert(s0.owned().contains_key(a));
            assert(s1.owned().contains_key(a));
        }
        lemma_dir_kept(s2.owned(), s0.owned(), dir as int);
        assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] s2.owned().dom().contains(a) by {
            assert(s2.owned().contains_key(a));
        }
    }
    open_entry(store, dir, leaves, k + 1);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s3 = *store;
    }
    put_leaf(
        store,
        dir,
        k + 1,
        Leaf {
            rank,
            count: 1,
            base: page,
        },
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        let d3 = dir_bytes(s3.owned(), dir as int);
        let d4 = dir_bytes(store.owned(), dir as int);
        assert forall|m: int| 0 <= m <= k implies #[trigger] same_leaf(d4, m, d0, m) by {
            assert(same_leaf(d4, m, d3, m));
            assert(same_leaf(d3, m, d0, m));
        }
        assert forall|m: int| k + 1 < m <= leaves implies #[trigger] same_leaf(d4, m, d0, m - 1) by {
            assert(same_leaf(d4, m, d3, m));
            assert(same_leaf(d3, m, d0, m - 1));
        }
        assert forall|a: nat| s2.owned().contains_key(a) && !(dir <= a < dir + PAGE)
            implies #[trigger] store.owned()[a] == s2.owned()[a] by {}
        assert forall|a: nat| page <= a < page + FULL implies #[trigger] s2.owned().contains_key(a)
            && store.owned()[a] == s2.owned()[a] by {
            assert(s2.owned().dom().contains(a));
        }
        lemma_kept(store.owned(), s2.owned(), page as nat, FULL as nat);
        assert(grew_page(store, &s0, dir as int, page as int)) by {
            assert forall|a: nat| #[trigger] s0.owned().contains_key(a) implies store.owned().contains_key(a) by {
                assert(s1.owned().contains_key(a));
            }
            assert forall|a: nat| s0.owned().contains_key(a) && !(dir <= a < dir + PAGE)
                implies #[trigger] store.owned()[a] == s0.owned()[a] by {
                assert(s1.owned().contains_key(a));
                assert(!(page <= a < page + PAGE));
            }
            assert forall|a: nat| page <= a < page + PAGE
                implies !#[trigger] s0.owned().contains_key(a) && store.owned().contains_key(a) by {
                assert(s1.owned().dom().contains(a));
            }
        }
        lemma_own_leaf(&s0, store, (dir as int, leaves as int, k as int), heads, *fresh, page as int);
        lemma_grew_page(store, &s0, (dir as int, leaves as int, leaves + 1), page as int);
    }
    at
}

/// Splits the full leaf of `tree` read `at`, and puts `fresh` at its entry `i` into the half it
/// falls in; returns where it went.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        holds(old(store), tree.dir as int, tree.leaves as int, heads),
        at.k < tree.leaves < LEAVES,
        is_entry(at.leaf, dir_bytes(old(store).owned(), tree.dir as int), at.k as int),
        at.leaf.count == MOST,
        i < MOST,
        splits(heads, fresh.spec_key(), start(dir_bytes(old(store).owned(), tree.dir as int), at.k as int) + i),
        fresh.fits(Slot::Full),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        grew_tree(final(store), old(store), tree.dir as int, tree.leaves as int, tree.leaves + 1),
        put_as(final(store), tree.dir as int, tree.leaves + 1, heads, *fresh, r,
            start(dir_bytes(old(store).owned(), tree.dir as int), at.k as int) + i),
))]
fn split_put<M: Memory>(store: &mut Store<M>, tree: Tree, at: Entry, i: u8, fresh: &Head) -> u64 {
    let dir = tree.dir;
    let leaves = tree.leaves;
    let k = at.k;
    let left = at.leaf;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost f = start(dir_bytes(s0.owned(), dir as int), k as int);
    }
    // Keys coming in rising order fill the last leaf: split it where the new one goes.
    let s = if k + 1 == leaves && i > HALF { i } else { HALF };
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let right = split(store, Tree { dir, leaves }, Entry { k, leaf: left }, s);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
        let ghost d1 = dir_bytes(s1.owned(), dir as int);
    }
    let went = if i < s {
        let kept = Leaf {
            rank: left.rank,
            count: s,
            base: left.base,
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        put_in(
            store,
            Tree {
                dir,
                leaves: leaves + 1,
            },
            Entry { k, leaf: kept },
            i,
            fresh,
        )
    } else {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        put_in(
            store,
            Tree {
                dir,
                leaves: leaves + 1,
            },
            Entry {
                k: k + 1,
                leaf: right,
            },
            i - s,
            fresh,
        )
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_grew_trans(store, &s1, &s0, dir as int, (leaves as int, leaves + 1, leaves + 1));
        assert(put_as(store, dir as int, leaves + 1, heads, *fresh, went, f + i));
    }
    went
}

/// Puts `fresh` into the tree at `dir` of `leaves` leaves where its key ranks, splitting its leaf
/// when it is full; returns where it went and how many leaves there are now.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        holds(old(store), dir as int, leaves as int, heads),
        leaves < LEAVES,
        fresh.fits(Slot::Full),
        lacks(heads, fresh.spec_key()),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        leaves <= r.1 <= leaves + 1,
        grew_tree(final(store), old(store), dir as int, leaves as int, r.1 as int),
        put_as(final(store), dir as int, r.1 as int, heads, *fresh, r.0, split_at(heads, fresh.spec_key())),
))]
pub(super) fn put<M: Memory>(
    store: &mut Store<M>,
    dir: u64,
    leaves: u16,
    fresh: &Head,
) -> (u64, u16) {
    let rank = rank(fresh.key());
    let tree = Tree { dir, leaves };
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let (found, i) = locate(store, dir, leaves, rank);
    let k = found.k;
    let left = found.leaf;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost d0 = dir_bytes(s0.owned(), dir as int);
        let ghost f = start(d0, k as int);
        lemma_start(d0, k as int, leaves as int);
        lemma_leaf_base(d0, k as int);
        lemma_splits(heads, fresh.spec_key(), f + i);
    }
    if left.count < MOST {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let at = put_in(store, tree, Entry { k, leaf: left }, i, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_split_at(heads, fresh.spec_key(), f + i);
            assert(put_as(store, dir as int, leaves as int, heads, *fresh, at, f + i));
        }
        return (at, leaves);
    }
    if i == MOST {
        if k + 1 < leaves {
            let next = leaf(store, dir, k + 1);
            if next.count < MOST {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_start(d0, k + 1, leaves as int);
                    lemma_leaf_base(d0, k + 1);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                let at = put_in(
                    store,
                    tree,
                    Entry {
                        k: k + 1,
                        leaf: next,
                    },
                    0,
                    fresh,
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(f + left.count == start(d0, k + 1));
                    lemma_split_at(heads, fresh.spec_key(), f + i);
                    assert(put_as(store, dir as int, leaves as int, heads, *fresh, at, start(d0, k + 1)));
                }
                return (at, leaves);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let at = own_leaf(store, tree, k, fresh, rank);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(f + left.count == start(d0, k + 1));
            lemma_split_at(heads, fresh.spec_key(), f + i);
            assert(put_as(store, dir as int, leaves + 1, heads, *fresh, at, start(d0, k + 1)));
        }
        return (at, leaves + 1);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let at = split_put(store, tree, Entry { k, leaf: left }, i, fresh);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_split_at(heads, fresh.spec_key(), f + i);
    }
    (at, leaves + 1)
}
