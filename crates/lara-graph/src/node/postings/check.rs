//! Checking the postings of a store opened with nothing saved: every page, list and bitmap they
//! name is taken from the store's own bytes and held aside, each list rises within its chunk and
//! fills an extent of its class, each list or bitmap holds as many offsets as its entry counts,
//! and each label's cell counts the nodes its chunks hold.

#[cfg(verus_keep_ghost)]
use super::INDEX;
use super::{BITMAP, CELLS, CHUNK, DIRECT, ENTRIES, Postings};
#[cfg(verus_keep_ghost)]
use super::{
    at_of, class_of, count_of, held, held_set, index_key, kept_as, list_key, page_at, table_key,
};
use crate::node::aside;
#[cfg(verus_keep_ghost)]
use crate::node::aside::bit_in;
#[cfg(verus_keep_ghost)]
use crate::node::label::rising;
#[cfg(verus_keep_ghost)]
use crate::node::listed::{lemma_listed_prefix, listed};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u16_of, window};
use crate::store::memory::Memory;
use crate::store::{Class, Marks, PAGE, SLAB_CLASSES, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{Span, lemma_narrowed, lemma_narrowed_same, narrowed, size_of};
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

#[cfg(verus_keep_ghost)]
verus! {

/// The numbers from 0 below `n` that `f` marks.
pub(crate) open spec fn marked_below(f: spec_fn(int) -> bool, n: int) -> Set<int> {
    set_int_range(0, n).filter(f)
}

/// The nodes below `n` that the postings say have label `l`.
pub(crate) open spec fn held_below(p: &Postings, l: int, n: int) -> Set<int> {
    marked_below(|m: int| p.has(l, m), n)
}

/// No more are marked below `n` than there are numbers.
proof fn lemma_at_most(f: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
    ensures
        marked_below(f, n).len() <= n,
{
    lemma_int_range(0, n);
    lemma_len_subset(marked_below(f, n), set_int_range(0, n));
}

/// One number further, one more where it is marked.
proof fn lemma_next(f: spec_fn(int) -> bool, a: int)
    requires
        0 <= a,
    ensures
        marked_below(f, a + 1).len() == marked_below(f, a).len() + if f(a) { 1int } else { 0 },
{
    if f(a) {
        assert(marked_below(f, a + 1) =~= marked_below(f, a).insert(a));
        assert(!marked_below(f, a).contains(a));
    } else {
        assert(marked_below(f, a + 1) =~= marked_below(f, a));
    }
}

/// Past numbers none of which is marked, the same are.
proof fn lemma_gap(f: spec_fn(int) -> bool, a: int, b: int)
    requires
        0 <= a <= b,
        forall|x: int| a <= x < b ==> !#[trigger] f(x),
    ensures
        marked_below(f, b) == marked_below(f, a),
{
    assert(marked_below(f, b) =~= marked_below(f, a));
}

/// Where `g` from `base` on marks what `f` does from 0, it marks as many more.
proof fn lemma_shift(g: spec_fn(int) -> bool, f: spec_fn(int) -> bool, base: int, x: int)
    requires
        0 <= base,
        0 <= x,
        forall|y: int| 0 <= y < x ==> #[trigger] f(y) == g(base + y),
    ensures
        marked_below(g, base + x).len() == marked_below(g, base).len() + marked_below(f, x).len(),
    decreases x,
{
    if x == 0 {
        assert(marked_below(f, 0) =~= Set::<int>::empty());
    } else {
        lemma_shift(g, f, base, x - 1);
        assert(f(x - 1) == g(base + x - 1));
        lemma_next(g, base + x - 1);
        lemma_next(f, x - 1);
    }
}

/// A rising list holds as many numbers up to its `i`-th as `i`.
proof fn lemma_list_card(ls: Seq<u16>, i: int)
    requires
        rising(ls),
        0 <= i <= ls.len(),
    ensures
        marked_below(|x: int| 0 <= x < 65536 && ls.contains(x as u16), if i == 0 { 0 } else { ls[i - 1] + 1 }).len() == i,
    decreases i,
{
    let f = |x: int| 0 <= x < 65536 && ls.contains(x as u16);
    if i == 0 {
        assert(marked_below(f, 0) =~= Set::<int>::empty());
    } else {
        lemma_list_card(ls, i - 1);
        let a = if i == 1 { 0 } else { ls[i - 2] + 1 };
        let b = ls[i - 1] as int;
        assert forall|x: int| a <= x < b implies !#[trigger] f(x) by {
            if f(x) {
                let j = choose|j: int| 0 <= j < ls.len() && ls[j] == x as u16;
                assert(ls[j] as int == x);
                if j < i - 1 {
                    assert(ls[j] <= ls[i - 2]);
                } else if j > i - 1 {
                    assert(ls[i - 1] < ls[j]);
                }
            }
        }
        if i > 1 {
            assert(ls[i - 2] < ls[i - 1]);
        }
        lemma_gap(f, a, b);
        assert(f(b));
        lemma_next(f, b);
    }
}

/// A rising list of numbers below a chunk holds as many offsets as it is long.
proof fn lemma_list_held(e: u64, bytes: Seq<u8>)
    requires
        class_of(e) != BITMAP,
        rising(listed(bytes, count_of(e))),
        forall|j: int| 0 <= j < count_of(e) ==> (#[trigger] listed(bytes, count_of(e))[j]) < CHUNK,
    ensures
        held_set(e, bytes).len() == count_of(e),
        held_set(e, bytes) == marked_below(|y: int| held(e, bytes, y), CHUNK as int),
{
    let ls = listed(bytes, count_of(e));
    let f = |x: int| 0 <= x < 65536 && ls.contains(x as u16);
    let n = ls.len() as int;
    lemma_list_card(ls, n);
    let last = if n == 0 { 0 } else { ls[n - 1] + 1 };
    assert forall|x: int| last <= x < CHUNK implies !#[trigger] f(x) by {
        if f(x) {
            let j = choose|j: int| 0 <= j < ls.len() && ls[j] == x as u16;
            assert(ls[j] as int == x);
            assert(ls[j] <= ls[n - 1]);
        }
    }
    lemma_gap(f, last, CHUNK as int);
    assert(marked_below(f, CHUNK as int) =~= held_set(e, bytes));
    assert(held_set(e, bytes) =~= marked_below(|y: int| held(e, bytes, y), CHUNK as int));
}

impl Postings {
    /// Label `l`'s chunk `c` holds, of the nodes in it, what its list or bitmap does.
    proof fn lemma_chunk_held(&self, l: int, c: int)
        requires
            0 <= c < 131072,
            count_of(self.entry(l, c)) != 0,
        ensures
            forall|y: int| 0 <= y < CHUNK ==> #[trigger] held(self.entry(l, c), self.lists@[list_key(l, c)].bytes(), y)
                == self.has(l, CHUNK * c + y),
    {
        assert forall|y: int| 0 <= y < CHUNK implies #[trigger] held(self.entry(l, c), self.lists@[list_key(l, c)].bytes(), y)
            == self.has(l, CHUNK * c + y) by {
            super::visit::lemma_in_chunk(CHUNK * c + y, c);
        }
    }

    /// Postings that differ from `old` only in the token of label `l`'s list of chunk `c` say
    /// the same of every other chunk.
    proof fn lemma_one_list(&self, old: &Self, id: Loc, l: int, c: int)
        requires
            self.root == old.root,
            self.pages == old.pages,
            0 <= c < 131072,
            self.lists@ == old.lists@.insert(list_key(l, c), self.lists@[list_key(l, c)]),
        ensures
            forall|m: int, k: int| 0 <= k < 131072 && (m != l || k != c)
                ==> #[trigger] self.list_ok(id, m, k) == old.list_ok(id, m, k),
            forall|m: int, n: int| 0 <= n < 0x1_0000_0000 && (m != l || n / CHUNK as int != c)
                ==> #[trigger] self.has(m, n) == old.has(m, n),
            forall|l: int| #[trigger] self.spec_count(l) == old.spec_count(l),
            forall|l: int, k: int| #[trigger] self.entry(l, k) == old.entry(l, k),
    {
        self.lemma_same_pages(old, id);
        assert forall|m: int, k: int| 0 <= k < 131072 && (m != l || k != c)
            implies #[trigger] self.list_ok(id, m, k) == old.list_ok(id, m, k) by {
            assert(list_key(m, k) != list_key(l, c));
            assert(self.lists@[list_key(m, k)] == old.lists@[list_key(m, k)]);
        }
        assert forall|m: int, n: int| 0 <= n < 0x1_0000_0000 && (m != l || n / CHUNK as int != c)
            implies #[trigger] self.has(m, n) == old.has(m, n) by {
            let k = n / CHUNK as int;
            assert(0 <= k < 131072);
            assert(list_key(m, k) != list_key(l, c));
            assert(self.lists@[list_key(m, k)] == old.lists@[list_key(m, k)]);
        }
        assert forall|l: int| #[trigger] self.spec_count(l) == old.spec_count(l) by {
            assert(self.cell(l, 0) == old.cell(l, 0));
        }
    }

    /// No node of label `l`'s table `t`'s chunks has the label while it has no table page.
    proof fn lemma_table_empty(&self, l: int, t: int)
        requires
            0 <= t < 256,
            self.table_id(l, t) == 0,
        ensures
            held_below(self, l, CHUNK * 512 * (t + 1)) == held_below(self, l, CHUNK * 512 * t),
    {
        assert forall|m: int| CHUNK * 512 * t <= m < CHUNK * 512 * (t + 1) implies !#[trigger] self.has(l, m) by {
            let c = m / CHUNK as int;
            lemma_fundamental_div_mod_converse(m / CHUNK as int, 512, t, m / CHUNK as int - 512 * t);
            assert(c / 512 == t);
            assert(self.entry(l, c) == 0);
        }
        lemma_gap(|m: int| self.has(l, m), CHUNK * 512 * t, CHUNK * 512 * (t + 1));
    }

    /// Label `l`'s tables up to `t` are held once table `t`'s page is put among `old`'s pages,
    /// where those before it were.
    proof fn lemma_table_taken(&self, old: &Self, first: &Self, id: Loc, l: int, t: int)
        requires
            0 <= l < 65536,
            0 <= t < 256,
            self.root == old.root,
            self.lists == old.lists,
            self.pages@ == old.pages@.insert(table_key(l, t), self.pages@[table_key(l, t)]),
            page_at(self.pages@[table_key(l, t)], id, old.table_id(l, t)),
            old.pages_kept(first, l / CELLS as int, l / CELLS as int, l, l + 1),
            old.pages@[l / CELLS as int] == first.pages@[l / CELLS as int],
            old.index_ok(id, l),
            forall|k: int| 0 <= k < 16 ==> #[trigger] old.cell(l, k) == first.cell(l, k),
            forall|u: int| 0 <= u < t ==> #[trigger] old.table_ok(id, l, u),
        ensures
            self.pages_kept(first, l / CELLS as int, l / CELLS as int, l, l + 1),
            self.pages@[l / CELLS as int] == first.pages@[l / CELLS as int],
            self.dir_id(l / CELLS as int) == first.dir_id(l / CELLS as int),
            self.index_ok(id, l),
            forall|k: int| 0 <= k < 16 ==> #[trigger] self.cell(l, k) == first.cell(l, k),
            forall|u: int| 0 <= u < t + 1 ==> #[trigger] self.table_ok(id, l, u),
            self.cell(l, INDEX as int) == old.cell(l, INDEX as int),
            old.pages@.contains_key(index_key(l)) ==> self.pages@[index_key(l)] == old.pages@[index_key(l)],
    {
        let d = l / CELLS as int;
        assert(self.pages@[d] == old.pages@[d]);
        assert(self.pages@[-1] == old.pages@[-1]);
        assert(self.pages@[index_key(l)] == old.pages@[index_key(l)]);
        assert(self.root_bytes() == old.root_bytes());
        assert(old.root_bytes() == first.root_bytes()) by {
            assert(old.pages@[-1] == first.pages@[-1]);
        }
        assert forall|k: int| 0 <= k < 16 implies #[trigger] self.cell(l, k) == first.cell(l, k) by {
            assert(old.cell(l, k) == first.cell(l, k));
        }
        assert(self.cell(l, INDEX as int) == old.cell(l, INDEX as int));
        assert forall|u: int| 0 <= u < t + 1 implies #[trigger] self.table_ok(id, l, u) by {
            assert(self.cell(l, 1 + u) == old.cell(l, 1 + u));
            assert(self.table_id(l, u) == old.table_id(l, u));
            if u < t {
                assert(old.table_ok(id, l, u));
                assert(self.pages@[table_key(l, u)] == old.pages@[table_key(l, u)]);
            }
        }
        assert(self.pages_kept(first, d, d, l, l + 1)) by {
            assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, d, d, l, l + 1)
                implies self.pages@.contains_key(k) == first.pages@.contains_key(k) && self.pages@[k] == first.pages@[k] by {
                assert(old.pages@.contains_key(k) == first.pages@.contains_key(k));
                assert(old.pages@[k] == first.pages@[k]);
            }
        }
    }

    /// Directories up to `d`, and their labels' pages, are held once directory `d`'s are,
    /// where those before it were.
    proof fn lemma_dir_taken(&self, old: &Self, first: &Self, id: Loc, d: int)
        requires
            0 <= d < 1024,
            self.pages_kept(old, d, d + 1, 64 * d, 64 * d + 64),
            old.pages_kept(first, 0, d, 0, 64 * d),
            self.dir_ok(id, d),
            forall|l: int| 64 * d <= l < 64 * d + 64 ==> #[trigger] self.index_ok(id, l),
            forall|l: int, t: int| 64 * d <= l < 64 * d + 64 && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
            forall|e: int| 0 <= e < d ==> #[trigger] old.dir_ok(id, e),
            forall|l: int| 0 <= l < 64 * d ==> #[trigger] old.index_ok(id, l),
            forall|l: int, t: int| 0 <= l < 64 * d && 0 <= t < 256 ==> #[trigger] old.table_ok(id, l, t),
        ensures
            self.pages_kept(first, 0, d + 1, 0, 64 * d + 64),
            self.slot_ok(id) == old.slot_ok(id),
            self.root_ok(id) == old.root_ok(id),
            self.pages@[-1] == old.pages@[-1],
            forall|e: int| 0 <= e < d + 1 ==> #[trigger] self.dir_ok(id, e),
            forall|l: int| 0 <= l < 64 * d + 64 ==> #[trigger] self.index_ok(id, l),
            forall|l: int, t: int| 0 <= l < 64 * d + 64 && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
    {
        self.lemma_kept(old, id, d, d + 1, 64 * d, 64 * d + 64);
        self.lemma_kept_trans(old, first, (d, d + 1, 64 * d, 64 * d + 64), (0, d + 1, 0, 64 * d + 64));
        assert(!touched(-1, d, d + 1, 64 * d, 64 * d + 64));
        assert(self.pages@[-1] == old.pages@[-1]);
        assert forall|e: int| 0 <= e < d + 1 implies #[trigger] self.dir_ok(id, e) by {
            if e < d {
                assert(old.dir_ok(id, e));
            }
        }
        assert forall|l: int| 0 <= l < 64 * d + 64 implies #[trigger] self.index_ok(id, l) by {
            if l < 64 * d {
                assert(old.index_ok(id, l));
            }
        }
        assert forall|l: int, t: int| 0 <= l < 64 * d + 64 && 0 <= t < 256 implies #[trigger] self.table_ok(id, l, t) by {
            if l < 64 * d {
                assert(old.table_ok(id, l, t));
            }
        }
    }

    /// The labels of a directory the root does not name have no index or table pages.
    proof fn lemma_dir_none(&self, id: Loc, d: int)
        requires
            0 <= d < 1024,
            self.dir_id(d) == 0,
        ensures
            forall|l: int| 64 * d <= l < 64 * d + 64 ==> #[trigger] self.index_ok(id, l),
            forall|l: int, t: int| 64 * d <= l < 64 * d + 64 && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
    {
        assert forall|l: int| 64 * d <= l < 64 * d + 64 implies #[trigger] self.index_ok(id, l) by {
            assert(l / 64 == d);
            assert(self.cell(l, INDEX as int) == 0);
        }
        assert forall|l: int, t: int| 64 * d <= l < 64 * d + 64 && 0 <= t < 256 implies #[trigger] self.table_ok(id, l, t) by {
            assert(l / 64 == d);
            assert(self.cell(l, INDEX as int) == 0);
            assert(self.cell(l, 1 + t) == 0);
        }
    }

    /// Label `l`'s chunk `c` holds none of its nodes.
    proof fn lemma_chunk_empty(&self, l: int, c: int)
        requires
            0 <= c < 131072,
            count_of(self.entry(l, c)) == 0,
        ensures
            held_below(self, l, CHUNK * (c + 1)) == held_below(self, l, CHUNK * c),
    {
        assert forall|m: int| CHUNK * c <= m < CHUNK * (c + 1) implies !#[trigger] self.has(l, m) by {
            super::visit::lemma_in_chunk(m, c);
        }
        lemma_gap(|m: int| self.has(l, m), CHUNK * c, CHUNK * (c + 1));
    }
}


/// The keys of the pages of directories `dlo` to `dhi` and of the index and table pages of
/// labels `lo` to `hi`.
pub(crate) open spec fn touched(k: int, dlo: int, dhi: int, lo: int, hi: int) -> bool {
    ||| dlo <= k < dhi
    ||| index_key(lo) <= k < index_key(hi)
    ||| table_key(lo, 0) <= k < table_key(hi, 0)
}

impl Postings {
    /// `self` is `old` but for the pages [`touched`] names.
    spec fn pages_kept(&self, old: &Self, dlo: int, dhi: int, lo: int, hi: int) -> bool {
        &&& self.root == old.root
        &&& self.lists == old.lists
        &&& forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, dlo, dhi, lo, hi)
            ==> self.pages@.contains_key(k) == old.pages@.contains_key(k) && self.pages@[k] == old.pages@[k]
    }

    /// Pages kept are kept over a wider stretch, and one after another.
    proof fn lemma_kept_trans(&self, mid: &Self, old: &Self, inner: (int, int, int, int), outer: (int, int, int, int))
        requires
            self.pages_kept(mid, inner.0, inner.1, inner.2, inner.3),
            mid.pages_kept(old, outer.0, outer.1, outer.2, outer.3),
            outer.0 <= inner.0,
            inner.1 <= outer.1,
            outer.2 <= inner.2,
            inner.3 <= outer.3,
        ensures
            self.pages_kept(old, outer.0, outer.1, outer.2, outer.3),
    {
        assert forall|k: int| !touched(k, outer.0, outer.1, outer.2, outer.3)
            implies #[trigger] self.pages@.contains_key(k) == old.pages@.contains_key(k) && self.pages@[k] == old.pages@[k] by {
            assert(!touched(k, inner.0, inner.1, inner.2, inner.3));
            assert(mid.pages@.contains_key(k) == old.pages@.contains_key(k));
        }
    }

    /// What pages kept keep: the slot, the root, every directory but those touched, and every
    /// label's cell, index and tables whose pages are not.
    proof fn lemma_kept(&self, old: &Self, id: Loc, dlo: int, dhi: int, lo: int, hi: int)
        requires
            self.pages_kept(old, dlo, dhi, lo, hi),
            0 <= dlo <= dhi <= 1024,
            0 <= lo <= hi <= 65536,
        ensures
            self.slot_ok(id) == old.slot_ok(id),
            self.root_ok(id) == old.root_ok(id),
            forall|d: int| #[trigger] self.dir_id(d) == old.dir_id(d),
            forall|d: int| 0 <= d < 1024 && !(dlo <= d < dhi) ==> #[trigger] self.dir_ok(id, d) == old.dir_ok(id, d),
            forall|l: int, j: int| 0 <= l < 65536 && !(dlo <= (l / CELLS as int) < dhi) ==> #[trigger] self.cell(l, j) == old.cell(l, j),
            forall|l: int| 0 <= l < 65536 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
                ==> #[trigger] self.index_ok(id, l) == old.index_ok(id, l),
            forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
                ==> #[trigger] self.table_ok(id, l, t) == old.table_ok(id, l, t),
            forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
                ==> #[trigger] self.table_id(l, t) == old.table_id(l, t),
    {
        assert(self.pages@[-1] == old.pages@[-1]);
        assert(self.pages@[-2] == old.pages@[-2]);
        assert(self.root_bytes() == old.root_bytes());
        assert forall|d: int| 0 <= d < 1024 && !(dlo <= d < dhi) implies #[trigger] self.dir_ok(id, d) == old.dir_ok(id, d) by {
            assert(self.pages@[d] == old.pages@[d]);
        }
        assert forall|l: int, j: int| 0 <= l < 65536 && !(dlo <= (l / CELLS as int) < dhi) implies #[trigger] self.cell(l, j) == old.cell(l, j) by {
            assert(self.pages@[l / 64] == old.pages@[l / 64]);
        }
        assert forall|l: int| 0 <= l < 65536 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
            implies #[trigger] self.index_ok(id, l) == old.index_ok(id, l) by {
            assert(self.pages@[index_key(l)] == old.pages@[index_key(l)]);
            assert(self.cell(l, INDEX as int) == old.cell(l, INDEX as int));
        }
        assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
            implies #[trigger] self.table_id(l, t) == old.table_id(l, t) && self.table_ok(id, l, t) == old.table_ok(id, l, t) by {
            assert(self.pages@[index_key(l)] == old.pages@[index_key(l)]);
            assert(self.pages@[table_key(l, t)] == old.pages@[table_key(l, t)]);
            assert(self.cell(l, INDEX as int) == old.cell(l, INDEX as int));
            assert(self.cell(l, 1 + t) == old.cell(l, 1 + t));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Takes the list or bitmap of label `label`'s chunk `c`, whose entry `e` counts some offsets,
    /// from `store`'s own bytes, and checks it holds as many as `e` counts.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            c < 131072,
            e == old(self).entry(label as int, c as int),
            count_of(e) != 0,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root == old(self).root,
            final(self).pages == old(self).pages,
            r ==> final(self).lists@ == old(self).lists@.insert(list_key(label as int, c as int),
                final(self).lists@[list_key(label as int, c as int)]),
            r ==> final(self).list_ok(final(store).id(), label as int, c as int),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the proofs file the token under the label and chunk"
        )
    )]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no `is_multiple_of`"
    )]
    fn chunk_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        label: u16,
        c: u64,
        e: u64,
    ) -> bool {
        let count = e & 0xffff;
        let class = (e >> 16) & 15;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(count == e % 65536) by (bit_vector) requires count == e & 0xffff;
            assert(class == (e / 65536) % 16) by (bit_vector) requires class == (e >> 16) & 15;
            assert(e >> 20 == e / 0x10_0000) by (bit_vector);
            assert(e >> 20 < 0x1000_0000_0000) by (bit_vector);
        }
        let at = (e >> 20) * 16;
        let size = if class == BITMAP {
            if at % PAGE != 0 {
                return false;
            }
            PAGE
        } else {
            #[expect(
                clippy::as_conversions,
                reason = "four bits (proved); Verus has no `u8::try_from`"
            )]
            let Some(kind) = Class::of(class as u8) else {
                return false;
            };
            let size = kind.bytes();
            if count > 2048
                || 2 * count > size
                || (class == u64::from(SLAB_CLASSES) && at % PAGE != 0)
            {
                return false;
            }
            size
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost key = list_key(label as int, c as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.lists.borrow_mut()), Ghost(key));
        let taken = store.set_aside(marks, at, size);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked span = self.lists.borrow().tracked_borrow(key);
        }
        let ok = if class == BITMAP {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(span));
            Self::bitmap_counted(store, at, count)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(span), Ghost(e));
            Self::list_counted(store, at, count)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                let bytes = self.lists@[key].bytes();
                if class == BITMAP {
                    assert(held_set(e, bytes) =~= marked_below(|y: int| bit_in(bytes, y), CHUNK as int));
                } else {
                    lemma_list_held(e, bytes);
                }
                assert(kept_as(e, bytes));
            }
        }
        ok
    }

    /// Whether the bitmap at `at`, whose token is `span`, has `count` bits set.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
        requires
            store.wf(),
            span.id() == store.id(),
            span.start() == at,
            span.bytes().len() == PAGE,
        ensures
            r ==> marked_below(|y: int| bit_in(span.bytes(), y), CHUNK as int).len() == count,
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn bitmap_counted<M: Memory>(store: &Store<M>, at: u64, count: u64) -> bool {
        let mut page = vec![0; 4096];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        store.read_aside(at, &mut page);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost bytes = span.bytes();
            let ghost f = |y: int| bit_in(bytes, y);
            assert(page@ =~= bytes);
            assert(marked_below(f, 0) =~= Set::<int>::empty());
        }
        let mut x: u64 = 0;
        let mut seen: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                x <= CHUNK,
                seen <= x,
                page@ == bytes,
                bytes == span.bytes(),
                f == (|y: int| bit_in(bytes, y)),
                page@.len() == 4096,
                marked_below(f, x as int).len() == seen,
            decreases CHUNK - x,
        ))]
        while x < CHUNK {
            #[expect(
                clippy::as_conversions,
                reason = "below 4096 (proved); Verus has no `usize::try_from`"
            )]
            let b = page[(x / 8) as usize];
            #[expect(
                clippy::as_conversions,
                reason = "below 8; Verus has no `u8::try_from`"
            )]
            let s = (x % 8) as u8;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_next(f, x as int);
                assert(b == bytes[x as int / 8]);
                assert(s == (x as int % 8) as u8);
                assert(bit_in(bytes, x as int) == ((b >> s) & 1 == 1));
                assert(f(x as int) == bit_in(bytes, x as int));
            }
            if (b >> s) & 1 == 1 {
                seen += 1;
            }
            x += 1;
        }
        seen == count
    }

    /// Whether the `count` values at the front of the extent at `at`, whose token is `span`,
    /// rise and are each below a chunk.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>, Ghost(e): Ghost<u64>
        requires
            store.wf(),
            span.id() == store.id(),
            span.start() == at,
            count == count_of(e),
            count <= 2048,
            2 * count <= span.bytes().len(),
        ensures
            r ==> rising(listed(span.bytes(), count as nat)),
            r ==> forall|j: int| 0 <= j < count ==> (#[trigger] listed(span.bytes(), count as nat)[j]) < CHUNK,
    ))]
    fn list_counted<M: Memory>(store: &Store<M>, at: u64, count: u64) -> bool {
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "at most 2048 (proved); Verus has no `usize::try_from`"
        )]
        let count = count as usize;
        let mut front = vec![0; 2 * count];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        store.read_aside(at, &mut front);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ls = listed(span.bytes(), count as nat);
            assert(front@ =~= span.bytes().subrange(0, 2 * count as int));
        }
        let mut i: usize = 0;
        let mut last: u16 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= count,
                front@ == span.bytes().subrange(0, 2 * count as int),
                ls == listed(span.bytes(), count as nat),
                2 * count <= span.bytes().len(),
                forall|a: int, b: int| 0 <= a < b < i ==> ls[a] < ls[b],
                forall|j: int| 0 <= j < i ==> #[trigger] ls[j] < CHUNK,
                i > 0 ==> last == ls[i - 1],
            decreases count - i,
        ))]
        while i < count {
            let v = le::u16_at(&front, 2 * i);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(window(front@, 2 * i as int, 2) =~= span.bytes().subrange(2 * i as int, 2 * i + 2));
                assert(v == ls[i as int]);
            }
            if u64::from(v) >= CHUNK || (i > 0 && v <= last) {
                return false;
            }
            last = v;
            i += 1;
        }
        true
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Takes the lists and bitmaps of label `label`'s table `t`, on page `table`, from `store`'s
    /// own bytes; returns `sum` and as many nodes as they hold more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            t < 256,
            table != 0,
            table == old(self).table_id(label as int, t as int),
            held_below(old(self), label as int, CHUNK * 512 * t).len() == sum,
            forall|c: int| 0 <= c < 512 * t ==> #[trigger] old(self).list_ok(old(store).id(), label as int, c),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root == old(self).root,
            final(self).pages == old(self).pages,
            r is Some ==> forall|m: int, k: int| 0 <= k < 131072 && m != label
                ==> #[trigger] final(self).list_ok(final(store).id(), m, k) == old(self).list_ok(old(store).id(), m, k),
            r is Some ==> forall|m: int, n: int| 0 <= n < 0x1_0000_0000 && m != label
                ==> #[trigger] final(self).has(m, n) == old(self).has(m, n),
            r matches Some(s) ==> held_below(final(self), label as int, CHUNK * 512 * (t + 1)).len() == s,
            r is Some ==> forall|c: int| 0 <= c < 512 * (t + 1) ==> #[trigger] final(self).list_ok(final(store).id(), label as int, c),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn table_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        label: u16,
        t: u64,
        table: u32,
        sum: u64,
    ) -> Option<u64> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            lemma_narrowed_same(store, marks);
            assert(CHUNK * (512 * t + 0) == CHUNK * 512 * t) by (nonlinear_arith);
            lemma_at_most(|n: int| self.has(l, n), CHUNK * 512 * t);
        }
        let mut sum = sum;
        let mut i: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= ENTRIES,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.root == p0.root,
                self.pages == p0.pages,
                self.pages_ok(id),
                forall|m: int, k: int| 0 <= k < 131072 && m != l ==> #[trigger] self.list_ok(id, m, k) == p0.list_ok(id, m, k),
                forall|m: int, n: int| 0 <= n < 0x1_0000_0000 && m != l ==> #[trigger] self.has(m, n) == p0.has(m, n),
                forall|k: int| #[trigger] self.entry(l, k) == p0.entry(l, k),
                held_below(self, l, CHUNK * (512 * t + i)).len() == sum,
                sum <= CHUNK * (512 * t + i),
                forall|c: int| 0 <= c < 512 * t + i ==> #[trigger] self.list_ok(id, l, c),
            decreases ENTRIES - i,
        ))]
        while i < ENTRIES {
            let c = ENTRIES * t + i;
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(label));
            let e = self.read_entry_in(&*store, table, c);
            let count = e & 0xffff;
            if count == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(count_of(e) == 0) by (bit_vector) requires e & 0xffff == 0;
                    self.lemma_chunk_empty(l, c as int);
                    assert(CHUNK * (512 * t + i + 1) == CHUNK * (c + 1));
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost p1 = *self;
                    assert(count_of(e) == e & 0xffff) by (bit_vector);
                }
                let ok = self.chunk_checked(store, marks, label, c, e);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                }
                if !ok {
                    return None;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_one_list(&p1, id, l, c as int);
                    assert(held_below(self, l, CHUNK * c) =~= held_below(&p1, l, CHUNK * c)) by {
                        assert forall|n: int| 0 <= n < CHUNK * c implies #[trigger] self.has(l, n) == p1.has(l, n) by {
                            assert((n / CHUNK as int) < c);
                        }
                    }
                    let bytes = self.lists@[list_key(l, c as int)].bytes();
                    self.lemma_chunk_held(l, c as int);
                    assert(held_set(e, bytes) =~= marked_below(|y: int| held(e, bytes, y), CHUNK as int));
                    lemma_shift(|n: int| self.has(l, n), |y: int| held(e, bytes, y), CHUNK * c, CHUNK as int);
                    assert(CHUNK * (512 * t + i + 1) == CHUNK * c + CHUNK);
                }
                sum += count;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_at_most(|n: int| self.has(l, n), CHUNK * (512 * t + i + 1));
                self.lemma_same_pages(&p0, id);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(CHUNK * (512 * t + 512) == CHUNK * 512 * (t + 1)) by (nonlinear_arith);
        }
        Some(sum)
    }

    /// Takes the lists and bitmaps of label `label` from `store`'s own bytes, and checks its cell
    /// counts the nodes they hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root == old(self).root,
            final(self).pages == old(self).pages,
            r ==> forall|m: int, k: int| 0 <= k < 131072 && m != label
                ==> #[trigger] final(self).list_ok(final(store).id(), m, k) == old(self).list_ok(old(store).id(), m, k),
            r ==> forall|m: int, n: int| 0 <= n < 0x1_0000_0000 && m != label
                ==> #[trigger] final(self).has(m, n) == old(self).has(m, n),
            r ==> held_below(final(self), label as int, 0x1_0000_0000).len() == final(self).spec_count(label as int),
            r ==> forall|c: int| 0 <= c < 131072 ==> #[trigger] final(self).list_ok(final(store).id(), label as int, c),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn label_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        label: u16,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            lemma_narrowed_same(store, marks);
            assert(held_below(self, l, 0) =~= Set::<int>::empty());
        }
        let dir = self.dir(&*store, u64::from(label) / CELLS);
        let mut sum: u64 = 0;
        let mut t: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                t <= 256,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.root == p0.root,
                self.pages == p0.pages,
                self.pages_ok(id),
                dir == self.dir_id(l / CELLS as int),
                forall|m: int, k: int| 0 <= k < 131072 && m != l ==> #[trigger] self.list_ok(id, m, k) == p0.list_ok(id, m, k),
                forall|m: int, n: int| 0 <= n < 0x1_0000_0000 && m != l ==> #[trigger] self.has(m, n) == p0.has(m, n),
                held_below(self, l, CHUNK * 512 * t).len() == sum,
                forall|c: int| 0 <= c < 512 * t ==> #[trigger] self.list_ok(id, l, c),
            decreases 256 - t,
        ))]
        while t < 256 {
            let table = if dir == 0 {
                0
            } else {
                self.read_table(&*store, dir, label, t)
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_pages(&p0, id);
                assert(table == self.table_id(l, t as int));
            }
            if table == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_table_empty(l, t as int);
                    assert forall|c: int| 0 <= c < 512 * (t + 1) implies #[trigger] self.list_ok(id, l, c) by {
                        if c >= 512 * t {
                            assert(c / 512 == t);
                            assert(self.entry(l, c) == 0);
                        }
                    }
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost p1 = *self;
                }
                let more = self.table_checked(store, marks, label, t, table, sum);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                }
                match more {
                    Some(s) => sum = s,
                    None => return false,
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_pages(&p0, id);
            }
            t += 1;
        }
        let count = self.read_cell(&*store, label, 0);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(CHUNK * 512 * 256 == 0x1_0000_0000);
            assert(self.cell(l, 0) == self.spec_count(l));
        }
        sum == u64::from(count)
    }

    /// Takes every label's lists and bitmaps from `store`'s own bytes, and checks each cell
    /// counts the nodes they hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root == old(self).root,
            final(self).pages == old(self).pages,
            r ==> final(self).wf(final(store)),
            r ==> forall|l: int| 0 <= l < 65536
                ==> #[trigger] held_below(final(self), l, 0x1_0000_0000).len() == final(self).spec_count(l),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn lists_checked<M: Memory>(&mut self, store: &mut Store<M>, marks: &mut Marks) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            lemma_narrowed_same(store, marks);
        }
        let mut label: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                label <= 65536,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.root == p0.root,
                self.pages == p0.pages,
                self.pages_ok(id),
                forall|l: int, c: int| 0 <= l < label && 0 <= c < 131072 ==> #[trigger] self.list_ok(id, l, c),
                forall|l: int| 0 <= l < label ==> #[trigger] held_below(self, l, 0x1_0000_0000).len() == self.spec_count(l),
            decreases 65536 - label,
        ))]
        while label < 65536 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s1 = *store;
                let ghost m1 = *marks;
                let ghost p1 = *self;
            }
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "below 65536; Verus has no `u16::try_from`"
            )]
            let ok = self.label_checked(store, marks, label as u16);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            }
            if !ok {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_pages(&p1, id);
                assert forall|l: int, c: int| 0 <= l < label + 1 && 0 <= c < 131072 implies #[trigger] self.list_ok(id, l, c) by {
                    if l < label {
                        assert(p1.list_ok(id, l, c));
                    }
                }
                assert forall|l: int| 0 <= l < label + 1 implies #[trigger] held_below(self, l, 0x1_0000_0000).len() == self.spec_count(l) by {
                    if l < label {
                        assert(held_below(self, l, 0x1_0000_0000) =~= held_below(&p1, l, 0x1_0000_0000));
                        assert(self.cell(l, 0) == p1.cell(l, 0));
                    }
                }
            }
            label += 1;
        }
        true
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// The page of label `label`'s table `t`, as its cell in `dir` names it, or past [`DIRECT`]
    /// its index page `list` does: `index` is the cell's index page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.dir_id(cell.0 as int / CELLS as int) != 0,
            dir@ == self.pages@[cell.0 as int / CELLS as int].bytes(),
            dir@.len() == PAGE,
            cell.1 == self.cell(cell.0 as int, INDEX as int),
            cell.1 != 0 ==> list@ == self.pages@[index_key(cell.0 as int)].bytes(),
            cell.1 != 0 ==> list@.len() == PAGE,
            t < 256,
        ensures
            r == self.table_id(cell.0 as int, t as int),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs read the cell through `self`"
    )]
    fn table_named(&self, dir: &[u8], list: &[u8], cell: (u16, u32), t: u64) -> u32 {
        let (label, index) = cell;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
        }
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 4096; Verus has no `usize::try_from`"
        )]
        let base = (64 * (u64::from(label) % CELLS)) as usize;
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 4096; Verus has no `usize::try_from`"
        )]
        let table = if t < DIRECT {
            le::u32_at(dir, base + 4 + 4 * t as usize)
        } else if index != 0 {
            le::u32_at(list, 4 * (t - DIRECT) as usize)
        } else {
            0
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if t < DIRECT {
                assert(window(dir@, base + 4 + 4 * t, 4) =~= dir@.subrange(4 * (16 * (l % 64) + 1 + t), 4 * (16 * (l % 64) + 1 + t) + 4));
                assert(table == self.cell(l, 1 + t as int));
            } else if index != 0 {
                assert(window(list@, 4 * (t - DIRECT), 4) =~= list@.subrange(4 * (t - DIRECT), 4 * (t - DIRECT) + 4));
            }
        }
        table
    }

    /// Takes the index page and table pages label `label`'s cell, in its directory page `dir`,
    /// names from `store`'s own bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).dir_id(label as int / CELLS as int) != 0,
            dir@ == old(self).pages@[label as int / CELLS as int].bytes(),
            dir@.len() == PAGE,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).pages_kept(old(self), label as int / CELLS as int, label as int / CELLS as int, label as int, label + 1),
            r ==> final(self).index_ok(final(store).id(), label as int),
            r ==> forall|t: int| 0 <= t < 256 ==> #[trigger] final(self).table_ok(final(store).id(), label as int, t),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn cell_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        label: u16,
        dir: &[u8],
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost d = l / CELLS as int;
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            lemma_narrowed_same(store, marks);
        }
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 4096; Verus has no `usize::try_from`"
        )]
        let base = (64 * (u64::from(label) % CELLS)) as usize;
        let index = le::u32_at(dir, base + 60);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(dir@, base + 60, 4) =~= dir@.subrange(4 * (16 * (l % 64) + 15), 4 * (16 * (l % 64) + 15) + 4));
            assert(index == self.cell(l, INDEX as int));
        }
        let mut list: Vec<u8> = Vec::new();
        if index != 0 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.pages.borrow_mut()), Ghost(index_key(l)));
            let taken = store.set_aside(marks, u64::from(index) * PAGE, PAGE);
            if !taken {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.pages.borrow().tracked_borrow(index_key(l))));
            let read = aside::page_bytes(&*store, u64::from(index) * PAGE);
            list = read;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.pages@[d] == p0.pages@[d]);
            assert(self.cell(l, INDEX as int) == index);
            assert(self.index_ok(id, l));
        }
        let mut t: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                t <= 256,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.pages_kept(&p0, d, d, l, l + 1),
                self.pages@[d] == p0.pages@[d],
                self.dir_id(d) == p0.dir_id(d),
                self.index_ok(id, l),
                self.cell(l, INDEX as int) == index,
                forall|k: int| 0 <= k < 16 ==> #[trigger] self.cell(l, k) == p0.cell(l, k),
                index != 0 ==> list@ == self.pages@[index_key(l)].bytes(),
                forall|u: int| 0 <= u < t ==> #[trigger] self.table_ok(id, l, u),
            decreases 256 - t,
        ))]
        while t < 256 {
            let table = self.table_named(dir, &list, (label, index), t);
            if table != 0 {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost p1 = *self;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(
                    Tracked(self.pages.borrow_mut()),
                    Ghost(table_key(l, t as int))
                );
                let taken = store.set_aside(marks, u64::from(table) * PAGE, PAGE);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                }
                if !taken {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_table_taken(&p1, &p0, id, l, t as int);
                }
            }
            t += 1;
        }
        true
    }

    /// Takes directory `d`'s page, `dir`, and the pages its labels' cells name from `store`'s own
    /// bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            d < 1024,
            dir != 0,
            dir == old(self).dir_id(d as int),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).pages_kept(old(self), d as int, d + 1, 64 * d, 64 * d + 64),
            r ==> final(self).dir_ok(final(store).id(), d as int),
            r ==> forall|l: int| 64 * d <= l < 64 * d + 64 ==> #[trigger] final(self).index_ok(final(store).id(), l),
            r ==> forall|l: int, t: int| 64 * d <= l < 64 * d + 64 && 0 <= t < 256
                ==> #[trigger] final(self).table_ok(final(store).id(), l, t),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn dir_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        d: u64,
        dir: u32,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow_mut()), Ghost(d as int));
        let taken = store.set_aside(marks, u64::from(dir) * PAGE, PAGE);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow().tracked_borrow(d as int)));
        let page = aside::page_bytes(&*store, u64::from(dir) * PAGE);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.pages@[-1] == p0.pages@[-1]);
            assert(self.root_bytes() == p0.root_bytes());
            assert(self.dir_id(d as int) == dir);
            assert(self.dir_ok(id, d as int));
            assert(self.pages_kept(&p0, d as int, d + 1, 64 * d, 64 * d)) by {
                assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, d as int, d + 1, 64 * d, 64 * d)
                    implies self.pages@.contains_key(k) == p0.pages@.contains_key(k) && self.pages@[k] == p0.pages@[k] by {
                }
            }
        }
        let mut j: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= 64,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.pages_kept(&p0, d as int, d + 1, 64 * d, 64 * d + j),
                self.dir_id(d as int) == dir,
                self.dir_ok(id, d as int),
                page@ == self.pages@[d as int].bytes(),
                page@.len() == PAGE,
                forall|l: int| 64 * d <= l < 64 * d + j ==> #[trigger] self.index_ok(id, l),
                forall|l: int, t: int| 64 * d <= l < 64 * d + j && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
            decreases 64 - j,
        ))]
        while j < 64 {
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "below 65536; Verus has no `u16::try_from`"
            )]
            let label = (64 * d + j) as u16;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s1 = *store;
                let ghost m1 = *marks;
                let ghost p1 = *self;
                let ghost l = label as int;
                assert(l / 64 == d);
            }
            let ok = self.cell_checked(store, marks, label, &page);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            }
            if !ok {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_kept_trans(&p1, &p0, (d as int, d as int, l, l + 1), (d as int, d + 1, 64 * d, 64 * d + 64));
                }
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_kept(&p1, id, d as int, d as int, l, l + 1);
                self.lemma_kept_trans(&p1, &p0, (d as int, d as int, l, l + 1), (d as int, d + 1, 64 * d, 64 * d + j + 1));
                assert(self.pages@[d as int] == p1.pages@[d as int]);
                assert forall|m: int| 64 * d <= m < 64 * d + j + 1 implies #[trigger] self.index_ok(id, m) by {
                    if m < l {
                        assert(p1.index_ok(id, m));
                    }
                }
                assert forall|m: int, t: int| 64 * d <= m < 64 * d + j + 1 && 0 <= t < 256 implies #[trigger] self.table_ok(id, m, t) by {
                    if m < l {
                        assert(p1.table_ok(id, m, t));
                    }
                }
            }
            j += 1;
        }
        true
    }

    /// Takes the root page and every page it leads to from `store`'s own bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).slot_ok(old(store).id()),
            old(self).root != 0,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root == old(self).root,
            final(self).lists == old(self).lists,
            r ==> final(self).pages_ok(final(store).id()),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no `is_multiple_of`"
    )]
    fn pages_checked<M: Memory>(&mut self, store: &mut Store<M>, marks: &mut Marks) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
        }
        let root = self.root;
        if root % PAGE != 0 || root >= 0x10_0000_0000_0000 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow_mut()), Ghost(-1int));
        let taken = store.set_aside(marks, root, PAGE);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow().tracked_borrow(-1)));
        let top = aside::page_bytes(&*store, root);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost p1 = *self;
            assert(self.pages@[-2] == p0.pages@[-2]);
            assert(self.slot_ok(id));
            assert(self.root_ok(id));
            assert(self.pages_kept(&p1, 0, 0, 0, 0));
            lemma_narrowed_same(store, marks);
            let ghost s1 = *store;
            let ghost m1 = *marks;
        }
        let mut d: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                d <= 1024,
                narrowed(store, &s1, marks, &m1),
                narrowed(&s1, &s0, &m1, &m0),
                store.id() == id,
                self.pages_kept(&p1, 0, d as int, 0, 64 * d),
                self.root == root,
                self.slot_ok(id),
                self.root_ok(id),
                top@ == self.pages@[-1].bytes(),
                top@.len() == PAGE,
                forall|e: int| 0 <= e < d ==> #[trigger] self.dir_ok(id, e),
                forall|l: int| 0 <= l < 64 * d ==> #[trigger] self.index_ok(id, l),
                forall|l: int, t: int| 0 <= l < 64 * d && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
            decreases 1024 - d,
        ))]
        while d < 1024 {
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "below 4096; Verus has no `usize::try_from`"
            )]
            let dir = le::u32_at(&top, 4 * d as usize);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert(window(top@, 4 * d as int, 4) =~= top@.subrange(4 * d as int, 4 * d + 4));
                assert(dir == self.dir_id(d as int));
                let ghost s2 = *store;
                let ghost m2 = *marks;
                let ghost p2 = *self;
            }
            if dir != 0 {
                let ok = self.dir_checked(store, marks, d, dir);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s2, &s1, marks, &m2, &m1);
                }
                if !ok {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                    }
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_dir_taken(&p2, &p1, id, d as int);
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_kept_trans(self, &p1, (0, d as int, 0, 64 * d), (0, d + 1, 0, 64 * d + 64));
                    self.lemma_dir_none(id, d as int);
                }
            }
            d += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
        }
        true
    }

    /// The postings of a store opened with nothing saved, given the token of their root's slot
    /// in page 0, once every page, list and bitmap is taken from the store's own bytes and each
    /// label's cell counts the nodes it holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(slot): Tracked<Span>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            slot.id() == old(store).id(),
            slot.start() == crate::store::GRAPH_ROOTS,
            slot.bytes().len() == 8,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            r matches Some(p) ==> p.wf(final(store)),
            r matches Some(p) ==> forall|l: int| 0 <= l < 65536
                ==> #[trigger] held_below(&p, l, 0x1_0000_0000).len() == p.spec_count(l),
    ))]
    pub(crate) fn checked<M: Memory>(store: &mut Store<M>, marks: &mut Marks) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let tracked mut pages: Map<int, Span> = Map::tracked_empty();
            pages.tracked_insert(-2, slot);
            let tracked parts = (pages, Map::tracked_empty());
            lemma_narrowed_same(store, marks);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(parts));
        let mut postings = Self::load(&*store);
        if postings.root == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                postings.lemma_none(store);
                assert forall|l: int| 0 <= l < 65536
                    implies #[trigger] held_below(&postings, l, 0x1_0000_0000).len() == postings.spec_count(l) by {
                    assert(held_below(&postings, l, 0x1_0000_0000) =~= Set::<int>::empty());
                }
            }
            return Some(postings);
        }
        if !postings.pages_checked(store, marks) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            let ghost m1 = *marks;
        }
        let ok = postings.lists_checked(store, marks);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
        }
        if ok { Some(postings) } else { None }
    }
}
