//! Checking the columns of a store opened with nothing saved: every page, head and block of
//! values they name is taken from the store's own bytes and held aside, each column's width is
//! one a column has, no column past the last the root page names declared is, and each value a
//! head marks lies between its bounds.

use super::{CELLS, Columns, TOP, number};
#[cfg(verus_keep_ghost)]
use super::{
    be_at, body_key, bounded, floor_at, index_key, table_key, top_key, value_at, values_key,
};
use crate::node::aside;
#[cfg(verus_keep_ghost)]
use crate::node::aside::bit_in;
#[cfg(verus_keep_ghost)]
use crate::node::postings::page_at;
#[cfg(verus_keep_ghost)]
use crate::store::Span;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Class, Marks, PAGE, SLAB_CLASSES, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{lemma_narrowed, lemma_narrowed_same, narrowed};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

#[cfg(verus_keep_ghost)]
verus! {

/// The keys of the pages of directories `dlo` to `dhi` and of the top, index and table pages of
/// columns `lo` to `hi`.
pub(crate) open spec fn touched(k: int, dlo: int, dhi: int, lo: int, hi: int) -> bool {
    ||| dlo <= k < dhi
    ||| top_key(lo) <= k < top_key(hi)
    ||| index_key(lo, 0) <= k < index_key(hi, 0)
    ||| table_key(lo, 0) <= k < table_key(hi, 0)
}

/// The keys of column `c`'s index page `i` and the table pages it names.
pub(crate) open spec fn under(k: int, c: int, i: int) -> bool {
    ||| k == index_key(c, i)
    ||| table_key(c, 1024 * i) <= k < table_key(c, 1024 * i + 1024)
}

/// The keys of the heads and values of blocks `lo` to `hi`, numbered across the columns as
/// [`body_key`] numbers them.
pub(crate) open spec fn blocks(k: int, lo: int, hi: int) -> bool {
    ||| lo <= k < hi
    ||| values_key(0, lo) <= k < values_key(0, hi)
}

/// Whether `head` and `vals`, prefixes of a head and its values, bound the values as
/// [`bounded`] asks of the whole.
proof fn lemma_bounded_prefix(head: Seq<u8>, body: Seq<u8>, some: Seq<u8>, vals: Seq<u8>, w: int)
    requires
        1 <= w <= 16,
        40 + 2 * w <= body.len(),
        head == body.subrange(0, 40 + 2 * w),
        256 * w <= vals.len(),
        some == vals.subrange(0, 256 * w),
        bounded(head, some, w),
    ensures
        bounded(body, vals, w),
{
    assert(head.subrange(40, 40 + w) =~= body.subrange(40, 40 + w));
    assert(head.subrange(40 + w, 40 + 2 * w) =~= body.subrange(40 + w, 40 + 2 * w));
    assert forall|x: int| 0 <= x < 256 && #[trigger] bit_in(body, x) implies {
        &&& be_at(body, floor_at(w), w) <= be_at(vals, value_at(w, x), w)
        &&& be_at(vals, value_at(w, x), w) <= be_at(body, floor_at(w) + w, w)
    } by {
        assert(head[x / 8] == body[x / 8]);
        assert(bit_in(head, x));
        assert(x * w + w <= 256 * w) by (nonlinear_arith)
            requires 0 <= x < 256, 1 <= w <= 16;
        assert(some.subrange(x * w, x * w + w) =~= vals.subrange(x * w, x * w + w));
    }
}

impl Columns {
    /// `self` is `old` but for the heads and values of blocks [`blocks`] names.
    spec fn bodies_kept(&self, old: &Self, lo: int, hi: int) -> bool {
        &&& self.root == old.root
        &&& self.pages@ == old.pages@
        &&& forall|k: int| #![trigger self.bodies@.contains_key(k)] #![trigger self.bodies@[k]] !blocks(k, lo, hi)
            ==> self.bodies@.contains_key(k) == old.bodies@.contains_key(k) && self.bodies@[k] == old.bodies@[k]
    }

    /// Bodies kept are kept over a wider stretch, and one after another.
    proof fn lemma_bodies_trans(&self, mid: &Self, old: &Self, inner: (int, int), outer: (int, int))
        requires
            self.bodies_kept(mid, inner.0, inner.1),
            mid.bodies_kept(old, outer.0, outer.1),
            outer.0 <= inner.0,
            inner.1 <= outer.1,
        ensures
            self.bodies_kept(old, outer.0, outer.1),
    {
        assert forall|k: int| #![trigger self.bodies@.contains_key(k)] #![trigger self.bodies@[k]] !blocks(k, outer.0, outer.1)
            implies self.bodies@.contains_key(k) == old.bodies@.contains_key(k) && self.bodies@[k] == old.bodies@[k] by {
            assert(!blocks(k, inner.0, inner.1));
            assert(mid.bodies@.contains_key(k) == old.bodies@.contains_key(k));
            assert(mid.bodies@[k] == old.bodies@[k]);
        }
    }

    /// What bodies kept keep: every page, and so the widths, entries and what holds of them,
    /// and every block's head and values but those touched.
    proof fn lemma_bodies_kept(&self, old: &Self, id: Loc, lo: int, hi: int)
        requires
            self.bodies_kept(old, lo, hi),
            0 <= lo <= hi <= 0x100_0000_0000,
        ensures
            old.pages_ok(id) ==> self.pages_ok(id),
            old.top_ok() ==> self.top_ok(),
            forall|c: int| #[trigger] self.width_of(c) == old.width_of(c),
            forall|c: int, i: int| #[trigger] self.index_at(c, i) == old.index_at(c, i),
            forall|c: int, t: int| #[trigger] self.table_of(c, t) == old.table_of(c, t),
            forall|c: int, b: int| #[trigger] self.entry(c, b) == old.entry(c, b),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 && !(lo <= body_key(c, b) < hi)
                ==> #[trigger] self.body_ok(id, c, b) == old.body_ok(id, c, b),
    {
        assert(self.root_bytes() == old.root_bytes());
        assert(self.declared_to() == old.declared_to());
        assert forall|d: int| #[trigger] self.dir_id(d) == old.dir_id(d) by {}
        assert forall|c: int, k: int| #[trigger] self.cell(c, k) == old.cell(c, k) by {
            assert(self.dir_id(c / 256) == old.dir_id(c / 256));
        }
        assert forall|c: int| #[trigger] self.width_of(c) == old.width_of(c) by {
            assert(self.cell(c, 0) == old.cell(c, 0));
        }
        assert forall|c: int, i: int| #[trigger] self.index_at(c, i) == old.index_at(c, i) by {
            assert(self.cell(c, 1) == old.cell(c, 1) && self.cell(c, 2) == old.cell(c, 2));
        }
        assert forall|c: int, t: int| #[trigger] self.table_of(c, t) == old.table_of(c, t) by {
            assert(self.index_at(c, t / 1024) == old.index_at(c, t / 1024));
        }
        assert forall|c: int, b: int| #[trigger] self.entry(c, b) == old.entry(c, b) by {
            assert(self.table_of(c, b / 512) == old.table_of(c, b / 512));
        }
        if old.pages_ok(id) {
            assert forall|d: int| 0 <= d < 256 implies #[trigger] self.dir_ok(id, d) by {
                assert(old.dir_ok(id, d));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(id, c) by {
                assert(old.index_ok(id, c));
                assert(self.cell(c, 0) == old.cell(c, 0));
                assert(self.cell(c, 1) == old.cell(c, 1));
                assert(self.cell(c, 2) == old.cell(c, 2));
            }
            assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_page_ok(id, c, i) by {
                assert(old.index_page_ok(id, c, i));
                assert(self.index_at(c, i) == old.index_at(c, i));
            }
            assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] self.table_ok(id, c, t) by {
                assert(old.table_ok(id, c, t));
                assert(self.table_of(c, t) == old.table_of(c, t));
            }
        }
        if old.top_ok() {
            assert forall|c: int| self.declared_to() <= c < 65536 implies #[trigger] self.width_of(c) == 0 by {
                assert(old.width_of(c) == 0);
            }
        }
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 && !(lo <= body_key(c, b) < hi)
            implies #[trigger] self.body_ok(id, c, b) == old.body_ok(id, c, b) by {
            assert(body_key(c, b) < 0x100_0000_0000) by (nonlinear_arith)
                requires 0 <= c < 65536, 0 <= b < 0x100_0000, body_key(c, b) == 0x100_0000 * c + b;
            assert(0 <= body_key(c, b)) by (nonlinear_arith)
                requires 0 <= c, 0 <= b, body_key(c, b) == 0x100_0000 * c + b;
            assert(!blocks(body_key(c, b), lo, hi));
            assert(!blocks(values_key(c, b), lo, hi));
            assert(self.bodies@[body_key(c, b)] == old.bodies@[body_key(c, b)]);
            assert(self.bodies@[values_key(c, b)] == old.bodies@[values_key(c, b)]);
            assert(self.entry(c, b) == old.entry(c, b));
            assert(self.width_of(c) == old.width_of(c));
            assert(self.body(c, b) == old.body(c, b));
            assert(self.vals_entry(c, b) == old.vals_entry(c, b));
            assert(self.vals(c, b) == old.vals(c, b));
        }
    }

    /// The blocks of column `c` whose tables `t0` to `t1` are none have no head.
    proof fn lemma_tables_none(&self, id: Loc, c: int, t0: int, t1: int)
        requires
            forall|t: int| t0 <= t < t1 ==> #[trigger] self.table_of(c, t) == 0,
        ensures
            forall|b: int| 512 * t0 <= b < 512 * t1 ==> #[trigger] self.body_ok(id, c, b),
    {
        assert forall|b: int| 512 * t0 <= b < 512 * t1 implies #[trigger] self.body_ok(id, c, b) by {
            assert(t0 <= b / 512 < t1);
            assert(self.table_of(c, b / 512) == 0);
            assert(self.entry(c, b) == 0);
        }
    }

    /// The blocks under column `c`'s index page `i`, which is none, have no head.
    proof fn lemma_index_none(&self, id: Loc, c: int, i: int)
        requires
            self.index_at(c, i) == 0,
        ensures
            forall|b: int| 0x8_0000 * i <= b < 0x8_0000 * i + 0x8_0000 ==> #[trigger] self.body_ok(id, c, b),
    {
        assert forall|t: int| 1024 * i <= t < 1024 * i + 1024 implies #[trigger] self.table_of(c, t) == 0 by {
            assert(t / 1024 == i);
        }
        self.lemma_tables_none(id, c, 1024 * i, 1024 * i + 1024);
    }

    /// A column without width has no head.
    proof fn lemma_width_none(&self, id: Loc, c: int)
        requires
            self.pages_ok(id),
            0 <= c < 65536,
            self.width_of(c) == 0,
        ensures
            forall|b: int| 0 <= b < 0x100_0000 ==> #[trigger] self.body_ok(id, c, b),
    {
        assert(self.index_ok(id, c));
        assert forall|t: int| 0 <= t < 32768 implies #[trigger] self.table_of(c, t) == 0 by {
            assert(self.index_at(c, t / 1024) == 0);
        }
        self.lemma_tables_none(id, c, 0, 32768);
    }
}

impl Columns {
    /// Whether column `c`'s cell is as [`Self::index_ok`] says, and the column is declared only
    /// below `declared`.
    spec fn declared_ok(&self, id: Loc, c: int, declared: int) -> bool {
        &&& self.index_ok(id, c)
        &&& self.width_of(c) != 0 ==> c < declared
    }

    /// `self` is `old` but for the pages [`touched`] names.
    spec fn pages_kept(&self, old: &Self, dlo: int, dhi: int, lo: int, hi: int) -> bool {
        &&& self.root == old.root
        &&& self.bodies == old.bodies
        &&& forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, dlo, dhi, lo, hi)
            ==> self.pages@.contains_key(k) == old.pages@.contains_key(k) && self.pages@[k] == old.pages@[k]
    }

    /// `self` is `old` but for column `c`'s index page `i` and the table pages it names.
    spec fn index_kept(&self, old: &Self, c: int, i: int) -> bool {
        &&& self.root == old.root
        &&& self.bodies == old.bodies
        &&& forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !under(k, c, i)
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
        assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, outer.0, outer.1, outer.2, outer.3)
            implies self.pages@.contains_key(k) == old.pages@.contains_key(k) && self.pages@[k] == old.pages@[k] by {
            assert(!touched(k, inner.0, inner.1, inner.2, inner.3));
            assert(mid.pages@.contains_key(k) == old.pages@.contains_key(k));
            assert(mid.pages@[k] == old.pages@[k]);
        }
    }

    /// What pages kept keep: the slot, the root, every directory but those touched, and every
    /// column's cell, top, index and table pages whose pages are not.
    proof fn lemma_kept(&self, old: &Self, id: Loc, dlo: int, dhi: int, lo: int, hi: int)
        requires
            self.pages_kept(old, dlo, dhi, lo, hi),
            0 <= dlo <= dhi <= 256,
            0 <= lo <= hi <= 65536,
        ensures
            self.slot_ok(id) == old.slot_ok(id),
            self.root_ok(id) == old.root_ok(id),
            self.declared_to() == old.declared_to(),
            forall|d: int| #[trigger] self.dir_id(d) == old.dir_id(d),
            forall|d: int| 0 <= d < 256 && !(dlo <= d < dhi) ==> #[trigger] self.dir_ok(id, d) == old.dir_ok(id, d),
            forall|c: int, j: int| 0 <= c < 65536 && !(dlo <= (c / 256) < dhi) ==> #[trigger] self.cell(c, j) == old.cell(c, j),
            forall|c: int| 0 <= c < 65536 && !(dlo <= (c / 256) < dhi) && !(lo <= c < hi)
                ==> #[trigger] self.index_ok(id, c) == old.index_ok(id, c),
            forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 && !(dlo <= (c / 256) < dhi) && !(lo <= c < hi)
                ==> #[trigger] self.index_page_ok(id, c, i) == old.index_page_ok(id, c, i),
            forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 && !(dlo <= (c / 256) < dhi) && !(lo <= c < hi)
                ==> #[trigger] self.table_ok(id, c, t) == old.table_ok(id, c, t),
    {
        assert(self.pages@[-1] == old.pages@[-1]);
        assert(self.pages@[-2] == old.pages@[-2]);
        assert(self.root_bytes() == old.root_bytes());
        assert forall|d: int| 0 <= d < 256 && !(dlo <= d < dhi) implies #[trigger] self.dir_ok(id, d) == old.dir_ok(id, d) by {
            assert(self.pages@[d] == old.pages@[d]);
        }
        assert forall|c: int, j: int| 0 <= c < 65536 && !(dlo <= (c / 256) < dhi) implies #[trigger] self.cell(c, j) == old.cell(c, j) by {
            assert(self.pages@[c / 256] == old.pages@[c / 256]);
        }
        assert forall|c: int| 0 <= c < 65536 && !(dlo <= (c / 256) < dhi) && !(lo <= c < hi)
            implies #[trigger] self.index_ok(id, c) == old.index_ok(id, c) by {
            assert(self.pages@[top_key(c)] == old.pages@[top_key(c)]);
            assert(self.cell(c, 0) == old.cell(c, 0));
            assert(self.cell(c, 1) == old.cell(c, 1));
            assert(self.cell(c, 2) == old.cell(c, 2));
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 && !(dlo <= (c / 256) < dhi) && !(lo <= c < hi)
            implies #[trigger] self.index_page_ok(id, c, i) == old.index_page_ok(id, c, i) by {
            assert(self.pages@[top_key(c)] == old.pages@[top_key(c)]);
            assert(self.pages@[index_key(c, i)] == old.pages@[index_key(c, i)]);
            assert(self.cell(c, 1) == old.cell(c, 1));
            assert(self.cell(c, 2) == old.cell(c, 2));
            assert(self.index_at(c, i) == old.index_at(c, i));
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 && !(dlo <= (c / 256) < dhi) && !(lo <= c < hi)
            implies #[trigger] self.table_ok(id, c, t) == old.table_ok(id, c, t) by {
            let i = t / 1024;
            assert(self.pages@[top_key(c)] == old.pages@[top_key(c)]);
            assert(self.pages@[index_key(c, i)] == old.pages@[index_key(c, i)]);
            assert(self.pages@[table_key(c, t)] == old.pages@[table_key(c, t)]);
            assert(self.cell(c, 1) == old.cell(c, 1));
            assert(self.cell(c, 2) == old.cell(c, 2));
            assert(self.index_at(c, i) == old.index_at(c, i));
            assert(self.table_of(c, t) == old.table_of(c, t));
        }
    }

    /// What taking column `c`'s index page `i` and its tables keeps of the column: its cell, its
    /// other index pages, and the tables the others name.
    proof fn lemma_index_kept(&self, old: &Self, id: Loc, c: int, i: int)
        requires
            self.index_kept(old, c, i),
            0 <= c < 65536,
            0 <= i < 32,
        ensures
            self.pages_kept(old, c / 256, c / 256, c, c + 1),
            forall|j: int| #[trigger] self.cell(c, j) == old.cell(c, j),
            self.index_ok(id, c) == old.index_ok(id, c),
            forall|u: int| #[trigger] self.index_at(c, u) == old.index_at(c, u),
            forall|u: int| 0 <= u < 32 && u != i ==> #[trigger] self.index_page_ok(id, c, u) == old.index_page_ok(id, c, u),
            forall|t: int| 0 <= t < 32768 && t / 1024 != i ==> #[trigger] self.table_ok(id, c, t) == old.table_ok(id, c, t),
    {
        assert(self.pages@[-1] == old.pages@[-1]);
        assert(self.root_bytes() == old.root_bytes());
        assert(self.pages@[c / 256] == old.pages@[c / 256]);
        assert(self.pages@[top_key(c)] == old.pages@[top_key(c)]);
        assert forall|j: int| #[trigger] self.cell(c, j) == old.cell(c, j) by {
            assert(self.dir_id(c / 256) == old.dir_id(c / 256));
        }
        assert forall|u: int| #[trigger] self.index_at(c, u) == old.index_at(c, u) by {
            assert(self.cell(c, 1) == old.cell(c, 1));
            assert(self.cell(c, 2) == old.cell(c, 2));
        }
        assert(self.index_ok(id, c) == old.index_ok(id, c)) by {
            assert(self.cell(c, 0) == old.cell(c, 0));
            assert(self.cell(c, 1) == old.cell(c, 1));
            assert(self.cell(c, 2) == old.cell(c, 2));
        }
        assert forall|u: int| 0 <= u < 32 && u != i implies #[trigger] self.index_page_ok(id, c, u) == old.index_page_ok(id, c, u) by {
            assert(self.index_at(c, u) == old.index_at(c, u));
            assert(self.pages@[index_key(c, u)] == old.pages@[index_key(c, u)]);
        }
        assert forall|t: int| 0 <= t < 32768 && t / 1024 != i implies #[trigger] self.table_ok(id, c, t) == old.table_ok(id, c, t) by {
            let u = t / 1024;
            assert(self.index_at(c, u) == old.index_at(c, u));
            assert(self.pages@[index_key(c, u)] == old.pages@[index_key(c, u)]);
            assert(self.pages@[table_key(c, t)] == old.pages@[table_key(c, t)]);
            assert(self.table_of(c, t) == old.table_of(c, t));
        }
        assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, c / 256, c / 256, c, c + 1)
            implies self.pages@.contains_key(k) == old.pages@.contains_key(k) && self.pages@[k] == old.pages@[k] by {
            assert(!under(k, c, i));
        }
    }

    /// The columns of a directory the root does not name have no width, index, top or table page.
    proof fn lemma_dir_none(&self, id: Loc, d: int)
        requires
            0 <= d < 256,
            self.dir_id(d) == 0,
        ensures
            forall|c: int| 256 * d <= c < 256 * d + 256 ==> #[trigger] self.index_ok(id, c) && self.width_of(c) == 0,
            forall|c: int, i: int| 256 * d <= c < 256 * d + 256 && 0 <= i < 32 ==> #[trigger] self.index_page_ok(id, c, i),
            forall|c: int, t: int| 256 * d <= c < 256 * d + 256 && 0 <= t < 32768 ==> #[trigger] self.table_ok(id, c, t),
    {
        assert forall|c: int| 256 * d <= c < 256 * d + 256 implies #[trigger] self.index_ok(id, c) && self.width_of(c) == 0 by {
            assert(c / 256 == d);
            assert(self.cell(c, 0) == 0 && self.cell(c, 1) == 0 && self.cell(c, 2) == 0);
        }
        assert forall|c: int, i: int| 256 * d <= c < 256 * d + 256 && 0 <= i < 32 implies #[trigger] self.index_page_ok(id, c, i) by {
            assert(c / 256 == d);
            assert(self.cell(c, 1) == 0 && self.cell(c, 2) == 0);
        }
        assert forall|c: int, t: int| 256 * d <= c < 256 * d + 256 && 0 <= t < 32768 implies #[trigger] self.table_ok(id, c, t) by {
            assert(c / 256 == d);
            assert(self.cell(c, 1) == 0 && self.cell(c, 2) == 0);
            assert(self.index_at(c, t / 1024) == 0);
        }
    }

    /// Columns each declared only below where the root says hold their cells, and declare none
    /// from there on.
    proof fn lemma_declared(&self, id: Loc)
        requires
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.declared_ok(id, c, self.declared_to() as int),
        ensures
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.index_ok(id, c),
            self.top_ok(),
    {
        assert forall|c: int| self.declared_to() <= c < 65536 implies #[trigger] self.width_of(c) == 0 by {
            assert(self.declared_ok(id, c, self.declared_to() as int));
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(id, c) by {
            assert(self.declared_ok(id, c, self.declared_to() as int));
        }
    }

    /// What taking directory `d`'s page and the pages its columns name keeps, and adds to what
    /// the directories before it gave.
    proof fn lemma_dir_taken(&self, old: &Self, first: &Self, id: Loc, d: int)
        requires
            0 <= d < 256,
            self.pages_kept(old, d, d + 1, 256 * d, 256 * d + 256),
            old.pages_kept(first, 0, d, 0, 256 * d),
            self.dir_ok(id, d),
            forall|c: int| 256 * d <= c < 256 * d + 256
                ==> #[trigger] self.declared_ok(id, c, self.declared_to() as int),
            forall|c: int, i: int| 256 * d <= c < 256 * d + 256 && 0 <= i < 32 ==> #[trigger] self.index_page_ok(id, c, i),
            forall|c: int, t: int| 256 * d <= c < 256 * d + 256 && 0 <= t < 32768 ==> #[trigger] self.table_ok(id, c, t),
            forall|e: int| 0 <= e < d ==> #[trigger] old.dir_ok(id, e),
            forall|c: int| 0 <= c < 256 * d ==> #[trigger] old.declared_ok(id, c, old.declared_to() as int),
            forall|c: int, i: int| 0 <= c < 256 * d && 0 <= i < 32 ==> #[trigger] old.index_page_ok(id, c, i),
            forall|c: int, t: int| 0 <= c < 256 * d && 0 <= t < 32768 ==> #[trigger] old.table_ok(id, c, t),
        ensures
            self.pages_kept(first, 0, d + 1, 0, 256 * d + 256),
            self.slot_ok(id) == old.slot_ok(id),
            self.root_ok(id) == old.root_ok(id),
            self.pages@[-1] == old.pages@[-1],
            self.declared_to() == old.declared_to(),
            forall|e: int| 0 <= e < d + 1 ==> #[trigger] self.dir_ok(id, e),
            forall|c: int| 0 <= c < 256 * d + 256
                ==> #[trigger] self.declared_ok(id, c, self.declared_to() as int),
            forall|c: int, i: int| 0 <= c < 256 * d + 256 && 0 <= i < 32 ==> #[trigger] self.index_page_ok(id, c, i),
            forall|c: int, t: int| 0 <= c < 256 * d + 256 && 0 <= t < 32768 ==> #[trigger] self.table_ok(id, c, t),
    {
        self.lemma_kept(old, id, d, d + 1, 256 * d, 256 * d + 256);
        self.lemma_kept_trans(old, first, (d, d + 1, 256 * d, 256 * d + 256), (0, d + 1, 0, 256 * d + 256));
        assert(!touched(-1, d, d + 1, 256 * d, 256 * d + 256));
        assert(self.pages@[-1] == old.pages@[-1]);
        assert forall|e: int| 0 <= e < d + 1 implies #[trigger] self.dir_ok(id, e) by {
            if e < d {
                assert(old.dir_ok(id, e));
            }
        }
        assert forall|c: int| 0 <= c < 256 * d + 256
            implies #[trigger] self.declared_ok(id, c, self.declared_to() as int) by {
            if c < 256 * d {
                assert(c / 256 < d);
                assert(old.declared_ok(id, c, old.declared_to() as int));
                assert(self.cell(c, 0) == old.cell(c, 0));
            }
        }
        assert forall|c: int, i: int| 0 <= c < 256 * d + 256 && 0 <= i < 32 implies #[trigger] self.index_page_ok(id, c, i) by {
            if c < 256 * d {
                assert(c / 256 < d);
                assert(old.index_page_ok(id, c, i));
            }
        }
        assert forall|c: int, t: int| 0 <= c < 256 * d + 256 && 0 <= t < 32768 implies #[trigger] self.table_ok(id, c, t) by {
            if c < 256 * d {
                assert(c / 256 < d);
                assert(old.table_ok(id, c, t));
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// Takes column `c`'s index page `i`, on page `page`, and the table pages it names from
    /// `store`'s own bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            i < 32,
            page != 0,
            page == old(self).index_at(c as int, i as int),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).index_kept(old(self), c as int, i as int),
            r ==> final(self).index_page_ok(final(store).id(), c as int, i as int),
            r ==> forall|t: int| 1024 * i <= t < 1024 * i + 1024 ==> #[trigger] final(self).table_ok(final(store).id(), c as int, t),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "indices below 4096; Verus has no `usize::try_from`"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the proofs file the tokens under the column and index page"
        )
    )]
    fn index_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        c: u16,
        i: u64,
        page: u32,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            let ghost col = c as int;
            let ghost key = index_key(col, i as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow_mut()), Ghost(key));
        let taken = store.set_aside(marks, u64::from(page) * PAGE, PAGE);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow().tracked_borrow(key)));
        let tables = aside::page_bytes(&*store, u64::from(page) * PAGE);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.index_kept(&p0, col, i as int)) by {
                assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !under(k, col, i as int)
                    implies self.pages@.contains_key(k) == p0.pages@.contains_key(k) && self.pages@[k] == p0.pages@[k] by {}
            }
            self.lemma_index_kept(&p0, id, col, i as int);
            assert(self.index_page_ok(id, col, i as int));
        }
        let mut j: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= 1024,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.index_kept(&p0, col, i as int),
                tables@ == self.pages@[key].bytes(),
                tables@.len() == PAGE,
                self.index_at(col, i as int) == page,
                self.index_page_ok(id, col, i as int),
                forall|t: int| 1024 * i <= t < 1024 * i + j ==> #[trigger] self.table_ok(id, col, t),
            decreases 1024 - j,
        ))]
        while j < 1024 {
            let table = le::u32_at(&tables, 4 * j as usize);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost t = 1024 * i + j;
                assert(window(tables@, 4 * j as int, 4) =~= tables@.subrange(4 * j as int, 4 * j + 4));
                assert(t / 1024 == i && t % 1024 == j);
                assert(table == self.table_of(col, t as int));
            }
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
                    Ghost(table_key(col, t as int))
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
                    assert(self.pages@[key] == p1.pages@[key]);
                    assert(self.pages@[-1] == p1.pages@[-1]);
                    assert(self.pages@[col / 256] == p1.pages@[col / 256]);
                    assert(self.pages@[top_key(col)] == p1.pages@[top_key(col)]);
                    assert(self.root_bytes() == p1.root_bytes());
                    assert(self.cell(col, 1) == p1.cell(col, 1));
                    assert(self.cell(col, 2) == p1.cell(col, 2));
                    assert(self.index_at(col, i as int) == p1.index_at(col, i as int));
                    assert forall|u: int| 1024 * i <= u < 1024 * i + j + 1 implies #[trigger] self.table_ok(id, col, u) by {
                        assert(u / 1024 == i);
                        assert(self.table_of(col, u) == p1.table_of(col, u));
                        if u < t {
                            assert(p1.table_ok(id, col, u));
                            assert(self.pages@[table_key(col, u)] == p1.pages@[table_key(col, u)]);
                        }
                    }
                    assert(self.index_kept(&p0, col, i as int)) by {
                        assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !under(k, col, i as int)
                            implies self.pages@.contains_key(k) == p0.pages@.contains_key(k) && self.pages@[k] == p0.pages@[k] by {
                            assert(p1.pages@.contains_key(k) == p0.pages@.contains_key(k));
                            assert(p1.pages@[k] == p0.pages@[k]);
                        }
                    }
                }
            }
            j += 1;
        }
        true
    }

    /// Takes the top page, index pages and table pages column `c`'s cell, in its directory page
    /// `dir`, names from `store`'s own bytes, and checks its width is one a column has, and that
    /// it is declared only below `declared`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).dir_id(c as int / 256) != 0,
            dir@ == old(self).pages@[c as int / 256].bytes(),
            dir@.len() == PAGE,
            declared == old(self).declared_to(),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).pages_kept(old(self), c as int / 256, c as int / 256, c as int, c + 1),
            r ==> final(self).index_ok(final(store).id(), c as int),
            r ==> final(self).width_of(c as int) != 0 ==> c < declared,
            r ==> forall|i: int| 0 <= i < 32 ==> #[trigger] final(self).index_page_ok(final(store).id(), c as int, i),
            r ==> forall|t: int| 0 <= t < 32768 ==> #[trigger] final(self).table_ok(final(store).id(), c as int, t),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "indices below 4096; Verus has no `usize::try_from`"
    )]
    fn cell_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        c: u16,
        dir: &[u8],
        declared: u32,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost col = c as int;
            let ghost d = col / 256;
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            lemma_narrowed_same(store, marks);
        }
        let base = (16 * (u64::from(c) % CELLS)) as usize;
        let width = le::u32_at(dir, base);
        let index = le::u32_at(dir, base + 4);
        let top = le::u32_at(dir, base + 8);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(dir@, base as int, 4) =~= dir@.subrange(4 * (4 * (col % 256)), 4 * (4 * (col % 256)) + 4));
            assert(window(dir@, base + 4, 4) =~= dir@.subrange(4 * (4 * (col % 256) + 1), 4 * (4 * (col % 256) + 1) + 4));
            assert(window(dir@, base + 8, 4) =~= dir@.subrange(4 * (4 * (col % 256) + 2), 4 * (4 * (col % 256) + 2) + 4));
            assert(width == self.cell(col, 0));
            assert(index == self.cell(col, 1));
            assert(top == self.cell(col, 2));
        }
        if width > 16
            || (width == 0 && (index != 0 || top != 0))
            || (width != 0 && u32::from(c) >= declared)
        {
            return false;
        }
        let mut tops: Vec<u8> = Vec::new();
        if top != 0 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.pages.borrow_mut()), Ghost(top_key(col)));
            let taken = store.set_aside(marks, u64::from(top) * PAGE, PAGE);
            if !taken {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.pages.borrow().tracked_borrow(top_key(col))));
            let read = aside::page_bytes(&*store, u64::from(top) * PAGE);
            tops = read;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.pages@[d] == p0.pages@[d]);
            assert(self.pages@[-1] == p0.pages@[-1]);
            assert(self.root_bytes() == p0.root_bytes());
            assert forall|j: int| #[trigger] self.cell(col, j) == p0.cell(col, j) by {}
            assert(self.index_ok(id, col));
            assert(self.pages_kept(&p0, d, d, col, col + 1)) by {
                assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, d, d, col, col + 1)
                    implies self.pages@.contains_key(k) == p0.pages@.contains_key(k) && self.pages@[k] == p0.pages@[k] by {}
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            let ghost m1 = *marks;
            let ghost p1 = *self;
        }
        let ok = self.indexes_checked(store, marks, c, index, top, &tops);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            self.lemma_kept_trans(&p1, &p0, (d, d, col, col + 1), (d, d, col, col + 1));
            assert(self.pages@[-1] == p0.pages@[-1]);
            assert(self.declared_to() == p0.declared_to());
            assert(self.cell(col, 0) == p0.cell(col, 0));
        }
        ok
    }

    /// Takes column `c`'s index pages, the first `index` and the others as its top page `top`,
    /// whose bytes are `tops`, names them, and the table pages they name.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).index_ok(old(store).id(), c as int),
            index == old(self).index_of(c as int),
            top == old(self).top_of(c as int),
            top != 0 ==> tops@ == old(self).pages@[top_key(c as int)].bytes(),
            top != 0 ==> tops@.len() == PAGE,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).pages_kept(old(self), c as int / 256, c as int / 256, c as int, c + 1),
            forall|j: int| #[trigger] final(self).cell(c as int, j) == old(self).cell(c as int, j),
            final(self).index_ok(final(store).id(), c as int),
            r ==> forall|i: int| 0 <= i < 32 ==> #[trigger] final(self).index_page_ok(final(store).id(), c as int, i),
            r ==> forall|t: int| 0 <= t < 32768 ==> #[trigger] final(self).table_ok(final(store).id(), c as int, t),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "indices below 4096; Verus has no `usize::try_from`"
    )]
    fn indexes_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        c: u16,
        index: u32,
        top: u32,
        tops: &[u8],
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost col = c as int;
            let ghost d = col / 256;
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            lemma_narrowed_same(store, marks);
            assert(self.pages_kept(&p0, d, d, col, col + 1));
        }
        let mut i: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= 32,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.pages_kept(&p0, d, d, col, col + 1),
                forall|j: int| #[trigger] self.cell(col, j) == p0.cell(col, j),
                self.index_ok(id, col),
                top != 0 ==> tops@ == self.pages@[top_key(col)].bytes(),
                top != 0 ==> tops@.len() == PAGE,
                forall|u: int| 0 <= u < i ==> #[trigger] self.index_page_ok(id, col, u),
                forall|t: int| 0 <= t < 1024 * i ==> #[trigger] self.table_ok(id, col, t),
            decreases 32 - i,
        ))]
        while i < 32 {
            let page = if i == 0 {
                index
            } else if top != 0 {
                le::u32_at(tops, 4 * i as usize)
            } else {
                0
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                if i != 0 && top != 0 {
                    assert(window(tops@, 4 * i as int, 4) =~= tops@.subrange(4 * i as int, 4 * i + 4));
                }
                assert(page == self.index_at(col, i as int));
            }
            if page == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|t: int| 0 <= t < 1024 * (i + 1) implies #[trigger] self.table_ok(id, col, t) by {
                        if t >= 1024 * i {
                            assert(t / 1024 == i);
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
                let ok = self.index_checked(store, marks, c, i, page);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                    self.lemma_index_kept(&p1, id, col, i as int);
                    self.lemma_kept_trans(&p1, &p0, (d, d, col, col + 1), (d, d, col, col + 1));
                }
                if !ok {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(!under(top_key(col), col, i as int));
                    assert(self.pages@[top_key(col)] == p1.pages@[top_key(col)]);
                    assert forall|u: int| 0 <= u < i + 1 implies #[trigger] self.index_page_ok(id, col, u) by {
                        if u < i {
                            assert(p1.index_page_ok(id, col, u));
                        }
                    }
                    assert forall|t: int| 0 <= t < 1024 * (i + 1) implies #[trigger] self.table_ok(id, col, t) by {
                        if t < 1024 * i {
                            assert(t / 1024 != i);
                            assert(p1.table_ok(id, col, t));
                        }
                    }
                }
            }
            i += 1;
        }
        true
    }

    /// Takes directory `d`'s page, `dir`, and the pages each of its columns' cells names from
    /// `store`'s own bytes, checking each cell as [`Self::cell_checked`] does.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            d < 256,
            dir != 0,
            dir == old(self).dir_id(d as int),
            declared == old(self).declared_to(),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).pages_kept(old(self), d as int, d + 1, 256 * d, 256 * d + 256),
            r ==> final(self).dir_ok(final(store).id(), d as int),
            r ==> forall|c: int| 256 * d <= c < 256 * d + 256
                ==> #[trigger] final(self).declared_ok(final(store).id(), c, declared as int),
            r ==> forall|c: int, i: int| 256 * d <= c < 256 * d + 256 && 0 <= i < 32
                ==> #[trigger] final(self).index_page_ok(final(store).id(), c, i),
            r ==> forall|c: int, t: int| 256 * d <= c < 256 * d + 256 && 0 <= t < 32768
                ==> #[trigger] final(self).table_ok(final(store).id(), c, t),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "below 65536; Verus has no `u16::try_from`"
    )]
    fn dir_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        d: u64,
        dir: u32,
        declared: u32,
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
            assert(self.declared_to() == declared);
            assert(self.dir_ok(id, d as int));
            assert(self.pages_kept(&p0, d as int, d + 1, 256 * d, 256 * d)) by {
                assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, d as int, d + 1, 256 * d, 256 * d)
                    implies self.pages@.contains_key(k) == p0.pages@.contains_key(k) && self.pages@[k] == p0.pages@[k] by {
                }
            }
        }
        let mut j: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= 256,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.pages_kept(&p0, d as int, d + 1, 256 * d, 256 * d + j),
                self.dir_id(d as int) == dir,
                self.declared_to() == declared,
                self.dir_ok(id, d as int),
                page@ == self.pages@[d as int].bytes(),
                page@.len() == PAGE,
                forall|c: int| 256 * d <= c < 256 * d + j
                    ==> #[trigger] self.declared_ok(id, c, declared as int),
                forall|c: int, i: int| 256 * d <= c < 256 * d + j && 0 <= i < 32 ==> #[trigger] self.index_page_ok(id, c, i),
                forall|c: int, t: int| 256 * d <= c < 256 * d + j && 0 <= t < 32768 ==> #[trigger] self.table_ok(id, c, t),
            decreases 256 - j,
        ))]
        while j < 256 {
            let column = (256 * d + j) as u16;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s1 = *store;
                let ghost m1 = *marks;
                let ghost p1 = *self;
                let ghost l = column as int;
                assert(l / 256 == d);
            }
            let ok = self.cell_checked(store, marks, column, &page, declared);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            }
            if !ok {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_kept_trans(&p1, &p0, (d as int, d as int, l, l + 1), (d as int, d + 1, 256 * d, 256 * d + 256));
                }
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_kept(&p1, id, d as int, d as int, l, l + 1);
                self.lemma_kept_trans(&p1, &p0, (d as int, d as int, l, l + 1), (d as int, d + 1, 256 * d, 256 * d + j + 1));
                assert(self.pages@[d as int] == p1.pages@[d as int]);
                assert forall|m: int| 256 * d <= m < 256 * d + j + 1
                    implies #[trigger] self.declared_ok(id, m, declared as int) by {
                    if m < l {
                        assert(p1.declared_ok(id, m, declared as int));
                        assert(self.cell(m, 0) == p1.cell(m, 0));
                    }
                }
                assert forall|m: int, i: int| 256 * d <= m < 256 * d + j + 1 && 0 <= i < 32
                    implies #[trigger] self.index_page_ok(id, m, i) by {
                    if m < l {
                        assert(p1.index_page_ok(id, m, i));
                    }
                }
                assert forall|m: int, t: int| 256 * d <= m < 256 * d + j + 1 && 0 <= t < 32768
                    implies #[trigger] self.table_ok(id, m, t) by {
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
            old(self).root_of() != 0,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root_of() == old(self).root_of(),
            final(self).bodies == old(self).bodies,
            r ==> final(self).pages_ok(final(store).id()),
            r ==> final(self).top_ok(),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no `is_multiple_of`"
    )]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "indices below 4096; Verus has no `usize::try_from`"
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
        let declared = le::u32_at(&top, 4 * TOP as usize);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost p1 = *self;
            assert(self.pages@[-2] == p0.pages@[-2]);
            assert(self.slot_ok(id));
            assert(self.root_ok(id));
            assert(window(top@, 1024, 4) =~= top@.subrange(1024int, 1028int));
            assert(declared == self.declared_to());
            assert(self.pages_kept(&p1, 0, 0, 0, 0));
            lemma_narrowed_same(store, marks);
            let ghost s1 = *store;
            let ghost m1 = *marks;
        }
        let mut d: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                d <= 256,
                narrowed(store, &s1, marks, &m1),
                narrowed(&s1, &s0, &m1, &m0),
                store.id() == id,
                self.pages_kept(&p1, 0, d as int, 0, 256 * d),
                self.root == root,
                self.bodies == p0.bodies,
                self.slot_ok(id),
                self.root_ok(id),
                self.declared_to() == declared,
                top@ == self.pages@[-1].bytes(),
                top@.len() == PAGE,
                forall|e: int| 0 <= e < d ==> #[trigger] self.dir_ok(id, e),
                forall|c: int| 0 <= c < 256 * d
                    ==> #[trigger] self.declared_ok(id, c, self.declared_to() as int),
                forall|c: int, i: int| 0 <= c < 256 * d && 0 <= i < 32 ==> #[trigger] self.index_page_ok(id, c, i),
                forall|c: int, t: int| 0 <= c < 256 * d && 0 <= t < 32768 ==> #[trigger] self.table_ok(id, c, t),
            decreases 256 - d,
        ))]
        while d < CELLS {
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
                let ok = self.dir_checked(store, marks, d, dir, declared);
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
                    self.lemma_kept(&p2, id, d as int, d + 1, 256 * d, 256 * d + 256);
                    self.lemma_dir_taken(&p2, &p1, id, d as int);
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_kept_trans(self, &p1, (0, d as int, 0, 256 * d), (0, d + 1, 0, 256 * d + 256));
                    self.lemma_dir_none(id, d as int);
                }
            }
            d += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            self.lemma_declared(id);
        }
        true
    }
}

/// Whether each value of `vals`, 256 of `width` bytes, that `head`'s bitmap marks lies between
/// the bounds `head` keeps past its bitmap and values' entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= width <= 16,
        head@.len() == 40 + 2 * width,
        vals@.len() == 256 * width,
    ensures
        r ==> bounded(head@, vals@, width as int),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    reason = "below 4096 (proved); Verus has no `usize::try_from`, and proves the index in bounds"
)]
fn values_bounded(head: &[u8], vals: &[u8], width: u64) -> bool {
    let (_, bounds) = head.split_at(40);
    let (floor, ceiling) = bounds.split_at(width as usize);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(floor@ =~= head@.subrange(40, 40 + width));
        assert(ceiling@ =~= head@.subrange(40 + width, 40 + 2 * width));
    }
    let (floor, ceiling) = (number(floor), number(ceiling));
    let mut x: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            x <= 256,
            floor == be_at(head@, floor_at(width as int), width as int),
            ceiling == be_at(head@, floor_at(width as int) + width, width as int),
            forall|y: int| 0 <= y < x && #[trigger] bit_in(head@, y) ==> {
                &&& be_at(head@, floor_at(width as int), width as int) <= be_at(vals@, value_at(width as int, y), width as int)
                &&& be_at(vals@, value_at(width as int, y), width as int) <= be_at(head@, floor_at(width as int) + width, width as int)
            },
        decreases 256 - x,
    ))]
    while x < 256 {
        let b = head[(x / 8) as usize];
        let s = (x % 8) as u8;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bit_in(head@, x as int) == ((b >> s) & 1 == 1));
        }
        if (b >> s) & 1 == 1 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(x * width + width <= 256 * width) by (nonlinear_arith)
                    requires x < 256, 1 <= width <= 16;
            }
            let (_, rest) = vals.split_at((x * width) as usize);
            let (value, _) = rest.split_at(width as usize);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(value@ =~= vals@.subrange(x * width, x * width + width));
            }
            let v = number(value);
            if v < floor || v > ceiling {
                return false;
            }
        }
        x += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// Takes column `c`'s head of block `b`, its entry `e`, and the values the head names from
    /// `store`'s own bytes, and checks each value the head marks lies between its bounds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            b < 0x100_0000,
            e != 0,
            e == old(self).entry(c as int, b as int),
            width == old(self).width_of(c as int),
            1 <= width <= 16,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).bodies_kept(old(self), body_key(c as int, b as int), body_key(c as int, b as int) + 1),
            r ==> final(self).body_ok(final(store).id(), c as int, b as int),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "four bits, and below 4096 (proved); Verus has no `u8::try_from` or `usize::try_from`"
    )]
    #[expect(
        clippy::manual_is_multiple_of,
        clippy::manual_range_contains,
        reason = "Verus has no specification of `is_multiple_of` or `Range::contains`"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the proofs file the tokens under the column and block"
        )
    )]
    fn block_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        c: u16,
        b: u64,
        e: u64,
        width: u64,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            let ghost key = body_key(c as int, b as int);
            lemma_narrowed_same(store, marks);
        }
        let Some(kind) = Class::of((e % 16) as u8) else {
            return false;
        };
        let size = kind.bytes();
        let at = e - e % 16;
        if at < PAGE
            || at >= 0x10_0000_0000_0000
            || (e % 16 == u64::from(SLAB_CLASSES) && at % PAGE != 0)
            || 40 + 2 * width > size
        {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow_mut()), Ghost(key));
        let taken = store.set_aside(marks, at, size);
        if !taken {
            return false;
        }
        let mut room = [0; 72];
        let (head, _) = room.split_at_mut((40 + 2 * width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
        store.read_aside(at, head);
        let ve = le::u64_at(head, 32);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost body = self.bodies@[key].bytes();
            assert(head@ =~= body.subrange(0, 40 + 2 * width));
            assert(window(head@, 32, 8) =~= body.subrange(32, 40));
            let ghost s1 = *store;
            let ghost m1 = *marks;
        }
        let Some(kind) = Class::of((ve % 16) as u8) else {
            return false;
        };
        let size = kind.bytes();
        let from = ve - ve % 16;
        if from < PAGE
            || from >= 0x10_0000_0000_0000
            || (ve % 16 == u64::from(SLAB_CLASSES) && from % PAGE != 0)
            || 256 * width > size
        {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Tracked(self.bodies.borrow_mut()),
            Ghost(values_key(c as int, b as int))
        );
        let taken = store.set_aside(marks, from, size);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
        }
        if !taken {
            return false;
        }
        let mut room = [0; 4096];
        let (vals, _) = room.split_at_mut((256 * width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.bodies
                .borrow()
                .tracked_borrow(values_key(c as int, b as int))
        ));
        store.read_aside(from, vals);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(vals@ =~= self.bodies@[values_key(c as int, b as int)].bytes().subrange(0, 256 * width));
            assert(body_key(c as int, b as int) != values_key(c as int, b as int));
            assert(self.bodies_kept(&p0, key, key + 1)) by {
                assert forall|k: int| #![trigger self.bodies@.contains_key(k)] #![trigger self.bodies@[k]] !blocks(k, key, key + 1)
                    implies self.bodies@.contains_key(k) == p0.bodies@.contains_key(k) && self.bodies@[k] == p0.bodies@[k] by {}
            }
            self.lemma_bodies_kept(&p0, id, key, key + 1);
            assert(self.body(c as int, b as int) == body);
            assert(self.vals_entry(c as int, b as int) == ve);
        }
        let ok = values_bounded(head, vals, width);
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                lemma_bounded_prefix(head@, body, vals@, self.vals(c as int, b as int), width as int);
            }
        }
        ok
    }

    /// Takes the heads and values of column `c`'s blocks table page `t`, `table`, names, as
    /// [`Self::block_checked`] does.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            t < 32768,
            table != 0,
            table == old(self).table_of(c as int, t as int),
            width == old(self).width_of(c as int),
            1 <= width <= 16,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).bodies_kept(old(self), body_key(c as int, 512 * t), body_key(c as int, 512 * t + 512)),
            r ==> forall|b: int| 512 * t <= b < 512 * t + 512 ==> #[trigger] final(self).body_ok(final(store).id(), c as int, b),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn table_bodies<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        c: u16,
        t: u64,
        table: u32,
        width: u64,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            let ghost col = c as int;
            let ghost lo = body_key(col, 512 * t);
            let ghost hi = body_key(col, 512 * t + 512);
            lemma_narrowed_same(store, marks);
            assert(self.bodies_kept(&p0, lo, lo));
        }
        let mut k: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= 512,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.bodies_kept(&p0, lo, body_key(col, 512 * t + k)),
                self.pages_ok(id),
                table == self.table_of(col, t as int),
                width == self.width_of(col),
                forall|b: int| 512 * t <= b < 512 * t + k ==> #[trigger] self.body_ok(id, col, b),
            decreases 512 - k,
        ))]
        while k < 512 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(c), Ghost(t as int));
            let e = self.read_entry(store, table, k);
            if e != 0 {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost p1 = *self;
                    let ghost g = body_key(col, 512 * t + k);
                }
                let ok = self.block_checked(store, marks, c, 512 * t + k, e, width);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                    self.lemma_bodies_trans(&p1, &p0, (g, g + 1), (lo, g + 1));
                }
                if !ok {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_bodies_trans(self, &p0, (lo, g + 1), (lo, hi));
                    }
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_bodies_kept(&p1, id, g, g + 1);
                    assert forall|b: int| 512 * t <= b < 512 * t + k + 1 implies #[trigger] self.body_ok(id, col, b) by {
                        if b < 512 * t + k {
                            assert(p1.body_ok(id, col, b));
                        }
                    }
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(self.body_ok(id, col, 512 * t + k));
                }
            }
            k += 1;
        }
        true
    }

    /// Takes the heads and values of column `c`'s blocks under its index page `i`, `index`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            i < 32,
            index != 0,
            index == old(self).index_at(c as int, i as int),
            width == old(self).width_of(c as int),
            1 <= width <= 16,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).bodies_kept(old(self), body_key(c as int, 0x8_0000 * i), body_key(c as int, 0x8_0000 * i + 0x8_0000)),
            r ==> forall|b: int| 0x8_0000 * i <= b < 0x8_0000 * i + 0x8_0000 ==> #[trigger] final(self).body_ok(final(store).id(), c as int, b),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn index_bodies<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        c: u16,
        i: u64,
        index: u32,
        width: u64,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            let ghost col = c as int;
            let ghost lo = body_key(col, 0x8_0000 * i);
            let ghost hi = body_key(col, 0x8_0000 * i + 0x8_0000);
            lemma_narrowed_same(store, marks);
            assert(self.bodies_kept(&p0, lo, lo));
        }
        let mut j: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= 1024,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.bodies_kept(&p0, lo, body_key(col, 0x8_0000 * i + 512 * j)),
                self.pages_ok(id),
                index == self.index_at(col, i as int),
                width == self.width_of(col),
                forall|b: int| 0x8_0000 * i <= b < 0x8_0000 * i + 512 * j ==> #[trigger] self.body_ok(id, col, b),
            decreases 1024 - j,
        ))]
        while j < 1024 {
            let t = 1024 * i + j;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(t / 1024 == i);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(c));
            let table = self.table(store, index, t);
            if table != 0 {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost p1 = *self;
                    let ghost g = body_key(col, 512 * t);
                }
                let ok = self.table_bodies(store, marks, c, t, table, width);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                    self.lemma_bodies_trans(&p1, &p0, (g, g + 512), (lo, g + 512));
                }
                if !ok {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_bodies_trans(self, &p0, (lo, g + 512), (lo, hi));
                    }
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_bodies_kept(&p1, id, g, g + 512);
                    assert forall|b: int| 0x8_0000 * i <= b < 0x8_0000 * i + 512 * (j + 1) implies #[trigger] self.body_ok(id, col, b) by {
                        if b < 0x8_0000 * i + 512 * j {
                            assert(p1.body_ok(id, col, b));
                        }
                    }
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_tables_none(id, col, t as int, t + 1);
                }
            }
            j += 1;
        }
        true
    }

    /// Takes the heads and values of column `c`'s blocks, its width `width`, its first index
    /// page `index` and its top page `top`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            width == old(self).width_of(c as int),
            1 <= width <= 16,
            index == old(self).index_of(c as int),
            top == old(self).top_of(c as int),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).bodies_kept(old(self), body_key(c as int, 0), body_key(c as int, 0x100_0000)),
            r ==> forall|b: int| 0 <= b < 0x100_0000 ==> #[trigger] final(self).body_ok(final(store).id(), c as int, b),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::let_and_return,
        reason = "`proof_with!` gives the ghost column only to a `let`"
    )]
    fn column_bodies<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        c: u16,
        width: u64,
        index: u32,
        top: u32,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            let ghost col = c as int;
            let ghost lo = body_key(col, 0);
            let ghost hi = body_key(col, 0x100_0000);
            lemma_narrowed_same(store, marks);
            assert(self.bodies_kept(&p0, lo, lo));
        }
        let mut i: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= 32,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.bodies_kept(&p0, lo, body_key(col, 0x8_0000 * i)),
                self.pages_ok(id),
                width == self.width_of(col),
                index == self.index_of(col),
                top == self.top_of(col),
                forall|b: int| 0 <= b < 0x8_0000 * i ==> #[trigger] self.body_ok(id, col, b),
            decreases 32 - i,
        ))]
        while i < 32 {
            let page = if i == 0 {
                index
            } else {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(c));
                let page = self.index_in(store, top, i);
                page
            };
            if page != 0 {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost p1 = *self;
                    let ghost g = body_key(col, 0x8_0000 * i);
                }
                let ok = self.index_bodies(store, marks, c, i, page, width);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                    self.lemma_bodies_trans(&p1, &p0, (g, g + 0x8_0000), (lo, g + 0x8_0000));
                }
                if !ok {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_bodies_trans(self, &p0, (lo, g + 0x8_0000), (lo, hi));
                    }
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_bodies_kept(&p1, id, g, g + 0x8_0000);
                    assert forall|b: int| 0 <= b < 0x8_0000 * (i + 1) implies #[trigger] self.body_ok(id, col, b) by {
                        if b < 0x8_0000 * i {
                            assert(p1.body_ok(id, col, b));
                        }
                    }
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_index_none(id, col, i as int);
                }
            }
            i += 1;
        }
        true
    }

    /// Takes the heads and values of every column's blocks, once the pages are taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            old(self).top_ok(),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root_of() == old(self).root_of(),
            r ==> final(self).held(final(store).id()),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn bodies_checked<M: Memory>(&mut self, store: &mut Store<M>, marks: &mut Marks) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            lemma_narrowed_same(store, marks);
            assert(self.bodies_kept(&p0, 0, 0));
        }
        let mut c: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= 65536,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.bodies_kept(&p0, 0, body_key(c as int, 0)),
                self.pages_ok(id),
                self.top_ok(),
                forall|d: int, b: int| 0 <= d < c && 0 <= b < 0x100_0000 ==> #[trigger] self.body_ok(id, d, b),
            decreases 65536 - c,
        ))]
        while c < 65536 {
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "below 65536; Verus has no `u16::try_from`"
            )]
            let column = c as u16;
            let dir = self.dir(store, column);
            let width = if dir == 0 {
                0
            } else {
                self.read_cell(store, dir, column, 0)
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                if dir == 0 {
                    assert(self.cell(c as int, 0) == 0);
                }
                assert(self.index_ok(id, c as int));
            }
            if width == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_width_none(id, c as int);
                }
            } else {
                let (index, top) = self.read_pages(store, dir, column);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost p1 = *self;
                    let ghost g = body_key(c as int, 0);
                }
                let ok = self.column_bodies(store, marks, column, u64::from(width), index, top);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                }
                if !ok {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_bodies_trans(&p1, &p0, (g, g + 0x100_0000), (0, g + 0x100_0000));
                    self.lemma_bodies_kept(&p1, id, g, g + 0x100_0000);
                    assert forall|d: int, b: int| 0 <= d < c + 1 && 0 <= b < 0x100_0000 implies #[trigger] self.body_ok(id, d, b) by {
                        if d < c {
                            assert(p1.body_ok(id, d, b));
                            assert(body_key(d, b) < g) by (nonlinear_arith)
                                requires 0 <= d < c, 0 <= b < 0x100_0000, body_key(d, b) == 0x100_0000 * d + b, g == 0x100_0000 * c;
                        }
                    }
                }
            }
            c += 1;
        }
        true
    }

    /// The columns of a store opened with nothing saved, given the token of their root's slot
    /// in page 0, once every page, head and block of values is taken from the store's own bytes
    /// and each value lies between its head's bounds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(slot): Tracked<Span>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            slot.id() == old(store).id(),
            slot.start() == crate::store::GRAPH_ROOTS + 8,
            slot.bytes().len() == 8,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            r matches Some(c) ==> c.wf(final(store)),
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
        let mut columns = Self::load(&*store);
        if columns.root == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                columns.lemma_none(store);
            }
            return Some(columns);
        }
        if !columns.pages_checked(store, marks) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            let ghost m1 = *marks;
        }
        let ok = columns.bodies_checked(store, marks);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
        }
        if ok { Some(columns) } else { None }
    }
}
