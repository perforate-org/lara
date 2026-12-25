//! Checking the columns of a store opened with nothing saved: every page, head and block of
//! values they name is taken from the store's own bytes and held aside, each column's width is
//! one a column has, no column past the last the root page names declared is, and each value a
//! head marks lies between its bounds.

use super::{CELLS, Columns, MAX_COLUMN_WIDTH, TOP};
#[cfg(verus_keep_ghost)]
use super::{
    be_at, body_key, bounded, floor_at, index_key, table_key, top_key, value_at, values_key,
};
use crate::node::aside;
#[cfg(verus_keep_ghost)]
use crate::node::aside::{
    bit_in, held_from, held_left, joined, lemma_held_from, lemma_held_page, lemma_held_took,
    lemma_joined, lemma_took_trans, took_within, within,
};
#[cfg(verus_keep_ghost)]
use crate::node::postings::page_at;
#[cfg(verus_keep_ghost)]
use crate::store::Span;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Marks, PAGE, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{agrees, lemma_narrowed, lemma_narrowed_same, narrowed};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

mod bodies;
mod values;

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

impl Columns {
    /// The tokens the columns hold but their root's slot's, as [`joined`] keys them.
    pub(crate) closed spec fn held_tokens(&self) -> Map<(int, int), Span> {
        joined(self.pages@, self.bodies@)
    }

    /// The tokens held are the parts' but the root's slot's.
    pub(crate) proof fn lemma_held_tokens(&self)
        ensures
            self.held_tokens() == joined(self.parts().0, self.parts().1),
    {
    }

    /// Columns `kept` that hold their root's slot and every token apart and free, of authority
    /// `id`, can be taken by columns checked from nothing.
    pub(crate) proof fn lemma_left_for(kept: &Self, slot: Span, id: Loc, marks: Marks, contents: Seq<u8>)
        requires
            held_from(kept.parts(), slot, marks, contents),
            kept.held(id),
        ensures
            Self::left_for(kept, slot, id, marks, contents),
    {
    }

    /// Whether columns checked so far, with marks `marks`, can take what the columns `kept` hold:
    /// the same root, what they hold where and as [`held_left`] says, and `kept` holds, of
    /// authority `id`, every page and body it names.
    pub(crate) closed spec fn left_of(&self, kept: &Self, id: Loc, marks: Marks, contents: Seq<u8>) -> bool {
        &&& self.root == kept.root
        &&& held_left((self.pages@, self.bodies@), (kept.pages@, kept.bodies@), marks, contents)
        &&& kept.held(id)
    }

    /// Whether columns `kept` could be taken by columns checked from nothing, with marks `marks`,
    /// given the token `slot` of their root's slot.
    pub(crate) closed spec fn left_for(kept: &Self, slot: Span, id: Loc, marks: Marks, contents: Seq<u8>) -> bool {
        &&& held_from((kept.pages@, kept.bodies@), slot, marks, contents)
        &&& kept.held(id)
    }

    /// The columns, which hold over `old`'s pages just more of directory `d` and its columns, hold
    /// none past them where `old` held none from them on.
    proof fn lemma_past_dir(&self, old: &Self, d: int)
        requires
            0 <= d < 256,
            old.fresh(d, 256, 256 * d, 65536),
            self.pages_kept(old, d, d + 1, 256 * d, 256 * d + 256),
        ensures
            self.fresh(d + 1, 256, 256 * d + 256, 65536),
    {
        assert forall|k: int| #[trigger] touched(k, d + 1, 256, 256 * d + 256, 65536) implies !self.pages@.contains_key(k) by {
            assert(touched(k, d, 256, 256 * d, 65536));
            assert(!touched(k, d, d + 1, 256 * d, 256 * d + 256));
        }
    }

    /// Holding none of the pages [`touched`] names, the columns hold none of those of fewer
    /// directories and columns.
    proof fn lemma_fresh_within(&self, wide: (int, int, int, int), narrow: (int, int, int, int))
        requires
            self.fresh(wide.0, wide.1, wide.2, wide.3),
            wide.0 <= narrow.0,
            narrow.1 <= wide.1,
            wide.2 <= narrow.2,
            narrow.3 <= wide.3,
        ensures
            self.fresh(narrow.0, narrow.1, narrow.2, narrow.3),
    {
        assert forall|k: int| #[trigger] touched(k, narrow.0, narrow.1, narrow.2, narrow.3) implies !self.pages@.contains_key(k) by {
            assert(touched(k, wide.0, wide.1, wide.2, wide.3));
        }
    }

    /// The columns hold none of the pages [`touched`] names.
    spec fn fresh(&self, dlo: int, dhi: int, lo: int, hi: int) -> bool {
        forall|k: int| #[trigger] touched(k, dlo, dhi, lo, hi) ==> !self.pages@.contains_key(k)
    }

    /// Columns of `kept`'s root that hold the root page where `kept` does name the same
    /// directories and declare as many columns.
    proof fn lemma_dirs_alike(&self, kept: &Self)
        requires
            self.root == kept.root,
            within(self.pages@, kept.pages@),
            self.root != 0 ==> self.pages@.contains_key(-1),
        ensures
            forall|d: int| #[trigger] self.dir_id(d) == kept.dir_id(d),
            self.declared_to() == kept.declared_to(),
    {
        if self.root != 0 {
            assert(self.root_bytes() == kept.root_bytes());
        }
    }

    /// ... and, holding column `c`'s directory page where `kept` does, the same cell; holding its
    /// top page too, the same index pages.
    proof fn lemma_cells_alike(&self, kept: &Self, c: int)
        requires
            self.root == kept.root,
            within(self.pages@, kept.pages@),
            self.root != 0 ==> self.pages@.contains_key(-1),
            self.dir_id(c / 256) != 0 ==> self.pages@.contains_key(c / 256),
        ensures
            forall|k: int| #[trigger] self.cell(c, k) == kept.cell(c, k),
            (self.top_of(c) != 0 ==> self.pages@.contains_key(top_key(c)))
                ==> forall|i: int| #[trigger] self.index_at(c, i) == kept.index_at(c, i),
    {
        self.lemma_dirs_alike(kept);
        assert forall|k: int| #[trigger] self.cell(c, k) == kept.cell(c, k) by {
            assert(self.dir_id(c / 256) == kept.dir_id(c / 256));
        }
        assert forall|i: int| (self.top_of(c) != 0 ==> self.pages@.contains_key(top_key(c)))
            implies #[trigger] self.index_at(c, i) == kept.index_at(c, i) by {
            assert(self.cell(c, 1) == kept.cell(c, 1));
            assert(self.cell(c, 2) == kept.cell(c, 2));
        }
    }

    /// ... and, holding column `c`'s index page `i` too, the same tables under it.
    proof fn lemma_tables_alike(&self, kept: &Self, c: int, i: int)
        requires
            forall|u: int| #[trigger] self.index_at(c, u) == kept.index_at(c, u),
            within(self.pages@, kept.pages@),
            self.index_at(c, i) != 0 ==> self.pages@.contains_key(index_key(c, i)),
        ensures
            forall|t: int| t / 1024 == i ==> #[trigger] self.table_of(c, t) == kept.table_of(c, t),
    {
        assert forall|t: int| t / 1024 == i implies #[trigger] self.table_of(c, t) == kept.table_of(c, t) by {
            assert(self.index_at(c, i) == kept.index_at(c, i));
        }
    }

    /// Columns of `kept`'s root holding every page they name where `kept` does read what `kept`
    /// does: the same widths, kinds, index and table pages, and entries.
    proof fn lemma_read_alike(&self, kept: &Self, id: Loc)
        requires
            self.root == kept.root,
            within(self.pages@, kept.pages@),
            self.pages_ok(id),
        ensures
            self.declared_to() == kept.declared_to(),
            forall|c: int, k: int| 0 <= c < 65536 ==> #[trigger] self.cell(c, k) == kept.cell(c, k),
            forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 ==> #[trigger] self.index_at(c, i) == kept.index_at(c, i),
            forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 ==> #[trigger] self.table_of(c, t) == kept.table_of(c, t),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] self.entry(c, b) == kept.entry(c, b),
    {
        self.lemma_dirs_alike(kept);
        assert forall|c: int, k: int| 0 <= c < 65536 implies #[trigger] self.cell(c, k) == kept.cell(c, k) by {
            assert(self.dir_ok(id, c / 256));
            self.lemma_cells_alike(kept, c);
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_at(c, i) == kept.index_at(c, i) by {
            assert(self.dir_ok(id, c / 256));
            assert(self.index_ok(id, c));
            self.lemma_cells_alike(kept, c);
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] self.table_of(c, t) == kept.table_of(c, t) by {
            assert(self.dir_ok(id, c / 256));
            assert(self.index_ok(id, c));
            self.lemma_cells_alike(kept, c);
            assert(self.index_page_ok(id, c, t / 1024));
            self.lemma_tables_alike(kept, c, t / 1024);
        }
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.entry(c, b) == kept.entry(c, b) by {
            assert(self.table_of(c, b / 512) == kept.table_of(c, b / 512));
            assert(self.table_ok(id, c, b / 512));
        }
    }

    /// Whether column `c`'s cell is as [`Self::index_ok`] says, and the column is declared only
    /// below `declared`.
    spec fn declared_ok(&self, id: Loc, c: int, declared: int) -> bool {
        &&& self.index_ok(id, c)
        &&& self.width_of(c) != 0 ==> c < declared
    }

    /// `self` is `old` but for the pages [`touched`] names.
    spec fn pages_kept(&self, old: &Self, dlo: int, dhi: int, lo: int, hi: int) -> bool {
        &&& self.root == old.root
        &&& self.copies == old.copies
        &&& self.bodies == old.bodies
        &&& forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, dlo, dhi, lo, hi)
            ==> self.pages@.contains_key(k) == old.pages@.contains_key(k) && self.pages@[k] == old.pages@[k]
    }

    /// `self` is `old` but for column `c`'s index page `i` and the table pages it names.
    spec fn index_kept(&self, old: &Self, c: int, i: int) -> bool {
        &&& self.root == old.root
        &&& self.copies == old.copies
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
            self.fresh(d, 256, 256 * d, 65536) ==> self.fresh(d + 1, 256, 256 * d + 256, 65536),
    {
        if self.fresh(d, 256, 256 * d, 65536) {
            self.lemma_fresh_within((d, 256, 256 * d, 65536), (d + 1, 256, 256 * d + 256, 65536));
        }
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            agrees(old(store).owned(), contents),
            i < 32,
            page != 0,
            page == old(self).index_at(c as int, i as int),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).index_kept(old(self), c as int, i as int),
            r ==> final(self).index_page_ok(final(store).id(), c as int, i as int),
            r ==> forall|t: int| 1024 * i <= t < 1024 * i + 1024 ==> #[trigger] final(self).table_ok(final(store).id(), c as int, t),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && (forall|u: int| #[trigger] old(self).index_at(c as int, u) == kept.index_at(c as int, u))
                && (forall|k: int| #[trigger] under(k, c as int, i as int) ==> !old(self).pages@.contains_key(k)) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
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
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the check takes what was saved"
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
            let ghost left = p0.left_of(&kept, id, m0, contents)
                && (forall|u: int| #[trigger] p0.index_at(col, u) == kept.index_at(col, u))
                && (forall|k: int| #[trigger] under(k, col, i as int) ==> !p0.pages@.contains_key(k));
            if left {
                assert(kept.index_page_ok(id, col, i as int));
                assert(under(key, col, i as int));
                lemma_held_page((p0.pages@, p0.bodies@), (kept.pages@, kept.bodies@), m0, contents, key, page * PAGE);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow_mut()), Ghost(key));
        let taken = store.set_aside(marks, u64::from(page) * PAGE, PAGE);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                lemma_joined(self.pages@, self.bodies@);
                lemma_joined(kept.pages@, kept.bodies@);
                lemma_held_took((p0.pages@, p0.bodies@), (self.pages@, self.bodies@), (kept.pages@, kept.bodies@), (m0, *marks), contents, s0.owned(), (0int, key));
            }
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
            if left {
                assert forall|u: int| 0 <= u < 1024 implies !#[trigger] self.pages@.contains_key(table_key(col, 1024 * i + u)) by {
                    assert(under(table_key(col, 1024 * i + u), col, i as int));
                }
            }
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> forall|u: int| j <= u < 1024 ==> !#[trigger] self.pages@.contains_key(table_key(col, 1024 * i + u)),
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
                    if left {
                        self.lemma_index_kept(&p0, id, col, i as int);
                        self.lemma_tables_alike(&kept, col, i as int);
                        assert(kept.table_ok(id, col, t as int));
                        lemma_held_page((self.pages@, self.bodies@), (kept.pages@, kept.bodies@), *marks, contents, table_key(col, t as int), table * PAGE);
                    }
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
                    if left {
                        lemma_joined(self.pages@, self.bodies@);
                        lemma_held_took((p1.pages@, p1.bodies@), (self.pages@, self.bodies@), (kept.pages@, kept.bodies@), (m1, *marks), contents, s1.owned(), (0int, table_key(col, t as int)));
                        lemma_took_trans(m0, m1, *marks, kept.held_tokens());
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            agrees(old(store).owned(), contents),
            old(self).root_ok(old(store).id()),
            old(self).dir_ok(old(store).id(), c as int / 256),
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
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).fresh(c as int / 256, c as int / 256, c as int, c + 1) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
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
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.fresh(d, d, col, col + 1);
            lemma_narrowed_same(store, marks);
            if left {
                p0.lemma_dirs_alike(&kept);
                p0.lemma_cells_alike(&kept, col);
                assert(kept.index_ok(id, col));
                assert(kept.width_of(col) != 0 ==> col < kept.declared_to());
                assert(touched(top_key(col), d, d, col, col + 1));
            }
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
        let wrong = if width == 0 {
            index != 0 || top != 0
        } else {
            width > u32::from(MAX_COLUMN_WIDTH) || u32::from(c) >= declared
        };
        if wrong {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left && top != 0 {
                lemma_held_page((p0.pages@, p0.bodies@), (kept.pages@, kept.bodies@), m0, contents, top_key(col), top * PAGE);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow_mut()), Ghost(top_key(col)));
        let held = aside::page_aside(store, marks, top);
        let Some(tops) = held else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if left && top != 0 {
                lemma_joined(self.pages@, self.bodies@);
                lemma_joined(kept.pages@, kept.bodies@);
                lemma_held_took((p0.pages@, p0.bodies@), (self.pages@, self.bodies@), (kept.pages@, kept.bodies@), (m0, *marks), contents, s0.owned(), (0int, top_key(col)));
            }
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
            if left {
                p1.lemma_cells_alike(&kept, col);
                assert forall|u: int, k: int| 0 <= u < 32 && #[trigger] under(k, col, u) implies !p1.pages@.contains_key(k) by {
                    assert(touched(k, d, d, col, col + 1));
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(kept), Ghost(contents));
        let ok = self.indexes_checked(store, marks, c, (index, top), &tops);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            if left {
                lemma_took_trans(m0, m1, *marks, kept.held_tokens());
            }
            self.lemma_kept_trans(&p1, &p0, (d, d, col, col + 1), (d, d, col, col + 1));
            assert(self.pages@[-1] == p0.pages@[-1]);
            assert(self.declared_to() == p0.declared_to());
            assert(self.cell(col, 0) == p0.cell(col, 0));
        }
        ok
    }

    /// Takes column `c`'s index pages, the first `pages.0` and the others as its top page `pages.1`,
    /// whose bytes are `tops`, names them, and the table pages they name.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            agrees(old(store).owned(), contents),
            old(self).index_ok(old(store).id(), c as int),
            pages.0 == old(self).index_of(c as int),
            pages.1 == old(self).top_of(c as int),
            pages.1 != 0 ==> tops@ == old(self).pages@[top_key(c as int)].bytes(),
            pages.1 != 0 ==> tops@.len() == PAGE,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).pages_kept(old(self), c as int / 256, c as int / 256, c as int, c + 1),
            forall|j: int| #[trigger] final(self).cell(c as int, j) == old(self).cell(c as int, j),
            final(self).index_ok(final(store).id(), c as int),
            r ==> forall|i: int| 0 <= i < 32 ==> #[trigger] final(self).index_page_ok(final(store).id(), c as int, i),
            r ==> forall|t: int| 0 <= t < 32768 ==> #[trigger] final(self).table_ok(final(store).id(), c as int, t),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && (forall|u: int| #[trigger] old(self).index_at(c as int, u) == kept.index_at(c as int, u))
                && (forall|u: int, k: int| 0 <= u < 32 && #[trigger] under(k, c as int, u) ==> !old(self).pages@.contains_key(k)) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "indices below 4096; Verus has no `usize::try_from`"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the check takes what was saved"
    )]
    fn indexes_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        c: u16,
        pages: (u32, u32),
        tops: &[u8],
    ) -> bool {
        let (index, top) = pages;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost col = c as int;
            let ghost d = col / 256;
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            let ghost left = p0.left_of(&kept, id, m0, contents)
                && (forall|u: int| #[trigger] p0.index_at(col, u) == kept.index_at(col, u))
                && (forall|u: int, k: int| 0 <= u < 32 && #[trigger] under(k, col, u) ==> !p0.pages@.contains_key(k));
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> forall|u: int| #[trigger] self.index_at(col, u) == kept.index_at(col, u),
                left ==> forall|u: int, k: int| i <= u < 32 && #[trigger] under(k, col, u) ==> !self.pages@.contains_key(k),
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
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(kept), Ghost(contents));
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
                    if left {
                        lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                        assert forall|u: int| #[trigger] self.index_at(col, u) == kept.index_at(col, u) by {
                            assert(self.index_at(col, u) == p1.index_at(col, u));
                        }
                        assert forall|u: int, k: int| i + 1 <= u < 32 && #[trigger] under(k, col, u)
                            implies !self.pages@.contains_key(k) by {
                            assert(!under(k, col, i as int));
                        }
                    }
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            agrees(old(store).owned(), contents),
            old(self).root_ok(old(store).id()),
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
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).fresh(d as int, d + 1, 256 * d, 256 * d + 256) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "below 65536; Verus has no `u16::try_from`"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the check takes what was saved"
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
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.fresh(d as int, d + 1, 256 * d, 256 * d + 256);
            if left {
                p0.lemma_dirs_alike(&kept);
                assert(kept.dir_ok(id, d as int));
                assert(touched(d as int, d as int, d + 1, 256 * d, 256 * d + 256));
                lemma_held_page((p0.pages@, p0.bodies@), (kept.pages@, kept.bodies@), m0, contents, d as int, dir * PAGE);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow_mut()), Ghost(d as int));
        let taken = store.set_aside(marks, u64::from(dir) * PAGE, PAGE);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                lemma_joined(self.pages@, self.bodies@);
                lemma_joined(kept.pages@, kept.bodies@);
                lemma_held_took((p0.pages@, p0.bodies@), (self.pages@, self.bodies@), (kept.pages@, kept.bodies@), (m0, *marks), contents, s0.owned(), (0int, d as int));
                assert forall|k: int| #[trigger] touched(k, d as int, d as int, 256 * d, 256 * d + 256) implies !self.pages@.contains_key(k) by {
                    assert(touched(k, d as int, d + 1, 256 * d, 256 * d + 256));
                }
            }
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
            assert(self.root_ok(id));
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
                self.root_ok(id),
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.fresh(d as int, d as int, 256 * d + j, 256 * d + 256),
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
                if left {
                    self.lemma_fresh_within((d as int, d as int, 256 * d + j, 256 * d + 256), (d as int, d as int, l, l + 1));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(kept), Ghost(contents));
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
                assert(self.pages@[-1] == p1.pages@[-1]);
                if left {
                    lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                    assert forall|k: int| #[trigger] touched(k, d as int, d as int, l + 1, 256 * d + 256) implies !self.pages@.contains_key(k) by {
                        assert(!touched(k, d as int, d as int, l, l + 1));
                        assert(touched(k, d as int, d as int, 256 * d + j, 256 * d + 256));
                    }
                }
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            agrees(old(store).owned(), contents),
            old(self).slot_ok(old(store).id()),
            old(self).root_of() != 0,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root_of() == old(self).root_of(),
            final(self).copies == old(self).copies,
            final(self).bodies == old(self).bodies,
            r ==> final(self).pages_ok(final(store).id()),
            r ==> final(self).top_ok(),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && (forall|k: int| #[trigger] old(self).pages@.contains_key(k) ==> k == -2) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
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
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the check takes what was saved"
    )]
    fn pages_checked<M: Memory>(&mut self, store: &mut Store<M>, marks: &mut Marks) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            let ghost left = p0.left_of(&kept, id, m0, contents)
                && (forall|k: int| #[trigger] p0.pages@.contains_key(k) ==> k == -2);
            if left {
                assert(kept.root_ok(id));
                lemma_held_page((p0.pages@, p0.bodies@), (kept.pages@, kept.bodies@), m0, contents, -1, kept.root as int);
            }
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
        proof! {
            if left {
                lemma_joined(self.pages@, self.bodies@);
                lemma_joined(kept.pages@, kept.bodies@);
                lemma_held_took((p0.pages@, p0.bodies@), (self.pages@, self.bodies@), (kept.pages@, kept.bodies@), (m0, *marks), contents, s0.owned(), (0int, -1int));
                assert forall|k: int| #[trigger] touched(k, 0, 256, 0, 65536) implies !self.pages@.contains_key(k) by {
                    assert(k != -1 && k != -2);
                    assert(self.pages@.contains_key(k) ==> p0.pages@.contains_key(k));
                }
            }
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
            assert(left ==> self.fresh(0, 256, 0, 65536));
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.fresh(d as int, 256, 256 * d, 65536),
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
                #[cfg(verus_keep_ghost)]
                proof! {
                    if left {
                        self.lemma_fresh_within((d as int, 256, 256 * d, 65536), (d as int, d + 1, 256 * d, 256 * d + 256));
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(kept), Ghost(contents));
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
                    if left {
                        lemma_took_trans(m0, m2, *marks, kept.held_tokens());
                        self.lemma_past_dir(&p2, d as int);
                    }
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// The columns of a store opened with nothing saved, given the token of their root's slot
    /// in page 0, once every page, head and block of values is taken from the store's own bytes
    /// and each value lies between its head's bounds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(slot): Tracked<Span>, Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            agrees(old(store).owned(), contents),
            slot.id() == old(store).id(),
            slot.start() == crate::store::GRAPH_ROOTS + 8,
            slot.bytes().len() == 8,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            r matches Some(c) ==> c.wf(final(store)) && c.copied(),
            Self::left_for(&kept, slot, old(store).id(), *old(marks), contents) ==> {
                &&& r matches Some(c) && c.left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    pub(crate) fn checked<M: Memory>(store: &mut Store<M>, marks: &mut Marks) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let tracked mut pages: Map<int, Span> = Map::tracked_empty();
            pages.tracked_insert(-2, slot);
            let ghost given = slot;
            let tracked parts = (pages, Map::tracked_empty());
            lemma_narrowed_same(store, marks);
            assert(parts.0.dom() =~= Set::empty().insert(-2));
            assert(parts.1.dom() =~= Set::<int>::empty());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(parts));
        let mut columns = Self::load(&*store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = s0.id();
            let ghost left = Self::left_for(&kept, given, id, m0, contents);
            if left {
                assert(kept.slot_ok(id));
                lemma_held_from((columns.pages@, columns.bodies@), (kept.pages@, kept.bodies@), m0, contents);
                assert(columns.left_of(&kept, id, m0, contents));
            }
        }
        if columns.root == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                columns.lemma_none(store);
                columns.lemma_uncopied();
            }
            return Some(columns);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(kept), Ghost(contents));
        let taken = columns.pages_checked(store, marks);
        if !taken {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            let ghost m1 = *marks;
            assert(columns.bodies_fresh(0, 0x100_0000_0000));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(kept), Ghost(contents));
        let ok = columns.bodies_checked(store, marks);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            if left {
                lemma_took_trans(m0, m1, *marks, kept.held_tokens());
            }
        }
        if ok {
            columns.fill(store);
            Some(columns)
        } else {
            None
        }
    }
}
