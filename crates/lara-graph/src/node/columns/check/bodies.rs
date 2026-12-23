//! Checking the heads and values of the columns' blocks, for [`super`]: each is taken from the
//! store's own bytes and held aside, and each value a head marks lies between its bounds.

use super::super::{BLOCK, Columns, FLOOR, HALF, ONE_PAGE, WIDE_FLOOR};
#[cfg(verus_keep_ghost)]
use super::super::{
    at_of, be_at, body_key, bounded, extent_as, floor_at, halved, joined_values, seconds_key,
    stretch, value_at, values_key,
};
#[cfg(verus_keep_ghost)]
use super::values::lemma_bounded_prefix;
#[cfg(not(verus_keep_ghost))]
use super::values::values_bounded;
#[cfg(verus_keep_ghost)]
use super::values::{_VERUS_VERIFIED_values_bounded, values_bounded};
#[cfg(verus_keep_ghost)]
use crate::node::aside::{
    bit_in, lemma_held_free, lemma_held_took, lemma_joined, lemma_took_trans, took_within,
};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Class, Marks, PAGE, SLAB_CLASSES, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{agrees, lemma_narrowed, lemma_narrowed_same, narrowed};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

#[cfg(verus_keep_ghost)]
verus! {

/// The keys of the heads and values of blocks `lo` to `hi`, numbered across the columns as
/// [`body_key`] numbers them.
pub(crate) open spec fn blocks(k: int, lo: int, hi: int) -> bool {
    ||| lo <= k < hi
    ||| values_key(0, lo) <= k < values_key(0, hi)
    ||| seconds_key(0, lo) <= k < seconds_key(0, hi)
}

impl Columns {
    /// `self` is `old` but for the heads and values of blocks [`blocks`] names.
    spec fn bodies_kept(&self, old: &Self, lo: int, hi: int) -> bool {
        &&& self.root == old.root
        &&& self.pages@ == old.pages@
        &&& forall|k: int| #![trigger self.bodies@.contains_key(k)] #![trigger self.bodies@[k]] !blocks(k, lo, hi)
            ==> self.bodies@.contains_key(k) == old.bodies@.contains_key(k) && self.bodies@[k] == old.bodies@[k]
    }

    /// The columns hold no head or values of the blocks [`blocks`] names.
    pub(super) open spec fn bodies_fresh(&self, lo: int, hi: int) -> bool {
        forall|k: int| #[trigger] blocks(k, lo, hi) ==> !self.bodies@.contains_key(k)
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
            assert(!blocks(seconds_key(c, b), lo, hi));
            assert(self.bodies@.contains_key(seconds_key(c, b)) == old.bodies@.contains_key(seconds_key(c, b)));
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

} // verus!

/// Where the extent entry `e` names starts and how many bytes it has, if it is one of a class
/// the store has, past page 0 and below the offsets entries reach, and has room for `need`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some((at, size)) ==> at == at_of(e) && extent_as(e, size as int) && need <= size,
        forall|len: int| extent_as(e, len) && need <= len ==> r is Some,
))]
#[expect(
    clippy::as_conversions,
    reason = "four bits; Verus has no `u8::try_from`"
)]
#[expect(
    clippy::manual_is_multiple_of,
    clippy::manual_range_contains,
    reason = "Verus has no specification of `is_multiple_of` or `Range::contains`"
)]
fn extent(e: u64, need: u64) -> Option<(u64, u64)> {
    let kind = Class::of((e % 16) as u8)?;
    let size = kind.bytes();
    let at = e - e % 16;
    if at < PAGE
        || at >= 0x10_0000_0000_0000
        || (e % 16 == u64::from(SLAB_CLASSES) && at % PAGE != 0)
        || need > size
    {
        return None;
    }
    Some((at, size))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// Takes the extent entry `e` names, with room for `need` bytes, from `store`'s own bytes;
    /// where it starts, or `None` when it is none the columns can hold. The proofs file its token
    /// under `key`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>, Ghost(key): Ghost<int>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            agrees(old(store).owned(), contents),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root == old(self).root,
            final(self).pages@ == old(self).pages@,
            forall|k: int| #![trigger final(self).bodies@.contains_key(k)] #![trigger final(self).bodies@[k]] k != key
                ==> final(self).bodies@.contains_key(k) == old(self).bodies@.contains_key(k)
                    && final(self).bodies@[k] == old(self).bodies@[k],
            r matches Some(at) ==> {
                &&& at == at_of(e)
                &&& final(self).bodies@.contains_key(key)
                &&& final(self).bodies@[key].id() == final(store).id()
                &&& final(self).bodies@[key].start() == at
                &&& extent_as(e, final(self).bodies@[key].bytes().len() as int)
                &&& need <= final(self).bodies@[key].bytes().len()
            },
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && !old(self).bodies@.contains_key(key)
                && kept.bodies@.contains_key(key)
                && kept.bodies@[key].id() == old(store).id()
                && kept.bodies@[key].start() == at_of(e)
                && extent_as(e, kept.bodies@[key].bytes().len() as int)
                && need <= kept.bodies@[key].bytes().len() ==> {
                &&& r is Some
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
                &&& final(self).bodies@[key].bytes() == kept.bodies@[key].bytes()
            },
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            clippy::needless_pass_by_ref_mut,
            reason = "the proofs file the token in `self`"
        )
    )]
    fn extent_taken<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        e: u64,
        need: u64,
    ) -> Option<u64> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (id, s0, m0, p0) = (store.id(), *store, *marks, *self);
            lemma_narrowed_same(store, marks);
            let ghost left = p0.left_of(&kept, id, m0, contents) && !p0.bodies@.contains_key(key)
                && kept.bodies@.contains_key(key) && kept.bodies@[key].id() == id && kept.bodies@[key].start() == at_of(e)
                && extent_as(e, kept.bodies@[key].bytes().len() as int) && need <= kept.bodies@[key].bytes().len();
            if left {
                lemma_joined(p0.pages@, p0.bodies@);
                lemma_joined(kept.pages@, kept.bodies@);
                lemma_held_free((p0.pages@, p0.bodies@), (kept.pages@, kept.bodies@), m0, contents, (1int, key));
            }
        }
        let (at, size) = extent(e, need)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow_mut()), Ghost(key));
        let taken = store.set_aside(marks, at, size);
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                lemma_joined(self.pages@, self.bodies@);
                lemma_held_took((p0.pages@, p0.bodies@), (self.pages@, self.bodies@), (kept.pages@, kept.bodies@), (m0, *marks), contents, s0.owned(), (1int, key));
            }
        }
        if taken { Some(at) } else { None }
    }

    /// Takes column `col.0`'s head of block `b`, its entry `e`, and the values the head names from
    /// `store`'s own bytes, and checks each value the head marks lies between its bounds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            agrees(old(store).owned(), contents),
            b < 0x100_0000,
            e != 0,
            e == old(self).entry(col.0 as int, b as int),
            col.1 == old(self).width_of(col.0 as int),
            1 <= col.1 <= 32,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).bodies_kept(old(self), body_key(col.0 as int, b as int), body_key(col.0 as int, b as int) + 1),
            r ==> final(self).body_ok(final(store).id(), col.0 as int, b as int),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).bodies_fresh(body_key(col.0 as int, b as int), body_key(col.0 as int, b as int) + 1) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "below 4096 (proved); Verus has no `usize::try_from`"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "the proofs file the tokens under the column and block"
        )
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the check takes what was saved"
    )]
    fn block_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        col: (u16, u64),
        b: u64,
        e: u64,
    ) -> bool {
        let (c, width) = col;
        let (floor, each) = if width > ONE_PAGE {
            (WIDE_FLOOR, HALF)
        } else {
            (FLOOR, BLOCK)
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (id, s0, m0, p0) = (store.id(), *store, *marks, *self);
            let ghost (cc, bb, w) = (c as int, b as int, width as int);
            let ghost key = body_key(cc, bb);
            let ghost vkey = values_key(cc, bb);
            let ghost skey = seconds_key(cc, bb);
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.bodies_fresh(key, key + 1);
            assert(key < 0x100_0000_0000 ==> key != vkey && key != skey && vkey != skey);
            assert(blocks(key, key, key + 1) && blocks(vkey, key, key + 1) && blocks(skey, key, key + 1));
            assert(each * width <= 4096) by (nonlinear_arith)
                requires (width <= 16 && each == 256) || (width <= 32 && each == 128);
            if left {
                p0.lemma_read_alike(&kept, id);
                assert(kept.body_ok(id, cc, bb));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(kept), Ghost(contents), Ghost(key));
        let taken = self.extent_taken(store, marks, e, floor + 2 * width);
        let Some(at) = taken else {
            return false;
        };
        let mut room = [0; 112];
        let (head, _) = room.split_at_mut((floor + 2 * width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
        store.read_aside(at, head);
        let first = le::u64_at(head, 32);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost body = self.bodies@[key].bytes();
            assert(head@ =~= body.subrange(0, floor + 2 * width));
            assert(window(head@, 32, 8) =~= body.subrange(32, 40));
            let ghost (s1, m1) = (*store, *marks);
            if left {
                assert(self.body(cc, bb) == kept.body(cc, bb));
                assert(first == kept.vals_entry(cc, bb));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(kept), Ghost(contents), Ghost(vkey));
        let taken = self.extent_taken(store, marks, first, each * width);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            if left {
                lemma_took_trans(m0, m1, *marks, kept.held_tokens());
            }
        }
        let Some(from) = taken else {
            return false;
        };
        let mut room = [0; 4096];
        let (vals, _) = room.split_at_mut((each * width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(vkey)));
        store.read_aside(from, vals);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost one = vals@;
            assert(one =~= self.bodies@[vkey].bytes().subrange(0, stretch(w) * w));
            self.lemma_bodies_kept(&p0, id, key, key + 1);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(stretch(w)));
        let ok = values_bounded(head, vals, width, 0);
        if width <= ONE_PAGE {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.body(cc, bb) == body);
                assert(self.vals_entry(cc, bb) == first);
                lemma_bounded_prefix(head@, body, one, one, self.first(cc, bb), self.second(cc, bb), w);
                if left {
                    assert(self.vals(cc, bb) == kept.vals(cc, bb));
                }
            }
            return ok;
        }
        let second = le::u64_at(head, 40);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(window(head@, 40, 8) =~= body.subrange(40, 48));
            let ghost (s2, m2) = (*store, *marks);
            if left {
                assert(kept.second_ok(id, cc, bb, w));
                assert(second == kept.second_entry(cc, bb));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(kept), Ghost(contents), Ghost(skey));
        let taken = self.extent_taken(store, marks, second, HALF * width);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s2, &s0, marks, &m2, &m0);
            if left {
                lemma_took_trans(m0, m2, *marks, kept.held_tokens());
            }
        }
        let Some(from) = taken else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(skey)));
        store.read_aside(from, vals);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(vals@ =~= self.bodies@[skey].bytes().subrange(0, stretch(w) * w));
            self.lemma_bodies_kept(&p0, id, key, key + 1);
            assert(self.body(cc, bb) == body);
            assert(self.vals_entry(cc, bb) == first);
            assert(self.second_entry(cc, bb) == second);
            lemma_bounded_prefix(head@, body, one, vals@, self.first(cc, bb), self.second(cc, bb), w);
            if left {
                assert(self.first(cc, bb) == kept.first(cc, bb));
                assert(self.second(cc, bb) == kept.second(cc, bb));
                assert(self.vals(cc, bb) == kept.vals(cc, bb));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(256int));
        let rest_ok = values_bounded(head, vals, width, HALF);
        ok && rest_ok
    }

    /// Takes the heads and values of column `col.0`'s blocks table page `page.0`, `page.1`,
    /// names, as [`Self::block_checked`] does.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            agrees(old(store).owned(), contents),
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            page.0 < 32768,
            page.1 != 0,
            page.1 == old(self).table_of(col.0 as int, page.0 as int),
            col.1 == old(self).width_of(col.0 as int),
            1 <= col.1 <= 32,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).bodies_kept(old(self), body_key(col.0 as int, 512 * page.0), body_key(col.0 as int, 512 * page.0 + 512)),
            r ==> forall|b: int| 512 * page.0 <= b < 512 * page.0 + 512 ==> #[trigger] final(self).body_ok(final(store).id(), col.0 as int, b),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).bodies_fresh(body_key(col.0 as int, 512 * page.0), body_key(col.0 as int, 512 * page.0 + 512)) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn table_bodies<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        col: (u16, u64),
        page: (u64, u32),
    ) -> bool {
        let ((c, width), (t, table)) = (col, page);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (id, s0, m0, p0) = (store.id(), *store, *marks, *self);
            let ghost col = c as int;
            let ghost (lo, hi) = (body_key(col, 512 * t), body_key(col, 512 * t + 512));
            lemma_narrowed_same(store, marks);
            assert(self.bodies_kept(&p0, lo, lo));
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.bodies_fresh(lo, hi);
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.bodies_fresh(body_key(col, 512 * t + k), hi),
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
                    if left {
                        assert forall|j: int| #[trigger] blocks(j, g, g + 1) implies !self.bodies@.contains_key(j) by {
                            assert(blocks(j, g, hi));
                        }
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(kept), Ghost(contents));
                let ok = self.block_checked(store, marks, (c, width), 512 * t + k, e);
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
                    if left {
                        lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                        assert forall|j: int| #[trigger] blocks(j, g + 1, hi) implies !self.bodies@.contains_key(j) by {
                            assert(blocks(j, g, hi));
                            assert(!blocks(j, g, g + 1));
                        }
                    }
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
                    if left {
                        let g = body_key(col, 512 * t + k);
                        assert forall|j: int| #[trigger] blocks(j, g + 1, hi) implies !self.bodies@.contains_key(j) by {
                            assert(blocks(j, g, hi));
                        }
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(body_key(col, 512 * t + k + 1) == body_key(col, 512 * t + k) + 1);
                if left {
                    assert(self.bodies_fresh(body_key(col, 512 * t + k) + 1, hi));
                }
            }
            k += 1;
        }
        true
    }

    /// Takes the heads and values of column `col.0`'s blocks under its index page `i`, `index`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            agrees(old(store).owned(), contents),
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            i < 32,
            index != 0,
            index == old(self).index_at(col.0 as int, i as int),
            col.1 == old(self).width_of(col.0 as int),
            1 <= col.1 <= 32,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).bodies_kept(old(self), body_key(col.0 as int, 0x8_0000 * i), body_key(col.0 as int, 0x8_0000 * i + 0x8_0000)),
            r ==> forall|b: int| 0x8_0000 * i <= b < 0x8_0000 * i + 0x8_0000 ==> #[trigger] final(self).body_ok(final(store).id(), col.0 as int, b),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).bodies_fresh(body_key(col.0 as int, 0x8_0000 * i), body_key(col.0 as int, 0x8_0000 * i + 0x8_0000)) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn index_bodies<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        col: (u16, u64),
        i: u64,
        index: u32,
    ) -> bool {
        let (c, width) = col;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (id, s0, m0, p0) = (store.id(), *store, *marks, *self);
            let ghost col = c as int;
            let ghost (lo, hi) = (body_key(col, 0x8_0000 * i), body_key(col, 0x8_0000 * i + 0x8_0000));
            lemma_narrowed_same(store, marks);
            assert(self.bodies_kept(&p0, lo, lo));
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.bodies_fresh(lo, hi);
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.bodies_fresh(body_key(col, 0x8_0000 * i + 512 * j), hi),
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
                    if left {
                        assert(g == body_key(col, 0x8_0000 * i + 512 * j));
                        assert forall|x: int| #[trigger] blocks(x, g, g + 512) implies !self.bodies@.contains_key(x) by {
                            assert(blocks(x, g, hi));
                        }
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(kept), Ghost(contents));
                let ok = self.table_bodies(store, marks, (c, width), (t, table));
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
                    if left {
                        lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                        assert forall|x: int| #[trigger] blocks(x, g + 512, hi) implies !self.bodies@.contains_key(x) by {
                            assert(blocks(x, g, hi));
                            assert(!blocks(x, g, g + 512));
                        }
                    }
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
                    if left {
                        let g = body_key(col, 0x8_0000 * i + 512 * j);
                        assert forall|x: int| #[trigger] blocks(x, g + 512, hi) implies !self.bodies@.contains_key(x) by {
                            assert(blocks(x, g, hi));
                        }
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(body_key(col, 0x8_0000 * i + 512 * (j + 1)) == body_key(col, 0x8_0000 * i + 512 * j) + 512);
            }
            j += 1;
        }
        true
    }

    /// Takes the heads and values of column `col.0`'s blocks, its width `col.1`, its first index
    /// page `index` and its top page `top`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            agrees(old(store).owned(), contents),
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            col.1 == old(self).width_of(col.0 as int),
            1 <= col.1 <= 32,
            index == old(self).index_of(col.0 as int),
            top == old(self).top_of(col.0 as int),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).bodies_kept(old(self), body_key(col.0 as int, 0), body_key(col.0 as int, 0x100_0000)),
            r ==> forall|b: int| 0 <= b < 0x100_0000 ==> #[trigger] final(self).body_ok(final(store).id(), col.0 as int, b),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).bodies_fresh(body_key(col.0 as int, 0), body_key(col.0 as int, 0x100_0000)) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::let_and_return,
        reason = "`proof_with!` gives the ghost column only to a `let`"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the check takes what was saved"
    )]
    fn column_bodies<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        col: (u16, u64),
        index: u32,
        top: u32,
    ) -> bool {
        let (c, width) = col;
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
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.bodies_fresh(lo, hi);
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.bodies_fresh(body_key(col, 0x8_0000 * i), hi),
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
                    if left {
                        assert forall|x: int| #[trigger] blocks(x, g, g + 0x8_0000) implies !self.bodies@.contains_key(x) by {
                            assert(blocks(x, g, hi));
                        }
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(kept), Ghost(contents));
                let ok = self.index_bodies(store, marks, (c, width), i, page);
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
                    if left {
                        lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                        assert forall|x: int| #[trigger] blocks(x, g + 0x8_0000, hi) implies !self.bodies@.contains_key(x) by {
                            assert(blocks(x, g, hi));
                            assert(!blocks(x, g, g + 0x8_0000));
                        }
                    }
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
                    if left {
                        let g = body_key(col, 0x8_0000 * i);
                        assert forall|x: int| #[trigger] blocks(x, g + 0x8_0000, hi) implies !self.bodies@.contains_key(x) by {
                            assert(blocks(x, g, hi));
                        }
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(body_key(col, 0x8_0000 * (i + 1)) == body_key(col, 0x8_0000 * i) + 0x8_0000);
            }
            i += 1;
        }
        true
    }

    /// Takes the heads and values of every column's blocks, once the pages are taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Columns>, Ghost(contents): Ghost<Seq<u8>>
        requires
            agrees(old(store).owned(), contents),
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            old(self).top_ok(),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root_of() == old(self).root_of(),
            r ==> final(self).held(final(store).id()),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).bodies_fresh(0, 0x100_0000_0000) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the check takes what was saved"
    )]
    pub(super) fn bodies_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            lemma_narrowed_same(store, marks);
            assert(self.bodies_kept(&p0, 0, 0));
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.bodies_fresh(0, 0x100_0000_0000);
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.bodies_fresh(body_key(c as int, 0), 0x100_0000_0000),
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
                    if left {
                        let g = body_key(c as int, 0);
                        assert forall|x: int| #[trigger] blocks(x, g + 0x100_0000, 0x100_0000_0000) implies !self.bodies@.contains_key(x) by {
                            assert(blocks(x, g, 0x100_0000_0000));
                        }
                    }
                }
            } else {
                let (index, top) = self.read_pages(store, dir, column);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost p1 = *self;
                    let ghost g = body_key(c as int, 0);
                    if left {
                        assert forall|x: int| #[trigger] blocks(x, g, g + 0x100_0000) implies !self.bodies@.contains_key(x) by {
                            assert(blocks(x, g, 0x100_0000_0000));
                        }
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(kept), Ghost(contents));
                let ok = self.column_bodies(store, marks, (column, u64::from(width)), index, top);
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
                    if left {
                        lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                        assert forall|x: int| #[trigger] blocks(x, g + 0x100_0000, 0x100_0000_0000) implies !self.bodies@.contains_key(x) by {
                            assert(blocks(x, g, 0x100_0000_0000));
                            assert(!blocks(x, g, g + 0x100_0000));
                        }
                    }
                    assert forall|d: int, b: int| 0 <= d < c + 1 && 0 <= b < 0x100_0000 implies #[trigger] self.body_ok(id, d, b) by {
                        if d < c {
                            assert(p1.body_ok(id, d, b));
                            assert(body_key(d, b) < g) by (nonlinear_arith)
                                requires 0 <= d < c, 0 <= b < 0x100_0000, body_key(d, b) == 0x100_0000 * d + b, g == 0x100_0000 * c;
                        }
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(body_key(c + 1, 0) == body_key(c as int, 0) + 0x100_0000);
            }
            c += 1;
        }
        true
    }
}
