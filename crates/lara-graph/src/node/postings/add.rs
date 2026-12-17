//! Recording that a node has a label: its offset put in its chunk's list, which moves to a larger
//! extent when full, or into a bitmap past 2048 offsets.

use super::bits;
use super::write::entry_of;
use super::{At, BITMAP, CELLS, CHUNK, ENTRIES, Postings};
#[cfg(verus_keep_ghost)]
use super::{at_of, bit_in, class_of, count_of, held, held_set, kept_as, list_key};
use crate::error::Error;
#[cfg(verus_keep_ghost)]
use crate::node::aside::aside_kept;
use crate::node::aside::{self, Bit};
#[cfg(verus_keep_ghost)]
use crate::node::label::lemma_insert_set;
#[cfg(verus_keep_ghost)]
use crate::node::label::rising;
use crate::node::listed::{self, Seek};
#[cfg(verus_keep_ghost)]
use crate::node::listed::{aside_written, lemma_listed_prefix, listed, searchable};
use crate::store::memory::Memory;
use crate::store::{Class, Store, le};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, Span, size_of};
use alloc::vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

/// The fields of an entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Fields {
    /// How many offsets its list or bitmap holds.
    pub(super) count: u64,
    /// Its extent's class, or [`BITMAP`].
    pub(super) class: u64,
    /// Its extent's offset.
    pub(super) at: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Postings {
    /// `self` holds what `before` held, and label `l`'s chunk `c` offset `x` as well.
    pub(super) open spec fn added(&self, before: &Self, l: int, c: int, x: int) -> bool {
        &&& self.framed(before)
        &&& forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 131072 && 0 <= y < 32768
            ==> #[trigger] self.holds(m, k, y) == (before.holds(m, k, y) || (m == l && k == c && y == x))
    }

    /// `self` holds what `before` held but label `l`'s chunk `c` offset `x`.
    pub(super) open spec fn taken(&self, before: &Self, l: int, c: int, x: int) -> bool {
        &&& self.framed(before)
        &&& forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 131072 && 0 <= y < 32768
            ==> #[trigger] self.holds(m, k, y) == (before.holds(m, k, y) && !(m == l && k == c && y == x))
    }

    /// `self` holds what `before` held, wherever it holds it.
    pub(super) open spec fn moved(&self, before: &Self) -> bool {
        &&& self.framed(before)
        &&& forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 131072 && 0 <= y < 32768
            ==> #[trigger] self.holds(m, k, y) == before.holds(m, k, y)
    }
}

/// A set of what `s0` holds and `x` besides is one larger.
pub(super) proof fn lemma_one_more(s1: Set<int>, s0: Set<int>, x: int)
    requires
        forall|y: int| #[trigger] s1.contains(y) == (s0.contains(y) || y == x),
        !s0.contains(x),
    ensures
        s1.len() == s0.len() + 1,
{
    assert(s1 =~= s0.insert(x));
}

/// What a list or bitmap holds is a set of offsets in a chunk.
pub(super) proof fn lemma_held_set(e: u64, bytes: Seq<u8>)
    ensures
        forall|y: int| #[trigger] held_set(e, bytes).contains(y) == (0 <= y < 32768 && held(e, bytes, y)),
        held_set(e, bytes).len() <= 32768,
        forall|y: int| 0 <= y < 32768 && !held(e, bytes, y) ==> held_set(e, bytes).len() < 32768,
{
    lemma_int_range(0, 32768);
    let s = held_set(e, bytes);
    assert(s <= set_int_range(0, 32768));
    lemma_len_subset(s, set_int_range(0, 32768));
    assert forall|y: int| 0 <= y < 32768 && !held(e, bytes, y) implies s.len() < 32768 by {
        let r = set_int_range(0, 32768).remove(y);
        assert(s <= r);
        lemma_len_subset(s, r);
    }
}

/// `ls` with `x` put in holds what `ls` holds, and `x`.
proof fn lemma_insert_contains(ls: Seq<u16>, i: int, x: u16)
    requires
        0 <= i <= ls.len(),
    ensures
        forall|v: u16| #[trigger] ls.insert(i, x).contains(v) == (ls.contains(v) || v == x),
        forall|j: int| 0 <= j < ls.len() + 1 ==> #[trigger] ls.insert(i, x)[j] == x || ls.contains(ls.insert(i, x)[j]),
{
    lemma_insert_set(ls, i, x);
    let more = ls.insert(i, x);
    assert forall|j: int| 0 <= j < ls.len() + 1 implies #[trigger] more[j] == x || ls.contains(more[j]) by {
        assert(more.contains(more[j]));
    }
}

/// A set of what `s0` holds but `x`, which it holds, is one smaller.
pub(super) proof fn lemma_one_less(s1: Set<int>, s0: Set<int>, x: int)
    requires
        forall|y: int| #[trigger] s1.contains(y) == (s0.contains(y) && y != x),
        s0.contains(x),
    ensures
        s1.len() + 1 == s0.len(),
{
    assert(s1 =~= s0.remove(x));
}

/// One offset fewer in an entry: the same class and extent.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_down(e: u64)
    requires
        count_of(e) >= 1,
    ensures
        e >= 1,
        count_of((e - 1) as u64) + 1 == count_of(e),
        class_of((e - 1) as u64) == class_of(e),
        at_of((e - 1) as u64) == at_of(e),
{
}

/// One more offset in an entry: the same class and extent.
#[verifier::spinoff_prover]
proof fn lemma_one_up(e: u64)
    requires
        count_of(e) < 65535,
    ensures
        e < u64::MAX,
        count_of((e + 1) as u64) == count_of(e) + 1,
        class_of((e + 1) as u64) == class_of(e),
        at_of((e + 1) as u64) == at_of(e),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Fields {
    /// The fields of `e`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.count == count_of(e),
            r.class == class_of(e),
            r.at == at_of(e),
            r.at < 0x1_0000_0000_0000,
    ))]
    pub(super) fn of(e: u64) -> Self {
        Self {
            count: e % 65536,
            class: (e / 65536) % 16,
            at: (e / 0x10_0000) * 16,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Records that node `n` has `label`.
    ///
    /// # Errors
    ///
    /// When the store cannot grow, or its offsets run past what an entry names; the postings say
    /// what they said.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            n < 0x1_0000_0000,
            !old(self).has(label as int, n as int),
            old(self).spec_count(label as int) < u32::MAX,
        ensures
            aside_kept(final(store), old(store)),
            final(self).wf(final(store)),
            r is Ok ==> forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 0x1_0000_0000 ==> #[trigger] final(self).has(m, k)
                == (old(self).has(m, k) || (m == label && k == n)),
            r is Ok ==> forall|m: int| 0 <= m < 65536 ==> #[trigger] final(self).spec_count(m)
                == if m == label { old(self).spec_count(m) + 1 } else { old(self).spec_count(m) as int },
            r is Err ==> final(self).same_view(old(self)),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "below 32768; Verus has no `u16::try_from`"
    )]
    pub(crate) fn add<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        label: u16,
        n: u64,
    ) -> Result<(), Error> {
        store.ensure(5)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost l = label as int;
        }
        self.ensure_root(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *self;
        }
        let dir = self.ensure_dir(store, u64::from(label) / CELLS);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s2 = *self;
        }
        let c = n / CHUNK;
        let table = self.ensure_table(store, label, c / ENTRIES, dir);
        let x = (n % CHUNK) as u16;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(label));
        let e = self.read_entry_in(store, table, c);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
            s1.lemma_same(&before);
            s2.lemma_same(&s1);
            mid.lemma_same(&s2);
            assert(mid.has(l, n as int) == before.has(l, n as int));
            assert(!self.holds(l, c as int, x as int));
            assert(self.list_ok(store.id(), l, c as int));
        }
        let fields = Fields::of(e);
        let at = At {
            label,
            chunk: c,
            offset: x,
            dir,
            table,
        };
        let placed = if fields.count == 0 {
            self.start(store, &at)
        } else if fields.class == BITMAP {
            self.flip(store, &at, e, Bit::Set);
            Ok(())
        } else if fields.count == 2048 {
            self.make_bitmap(store, &at, e)
        } else {
            self.put(store, &at, e)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if placed is Err {
                self.lemma_same_trans(&mid, &s2);
                self.lemma_same_trans(&s2, &s1);
                self.lemma_same_trans(&s1, &before);
            }
        }
        placed?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost placed_at = *self;
            assert(self.spec_count(l) == mid.spec_count(l));
        }
        let count = self.read_slot(store, dir, label, 0);
        self.write_count(store, &at, count + 1);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_lists_kept(&placed_at, store.id());
            assert forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 0x1_0000_0000 implies #[trigger] self.has(m, k)
                == (before.has(m, k) || (m == l && k == n)) by {
                let kc = k / 32768;
                let ky = k % 32768;
                assert(self.entry(m, kc) == placed_at.entry(m, kc));
                assert(self.has(m, k) == placed_at.holds(m, kc, ky));
                assert(placed_at.holds(m, kc, ky) == (mid.holds(m, kc, ky) || (m == l && kc == c && ky == x)));
                assert(mid.has(m, k) == before.has(m, k));
                assert((kc == c && ky == x) == (k == n));
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.spec_count(m)
                == if m == l { before.spec_count(m) + 1 } else { before.spec_count(m) as int } by {
                assert(self.cell(m, 0) == if m == l { (count + 1) as u32 } else { placed_at.cell(m, 0) });
                assert(placed_at.cell(m, 0) == mid.cell(m, 0));
                assert(mid.spec_count(m) == before.spec_count(m));
            }
        }
        Ok(())
    }

    /// Writes `e` as `label`'s entry for chunk `c`, whose list or bitmap `token` holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(token): Tracked<Span>
        requires
            old(store).wf(),
            old(self).pages_ok(old(store).id()),
            old(self).lists_ok_but(old(store).id(), at.label as int, at.chunk as int),
            old(self).locates(at),
            count_of(e) != 0,
            token.id() == old(store).id(),
            token.start() == at_of(e),
            kept_as(e, token.bytes()),
            held_set(e, token.bytes()).len() == count_of(e),
        ensures
            aside_written(final(store), old(store)),
            final(self).wf(final(store)),
            final(self).framed(old(self)),
            final(self).entry(at.label as int, at.chunk as int) == e,
            forall|y: int| #[trigger] final(self).holds(at.label as int, at.chunk as int, y) == held(e, token.bytes(), y),
            forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 131072 && (m != at.label || k != at.chunk)
                ==> #[trigger] final(self).holds(m, k, y) == old(self).holds(m, k, y),
    ))]
    pub(super) fn settle<M: Memory>(&mut self, store: &mut Store<M>, at: &At, e: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
            let ghost c = at.chunk;
            let ghost before = *self;
            let ghost l = label as int;
            let ghost key = list_key(l, c as int);
        }
        self.write_entry(store, at, e);
        #[cfg(verus_keep_ghost)]
        proof! {
            let ghost mid = *self;
            self.lists.borrow_mut().tracked_insert(key, token);
            self.lemma_same_pages(&mid, store.id());
            assert(self.lists@.remove(key) =~= before.lists@.remove(key));
            self.lemma_one_chunk(&before, store.id(), l, c as int);
            assert(self.entry(l, c as int) == e);
            assert(self.lists@[key] == token);
            assert(self.list_ok(store.id(), l, c as int));
            assert forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 implies #[trigger] self.list_ok(store.id(), m, k) by {
                if m != l || k != c {
                    assert(self.lists_ok_but(store.id(), l, c as int));
                }
            }
        }
    }

    /// Starts `label`'s chunk `c`, which has no list, with a list of `x` alone.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            at.chunk < 131072,
            at.offset < 32768,
            old(self).locates(at),
            count_of(old(self).entry(at.label as int, at.chunk as int)) == 0,
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            r is Ok ==> final(self).added(old(self), at.label as int, at.chunk as int, at.offset as int),
            r is Err ==> final(self).same_view(old(self)),
    ))]
    fn start<M: Memory>(&mut self, store: &mut Store<M>, at: &At) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
            let ghost c = at.chunk;
        }
        let x = at.offset;
        let Some(class) = Class::of(0) else {
            return Err(Error::AddressSpaceExhausted);
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let spot = store.take_aside(class);
        let Some(e) = entry_of(1, 0, spot) else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extent));
            store.give_aside(class, spot);
            return Err(Error::AddressSpaceExhausted);
        };
        let mut two = [0; 2];
        le::put_u16(&mut two, 0, x);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut extent = extent;
            let ghost was = extent.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        store.write_aside(spot, &two);
        #[cfg(verus_keep_ghost)]
        proof! {
            le::lemma_u16();
            let ghost bytes = extent.bytes();
            assert(bytes.subrange(0, 2) =~= two@);
            assert(listed(bytes, 1)[0] == x);
            assert(rising(listed(bytes, 1)));
            assert forall|y: int| 0 <= y < 32768 implies #[trigger] held(e, bytes, y) == (y == x) by {
                if held(e, bytes, y) {
                    assert(listed(bytes, 1)[0] == y as u16);
                }
                if y == x {
                    assert(listed(bytes, 1)[0] == y as u16);
                }
            }
            lemma_held_set(e, bytes);
            lemma_one_more(held_set(e, bytes), Set::empty(), x as int);
            self.lemma_same_pages(&old(self), store.id());
            self.lemma_taken(&old(self), store.id(), label as int, c as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(extent));
        self.settle(store, at, e);
        Ok(())
    }

    /// Sets or clears bit `x` of the bitmap of `label`'s chunk `c`, whose entry is `e`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            at.chunk < 131072,
            at.offset < 32768,
            old(self).locates(at),
            e == old(self).entry(at.label as int, at.chunk as int),
            class_of(e) == BITMAP,
            bit is Set ==> count_of(e) != 0 && !old(self).holds(at.label as int, at.chunk as int, at.offset as int),
            bit is Clear ==> count_of(e) > 1 && old(self).holds(at.label as int, at.chunk as int, at.offset as int),
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() == old(store).spare(),
            final(self).wf(final(store)),
            bit is Set ==> final(self).added(old(self), at.label as int, at.chunk as int, at.offset as int),
            bit is Clear ==> final(self).taken(old(self), at.label as int, at.chunk as int, at.offset as int),
    ))]
    pub(super) fn flip<M: Memory>(&mut self, store: &mut Store<M>, at: &At, e: u64, bit: Bit) {
        let x = at.offset;
        let f = Fields::of(e);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = at.label as int;
            let ghost c = at.chunk as int;
            let ghost key = list_key(l, c);
            assert(self.list_ok(store.id(), l, c));
            let ghost was = self.lists@[key].bytes();
            lemma_held_set(e, was);
            let tracked mut token = self.lists.borrow_mut().tracked_remove(key);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut token));
        aside::put_bit(store, f.at, u64::from(x), bit);
        let next = match bit {
            Bit::Set => e + 1,
            Bit::Clear => e - 1,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let bytes = token.bytes();
            match bit {
                Bit::Set => {
                    lemma_one_up(e);
                    assert forall|y: int| 0 <= y < 32768 implies #[trigger] held(next, bytes, y) == (held(e, was, y) || y == x) by {}
                    lemma_held_set(next, bytes);
                    lemma_one_more(held_set(next, bytes), held_set(e, was), x as int);
                }
                Bit::Clear => {
                    lemma_one_down(e);
                    assert forall|y: int| 0 <= y < 32768 implies #[trigger] held(next, bytes, y) == (held(e, was, y) && y != x) by {}
                    lemma_held_set(next, bytes);
                    lemma_one_less(held_set(next, bytes), held_set(e, was), x as int);
                }
            }
            assert(self.lists@.remove(key) =~= old(self).lists@.remove(key));
            self.lemma_same_pages(&old(self), store.id());
            self.lemma_taken(&old(self), store.id(), l, c);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(token));
        self.settle(store, at, next);
    }

    /// Puts `x` in the list of `label`'s chunk `c`, whose entry is `e`, moving it to an extent
    /// of the next class first where it has no room.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            at.chunk < 131072,
            at.offset < 32768,
            old(self).locates(at),
            e == old(self).entry(at.label as int, at.chunk as int),
            count_of(e) != 0,
            count_of(e) < 2048,
            class_of(e) != BITMAP,
            !old(self).holds(at.label as int, at.chunk as int, at.offset as int),
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            r is Ok ==> final(self).added(old(self), at.label as int, at.chunk as int, at.offset as int),
            r is Err ==> final(self).same_view(old(self)),
    ))]
    fn put<M: Memory>(&mut self, store: &mut Store<M>, at: &At, e: u64) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
            let ghost c = at.chunk;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost x = at.offset;
        }
        let f = Fields::of(e);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            assert(self.list_ok(store.id(), label as int, c as int));
        }
        let roomy = match Class::of(class_index(f.class)) {
            Some(class) => 2 * f.count + 2 <= class.bytes(),
            None => false,
        };
        let e = if roomy { e } else { self.widen(store, at, e)? };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(!self.holds(label as int, c as int, x as int));
        }
        self.insert(store, at, e);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 131072 && 0 <= y < 32768 implies
                #[trigger] self.holds(m, k, y) == (before.holds(m, k, y) || (m == label && k == c && y == x)) by {}
        }
        Ok(())
    }

    /// Moves the list of `label`'s chunk `c`, whose entry is `e` and which has no room for one
    /// more, to an extent of the next class; its new entry is returned.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).locates(at),
            e == old(self).entry(at.label as int, at.chunk as int),
            count_of(e) != 0,
            count_of(e) < 2048,
            class_of(e) != BITMAP,
            2 * count_of(e) + 2 > size_of(class_of(e)),
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            r is Err ==> final(self).same_view(old(self)),
            r matches Ok(w) ==> {
                &&& final(self).moved(old(self))
                &&& w == final(self).entry(at.label as int, at.chunk as int)
                &&& count_of(w) == count_of(e)
                &&& class_of(w) != BITMAP
                &&& 2 * count_of(w) + 2 <= size_of(class_of(w))
            },
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "at most 4094; Verus has no `usize::try_from`"
    )]
    fn widen<M: Memory>(&mut self, store: &mut Store<M>, at: &At, e: u64) -> Result<u64, Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
            let ghost c = at.chunk;
        }
        let f = Fields::of(e);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost key = list_key(l, c as int);
            assert(self.list_ok(store.id(), l, c as int));
            let ghost was = self.lists@[key].bytes();
        }
        let Some(class) = Class::of(class_index(f.class)) else {
            return Err(Error::AddressSpaceExhausted);
        };
        let Some(next) = class.larger() else {
            return Err(Error::AddressSpaceExhausted);
        };
        let mut front = vec![0; 2 * f.count as usize];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.lists.borrow().tracked_borrow(key)));
        store.read_aside(f.at, &mut front);
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let spot = store.take_aside(next);
        let Some(w) = entry_of(f.count, u64::from(next.index()), spot) else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extent));
            store.give_aside(next, spot);
            return Err(Error::AddressSpaceExhausted);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut extent = extent;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        store.write_aside(spot, &front);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost bytes = extent.bytes();
            let ghost count = f.count as nat;
            assert(bytes.subrange(0, 2 * count as int) =~= front@);
            lemma_listed_prefix(bytes, count);
            lemma_listed_prefix(was, count);
            assert(listed(bytes, count) == listed(was, count));
            assert forall|y: int| #[trigger] held(w, bytes, y) == held(e, was, y) by {}
            assert(held_set(w, bytes) =~= held_set(e, was));
            let tracked old_token = self.lists.borrow_mut().tracked_remove(key);
            assert(self.lists@.remove(key) =~= old(self).lists@.remove(key));
            self.lemma_same_pages(&old(self), store.id());
            self.lemma_taken(&old(self), store.id(), l, c as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(extent));
        self.settle(store, at, w);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(old_token));
        store.give_aside(class, f.at);
        Ok(w)
    }

    /// Puts `x` in the list of `label`'s chunk `c`, whose entry is `e` and which has room.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            at.chunk < 131072,
            at.offset < 32768,
            old(self).locates(at),
            e == old(self).entry(at.label as int, at.chunk as int),
            count_of(e) != 0,
            count_of(e) < 2048,
            class_of(e) != BITMAP,
            2 * count_of(e) + 2 <= size_of(class_of(e)),
            !old(self).holds(at.label as int, at.chunk as int, at.offset as int),
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() == old(store).spare(),
            final(self).wf(final(store)),
            final(self).added(old(self), at.label as int, at.chunk as int, at.offset as int),
    ))]
    fn insert<M: Memory>(&mut self, store: &mut Store<M>, at: &At, e: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
            let ghost c = at.chunk;
        }
        let x = at.offset;
        let fields = Fields::of(e);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost key = list_key(l, c as int);
            assert(self.list_ok(store.id(), l, c as int));
            let ghost was = self.lists@[key].bytes();
            let ghost ls = listed(was, fields.count as nat);
            lemma_held_set(e, was);
            assert(!ls.contains(x));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.lists.borrow().tracked_borrow(key)));
        let sought = listed::seek(store, fields.at, fields.count, x);
        let Seek::Missing(i) = sought else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut token = self.lists.borrow_mut().tracked_remove(key);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut token));
        listed::insert(store, fields.at, fields.count, i, x);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_one_up(e);
            let next = (e + 1) as u64;
            let bytes = token.bytes();
            let more = listed(bytes, (fields.count + 1) as nat);
            assert(more == ls.insert(i as int, x));
            lemma_insert_contains(ls, i as int, x);
            assert forall|j: int| 0 <= j < more.len() implies (#[trigger] more[j]) < 32768 by {
                if more[j] != x {
                    let k = choose|k: int| 0 <= k < ls.len() && ls[k] == more[j];
                }
            }
            assert forall|y: int| 0 <= y < 32768 implies #[trigger] held(next, bytes, y) == (held(e, was, y) || y == x) by {}
            lemma_held_set(next, bytes);
            lemma_one_more(held_set(next, bytes), held_set(e, was), x as int);
            assert(self.lists@.remove(key) =~= old(self).lists@.remove(key));
            self.lemma_same_pages(&old(self), store.id());
            self.lemma_taken(&old(self), store.id(), l, c as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(token));
        self.settle(store, at, e + 1);
    }

    /// Moves the list of 2048 offsets of `label`'s chunk `c`, whose entry is `e`, into a bitmap
    /// with `x` set besides.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            at.chunk < 131072,
            at.offset < 32768,
            old(self).locates(at),
            e == old(self).entry(at.label as int, at.chunk as int),
            count_of(e) == 2048,
            class_of(e) != BITMAP,
            !old(self).holds(at.label as int, at.chunk as int, at.offset as int),
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            r is Ok ==> final(self).added(old(self), at.label as int, at.chunk as int, at.offset as int),
            r is Err ==> final(self).same_view(old(self)),
    ))]
    fn make_bitmap<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        at: &At,
        e: u64,
    ) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
            let ghost c = at.chunk;
        }
        let x = at.offset;
        let fields = Fields::of(e);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost key = list_key(l, c as int);
            assert(self.list_ok(store.id(), l, c as int));
            let ghost was = self.lists@[key].bytes();
            lemma_held_set(e, was);
        }
        let Some(class) = Class::of(class_index(fields.class)) else {
            return Err(Error::AddressSpaceExhausted);
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.lists.borrow().tracked_borrow(key)));
        let bits = bits::bitmap_of(store, fields.at, fields.count, u64::from(x));
        let page = Class::page();
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let spot = store.take_aside(page);
        let Some(w) = entry_of(fields.count + 1, BITMAP, spot) else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extent));
            store.give_aside(page, spot);
            return Err(Error::AddressSpaceExhausted);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut extent = extent;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        store.write_aside(spot, &bits);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost bytes = extent.bytes();
            assert(bytes =~= bits@);
            assert forall|y: int| 0 <= y < 32768 implies #[trigger] held(w, bytes, y) == (held(e, was, y) || y == x) by {
                assert(bit_in(bits@, y) == (listed(was, 2048).contains(y as u16) || y == x));
            }
            lemma_held_set(w, bytes);
            lemma_one_more(held_set(w, bytes), held_set(e, was), x as int);
            let tracked old_token = self.lists.borrow_mut().tracked_remove(key);
            assert(self.lists@.remove(key) =~= old(self).lists@.remove(key));
            self.lemma_same_pages(&old(self), store.id());
            self.lemma_taken(&old(self), store.id(), l, c as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(extent));
        self.settle(store, at, w);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(old_token));
        store.give_aside(class, fields.at);
        Ok(())
    }
}

/// An entry's class as a class's index: below 16.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        class < 16,
    ensures
        r as u64 == class,
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "below 16; Verus has no `u8::try_from`"
)]
pub(super) const fn class_index(class: u64) -> u8 {
    class as u8
}
