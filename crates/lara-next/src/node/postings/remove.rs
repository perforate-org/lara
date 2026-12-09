//! Recording that a node no longer has a label: its offset taken out of its chunk's list or
//! bitmap, whose extent is given back once empty. Nothing is taken, so nothing fails.

#[cfg(verus_keep_ghost)]
use super::add::lemma_held_set;
use super::add::{Fields, class_index};
use super::bits::{self, Bit};
#[cfg(verus_keep_ghost)]
use super::slots::aside_kept;
use super::{At, BITMAP, CELLS, CHUNK, ENTRIES, Postings};
#[cfg(verus_keep_ghost)]
use super::{at_of, class_of, count_of, held, held_set, kept_as, list_key};
use crate::node::listed::{self, Seek};
#[cfg(verus_keep_ghost)]
use crate::node::listed::{aside_written, listed};
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, size_of};
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

impl Postings {
    /// `self` holds what `before` held but label `l`'s chunk `c` offset `x`.
    pub(super) open spec fn taken(&self, before: &Self, l: int, c: int, x: int) -> bool {
        &&& self.framed(before)
        &&& forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 4096 && 0 <= y < 32768
            ==> #[trigger] self.holds(m, k, y) == (before.holds(m, k, y) && !(m == l && k == c && y == x))
    }
}

/// A set of what `s0` holds but `x`, which it holds, is one smaller.
proof fn lemma_one_less(s1: Set<int>, s0: Set<int>, x: int)
    requires
        forall|y: int| #[trigger] s1.contains(y) == (s0.contains(y) && y != x),
        s0.contains(x),
    ensures
        s1.len() + 1 == s0.len(),
{
    assert(s1 =~= s0.remove(x));
}

/// A set of one member holds nothing else.
proof fn lemma_alone(s: Set<int>, x: int)
    requires
        s.len() == 1,
        s.contains(x),
    ensures
        forall|y: int| #[trigger] s.contains(y) ==> y == x,
{
    assert(s.remove(x).len() == 0);
    assert forall|y: int| #[trigger] s.contains(y) implies y == x by {
        if y != x {
            assert(s.remove(x).contains(y));
        }
    }
}

/// `ls` without its `i`th holds what `ls` holds but that, where `ls` rises.
proof fn lemma_remove_contains(ls: Seq<u16>, i: int)
    requires
        0 <= i < ls.len(),
        forall|a: int, b: int| 0 <= a < b < ls.len() ==> ls[a] < ls[b],
    ensures
        forall|v: u16| #[trigger] ls.remove(i).contains(v) == (ls.contains(v) && v != ls[i]),
        forall|j: int| 0 <= j < ls.len() - 1 ==> ls.contains(#[trigger] ls.remove(i)[j]),
{
    let fewer = ls.remove(i);
    assert forall|v: u16| #[trigger] fewer.contains(v) == (ls.contains(v) && v != ls[i]) by {
        if fewer.contains(v) {
            let j = choose|j: int| 0 <= j < fewer.len() && fewer[j] == v;
            if j < i {
                assert(ls[j] == v);
            } else {
                assert(ls[j + 1] == v);
            }
        }
        if ls.contains(v) && v != ls[i] {
            let j = choose|j: int| 0 <= j < ls.len() && ls[j] == v;
            if j < i {
                assert(fewer[j] == v);
            } else {
                assert(fewer[j - 1] == v);
            }
        }
    }
    assert forall|j: int| 0 <= j < ls.len() - 1 implies ls.contains(#[trigger] fewer[j]) by {
        if j < i {
            assert(ls[j] == fewer[j]);
        } else {
            assert(ls[j + 1] == fewer[j]);
        }
    }
}

/// One offset fewer in an entry: the same class and extent.
proof fn lemma_one_down(e: u64)
    requires
        count_of(e) >= 1,
    ensures
        e >= 1,
        count_of((e - 1) as u64) + 1 == count_of(e),
        class_of((e - 1) as u64) == class_of(e),
        at_of((e - 1) as u64) == at_of(e),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Records that node `n` no longer has `label`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            n < 0x800_0000,
            old(self).has(label as int, n as int),
            old(self).spec_count(label as int) >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(self).wf(final(store)),
            forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 0x800_0000 ==> #[trigger] final(self).has(m, k)
                == (old(self).has(m, k) && !(m == label && k == n)),
            forall|m: int| 0 <= m < 65536 ==> #[trigger] final(self).spec_count(m)
                == if m == label { old(self).spec_count(m) - 1 } else { old(self).spec_count(m) as int },
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "below 32768; Verus has no `u16::try_from`"
    )]
    pub(crate) fn remove<M: Memory>(&mut self, store: &mut Store<M>, label: u16, n: u64) {
        let c = n / CHUNK;
        let x = (n % CHUNK) as u16;
        let dir = self.dir(store, u64::from(label) / CELLS);
        let table = self.read_slot(store, dir, label, 1 + c / ENTRIES);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(label));
        let e = self.read_entry_in(store, table, c);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost l = label as int;
            assert(self.holds(l, c as int, x as int));
            assert(self.list_ok(store.id(), l, c as int));
            assert(self.cell(l, 1 + c / 512) != 0);
            assert(self.dir_id(l / 64) != 0);
        }
        let fields = Fields::of(e);
        let at = At {
            label,
            chunk: c,
            offset: x,
            dir,
            table,
        };
        if fields.count == 1 {
            self.clear(store, &at, e);
        } else if fields.class == BITMAP {
            self.clear_bit(store, &at, e);
        } else {
            self.take_out(store, &at, e);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost placed_at = *self;
            assert(self.spec_count(l) == before.spec_count(l));
        }
        let count = self.read_slot(store, dir, label, 0);
        self.write_count(store, &at, count - 1);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_lists_kept(&placed_at, store.id());
            assert forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 0x800_0000 implies #[trigger] self.has(m, k)
                == (before.has(m, k) && !(m == l && k == n)) by {
                let kc = k / 32768;
                let ky = k % 32768;
                assert(self.entry(m, kc) == placed_at.entry(m, kc));
                assert(self.has(m, k) == placed_at.holds(m, kc, ky));
                assert(placed_at.holds(m, kc, ky) == (before.holds(m, kc, ky) && !(m == l && kc == c && ky == x)));
                assert((kc == c && ky == x) == (k == n));
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.spec_count(m)
                == if m == l { before.spec_count(m) - 1 } else { before.spec_count(m) as int } by {
                assert(self.cell(m, 0) == if m == l { (count - 1) as u32 } else { placed_at.cell(m, 0) });
                assert(placed_at.cell(m, 0) == before.cell(m, 0));
            }
        }
    }

    /// Empties `label`'s chunk `c`, whose entry is `e` and whose one offset is `x`, giving its
    /// extent back.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            at.chunk < 4096,
            at.offset < 32768,
            old(self).locates(at),
            e == old(self).entry(at.label as int, at.chunk as int),
            count_of(e) == 1,
            old(self).holds(at.label as int, at.chunk as int, at.offset as int),
        ensures
            aside_kept(final(store), old(store)),
            final(self).wf(final(store)),
            final(self).taken(old(self), at.label as int, at.chunk as int, at.offset as int),
    ))]
    fn clear<M: Memory>(&mut self, store: &mut Store<M>, at: &At, e: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = at.chunk;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost x = at.offset;
        }
        let f = Fields::of(e);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost key = list_key(l, c as int);
            assert(self.list_ok(store.id(), l, c as int));
            let ghost was = self.lists@[key].bytes();
            lemma_held_set(e, was);
            lemma_alone(held_set(e, was), x as int);
        }
        let class = if f.class == BITMAP {
            Class::page()
        } else {
            let Some(class) = Class::of(class_index(f.class)) else {
                return;
            };
            class
        };
        self.write_entry(store, at, 0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
            let tracked token = self.lists.borrow_mut().tracked_remove(key);
            self.lemma_same_pages(&mid, store.id());
            assert(self.lists@.remove(key) =~= old(self).lists@.remove(key));
            assert(old(self).lists_ok_but(store.id(), l, c as int));
            self.lemma_one_chunk(&old(self), store.id(), l, c as int);
            assert(self.list_ok(store.id(), l, c as int));
            assert forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 4096 implies #[trigger] self.list_ok(store.id(), m, k) by {
                if m != l || k != c {
                    assert(self.lists_ok_but(store.id(), l, c as int));
                }
            }
            assert forall|y: int| 0 <= y < 32768 && old(self).holds(l, c as int, y) implies y == x by {
                assert(held_set(e, was).contains(y));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(token));
        store.give_aside(class, f.at);
    }

    /// Clears bit `x` of the bitmap of `label`'s chunk `c`, whose entry is `e`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            at.chunk < 4096,
            at.offset < 32768,
            old(self).locates(at),
            e == old(self).entry(at.label as int, at.chunk as int),
            count_of(e) > 1,
            class_of(e) == BITMAP,
            old(self).holds(at.label as int, at.chunk as int, at.offset as int),
        ensures
            aside_kept(final(store), old(store)),
            final(self).wf(final(store)),
            final(self).taken(old(self), at.label as int, at.chunk as int, at.offset as int),
    ))]
    fn clear_bit<M: Memory>(&mut self, store: &mut Store<M>, at: &At, e: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = at.chunk;
        }
        let x = at.offset;
        let f = Fields::of(e);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost key = list_key(l, c as int);
            assert(self.list_ok(store.id(), l, c as int));
            let ghost was = self.lists@[key].bytes();
            lemma_held_set(e, was);
            let tracked mut token = self.lists.borrow_mut().tracked_remove(key);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut token));
        bits::put_bit(store, f.at, u64::from(x), Bit::Clear);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_one_down(e);
            let less = (e - 1) as u64;
            let bytes = token.bytes();
            assert forall|y: int| 0 <= y < 32768 implies #[trigger] held(less, bytes, y) == (held(e, was, y) && y != x) by {}
            lemma_held_set(less, bytes);
            lemma_one_less(held_set(less, bytes), held_set(e, was), x as int);
            assert(self.lists@.remove(key) =~= old(self).lists@.remove(key));
            self.lemma_same_pages(&old(self), store.id());
            self.lemma_taken(&old(self), store.id(), l, c as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(token));
        self.settle(store, at, e - 1);
    }

    /// Takes `x` out of the list of `label`'s chunk `c`, whose entry is `e`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            at.chunk < 4096,
            at.offset < 32768,
            old(self).locates(at),
            e == old(self).entry(at.label as int, at.chunk as int),
            count_of(e) > 1,
            class_of(e) != BITMAP,
            old(self).holds(at.label as int, at.chunk as int, at.offset as int),
        ensures
            aside_kept(final(store), old(store)),
            final(self).wf(final(store)),
            final(self).taken(old(self), at.label as int, at.chunk as int, at.offset as int),
    ))]
    fn take_out<M: Memory>(&mut self, store: &mut Store<M>, at: &At, e: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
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
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.lists.borrow().tracked_borrow(key)));
        let sought = listed::seek(store, fields.at, fields.count, x);
        let Seek::Found(i) = sought else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut token = self.lists.borrow_mut().tracked_remove(key);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut token));
        listed::remove(store, fields.at, fields.count, i);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_one_down(e);
            let less = (e - 1) as u64;
            let bytes = token.bytes();
            let fewer = listed(bytes, (fields.count - 1) as nat);
            assert(fewer == ls.remove(i as int));
            lemma_remove_contains(ls, i as int);
            assert forall|j: int| 0 <= j < fewer.len() implies (#[trigger] fewer[j]) < 32768 by {
                let k = choose|k: int| 0 <= k < ls.len() && ls[k] == fewer[j];
            }
            assert forall|y: int| 0 <= y < 32768 implies #[trigger] held(less, bytes, y) == (held(e, was, y) && y != x) by {}
            lemma_held_set(less, bytes);
            lemma_one_less(held_set(less, bytes), held_set(e, was), x as int);
            assert(self.lists@.remove(key) =~= old(self).lists@.remove(key));
            self.lemma_same_pages(&old(self), store.id());
            self.lemma_taken(&old(self), store.id(), l, c as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(token));
        self.settle(store, at, e - 1);
    }
}
