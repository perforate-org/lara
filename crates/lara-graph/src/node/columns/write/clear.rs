//! Taking nodes' values away: one, those a node has in every column, and with a block's last
//! value its head and values.

use super::super::{BITMAP, CELLS, Columns, ENTRIES, ONE_PAGE, Slot, TABLES};
#[cfg(verus_keep_ghost)]
use super::super::{body_key, table_key, values_key};
use super::class_in;
#[cfg(verus_keep_ghost)]
use super::{lemma_bounded_kept, lemma_empty_bitmap, lemma_keys_apart};
use crate::node::aside::{self, Bit, Word};
#[cfg(verus_keep_ghost)]
use crate::node::aside::{aside_kept, bit_in};
use crate::store::memory::Memory;
use crate::store::{Store, le};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// Takes away node `n`'s value in `column`, if it is declared; whether it had one. A body
    /// whose last value goes is given back.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            n < 0x1_0000_0000,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            final(self).kept_but(old(self), column as int, n as int / 256),
            r == old(self).value(column as int, n as int) is Some,
            forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(column as int, m)
                == if m == n { None } else { old(self).value(column as int, m) },
    ))]
    pub(crate) fn clear<M: Memory>(&mut self, store: &mut Store<M>, column: u16, n: u64) -> bool {
        let Some(slot) = self.slot(store, column, n) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(column), Ghost(n));
        self.clear_at(store, &slot)
    }

    /// Takes away the value that sits at `slot`; whether there was one. A body whose last value
    /// goes is given back.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(column): Ghost<u16>, Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            n < 0x1_0000_0000,
            old(self).at(slot, column, n),
            old(self).width_of(column as int) != 0,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            final(self).kept_but(old(self), column as int, n as int / 256),
            r == old(self).value(column as int, n as int) is Some,
            forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(column as int, m)
                == if m == n { None } else { old(self).value(column as int, m) },
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "Verus proves the byte within the bitmap"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the copy in the heap stays right"
    )]
    pub(crate) fn clear_at<M: Memory>(&mut self, store: &mut Store<M>, slot: &Slot) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost c0 = slot.column as int;
            let ghost b = slot.block as int;
            let ghost key = body_key(c0, b);
            let ghost w = slot.width as int;
            let ghost x = slot.offset as int;
            assert(before.body_ok(store.id(), c0, b));
            assert(before.block_right(c0, b));
        }
        let (e, mut bitmap) = if let Some(kept) = self.copies.block(slot.column, slot.block) {
            (kept.head, kept.bitmap)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            let e = self.entry_of(store, slot);
            if e == 0 {
                return false;
            }
            let mut bitmap = [0; 32];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
            store.read_aside(e - e % 16, &mut bitmap);
            (e, bitmap)
        };
        let at = e - e % 16;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bitmap@ =~= before.body(c0, b).subrange(0, 32));
        }
        let place = (slot.offset / 8) as usize;
        let byte = bitmap[place];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(byte == before.body(c0, b)[x / 8]);
        }
        if (byte >> (slot.offset % 8)) & 1 != 1 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut body = self.bodies.borrow_mut().tracked_remove(key);
            let ghost was = body.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        let left = aside::put_bit_in(store, at, slot.offset, byte, Bit::Clear);
        bitmap[place] = left;
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = body.bytes();
            let vkey = values_key(c0, b);
            assert(bitmap@ =~= now.subrange(0, 32));
            lemma_keys_apart(c0, b, c0, b);
            assert forall|i: int| 32 <= i < now.len() implies #[trigger] now[i] == was[i] by {}
            lemma_bounded_kept(was, now, before.vals(c0, b), w);
            self.bodies.borrow_mut().tracked_insert(key, body);
            assert(self.bodies@ =~= before.bodies@.insert(key, body).insert(vkey, before.bodies@[vkey]));
            self.lemma_body_changed(&before, store.id(), c0, b, body, vkey, before.bodies@[vkey]);
            self.lemma_beside(&before, c0, b);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost cleared = *self;
        }
        if le::u64_at(&bitmap, 0) == 0
            && le::u64_at(&bitmap, 8) == 0
            && le::u64_at(&bitmap, 16) == 0
            && le::u64_at(&bitmap, 24) == 0
        {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_empty_bitmap(bitmap@, self.body(c0, b));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.at(slot, slot.column, n));
            }
            let t = slot.block / ENTRIES;
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            let index = self.index(store, slot, t / TABLES);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(slot.column));
            let table = self.table(store, index, t);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            self.give_back(store, slot, table, e);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost given = *self;
                given.lemma_beside_all(&cleared, &before, c0, b);
                given.lemma_beside(&before, c0, b);
            }
            self.copies.forget(slot.column, slot.block);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_pages(&given, store.id());
                assert(before.cell_right(c0));
                self.lemma_copied(&given, c0, b);
            }
        } else {
            self.copies.mark(slot.column, slot.block, place, left);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_pages(&cleared, store.id());
                assert(before.cell_right(c0));
                self.lemma_copied(&cleared, c0, b);
            }
        }
        true
    }

    /// Takes away every value of node `n`'s, in each column declared: what deleting it ends
    /// with. The root page says how far the columns declared reach, and which directory pages
    /// there are, so it reads the cells of those pages up to there, and no other.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            n < 0x1_0000_0000,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).width_of(c) == old(self).width_of(c),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).kind_of(c) == old(self).kind_of(c),
            forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x1_0000_0000 ==> #[trigger] final(self).value(c, m)
                == if m == n { None } else { old(self).value(c, m) },
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a column below 65536; Verus has no `u16::try_from`"
    )]
    pub(crate) fn clear_node<M: Memory>(&mut self, store: &mut Store<M>, n: u64) {
        let top = self.read_top(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *self;
            let ghost s0 = *store;
        }
        let mut c: u64 = 0;
        // Bound: capped: `read_top` caps the columns at 65536.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n < 0x1_0000_0000,
            c <= top,
            top <= 65536,
            top == start.declared_to() || (top == 65536 && start.declared_to() > 65536),
            store.wf(),
            self.wf(store),
            self.copied(),
            aside_kept(store, &s0),
            store.spare() >= s0.spare(),
            start.wf(&s0),
            forall|e: int| 0 <= e < 65536 ==> #[trigger] self.width_of(e) == start.width_of(e),
            forall|e: int| 0 <= e < 65536 ==> #[trigger] self.kind_of(e) == start.kind_of(e),
            forall|e: int, m: int| 0 <= e < 65536 && 0 <= m < 0x1_0000_0000 && m != n
                ==> #[trigger] self.value(e, m) == start.value(e, m),
            forall|e: int| 0 <= e < c ==> #[trigger] self.value(e, n as int) is None,
        decreases top - c,
        ))]
        while c < top {
            let column = c as u16;
            let cell = c % CELLS;
            if cell == 0 && self.none_beside(store, column) {
                let past = if top - c > CELLS { c + CELLS } else { top };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|e: int| 0 <= e < past implies #[trigger] self.value(e, n as int) is None by {
                        if e >= c {
                            assert(e / 256 == c as int / 256);
                            assert(self.width_of(e) == 0);
                            self.lemma_undeclared(e, n as int);
                        }
                    }
                }
                c = past;
            } else {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost before = *self;
                }
                self.clear(store, column, n);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|e: int, m: int| 0 <= e < 65536 && 0 <= m < 0x1_0000_0000 && m != n
                        implies #[trigger] self.value(e, m) == start.value(e, m) by {
                        if e == c && m / 256 == n / 256 {
                            assert(self.value(e, m) == before.value(e, m));
                        } else {
                            assert(self.value(e, m) == before.value(e, m));
                        }
                    }
                    assert forall|e: int| 0 <= e < c implies #[trigger] self.value(e, n as int) is None by {
                        assert(self.value(e, n as int) == before.value(e, n as int));
                    }
                }
                c += 1;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(start.top_ok());
            assert forall|e: int, m: int| 0 <= e < 65536 && 0 <= m < 0x1_0000_0000 implies #[trigger] self.value(e, m)
                == if m == n { None } else { start.value(e, m) } by {
                if m == n && e >= top {
                    assert(start.width_of(e) == 0);
                    assert(self.width_of(e) == 0);
                }
            }
        }
    }

    /// Gives back the head and values of `slot`'s block, which holds no value, and clears its
    /// entry `e` in its table page `table`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            table != 0,
            table == old(self).table_of(slot.column as int, slot.block as int / 512),
            e != 0,
            e == old(self).entry(slot.column as int, slot.block as int),
            forall|y: int| 0 <= y < 256 ==> !#[trigger] bit_in(old(self).body(slot.column as int, slot.block as int), y),
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), slot.column as int, slot.block as int),
            final(self).cell_as(old(self), slot.column as int),
            final(self).kept_but(old(self), slot.column as int, slot.block as int),
            forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == slot.block ==> #[trigger] final(self).value(slot.column as int, m)
                == old(self).value(slot.column as int, m),
    ))]
    fn give_back<M: Memory>(&mut self, store: &mut Store<M>, slot: &Slot, table: u32, e: u64) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.body_ok(store.id(), slot.column as int, slot.block as int));
            lemma_keys_apart(slot.column as int, slot.block as int, slot.column as int, slot.block as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column as int), Ghost(slot.block as int));
        let v = self.values_of(store, e - e % 16, BITMAP);
        if slot.width > ONE_PAGE {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            self.give_wide(store, slot, table, e);
            return;
        }
        let (Some(class), Some(values_class)) = (class_in(e), class_in(v)) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.body_ok(store.id(), slot.column as int, slot.block as int));
            }
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost c0 = slot.column as int;
            let ghost b = slot.block as int;
            let ghost t = b / 512;
            assert(before.body_ok(store.id(), c0, b));
            assert(before.table_ok(store.id(), c0, t));
            let tracked mut page = self.pages.borrow_mut().tracked_remove(table_key(c0, t));
            let tracked body = self.bodies.borrow_mut().tracked_remove(body_key(c0, b));
            let tracked vals = self.bodies.borrow_mut().tracked_remove(values_key(c0, b));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut page));
        aside::put(
            store,
            u64::from(table) * 4096,
            slot.block % ENTRIES,
            Word::Wide(0),
        );
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(body));
        store.give_aside(class, e - e % 16);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(vals));
        store.give_aside(values_class, v - v % 16);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(table_key(c0, t), page);
            assert(self.pages@ =~= before.pages@.insert(table_key(c0, t), page));
            self.lemma_entry_put(&before, store.id(), c0, b, 0, page);
            assert forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == slot.block implies #[trigger] self.value(c0, m)
                == before.value(c0, m) by {
                assert(!bit_in(before.body(c0, b), m % 256));
            }
        }
    }
}
