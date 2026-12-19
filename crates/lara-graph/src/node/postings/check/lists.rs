//! Checking the postings' lists and bitmaps, for [`super`]: each is taken from the store's own
//! bytes and held aside, rises within its chunk, fills an extent of its class and holds as many
//! offsets as its entry counts, and each label's cell counts the nodes its chunks hold.

use super::super::{BITMAP, CELLS, CHUNK, ENTRIES, Postings};
#[cfg(verus_keep_ghost)]
use super::*;
use crate::store::le;
use crate::store::memory::Memory;
use crate::store::{Class, Marks, PAGE, SLAB_CLASSES, Store};
use alloc::vec;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Takes the list or bitmap of label `label`'s chunk `c`, whose entry `e` counts some offsets,
    /// from `store`'s own bytes, and checks it holds as many as `e` counts.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Postings>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            c < 131072,
            e == old(self).entry(label as int, c as int),
            count_of(e) != 0,
            agrees(old(store).owned(), contents),
        ensures
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && !old(self).lists@.contains_key(list_key(label as int, c as int)) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost key = list_key(label as int, c as int);
            let ghost id = store.id();
            let ghost (s0, m0, p0) = (*store, *marks, *self);
            let ghost left = p0.left_of(&kept, id, m0, contents) && !p0.lists@.contains_key(key);
            if left {
                p0.lemma_kept_list(&kept, id, label as int, c as int, m0, contents);
            }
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
        proof_with!(Tracked(self.lists.borrow_mut()), Ghost(key));
        let taken = store.set_aside(marks, at, size);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                lemma_joined(self.pages@, self.lists@);
                lemma_joined(kept.pages@, kept.lists@);
                self.lemma_took(&p0, &kept, id, (m0, *marks), contents, s0.owned(), (1, key));
            }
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
            if left {
                let bytes = self.lists@[key].bytes();
                assert(self.lists@.contains_key(key));
                assert(within(self.lists@, kept.lists@));
                assert(bytes == kept.lists@[key].bytes());
                if class == BITMAP {
                    assert(held_set(e, bytes) =~= marked_below(|y: int| bit_in(bytes, y), CHUNK as int));
                }
            }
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
            r == (marked_below(|y: int| bit_in(span.bytes(), y), CHUNK as int).len() == count),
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
            r == (rising(listed(span.bytes(), count as nat))
                && forall|j: int| 0 <= j < count ==> (#[trigger] listed(span.bytes(), count as nat)[j]) < CHUNK),
    ))]
    fn list_counted<M: Memory>(store: &Store<M>, at: u64, count: u64) -> bool {
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "at most 2048 (proved); Verus has no `usize::try_from`"
        )]
        let len = count as usize;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(len as int == count as int);
        }
        let mut front = vec![0; 2 * len];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        store.read_aside(at, &mut front);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ls = listed(span.bytes(), count as nat);
            assert(front@ =~= span.bytes().subrange(0, 2 * len as int));
        }
        let mut i: usize = 0;
        let mut last: u16 = 0;
        // Bound: constant: a list's count is the low 16 bits of its entry.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= len,
                len as int == count as int,
                front@ == span.bytes().subrange(0, 2 * len as int),
                ls == listed(span.bytes(), count as nat),
                2 * count <= span.bytes().len(),
                forall|a: int, b: int| 0 <= a < b < i ==> ls[a] < ls[b],
                forall|j: int| 0 <= j < i ==> #[trigger] ls[j] < CHUNK,
                i > 0 ==> last == ls[i - 1],
            decreases len - i,
        ))]
        while i < len {
            let v = le::u16_at(&front, 2 * i);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(window(front@, 2 * i as int, 2) =~= span.bytes().subrange(2 * i as int, 2 * i + 2));
                assert(v == ls[i as int]);
            }
            if u64::from(v) >= CHUNK || (i > 0 && v <= last) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ls.len() == count);
                    if i > 0 && v <= last {
                        assert(!rising(ls)) by {
                            assert(!(ls[i - 1] < ls[i as int]));
                        }
                    } else {
                        assert(!(ls[i as int] < CHUNK));
                    }
                    assert(ls == listed(span.bytes(), count as nat));
                    assert(!(rising(listed(span.bytes(), count as nat))
                        && forall|j: int| 0 <= j < count ==> (#[trigger] listed(span.bytes(), count as nat)[j]) < CHUNK));
                }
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
    /// Takes the lists and bitmaps of label `label`'s table `page.0`, on page `page.1`, from
    /// `store`'s own bytes; returns `sum` and as many nodes as they hold more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Postings>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            agrees(old(store).owned(), contents),
            page.0 < 256,
            page.1 != 0,
            page.1 == old(self).table_id(label as int, page.0 as int),
            held_below(old(self), label as int, CHUNK * 512 * page.0).len() == sum,
            forall|c: int| 0 <= c < 512 * page.0 ==> #[trigger] old(self).list_ok(old(store).id(), label as int, c),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root == old(self).root,
            final(self).pages == old(self).pages,
            r is Some ==> forall|m: int, k: int| 0 <= k < 131072 && m != label
                ==> #[trigger] final(self).list_ok(final(store).id(), m, k) == old(self).list_ok(old(store).id(), m, k),
            r is Some ==> forall|m: int, n: int| 0 <= n < 0x1_0000_0000 && m != label
                ==> #[trigger] final(self).has(m, n) == old(self).has(m, n),
            r matches Some(s) ==> held_below(final(self), label as int, CHUNK * 512 * (page.0 + 1)).len() == s,
            r is Some ==> forall|c: int| 0 <= c < 512 * (page.0 + 1) ==> #[trigger] final(self).list_ok(final(store).id(), label as int, c),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).lists_below(list_key(label as int, 512 * page.0)) ==> {
                &&& r is Some
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
                &&& final(self).lists_below(list_key(label as int, 512 * (page.0 + 1)))
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the check takes what was saved"
    )]
    fn table_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        label: u16,
        page: (u64, u32),
        sum: u64,
    ) -> Option<u64> {
        let (t, table) = page;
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
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.lists_below(list_key(l, 512 * t));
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.lists_below(list_key(l, 512 * t + i)),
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
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(kept), Ghost(contents));
                let ok = self.chunk_checked(store, marks, label, c, e);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                    if left {
                        assert(!p1.lists@.contains_key(list_key(l, c as int)));
                        lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                        assert forall|k: int| #[trigger] self.lists@.contains_key(k) implies k < list_key(l, 512 * t + i + 1) by {
                            if k != list_key(l, c as int) {
                                assert(p1.lists@.contains_key(k));
                            }
                        }
                    }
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Postings>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            agrees(old(store).owned(), contents),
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
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).lists_below(list_key(label as int, 0)) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
                &&& final(self).lists_below(list_key(label + 1, 0))
            },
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
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.lists_below(list_key(l, 0));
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.lists_below(list_key(l, 512 * t)),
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
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(kept), Ghost(contents));
                let more = self.table_checked(store, marks, label, (t, table), sum);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if left {
                        lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                    }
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
            if left {
                self.lemma_label_alike(&kept, id, l);
            }
        }
        sum == u64::from(count)
    }

    /// Takes every label's lists and bitmaps from `store`'s own bytes, and checks each cell
    /// counts the nodes they hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Postings>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).pages_ok(old(store).id()),
            agrees(old(store).owned(), contents),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root == old(self).root,
            final(self).pages == old(self).pages,
            r ==> final(self).wf(final(store)),
            r ==> forall|l: int| 0 <= l < 65536
                ==> #[trigger] held_below(final(self), l, 0x1_0000_0000).len() == final(self).spec_count(l),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents) && old(self).lists_below(0) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(super) fn lists_checked<M: Memory>(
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
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.lists_below(0);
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
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.lists_below(list_key(label as int, 0)),
            decreases 65536 - label,
        ))]
        while label < 65536 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s1 = *store;
                let ghost m1 = *marks;
                let ghost p1 = *self;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(kept), Ghost(contents));
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "below 65536; Verus has no `u16::try_from`"
            )]
            let ok = self.label_checked(store, marks, label as u16);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                if left {
                    lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                }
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
