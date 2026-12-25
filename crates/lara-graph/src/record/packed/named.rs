//! The packed list a record names, read and changed through the record.

use super::super::Record;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{
    Bucket, Change, Entry, FULL, HINTS, Head, Key, LIST, Labels, List, Memory, Need, Peek, Place,
    Probe, SHORT, Scratch, ShortHeads, Slot, Sought, Store, Walk, find, find_short, le, nth,
    peek_bare, peek_short, peek_to, place_of, prefix, probe_short, read_whole, seek, short_nth,
    sought_in, splice, swap,
};
use crate::store::ids::Ids;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// The heads of the short packed list the record names, if it names one: its bytes read at
    /// once, given one by one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
        ensures
            r matches Some(h) ==> h.from(store, self.front()),
            r matches Some(h) ==> super::super::is_packed(self.front()),
    ))]
    #[inline]
    pub(crate) fn short_heads<M: Memory>(&self, store: &Store<M>) -> Option<ShortHeads> {
        let list = self.packed()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
            self.lemma_list_right(store, list);
        }
        let count = usize::from(list.count);
        if count > HINTS {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_offsets_most(list.ext(store), list.count as int, 0, list.count as int);
        }
        let mut bytes = [0; SHORT];
        let read = peek_to(store, &list, &mut bytes, usize::from(list.used));
        read?;
        Some(ShortHeads {
            list,
            bytes,
            index: 0,
            offset: prefix(count),
        })
    }

    /// [`Self::peek`], deciding where the head is read whether it is an inline one.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            ranked(store, self.node_of(), heads),
        ensures
            probe_found(store, self.node_of(), heads, key, r),
            need is Bucket ==> !(r is Array),
    ))]
    pub(crate) fn probe<M: Memory>(&self, store: &Store<M>, key: Key, need: Need) -> Probe {
        match self.packed() {
            Some(list) if usize::from(list.count) <= HINTS => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_packed(store, heads, list);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                let r = probe_short(store, &list, key, need);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let ps = places(store, self.node_of());
                    match r {
                        Probe::Inline(bytes, size, count) => {
                            let j = choose|j: int| 0 <= j < list.count && #[trigger] list.place_at(store, j).slot_of().size() == size
                                && heads[j].spec_key() == key && heads[j].fits(Slot::Fit(size)) && heads[j].written(Slot::Fit(size), bytes@)
                                && heads[j].is_inline() && count.0 == heads[j].count_spec() && count.1 == heads[j].ids_spec();
                            assert(ps[j] == list.place_at(store, j));
                        },
                        Probe::Done(Some(b)) => {
                            let j = choose|j: int| 0 <= j < list.count && b.place_of() == #[trigger] list.place_at(store, j)
                                && b.head_of() == heads[j] && heads[j].spec_key() == key;
                            assert(ps[j] == list.place_at(store, j));
                        },
                        _ => {},
                    }
                }
                r
            }
            _ => Probe::Slow,
        }
    }

    /// A quick read of the head of `key`, when the record names a short packed list.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            ranked(store, self.node_of(), heads),
        ensures
            peek_found(store, self.node_of(), heads, key, r),
    ))]
    pub(crate) fn peek<M: Memory>(&self, store: &Store<M>, key: Key) -> Peek {
        match self.packed() {
            Some(list) if usize::from(list.count) <= HINTS => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_packed(store, heads, list);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                let r = peek_short(store, &list, key);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let ps = places(store, self.node_of());
                    if let Peek::Head(bytes, place) = r {
                        let j = choose|j: int| 0 <= j < list.count && #[trigger] list.place_at(store, j) == place
                            && heads[j].spec_key() == key && heads[j].fits(place.slot_of()) && heads[j].written(place.slot_of(), bytes@);
                        assert(ps[j] == list.place_at(store, j));
                    }
                }
                r
            }
            _ => Peek::Slow,
        }
    }

    /// The bytes outside the record that a lookup of `key` reads, for a prefetch, from the first
    /// offset up to the second, when the record names a packed list that may have the key.
    #[inline]
    pub(crate) fn sought(&self, key: Key) -> Option<(u64, u64)> {
        sought_in(&self.packed()?, key)
    }

    /// The packed list the record names, if it names one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(list) ==> list.named(self.bytes@) && super::super::is_packed(self.bytes@),
            super::super::is_packed(self.bytes@) && self.bytes@[2] <= SLAB_CLASSES ==> r is Some,
    ))]
    pub(in crate::record) fn packed(&self) -> Option<List> {
        if self.shape() != LIST || self.bytes[2] == super::super::tree::TREE {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            super::super::lemma_front_bytes(self.bytes@);
        }
        List::of(&self.bytes)
    }

    /// Writes the record's front as naming `list`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).read_from(old(store)),
            list.wf(),
        ensures
            final(self).read_from(final(store)),
            final(self).node_of() == old(self).node_of(),
            list.named(final(self).bytes@),
            super::super::is_packed(final(self).bytes@),
            final(self).bytes@[1] == list.count,
            final(self).bytes@[2] as int == list.class.id(),
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() == old(store).spare(),
            final(store).nodes() == old(store).nodes(),
            final(store).owned() == old(store).owned(),
            forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
            forall|i: int| 0 <= i < old(store).nodes() && i != old(self).node_of()
                ==> #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
            final(store).record_bytes(old(self).node_of()).subrange(RECORD as int, NODE_RECORD as int)
                == old(store).record_bytes(old(self).node_of()).subrange(RECORD as int, NODE_RECORD as int),
            final(store).record_bytes(old(self).node_of()).len() == NODE_RECORD,
    ))]
    pub(in crate::record) fn name_list<M: Memory>(&mut self, store: &mut Store<M>, list: List) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost node = self.node@;
            let ghost rb = store.record_bytes(node);
            le::lemma_u64();
        }
        // A word at a time: a later read of a word finds it whole.
        let words = list.words();
        let w0 = le::u64_to(words[0]);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &w0);
        le::put(&mut self.bytes, 0, &w0);
        let w1 = le::u64_to(words[1]);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 8, &w1);
        le::put(&mut self.bytes, 8, &w1);
        let w2 = le::u64_to(words[2]);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 16, &w2);
        le::put(&mut self.bytes, 16, &w2);
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = store.record_bytes(node);
            assert(after.subrange(0, RECORD_FRONT as int) =~= self.bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(window(self.bytes@, 0, 8) =~= w0@);
            assert(window(self.bytes@, 8, 8) =~= w1@);
            assert(window(self.bytes@, 16, 8) =~= w2@);
            list.lemma_words(words, self.bytes@);
        }
    }

    /// The bucket of `key` in the record's packed list, if its head is there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            ranked(store, self.node_of(), heads),
            super::super::is_packed(self.bytes@),
            list.named(self.bytes@),
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(store, b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(store, b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure"
    )]
    #[expect(clippy::unused_self, reason = "the record is read only by the proof")]
    pub(in crate::record) fn packed_find<M: Memory>(
        &self,
        store: &Store<M>,
        list: List,
        key: Key,
    ) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_packed(store, heads, list);
            self.lemma_named_held(store, heads);
        }
        let found = if usize::from(list.count) <= HINTS {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            find_short(store, &list, key)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            let hit = find(store, &list, key);
            match hit {
                Some((entry, head)) => Some(Bucket::new(place_of(list.base, entry), head)),
                None => None,
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let node = self.node_of();
            let ps = places(store, node);
            if let Some(b) = found {
                let j = choose|j: int| 0 <= j < list.count && b.place_of() == #[trigger] list.place_at(store, j)
                    && b.head_of() == heads[j] && heads[j].spec_key() == key;
                assert(ps[j] == list.place_at(store, j));
                self.lemma_packed_held(store, heads, j, b);
            } else {
                assert forall|b: Bucket| self.names(store, b.place_of()) && held(store, node, b)
                    implies #[trigger] b.head_of().spec_key() != key by {
                    let i = choose|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of();
                }
            }
        }
        found
    }

    /// The bucket of the record's packed list's `i`-th head, by `walk`, which names the list
    /// once started.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            super::super::is_packed(self.bytes@),
            i < self.count(),
            old(walk).unstarted() || old(walk).on(store, self.bytes@),
        ensures
            final(walk).unstarted() || final(walk).on(store, self.bytes@),
            r matches Some(b) ==> b.place_of() == places(store, self.node_of())[i as int]
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    pub(in crate::record) fn packed_walk<M: Memory>(
        &self,
        store: &Store<M>,
        i: u32,
        walk: &mut Walk,
    ) -> Option<Bucket> {
        let named = self.packed();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_read(store);
            let ghost l = named.unwrap();
            self.lemma_list_right(store, l);
        }
        let list = if walk.is_started() {
            None
        } else {
            let list = named?;
            if usize::from(list.count) <= HINTS {
                // The record names where each head is: read only the head.
                let found = short_nth(store, &list, usize::try_from(i).ok()?);
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_packed_at(store, l, i as int, found);
                }
                return found;
            }
            Some(list)
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.bytes@), Ghost(l));
        let found = walk.step(store, list, usize::try_from(i).ok()?);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_packed_at(store, l, i as int, found);
        }
        found
    }

    /// The key and edge count of the record's packed list's `i`-th head, from the bytes `walk`,
    /// started, keeps, with no head decoded.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            super::super::is_packed(self.bytes@),
            i < self.count(),
            old(walk).on(store, self.bytes@),
            !old(walk).unstarted(),
        ensures
            final(walk).on(store, self.bytes@),
            r matches Some(found) ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                && #[trigger] held(store, self.node_of(), b)
                ==> found == (b.head_of().spec_key(), b.head_of().count_spec()),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::unused_self, reason = "the record is for the proofs")
    )]
    pub(in crate::record) fn packed_peek<M: Memory>(
        &self,
        store: &Store<M>,
        i: u32,
        walk: &mut Walk,
    ) -> Option<(Key, u32)> {
        #[cfg(verus_keep_ghost)]
        let named = self.packed();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_read(store);
            let ghost l = named.unwrap();
            self.lemma_list_right(store, l);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.bytes@), Ghost(l));
        let found = walk.peek(store, usize::try_from(i).ok()?);
        #[cfg(verus_keep_ghost)]
        proof! {
            let ext = l.ext(store);
            lemma_offsets(ext, l.count as int, i as int, l.count as int);
            super::super::lemma_entry_owned(store, self.bytes@, i as int);
            assert forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                && #[trigger] held(store, self.node_of(), b) implies l.held_at(store, i as int, b.head_of()) by {}
        }
        found
    }

    /// The bucket of the record's packed list's `i`-th head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            super::super::is_packed(self.bytes@),
            list.named(self.bytes@),
            i < self.count(),
        ensures
            r matches Some(b) ==> b.place_of() == places(store, self.node_of())[i as int]
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure"
    )]
    #[expect(clippy::unused_self, reason = "the record is read only by the proof")]
    pub(in crate::record) fn packed_nth<M: Memory>(
        &self,
        store: &Store<M>,
        list: List,
        i: u8,
    ) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_list_right(store, list);
        }
        let found = match nth(store, &list, i) {
            Some((entry, head)) => Some(Bucket::new(place_of(list.base, entry), head)),
            None => None,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_packed_at(store, list, i as int, found);
        }
        found
    }

    /// Puts the head `put.0`, with room for `put.1` edges, into the record's packed list where its key
    /// ranks.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 2,
            old(self).read_from(old(store)),
            tidy(old(store), labels, old(self).node_of(), heads),
            super::super::is_packed(old(self).bytes@),
            list.named(old(self).bytes@),
            list.count < MOST,
            blank(put.0),
            lacks(heads, put.0.spec_key()),
            old(scratch).ready(),
        ensures
            final(scratch).ready(),
            r matches Some(b) && b.head_of() == put.0 && made(final(store), old(store), labels, old(self).node_of(), heads, b)
                && b.spacious(width_for(labels, put.0), (put.1.0 as int, put.1.1)),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(100))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::record) fn packed_push<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        labels: &Labels,
        list: List,
        put: (Head, (u8, Ids)),
    ) -> Option<Bucket> {
        let (fresh, more) = put;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost was = *self;
            let ghost node = self.node_of();
            self.lemma_tidy_owned(store, labels, heads);
            super::super::lemma_ranked(store, labels, node, heads);
            self.lemma_packed(store, heads, list);
            Self::lemma_named_wf(store, list, self.bytes@);
        }
        let want = super::super::extent::rank(fresh.key());
        let (from, to) = scratch.both();
        read_whole(store, &list, from)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let sought = seek(store, &list, from, want);
        let Some(Sought::Before(entry)) = sought else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let i = choose|i: int| 0 <= i < list.count && #[trigger] rank_of(heads[i].spec_key()) == want;
                super::super::lemma_rank_unique(heads[i].spec_key(), fresh.spec_key());
                assert(heads[i].spec_key() != fresh.spec_key());
            }
            return None;
        };
        let width = labels.width(fresh.key().label());
        let size = fresh.fit(width, more);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost e = entry.index as int;
            fresh.lemma_blank(Slot::Fit(size), width);
        }
        let change = Change::Put(&fresh, size);
        let Some((next, at)) = splice(store, list, (entry, change), from, to) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            lemma_respliced(store, &s0, list, next, e, change, fresh, size);
        }
        self.name_list(store, next);
        let index = entry.index;
        let b = Bucket::new(Place::Packed { at, size, index }, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            let later = heads.insert(e, fresh);
            assert forall|j: int| 0 <= j < later.len() && source(0, e, j) >= 0
                implies #[trigger] later[j] == heads[source(0, e, j)] by {}
            assert(ordered(later)) by {
                assert forall|i: int, j: int| 0 <= i < j < later.len()
                    implies #[trigger] rank_of(later[i].spec_key()) < #[trigger] rank_of(later[j].spec_key()) by {
                    if j < e {
                        assert(rank_of(heads[i].spec_key()) < rank_of(heads[j].spec_key()));
                    } else if i > e {
                        assert(rank_of(heads[i - 1].spec_key()) < rank_of(heads[j - 1].spec_key()));
                    } else if i == e {
                        assert(rank_of(heads[j - 1].spec_key()) > want);
                    } else if j == e {
                        assert(rank_of(heads[i].spec_key()) < want);
                    } else {
                        assert(rank_of(heads[i].spec_key()) < want && rank_of(heads[j - 1].spec_key()) > want);
                    }
                }
            }
            self.lemma_respliced((store, &s1, &s0), &was, labels, (heads, later), (list, next), (0, e, fresh, size));
            let width = width_for(labels, fresh);
            let c0 = contents(&s0, labels, node, heads);
            let c2 = contents(store, labels, node, later);
            assert(c2 =~= c0.insert(e, b.head_of().held(b.place_of().slot_of(), width))) by {
                assert forall|j: int| 0 <= j < c2.len() implies #[trigger] c2[j] == c0.insert(e, b.head_of().held(b.place_of().slot_of(), width))[j] by {
                    if j != e {
                        assert(source(0, e, j) >= 0);
                    }
                }
            }
            assert(next.offset(store, e) == next.offset(&s1, e));
            assert(places(store, node)[e] == b.place_of());
            assert(made_as(store, &s0, labels, node, heads, b, (later, e)));
        }
        Some(b)
    }

    /// Drops the head of `key` from the record's packed list if the list has one and it is a
    /// bucket's that holds no edges, and returns whether it did.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(labels): Ghost<Labels>
        requires
            old(store).wf(),
            old(self).read_from(old(store)),
            tidy(old(store), &labels, old(self).node_of(), heads),
            super::super::is_packed(old(self).bytes@),
            list.named(old(self).bytes@),
            old(scratch).ready(),
        ensures
            final(scratch).ready(),
            r ==> exists|p: int| #[trigger] dropped(final(store), old(store), &labels, old(self).node_of(), heads, p, key),
            !r ==> *final(store) == *old(store),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(100))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::record) fn packed_drop<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        list: List,
        key: Key,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost was = *self;
            let ghost node = self.node_of();
            self.lemma_tidy_owned(store, &labels, heads);
            super::super::lemma_ranked(store, &labels, node, heads);
            self.lemma_packed(store, heads, list);
            Self::lemma_named_wf(store, list, self.bytes@);
            list.class.lemma_valid();
            store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
        }
        let want = super::super::extent::rank(key);
        let (from, to) = scratch.both();
        if read_whole(store, &list, from).is_none() {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let sought = seek(store, &list, from, want);
        let Some(Sought::At(entry)) = sought else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_offsets(list.ext(store), list.count as int, entry.index as int, list.count as int);
        }
        let Some(head) = from.get(entry.offset..entry.offset + FULL) else {
            return false;
        };
        if !peek_bare(head) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost p = entry.index as int;
            super::super::lemma_rank_unique(heads[p].spec_key(), key);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_offsets(list.ext(store), list.count as int, p, p + 1);
            lemma_offsets(list.ext(store), list.count as int, p + 1, list.count as int);
            let slot = Slot::Fit(entry.size);
            let written = bytes_of(store.owned(), (list.base + entry.offset) as nat, entry.size as nat);
            assert(written =~= list.ext(store).subrange(entry.offset as int, entry.offset + entry.size));
            assert(head@.subrange(0, entry.size as int) =~= written.subrange(0, entry.size as int));
            assert(heads[p].fits(slot));
            crate::bucket::lemma_fitted(heads[p], slot);
            heads[p].lemma_prefix(slot, written, head@);
            assert(heads[p].count_spec() == 0);
        }
        let change = Change::Drop;
        let Some((next, _)) = splice(store, list, (entry, change), from, to) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            lemma_respliced(store, &s0, list, next, p, change, heads[p], 0);
        }
        self.name_list(store, next);
        #[cfg(verus_keep_ghost)]
        proof! {
            let later = heads.remove(p);
            assert forall|j: int| 0 <= j < later.len() && source(2, p, j) >= 0
                implies #[trigger] later[j] == heads[source(2, p, j)] by {}
            assert(ordered(later)) by {
                assert forall|i: int, j: int| 0 <= i < j < later.len()
                    implies #[trigger] rank_of(later[i].spec_key()) < #[trigger] rank_of(later[j].spec_key()) by {
                    let (a, b) = (source(2, p, i), source(2, p, j));
                    assert(rank_of(heads[a].spec_key()) < rank_of(heads[b].spec_key()));
                }
            }
            self.lemma_respliced((store, &s1, &s0), &was, &labels, (heads, later), (list, next), (2, p, heads[p], 0));
            let c0 = contents(&s0, &labels, node, heads);
            let c2 = contents(store, &labels, node, later);
            assert(c2 =~= c0.remove(p)) by {
                assert forall|j: int| 0 <= j < c2.len() implies #[trigger] c2[j] == c0.remove(p)[j] by {
                    assert(source(2, p, j) >= 0);
                }
            }
            assert(unmade_as(store, &s0, &labels, node, heads, (p, later)));
            assert(dropped(store, &s0, &labels, node, heads, p, key));
        }
        true
    }

    /// Gives `bucket`, an inline bucket of the record's packed list whose entry lacks the room for
    /// an edge more, a target of `ids`, an entry of `size` bytes: the list is laid anew with the bucket's head
    /// moved there, holding what it held.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(j): Ghost<int>, Ghost(ids): Ghost<Ids>
        requires
            old(store).wf(),
            old(self).read_from(old(store)),
            old(store).spare() >= 2,
            tidy(old(store), labels, old(self).node_of(), heads),
            0 <= j < heads.len(),
            bucket.place_of() == places(old(store), old(self).node_of())[j],
            bucket.head_of() == heads[j],
            bucket.place_of() is Packed,
            bucket.head_of().is_inline(),
            width_for(labels, heads[j]).size() <= MAX_WIDTH,
            3 <= size <= 23,
            bucket.head_of().laid(Slot::Fit(size), width_for(labels, heads[j])),
            size >= 11 || bucket.head_of().takes_more(width_for(labels, heads[j]), (1, ids), size as int),
            old(scratch).ready(),
        ensures
            final(scratch).ready(),
            final(self).read_from(final(store)),
            final(self).node_of() == old(self).node_of(),
            exists|later: Seq<Head>| {
                &&& #[trigger] relisted(final(store), old(store), labels, old(self).node_of(), heads, later)
                &&& later[j] == r.head_of()
                &&& places(final(store), old(self).node_of())[j] == r.place_of()
            },
            r.head_of().spec_key() == bucket.head_of().spec_key(),
            r.spacious(width_for(labels, heads[j]), (1, ids)),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(100))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(crate) fn widen<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        labels: &Labels,
        bucket: &Bucket,
        size: u8,
    ) -> Bucket {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost was = *self;
            let ghost node = self.node_of();
            let ghost w = width_for(labels, heads[j]);
            self.lemma_widening(store, labels, heads, j);
        }
        let Some(list) = self.packed() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return *bucket;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_list_right(store, list);
            Self::lemma_named_wf(store, list, self.bytes@);
            list.class.lemma_valid();
            let ghost ext = list.ext(store);
            lemma_offsets(ext, list.count as int, j, list.count as int);
            assert(bucket.place_of() == list.place_at(store, j));
            assert(super::super::entry_ok(store, labels, node, heads, j));
            bucket.head_of().lemma_inline_least();
        }
        let Some((at, old, index)) = bucket.place_of_packed() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return *bucket;
        };
        let Ok(offset) = usize::try_from(at - list.base) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return *bucket;
        };
        let entry = Entry {
            index,
            offset,
            size: old,
        };
        let width = labels.width(bucket.key().label());
        let head = bucket.moved_to(Slot::Fit(size), width);
        #[cfg(verus_keep_ghost)]
        let change = Change::Swap(&head, size);
        let Some((next, put)) = swap(store, scratch, list, entry, (&head, size)) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return *bucket;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            lemma_respliced(store, &s0, list, next, j, change, head, size);
        }
        self.name_list(store, next);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_reswapped((store, &s1, &s0), &was, labels, heads, (list, next), (j, head, size));
            assert(next.offset(store, j) == next.offset(&s1, j));
            if size < 11 {
                bucket.head_of().lemma_takes_same(head, (bucket.place_of().slot_of(), Slot::Fit(size)), w, (1, ids), size as int);
            }
            let later = heads.update(j, head);
            assert(later[j] == head);
        }
        Bucket::new(
            Place::Packed {
                at: put,
                size,
                index,
            },
            head,
        )
    }
}
