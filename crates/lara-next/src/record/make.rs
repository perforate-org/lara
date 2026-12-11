//! Making a bucket for a key a node lacks: its head goes into the record, a list or a tree, which
//! grow to make room.

use super::tree::{LEAVES, TREE};
#[cfg(verus_keep_ghost)]
use super::tree::{dir_bytes, in_leaves, in_tree};
use super::{EMPTY, LIST, MOST, ONE, RECORD, Record, STRIDE, TWO, extent, tree};
#[cfg(verus_keep_ghost)]
use super::{
    FRONT, MARK, base_of, blank, bytes_at, contents, dir_of, entry_at, entry_ok, fresh_list,
    in_list, is_tree, kept_apart, lacks, leaves_of, lemma_entries_moved, lemma_inserted,
    lemma_listed, lemma_rank_unique, lemma_ranked, lemma_splits, lemma_tidy, len_of, list_ok,
    listed, made, made_as, moves, ordered, places, rank_of, room_of, shape_of, splits, tidy,
    total_of, width_for,
};
use crate::bucket::{Bucket, FULL, Head, Place, Slot};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Held, in_place, names_of, rewrote, saved};
use crate::edge::Key;
#[cfg(verus_keep_ghost)]
use crate::edge::Label;
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::labels::Labels;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, u16_bytes, u16_of, u32_bytes, u32_of, u64_bytes, u64_of, window};
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{
    NODE_RECORD, PAGE, SLAB_CLASSES, bytes_of, lemma_inside, lemma_outside, lemma_window,
    lemma_written_inside, lemma_written_outside, owned, placed_map, size_of,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Whether the node can take buckets of `missing` keys more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (missing <= self.room()),
    ))]
    pub(crate) fn has_room_for(&self, missing: usize) -> bool {
        match self.shape() {
            LIST if self.bytes[2] == TREE => {
                let leaves = usize::from(self.leaves());
                leaves <= usize::from(LEAVES) && missing <= usize::from(LEAVES) - leaves
            }
            _ => missing <= usize::from(LEAVES) - 2,
        }
    }

    /// Makes an empty bucket of `key`, which the node lacks. The caller made sure the node has
    /// room ([`Self::has_room_for`]) and the store can take a page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 2,
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            self.room() >= 1,
            lacks(heads, key),
        ensures
            r matches Some(b) && b.head_of().spec_key() == key && b.head_of().blank()
                && made(final(store), old(store), labels, self.node_of(), heads, b),
    ))]
    pub(crate) fn make<M: Memory>(
        mut self,
        store: &mut Store<M>,
        labels: &Labels,
        key: Key,
    ) -> Option<Bucket> {
        let fresh = Head::empty(key);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.bytes@[0] == store.record_bytes(self.node@)[0]);
            assert(self.bytes@[1] == store.record_bytes(self.node@)[1]);
            assert(self.bytes@[2] == store.record_bytes(self.node@)[2]);
            assert(window(self.bytes@, 8, 8) == window(store.record_bytes(self.node@), 8, 8));
        }
        match self.shape() {
            EMPTY => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                let made = self.start(store, labels, fresh);
                Some(made)
            }
            ONE => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_found(store, labels, heads, 0, 1, Slot::Full);
                }
                let one = self.any_head(store, Slot::Full, 1)?;
                let width = labels.width(one.key().label());
                if one.compacts(width) {
                    let moved = one.moved_to(Slot::Compact, width);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(seq![moved][0] == moved);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(heads));
                    let made = self.pair(store, labels, moved, fresh);
                    Some(made)
                } else {
                    let moved = (one.moved_to(Slot::Full, width), None);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(listed(moved)[0] == moved.0);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(heads));
                    self.to_list(store, labels, moved, fresh)
                }
            }
            TWO => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_found(store, labels, heads, 0, 1, Slot::Compact);
                    self.lemma_found(store, labels, heads, 1, 12, Slot::Compact);
                }
                let a = self.any_head(store, Slot::Compact, 1)?;
                let b = self.any_head(store, Slot::Compact, 12)?;
                let (wa, wb) = (labels.width(a.key().label()), labels.width(b.key().label()));
                #[cfg(verus_keep_ghost)]
                proof! {
                    a.head_of().lemma_widens(wa);
                    b.head_of().lemma_widens(wb);
                }
                let (ma, mb) = (a.moved_to(Slot::Full, wa), b.moved_to(Slot::Full, wb));
                let moved = (ma, Some(mb));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(listed(moved)[0] == ma && listed(moved)[1] == mb);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.to_list(store, labels, moved, fresh)
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let b = self.bytes@[0];
                    assert(b & 3 <= 3) by (bit_vector);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.push(store, labels, fresh)
            }
        }
    }

    /// Moves the node's heads, `moved` to full slots, to a new list, with `fresh` after them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == ONE || shape_of(self.bytes@) == TWO,
            moves(old(store), labels, self.node_of(), heads, listed(moved), Slot::Full),
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r matches Some(b) && b.head_of() == fresh && made(final(store), old(store), labels, self.node_of(), heads, b),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn to_list<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        moved: (Head, Option<Head>),
        fresh: Head,
    ) -> Option<Bucket> {
        let class = Class::fitting(STRIDE * 4)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            let ghost size = size_of(class.id());
            class.lemma_valid();
        }
        let base = store.take(class);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            store.lemma_bounded(base as int, size as int);
            let ghost taken = *store;
        }
        let len: u8 = match moved.1 {
            Some(_) => 2,
            None => 1,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(listed(moved).len() == len);
            assert(heads.len() == len);
            assert forall|i: int| 0 <= i < len implies #[trigger] listed(moved)[i].spec_key() == heads[i].spec_key() by {}
            assert(ordered(listed(moved))) by {
                if len == 2 {
                    assert(rank_of(heads[0].spec_key()) < rank_of(heads[1].spec_key()));
                }
            }
        }
        let p = extent::rank_among(moved, &fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| p <= i < len implies #[trigger] rank_of(heads[i].spec_key()) >= rank_of(fresh.spec_key()) by {
                assert(listed(moved)[i].spec_key() == heads[i].spec_key());
            }
            assert forall|i: int| 0 <= i < p implies #[trigger] rank_of(heads[i].spec_key()) < rank_of(fresh.spec_key()) by {
                assert(listed(moved)[i].spec_key() == heads[i].spec_key());
                lemma_rank_unique(heads[i].spec_key(), fresh.spec_key());
            }
            lemma_splits(heads, fresh.spec_key(), p as int);
        }
        extent::lay(store, base, moved, fresh, p);
        let at = base + u64::from(p) * STRIDE;
        let bytes = extent::hinted_front(len + 1, class.index(), base, (moved, &fresh, p));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost laid = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        let place = Place::Listed { at };
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = *store;
            let later = listed(moved).insert(p as int, fresh);
            let rb = before.record_bytes(node);
            let after = now.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(shape_of(after) == LIST) by {
                assert(after[0] == bytes@[0]);
                assert(LIST & 3 == LIST) by (bit_vector);
            }
            assert(len_of(after) == len + 1) by {
                assert(after[1] == bytes@[1]);
            }
            assert(after[2] as int == class.id()) by {
                assert(after[2] == bytes@[2]);
            }
            assert(window(after, 8, 8) =~= window(bytes@, 8, 8));
            assert(now.owned() == laid.owned());
            assert(now.owns(base as int, size as int)) by {
                assert forall|a: nat| base <= a < base + size implies #[trigger] now.owned().dom().contains(a) by {
                    assert(taken.owned().dom().contains(a));
                }
            }
            assert forall|i: int| 0 <= i <= heads.len() implies #[trigger] later[i].written(Slot::Full,
                bytes_of(now.owned(), (base + STRIDE * i) as nat, FULL as nat)) by {
                assert(0 <= i <= listed(moved).len());
                assert(later[i].written(Slot::Full, bytes_of(laid.owned(), (base + STRIDE * i) as nat, FULL as nat)));
            }
            lemma_listed(&before, &now, labels, node, heads, moved, fresh, (base, class.id()), p as int);
            assert(kept_apart(now.owned(), before.owned(), rb)) by {
                assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(before.owned(), rb, a as int)
                    implies now.owned().contains_key(a) && now.owned()[a] == before.owned()[a] by {
                    assert(taken.owned().contains_key(a));
                }
            }
            assert(fresh_list(now.owned(), after, before.owned(), rb));
        }
        let made = Bucket::new(place, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            let later = listed(moved).insert(p as int, fresh);
            listed(moved).insert_ensures(p as int, fresh);
            assert(places(store, node)[p as int] == entry_at(base as int, p as int));
            assert(made_as(store, &before, labels, node, heads, made, (later, p as int)));
        }
        Some(made)
    }

    /// Puts `fresh` into the node's tree, planting one over its full list first when it has none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 2,
            old(self).read_from(old(store)),
            tidy(old(store), labels, old(self).node_of(), heads),
            shape_of(old(self).bytes@) == LIST,
            is_tree(old(self).bytes@) || len_of(old(self).bytes@) == MOST,
            room_of(old(self).bytes@) >= 1,
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r.head_of() == fresh && made(final(store), old(store), labels, old(self).node_of(), heads, r),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn grow_tree<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        labels: &Labels,
        fresh: Head,
    ) -> Bucket {
        let list = self.list();
        let len = list.0;
        let class = list.1;
        let base = list.2;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost node = self.node@;
            let ghost rb = s0.record_bytes(node);
            if !is_tree(rb) {
                assert(list_ok(&s0, rb));
                assert(STRIDE * MOST > size_of((SLAB_CLASSES - 1) as int));
                assert(rb[2] as int == SLAB_CLASSES as int);
            }
            self.lemma_read(store);
            le::lemma_u16();
            le::lemma_u32();
            le::lemma_u64();
            self.lemma_heads(store, labels, heads);
            lemma_ranked(store, labels, node, heads);
            fresh.lemma_blank(Slot::Full, width_for(labels, fresh));
            assert(self.bytes@[0] == rb[0]);
            assert(self.bytes@[MARK as int] == rb[MARK as int]);
        }
        let (dir, leaves, total) = if class == TREE {
            #[cfg(verus_keep_ghost)]
            proof! {
                tree::lemma_holds_of(store, node, heads);
                tree::lemma_start_most(dir_of(store.owned(), rb), leaves_of(rb));
            }
            (self.dir(), self.leaves(), self.total())
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_entries(store, heads);
                assert(STRIDE * MOST > size_of((SLAB_CLASSES - 1) as int));
                assert(class as int == SLAB_CLASSES as int);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            let planted = tree::plant(store, base);
            (planted, 1, u32::from(len))
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            assert(total as int == heads.len());
            assert(heads.len() <= LEAVES * MOST);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let (at, grown) = tree::put(store, dir, leaves, &fresh);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s2 = *store;
            let ghost p = tree::split_at(heads, fresh.spec_key());
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.read_from(store));
        }
        self.save_tree(store, total + 1, dir, grown);
        let made = Bucket::new(Place::Listed { at }, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = store.record_bytes(node);
            tree::lemma_holds_same(store, &s2, dir as int, grown as int, heads.insert(p, fresh));
            tree::lemma_tree_made(&s0, store, labels, node, heads, fresh, p);
            if !is_tree(rb) {
                tree::lemma_submap(s1.owned(), s0.owned());
                tree::lemma_leaf_base(dir_bytes(s1.owned(), dir as int), 0);
            }
            assert(kept_apart(store.owned(), s0.owned(), rb)) by {
                assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !in_list(s0.owned(), rb, a as int)
                    implies store.owned().contains_key(a) && store.owned()[a] == s0.owned()[a] by {
                    if is_tree(rb) {
                        assert(s1 == s0);
                    } else {
                        assert(!(dir <= a < dir + PAGE));
                        assert(s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a]);
                        assert(!in_leaves(dir_bytes(s1.owned(), dir as int), 1, a as int));
                    }
                    assert(!in_tree(s1.owned(), dir as int, leaves as int, a as int));
                }
            }
            assert(fresh_list(store.owned(), after, s0.owned(), rb)) by {
                assert forall|a: int| #[trigger] in_list(store.owned(), after, a)
                    implies in_list(s0.owned(), rb, a) || !s0.owned().contains_key(a as nat) by {
                    assert(in_tree(store.owned(), dir as int, grown as int, a));
                    if is_tree(rb) {
                        assert(s1 == s0);
                    } else if in_tree(s1.owned(), dir as int, 1, a) && !(dir <= a < dir + PAGE) {
                        tree::lemma_leaf_base(dir_bytes(s1.owned(), dir as int), 0);
                        assert(base <= a < base + PAGE);
                    }
                }
            }
            assert(made_as(store, &s0, labels, node, heads, made, (heads.insert(p, fresh), p)));
        }
        made
    }

    /// Writes the record's front as naming the tree at `dir` of `leaves` leaves and `total` heads.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).read_from(old(store)),
            shape_of(old(store).record_bytes(old(self).node_of())) == LIST,
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() == old(store).spare(),
            final(store).nodes() == old(store).nodes(),
            final(store).owned() == old(store).owned(),
            final(store).area() == old(store).area(),
            forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
            forall|i: int| 0 <= i < old(store).nodes() && i != old(self).node_of()
                ==> #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
            final(store).record_bytes(old(self).node_of()).len() == NODE_RECORD,
            is_tree(final(store).record_bytes(old(self).node_of())),
            base_of(final(store).record_bytes(old(self).node_of())) == dir,
            leaves_of(final(store).record_bytes(old(self).node_of())) == leaves,
            total_of(final(store).record_bytes(old(self).node_of())) == total,
            final(store).record_bytes(old(self).node_of())[0] == old(store).record_bytes(old(self).node_of())[0],
            final(store).record_bytes(old(self).node_of()).subrange(RECORD as int, NODE_RECORD as int)
                == old(store).record_bytes(old(self).node_of()).subrange(RECORD as int, NODE_RECORD as int),
            final(self).node_of() == old(self).node_of(),
            final(self).read_from(final(store)),
    ))]
    pub(super) fn save_tree<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        total: u32,
        dir: u64,
        leaves: u16,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost node = self.node@;
            let ghost rb = store.record_bytes(node);
            assert(self.bytes@[0] == rb[0]);
            le::lemma_u16();
            le::lemma_u32();
            le::lemma_u64();
        }
        self.bytes[1] = 0;
        self.bytes[2] = TREE;
        le::put_u32(&mut self.bytes, 4, total);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b1 = self.bytes@;
            assert(window(b1, 4, 4) =~= u32_bytes(total));
        }
        le::put_u64(&mut self.bytes, 8, dir);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b2 = self.bytes@;
            assert(window(b2, 4, 4) =~= window(b1, 4, 4));
            assert(window(b2, 8, 8) =~= u64_bytes(dir));
        }
        le::put_u16(&mut self.bytes, 16, leaves);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(self.bytes@, 4, 4) =~= window(b2, 4, 4));
            assert(window(self.bytes@, 8, 8) =~= window(b2, 8, 8));
            assert(window(self.bytes@, 16, 2) =~= u16_bytes(leaves));
            assert(self.bytes@[0] == rb[0] && self.bytes@[2] == TREE);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &self.bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = store.record_bytes(node);
            assert(after.subrange(0, FRONT as int) =~= self.bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after[0] == rb[0] && after[2] == TREE);
            assert(window(after, 4, 4) =~= window(self.bytes@, 4, 4));
            assert(window(after, 8, 8) =~= window(self.bytes@, 8, 8));
            assert(window(after, 16, 2) =~= window(self.bytes@, 16, 2));
        }
    }

    /// Where a head of `key`, which none of the list's heads has, goes among them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            tidy(store, labels, self.node_of(), heads),
            shape_of(self.bytes@) == LIST,
            !is_tree(self.bytes@),
            lacks(heads, key),
        ensures
            splits(heads, key, r as int),
            base_of(self.bytes@) + STRIDE * len_of(self.bytes@) <= u64::MAX,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn split<M: Memory>(&self, store: &Store<M>, labels: &Labels, key: Key) -> u8 {
        let list = self.list();
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_heads(store, labels, heads);
            lemma_ranked(store, labels, self.node_of(), heads);
            self.lemma_entries(store, heads);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let p = extent::seek(store, list.2, list.0, extent::rank(key));
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_splits(heads, key, p as int);
        }
        p
    }

    /// Puts `fresh` into the list where its key ranks, moving it to a larger extent when it is full.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 2,
            old(self).read_from(old(store)),
            tidy(old(store), labels, old(self).node_of(), heads),
            shape_of(old(self).bytes@) == LIST,
            room_of(old(self).bytes@) >= 1,
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r matches Some(b) && b.head_of() == fresh && made(final(store), old(store), labels, old(self).node_of(), heads, b),
    ))]
    fn push<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        labels: &Labels,
        fresh: Head,
    ) -> Option<Bucket> {
        let list = self.list();
        if list.1 == TREE || list.0 == MOST {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            let grown = self.grow_tree(store, labels, fresh);
            return Some(grown);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        self.push_list(store, labels, fresh)
    }

    /// Puts `fresh` into the list, which is not full, where its key ranks, moving it to a larger
    /// extent when the extent is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 2,
            old(self).read_from(old(store)),
            tidy(old(store), labels, old(self).node_of(), heads),
            shape_of(old(self).bytes@) == LIST,
            !is_tree(old(self).bytes@),
            len_of(old(self).bytes@) < MOST,
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r matches Some(b) && b.head_of() == fresh && made(final(store), old(store), labels, old(self).node_of(), heads, b),
    ))]
    fn push_list<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        labels: &Labels,
        fresh: Head,
    ) -> Option<Bucket> {
        let list = self.list();
        let len = list.0;
        let class = list.1;
        let base = list.2;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.bytes@[2] == store.record_bytes(self.node@)[2]);
            self.lemma_heads(store, labels, heads);
            lemma_ranked(store, labels, self.node@, heads);
            self.lemma_entries(store, heads);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let p = self.split(store, labels, fresh.key());
        let class = Class::of(class)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            let ghost rb = before.record_bytes(node);
            let ghost old_base = base;
            assert(self.bytes@[0] == rb[0] && self.bytes@[1] == rb[1]);
            assert(self.bytes@[MARK as int] == rb[MARK as int]);
            assert(window(self.bytes@, 8, 8) == window(rb, 8, 8));
            store.lemma_bounded(base as int, size_of(class.id()) as int);
            let ghost moved = false;
        }
        let (mut base, mut class) = (base, class);
        if u64::from(len) * STRIDE + STRIDE > class.bytes() {
            let (to, larger) = extent::relocate(store, (base, class), len)?;
            base = to;
            class = larger;
            le::put_u64(&mut self.bytes, 8, base);
            self.bytes[2] = class.index();
            #[cfg(verus_keep_ghost)]
            proof! {
                moved = true;
                assert(forall|a: nat| to <= a < to + size_of(larger.id()) ==> !#[trigger] before.owned().contains_key(a));
                le::lemma_u64();
                assert(window(self.bytes@, 8, 8) =~= u64_bytes(base));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost relocated = *store;
            let ghost n = STRIDE * len;
            let ghost placed = self.bytes@;
            assert(bytes_of(relocated.owned(), base as nat, n as nat) == bytes_of(before.owned(), old_base as nat, n as nat));
            assert(base_of(placed) == base);
        }
        let at = extent::put_entry(store, (base, len), p, &fresh);
        extent::count_in(&mut self.bytes, (p, len), &fresh);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &self.bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = store.record_bytes(node);
            assert(after.subrange(0, FRONT as int) =~= self.bytes@);
            assert(self.bytes@[MARK as int] == rb[MARK as int]);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after[0] == self.bytes@[0] && after[1] == self.bytes@[1] && after[2] == self.bytes@[2]);
            assert(window(after, 8, 8) == window(self.bytes@, 8, 8));
            assert(window(self.bytes@, 8, 8) =~= window(placed, 8, 8));
            lemma_entries_moved(relocated.owned(), before.owned(), base as int, old_base as int, len as int);
            assert forall|i: int| 0 <= i < len implies bytes_at(&before, node, places(&before, node)[i])
                == #[trigger] bytes_of(relocated.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
                assert(STRIDE * i <= STRIDE * len) by (nonlinear_arith)
                    requires 0 <= i < len;
                assert(old_base + STRIDE * len <= u64::MAX);
                assert(((old_base + STRIDE * i) as u64) as int == old_base + STRIDE * i);
                assert(places(&before, node)[i] == entry_at(old_base as int, i));
                assert(bytes_of(relocated.owned(), (base + STRIDE * i) as nat, FULL as nat)
                    == bytes_of(before.owned(), (old_base + STRIDE * i) as nat, FULL as nat));
            }
            assert forall|i: int| 0 <= i < p implies bytes_at(&before, node, places(&before, node)[i])
                == #[trigger] bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
                assert(bytes_of(relocated.owned(), (base + STRIDE * i) as nat, FULL as nat)
                    == bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat));
            }
            assert forall|i: int| p < i <= len implies bytes_at(&before, node, places(&before, node)[i - 1])
                == #[trigger] bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
                assert(bytes_at(&before, node, places(&before, node)[i - 1])
                    == bytes_of(relocated.owned(), (base + STRIDE * (i - 1)) as nat, FULL as nat));
            }
            lemma_inserted(&before, store, labels, node, heads, fresh, (base, class.id()), p as int);
            if moved {
                assert(forall|a: nat| base <= a < base + size_of(class.id()) ==> !#[trigger] before.owned().contains_key(a));
            } else {
                assert(after[2] == rb[2] && base == old_base);
            }
            assert(!is_tree(after) && !is_tree(rb) && shape_of(after) == LIST);
            lemma_moved_fresh(store.owned(), after, before.owned(), rb);
        }
        let made = Bucket::new(Place::Listed { at }, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(made_as(store, &before, labels, node, heads, made, (heads.insert(p as int, fresh), p as int)));
        }
        Some(made)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Makes the first bucket of a node that has none: `fresh`, alone in the record.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == EMPTY,
            blank(fresh),
        ensures
            r.head_of() == fresh,
            made(final(store), old(store), labels, self.node_of(), heads, r),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn start<M: Memory>(&self, store: &mut Store<M>, labels: &Labels, fresh: Head) -> Bucket {
        let name = fresh.blank_name();
        let [n0, n1, n2] = name;
        let mut bytes = [0; RECORD];
        bytes[0] = ONE;
        bytes[1] = n0;
        bytes[2] = n1;
        bytes[3] = n2;
        #[cfg(verus_keep_ghost)]
        proof! {
            let held = bytes@.subrange(1, 24);
            assert(held.subrange(0, 3) =~= name@);
            assert(fresh.written(Slot::Full, held));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            assert(bytes@[0] == ONE);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        let place = self.place(1, Slot::Full);
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = before.record_bytes(node);
            let after = store.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after.subrange(1, 24) =~= bytes@.subrange(1, 24));
            assert(shape_of(after) == ONE) by {
                assert(after[0] == bytes@[0]);
                assert(ONE & 3 == ONE) by (bit_vector);
            }
            assert(shape_of(rb) == EMPTY) by {
                assert(rb[0] == self.bytes@[0]);
            }
            let later = seq![fresh];
            let w = width_for(labels, fresh);
            fresh.lemma_blank(Slot::Full, w);
            assert(places(store, node) == seq![place]);
            assert(tidy(store, labels, node, later));
            contents(&before, labels, node, heads).insert_ensures(0, Held::empty(fresh.spec_key()));
            assert(contents(store, labels, node, later) =~= contents(&before, labels, node, heads).insert(0, Held::empty(fresh.spec_key())));
            assert(kept_apart(store.owned(), before.owned(), rb));
        }
        let made = Bucket::new(place, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(made_as(store, &before, labels, node, heads, made, (seq![fresh], 0)));
        }
        made
    }

    /// An empty bucket of `key` where a node with no buckets would have its first, if it has
    /// none, to fill before [`Self::start_with`] writes it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(b) ==> self.is_bare() && b.place_of() == self.place_spec(1, Slot::Full)
                && b.place_of().slot_of() == Slot::Full && b.head_of().blank() && b.head_of().spec_key() == key,
    ))]
    pub(crate) fn bare(&self, key: Key) -> Option<Bucket> {
        if self.shape() != EMPTY {
            return None;
        }
        Some(Bucket::new(self.place(1, Slot::Full), Head::empty(key)))
    }

    /// Makes the first bucket of a node that has none: `b`, as [`Self::bare`] placed it, alone in
    /// the record.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            self.is_bare(),
            b.place_of() == self.place_spec(1, Slot::Full),
            b.head_of().fits(Slot::Full),
            b.head_of().laid(Slot::Full, width_for(labels, b.head_of())),
        ensures
            made(final(store), old(store), labels, self.node_of(), heads, *b),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves the indices in bounds"
    )]
    pub(crate) fn start_with<M: Memory>(&self, store: &mut Store<M>, labels: &Labels, b: &Bucket) {
        let mut head = [0; FULL];
        let _len = b.encode(&mut head);
        let mut bytes = [0; RECORD];
        bytes[0] = ONE;
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= FULL,
                bytes@.len() == RECORD,
                bytes@[0] == ONE,
                forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j + 1] == head@[j],
            decreases FULL - i,
        ))]
        while i < FULL {
            bytes[i + 1] = head[i];
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let held = bytes@.subrange(1, 24);
            assert(held =~= head@);
            assert(b.head_of().written(Slot::Full, held));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let place = self.place_spec(1, Slot::Full);
            let fresh = b.head_of();
            let rb = before.record_bytes(node);
            let after = store.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after.subrange(1, 24) =~= bytes@.subrange(1, 24));
            assert(shape_of(after) == ONE) by {
                assert(after[0] == bytes@[0]);
                assert(ONE & 3 == ONE) by (bit_vector);
            }
            assert(shape_of(rb) == EMPTY) by {
                assert(rb[0] == self.bytes@[0]);
            }
            let later = seq![fresh];
            let w = width_for(labels, fresh);
            let held = fresh.held(Slot::Full, w);
            assert(places(store, node) == seq![place]);
            assert(tidy(store, labels, node, later));
            contents(&before, labels, node, heads).insert_ensures(0, held);
            assert(contents(store, labels, node, later) =~= contents(&before, labels, node, heads).insert(0, held));
            assert(kept_apart(store.owned(), before.owned(), rb));
            assert(made_as(store, &before, labels, node, heads, *b, (seq![fresh], 0)));
        }
    }

    /// Makes the second bucket of a node with one: its head `one`, moved to a compact slot, then
    /// `fresh`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == ONE,
            moves(old(store), labels, self.node_of(), heads, seq![one], Slot::Compact),
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r.head_of() == fresh,
            made(final(store), old(store), labels, self.node_of(), heads, r),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn pair<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        one: Head,
        fresh: Head,
    ) -> Bucket {
        let below = extent::rank(fresh.key()) < extent::rank(one.key());
        let (one_at, fresh_at): (usize, usize) = if below { (12, 1) } else { (1, 12) };
        let mut bytes = [0; RECORD];
        bytes[0] = TWO;
        put_head(&mut bytes, one_at, Slot::Compact, &one);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost first = bytes@;
        }
        let name = fresh.blank_name();
        le::put(&mut bytes, fresh_at, &name);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(fits(first, fresh_at as int, 3));
            let held = bytes@.subrange(fresh_at as int, fresh_at + 11);
            assert(held.subrange(0, 3) =~= name@);
            assert forall|i: int| 3 <= i < 11 implies held[i] == 0 by {
                assert(held[i] == first[fresh_at + i]);
            }
            assert(fresh.written(Slot::Compact, held));
            assert(bytes@.subrange(one_at as int, one_at + 11) =~= first.subrange(one_at as int, one_at + 11));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            assert(bytes@[0] == TWO);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        let place = self.place(if below { 1 } else { 12 }, Slot::Compact);
        let made = Bucket::new(place, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = before.record_bytes(node);
            let after = store.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after.subrange(1, 12) =~= bytes@.subrange(1, 12));
            assert(after.subrange(12, 23) =~= bytes@.subrange(12, 23));
            assert(shape_of(after) == TWO) by {
                assert(after[0] == bytes@[0]);
                assert(TWO & 3 == TWO) by (bit_vector);
            }
            assert(heads.len() == 1);
            assert(seq![one][0] == one);
            assert(seq![one][0].spec_key() == heads[0].spec_key());
            assert(one.spec_key() != fresh.spec_key());
            lemma_rank_unique(one.spec_key(), fresh.spec_key());
            let p: int = if below { 0 } else { 1 };
            let later = heads.insert(p, fresh).update(1 - p, one);
            heads.insert_ensures(p, fresh);
            assert(later.len() == 2 && later[p] == fresh && later[1 - p] == one);
            fresh.lemma_blank(Slot::Compact, width_for(labels, fresh));
            assert(one.fits(Slot::Compact) && one.laid(Slot::Compact, width_for(labels, one)));
            assert(places(store, node) == seq![self.place_spec(1, Slot::Compact), self.place_spec(12, Slot::Compact)]);
            assert(places(store, node)[p] == place);
            assert(entry_ok(store, labels, node, later, 0));
            assert(entry_ok(store, labels, node, later, 1));
            assert(ordered(later)) by {
                assert(rank_of(later[0].spec_key()) < rank_of(later[1].spec_key()));
            }
            lemma_tidy(store, labels, node, later);
            let cb = contents(&before, labels, node, heads);
            cb.insert_ensures(p, Held::empty(fresh.spec_key()));
            assert(contents(store, labels, node, later) =~= cb.insert(p, Held::empty(fresh.spec_key()))) by {
                if p == 0 {
                    assert(cb.insert(p, Held::empty(fresh.spec_key()))[1int] == cb[0]);
                }
            }
            assert(kept_apart(store.owned(), before.owned(), rb));
            assert(made_as(store, &before, labels, node, heads, made, (later, p)));
        }
        made
    }
}

/// Writes `head` into `bytes` at `at` for `slot`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        at + slot.size() <= RECORD,
    ensures
        head.written(slot, final(bytes)@.subrange(at as int, at + slot.size())),
        forall|i: int| 0 <= i < RECORD && !(at <= i < at + slot.size()) ==> #[trigger] final(bytes)@[i] == old(bytes)@[i],
))]
pub(super) fn put_head(bytes: &mut [u8; RECORD], at: usize, slot: Slot, head: &Head) {
    let mut out = [0; FULL];
    let len = head.encode(slot, &mut out);
    let data = le::slice(&out, 0, len);
    le::put(bytes, at, data);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(data@ =~= out@.subrange(0, slot.size()));
        assert(data@.subrange(0, slot.size()) =~= data@);
        assert(bytes@.subrange(at as int, at + slot.size()) =~= data@);
        head.lemma_prefix(slot, out@, data@);
    }
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_blank_held;

/// A list that is where it was, or an extent the graph did not own, is a fresh list.
proof fn lemma_moved_fresh(after: Map<nat, u8>, now: Seq<u8>, before: Map<nat, u8>, was: Seq<u8>)
    requires
        !is_tree(now),
        !is_tree(was),
        shape_of(now) == LIST,
        shape_of(was) == LIST,
        (base_of(now) == base_of(was) && now[2] == was[2])
            || forall|a: nat| base_of(now) <= a < base_of(now) + size_of(now[2] as int) ==> !#[trigger] before.contains_key(a),
    ensures
        fresh_list(after, now, before, was),
{
    assert forall|a: int| #[trigger] in_list(after, now, a) implies in_list(before, was, a) || !before.contains_key(a as nat) by {
        if !(base_of(now) == base_of(was) && now[2] == was[2]) {
            assert(base_of(now) <= (a as nat) < base_of(now) + size_of(now[2] as int));
        }
    }
}
}
