//! Making a bucket for a key a node lacks: its head goes into the record, a list or a tree, which
//! grow to make room.

#[cfg(verus_keep_ghost)]
use super::STRIDE;
use super::tree::{LEAVES, TREE};
#[cfg(verus_keep_ghost)]
use super::tree::{dir_bytes, in_leaves, in_tree};
use super::{EMPTY, LIST, MOST, ONE, RECORD, Record, TWO, extent, packed, tree};
#[cfg(verus_keep_ghost)]
use super::{
    FRONT, MARK, base_of, blank, bytes_at, contents, dir_of, entry_at, entry_ok, fresh_list,
    in_list, is_tree, kept_apart, lacks, leaves_of, lemma_entries_moved, lemma_offsets,
    lemma_rank_unique, lemma_ranked, lemma_splits, lemma_tidy, len_of, list_base, list_ok, listed,
    moves, offset_in, ordered, places, rank_of, redone, room_of, shape_of, splits, tidy, total_of,
    width_for,
};
use crate::bucket::{Bucket, FULL, Head, Place, Scratch, Slot};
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
use crate::store::Store;
use crate::store::ids::Ids;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, u16_bytes, u16_of, u32_bytes, u32_of, u64_bytes, u64_of, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{
    NODE_RECORD, PAGE, SLAB_CLASSES, bytes_of, lemma_inside, lemma_outside, lemma_window,
    lemma_written_inside, lemma_written_outside, owned, placed_map, size_of,
};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// The node's one bucket, if its edges lie in its head and fill it past a compact slot: moved
    /// out, they leave the record room for a second head, where a list would have to hold both.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            self.read_from(store),
            tidy(store, labels, self.node_of(), heads),
        ensures
            r matches Some(b) ==> {
                &&& heads.len() == 1
                &&& b.head_of() == heads[0]
                &&& b.place_of() == places(store, self.node_of())[0]
                &&& b.place_of() is Record
                &&& b.place_of().slot_of() == Slot::Full
                &&& b.head_of().is_inline()
                &&& b.head_of().count_spec() >= 1
            },
    ))]
    pub(crate) fn crowded<M: Memory>(&self, store: &Store<M>, labels: &Labels) -> Option<Bucket> {
        if self.shape() != ONE {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
            self.lemma_found(store, labels, heads, 0, 1, Slot::Full);
        }
        let one = self.any_head(store, Slot::Full, 1)?;
        let width = labels.width(one.key().label());
        #[cfg(verus_keep_ghost)]
        proof! {
            one.head_of().lemma_uncompact(width);
        }
        if one.compacts(width) { None } else { Some(one) }
    }
}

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

    /// How many keys more the node can take buckets of, whatever keys leave it in between
    /// ([`Self::has_room_for`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == if self.room() > 0 { self.room() } else { 0 },
    ))]
    pub(crate) fn spare_keys(&self) -> u16 {
        match self.shape() {
            LIST if self.bytes[2] == TREE => LEAVES.saturating_sub(self.leaves()),
            _ => LEAVES - 2,
        }
    }

    /// Makes an empty bucket of the key `of.0`, which the node lacks, with room for `of.1` edges
    /// where its head can hold them. The caller made sure the node has
    /// room ([`Self::has_room_for`]) and the store can take a page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 3 || snug(old(store), labels, self.node_of(), heads),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            self.room() >= 1,
            lacks(heads, of.0),
            old(scratch).ready(),
        ensures
            final(scratch).ready(),
            r matches Some(b) && b.head_of().spec_key() == of.0 && b.head_of().blank()
                && made(final(store), old(store), labels, self.node_of(), heads, b)
                && b.spacious(width_for(labels, b.head_of()), (of.1.0 as int, of.1.1)),
            snug(old(store), labels, self.node_of(), heads) ==> final(store).spare() >= old(store).spare(),
    ))]
    pub(crate) fn make<M: Memory>(
        mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        labels: &Labels,
        of: (Key, (u8, Ids)),
    ) -> Option<Bucket> {
        let (key, more) = of;
        let fresh = Head::empty(key);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.bytes@[0] == store.record_bytes(self.node@)[0]);
            assert(self.bytes@[1] == store.record_bytes(self.node@)[1]);
            assert(self.bytes@[2] == store.record_bytes(self.node@)[2]);
            assert(window(self.bytes@, 8, 8) == window(store.record_bytes(self.node@), 8, 8));
            self.lemma_read(store);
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
                    self.lay_list(store, labels, moved, fresh, more)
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
                self.lay_list(store, labels, moved, fresh, more)
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let b = self.bytes@[0];
                    assert(b & 3 <= 3) by (bit_vector);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.push(store, scratch, labels, fresh, more)
            }
        }
    }

    /// Whether the node has no bucket.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.is_bare(),
    ))]
    pub(crate) fn has_none(&self) -> bool {
        self.shape() == EMPTY
    }

    /// Lays a list of empty buckets of `keys`, rising, for the node, which has no bucket: all its
    /// heads at once, where [`Self::make`] would lay the list anew for each. Returns the list's
    /// offset, and in `spots` where each bucket lies in it and the bytes of its slot, which has
    /// room for as many inline edges as its key is paired with.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            self.read_from(old(store)),
            self.is_bare(),
            1 <= keys@.len() <= MOST,
            forall|i: int, j: int| 0 <= i < j < keys@.len() ==> rank_of(#[trigger] keys@[i].0) < rank_of(#[trigger] keys@[j].0),
        ensures
            r matches Some(base) && exists|later: Seq<Head>| #[trigger] laid_blank(final(store), old(store), labels, self.node_of(), keys@, later, (base, final(spots)@)),
    ))]
    pub(crate) fn lay_blanks<M: Memory>(
        self,
        store: &mut Store<M>,
        labels: &Labels,
        keys: &[(Key, (u8, Ids))],
        spots: &mut Vec<(usize, u8)>,
    ) -> Option<u64> {
        // Twenty heads, each in a full slot, and their front fit 512 bytes: 32 + 20 * 23.
        if keys.len() <= 20 {
            self.lay_in::<512, M>(store, labels, keys, spots)
        } else {
            self.lay_in::<{ packed::MOST_BYTES }, M>(store, labels, keys, spots)
        }
    }

    /// [`Self::lay_blanks`] with the list laid out in `N` bytes: fewer for a short list, as
    /// clearing them costs by the byte.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            self.read_from(old(store)),
            self.is_bare(),
            1 <= keys@.len() <= MOST,
            forall|i: int, j: int| 0 <= i < j < keys@.len() ==> rank_of(#[trigger] keys@[i].0) < rank_of(#[trigger] keys@[j].0),
            N == packed::MOST_BYTES || (N == 512 && keys@.len() <= 20),
        ensures
            r matches Some(base) && exists|later: Seq<Head>| #[trigger] laid_blank(final(store), old(store), labels, self.node_of(), keys@, later, (base, final(spots)@)),
    ))]
    fn lay_in<const N: usize, M: Memory>(
        mut self,
        store: &mut Store<M>,
        labels: &Labels,
        keys: &[(Key, (u8, Ids))],
        spots: &mut Vec<(usize, u8)>,
    ) -> Option<u64> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost node = self.node_of();
            self.lemma_read(store);
        }
        let laying = blanks::<N>(labels, keys, spots);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost laid = choose|laid: Seq<Head>| #[trigger] blanks_laid(laying, labels, keys@, spots@, laid);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(laid));
        let list = laying.finish(store)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            self.lemma_read_kept(store, &s0);
            list.class.lemma_valid();
            packed::lemma_class_page(list.class.id());
        }
        self.name_list(store, list);
        #[cfg(verus_keep_ghost)]
        proof! {
            let ext = list.ext(store);
            let count = keys@.len() as int;
            list.lemma_owned_same(store, &s1, laid);
            assert forall|i: int| 0 <= i < laid.len()
                implies #[trigger] laid[i].laid(Slot::Fit(ext[i]), width_for(labels, laid[i])) by {
                assert(list.ext(&s1)[i] == laying.size_of_head(i));
            }
            self.lemma_named_fresh(store, labels, list, laid);
            self.lemma_read(store);
            assert forall|i: int| 0 <= i < count implies {
                &&& list.base + spots@[i].0 <= u64::MAX
                &&& #[trigger] places(store, node)[i] == Place::Packed { at: (list.base + spots@[i].0) as u64, size: spots@[i].1, index: i as u8 }
            } by {
                lemma_offsets(ext, count, i, count);
                assert(list.offset(&s1, i) == laying.offset_of(i));
                assert(list.ext(&s1)[i] == laying.size_of_head(i));
                assert(laid[i].blank());
                assert(ext == list.ext(&s1));
                assert(list.offset(&s1, i) == offset_in(ext, count, i));
                assert(spots@[i].0 as int == offset_in(ext, count, i));
                assert(offset_in(ext, count, i) <= list.used <= size_of(list.class.id()));
                assert(list.base + size_of(list.class.id()) <= u64::MAX);
                assert(places(store, node)[i] == list.place_at(store, i));
            }
            assert(kept_apart(store.owned(), s0.owned(), s0.record_bytes(node)));
            assert(fresh_list(store.owned(), store.record_bytes(node), s0.owned(), s0.record_bytes(node))) by {
                assert forall|a: int| #[trigger] in_list(store.owned(), store.record_bytes(node), a)
                    implies in_list(s0.owned(), s0.record_bytes(node), a) || !s0.owned().contains_key(a as nat) by {
                    assert(in_list(store.owned(), self.bytes@, a));
                }
            }
            assert(redone(store, &s0, node));
            assert(laid_blank(store, &s0, labels, node, keys@, laid, (list.base, spots@)));
        }
        Some(list.base)
    }

    /// Moves the node's heads, `moved` to full slots, to a new list, with `fresh` after them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            old(self).read_from(old(store)),
            tidy(old(store), labels, old(self).node_of(), heads),
            shape_of(old(self).bytes@) == ONE || shape_of(old(self).bytes@) == TWO,
            moves(old(store), labels, old(self).node_of(), heads, listed(moved), Slot::Full),
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r matches Some(b) && b.head_of() == fresh && made(final(store), old(store), labels, old(self).node_of(), heads, b)
                && b.spacious(width_for(labels, fresh), (more.0 as int, more.1)),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(200))]
    #[expect(
        clippy::as_conversions,
        reason = "an offset within a page widens to the store's"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the heads as laid are for the proofs")
    )]
    fn lay_list<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        labels: &Labels,
        moved: (Head, Option<Head>),
        fresh: Head,
        more: (u8, Ids),
    ) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost was = *self;
            let ghost node = self.node_of();
            let ghost mv = listed(moved);
            self.lemma_read(store);
            lemma_ranked(store, labels, node, heads);
            assert(mv.len() == heads.len());
            if mv.len() == 2 {
                assert(rank_of(heads[0].spec_key()) < rank_of(heads[1].spec_key()));
                assert(mv[1] == moved.1.unwrap());
            }
            assert(mv[0] == moved.0);
            assert forall|k: int| 0 <= k < mv.len() implies {
                &&& #[trigger] rank_of(mv[k].spec_key()) != rank_of(fresh.spec_key())
                &&& mv[k].fits(Slot::Full)
                &&& mv[k].laid(Slot::Full, width_for(labels, mv[k]))
            } by {
                lemma_rank_unique(mv[k].spec_key(), fresh.spec_key());
                assert(mv[k].spec_key() == heads[k].spec_key());
            }
            let ghost mut laid: Seq<Head> = Seq::empty();
        }
        let width = labels.width(fresh.key().label());
        let size = fresh.fit(width, more);
        #[cfg(verus_keep_ghost)]
        proof! {
            fresh.lemma_blank(Slot::Fit(size), width);
        }
        let laying_out = lay_moved(labels, moved, &fresh, size);
        let (laying, at, ahead) = laying_out?;
        let count: usize = if moved.1.is_some() { 3 } else { 2 };
        #[cfg(verus_keep_ghost)]
        proof! {
            laid = choose|laid: Seq<Head>| #[trigger] laid_with(laying, labels, mv, (fresh, size), (ahead as int, at as int), laid);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(laid));
        let list = laying.finish(store)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            self.lemma_read_kept(store, &s0);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            list.class.lemma_valid();
            packed::lemma_class_page(list.class.id());
            lemma_offsets(list.ext(store), count as int, ahead as int, count as int);
            assert(list.offset(store, ahead as int) == laying.offset_of(ahead as int));
            assert(at == list.offset(store, ahead as int));
            assert(at <= list.used <= size_of(list.class.id()));
        }
        self.name_list(store, list);
        let made = Bucket::new(
            Place::Packed {
                at: list.base + at as u64,
                size,
                index: ahead,
            },
            fresh,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = ahead as int;
            let ext = list.ext(store);
            assert(list.offset(&s1, p) == at);
            assert(list.ext(&s1)[p] == size);
            assert(list.holds(&s1, laid));
            list.lemma_owned_same(store, &s1, laid);
            assert forall|i: int| 0 <= i < laid.len()
                implies #[trigger] laid[i].laid(Slot::Fit(ext[i]), width_for(labels, laid[i])) by {}
            self.lemma_named_fresh(store, labels, list, laid);
            let cb = contents(&s0, labels, node, heads);
            let ca = contents(store, labels, node, laid);
            let ce = cb.insert(p, made.head_of().held(made.place_of().slot_of(), width_for(labels, fresh)));
            assert(laid[p] == fresh);
            assert(ca =~= ce) by {
                assert forall|i: int| 0 <= i < laid.len() implies #[trigger] ca[i] == ce[i] by {
                    if i != p {
                        let k = if i < p { i } else { i - 1 };
                        assert(ce[i] == cb[k]);
                    }
                }
            }
            assert(places(store, node)[p] == made.place_of());
            assert(made_as(store, &s0, labels, node, heads, made, (laid, p)));
            assert(kept_apart(store.owned(), s0.owned(), s0.record_bytes(node)));
            assert(fresh_list(store.owned(), store.record_bytes(node), s0.owned(), s0.record_bytes(node))) by {
                assert forall|a: int| #[trigger] in_list(store.owned(), store.record_bytes(node), a)
                    implies in_list(s0.owned(), s0.record_bytes(node), a) || !s0.owned().contains_key(a as nat) by {
                    self.lemma_read(store);
                    assert(in_list(store.owned(), self.bytes@, a));
                }
            }
        }
        Some(made)
    }

    /// Puts `fresh` into the node's tree, planting one over its full list first when it has none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 3,
            old(self).read_from(old(store)),
            tidy(old(store), labels, old(self).node_of(), heads),
            shape_of(old(self).bytes@) == LIST,
            is_tree(old(self).bytes@) || len_of(old(self).bytes@) == MOST,
            room_of(old(self).bytes@) >= 1,
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r matches Some(b) && b.head_of() == fresh && made(final(store), old(store), labels, old(self).node_of(), heads, b)
                && b.place_of() is Listed,
    ))]
    fn grow_tree<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        labels: &Labels,
        fresh: Head,
    ) -> Option<Bucket> {
        let list = self.list();
        let len = list.0;
        let class = list.1;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost node = self.node@;
            let ghost rb = s0.record_bytes(node);
            self.lemma_read(store);
            le::lemma_u16();
            le::lemma_u32();
            le::lemma_u64();
            self.lemma_heads(store, labels, heads);
            lemma_ranked(store, labels, node, heads);
            fresh.lemma_blank(Slot::Full, width_for(labels, fresh));
            assert(self.bytes@[0] == rb[0]);
            assert(self.bytes@[MARK as int] == rb[MARK as int]);
            let ghost mut full = heads;
        }
        let (dir, leaves, total) = if class == TREE {
            #[cfg(verus_keep_ghost)]
            proof! {
                tree::lemma_holds_of(store, node, heads);
                tree::lemma_start_most(dir_of(store.owned(), rb), leaves_of(rb));
                tree::lemma_moves_self(store, labels, node, heads);
            }
            (self.dir(), self.leaves(), self.total())
        } else {
            let packed = self.packed()?;
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            let dir = self.plant_list(store, labels, packed);
            #[cfg(verus_keep_ghost)]
            proof! {
                full = choose|f: Seq<Head>| #[trigger] planted(store, &s0, labels, node, heads, f, dir);
            }
            (dir, 1, u32::from(len))
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            assert(total as int == heads.len());
            assert(heads.len() <= LEAVES * MOST);
            assert(lacks(full, fresh.spec_key())) by {
                assert forall|i: int| 0 <= i < full.len() implies #[trigger] full[i].spec_key() != fresh.spec_key() by {
                    assert(full[i].spec_key() == heads[i].spec_key());
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(full));
        let (at, grown) = tree::put(store, dir, leaves, &fresh);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s2 = *store;
            let ghost p = tree::split_at(full, fresh.spec_key());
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
            tree::lemma_holds_same(store, &s2, dir as int, grown as int, full.insert(p, fresh));
            tree::lemma_tree_made(&s0, store, labels, node, (heads, full), fresh, p);
            assert(kept_apart(store.owned(), s0.owned(), rb)) by {
                assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !in_list(s0.owned(), rb, a as int)
                    implies store.owned().contains_key(a) && store.owned()[a] == s0.owned()[a] by {
                    if is_tree(rb) {
                        assert(s1 == s0);
                    } else {
                        assert(s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a]);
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
                    } else if !in_tree(s1.owned(), dir as int, 1, a) && s0.owned().contains_key(a as nat) && !in_list(s0.owned(), rb, a) {
                        assert(s1.owned().contains_key(a as nat));
                    }
                }
            }
            assert(made_as(store, &s0, labels, node, heads, made, (full.insert(p, fresh), p)));
        }
        Some(made)
    }

    /// Moves the heads of the node's full packed list to full slots in the one leaf of a new tree;
    /// returns the tree's directory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 2,
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            super::is_packed(self.bytes@),
            list.named(self.bytes@),
            len_of(self.bytes@) == MOST,
        ensures
            exists|full: Seq<Head>| #[trigger] planted(final(store), old(store), labels, self.node_of(), heads, full, r),
    ))]
    #[expect(clippy::unused_self, reason = "the record is read only by the proof")]
    fn plant_list<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        list: packed::List,
    ) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost node = self.node_of();
            let ghost rb = s0.record_bytes(node);
            self.lemma_read(store);
            self.lemma_tidy_owned(store, labels, heads);
            lemma_ranked(store, labels, node, heads);
            assert(list_ok(store, rb));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_packed(store, heads, list);
            Self::lemma_named_wf(store, list, self.bytes@);
            assert forall|i: int| 0 <= i < heads.len()
                implies #[trigger] heads[i].laid(Slot::Fit(list.ext(store)[i]), width_for(labels, heads[i])) by {
                assert(entry_ok(store, labels, node, heads, i));
                assert(places(store, node)[i] == list.place_at(store, i));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let unpacked = packed::unpack(store, labels, &list);
        let Some(page) = unpacked else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return 0;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            let ghost full = choose|f: Seq<Head>| #[trigger] packed::spread(&s1, labels, heads, f, page, list.ext(&s0));
            assert(full.len() == MOST);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(full));
        let dir = tree::plant(store, page);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(moves(&s0, labels, node, heads, full, Slot::Full)) by {
                assert forall|i: int| 0 <= i < full.len() implies #[trigger] full[i].spec_key() == heads[i].spec_key()
                    && full[i].fits(Slot::Full)
                    && full[i].laid(Slot::Full, width_for(labels, full[i]))
                    && full[i].held(Slot::Full, width_for(labels, full[i]))
                        == heads[i].held(places(&s0, node)[i].slot_of(), width_for(labels, heads[i])) by {
                    assert(places(&s0, node)[i] == list.place_at(&s0, i));
                }
            }
            super::lemma_front_bytes(self.bytes@);
            assert(list.base as int == list_base(rb) && list.class.id() == rb[2] as int);
            assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !in_list(s0.owned(), rb, a as int)
                implies store.owned().contains_key(a) && store.owned()[a] == s0.owned()[a] by {
                assert(s1.owned().contains_key(a) && s1.owned()[a] == s0.owned()[a]);
            }
            assert forall|a: int| #[trigger] in_tree(store.owned(), dir as int, 1, a)
                implies in_list(s0.owned(), rb, a) || !s0.owned().contains_key(a as nat) by {
                if !(dir <= a < dir + PAGE) {
                    let j = choose|j: int| 0 <= j < 1 && #[trigger] tree::leaf_base(dir_bytes(store.owned(), dir as int), j) <= a
                        < tree::leaf_base(dir_bytes(store.owned(), dir as int), j) + PAGE;
                    assert(page <= a < page + PAGE);
                } else if s0.owned().contains_key(a as nat) && !in_list(s0.owned(), rb, a) {
                    assert(s1.owned().contains_key(a as nat));
                }
            }
            assert(planted(store, &s0, labels, node, heads, full, dir));
        }
        dir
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

    /// Puts `fresh` into the list where its key ranks, moving it to a larger extent when it is full.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 3,
            old(self).read_from(old(store)),
            tidy(old(store), labels, old(self).node_of(), heads),
            shape_of(old(self).bytes@) == LIST,
            room_of(old(self).bytes@) >= 1,
            blank(fresh),
            lacks(heads, fresh.spec_key()),
            old(scratch).ready(),
        ensures
            final(scratch).ready(),
            r matches Some(b) && b.head_of() == fresh && made(final(store), old(store), labels, old(self).node_of(), heads, b)
                && b.spacious(width_for(labels, fresh), (more.0 as int, more.1)),
    ))]
    fn push<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        labels: &Labels,
        fresh: Head,
        more: (u8, Ids),
    ) -> Option<Bucket> {
        let list = self.list();
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
            super::lemma_front_bytes(self.bytes@);
            assert(list_ok(store, store.record_bytes(self.node_of())));
        }
        if list.1 == TREE || list.0 == MOST {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            let grown = self.grow_tree(store, labels, fresh)?;
            return Some(grown);
        }
        let packed = self.packed()?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        self.packed_push(store, scratch, labels, packed, (fresh, more))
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
            r.place_of().slot_of().size() >= 11,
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
            r.place_of().slot_of().size() >= 11,
            final(store).spare() >= old(store).spare(),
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
        slot.wf(),
        Slot::Compact.size() <= slot.size(),
        at + slot.size() <= RECORD,
    ensures
        head.written(slot, final(bytes)@.subrange(at as int, at + slot.size())),
        forall|i: int| 0 <= i < RECORD && !(at <= i < at + slot.size()) ==> #[trigger] final(bytes)@[i] == old(bytes)@[i],
))]
pub(super) fn put_head(bytes: &mut [u8; RECORD], at: usize, slot: Slot, head: &Head) {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::bucket::lemma_least_small(*head);
    }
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

/// How many of the heads `moved`, rising by rank, rank below `want`, which none of them has.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        listed(moved).len() == 2 ==> rank_of(moved.0.spec_key()) < rank_of(moved.1.unwrap().spec_key()),
        forall|k: int| 0 <= k < listed(moved).len() ==> #[trigger] rank_of(listed(moved)[k].spec_key()) != want,
    ensures
        r <= listed(moved).len(),
        forall|j: int| 0 <= j < r ==> #[trigger] rank_of(listed(moved)[j].spec_key()) < want,
        forall|j: int| r <= j < listed(moved).len() ==> #[trigger] rank_of(listed(moved)[j].spec_key()) > want,
))]
fn ahead_of(moved: (Head, Option<Head>), want: u32) -> u8 {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(listed(moved)[0] == moved.0);
    }
    if want < extent::rank(moved.0.key()) {
        return 0;
    }
    match moved.1 {
        Some(second) if want > extent::rank(second.key()) => 2,
        _ => 1,
    }
}

/// The `m`-th of the heads `moved`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        m < listed(moved).len() ==> r == Some(listed(moved)[m as int]),
))]
fn moved_at(moved: (Head, Option<Head>), m: u8) -> Option<Head> {
    if m == 0 { Some(moved.0) } else { moved.1 }
}

/// Lays the heads `moved` to full slots and `fresh`, of `size`, as a new list rising by rank:
/// the list being laid, where `fresh` is in it and how many heads go before it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        listed(moved).len() == 2 ==> rank_of(moved.0.spec_key()) < rank_of(moved.1.unwrap().spec_key()),
        forall|k: int| 0 <= k < listed(moved).len() ==> {
            &&& #[trigger] rank_of(listed(moved)[k].spec_key()) != rank_of(fresh.spec_key())
            &&& listed(moved)[k].fits(Slot::Full)
            &&& listed(moved)[k].laid(Slot::Full, width_for(labels, listed(moved)[k]))
        },
        fresh.fits(Slot::Fit(size)),
        fresh.least() <= size,
    ensures
        r is Some,
        r matches Some((laying, at, ahead)) ==> exists|laid: Seq<Head>|
            #[trigger] laid_with(laying, labels, listed(moved), (*fresh, size), (ahead as int, at as int), laid),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the heads as laid are for the proofs")
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn lay_moved(
    labels: &Labels,
    moved: (Head, Option<Head>),
    fresh: &Head,
    size: u8,
) -> Option<(packed::Laying<{ packed::FEW }>, usize, u8)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mv = listed(moved);
        let ghost mut laid: Seq<Head> = Seq::empty();
    }
    let want = extent::rank(fresh.key());
    let count: usize = if moved.1.is_some() { 3 } else { 2 };
    let ahead = ahead_of(moved, want);
    let mut laying = packed::Laying::<{ packed::FEW }>::new(count);
    let mut at = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < mv.len() implies #[trigger] mv[j].fits(Slot::Full)
            && mv[j].laid(Slot::Full, width_for(labels, mv[j])) by {
            assert(rank_of(listed(moved)[j].spec_key()) != rank_of(fresh.spec_key()));
        }
    }
    // The heads in rank order: `fresh` at `ahead`, the moved ones around it.
    let mut k: u8 = 0;
    // Bound: constant: two or three heads.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            mv == listed(moved),
            mv.len() == 2 ==> rank_of(moved.0.spec_key()) < rank_of(moved.1.unwrap().spec_key()),
            forall|j: int| 0 <= j < mv.len() ==> {
                &&& #[trigger] mv[j].fits(Slot::Full)
                &&& mv[j].laid(Slot::Full, width_for(labels, mv[j]))
            },
            fresh.fits(Slot::Fit(size)),
            fresh.least() <= size,
            count == mv.len() + 1,
            ahead < count,
            k <= count,
            want == rank_of(fresh.spec_key()),
            forall|j: int| 0 <= j < ahead ==> #[trigger] rank_of(mv[j].spec_key()) < want,
            forall|j: int| ahead <= j < mv.len() ==> #[trigger] rank_of(mv[j].spec_key()) > want,
            laying.count_of() == count,
            laid_with_part(laying, labels, mv, (*fresh, size), (ahead as int, at as int), laid, k as int),
        decreases count - k,
    ))]
    while usize::from(k) < count {
        if k == ahead {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(laid));
            let put = laying.put(fresh, size);
            at = put?;
            #[cfg(verus_keep_ghost)]
            proof! {
                laid = laid.push(*fresh);
            }
        } else {
            let m = if k < ahead { k } else { k - 1 };
            let head = moved_at(moved, m)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(head == mv[m as int]);
                assert(mv[m as int].fits(Slot::Full));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(laid));
            let put = laying.put_full(labels, &head)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                laid = laid.push(put);
            }
        }
        k += 1;
    }
    let out = Some((laying, at, ahead));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(k as usize == count);
        assert(laid_with(laying, labels, mv, (*fresh, size), (ahead as int, at as int), laid));
        assert(out matches Some((l, a, h)) && l == laying && a == at && h == ahead);
    }
    out
}

#[cfg(verus_keep_ghost)]
verus! {

/// Node `node` has one bucket, in its record, and its head fits a compact slot: a second one
/// takes no page.
pub(crate) open spec fn snug<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>) -> bool {
    &&& heads.len() == 1
    &&& places(store, node)[0] is Record
    &&& heads[0].laid(Slot::Compact, width_for(labels, heads[0]))
}

/// The store `after` node `node`, with `heads`, made the bucket `b`: only the node's record and
/// list changed, and its heads hold what they held, then `b`'s, which is empty.
pub(crate) open spec fn made<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, b: Bucket) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.spare() + 3 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& room_of(after.record_bytes(node)) + 1 >= room_of(before.record_bytes(node))
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.owned(), after.record_bytes(node), before.owned(), before.record_bytes(node))
    &&& exists|at: (Seq<Head>, int)| #[trigger] made_as(after, before, labels, node, heads, b, at)
}

/// Node `node`'s heads, now `at.0`, hold what `heads` held, with `b`'s at `at.1`.
pub(crate) open spec fn made_as<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, b: Bucket, at: (Seq<Head>, int)) -> bool {
    &&& 0 <= at.1 <= heads.len()
    &&& tidy(after, labels, node, at.0)
    &&& contents(after, labels, node, at.0) == contents(before, labels, node, heads)
        .insert(at.1, b.head_of().held(b.place_of().slot_of(), width_for(labels, b.head_of())))
    &&& at.0[at.1] == b.head_of()
    &&& places(after, node)[at.1] == b.place_of()
}


broadcast use {crate::bucket::lemma_blank_held, crate::bucket::lemma_fitted};

/// Where the `j`-th head of a list laid with a fresh head `ahead`-th comes from among the moved
/// ones, for `j` other than `ahead`.
pub(super) open spec fn moved_from(j: int, ahead: int) -> int {
    if j < ahead { j } else { j - 1 }
}

/// The first `k` heads of a list being laid from the heads `moved` to full slots and a fresh one
/// of a size, `fresh`, at `at` (its index and offset), are laid as `laid`: the fresh one as it
/// is, each moved one holding what it held.
pub(super) open spec fn laid_with_part(laying: packed::Laying<{ packed::FEW }>, labels: &Labels, moved: Seq<Head>, fresh: (Head, u8), at: (int, int), laid: Seq<Head>, k: int) -> bool {
    &&& laying.laid(laid)
    &&& laid.len() == k
    &&& k > at.0 ==> laid[at.0] == fresh.0 && laying.offset_of(at.0) == at.1 && laying.size_of_head(at.0) == fresh.1
    &&& forall|j: int| 0 <= j < k && j != at.0 ==> {
        let (m, slot) = (moved_from(j, at.0), Slot::Fit(laying.size_of_head(j)));
        &&& #[trigger] laid[j].spec_key() == moved[m].spec_key()
        &&& laid[j].laid(slot, width_for(labels, laid[j]))
        &&& laid[j].held(slot, width_for(labels, laid[j])) == moved[m].held(Slot::Full, width_for(labels, moved[m]))
    }
}

/// A list laid from the heads `moved` to full slots and a fresh one, all of them laid as `laid`
/// ([`laid_with_part`]).
pub(super) open spec fn laid_with(laying: packed::Laying<{ packed::FEW }>, labels: &Labels, moved: Seq<Head>, fresh: (Head, u8), at: (int, int), laid: Seq<Head>) -> bool {
    &&& 0 <= at.0 <= moved.len()
    &&& laying.count_of() == moved.len() + 1
    &&& laid_with_part(laying, labels, moved, fresh, at, laid, (moved.len() + 1) as int)
}

/// The store `after` is `before` with node `node`'s packed list, holding `heads`, moved to full
/// slots as `full` in the one leaf of a new tree at `dir`: the rest of the graph's bytes as they
/// were, and the tree's bytes the list's or new.
pub(super) open spec fn planted<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, full: Seq<Head>, dir: u64) -> bool {
    let rb = before.record_bytes(node);
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.spare() + 2 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& moves(before, labels, node, heads, full, Slot::Full)
    &&& tree::holds(after, dir as int, 1, full)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(before.owned(), rb, a as int)
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& forall|a: int| #[trigger] in_tree(after.owned(), dir as int, 1, a)
        ==> in_list(before.owned(), rb, a) || !before.owned().contains_key(a as nat)
}

}

#[cfg(verus_keep_ghost)]
verus! {

/// The store `after` node `node`, which had no heads, laid a list of empty buckets of `keys`,
/// its heads `later`: only the node's record and its new list changed, and bucket `i` lies in
/// the list at `at.0`, `at.1[i].0` bytes in, in a slot of `at.1[i].1` bytes with room for
/// `keys[i].1` edges.
pub(crate) open spec fn laid_blank<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, keys: Seq<(Key, (u8, Ids))>, later: Seq<Head>, at: (u64, Seq<(usize, u8)>)) -> bool {
    let (base, spots) = at;
    &&& redone(after, before, node)
    &&& later.len() == keys.len()
    &&& spots.len() == keys.len()
    &&& tidy(after, labels, node, later)
    &&& forall|i: int| 0 <= i < keys.len() ==> {
        &&& base + spots[i].0 <= u64::MAX
        &&& #[trigger] places(after, node)[i] == Place::Packed { at: (base + spots[i].0) as u64, size: spots[i].1, index: i as u8 }
        &&& later[i].spec_key() == keys[i].0
        &&& later[i].blank()
        &&& (11 <= spots[i].1 || later[i].takes_more(width_for(labels, later[i]), (keys[i].1.0 as int, keys[i].1.1), spots[i].1 as int))
    }
}

impl Record {
    /// A node with no buckets, as read, has no places.
    pub(crate) proof fn lemma_bare<M: Memory>(&self, store: &Store<M>)
        requires
            self.read_from(store),
            self.is_bare(),
        ensures
            places(store, self.node_of()).len() == 0,
    {
        self.lemma_read(store);
    }
}

/// `laying` holds `heads`, the empty buckets of `keys`, all its list is to hold: bucket `i` at
/// `spots[i].0`, in a slot of `spots[i].1` bytes, with room for `keys[i].1` inline edges.
pub(super) open spec fn blanks_laid<const N: usize>(laying: packed::Laying<N>, labels: &Labels, keys: Seq<(Key, (u8, Ids))>, spots: Seq<(usize, u8)>, heads: Seq<Head>) -> bool {
    &&& laying.laid(heads)
    &&& laying.count_of() == keys.len()
    &&& heads.len() == keys.len()
    &&& spots.len() == keys.len()
    &&& forall|i: int| 0 <= i < heads.len() ==> {
        &&& (#[trigger] heads[i]).spec_key() == keys[i].0
        &&& heads[i].blank()
        &&& spots[i].0 as int == laying.offset_of(i)
        &&& spots[i].1 == laying.size_of_head(i)
        &&& heads[i].laid(Slot::Fit(spots[i].1), width_for(labels, heads[i]))
        &&& (11 <= spots[i].1 || heads[i].takes_more(width_for(labels, heads[i]), (keys[i].1.0 as int, keys[i].1.1), spots[i].1 as int))
    }
}

} // verus!

/// Lays out a list of the empty buckets of `keys`, rising; `spots` get where each lies in the
/// list and the bytes of its slot.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= keys@.len() <= MOST,
        N == packed::MOST_BYTES || (N == 512 && keys@.len() <= 20),
        forall|i: int, j: int| 0 <= i < j < keys@.len() ==> rank_of(#[trigger] keys@[i].0) < rank_of(#[trigger] keys@[j].0),
    ensures
        exists|heads: Seq<Head>| #[trigger] blanks_laid(r, labels, keys@, final(spots)@, heads),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn blanks<const N: usize>(
    labels: &Labels,
    keys: &[(Key, (u8, Ids))],
    spots: &mut Vec<(usize, u8)>,
) -> packed::Laying<N> {
    let count = keys.len();
    let mut laying = packed::Laying::<N>::new(count);
    spots.clear();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut heads: Seq<Head> = Seq::empty();
    }
    let mut i: usize = 0;
    // Bound: slice: `count` is the keys' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count == keys@.len(),
            i <= count,
            heads.len() == i,
            spots@.len() == i,
            laying.laid(heads),
            laying.count_of() == count,
            forall|a: int, b: int| 0 <= a < b < keys@.len() ==> rank_of(#[trigger] keys@[a].0) < rank_of(#[trigger] keys@[b].0),
            forall|j: int| 0 <= j < i ==> {
                &&& (#[trigger] heads[j]).spec_key() == keys@[j].0
                &&& heads[j].blank()
                &&& spots@[j].0 as int == laying.offset_of(j)
                &&& spots@[j].1 == laying.size_of_head(j)
                &&& heads[j].laid(Slot::Fit(spots@[j].1), width_for(labels, heads[j]))
                &&& (11 <= spots@[j].1 || heads[j].takes_more(width_for(labels, heads[j]), (keys@[j].1.0 as int, keys@[j].1.1), spots@[j].1 as int))
            },
        decreases count - i,
    ))]
    while i < count {
        let (key, more) = keys[i];
        let fresh = Head::empty(key);
        let width = labels.width(key.label());
        let size = fresh.fit(width, more);
        #[cfg(verus_keep_ghost)]
        proof! {
            fresh.lemma_blank(Slot::Fit(size), width);
            if i > 0 {
                assert(heads.last() == heads[i - 1]);
                assert(rank_of(keys@[i - 1].0) < rank_of(keys@[i as int].0));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let put = laying.put(&fresh, size);
        let Some(at) = put else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return laying;
        };
        spots.push((at, size));
        #[cfg(verus_keep_ghost)]
        proof! {
            heads = heads.push(fresh);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(blanks_laid(laying, labels, keys@, spots@, heads));
    }
    laying
}
