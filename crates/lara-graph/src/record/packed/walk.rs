//! Reading a packed list's heads in order: a walk that keeps the list's first bytes, and the heads of a short list read from its bytes alone.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{
    Bucket, FULL, Head, KEPT, Key, List, Memory, Place, ShortHeads, Slot, Started, Store, Walk,
    head_bytes, key_in, le, nth, peek_count, peek_key, peek_to, place_of, prefix, read_head, total,
};

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ShortHeads {
    /// The next head's key and edge count, if there is one.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            old(self).wf(store, heads),
        ensures
            final(self).wf(store, heads),
            final(self).count_of() == old(self).count_of(),
            0 <= old(self).index_of() <= old(self).count_of(),
            old(self).index_of() < old(self).count_of() ==> final(self).index_of() == old(self).index_of() + 1
                && r == Some((heads[old(self).index_of()].spec_key(), heads[old(self).index_of()].count_spec())),
            old(self).index_of() >= old(self).count_of() ==> r is None && final(self).index_of() == old(self).index_of(),
    ))]
    pub(crate) fn next<M: Memory>(&mut self, store: &Store<M>) -> Option<(Key, u32)> {
        if self.index >= usize::from(self.list.count) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (i, n, ext) = (self.index as int, self.list.count as int, self.list.ext(store));
            lemma_offsets(ext, n, i, n);
            self.list.class.lemma_valid();
            lemma_class_page(self.list.class.id());
        }
        let bytes = read_head(store, &self.list, self.offset);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = Slot::Fit(ext[i]);
            assert(heads[i].fits(slot));
            assert(self.list.held_at(store, i, heads[i]));
            assert(bytes@.subrange(0, ext[i] as int) =~= self.list.head_at(store, i).subrange(0, ext[i] as int));
            crate::bucket::lemma_fitted(heads[i], slot);
            heads[i].lemma_prefix(slot, self.list.head_at(store, i), bytes@);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads[i]), Ghost(Slot::Fit(ext[i])));
        let key = peek_key(&bytes)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads[i]), Ghost(Slot::Fit(ext[i])));
        let count = peek_count(&bytes);
        self.offset += usize::from(self.list.size(self.index));
        self.index += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(offset_in(ext, n, i + 1) == offset_in(ext, n, i) + ext[i]);
        }
        Some((key, count))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Walk {
    /// A walk yet to start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.unstarted(),
    ))]
    pub(crate) const fn new() -> Self {
        Self {
            started: None,
            index: 0,
            offset: 0,
        }
    }

    /// Whether the walk has read its list's start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == !self.unstarted(),
    ))]
    pub(super) const fn is_started(&self) -> bool {
        self.started.is_some()
    }

    /// The key of the list's `i`-th head, read from the bytes the walk keeps without decoding
    /// the head, the walk moving past it; none when the walk is yet to start or keeps too few
    /// bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(bytes): Ghost<Seq<u8>>, Ghost(named): Ghost<List>
        requires
            store.wf(),
            named.named(bytes),
            named.right(store),
            old(self).on(store, bytes),
        ensures
            final(self).on(store, bytes),
            r matches Some(k) ==> i < named.count
                && forall|h: Head| #[trigger] named.held_at(store, i as int, h) ==> h.spec_key() == k,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the store is the proof's")
    )]
    pub(super) fn key_at<M: Memory>(&mut self, store: &Store<M>, i: usize) -> Option<Key> {
        let walk = self.started.as_ref()?;
        let list = walk.list;
        let len = walk.len;
        let count = usize::from(list.count);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            list.lemma_named_same(named, bytes);
            let ghost ext = list.ext(store);
            list.class.lemma_valid();
            store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
        }
        if i >= count || i >= len {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_offsets(ext, count as int, i as int, count as int);
            lemma_offsets_sum(ext, count as int, 0, i as int);
            lemma_offset_front(ext, count as int, i as int);
            assert(count <= prefix_of(count as int));
            assert(walk.bytes@.subrange(0, i as int) =~= ext.subrange(0, i as int));
        }
        let offset = if self.index == i {
            self.offset
        } else {
            prefix(count) + total(walk.bytes.get(..i)?)
        };
        let size = *walk.bytes.get(i)?;
        if offset + usize::from(size) > len {
            return None;
        }
        let near = le::slice(&walk.bytes, offset, FULL);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = Slot::Fit(size);
            let written = list.head_at(store, i as int);
            assert(size == ext[i as int]);
            assert(offset == offset_in(ext, count as int, i as int));
            assert(written =~= ext.subrange(offset as int, offset + size));
            assert forall|k: int| 0 <= k < size implies #[trigger] near@[k] == ext[offset + k] by {}
            assert(near@.subrange(0, size as int) =~= written.subrange(0, size as int));
            assert forall|h: Head| #[trigger] list.held_at(store, i as int, h) implies h.written(slot, near@) by {
                crate::bucket::lemma_fitted(h, slot);
                h.lemma_prefix(slot, written, near@);
            }
        }
        let key = key_in(near);
        self.index = i + 1;
        self.offset = offset + usize::from(size);
        key
    }

    /// The bucket of the list's `i`-th head, `list` naming it if the walk is yet to start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(bytes): Ghost<Seq<u8>>, Ghost(named): Ghost<List>
        requires
            store.wf(),
            named.named(bytes),
            named.right(store),
            old(self).unstarted() || old(self).on(store, bytes),
            old(self).unstarted() ==> list == Some(named),
        ensures
            final(self).unstarted() || final(self).on(store, bytes),
            r matches Some(b) ==> i < named.count && b.place_of() == named.place_at(store, i as int)
                && named.held_at(store, i as int, b.head_of()),
            r is None && i < named.count ==> forall|h: Head| !#[trigger] named.held_at(store, i as int, h),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "an offset within a list is below a page"
    )]
    pub(super) fn step<M: Memory>(
        &mut self,
        store: &Store<M>,
        list: Option<List>,
        i: usize,
    ) -> Option<Bucket> {
        if self.started.is_none() {
            let list = list?;
            let mut bytes = [0; KEPT];
            let len = peek_to(store, &list, &mut bytes, usize::from(list.used))?;
            self.started = Some(Started { list, bytes, len });
            self.index = 0;
            self.offset = prefix(usize::from(list.count));
        }
        let Some(walk) = &self.started else {
            return None;
        };
        let list = walk.list;
        let len = walk.len;
        let count = usize::from(list.count);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            list.lemma_named_same(named, bytes);
            let ghost ext = list.ext(store);
            list.class.lemma_valid();
            store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
        }
        if i >= count || i >= len {
            let (entry, head) = nth(store, &list, u8::try_from(i).ok()?)?;
            return Some(Bucket::new(place_of(list.base, entry), head));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_offsets(ext, count as int, i as int, count as int);
            lemma_offsets_sum(ext, count as int, 0, i as int);
            lemma_offset_front(ext, count as int, i as int);
            assert(count <= prefix_of(count as int));
            assert(walk.bytes@.subrange(0, i as int) =~= ext.subrange(0, i as int));
        }
        let offset = if self.index == i {
            self.offset
        } else {
            prefix(count) + total(walk.bytes.get(..i)?)
        };
        let size = *walk.bytes.get(i)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(size == ext[i as int]);
            assert(offset == offset_in(ext, count as int, i as int));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost slot = Slot::Fit(size);
            let ghost written = list.head_at(store, i as int);
            assert(written =~= ext.subrange(offset as int, offset + size));
            assert(list.place_at(store, i as int) == Place::Packed { at: (list.base + offset) as u64, size, index: i as u8 });
        }
        let decoded = if offset + usize::from(size) <= len {
            let near = le::slice(&walk.bytes, offset, FULL);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: int| 0 <= k < size implies #[trigger] near@[k] == ext[offset + k] by {}
                assert(near@.subrange(0, size as int) =~= written.subrange(0, size as int));
                assert forall|h: Head| #[trigger] list.held_at(store, i as int, h) implies h.written(slot, near@) by {
                    crate::bucket::lemma_fitted(h, slot);
                    h.lemma_prefix(slot, written, near@);
                }
            }
            let decoded = Head::decode(Slot::Fit(size), near);
            #[cfg(verus_keep_ghost)]
            proof! {
                if let Some(h) = decoded {
                    crate::bucket::lemma_fitted(h, slot);
                    h.lemma_prefix(slot, written, near@);
                }
            }
            decoded
        } else {
            let head = head_bytes(store, &list, (offset, size), (&walk.bytes, len));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(head@.subrange(0, size as int) =~= written.subrange(0, size as int));
                assert forall|h: Head| #[trigger] list.held_at(store, i as int, h) implies h.written(slot, head@) by {
                    crate::bucket::lemma_fitted(h, slot);
                    h.lemma_prefix(slot, written, head@);
                }
            }
            let decoded = Head::decode(Slot::Fit(size), &head);
            #[cfg(verus_keep_ghost)]
            proof! {
                if let Some(h) = decoded {
                    crate::bucket::lemma_fitted(h, slot);
                    h.lemma_prefix(slot, written, head@);
                }
            }
            decoded
        };
        let head = decoded?;
        self.index = i + 1;
        self.offset = offset + usize::from(size);
        let place = Place::Packed {
            at: list.base + offset as u64,
            size,
            index: u8::try_from(i).ok()?,
        };
        Some(Bucket::new(place, head))
    }
}
