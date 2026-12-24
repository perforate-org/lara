//! Reading a packed list's heads in order: a walk that keeps the list's first bytes, and the heads of a short list read from its bytes alone.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{
    Bucket, FULL, Head, KEPT, Key, List, Memory, PART, Place, ShortHeads, Slot, Started, Store,
    Walk, key_in, le, peek_count, peek_to, prefix, total,
};

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

impl Further {
    /// The bytes are of the list's extent, `ext`.
    pub(super) closed spec fn on(self, ext: Seq<u8>) -> bool {
        &&& self.got <= PART
        &&& self.at + self.got <= ext.len()
        &&& forall|k: int| 0 <= k < self.got ==> #[trigger] self.bytes@[k] == ext[self.at + k]
    }
}

} // verus!

/// Bytes of a list past the first a walk keeps, read once a head there is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Further {
    /// The bytes.
    bytes: [u8; PART + FULL],
    /// Where in the list they are from.
    at: usize,
    /// How many of them were read.
    got: usize,
}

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
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the store is for the proofs")
    )]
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
        let bytes = le::slice(&self.bytes, self.offset, FULL);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = Slot::Fit(ext[i]);
            assert(heads[i].fits(slot));
            assert(self.list.held_at(store, i, heads[i]));
            assert(bytes@.subrange(0, ext[i] as int) =~= self.list.head_at(store, i).subrange(0, ext[i] as int));
            crate::bucket::lemma_fitted(heads[i], slot);
            heads[i].lemma_prefix(slot, self.list.head_at(store, i), bytes@);
        }
        let key = key_in(bytes)?;
        let count = peek_count(bytes);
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
            further: None,
            index: 0,
            offset: 0,
        }
    }

    /// Whether the walk has read its list's start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == !self.unstarted(),
    ))]
    pub(in crate::record) const fn is_started(&self) -> bool {
        self.started.is_some()
    }

    /// Keeps the start of `list`, before its first head, if the walk is yet to start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(bytes): Ghost<Seq<u8>>
        requires
            store.wf(),
            old(self).unstarted() || old(self).on(store, bytes),
            old(self).unstarted() ==> list is Some && list.unwrap().named(bytes) && list.unwrap().right(store),
        ensures
            final(self).on(store, bytes),
            r is Some ==> !final(self).unstarted(),
            r is Some,
    ))]
    #[inline]
    fn start<M: Memory>(&mut self, store: &Store<M>, list: Option<List>) -> Option<()> {
        if self.started.is_none() {
            let list = list?;
            let mut bytes = [0; KEPT];
            let len = peek_to(store, &list, &mut bytes, usize::from(list.used))?;
            self.started = Some(Started { list, bytes, len });
            self.further = None;
            self.index = 0;
            self.offset = prefix(usize::from(list.count));
        }
        Some(())
    }

    /// Where the list's `i`-th head is, its size, and its bytes with what follows them, from the
    /// bytes the walk keeps; the walk moves past it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(bytes): Ghost<Seq<u8>>, Ghost(named): Ghost<List>
        requires
            store.wf(),
            named.named(bytes),
            named.right(store),
            old(self).on(store, bytes),
            !old(self).unstarted(),
        ensures
            final(self).on(store, bytes),
            !final(self).unstarted(),
            i < named.count ==> r is Some,
            r matches Some((offset, size, near)) ==> {
                let ext = named.ext(store);
                &&& i < named.count
                &&& offset == offset_in(ext, named.count as int, i as int)
                &&& size == ext[i as int]
                &&& near@.len() == FULL
                &&& near@.subrange(0, size as int) == named.head_at(store, i as int)
            },
    ))]
    #[expect(
        clippy::inline_always,
        reason = "called apart, each head read costs an IC canister over a tenth more instructions"
    )]
    #[inline(always)]
    fn head<M: Memory>(&mut self, store: &Store<M>, i: usize) -> Option<(usize, u8, &[u8])> {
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
        if i >= count {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_offsets(ext, count as int, i as int, count as int);
            lemma_offsets(ext, count as int, i as int + 1, count as int);
            lemma_offsets_sum(ext, count as int, 0, i as int);
            lemma_offset_front(ext, count as int, i as int);
            assert(count <= prefix_of(count as int));
            assert(walk.bytes@.subrange(0, i as int) =~= ext.subrange(0, i as int));
            assert(offset_in(ext, count as int, i + 1) == offset_in(ext, count as int, i as int) + ext[i as int]);
        }
        let size = *walk.bytes.get(i)?;
        let offset = if self.index == i {
            self.offset
        } else if self.index == i + 1 {
            // The head was looked at last.
            self.offset - usize::from(size)
        } else {
            prefix(count) + total(walk.bytes.get(..i)?)
        };
        self.index = i + 1;
        self.offset = offset + usize::from(size);
        let near = if self.offset <= len {
            le::slice(&walk.bytes, offset, FULL)
        } else {
            further(&mut self.further, store, &list, (offset, size))
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(near@.subrange(0, size as int) =~= named.head_at(store, i as int));
        }
        Some((offset, size, near))
    }

    /// The key and edge count of the list's `i`-th head, read from the bytes the walk keeps
    /// without decoding the head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(bytes): Ghost<Seq<u8>>, Ghost(named): Ghost<List>
        requires
            store.wf(),
            named.named(bytes),
            named.right(store),
            old(self).on(store, bytes),
            !old(self).unstarted(),
            i < named.count,
        ensures
            final(self).on(store, bytes),
            r matches Some(found) ==> forall|h: Head| #[trigger] named.held_at(store, i as int, h)
                ==> found == (h.spec_key(), h.count_spec()),
            r is None ==> forall|h: Head| !#[trigger] named.held_at(store, i as int, h),
    ))]
    #[expect(clippy::inline_always, reason = "as `head`, which it wraps")]
    #[inline(always)]
    pub(super) fn peek<M: Memory>(&mut self, store: &Store<M>, i: usize) -> Option<(Key, u32)> {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(bytes), Ghost(named));
        let head = self.head(store, i);
        #[cfg_attr(
            not(verus_keep_ghost),
            expect(unused_variables, reason = "the size is for the proofs")
        )]
        let (_, size, near) = head?;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_near(store, named, i as int, near@);
        }
        let key = key_in(near)?;
        Some((key, peek_count(near)))
    }

    /// The bucket of the list's `i`-th head, `list` naming it if the walk is yet to start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(bytes): Ghost<Seq<u8>>, Ghost(named): Ghost<List>
        requires
            store.wf(),
            named.named(bytes),
            named.right(store),
            old(self).unstarted() || old(self).on(store, bytes),
            old(self).unstarted() ==> list == Some(named),
            i < named.count,
        ensures
            final(self).unstarted() || final(self).on(store, bytes),
            r matches Some(b) ==> b.place_of() == named.place_at(store, i as int)
                && named.held_at(store, i as int, b.head_of()),
            r is None ==> forall|h: Head| !#[trigger] named.held_at(store, i as int, h),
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
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(bytes));
        let started = self.start(store, list);
        started?;
        let base = self.started.as_ref()?.list.base;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.list_of().lemma_named_same(named, bytes);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(bytes), Ghost(named));
        let head = self.head(store, i);
        let (offset, size, near) = head?;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_near(store, named, i as int, near@);
            named.class.lemma_valid();
            lemma_offsets(named.ext(store), named.count as int, i as int, named.count as int);
            store.lemma_bounded(named.base as int, size_of(named.class.id()) as int);
        }
        let head = Head::decode(Slot::Fit(size), near)?;
        let place = Place::Packed {
            at: base + offset as u64,
            size,
            index: u8::try_from(i).ok()?,
        };
        Some(Bucket::new(place, head))
    }
}

/// The full head's bytes at `at.0` of the list, whose head there is of `at.1`, past the first
/// bytes a walk keeps: from those `kept` last, or read with the ones after them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        list.right(store),
        0 < at.1 <= FULL,
        at.0 + at.1 <= list.used,
        *old(kept) matches Some(f) ==> f.on(list.ext(store)),
    ensures
        *final(kept) matches Some(f) ==> f.on(list.ext(store)),
        r@.len() == FULL,
        forall|k: int| 0 <= k < at.1 ==> #[trigger] r@[k] == list.ext(store)[at.0 + k],
))]
#[expect(
    clippy::as_conversions,
    reason = "an offset within a list is below a page"
)]
fn further<'a, M: Memory>(
    kept: &'a mut Option<Further>,
    store: &Store<M>,
    list: &List,
    at: (usize, u8),
) -> &'a [u8] {
    let (offset, size) = at;
    let end = offset + usize::from(size);
    let has = match kept {
        Some(f) => f.at <= offset && end <= f.at + f.got,
        None => false,
    };
    if !has {
        #[cfg(verus_keep_ghost)]
        proof! {
            list.class.lemma_valid();
            store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
        }
        let mut bytes = [0; PART + FULL];
        let rest = usize::from(list.used) - offset;
        let got = if rest < PART { rest } else { PART };
        if let Some(part) = bytes.get_mut(..got) {
            store.read(list.base + offset as u64, part);
        }
        *kept = Some(Further {
            bytes,
            at: offset,
            got,
        });
    }
    match kept {
        Some(f) => le::slice(&f.bytes, offset - f.at, FULL),
        None => &[],
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Bytes that begin with head `i` of the list are written as the heads held there are, and no
/// others.
proof fn lemma_near<M: Memory>(store: &Store<M>, list: List, i: int, near: Seq<u8>)
    requires
        list.right(store),
        0 <= i < list.count,
        near.len() >= FULL,
        near.subrange(0, list.ext(store)[i] as int) == list.head_at(store, i),
    ensures
        forall|h: Head| #[trigger] list.held_at(store, i, h)
            ==> h.fits(Slot::Fit(list.ext(store)[i])) && h.written(Slot::Fit(list.ext(store)[i]), near),
        forall|h: Head| h.fits(Slot::Fit(list.ext(store)[i])) && #[trigger] h.written(Slot::Fit(list.ext(store)[i]), near)
            ==> list.held_at(store, i, h),
{
    let slot = Slot::Fit(list.ext(store)[i]);
    let written = list.head_at(store, i);
    assert(written.subrange(0, written.len() as int) =~= written);
    assert forall|h: Head| #[trigger] list.held_at(store, i, h) implies h.fits(slot) && h.written(slot, near) by {
        crate::bucket::lemma_fitted(h, slot);
        h.lemma_prefix(slot, written, near);
    }
    assert forall|h: Head| h.fits(slot) && #[trigger] h.written(slot, near) implies list.held_at(store, i, h) by {
        crate::bucket::lemma_fitted(h, slot);
        h.lemma_prefix(slot, near, written);
    }
}

} // verus!
