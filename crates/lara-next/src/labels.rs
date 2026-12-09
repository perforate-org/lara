//! The label table: each label's value width, and whether edges of it were added, one byte per
//! label in the header's second half.

#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::{LABELS, Label, Width};
use crate::error::Error;
use crate::store::Store;
use alloc::vec;
use alloc::vec::Vec;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The bit of a label's byte saying edges of it were added: its width is then fixed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const USED: u8 = 0x80;

/// The label table, held in the heap and written through.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Labels {
    bytes: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Labels {
    /// The width of `label`'s values.
    pub(crate) closed spec fn width_of(&self, label: Label) -> Width {
        let n = label.number() as int;
        if n < self.bytes@.len() && self.bytes@[n] & !USED <= MAX_WIDTH {
            Width::of_size(self.bytes@[n] & !USED)
        } else {
            Width::of_size(0)
        }
    }

    /// The table has a byte for every label.
    pub(crate) closed spec fn wf(&self) -> bool {
        self.bytes@.len() == LABELS
    }

    /// Every label's width is at most [`MAX_WIDTH`].
    pub(crate) proof fn lemma_narrow(&self, label: Label)
        ensures
            self.width_of(label).size() <= MAX_WIDTH,
    {
        Width::lemma_of_size(0);
        let n = label.number() as int;
        if n < self.bytes@.len() && self.bytes@[n] & !USED <= MAX_WIDTH {
            Width::lemma_of_size(self.bytes@[n] & !USED);
        }
    }

    /// Whether edges of `label` were added, so that its width is fixed.
    pub(crate) closed spec fn used(&self, label: Label) -> bool {
        let n = label.number() as int;
        n < self.bytes@.len() && self.bytes@[n] & USED != 0
    }

    /// The store's graph area starts with the table.
    pub(crate) closed spec fn stored_in<M>(&self, store: &Store<M>) -> bool {
        &&& LABELS <= store.area().len()
        &&& self.bytes@ == store.area().subrange(0, LABELS as int)
    }

    /// Tables stored in the same area are the same table.
    pub(crate) proof fn lemma_stored_alike<M>(&self, other: &Labels, store: &Store<M>, before: &Store<M>)
        requires
            self.stored_in(store),
            other.stored_in(before),
            store.area() == before.area(),
        ensures
            self.wf() == other.wf(),
            forall|l: Label| #[trigger] self.width_of(l) == other.width_of(l),
            forall|l: Label| #[trigger] self.used(l) == other.used(l),
    {
    }
}

/// The store `after` is `before` with only its label area written.
pub(crate) open spec fn area_written<M>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.spare() == before.spare()
    &&& after.nodes() == before.nodes()
    &&& after.owned() == before.owned()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Labels {
    /// The width of `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.width_of(label),
            r.size() <= MAX_WIDTH,
    ))]
    pub(crate) fn width(&self, label: Label) -> Width {
        #[cfg(verus_keep_ghost)]
        proof! {
            Width::lemma_of_size(0);
        }
        let byte = self.byte(label) & !USED;
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = label.number() as int;
            if n < self.bytes@.len() {
                assert(byte == self.bytes@[n] & !USED);
            } else {
                assert(byte == 0) by (bit_vector)
                    requires byte == 0u8 & !USED;
            }
        }
        match Width::new(byte) {
            Some(w) => w,
            None => Width::none(),
        }
    }

    /// `label`'s byte.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (if (label.number() as int) < self.bytes@.len() { self.bytes@[label.number() as int] } else { 0 }),
    ))]
    fn byte(&self, label: Label) -> u8 {
        match self.bytes.get(label.index()) {
            Some(b) => *b,
            None => 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Labels {
    /// The table a reopened store holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
        ensures
            r.wf(),
            r.stored_in(store),
    ))]
    pub(crate) fn load<M: Memory>(store: &Store<M>) -> Self {
        let mut bytes = vec![0; usize::from(LABELS)];
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_area_len();
        }
        store.read_area(0, bytes.as_mut_slice());
        Self { bytes }
    }

    /// Writes the table to the store's graph area once more, whole.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            self.wf(),
        ensures
            area_written(final(store), old(store)),
            self.stored_in(final(store)),
    ))]
    pub(crate) fn save<M: Memory>(&self, store: &mut Store<M>) {
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_area_len();
        }
        store.write_area(0, self.bytes.as_slice());
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_area_len();
            assert(store.area().subrange(0, LABELS as int) =~= self.bytes@);
        }
    }

    /// An empty table, written to a new store.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
        ensures
            area_written(final(store), old(store)),
            r.wf(),
    ))]
    pub(crate) fn format<M: Memory>(store: &mut Store<M>) -> Self {
        let bytes = vec![0; usize::from(LABELS)];
        store.write_area(0, &bytes);
        Self { bytes }
    }

    /// Declares the width of `label`'s values.
    ///
    /// # Errors
    ///
    /// [`Error::LabelInUse`] when edges of `label` were added with another width.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(),
        ensures
            area_written(final(store), old(store)),
            final(self).wf(),
            r is Ok ==> final(self).width_of(label) == width,
            r is Err ==> r == Err::<(), Error>(Error::LabelInUse) && old(self).used(label),
            forall|l: Label| l != label ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|l: Label| #[trigger] final(self).used(l) == old(self).used(l),
            old(self).used(label) ==> final(self).width_of(label) == old(self).width_of(label),
    ))]
    pub(crate) fn declare<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        label: Label,
        width: Width,
    ) -> Result<(), Error> {
        let byte = self.byte(label);
        #[cfg(verus_keep_ghost)]
        proof! {
            Width::lemma_of_size(0);
            assert(0u8 & 0x80u8 == 0) by (bit_vector);
        }
        if byte & USED != 0 {
            return if self.width(label).bytes() == width.bytes() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(Width::of_size(width.size()) == width);
                    assert(Width::of_size(self.width_of(label).size()) == self.width_of(label));
                }
                Ok(())
            } else {
                Err(Error::LabelInUse)
            };
        }
        let bits = width.bytes();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bits & USED == 0 && bits & !USED == bits) by (bit_vector)
                requires bits <= 16u8;
        }
        self.set(store, label, bits);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.bytes@[label.number() as int] == bits);
            assert(Width::of_size(width.size()) == width);
            assert forall|l: Label| l != label implies #[trigger] self.width_of(l) == old(self).width_of(l) by {
                Label::lemma_numbered(l, label);
            }
            assert forall|l: Label| #[trigger] self.used(l) == old(self).used(l) by {
                Label::lemma_numbered(l, label);
            }
        }
        Ok(())
    }

    /// Records that edges of `label` were added, fixing its width.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
        ensures
            area_written(final(store), old(store)),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|l: Label| l != label ==> #[trigger] final(self).used(l) == old(self).used(l),
            old(self).wf() ==> final(self).wf() && final(self).used(label),
    ))]
    pub(crate) fn use_label<M: Memory>(&mut self, store: &mut Store<M>, label: Label) {
        let byte = self.byte(label);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(0u8 & 0x80u8 == 0) by (bit_vector);
        }
        if byte & USED == 0 {
            let marked = byte | USED;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(marked & !USED == byte & !USED && marked & USED != 0) by (bit_vector)
                    requires marked == byte | USED;
            }
            self.set(store, label, marked);
            #[cfg(verus_keep_ghost)]
            proof! {
                if old(self).wf() {
                    assert(self.bytes@[label.number() as int] == marked);
                }
                assert forall|l: Label| l != label implies #[trigger] self.used(l) == old(self).used(l) by {
                    Label::lemma_numbered(l, label);
                }
                assert forall|l: Label| #[trigger] self.width_of(l) == old(self).width_of(l) by {
                    Label::lemma_numbered(l, label);
                }
            }
        }
    }

    /// Sets `label`'s byte, in the heap and the store.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
        ensures
            area_written(final(store), old(store)),
            final(self).bytes@.len() == old(self).bytes@.len(),
            (label.number() as int) < old(self).bytes@.len() ==> final(self).bytes@ == old(self).bytes@.update(label.number() as int, byte),
            (label.number() as int) >= old(self).bytes@.len() ==> final(self).bytes@ == old(self).bytes@,
            label.number() < LABELS,
    ))]
    fn set<M: Memory>(&mut self, store: &mut Store<M>, label: Label, byte: u8) {
        let id = label.id();
        if let Some(slot) = self.bytes.get_mut(usize::from(id)) {
            *slot = byte;
            store.write_area(u64::from(id), &[byte]);
        }
    }
}
