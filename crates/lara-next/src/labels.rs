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

impl Labels {
    /// An empty table, written to a new store.
    pub(crate) fn format<M: Memory>(store: &mut Store<M>) -> Self {
        let bytes = vec![0; usize::from(LABELS)];
        store.write_area(0, &bytes);
        Self { bytes }
    }

    /// The table of a reopened store.
    pub(crate) fn load<M: Memory>(store: &Store<M>) -> Self {
        let mut bytes = vec![0; usize::from(LABELS)];
        store.read_area(0, &mut bytes);
        Self { bytes }
    }

    /// Declares the width of `label`'s values.
    ///
    /// # Errors
    ///
    /// [`Error::LabelInUse`] when edges of `label` were added with another width.
    pub(crate) fn declare<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        label: Label,
        width: Width,
    ) -> Result<(), Error> {
        let byte = self.byte(label);
        if byte & USED != 0 {
            return if self.width(label) == width {
                Ok(())
            } else {
                Err(Error::LabelInUse)
            };
        }
        self.set(store, label, width.bytes());
        Ok(())
    }

    /// Records that edges of `label` were added, fixing its width.
    pub(crate) fn use_label<M: Memory>(&mut self, store: &mut Store<M>, label: Label) {
        let byte = self.byte(label);
        if byte & USED == 0 {
            self.set(store, label, byte | USED);
        }
    }

    /// Sets `label`'s byte, in the heap and the store.
    fn set<M: Memory>(&mut self, store: &mut Store<M>, label: Label, byte: u8) {
        if let Some(slot) = self.bytes.get_mut(label.index()) {
            *slot = byte;
            store.write_area(u64::from(label.id()), &[byte]);
        }
    }
}
