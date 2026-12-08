//! The label table: each label's value width, and whether edges of it were added, one byte per
//! label in the header's second half.

use crate::edge::{LABELS, Label, Width};
use crate::error::Error;
use crate::store::{GRAPH_AREA, Store};
use alloc::vec;
use alloc::vec::Vec;
use lara_graph::Memory;

/// The bit of a label's byte saying edges of it were added: its width is then fixed.
const USED: u8 = 0x80;

/// The label table, held in the heap and written through.
pub(crate) struct Labels {
    bytes: Vec<u8>,
}

impl Labels {
    /// An empty table, written to a new store.
    pub(crate) fn format<M: Memory>(store: &mut Store<M>) -> Self {
        let bytes = vec![0; usize::from(LABELS)];
        store.write(GRAPH_AREA, &bytes);
        Self { bytes }
    }

    /// The table of a reopened store.
    pub(crate) fn load<M: Memory>(store: &Store<M>) -> Self {
        let mut bytes = vec![0; usize::from(LABELS)];
        store.read(GRAPH_AREA, &mut bytes);
        Self { bytes }
    }

    /// The width of `label`'s values.
    pub(crate) fn width(&self, label: Label) -> Width {
        Width::new(self.byte(label) & !USED).unwrap_or(Width::NONE)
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

    /// `label`'s byte.
    fn byte(&self, label: Label) -> u8 {
        self.bytes.get(label.index()).copied().unwrap_or(0)
    }

    /// Sets `label`'s byte, in the heap and the store.
    fn set<M: Memory>(&mut self, store: &mut Store<M>, label: Label, byte: u8) {
        if let Some(slot) = self.bytes.get_mut(label.index()) {
            *slot = byte;
            store.write(GRAPH_AREA + u64::from(label.id()), &[byte]);
        }
    }
}
