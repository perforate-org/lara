//! The store: one memory in 4 KiB pages, a header, the page and slab allocators, and the node
//! table.
//!
//! Layers, each using only those before it: `span` (the proofs' tokens), `bytes` (the memory,
//! trusted), `header`, `pages`, then `slabs` and `nodes` side by side.

use crate::error::{Error, OpenError};
use bytes::Bytes;
#[cfg(verus_keep_ghost)]
use bytes::MEMORY_PAGE;
#[cfg(verus_keep_ghost)]
use header::field;
use header::{Header, PAGE};
use lara_graph::Memory;
use nodes::{MAX_NODES, Nodes};
use pages::{MAX_PAGES, Pages};
use slabs::{Class, Slabs};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use span::Span;

/// A ghost or tracked field's value in the build that erases proofs: Verus compiles a crate twice,
/// verifying with `verus_keep_ghost_body` and then building without it, and a constructor's
/// `proof_with!` fields are dropped from the second build.
#[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
macro_rules! erased {
    (Tracked) => {
        vstd::prelude::Tracked::assume_new_fallback(|| unreachable!())
    };
    (Ghost) => {
        vstd::prelude::Ghost::assume_new_fallback(|| unreachable!())
    };
}

mod bytes;
mod header;
mod nodes;
mod open;
mod pages;
mod slabs;
mod span;
#[cfg(test)]
mod tests;

/// The store.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
pub(crate) struct Store<M> {
    bytes: Bytes<M>,
    header: Header,
    pages: Pages,
    slabs: Slabs,
    nodes: Nodes,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M> Store<M> {
    /// Every part agrees with the header and the memory.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.header.wf()
        &&& self.pages.wf(&self.header, &self.bytes)
        &&& self.slabs.wf(&self.header)
        &&& self.nodes.wf(&self.header)
    }

    /// Pages that can be taken without growing the memory.
    pub(crate) closed spec fn spare(&self) -> nat {
        self.pages.spare()
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Store<M> {
    /// Formats `memory` as an empty store, growing it to one page of the memory if it is
    /// empty.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] when an empty memory cannot grow, [`Error::AddressSpaceExhausted`]
    /// when the memory holds more bytes than page ids reach.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(store) ==> store.wf(),
    ))]
    pub(crate) fn format(memory: M) -> Result<Self, Error> {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(whole)))]
        let mut bytes = Bytes::new(memory);
        if bytes.len() == 0 {
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(more)))]
            let grown = bytes.grow(1);
            if let Err(failed) = grown {
                return Err(Error::OutOfMemory(failed));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let tracked old = span::take(&mut whole);
                whole = old.join(more);
            }
        }
        if bytes.len() > MAX_PAGES * PAGE {
            return Err(Error::AddressSpaceExhausted);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(bytes.backed() >= MEMORY_PAGE);
            assert(bytes.backed() % (PAGE as nat) == 0);
            let tracked (first, rest) = whole.split(PAGE as nat);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(first)))]
        let mut header = Header::format(&bytes);
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(rest)))]
        let mut pages = Pages::format(&bytes, &mut header);
        let slabs = Slabs::format(&header);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = header;
        }
        let nodes = Nodes::format(&bytes, &mut header, &mut pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            slabs.lemma_keeps(&before, &header);
        }
        Ok(Self {
            bytes,
            header,
            pages,
            slabs,
            nodes,
        })
    }

    /// Reopens a store [`Self::format`] made in `memory`.
    ///
    /// # Errors
    ///
    /// [`OpenError::NotAGraph`] when the memory does not start with a store's header,
    /// [`OpenError::Corrupt`] when its fields contradict each other or the memory's size.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(store) ==> store.wf(),
    ))]
    pub(crate) fn open(memory: M) -> Result<Self, OpenError> {
        open::open(memory)
    }

    /// The memory back.
    pub(crate) fn into_memory(self) -> M {
        self.bytes.into_memory()
    }

    /// Makes sure `count` pages can be taken without growing the memory.
    ///
    /// # Errors
    ///
    /// As [`Pages::ensure`]; nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            count <= MAX_PAGES,
        ensures
            final(self).wf(),
            r is Ok ==> final(self).spare() >= count,
            final(self).spare() >= old(self).spare(),
    ))]
    #[cfg_attr(
        not(any(test, verus_keep_ghost)),
        expect(dead_code, reason = "the buckets (stage N2) make sure of their pages")
    )]
    pub(crate) fn ensure(&mut self, count: u64) -> Result<(), Error> {
        self.pages.ensure(&mut self.bytes, &self.header, count)
    }

    /// Takes an extent of `class`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).wf(),
            old(self).spare() >= 1,
            class.valid(),
        ensures
            final(self).wf(),
            final(self).spare() + 1 >= old(self).spare(),
            r >= PAGE,
            extent@.start() == r,
            extent@.bytes().len() == slabs::size_of(class.id()),
    ))]
    #[cfg_attr(
        not(any(test, verus_keep_ghost)),
        expect(dead_code, reason = "the buckets (stage N2) hold extents")
    )]
    pub(crate) fn take(&mut self, class: Class) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.header;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let at = self
            .slabs
            .take(&self.bytes, &mut self.header, &mut self.pages, class);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.header.value(field::NODES as int) == before.value(field::NODES as int));
            assert(self.header.value(field::NODE_ROOT as int) == before.value(field::NODE_ROOT as int));
            self.nodes.lemma_keeps(&before, &self.header);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(extent));
        at
    }

    /// Frees the extent of `class` at `offset`, given its token.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(extent): Tracked<Span>
        requires
            old(self).wf(),
            class.valid(),
            extent.start() == offset,
            extent.bytes().len() == slabs::size_of(class.id()),
            class.id() == slabs::SLAB_CLASSES ==> offset % PAGE == 0,
        ensures
            final(self).wf(),
            final(self).spare() >= old(self).spare(),
    ))]
    #[cfg_attr(
        not(any(test, verus_keep_ghost)),
        expect(dead_code, reason = "the buckets (stage N2) hold extents")
    )]
    pub(crate) fn give(&mut self, class: Class, offset: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.header;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(extent));
        self.slabs.give(
            &self.bytes,
            &mut self.header,
            &mut self.pages,
            class,
            offset,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.header.value(field::NODES as int) == before.value(field::NODES as int));
            assert(self.header.value(field::NODE_ROOT as int) == before.value(field::NODE_ROOT as int));
            self.nodes.lemma_keeps(&before, &self.header);
        }
    }

    /// How many nodes there are.
    pub(crate) const fn node_count(&self) -> u64 {
        self.nodes.len()
    }

    /// Adds a node, returning its id.
    ///
    /// # Errors
    ///
    /// [`Error::NodeIdsExhausted`] when every id is taken; otherwise as [`Self::ensure`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    ))]
    pub(crate) fn add_node(&mut self) -> Result<u64, Error> {
        if self.nodes.len() >= MAX_NODES {
            return Err(Error::NodeIdsExhausted);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.nodes.lemma_bounded(&self.header);
        }
        let needs = self.nodes.needs();
        self.pages.ensure(&mut self.bytes, &self.header, needs)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.header;
        }
        let id = self
            .nodes
            .add(&self.bytes, &mut self.header, &mut self.pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.slabs.lemma_keeps(&before, &self.header);
        }
        Ok(id)
    }
}
