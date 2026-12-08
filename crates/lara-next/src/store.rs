//! The store: one memory in 4 KiB pages, a header, the page and slab allocators, and the node
//! table.
//!
//! Layers, each using only those before it: `span` (the proofs' tokens), `bytes` (the memory:
//! only the [`Memory`] contract it states is trusted), `claims` (the bytes a checked open has
//! handed out), `header`, `pages`, then `slabs` and `nodes` side by side.
//!
//! A store opens two ways. [`Store::open`] takes back what [`Store::into_memory`] saved, as its
//! precondition, and checks only the header. [`Store::open_checked`] takes nothing on trust: it
//! cuts every part's tokens from the one token of the whole memory as it reads the free lists and
//! the node table, refusing any part that overlaps another, so the store it opens is proved well
//! formed for any bytes the memory holds.

use crate::error::{Error, OpenError};
use bytes::Bytes;
#[cfg(verus_keep_ghost)]
use bytes::MEMORY_PAGE;
#[cfg(verus_keep_ghost)]
use bytes::view;
use claims::Claims;
use header::Header;
#[cfg(verus_keep_ghost)]
use header::field;
pub(crate) use header::{GRAPH_AREA, PAGE};
use lara_graph::Memory;
pub(crate) use nodes::RECORD_LEN as NODE_RECORD;
use nodes::{MAX_NODES, Nodes};
use pages::{MAX_PAGES, Pages};
pub(crate) use slabs::Class;
use slabs::Slabs;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::GhostMapAuth;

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
mod claims;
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

/// What a store saves of itself when it gives its memory back: the authority over the memory's
/// bytes, and the proofs' state of each part. [`Store::open`] takes it back.
pub(crate) tracked struct Saved {
    tracked auth: GhostMapAuth<nat, u8>,
    tracked header: Header,
    tracked pages: Pages,
    tracked slabs: Slabs,
    tracked nodes: Nodes,
}

impl Saved {
    /// The store's state as it was when it gave back memory holding `bytes`.
    pub(crate) closed spec fn holds(self, bytes: Seq<u8>) -> bool {
        &&& self.auth@ == bytes::as_map(bytes)
        &&& self.header.wf()
        &&& self.header.id() == self.auth.id()
        &&& self.pages.inner_wf(&self.header, bytes.len())
        &&& self.slabs.wf(&self.header)
        &&& self.nodes.wf(&self.header)
        &&& self.nodes.settled()
    }
}

impl<M> Store<M> {
    /// Every part agrees with the header and the memory.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.header.wf()
        &&& self.pages.wf(&self.header, &self.bytes)
        &&& self.slabs.wf(&self.header)
        &&& self.nodes.wf(&self.header)
        &&& self.nodes.settled()
    }

    /// The authority of the store's memory: every token it hands out is a piece of it.
    pub(crate) closed spec fn id(&self) -> Loc {
        self.header.id()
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
        let mut header = Header::format(&mut bytes);
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(rest)))]
        let mut pages = Pages::format(&mut bytes, &mut header);
        let slabs = Slabs::format(&header);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = header;
        }
        let nodes = Nodes::format(&mut bytes, &mut header, &mut pages);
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

    /// Reopens the store in `memory`, which [`Self::into_memory`] gave back with `saved`.
    ///
    /// That is the precondition: the memory holds what a store of this library left in it,
    /// unchanged since. Unproved callers cannot hand `saved` over and take that on trust, as when
    /// a canister reopens its stable memory after an upgrade; the header's magic and fields are
    /// still checked, cheaply, so that a memory holding something else is refused.
    ///
    /// # Errors
    ///
    /// [`OpenError::NotAGraph`] when the memory does not start with a store's header,
    /// [`OpenError::Corrupt`] when its fields contradict each other or the memory's size.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<Saved>
        requires
            saved.holds(view(&memory)),
        ensures
            r matches Ok(store) ==> store.wf(),
    ))]
    pub(crate) fn open(memory: M) -> Result<Self, OpenError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked Saved { auth, header, pages, slabs, nodes } = saved;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(auth));
        let bytes = Bytes::reopen(memory);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(header));
        let header = Header::reopen();
        if bytes.len() < PAGE || header.magic(&bytes) != header::MAGIC {
            return Err(OpenError::NotAGraph);
        }
        open::check(&bytes)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(pages));
        let pages = Pages::reopen(&bytes, &header);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(slabs));
        let slabs = Slabs::reopen(&bytes, &header);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(nodes));
        let nodes = Nodes::reopen(&bytes, &header);
        Ok(Self {
            bytes,
            header,
            pages,
            slabs,
            nodes,
        })
    }

    /// Opens the store in `memory` with nothing taken on trust: every structure is read and
    /// checked, so that what is opened is proved well formed. Reading every table and free list
    /// page, it costs time in their number, and one byte of the heap for every 128 of the memory
    /// while it runs.
    ///
    /// # Errors
    ///
    /// [`OpenError::NotAGraph`] when the memory does not start with a store's header,
    /// [`OpenError::Corrupt`] when its fields contradict each other or the memory's size, or its
    /// free lists or node table name bytes twice, the header, or past the memory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(store) ==> store.wf(),
    ))]
    pub(crate) fn open_checked(memory: M) -> Result<Self, OpenError> {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(whole)))]
        let bytes = Bytes::new(memory);
        let len = bytes.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(len % claims::WORD_BYTES == 0) by (nonlinear_arith)
                requires len % 65536 == 0;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(whole)))]
        let mut claims = Claims::new(len);
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(first)))]
        let claimed = claims.claim(0, PAGE);
        if !claimed {
            return Err(OpenError::NotAGraph);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(first)))]
        let header = Header::adopt();
        if header.magic(&bytes) != header::MAGIC {
            return Err(OpenError::NotAGraph);
        }
        open::check(&bytes)?;
        let (pages, slabs, nodes) =
            Self::check_parts(&bytes, &header, &mut claims).ok_or(OpenError::Corrupt)?;
        Ok(Self {
            bytes,
            header,
            pages,
            slabs,
            nodes,
        })
    }

    /// The page and slab allocators and the node table of a memory opened with nothing saved,
    /// as [`Self::open_checked`] reads them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
        ensures
            r matches Some((pages, slabs, nodes)) ==> {
                &&& pages.inner_wf(header, bytes.backed())
                &&& slabs.wf(header)
                &&& nodes.wf(header)
                &&& nodes.settled()
            },
    ))]
    fn check_parts(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
    ) -> Option<(Pages, Slabs, Nodes)> {
        let pages = Pages::check(bytes, header, claims)?;
        let slabs = Slabs::check(bytes, header, claims)?;
        let nodes = Nodes::check(bytes, header, claims)?;
        Some((pages, slabs, nodes))
    }

    /// The memory back, and what the store saves of itself to reopen it ([`Self::open`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> saved: Tracked<Saved>
        requires
            self.wf(),
        ensures
            saved@.holds(view(&r)),
    ))]
    pub(crate) fn into_memory(self) -> M {
        #[cfg(verus_keep_ghost)]
        let Self {
            bytes,
            header,
            pages,
            slabs,
            nodes,
        } = self;
        #[cfg(not(verus_keep_ghost))]
        let Self { bytes, .. } = self;
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(auth)))]
        let memory = bytes.into_memory();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked saved = Saved { auth, header, pages, slabs, nodes };
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(saved));
        memory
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
            slabs::extent_of(extent@, r, class.id(), final(self).id()),
    ))]
    pub(crate) fn take(&mut self, class: Class) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.header;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let at = self
            .slabs
            .take(&mut self.bytes, &mut self.header, &mut self.pages, class);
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
            extent.id() == old(self).id(),
            extent.start() == offset,
            extent.bytes().len() == slabs::size_of(class.id()),
            class.id() == slabs::SLAB_CLASSES ==> offset % PAGE == 0,
        ensures
            final(self).wf(),
            final(self).spare() >= old(self).spare(),
    ))]
    pub(crate) fn give(&mut self, class: Class, offset: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.header;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(extent));
        self.slabs.give(
            &mut self.bytes,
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
            .add(&mut self.bytes, &mut self.header, &mut self.pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.slabs.lemma_keeps(&before, &self.header);
        }
        Ok(id)
    }
}

/// The graph's reads and writes: node records, the extents it took, and the header's
/// [`GRAPH_AREA`]. Not yet proved (the buckets' proofs come with them); trusted to stay inside
/// what the graph holds.
impl<M: Memory> Store<M> {
    /// Reads `buf.len()` bytes at `offset`.
    pub(crate) fn read(&self, offset: u64, buf: &mut [u8]) {
        self.bytes.load(offset, buf);
    }

    /// Writes `data` at `offset`.
    pub(crate) fn write(&mut self, offset: u64, data: &[u8]) {
        self.bytes.store(offset, data);
    }

    /// The offset of node `id`'s record, if there is such a node.
    pub(crate) fn record(&self, id: u64) -> Option<u64> {
        self.nodes.record(id)
    }
}
