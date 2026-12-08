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
use bytes::{owned, placed_map, view};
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
use vstd::resource::map::{GhostMapAuth, GhostSubmap};

#[cfg(verus_keep_ghost)]
use span::{Span, bytes_of};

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
    /// The bytes the graph owns: the extents it took.
    #[cfg(verus_keep_ghost)]
    graph: Tracked<GhostSubmap<nat, u8>>,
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
    tracked graph: GhostSubmap<nat, u8>,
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
        &&& self.graph.id() == self.auth.id()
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
        &&& self.graph@.id() == self.header.id()
    }

    /// Whether the graph owns the `len` bytes at `offset`.
    pub(crate) open spec fn owns(&self, offset: int, len: int) -> bool {
        owned(self.owned(), offset, len)
    }

    /// The graph's bytes, by address.
    pub(crate) closed spec fn owned(&self) -> Map<nat, u8> {
        self.graph@@
    }

    /// The bytes the memory holds.
    pub(crate) closed spec fn contents(&self) -> Seq<u8> {
        self.bytes.contents()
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
            let tracked nothing = first.empty();
            let tracked (_, _, graph) = nothing.into_parts();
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
        #[cfg(verus_keep_ghost_body)]
        proof_with! {graph: Tracked(graph)}
        let store = Self {
            bytes,
            header,
            pages,
            slabs,
            nodes,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            graph: erased!(Tracked),
        };
        Ok(store)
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
            let tracked Saved { auth, header, pages, slabs, nodes, graph } = saved;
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
        #[cfg(verus_keep_ghost_body)]
        proof_with! {graph: Tracked(graph)}
        let store = Self {
            bytes,
            header,
            pages,
            slabs,
            nodes,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            graph: erased!(Tracked),
        };
        Ok(store)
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
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(graph)))]
        let () = claims.into_rest();
        #[cfg(verus_keep_ghost_body)]
        proof_with! {graph: Tracked(graph)}
        let store = Self {
            bytes,
            header,
            pages,
            slabs,
            nodes,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            graph: erased!(Tracked),
        };
        Ok(store)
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
            final(claims).id() == old(claims).id(),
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
            graph,
        } = self;
        #[cfg(not(verus_keep_ghost))]
        let Self { bytes, .. } = self;
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(auth)))]
        let memory = bytes.into_memory();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked saved = Saved { auth, header, pages, slabs, nodes, graph: graph.get() };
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

    /// Takes an extent of `class` for the graph, which owns it from then on.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            old(self).spare() >= 1,
            class.valid(),
        ensures
            final(self).wf(),
            final(self).spare() + 1 >= old(self).spare(),
            r >= PAGE,
            final(self).owns(r as int, slabs::size_of(class.id()) as int),
            old(self).owned() <= final(self).owned(),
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
            let ghost owned = self.graph@@;
            let tracked (_, _, map) = extent.into_parts();
            self.graph.borrow_mut().combine(map);
            assert(owned <= self.graph@@);
        }
        at
    }

    /// Gives back the extent of `class` at `offset`, which the graph owns and owns no longer.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
            class.valid(),
            old(self).owns(offset as int, slabs::size_of(class.id()) as int),
            class.id() == slabs::SLAB_CLASSES ==> offset % PAGE == 0,
        ensures
            final(self).wf(),
            final(self).spare() >= old(self).spare(),
            final(self).owned() == old(self).owned().remove_keys(span::range(offset as nat, slabs::size_of(class.id()))),
    ))]
    pub(crate) fn give(&mut self, class: Class, offset: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.header;
            let ghost len = slabs::size_of(class.id());
            assert(span::range(offset as nat, len) <= self.graph@@.dom());
            let tracked piece = self.graph.borrow_mut().split(span::range(offset as nat, len));
            let tracked extent = Span::of(piece, offset as nat, len);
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

    /// Fills `buf` with the bytes at `offset`, which the graph owns.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.wf(),
            self.owns(offset as int, old(buf)@.len() as int),
        ensures
            final(buf)@ == bytes_of(self.owned(), offset as nat, old(buf)@.len()),
    ))]
    pub(crate) fn read(&self, offset: u64, buf: &mut [u8]) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.graph.borrow()));
        self.bytes.read_in(offset, buf);
    }

    /// Writes `data` at `offset`, which the graph owns.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
            old(self).owns(offset as int, data@.len() as int),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() == old(self).spare(),
            final(self).owned() == placed_map(old(self).owned(), offset as int, data@),
    ))]
    pub(crate) fn write(&mut self, offset: u64, data: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.graph.borrow_mut()));
        self.bytes.write_in(offset, data);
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

impl<M: Memory> Store<M> {
    /// The offset of node `id`'s record, if there is such a node.
    pub(crate) fn record(&self, id: u64) -> Option<u64> {
        self.nodes.record(id)
    }
}
