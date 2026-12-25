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
//! formed for any bytes the memory holds. It refuses nothing a store saved: `Saved::lemma_stored` shows
//! that the memory a store gave back holds what it needs to open it with the same parts.

use crate::error::{Error, OpenError};
use crate::store::memory::{Memory, Prefetch};
use bytes::Bytes;
pub(crate) mod memory;
#[cfg(verus_keep_ghost)]
use bytes::MEMORY_PAGE;
#[cfg(verus_keep_ghost)]
use bytes::as_map;
pub(crate) use bytes::one_page;
#[cfg(verus_keep_ghost)]
pub(crate) use bytes::{lemma_inside, lemma_outside, lemma_window, owned, placed_map, view};
use claims::Claims;
pub(crate) use claims::Marks;
#[cfg(verus_keep_ghost)]
pub(crate) use claims::{anew, in_unit, lemma_narrowed, lemma_narrowed_same, narrowed};
#[cfg(verus_keep_ghost)]
use header::FIELDS;
use header::Header;
use header::field;
pub(crate) use header::{GRAPH_AREA, GRAPH_ROOTS, PAGE};
pub(crate) use header::{LABEL_LIST, LABEL_LIST_LEN};
#[cfg(verus_keep_ghost)]
use header::{MAGIC, field_at};
#[cfg(verus_keep_ghost)]
use le::u64_of;
#[cfg(verus_keep_ghost)]
pub(crate) use nodes::RECORD_LEN as NODE_RECORD;
use nodes::{MAX_NODES, Nodes};
use pages::{Contents, Pages};
pub(crate) use pages::{MAX_PAGES, PageId};
pub(crate) use slabs::Class;
pub(crate) use slabs::SLAB_CLASSES;
use slabs::Slabs;
#[cfg(verus_keep_ghost)]
pub(crate) use slabs::{lemma_sizes_rise, size_of};
#[cfg(verus_keep_ghost)]
pub(crate) use span::agrees;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::{GhostMapAuth, GhostSubmap};

#[cfg(verus_keep_ghost)]
pub(crate) use open::{graph_ok, label_page};

#[cfg(verus_keep_ghost)]
pub(crate) use span::Span;
#[cfg(verus_keep_ghost)]
pub(crate) use span::{bytes_of, gather_map, lemma_rebased, range, reach, rebased};
#[cfg(verus_keep_ghost)]
pub(crate) use span::{lemma_written_inside, lemma_written_outside, written};

mod bytes;
mod claims;
mod header;
pub(crate) use spell::{ids, le};
mod nodes;
mod open;
mod pages;
mod slabs;
mod span;
pub(crate) mod spell;
#[cfg(test)]
pub(crate) mod tests;

/// The store.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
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
    /// The authority of the memory the store gave back.
    pub(crate) closed spec fn id(self) -> Loc {
        self.auth.id()
    }

    /// What `store` saved is of the memory's authority.
    pub(crate) proof fn lemma_id<M: Memory>(self, store: &Store<M>, bytes: Seq<u8>)
        requires
            self.holds(bytes),
            self.was(store),
        ensures
            self.id() == store.id(),
    {
    }

    /// Nothing yet of the memory the store gave back.
    pub(crate) proof fn empty(tracked &self) -> (tracked r: GhostSubmap<nat, u8>)
        ensures
            r.id() == self.id(),
            r@ == Map::<nat, u8>::empty(),
    {
        self.auth.empty()
    }

    /// The bytes the graph owned of the store's own when it gave the memory back.
    pub(crate) closed spec fn owned(self) -> Map<nat, u8> {
        self.graph@
    }

    /// The store's state as it was when it gave back memory holding `bytes`.
    pub(crate) closed spec fn holds(self, bytes: Seq<u8>) -> bool {
        &&& self.auth@ == as_map(bytes)
        &&& self.header.wf()
        &&& self.header.named()
        &&& self.header.id() == self.auth.id()
        &&& self.pages.inner_wf(&self.header, bytes.len())
        &&& self.slabs.wf(&self.header)
        &&& self.nodes.wf(&self.header)
        &&& self.nodes.settled()
        &&& self.graph.id() == self.auth.id()
    }

    /// The node records and the header's fields saved are what `contents` holds.
    pub(crate) closed spec fn read_from(self, contents: Seq<u8>) -> bool {
        &&& self.nodes.records_in(contents)
        &&& forall|f: int| 0 <= f < FIELDS ==> #[trigger] self.header.value(f) == field_at(contents, f)
    }

    /// The store whose state was saved has the records and fields saved.
    pub(crate) proof fn lemma_was_read<M: Memory>(self, store: &Store<M>, contents: Seq<u8>)
        requires
            self.was(store),
            self.read_from(contents),
        ensures
            store.read_from(contents),
            store.model().2.2 == self.model().2.2,
            store.owned() == self.owned(),
    {
        store.nodes.lemma_same_read(&self.nodes, contents);
    }

    /// What `store` saved: its header, allocator and node table, and the graph's bytes.
    pub(crate) closed spec fn was<M>(self, store: &Store<M>) -> bool {
        &&& self.header == store.header
        &&& self.pages.spare() == store.pages.spare()
        &&& self.pages.free_list() == store.pages.free_list()
        &&& self.nodes.same_records(&store.nodes)
        &&& self.graph == store.graph@
    }
}

/// `area` is the token of the graph's area of a store of authority `id`: the second half of
/// page 0, which the graph's label table fills.
pub(crate) open spec fn is_area(area: Span, id: Loc) -> bool {
    &&& area.id() == id
    &&& area.start() == GRAPH_AREA
    &&& area.bytes().len() == PAGE - GRAPH_AREA
}

/// `gap` is the token of the graph's roots of a store of authority `id` past the two it uses: held
/// so that no other token of the graph can lie in page 0.
pub(crate) open spec fn is_gap(gap: Span, id: Loc) -> bool {
    &&& gap.id() == id
    &&& gap.start() == GRAPH_ROOTS + 16
    &&& gap.bytes().len() == GRAPH_AREA - GRAPH_ROOTS - 16
}

/// `rest` is the token of what page 0 of a store of authority `id` leaves to the graph, past the
/// store's fields: the graph's roots, then its area.
pub(crate) open spec fn is_rest(rest: Span, id: Loc) -> bool {
    &&& rest.id() == id
    &&& rest.start() == GRAPH_ROOTS
    &&& rest.bytes().len() == PAGE - GRAPH_ROOTS
}

/// `after` is `before` as the graph sees it: the same bytes and records.
pub(crate) open spec fn same_as<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.id() == before.id()
    &&& after.spare() >= before.spare()
    &&& after.nodes() == before.nodes()
    &&& after.owned() == before.owned()
    &&& after.tally_fields() == before.tally_fields()
    &&& after.census_fields() == before.census_fields()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
}

/// `after` is `before` but for the bytes the graph owns: the same authority, spare pages,
/// nodes, fields and records.
pub(crate) open spec fn same_but_owned<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.id() == before.id()
    &&& after.spare() == before.spare()
    &&& after.nodes() == before.nodes()
    &&& after.tally_fields() == before.tally_fields()
    &&& after.census_fields() == before.census_fields()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
}

/// The model of what a store left of its parts: the free list, the slabs' model and the node
/// table's model.
pub(crate) type PartsModel = (Seq<u32>, (Seq<Seq<u64>>, Seq<u64>, Seq<Seq<u64>>), (Seq<nat>, Seq<nat>, Seq<nat>));

/// What [`Store::check_parts`] needs to read the parts a store left in `contents`: each as it
/// wrote it, with `model` naming them, and no unit of one part lying in another.
pub(crate) open spec fn parts_left(model: PartsModel, header: &Header, contents: Seq<u8>, claims: Claims) -> bool {
    let minted = header.value(field::MINTED as int) as nat;
    &&& pages::left(header, contents, claims, model.0)
    &&& slabs::left(model.1, header, contents, claims)
    &&& nodes::left(model.2, header, contents, claims)
    &&& forall|u: int| 0 <= u && #[trigger] slabs::unit(model.1, u) ==> !pages::unit(model.0, minted, u)
    &&& forall|u: int| 0 <= u && #[trigger] nodes::unit(model.2, u)
        ==> !pages::unit(model.0, minted, u) && !slabs::unit(model.1, u)
}

/// Unit `u` lies in a part `model` names, in a memory whose header says `minted` pages were
/// made: a free page, a slab's extent, carving or front, or a page of the node table.
pub(crate) open spec fn parts_unit(model: PartsModel, minted: nat, u: int) -> bool {
    ||| pages::unit(model.0, minted, u)
    ||| slabs::unit(model.1, u)
    ||| nodes::unit(model.2, u)
}

/// How many pages the header in memory bytes `contents` says were made.
pub(crate) open spec fn minted_in(contents: Seq<u8>) -> nat {
    field_at(contents, field::MINTED as int) as nat
}

/// `header` holds the fields and the name that memory bytes `contents` hold.
pub(crate) open spec fn reads(header: &Header, contents: Seq<u8>) -> bool {
    &&& forall|f: int| 0 <= f < FIELDS ==> #[trigger] header.value(f) == field_at(contents, f)
    &&& header.named() == (u64_of(contents.subrange(0, 8)) == MAGIC)
}

/// `claims`, of a memory of `len` bytes, took nothing past page 0.
pub(crate) open spec fn fresh(claims: Claims, len: nat) -> bool {
    &&& claims.len() == len
    &&& forall|u: int| 0 <= u < len / 16 && #[trigger] claims.taken(u) ==> u < 256
}

/// Memory bytes `contents` hold what a store left with parts `model`: the header names the
/// format, and the parts are there to read however the header and claims that open it are
/// tokened.
pub(crate) open spec fn stored(contents: Seq<u8>, model: PartsModel) -> bool {
    &&& 8 <= contents.len()
    &&& u64_of(contents.subrange(0, 8)) == MAGIC
    &&& forall|h: Header, claims: Claims| reads(&h, contents) && fresh(claims, contents.len())
        ==> #[trigger] parts_left(model, &h, contents, claims)
}

/// `after` holds what `before` held of its own bytes, and no more.
pub(crate) open spec fn shrunk<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    forall|a: nat| #[trigger] after.owned().dom().contains(a) ==> before.owned().dom().contains(a)
        && after.owned()[a] == before.owned()[a]
}

impl<M: Memory> Store<M> {
    /// What a store saved of its allocators and node table in memory `bytes` is what reopening
    /// it reads there ([`open::store_ok`]); borrowing their tokens to show it leaves the header
    /// and the allocator as they were.
    proof fn lemma_reopens(
        first: &Header,
        tracked header: &mut Header,
        tracked pages: &mut Pages,
        tracked slabs: &Slabs,
        tracked nodes: &Nodes,
        tracked bytes: &Bytes<M>,
    )
        requires
            *old(header) == *first,
            first.wf(),
            old(pages).wf(first, bytes),
            slabs.wf(first),
            nodes.wf(first),
            bytes.id() == first.id(),
            forall|f: int| 0 <= f < FIELDS ==> #[trigger] first.value(f) == field_at(bytes.contents(), f),
        ensures
            nodes::still(*old(header), *final(header), *old(pages), *final(pages), first, bytes),
            open::store_ok(bytes.contents()),
    {
        let ghost p0 = *pages;
        pages.lemma_fields(first, bytes);
        slabs.lemma_fields(first, pages, bytes, SLAB_CLASSES as int);
        nodes.lemma_readable(first, header, pages, bytes);
        let contents = bytes.contents();
        let minted = first.value(field::MINTED as int) as int;
        assert forall|c: int| 0 <= c < SLAB_CLASSES implies #[trigger] open::class_ok(contents, c, minted) by {
            assert(slabs::fields_inside(first, c));
            assert(first.value(field::SLAB_HEADS + c) == field_at(contents, field::SLAB_HEADS + c));
            assert(first.value(field::SLAB_BUMPS + c) == field_at(contents, field::SLAB_BUMPS + c));
            assert(first.value(field::SLAB_PAGES + c) == field_at(contents, field::SLAB_PAGES + c));
        }
        assert(first.value(field::MINTED as int) == field_at(contents, field::MINTED as int));
        assert(first.value(field::FREE_COUNT as int) == field_at(contents, field::FREE_COUNT as int));
        assert(first.value(field::FREE_HEAD as int) == field_at(contents, field::FREE_HEAD as int));
        bytes.lemma_contents();
    }

    /// What the store holds of its parts: the free list, the slabs' model and the node table's
    /// model.
    pub(crate) closed spec fn model(&self) -> PartsModel {
        (self.pages.free_list(), self.slabs.model(), self.nodes.model())
    }

    /// Every part agrees with the header and the memory.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.header.wf()
        &&& self.header.named()
        &&& self.pages.wf(&self.header, &self.bytes)
        &&& self.slabs.wf(&self.header)
        &&& self.nodes.wf(&self.header)
        &&& self.nodes.settled()
        &&& self.graph@.id() == self.header.id()
    }

    /// The graph's counts of its edges as the header holds them: directed edges, undirected
    /// ends and self-loops, and 0 when they hold or 1 once the graph changed since.
    pub(crate) closed spec fn tally_fields(&self) -> (u64, u64, u64, u64) {
        (
            self.header.value(field::DIRECTED as int),
            self.header.value(field::ENDS as int),
            self.header.value(field::LOOPS as int),
            self.header.value(field::STALE as int),
        )
    }

    /// The graph's counts of its nodes being deleted and deleted, as the header holds them
    /// beside the counts of its edges.
    pub(crate) closed spec fn census_fields(&self) -> (u64, u64) {
        (self.header.value(field::DELETING as int), self.header.value(field::DELETED as int))
    }

    /// What the store's memory holds.
    pub(crate) closed spec fn contents(&self) -> Seq<u8> {
        self.bytes.contents()
    }

    /// The token of the bytes the graph owns.
    pub(crate) closed spec fn owned_token(&self) -> GhostSubmap<nat, u8> {
        self.graph@
    }

    /// The token of the bytes the graph owns is of the store's authority, and holds them.
    pub(crate) proof fn lemma_owned_token(&self)
        requires
            self.wf(),
        ensures
            self.owned_token().id() == self.id(),
            self.owned_token()@ == self.owned(),
    {
    }

    /// The node records and the header's fields are what `contents` holds.
    pub(crate) closed spec fn read_from(&self, contents: Seq<u8>) -> bool {
        &&& self.nodes.records_in(contents)
        &&& forall|f: int| 0 <= f < FIELDS ==> #[trigger] self.header.value(f) == field_at(contents, f)
    }

    /// The store's node records and fields are what its memory holds.
    pub(crate) proof fn lemma_read(tracked &self)
        requires
            self.wf(),
        ensures
            self.read_from(self.contents()),
    {
        self.nodes.lemma_read(&self.header, &self.bytes);
        self.header.lemma_read(&self.bytes);
    }

    /// Two stores of the same node pages whose records and fields are what `contents` holds have
    /// as many nodes, each placed and held alike, and the same counts.
    pub(crate) proof fn lemma_read_alike(&self, other: &Self, contents: Seq<u8>)
        requires
            self.wf(),
            other.wf(),
            self.read_from(contents),
            other.read_from(contents),
            self.model().2.2 == other.model().2.2,
        ensures
            self.nodes() == other.nodes(),
            forall|i: int| 0 <= i < self.nodes() ==> #[trigger] self.spec_record_at(i) == other.spec_record_at(i)
                && self.record_bytes(i) == other.record_bytes(i),
            self.tally_fields() == other.tally_fields(),
            self.census_fields() == other.census_fields(),
    {
        assert(self.header.value(field::NODES as int) == other.header.value(field::NODES as int));
        self.nodes.lemma_read_alike(&other.nodes, &self.header, &other.header, contents);
        assert(self.header.value(field::DIRECTED as int) == other.header.value(field::DIRECTED as int));
        assert(self.header.value(field::ENDS as int) == other.header.value(field::ENDS as int));
        assert(self.header.value(field::LOOPS as int) == other.header.value(field::LOOPS as int));
        assert(self.header.value(field::STALE as int) == other.header.value(field::STALE as int));
        assert(self.header.value(field::DELETING as int) == other.header.value(field::DELETING as int));
        assert(self.header.value(field::DELETED as int) == other.header.value(field::DELETED as int));
    }

    /// Whether the graph owns the `len` bytes at `offset`.
    pub(crate) open spec fn owns(&self, offset: int, len: int) -> bool {
        owned(self.owned(), offset, len)
    }

    /// The graph's bytes, by address.
    pub(crate) closed spec fn owned(&self) -> Map<nat, u8> {
        self.graph@@
    }

    /// How many nodes there are.
    pub(crate) closed spec fn nodes(&self) -> nat {
        self.nodes.spec_len()
    }

    /// Where node `id`'s record lies.
    pub(crate) closed spec fn spec_record_at(&self, id: int) -> int {
        self.nodes.spec_record_at(id)
    }

    /// What node `id`'s record holds.
    pub(crate) closed spec fn record_bytes(&self, id: int) -> Seq<u8> {
        self.nodes.record_bytes(id)
    }

    /// How many bytes the store's memory holds.
    pub(crate) closed spec fn backed(&self) -> nat {
        self.bytes.backed()
    }

    /// The graph owns no byte past the end of its memory.
    pub(crate) proof fn lemma_owned_backed(tracked &self)
        requires
            self.wf(),
        ensures
            forall|a: nat| #[trigger] self.owned().dom().contains(a) ==> a < self.backed(),
    {
        self.bytes.lemma_agrees(self.graph.borrow());
        self.bytes.lemma_contents();
    }

    /// Bytes the graph owns have addresses that fit a `u64`.
    pub(crate) proof fn lemma_bounded(tracked &self, offset: int, len: int)
        requires
            self.wf(),
            self.owns(offset, len),
            0 <= offset,
            len > 0,
        ensures
            offset + len <= u64::MAX,
            offset + len < 0x1000_0000_0000,
    {
        self.bytes.lemma_bounded(self.graph.borrow(), offset, len);
        self.pages.lemma_backed(&self.header, &self.bytes);
    }

    /// Node `id`'s record is [`NODE_RECORD`] bytes.
    pub(crate) proof fn lemma_record_len(&self, id: int)
        requires
            self.wf(),
            0 <= id < self.nodes(),
        ensures
            self.record_bytes(id).len() == NODE_RECORD,
            0 <= self.spec_record_at(id) <= u64::MAX,
    {
        self.nodes.lemma_record_len(&self.header, id);
    }

    /// There are at most 2^32 − 1 nodes.
    pub(crate) proof fn lemma_most_nodes(&self)
        requires
            self.wf(),
        ensures
            self.nodes() <= 0xFFFF_FFFF,
    {
        self.nodes.lemma_most(&self.header);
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> area: Tracked<Span>
        ensures
            r matches Ok(store) ==> store.wf() && store.nodes() == 0 && is_rest(area@, store.id()),
    ))]
    pub(crate) fn format(memory: M) -> Result<Self, Error> {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(whole)))]
        let mut bytes = Bytes::new(memory);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut out = whole.empty();
        }
        let mut contents = Contents::Unknown;
        let mut refused = None;
        if bytes.len() == 0 {
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(more)))]
            let grown = bytes.grow(1);
            if let Err(failed) = grown {
                refused = Some(Error::OutOfMemory(failed));
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let tracked old = span::take(&mut whole);
                    whole = old.join(more);
                    assert(whole.bytes() =~= more.bytes());
                }
                contents = Contents::Zeros;
            }
        }
        if refused.is_none() && bytes.len() > MAX_PAGES * PAGE {
            refused = Some(Error::AddressSpaceExhausted);
        }
        let made = if let Some(error) = refused {
            Err(error)
        } else {
            #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(whole) => Tracked(area)))]
            let store = Self::lay(bytes, contents);
            #[cfg(verus_keep_ghost)]
            proof! {
                out = area;
            }
            Ok(store)
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(out));
        made
    }

    /// Formats the one page of the memory `memory` holds as an empty store.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> area: Tracked<Span>
        requires
            view(&memory) == Seq::new(MEMORY_PAGE as nat, |_i: int| 0u8),
        ensures
            r.wf() && r.nodes() == 0 && is_rest(area@, r.id()),
    ))]
    pub(crate) fn format_page(memory: M) -> Self {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(whole)))]
        let bytes = Bytes::new(memory);
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(whole) => Tracked(area)))]
        let store = Self::lay(bytes, Contents::Zeros);
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(area));
        store
    }

    /// Lays an empty store over `bytes`, which `whole` covers.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(whole): Tracked<Span> -> area: Tracked<Span>
        requires
            bytes.wf(),
            whole.id() == bytes.id(),
            whole.start() == 0,
            whole.bytes().len() == bytes.backed(),
            bytes.backed() >= MEMORY_PAGE,
            bytes.backed() % (MEMORY_PAGE as nat) == 0,
            bytes.backed() <= MAX_PAGES * PAGE,
            contents is Zeros ==> forall|k: int| 0 <= k < whole.bytes().len() ==> #[trigger] whole.bytes()[k] == 0,
        ensures
            r.wf() && r.nodes() == 0 && is_rest(area@, r.id()),
    ))]
    fn lay(mut bytes: Bytes<M>, contents: Contents) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(bytes.backed() >= MEMORY_PAGE);
            assert(bytes.backed() % (PAGE as nat) == 0);
            let tracked (first, rest) = whole.split(PAGE as nat);
            assert forall|k: int| contents is Zeros && 0 <= k < rest.bytes().len() implies #[trigger] rest.bytes()[k] == 0 by {
                assert(rest.bytes()[k] == whole.bytes()[k + PAGE]);
            }
            let tracked (first, area) = first.split(GRAPH_ROOTS as nat);
            let tracked nothing = first.empty();
            let tracked (_, _, graph) = nothing.into_parts();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(first)))]
        let mut header = Header::format(&mut bytes);
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(rest)))]
        let pages = Pages::format(&mut bytes, &mut header, contents);
        let slabs = Slabs::format(&header);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = header;
        }
        let nodes = Nodes::format(&header);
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
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(area));
        store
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<Saved>, Ghost(before): Ghost<Store<M>>
        requires
            saved.holds(view(&memory)),
            saved.was(&before),
        ensures
            r matches Ok(store) ==> store.wf() && same_as(&store, &before),
            graph_ok(view(&memory)) ==> r is Ok,
    ))]
    pub(crate) fn open(memory: M) -> Result<Self, OpenError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost kept = saved.nodes;
            let tracked Saved { auth, header, pages, slabs, nodes, graph } = saved;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(auth));
        let bytes = Bytes::reopen(memory);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost first = header;
            let tracked mut header = header;
            let tracked mut pages = pages;
            header.lemma_read(&bytes);
            Self::lemma_reopens(&first, &mut header, &mut pages, &slabs, &nodes, &bytes);
            pages.lemma_keeps(&first, &header, &bytes, &bytes);
            slabs.lemma_keeps(&first, &header);
            nodes.lemma_keeps(&first, &header);
            bytes.lemma_contents();
            if graph_ok(bytes.contents()) {
                open::lemma_accepted(bytes.contents());
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(header));
        let header = Header::reopen();
        if bytes.len() < PAGE {
            return Err(OpenError::NotAGraph);
        }
        header::named(header.magic(&bytes))?;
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
        #[cfg(verus_keep_ghost)]
        proof! {
            store.nodes.lemma_same_records_trans(&kept, &before.nodes);
            store.nodes.lemma_same_records(&before.nodes);
        }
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
    /// Beside the store it returns the units its allocators and node table took: the graph owns
    /// every byte of the memory but theirs.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(model): Ghost<PartsModel> -> area: Tracked<Span>
        ensures
            r matches Ok((store, marks)) ==> {
                &&& store.wf()
                &&& forall|a: nat| #[trigger] store.owned().dom().contains(a)
                    <==> (a < marks.len() && !marks.taken(a as int / 16))
                &&& is_rest(area@, store.id())
                &&& area@.bytes() == view(&memory).subrange(GRAPH_ROOTS as int, PAGE as int)
                &&& agrees(store.owned(), view(&memory))
                &&& marks.len() == view(&memory).len()
                &&& marks.len() % 16 == 0
                &&& PAGE <= marks.len()
                &&& marks.len() <= u64::MAX
                &&& store.read_from(view(&memory))
            },
            stored(view(&memory), model) ==> (r matches Ok((store, marks)) && store.model() == model
                && forall|u: int| 0 <= u < marks.len() / 16 && #[trigger] marks.taken(u)
                    ==> u < 256 || parts_unit(model, minted_in(view(&memory)), u)),
    ))]
    pub(crate) fn open_checked(memory: M) -> Result<(Self, Marks), OpenError> {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(whole)))]
        let bytes = Bytes::new(memory);
        let len = bytes.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(len % claims::WORD_BYTES == 0) by (nonlinear_arith)
                requires len % 65536 == 0;
            assert(len % 16 == 0) by (nonlinear_arith)
                requires len % 65536 == 0;
            bytes.lemma_contents();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(whole)))]
        let mut claims = Claims::new(len);
        #[cfg(verus_keep_ghost)]
        proof! {
            bytes.lemma_contents();
            if stored(bytes.contents(), model) {
                assert(claims.fits(0, PAGE as int));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(first)))]
        let claimed = claims.claim(0, PAGE);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut head = first;
            let tracked mut rest = head.empty();
            if claimed {
                let tracked (fields, tail) = span::take(&mut head).split(GRAPH_ROOTS as nat);
                head = fields;
                rest = tail;
                bytes.lemma_holds(&rest, GRAPH_ROOTS as int, (PAGE - GRAPH_ROOTS) as int);
                assert(rest.at(GRAPH_ROOTS as int, (PAGE - GRAPH_ROOTS) as int) =~= rest.bytes());
            }
        }
        #[expect(
            clippy::let_and_return,
            reason = "the proofs hand the call its token before it"
        )]
        let opened = if claimed {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(head), Ghost(model));
            let opened = Self::open_claimed(bytes, claims);
            opened
        } else {
            Err(OpenError::NotAGraph)
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(rest));
        opened
    }

    /// Opens the store in `bytes` as [`Self::open_checked`] does, once `claims` took page 0, whose
    /// fields `first` is the token of.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(first): Tracked<Span>, Ghost(model): Ghost<PartsModel>
        requires
            bytes.serves(first.id()),
            first.start() == 0,
            first.bytes().len() == GRAPH_ROOTS,
            claims.wf(),
            claims.id() == first.id(),
            fresh(claims, bytes.backed()),
        ensures
            r matches Ok((store, marks)) ==> {
                &&& store.wf()
                &&& store.id() == first.id()
                &&& forall|a: nat| #[trigger] store.owned().dom().contains(a)
                    <==> (a < marks.len() && !marks.taken(a as int / 16))
                &&& agrees(store.owned(), bytes.contents())
                &&& marks.len() == bytes.contents().len()
                &&& store.read_from(bytes.contents())
            },
            stored(bytes.contents(), model) ==> (r matches Ok((store, marks)) && store.model() == model
                && forall|u: int| 0 <= u < marks.len() / 16 && #[trigger] marks.taken(u)
                    ==> u < 256 || parts_unit(model, minted_in(bytes.contents()), u)),
    ))]
    fn open_claimed(bytes: Bytes<M>, mut claims: Claims) -> Result<(Self, Marks), OpenError> {
        #[cfg(verus_keep_ghost)]
        proof! {
            bytes.lemma_contents();
            bytes.lemma_holds(&first, 0, GRAPH_ROOTS as int);
            let contents = bytes.contents();
            assert(first.bytes() =~= contents.subrange(0, GRAPH_ROOTS as int));
            assert(first.bytes().subrange(0, 8) =~= contents.subrange(0, 8));
            assert forall|f: int| 0 <= f < FIELDS implies
                field_at(first.bytes(), f) == #[trigger] field_at(contents, f) by {
                assert(first.bytes().subrange(8 + 8 * f, 16 + 8 * f) =~= contents.subrange(8 + 8 * f, 16 + 8 * f));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(first)))]
        let header = Header::adopt();
        header::named(header.magic(&bytes))?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if stored(bytes.contents(), model) {
                assert(reads(&header, bytes.contents()));
                assert(parts_left(model, &header, bytes.contents(), claims));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(model)))]
        let parts = Self::check_parts(&bytes, &header, &mut claims);
        let (pages, slabs, nodes) = parts.ok_or(OpenError::Corrupt)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(graph)))]
        let marks = claims.into_marks();
        #[cfg(verus_keep_ghost)]
        proof! {
            bytes.lemma_agrees(&graph);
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
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_read();
        }
        Ok((store, marks))
    }

    /// The page and slab allocators and the node table of a memory opened with nothing saved,
    /// as [`Self::open_checked`] reads them: each as the store left it, when it left them so.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(model): Ghost<PartsModel>
        requires
            header.wf(),
            bytes.serves(header.id()),
            old(claims).wf(),
            old(claims).id() == header.id(),
            old(claims).len() == bytes.backed(),
        ensures
            final(claims).grew(old(claims)),
            r matches Some((pages, slabs, nodes)) ==> {
                &&& pages.inner_wf(header, bytes.backed())
                &&& slabs.wf(header)
                &&& nodes.wf(header)
                &&& nodes.settled()
            },
            r matches Some((pages, slabs, nodes)) ==> forall|u: int| 0 <= u < old(claims).len() / 16
                && #[trigger] final(claims).taken(u)
                ==> old(claims).taken(u) || pages.holds_unit(u) || slabs.holds_unit(u) || nodes.holds_unit(u),
            parts_left(model, header, bytes.contents(), *old(claims)) ==> (r matches Some((pages, slabs, nodes)) && {
                &&& pages.free_list() == model.0
                &&& slabs.model() == model.1
                &&& nodes.model() == model.2
            }),
            parts_left(model, header, bytes.contents(), *old(claims)) ==> forall|u: int| 0 <= u < old(claims).len() / 16
                && #[trigger] final(claims).taken(u)
                ==> old(claims).taken(u) || parts_unit(model, header.value(field::MINTED as int) as nat, u),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn check_parts(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
    ) -> Option<(Pages, Slabs, Nodes)> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c0 = *claims;
            let ghost minted = header.value(field::MINTED as int) as nat;
            let ghost ok = parts_left(model, header, bytes.contents(), *claims);
            bytes.lemma_contents();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(model.0)))]
        let pages = Pages::check(bytes, header, claims);
        let pages = pages?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c1 = *claims;
            if ok {
                assert forall|u: int| 0 <= u < c0.len() / 16 && #[trigger] c1.taken(u) && slabs::unit(model.1, u)
                    implies c0.taken(u) by {
                    pages.lemma_holds_unit(header, bytes.backed(), u);
                }
                slabs::lemma_left_kept(model.1, header, bytes.contents(), c0, c1);
                assert forall|u: int| 0 <= u < c0.len() / 16 && #[trigger] c1.taken(u) && nodes::unit(model.2, u)
                    implies c0.taken(u) by {
                    pages.lemma_holds_unit(header, bytes.backed(), u);
                }
                nodes::lemma_left_kept(model.2, header, bytes.contents(), c0, c1);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(model.1)))]
        let slabs = Slabs::check(bytes, header, claims);
        let slabs = slabs?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c2 = *claims;
            if ok {
                assert forall|u: int| 0 <= u < c1.len() / 16 && #[trigger] c2.taken(u) && nodes::unit(model.2, u)
                    implies c1.taken(u) by {
                    slabs.lemma_holds_unit(u);
                }
                nodes::lemma_left_kept(model.2, header, bytes.contents(), c1, c2);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(model.2)))]
        let nodes = Nodes::check(bytes, header, claims);
        let nodes = nodes?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                assert forall|u: int| 0 <= u < c0.len() / 16 && #[trigger] claims.taken(u)
                    implies c0.taken(u) || parts_unit(model, minted, u) by {
                    pages.lemma_holds_unit(header, bytes.backed(), u);
                    slabs.lemma_holds_unit(u);
                    nodes.lemma_holds_unit(u);
                }
            }
        }
        Some((pages, slabs, nodes))
    }

    /// The memory, to read.
    pub(crate) const fn memory(&self) -> &M {
        self.bytes.memory()
    }

    /// The memory back, and what the store saves of itself to reopen it ([`Self::open`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> saved: Tracked<Saved>
        requires
            self.wf(),
        ensures
            saved@.holds(view(&r)),
            saved@.was(&self),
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
        proof! {
            nodes.lemma_same_records_refl();
        }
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
            old(self).spare() >= count ==> r is Ok,
            final(self).spare() >= old(self).spare(),
            final(self).id() == old(self).id(),
            final(self).owned() == old(self).owned(),
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
    ))]
    pub(crate) fn ensure(&mut self, count: u64) -> Result<(), Error> {
        self.pages.ensure(&mut self.bytes, &self.header, count)
    }

    /// Whether an extent can be taken without growing the memory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == (self.spare() >= 1),
    ))]
    pub(crate) fn has_spare(&self) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.header), Ghost(self.bytes.backed()));
        self.pages.has_spare()
    }

    /// Takes an extent of `class` for the graph, which owns it from then on.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            old(self).spare() >= 1,
            class.valid(),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() + 1 >= old(self).spare(),
            r >= PAGE,
            r % 16 == 0,
            final(self).owns(r as int, size_of(class.id()) as int),
            old(self).owned() <= final(self).owned(),
            forall|a: nat| r <= a < r + size_of(class.id()) ==> !#[trigger] old(self).owned().contains_key(a),
            forall|a: nat| #[trigger] final(self).owned().contains_key(a)
                ==> old(self).owned().contains_key(a) || r <= a < r + size_of(class.id()),
            class.id() == SLAB_CLASSES ==> r % PAGE == 0,
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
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
            assert forall|f: int| field::NODES <= f < field::NODE_ROOTS + nodes::ROOTS implies #[trigger] self.header.value(f)
                == before.value(f) by {}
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
            old(self).owns(offset as int, size_of(class.id()) as int),
            offset % 16 == 0,
            class.id() == SLAB_CLASSES ==> offset % PAGE == 0,
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() >= old(self).spare(),
            final(self).owned() == old(self).owned().remove_keys(range(offset as nat, size_of(class.id()))),
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
    ))]
    pub(crate) fn give(&mut self, class: Class, offset: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.header;
            let ghost len = size_of(class.id());
            assert(range(offset as nat, len) <= self.graph@@.dom());
            let tracked piece = self.graph.borrow_mut().split(range(offset as nat, len));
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
            assert forall|f: int| field::NODES <= f < field::NODE_ROOTS + nodes::ROOTS implies #[trigger] self.header.value(f)
                == before.value(f) by {}
            self.nodes.lemma_keeps(&before, &self.header);
        }
    }

    /// Holds the `len` bytes at `offset`, which the graph owns, aside from the bytes it owns:
    /// their token is handed out. A checked open sets aside so the structures the graph keeps
    /// apart from its buckets, once it has checked that nothing else names them.
    #[cfg_attr(verus_keep_ghost, verus_spec(with -> span: Tracked<Span>
        requires
            old(self).wf(),
            old(self).owns(offset as int, len as int),
        ensures
            final(self).wf(),
            same_but_owned(final(self), old(self)),
            final(self).owned() == old(self).owned().remove_keys(range(offset as nat, len as nat)),
            span@.id() == old(self).id(),
            span@.start() == offset,
            span@.bytes() == bytes_of(old(self).owned(), offset as nat, len as nat),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            clippy::unused_unit,
            clippy::semicolon_if_nothing_returned,
            clippy::needless_pass_by_ref_mut,
            reason = "only the proofs move the bytes' token"
        )
    )]
    pub(crate) fn hold_aside(&mut self, offset: u64, len: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(range(offset as nat, len as nat) <= self.graph@@.dom());
            let ghost owned = self.graph@@;
            let tracked piece = self.graph.borrow_mut().split(range(offset as nat, len as nat));
            assert(piece@.dom() =~= range(offset as nat, len as nat));
            let tracked span = Span::of(piece, offset as nat, len as nat);
            assert(span.bytes() =~= bytes_of(owned, offset as nat, len as nat));
            assert(self.graph@@ =~= owned.remove_keys(range(offset as nat, len as nat)));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(span));
        ()
    }

    /// Takes the `len` bytes at `offset`, as [`Marks::mark`] does, and sets them aside from
    /// the store's own bytes: their token goes into `spans` under `key`. Nothing changes when the
    /// bytes are not whole units of the memory or some are taken already.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Tracked(spans): Tracked<&mut Map<int, Span>>, Ghost(key): Ghost<int>
        requires
            old(self).wf(),
            old(marks).spares(old(self).owned()),
            len > 0,
        ensures
            final(self).wf(),
            same_but_owned(final(self), old(self)),
            shrunk(final(self), old(self)),
            final(marks).spares(final(self).owned()),
            final(marks).grew(old(marks)),
            old(marks).fits(offset as int, len as int) ==> r,
            !r ==> *final(self) == *old(self) && *final(marks) == *old(marks) && *final(spans) == *old(spans),
            r ==> {
                &&& old(self).owns(offset as int, len as int)
                &&& final(self).owned() == old(self).owned().remove_keys(range(offset as nat, len as nat))
                &&& *final(spans) == old(spans).insert(key, final(spans)[key])
                &&& final(spans)[key].id() == old(self).id()
                &&& final(spans)[key].start() == offset
                &&& final(spans)[key].bytes() == bytes_of(old(self).owned(), offset as nat, len as nat)
                &&& offset % 16 == 0
                &&& len % 16 == 0
                &&& offset + len <= old(marks).len()
                &&& forall|u: int| offset / 16 <= u < (offset + len) / 16 ==> !#[trigger] old(marks).taken(u)
                &&& forall|u: int| 0 <= u < old(marks).len() / 16 ==>
                    #[trigger] final(marks).taken(u) == (old(marks).taken(u) || offset / 16 <= u < (offset + len) / 16)
            },
    ))]
    pub(crate) fn set_aside(&mut self, marks: &mut Marks, offset: u64, len: u64) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *marks;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.owned()));
        let taken = marks.mark(offset, len);
        if !taken {
            return false;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let () = self.hold_aside(offset, len);
        #[cfg(verus_keep_ghost)]
        proof! {
            was.lemma_len();
            assert forall|a: nat| a < marks.len() && !#[trigger] marks.taken(a as int / 16)
                implies self.owned().dom().contains(a) by {
                if offset <= a < offset + len {
                    assert(offset as int / 16 <= a as int / 16 < (offset + len) as int / 16) by (nonlinear_arith)
                        requires offset <= a < offset + len, offset % 16 == 0, len % 16 == 0;
                    assert((offset + len) as int / 16 <= was.len() / 16) by (nonlinear_arith)
                        requires offset + len <= was.len(), was.len() % 16 == 0;
                    assert(marks.taken(a as int / 16));
                } else {
                    assert(a as int / 16 < was.len() / 16) by (nonlinear_arith)
                        requires a < was.len(), was.len() % 16 == 0;
                    assert(!was.taken(a as int / 16));
                }
            }
            spans.tracked_insert(key, span);
        }
        true
    }

    /// Takes an extent of `class` to hold aside from the bytes the graph owns: its token is
    /// handed out, for [`Self::read_aside`], [`Self::write_aside`] and [`Self::give_aside`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).wf(),
            old(self).spare() >= 1,
            class.valid(),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() + 1 >= old(self).spare(),
            final(self).owned() == old(self).owned(),
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
            r >= PAGE,
            r % 16 == 0,
            r + size_of(class.id()) <= MAX_PAGES * PAGE,
            class.id() == SLAB_CLASSES ==> r % PAGE == 0,
            extent@.id() == old(self).id(),
            extent@.start() == r,
            extent@.bytes().len() == size_of(class.id()),
    ))]
    pub(crate) fn take_aside(&mut self, class: Class) -> u64 {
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
            assert forall|f: int| field::NODES <= f < field::NODE_ROOTS + nodes::ROOTS implies #[trigger] self.header.value(f)
                == before.value(f) by {}
            self.nodes.lemma_keeps(&before, &self.header);
            class.lemma_valid();
            self.bytes.within(&extent);
            self.pages.lemma_backed(&self.header, &self.bytes);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(extent));
        at
    }

    /// Gives back the extent of `class` at `offset` held aside, given its token.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(extent): Tracked<Span>
        requires
            old(self).wf(),
            class.valid(),
            extent.id() == old(self).id(),
            extent.start() == offset,
            extent.bytes().len() == size_of(class.id()),
            offset % 16 == 0,
            class.id() == SLAB_CLASSES ==> offset % PAGE == 0,
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() >= old(self).spare(),
            final(self).owned() == old(self).owned(),
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
    ))]
    pub(crate) fn give_aside(&mut self, class: Class, offset: u64) {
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
            assert forall|f: int| field::NODES <= f < field::NODE_ROOTS + nodes::ROOTS implies #[trigger] self.header.value(f)
                == before.value(f) by {}
            self.nodes.lemma_keeps(&before, &self.header);
        }
    }

    /// The offset of node `id`'s record, for [`Self::read_record`] and [`Self::write_record`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            id < self.nodes(),
        ensures
            r == self.spec_record_at(id as int),
    ))]
    pub(crate) fn record_at(&self, id: u64) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.header));
        self.nodes.record_at(id)
    }

    /// Fills `buf` with node `id`'s record, at `at`, from byte `from` on.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(id): Ghost<u64>
        requires
            self.wf(),
            id < self.nodes(),
            at == self.spec_record_at(id as int),
            from + old(buf)@.len() <= NODE_RECORD,
        ensures
            final(buf)@ == self.record_bytes(id as int).subrange(from as int, from + old(buf)@.len()),
    ))]
    pub(crate) fn read_record(&self, at: u64, from: usize, buf: &mut [u8]) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.header), Ghost(id));
        self.nodes.read_record(&self.bytes, at, from, buf);
    }

    /// Writes `data` into node `id`'s record, at `at`, from byte `from` on.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(id): Ghost<u64>
        requires
            old(self).wf(),
            id < old(self).nodes(),
            at == old(self).spec_record_at(id as int),
            from + data@.len() <= NODE_RECORD,
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() == old(self).spare(),
            final(self).nodes() == old(self).nodes(),
            final(self).owned() == old(self).owned(),
            final(self).record_bytes(id as int) == written(old(self).record_bytes(id as int), from as int, data@),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| 0 <= i < old(self).nodes() && i != id ==> #[trigger] final(self).record_bytes(i)
                == old(self).record_bytes(i),
    ))]
    pub(crate) fn write_record(&mut self, at: u64, from: usize, data: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.header), Ghost(id));
        self.nodes.write_record(&mut self.bytes, at, from, data);
    }

    /// The graph's counts of its edges as the header holds them ([`Self::write_tally`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self.tally_fields(),
    ))]
    pub(crate) fn read_tally(&self) -> (u64, u64, u64, u64) {
        (
            self.header.get(&self.bytes, field::DIRECTED),
            self.header.get(&self.bytes, field::ENDS),
            self.header.get(&self.bytes, field::LOOPS),
            self.header.get(&self.bytes, field::STALE),
        )
    }

    /// Writes the graph's counts: `fields` of its edges as `tally_fields` has them, and `nodes`
    /// of its nodes being deleted and deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() == old(self).spare(),
            final(self).owned() == old(self).owned(),
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
            final(self).tally_fields() == fields,
            final(self).census_fields() == nodes,
    ))]
    pub(crate) fn write_tally(&mut self, fields: (u64, u64, u64, u64), nodes: (u64, u64)) {
        self.write_field(field::DIRECTED, fields.0);
        self.write_field(field::ENDS, fields.1);
        self.write_field(field::LOOPS, fields.2);
        self.write_field(field::STALE, fields.3);
        self.write_field(field::DELETING, nodes.0);
        self.write_field(field::DELETED, nodes.1);
    }

    /// The graph's counts of its nodes being deleted and deleted, as the header holds them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self.census_fields(),
    ))]
    pub(crate) fn read_census(&self) -> (u64, u64) {
        (
            self.header.get(&self.bytes, field::DELETING),
            self.header.get(&self.bytes, field::DELETED),
        )
    }

    /// Marks the counts of the graph's edges the header holds as no longer holding.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() == old(self).spare(),
            final(self).owned() == old(self).owned(),
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
            final(self).tally_fields().3 == 1,
            final(self).census_fields() == old(self).census_fields(),
    ))]
    pub(crate) fn mark_stale(&mut self) {
        self.write_field(field::STALE, 1);
    }

    /// Writes `value` to `f`, one of the fields the header keeps for the graph: the counts of its
    /// edges and nodes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
            field::DIRECTED <= f < FIELDS,
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() == old(self).spare(),
            final(self).owned() == old(self).owned(),
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
            final(self).header.same_but(&old(self).header, f as int),
            final(self).header.value(f as int) == value,
    ))]
    fn write_field(&mut self, f: u64, value: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.header;
            let ghost before_bytes = self.bytes;
        }
        self.header.set(&mut self.bytes, f, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.header.value(field::NODES as int) == before.value(field::NODES as int));
            assert forall|f: int| field::NODES <= f < field::NODE_ROOTS + nodes::ROOTS implies #[trigger] self.header.value(f)
                == before.value(f) by {}
            self.pages.lemma_keeps(&before, &self.header, &before_bytes, &self.bytes);
            self.nodes.lemma_keeps(&before, &self.header);
            self.slabs.lemma_keeps(&before, &self.header);
        }
    }

    /// Takes a page for the graph to hold aside from the bytes it owns: its token is handed out,
    /// for [`Self::read_aside`] and [`Self::write_aside`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> page: Tracked<Span>
        requires
            old(self).wf(),
            old(self).spare() >= 1,
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() + 1 == old(self).spare(),
            final(self).owned() == old(self).owned(),
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
            r.id() != 0,
            page@.id() == old(self).id(),
            page@.start() == r.id() * PAGE,
            page@.bytes().len() == PAGE,
    ))]
    pub(crate) fn take_page(&mut self) -> PageId {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.header;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let page = self.pages.take(&mut self.bytes, &mut self.header);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.header.value(field::NODES as int) == before.value(field::NODES as int));
            assert forall|f: int| field::NODES <= f < field::NODE_ROOTS + nodes::ROOTS implies #[trigger] self.header.value(f)
                == before.value(f) by {}
            self.nodes.lemma_keeps(&before, &self.header);
            self.slabs.lemma_keeps(&before, &self.header);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(span));
        page
    }

    /// Writes `data` at `offset` of a page held aside, whose token is `span`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
        requires
            old(self).wf(),
            old(span).id() == old(self).id(),
            old(span).covers(offset as int, data@.len() as int),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() == old(self).spare(),
            final(self).owned() == old(self).owned(),
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
            final(span).id() == old(span).id(),
            final(span).start() == old(span).start(),
            final(span).bytes() == written(old(span).bytes(), offset - old(span).start(), data@),
            final(self).tally_fields() == old(self).tally_fields(),
            final(self).census_fields() == old(self).census_fields(),
    ))]
    pub(crate) fn write_aside(&mut self, offset: u64, data: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before_bytes = self.bytes;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        self.bytes.write(offset, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.lemma_keeps(&self.header, &self.header, &before_bytes, &self.bytes);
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

    /// How many bytes the store's memory holds, as its allocator keeps it: asking the memory
    /// can cost a hundred instructions.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r as nat == self.backed(),
            r < 0x1000_0000_0000,
    ))]
    pub(crate) fn backed_len(&self) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.lemma_backed(&self.header, &self.bytes);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.header), Ghost(self.bytes.backed()));
        self.pages.backed_bytes()
    }

    /// The `len` bytes at `offset`, which the graph owns, where they lie, if the memory lends
    /// them ([`Memory::slice`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            self.owns(offset as int, len as int),
        ensures
            r matches Some(bytes) ==> bytes@ == bytes_of(self.owned(), offset as nat, len as nat),
    ))]
    #[inline]
    pub(crate) fn slice(&self, offset: u64, len: usize) -> Option<&[u8]> {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.graph.borrow()));
        self.bytes.slice_in(offset, len)
    }

    /// Hints that the bytes at `offset` will be read soon ([`Memory::prefetch`]), and says
    /// whether it did.
    #[inline]
    pub(crate) fn prefetch(&self, offset: u64) -> Prefetch {
        self.bytes.prefetch(offset)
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
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
    ))]
    pub(crate) fn write(&mut self, offset: u64, data: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.graph.borrow_mut()));
        self.bytes.write_in(offset, data);
    }

    /// Copies the `len` bytes at `from` to `to`, all of which the graph owns, where they lie, if
    /// the memory does that ([`Memory::copy_within`]), and says whether it did.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            len > 0,
            old(self).wf(),
            old(self).owns(from as int, len as int),
            old(self).owns(to as int, len as int),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() == old(self).spare(),
            final(self).owned() == if r {
                placed_map(old(self).owned(), to as int, bytes_of(old(self).owned(), from as nat, len as nat))
            } else {
                old(self).owned()
            },
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
    ))]
    #[inline]
    pub(crate) fn copy_within(&mut self, from: u64, to: u64, len: usize) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.graph.borrow_mut()));
        self.bytes.copy_in(from, to, len)
    }

    /// How many nodes there are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.nodes(),
    ))]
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
            final(self).id() == old(self).id(),
            final(self).owned() == old(self).owned(),
            forall|i: int| 0 <= i < old(self).nodes() ==> #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| 0 <= i < old(self).nodes() ==> #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
            r is Ok ==> final(self).nodes() <= MAX_NODES && MAX_NODES <= u32::MAX,
            r matches Ok(id) ==> id == old(self).nodes() && final(self).nodes() == old(self).nodes() + 1
                && final(self).record_bytes(id as int) == Seq::new(NODE_RECORD as nat, |_i: int| 0u8),
            r is Err ==> final(self).nodes() == old(self).nodes(),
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
        let id = self.nodes.len();
        self.nodes
            .add_run(&mut self.bytes, &mut self.header, &mut self.pages, 1);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.slabs.lemma_keeps(&before, &self.header);
            assert(self.record_bytes(id as int) == nodes::blank());
        }
        Ok(id)
    }

    /// Adds `count` nodes, returning the id of the first: theirs follow it. A page of nodes at
    /// a time, it writes the node count once a page instead of once a node.
    ///
    /// # Errors
    ///
    /// As [`Self::add_node`]; no node is added then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).owned() == old(self).owned(),
            forall|i: int| 0 <= i < old(self).nodes() ==> #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| 0 <= i < old(self).nodes() ==> #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
            r is Ok ==> final(self).nodes() <= MAX_NODES && MAX_NODES <= u32::MAX,
            r matches Ok(first) ==> first == old(self).nodes() && final(self).nodes() == old(self).nodes() + count
                && forall|i: int| first <= i < final(self).nodes() ==> #[trigger] final(self).record_bytes(i)
                    == Seq::new(NODE_RECORD as nat, |_i: int| 0u8),
            r is Err ==> final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn add_nodes(&mut self, count: u64) -> Result<u64, Error> {
        if count > MAX_NODES || self.nodes.len() > MAX_NODES - count {
            return Err(Error::NodeIdsExhausted);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.nodes.lemma_bounded(&self.header);
        }
        // Each page of nodes takes at most a node page and a table page, and the table may take
        // its root pages left.
        #[expect(
            clippy::manual_div_ceil,
            reason = "Verus has no specification of `div_ceil`"
        )]
        let pages =
            2 * ((count + (nodes::PER_PAGE - 1)) / nodes::PER_PAGE) + self.nodes.roots_left();
        self.pages.ensure(&mut self.bytes, &self.header, pages)?;
        let first = self.nodes.len();
        let mut left = count;
        // Bound: argument: the nodes the caller adds.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.id() == old(self).id(),
                self.owned() == old(self).owned(),
                first == old(self).nodes(),
                left <= count,
                self.nodes() + left == first + count,
                first + count <= MAX_NODES,
                self.pages.spare() >= 2 * ((left + 127) / 128) + self.nodes.spec_roots_left(),
                forall|i: int| 0 <= i < first ==> #[trigger] self.spec_record_at(i) == old(self).spec_record_at(i),
                forall|i: int| 0 <= i < first ==> #[trigger] self.record_bytes(i) == old(self).record_bytes(i),
                forall|i: int| first <= i < self.nodes() ==> #[trigger] self.record_bytes(i) == nodes::blank(),
            decreases left,
        ))]
        while left > 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                self.nodes.lemma_bounded(&self.header);
                let ghost before = self.header;
                let ghost s0 = *self;
                let ghost spare = self.pages.spare();
                let ghost needs = self.nodes.spec_needs();
                self.nodes.lemma_needs();
                assert(2 * ((left + 127) / 128) >= 2) by (nonlinear_arith)
                    requires left >= 1;
            }
            let run = self
                .nodes
                .add_run(&mut self.bytes, &mut self.header, &mut self.pages, left);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.slabs.lemma_keeps(&before, &self.header);
                assert(2 * ((0u64 + 127) / 128) == 0);
                if needs > 0 {
                    if run != left {
                        assert(2 * ((left - run + 127) / 128) + 2 == 2 * ((left + 127) / 128)) by (nonlinear_arith)
                            requires run == 128, left > run;
                    }
                } else {
                    assert(2 * ((left - run + 127) / 128) <= 2 * ((left + 127) / 128)) by (nonlinear_arith)
                        requires run <= left;
                }
                assert forall|i: int| first <= i < self.nodes() implies #[trigger] self.record_bytes(i) == nodes::blank() by {
                    if i < s0.nodes() {
                        assert(s0.record_bytes(i) == nodes::blank());
                    }
                }
                assert forall|i: int| 0 <= i < first implies #[trigger] self.record_bytes(i) == old(self).record_bytes(i) by {
                    assert(s0.record_bytes(i) == old(self).record_bytes(i));
                }
                assert forall|i: int| 0 <= i < first implies #[trigger] self.spec_record_at(i) == old(self).spec_record_at(i) by {
                    assert(s0.spec_record_at(i) == old(self).spec_record_at(i));
                }
            }
            left -= run;
        }
        Ok(first)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Saved {
    /// What the store saved of its parts: the free list, the slabs' model and the node table's
    /// model.
    pub(crate) closed spec fn model(self) -> PartsModel {
        (self.pages.free_list(), self.slabs.model(), self.nodes.model())
    }

    /// The memory a store gave back holding `bytes` holds what it saved: [`Store::open_checked`]
    /// opens it with this model.
    ///
    /// `others`, the bytes the graph held of the same memory, hold what the memory does, past the
    /// store's fields and in no unit of its parts.
    pub(crate) proof fn lemma_stored(tracked self, bytes: Seq<u8>, tracked others: GhostSubmap<nat, u8>)
        requires
            self.holds(bytes),
            others.id() == self.id(),
        ensures
            stored(bytes, self.model()),
            agrees(others@, bytes),
            agrees(self.owned(), bytes),
            others@.dom().disjoint(self.owned().dom()),
            forall|a: nat| #[trigger] others@.dom().contains(a) ==> GRAPH_ROOTS <= a,
            forall|a: nat| #[trigger] self.owned().dom().contains(a) ==> GRAPH_ROOTS <= a,
            forall|a: nat, u: int| #[trigger] others@.dom().contains(a) && #[trigger] in_unit(u, a)
                ==> !parts_unit(self.model(), minted_in(bytes), u),
            forall|a: nat, u: int| #[trigger] self.owned().dom().contains(a) && #[trigger] in_unit(u, a)
                ==> !parts_unit(self.model(), minted_in(bytes), u),
            self.read_from(bytes),
    {
        let ghost model = self.model();
        let ghost hd = self.header;
        let ghost len = bytes.len();
        let ghost mine = self.owned();
        let tracked Saved { auth, header, pages, slabs, nodes, graph } = self;
        let tracked mut into = auth.empty();
        header.gather(&mut into);
        let ghost g1 = into@;
        pages.gather(&hd, len, &mut into);
        let ghost g2 = into@;
        slabs.gather(&hd, &mut into);
        let ghost g3 = into@;
        assert(g1.dom().contains(0));
        assert(g2.dom().contains(0));
        assert(g3.dom().contains(0));
        nodes.gather(&hd, &mut into);
        let ghost g4 = into@;
        let ghost theirs = others@;
        into.combine(others);
        let ghost g5 = into@;
        into.combine(graph);
        let ghost g6 = into@;
        into.agree(&auth);
        assert forall|a: nat| #[trigger] g6.dom().contains(a) implies a < len && bytes[a as int] == g6[a] by {
            assert(as_map(bytes).dom().contains(a));
        }
        assert(agrees(mine, bytes)) by {
            assert forall|a: nat| #[trigger] mine.dom().contains(a) implies a < len && bytes[a as int] == mine[a] by {
                assert(g6.dom().contains(a));
            }
        }
        assert forall|a: nat| #[trigger] g5.dom().contains(a) implies a < len && bytes[a as int] == g5[a] by {
            assert(g6.dom().contains(a));
        }
        assert(agrees(theirs, bytes)) by {
            assert forall|a: nat| #[trigger] theirs.dom().contains(a) implies a < len && bytes[a as int] == theirs[a] by {
                assert(g5.dom().contains(a));
            }
        }
        assert forall|a: nat| #[trigger] g4.dom().contains(a) implies a < len && bytes[a as int] == g4[a] by {
            assert(g5.dom().contains(a));
        }
        assert(agrees(g4, bytes));
        assert(nodes.records_in(bytes));
        assert forall|a: nat| #[trigger] g3.dom().contains(a) implies a < len && bytes[a as int] == g3[a] by {
            assert(g4.dom().contains(a));
        }
        assert(agrees(g3, bytes));
        assert forall|a: nat| #[trigger] g2.dom().contains(a) implies a < len && bytes[a as int] == g2[a] by {
            assert(g3.dom().contains(a));
        }
        assert(agrees(g2, bytes));
        assert forall|a: nat| #[trigger] g1.dom().contains(a) implies a < len && bytes[a as int] == g1[a] by {
            assert(g2.dom().contains(a));
        }
        assert(agrees(g1, bytes));
        assert(hd.named());
        let minted = hd.value(field::MINTED as int) as nat;
        assert forall|u: int| 0 <= u && #[trigger] slabs::unit(model.1, u) implies !pages::unit(model.0, minted, u) by {
            assert(g3.dom().contains((16 * u) as nat));
            assert(16 * u < len);
            assert(u < len / 16) by (nonlinear_arith) requires 16 * u < len, len % 4096 == 0;
        }
        assert forall|u: int| 0 <= u && #[trigger] nodes::unit(model.2, u)
            implies !pages::unit(model.0, minted, u) && !slabs::unit(model.1, u) by {
            assert(g4.dom().contains((16 * u) as nat));
            assert(16 * u < len);
            assert(u < len / 16) by (nonlinear_arith) requires 16 * u < len, len % 4096 == 0;
            if pages::unit(model.0, minted, u) {
                assert(g2.dom().contains((16 * u) as nat));
            }
        }
        assert forall|a: nat| #[trigger] mine.dom().contains(a) implies GRAPH_ROOTS <= a by {
            if a < GRAPH_ROOTS {
                assert(g1.dom().contains(a));
                assert(g5.dom().contains(a));
            }
        }
        assert forall|a: nat| #[trigger] g4.dom().contains(a)
            implies !mine.dom().contains(a) && !theirs.dom().contains(a) by {
            assert(g5.dom().contains(a));
        }
        assert forall|a: nat, u: int| #![trigger in_unit(u, a)]
            (mine.dom().contains(a) || theirs.dom().contains(a)) && in_unit(u, a)
            implies !parts_unit(model, minted, u) by {
            assert(a < len);
            assert(0 <= u < len / 16) by (nonlinear_arith) requires 16 * u <= a < 16 * u + 16, a < len, len % 4096 == 0;
            if pages::unit(model.0, minted, u) {
                assert(g2.dom().contains(a));
                assert(g3.dom().contains(a));
            } else if slabs::unit(model.1, u) {
                assert(g3.dom().contains(a));
            }
            if parts_unit(model, minted, u) {
                assert(g4.dom().contains(a));
            }
        }
        assert forall|a: nat| #[trigger] theirs.dom().contains(a) implies GRAPH_ROOTS <= a by {
            if a < GRAPH_ROOTS {
                assert(g1.dom().contains(a));
                assert(g4.dom().contains(a));
            }
        }
        assert forall|f: int| 0 <= f < FIELDS implies #[trigger] hd.value(f) == field_at(bytes, f) by {
            assert(agrees(g1, bytes));
        }
        assert(minted_in(bytes) == minted) by {
            assert(hd.value(field::MINTED as int) == field_at(bytes, field::MINTED as int));
        }
        assert forall|h: Header, claims: Claims| reads(&h, bytes) && fresh(claims, len)
            implies #[trigger] parts_left(model, &h, bytes, claims) by {
            assert forall|f: int| 0 <= f < FIELDS implies #[trigger] hd.value(f) == h.value(f) by {
                assert(hd.value(f) == field_at(bytes, f));
            }
            assert(h.value(field::MINTED as int) == hd.value(field::MINTED as int));
            assert(h.value(field::FREE_COUNT as int) == hd.value(field::FREE_COUNT as int));
            assert(h.value(field::FREE_HEAD as int) == hd.value(field::FREE_HEAD as int));
            assert(pages::lies(model.0, minted, bytes));
            assert forall|u: int| 0 <= u < claims.len() / 16 && model.0.contains((u / 256) as u32)
                implies !#[trigger] claims.taken(u) by {
                let i = choose|i: int| 0 <= i < model.0.len() && model.0[i] == (u / 256) as u32;
                assert(0 < model.0[i]);
            }
            assert forall|u: int| minted * 256 <= u < claims.len() / 16 implies !#[trigger] claims.taken(u) by {}
            assert(pages::left(&h, bytes, claims, model.0));
            slabs::lemma_same_fields(model.1, &hd, &h, bytes, claims);
            nodes::lemma_same_fields(model.2, &hd, &h, bytes);
            nodes::lemma_left_fresh(model.2, &h, bytes, claims);
        }
    }
}

} // verus!

#[cfg(test)]
impl<M: Memory> Store<M> {
    /// Pages minted.
    pub(crate) const fn pages_minted(&self) -> u32 {
        self.pages.minted()
    }
}
