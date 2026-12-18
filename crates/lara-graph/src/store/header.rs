//! The header: page 0 of the memory, the store's fixed fields.
//!
//! # Layout
//!
//! | bytes | holds |
//! |---|---|
//! | 0..3 | the name, `LRA` |
//! | 3 | the layout version, 1 |
//! | 4..8 | zero |
//! | 8 + 8 i .. 16 + 8 i | field `i` (below [`FIELDS`]), a little-endian `u64` |
//! | [`GRAPH_ROOTS`].. | the graph's roots: what it holds aside starts from, each a `u64` |
//! | [`GRAPH_AREA`].. | the graph's label table |
//!
//! The rest of the first quarter is unused. A store reads every field when it opens and writes
//! one through whenever its value changes, so the memory always holds the fields the heap holds.
//! The store owns the first quarter only: the graph's roots and table are tokens the graph holds,
//! which no change of the store's own can touch.

use super::bytes::Bytes;
use crate::error::OpenError;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u64, u64_bytes, u64_of};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::{GhostMapAuth, GhostSubmap};

#[cfg(verus_keep_ghost)]
use super::span::{Span, agrees, lemma_written_inside, lemma_written_outside, written};

/// The name `LRA`, the first three bytes of a formatted memory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const NAME: u64 = 0x0041_524C;

/// Bytes 0..8 of a formatted memory: the name, the layout version (1) after it as an
/// ic-stable-structures structure puts it, and zeros.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAGIC: u64 = NAME | (1 << 24);

/// Whether `word`, bytes 0..8 of a memory, is [`MAGIC`]: a store of this layout.
///
/// # Errors
///
/// [`OpenError::UnsupportedVersion`] when the memory names a store of another layout version,
/// [`OpenError::Corrupt`] when it names this one but the bytes after the version are not zero,
/// [`OpenError::NotAGraph`] when it names none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Ok <==> word == MAGIC,
))]
#[expect(clippy::as_conversions, reason = "the version byte of a word")]
pub(crate) const fn named(word: u64) -> Result<(), OpenError> {
    if word == MAGIC {
        Ok(())
    } else if word & 0xFFFF_FFFF == MAGIC {
        // This layout's name and version, with bytes after them that it leaves zero.
        Err(OpenError::Corrupt)
    } else if word & 0x00FF_FFFF == NAME {
        Err(OpenError::UnsupportedVersion(((word >> 24) & 0xFF) as u8))
    } else {
        Err(OpenError::NotAGraph)
    }
}

/// How many fields the header holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const FIELDS: u64 = 84;

/// Bytes per page of the store.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const PAGE: u64 = 4096;

/// Where the header page's second quarter starts, past the store's fields: the graph's roots, the
/// page its node label postings start from at `GRAPH_ROOTS` and the root page of its columns 8
/// bytes on, each a `u64` and 0 while there is none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const GRAPH_ROOTS: u64 = 1024;

/// Where the header page's second half starts: the store leaves it to the graph (its label
/// table).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const GRAPH_AREA: u64 = 2048;

/// Where in the graph's area its label table lists the pages it takes: page ids (`u32`, 0 for
/// none) over the [`LABEL_LIST_LEN`] bytes ending the header page. The store checks them when it
/// reopens.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LABEL_LIST: u64 = 1984;

/// The bytes of the label table's list of pages at [`LABEL_LIST`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LABEL_LIST_LEN: usize = 64;

const _: () = assert!(GRAPH_AREA + LABEL_LIST + 64 == PAGE && LABEL_LIST_LEN == 64);
const _: () = assert!(8 + 8 * FIELDS <= GRAPH_ROOTS && GRAPH_ROOTS + 16 <= GRAPH_AREA);

/// The header's fields, each a `u64`.
pub(crate) mod field {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    /// Pages minted: taken from the memory at least once, the header's included.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const MINTED: u64 = 0;
    /// The first free page, or 0 when none is.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const FREE_HEAD: u64 = 1;
    /// How many pages are free.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const FREE_COUNT: u64 = 2;
    /// How many nodes the store holds.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const NODES: u64 = 3;
    /// The node table's root pages, 0 past the last: field `NODE_ROOTS + r`, for `r` below
    /// [`crate::store::nodes::ROOTS`].
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const NODE_ROOTS: u64 = 4;
    /// The first free extent of slab class `c`: field `SLAB_HEADS + c`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const SLAB_HEADS: u64 = 36;
    /// Where slab class `c` carves its next extent: field `SLAB_BUMPS + c`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const SLAB_BUMPS: u64 = 50;
    /// The first of the pages slab class `c` carves, when its extents leave bytes at the front of
    /// a page, or 0: field `SLAB_PAGES + c`. Those bytes link the class's pages.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const SLAB_PAGES: u64 = 64;
    /// The graph's directed edges, when [`STALE`] is 0.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const DIRECTED: u64 = 78;
    /// The graph's undirected edges' ends, a self-loop's once, when [`STALE`] is 0.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const ENDS: u64 = 79;
    /// The graph's undirected self-loops, when [`STALE`] is 0.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const LOOPS: u64 = 80;
    /// 0 when the three counts before and the two of [`DELETING`] and [`DELETED`] hold, 1 once
    /// the graph changed since they were written.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const STALE: u64 = 81;
    /// The nodes being deleted, when [`STALE`] is 0.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const DELETING: u64 = 82;
    /// The nodes deleted, when [`STALE`] is 0.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) const DELETED: u64 = 83;
}

/// Where field `field` lies.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        field < FIELDS,
    ensures
        r == 8 + 8 * field,
))]
const fn at(field: u64) -> u64 {
    8 + 8 * field
}

/// The header page: its token, and the fields it holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(crate) struct Header {
    #[cfg(verus_keep_ghost)]
    span: Tracked<Span>,
    #[cfg(verus_keep_ghost)]
    values: Ghost<Seq<u64>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The value field `f` holds in header page bytes `bytes`.
pub(crate) open spec fn field_at(bytes: Seq<u8>, f: int) -> u64 {
    u64_of(bytes.subrange(8 + 8 * f, 16 + 8 * f))
}

impl Header {
    /// The token owns the first quarter of page 0, up to the graph's roots, and the bytes of each
    /// field hold its value.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.span@.start() == 0
        &&& self.span@.bytes().len() == GRAPH_ROOTS
        &&& self.values@.len() == FIELDS
        &&& forall|f: int| 0 <= f < FIELDS ==> #[trigger] field_at(self.span@.bytes(), f) == self.values@[f]
    }

    /// Whether the header's first eight bytes name this format ([`MAGIC`]).
    pub(crate) closed spec fn named(&self) -> bool {
        u64_of(self.span@.bytes().subrange(0, 8)) == MAGIC
    }

    /// Gives the header's token to `into`, which held none of its bytes. Any memory holding what
    /// `into` then holds holds the header's fields and name.
    #[verifier::spinoff_prover]
    pub(crate) proof fn gather(tracked self, tracked into: &mut GhostSubmap<nat, u8>)
        requires
            self.wf(),
            old(into).id() == self.id(),
        ensures
            final(into).id() == old(into).id(),
            forall|a: nat| #[trigger] old(into)@.dom().contains(a)
                ==> final(into)@.dom().contains(a) && final(into)@[a] == old(into)@[a],
            forall|a: nat| a < GRAPH_ROOTS ==> #[trigger] final(into)@.dom().contains(a) && !old(into)@.dom().contains(a),
            forall|contents: Seq<u8>| #[trigger] agrees(final(into)@, contents) ==> {
                &&& GRAPH_ROOTS <= contents.len()
                &&& forall|f: int| 0 <= f < FIELDS ==> #[trigger] self.value(f) == field_at(contents, f)
                &&& self.named() == (u64_of(contents.subrange(0, 8)) == MAGIC)
            },
    {
        let ghost (bytes, values) = (self.span@.bytes(), self.values@);
        let ghost first = into@;
        let tracked Header { span, .. } = self;
        let tracked span = span.get();
        span.gather(into);
        assert forall|contents: Seq<u8>| #[trigger] agrees(into@, contents) implies {
            &&& GRAPH_ROOTS <= contents.len()
            &&& forall|f: int| 0 <= f < FIELDS ==> #[trigger] values[f] == field_at(contents, f)
            &&& u64_of(bytes.subrange(0, 8)) == u64_of(contents.subrange(0, 8))
        } by {
            assert forall|k: int| 0 <= k < GRAPH_ROOTS implies contents[k] == #[trigger] bytes[k] by {
                assert(super::span::range(0, GRAPH_ROOTS as nat).contains(k as nat));
                assert(into@.dom().contains(k as nat));
                assert(into@[(0 + k) as nat] == bytes[k]);
            }
            assert(into@.dom().contains((GRAPH_ROOTS - 1) as nat));
            assert forall|f: int| 0 <= f < FIELDS implies #[trigger] values[f] == field_at(contents, f) by {
                assert(field_at(bytes, f) == values[f]);
                assert forall|k: int| 0 <= k < 8 implies #[trigger] bytes.subrange(8 + 8 * f, 16 + 8 * f)[k]
                    == contents.subrange(8 + 8 * f, 16 + 8 * f)[k] by {
                    assert(contents[8 + 8 * f + k] == bytes[8 + 8 * f + k]);
                }
                assert(bytes.subrange(8 + 8 * f, 16 + 8 * f) =~= contents.subrange(8 + 8 * f, 16 + 8 * f));
            }
            assert forall|k: int| 0 <= k < 8 implies #[trigger] bytes.subrange(0, 8)[k] == contents.subrange(0, 8)[k] by {
                assert(contents[k] == bytes[k]);
            }
            assert(bytes.subrange(0, 8) =~= contents.subrange(0, 8));
        }
    }

    /// The memory `bytes` reads holds the header's fields.
    pub(crate) proof fn lemma_read<M: Memory>(tracked &self, tracked bytes: &Bytes<M>)
        requires
            self.wf(),
            bytes.wf(),
            bytes.id() == self.id(),
        ensures
            forall|f: int| 0 <= f < FIELDS ==> #[trigger] self.value(f) == field_at(bytes.contents(), f),
    {
        let tracked span = self.span.borrow();
        bytes.lemma_holds(span, 0, GRAPH_ROOTS as int);
        let ghost (own, contents) = (span.bytes(), bytes.contents());
        bytes.lemma_contents();
        assert(span.at(0, GRAPH_ROOTS as int) =~= own);
        assert(own == contents.subrange(0, GRAPH_ROOTS as int));
        assert forall|f: int| 0 <= f < FIELDS implies #[trigger] self.value(f) == field_at(contents, f) by {
            assert(field_at(own, f) == self.values@[f]);
            assert forall|k: int| 0 <= k < 8 implies #[trigger] own.subrange(8 + 8 * f, 16 + 8 * f)[k]
                == contents.subrange(8 + 8 * f, 16 + 8 * f)[k] by {
                assert(own[8 + 8 * f + k] == contents[8 + 8 * f + k]);
            }
            assert(own.subrange(8 + 8 * f, 16 + 8 * f) =~= contents.subrange(8 + 8 * f, 16 + 8 * f));
        }
    }

    /// Memory holding `contents`, of which `auth` is the authority, holds the header's fields.
    pub(crate) proof fn lemma_read_in(tracked &self, tracked auth: &GhostMapAuth<nat, u8>, contents: Seq<u8>)
        requires
            self.wf(),
            auth.id() == self.id(),
            auth@ == super::bytes::as_map(contents),
        ensures
            forall|f: int| 0 <= f < FIELDS ==> #[trigger] self.value(f) == field_at(contents, f),
    {
        let tracked span = self.span.borrow();
        span.lemma_in(auth, contents);
        let ghost own = span.bytes();
        assert(own == contents.subrange(0, GRAPH_ROOTS as int));
        assert forall|f: int| 0 <= f < FIELDS implies #[trigger] self.value(f) == field_at(contents, f) by {
            assert(field_at(own, f) == self.values@[f]);
            assert forall|k: int| 0 <= k < 8 implies #[trigger] own.subrange(8 + 8 * f, 16 + 8 * f)[k]
                == contents.subrange(8 + 8 * f, 16 + 8 * f)[k] by {
                assert(own[8 + 8 * f + k] == contents[8 + 8 * f + k]);
            }
            assert(own.subrange(8 + 8 * f, 16 + 8 * f) =~= contents.subrange(8 + 8 * f, 16 + 8 * f));
        }
    }

    /// The value of field `f`.
    pub(crate) closed spec fn value(&self, f: int) -> u64 {
        self.values@[f]
    }

    /// The authority of the memory the header lies in.
    pub(crate) closed spec fn id(&self) -> Loc {
        self.span@.id()
    }

    /// Whether every field outside `[from, to)` holds what it holds in `other`, and the header
    /// names the format as `other` does.
    pub(crate) open spec fn same_outside(&self, other: &Header, from: int, to: int) -> bool {
        &&& self.id() == other.id()
        &&& self.named() == other.named()
        &&& forall|f: int| 0 <= f < FIELDS && !(from <= f < to) ==> #[trigger] self.value(f) == other.value(f)
    }

    /// The header differs from `other` in field `f` at most.
    pub(crate) open spec fn same_but(&self, other: &Header, f: int) -> bool {
        self.same_outside(other, f, f + 1)
    }

    /// A token held beside the header lies past the header's quarter of page 0; the header
    /// keeps its fields and name.
    pub(crate) proof fn lemma_past(tracked &mut self, tracked other: &Span)
        requires
            old(self).wf(),
            other.id() == old(self).id(),
            other.bytes().len() > 0,
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).named() == old(self).named(),
            forall|f: int| #[trigger] final(self).value(f) == old(self).value(f),
            other.start() >= GRAPH_ROOTS,
    {
        self.span.borrow_mut().disjoint(other);
    }

    /// A token held beside the header lies past the header's quarter of page 0.
    pub(crate) proof fn apart(tracked &self, tracked other: &mut Span)
        requires
            self.wf(),
            old(other).id() == self.id(),
            old(other).bytes().len() > 0,
        ensures
            final(other).same(*old(other)),
            final(other).start() >= GRAPH_ROOTS,
    {
        other.disjoint(self.span.borrow());
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Header {
    /// Formats page 0: the magic, and every field 0.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<Span>
        requires
            old(bytes).serves(span.id()),
            span.start() == 0,
            span.bytes().len() == GRAPH_ROOTS,
        ensures
            final(bytes).kept(old(bytes)),
            r.wf(),
            r.id() == old(bytes).id(),
            r.named(),
            forall|f: int| 0 <= f < FIELDS ==> #[trigger] r.value(f) == 0,
    ))]
    pub(crate) fn format<M: Memory>(bytes: &mut Bytes<M>) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut span = span;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost blank = span.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut span));
        bytes.write_u64(0, MAGIC);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_u64();
            assert(u64_bytes(MAGIC).len() == 8);
            lemma_written_inside(blank, 0, u64_bytes(MAGIC));
        }
        let mut field = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                field <= FIELDS,
                bytes.kept(old(bytes)),
                span.id() == bytes.id(),
                span.start() == 0,
                span.bytes().len() == GRAPH_ROOTS,
                u64_of(span.bytes().subrange(0, 8)) == MAGIC,
                forall|f: int| 0 <= f < field ==> #[trigger] field_at(span.bytes(), f) == 0,
            decreases FIELDS - field,
        ))]
        while field < FIELDS {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = span.bytes();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut span));
            bytes.write_u64(at(field), 0);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_u64();
                let data = u64_bytes(0);
                assert(data.len() == 8);
                assert(u64_of(data) == 0);
                lemma_written_inside(before, 8 + 8 * field, data);
                lemma_written_outside(before, 8 + 8 * field, data, 0, 8);
                assert(span.at(8 + 8 * field, 8) == data);
                assert forall|f: int| 0 <= f < field + 1 implies #[trigger] field_at(span.bytes(), f) == 0 by {
                    if f < field {
                        assert(field_at(before, f) == 0);
                        lemma_written_outside(before, 8 + 8 * field, data, 8 + 8 * f, 8);
                    } else {
                        assert(span.at(8 + 8 * f, 8) == data);
                        assert(u64_bytes(0).len() == 8);
                    }
                }
            }
            field += 1;
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {span: Tracked(span), values: Ghost(Seq::new(FIELDS as nat, |_f: int| 0u64))}
        Self {
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            span: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            values: erased!(Ghost),
        }
    }

    /// Sets `field` to `value`, in the memory too.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
            old(bytes).serves(old(self).id()),
            field < FIELDS,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(),
            final(self).value(field as int) == value,
            final(self).same_outside(old(self), field as int, field + 1),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the header's token and values are ghost: only the proofs read them"
        )
    )]
    pub(crate) fn set<M: Memory>(&mut self, bytes: &mut Bytes<M>, field: u64, value: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.span@.bytes();
            let ghost was = self.values@;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.span.borrow_mut()));
        bytes.write_u64(at(field), value);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.values@ = self.values@.update(field as int, value);
            lemma_u64();
            let data = u64_bytes(value);
            lemma_written_inside(before, 8 + 8 * field, data);
            lemma_written_outside(before, 8 + 8 * field, data, 0, 8);
            assert forall|f: int| 0 <= f < FIELDS implies #[trigger] field_at(self.span@.bytes(), f) == self.values@[f] by {
                if f != field {
                    assert(field_at(before, f) == was[f]);
                    lemma_written_outside(before, 8 + 8 * field, data, 8 + 8 * f, 8);
                } else {
                    assert(self.span@.at(8 + 8 * f, 8) == data);
                    assert(u64_bytes(value).len() == 8);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Header {
    /// The header of a store being reopened, given what the store saved of it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<Header>
        ensures
            r == saved,
    ))]
    pub(crate) fn reopen() -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked Header { span: Tracked(span), values: Ghost(values) } = saved;
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {span: Tracked(span), values: Ghost(values)}
        Self {
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            span: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            values: erased!(Ghost),
        }
    }

    /// The header of a memory opened with nothing saved: the token of page 0, whose fields are
    /// what it holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<Span>
        requires
            span.start() == 0,
            span.bytes().len() == GRAPH_ROOTS,
        ensures
            r.wf(),
            r.id() == span.id(),
            forall|f: int| 0 <= f < FIELDS ==> #[trigger] r.value(f) == field_at(span.bytes(), f),
            r.named() == (u64_of(span.bytes().subrange(0, 8)) == MAGIC),
    ))]
    pub(crate) fn adopt() -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost values = Seq::new(FIELDS as nat, |f: int| field_at(span.bytes(), f));
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {span: Tracked(span), values: Ghost(values)}
        Self {
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            span: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            values: erased!(Ghost),
        }
    }

    /// The first eight bytes of the header, which name the format ([`MAGIC`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            bytes.serves(self.id()),
        ensures
            self.named() <==> r == MAGIC,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the header's token is ghost: only the proofs read it"
        )
    )]
    pub(crate) fn magic<M: Memory>(&self, bytes: &Bytes<M>) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.span.borrow()));
        let word = bytes.read_u64(0);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.span@.at(0, 8) == self.span@.bytes().subrange(0, 8));
        }
        word
    }

    /// The value of `field`, read from the memory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            bytes.serves(self.id()),
            field < FIELDS,
        ensures
            r == self.value(field as int),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the header's token is ghost: only the proofs read it"
        )
    )]
    pub(crate) fn get<M: Memory>(&self, bytes: &Bytes<M>, field: u64) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.span.borrow()));
        let value = bytes.read_u64(at(field));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.span@.at(8 + 8 * field, 8) == self.span@.bytes().subrange(8 + 8 * field, 16 + 8 * field));
            assert(field_at(self.span@.bytes(), field as int) == self.values@[field as int]);
        }
        value
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_magic_spells_the_format() {
        assert_eq!(MAGIC.to_le_bytes(), *b"LRA\x01\0\0\0\0");
        assert_eq!(NAME.to_le_bytes()[..3], *b"LRA");
        assert_eq!(MAGIC.to_le_bytes()[3], 1);
        assert_eq!(named(MAGIC), Ok(()));
        assert_eq!(
            named(MAGIC + (1 << 24)),
            Err(OpenError::UnsupportedVersion(2))
        );
        assert_eq!(named(0x3154_584E_4152_414C), Err(OpenError::NotAGraph));
    }

    #[test]
    fn this_version_with_bytes_after_it_is_corrupt_not_unsupported() {
        assert_eq!(named(MAGIC | (1 << 32)), Err(OpenError::Corrupt));
        assert_eq!(named(MAGIC | (1 << 63)), Err(OpenError::Corrupt));
    }
}
