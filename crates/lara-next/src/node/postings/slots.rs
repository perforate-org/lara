//! Pages of the postings held aside: a fresh one, zeroed, and one `u32` or `u64` slot of one
//! written, the others kept.

#[cfg(verus_keep_ghost)]
use super::{u32_in, u64_in};
use crate::store::{PageId, Store, le};
#[cfg(verus_keep_ghost)]
use crate::node::listed::aside_written;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, lemma_u64, lemma_zeros, u32_bytes, u64_bytes};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, Span, lemma_written_inside, lemma_written_outside, written};
use alloc::vec;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// `after` is `before` but for bytes held aside and the room left: the same owned bytes and
/// records.
pub(crate) open spec fn aside_kept<M>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.area() == before.area()
    &&& after.owned() == before.owned()
    &&& after.nodes() == before.nodes()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
}

/// Whether every byte of `bytes` is zero.
pub(crate) open spec fn zeroed(bytes: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < bytes.len() ==> #[trigger] bytes[i] == 0
}

/// Every slot of zeroed bytes reads zero.
pub(crate) proof fn lemma_zeroed(bytes: Seq<u8>)
    requires
        zeroed(bytes),
    ensures
        forall|i: int| 0 <= i && 4 * i + 4 <= bytes.len() ==> #[trigger] u32_in(bytes, i) == 0,
        forall|i: int| 0 <= i && 8 * i + 8 <= bytes.len() ==> #[trigger] u64_in(bytes, i) == 0,
{
    assert forall|i: int| 0 <= i && 4 * i + 4 <= bytes.len() implies #[trigger] u32_in(bytes, i) == 0 by {
        lemma_zeros(bytes.subrange(4 * i, 4 * i + 4));
    }
    assert forall|i: int| 0 <= i && 8 * i + 8 <= bytes.len() implies #[trigger] u64_in(bytes, i) == 0 by {
        lemma_zeros(bytes.subrange(8 * i, 8 * i + 8));
    }
}

} // verus!

/// A page taken aside and zeroed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with -> page: Tracked<Span>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
    ensures
        aside_kept(final(store), old(store)),
        final(store).spare() + 1 == old(store).spare(),
        r.id() != 0,
        page@.id() == old(store).id(),
        page@.start() == r.id() * PAGE,
        page@.bytes().len() == PAGE,
        zeroed(page@.bytes()),
))]
pub(crate) fn fresh_page<M: Memory>(store: &mut Store<M>) -> PageId {
    #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
    let page = store.take_page();
    let zeros = vec![0; 4096];
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let tracked mut span = span;
        let ghost was = span.bytes();
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut span));
    store.write_aside(page.offset(), &zeros);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(span.bytes() =~= zeros@);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Tracked(span));
    page
}

/// Writes `value` at `u32` slot `k` of the page at `at`, whose token is `span`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        old(span).bytes().len() == PAGE,
        at < 0x10_0000_0000_0000,
        k < 1024,
    ensures
        aside_written(final(store), old(store)),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == PAGE,
        forall|j: int| 0 <= j < 1024 ==> #[trigger] u32_in(final(span).bytes(), j)
            == if j == k { value } else { u32_in(old(span).bytes(), j) },
))]
pub(crate) fn put_u32<M: Memory>(store: &mut Store<M>, at: u64, k: u64, value: u32) {
    let four = le::u32_to(value);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = span.bytes();
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + 4 * k, &four);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32();
        assert(four@ == u32_bytes(value));
        let now = span.bytes();
        assert(now == written(was, 4 * k as int, four@));
        assert forall|j: int| 0 <= j < 1024 implies #[trigger] u32_in(now, j)
            == if j == k { value } else { u32_in(was, j) } by {
            if j == k {
                lemma_written_inside(was, 4 * k as int, four@);
            } else {
                lemma_written_outside(was, 4 * k as int, four@, 4 * j, 4);
            }
        }
    }
}

/// Writes `value` at `u64` slot `k` of the page at `at`, whose token is `span`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        old(span).bytes().len() == PAGE,
        at < 0x10_0000_0000_0000,
        k < 512,
    ensures
        aside_written(final(store), old(store)),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == PAGE,
        forall|j: int| 0 <= j < 512 ==> #[trigger] u64_in(final(span).bytes(), j)
            == if j == k { value } else { u64_in(old(span).bytes(), j) },
))]
pub(crate) fn put_u64<M: Memory>(store: &mut Store<M>, at: u64, k: u64, value: u64) {
    let eight = le::u64_to(value);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = span.bytes();
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + 8 * k, &eight);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u64();
        assert(eight@ == u64_bytes(value));
        let now = span.bytes();
        assert(now == written(was, 8 * k as int, eight@));
        assert forall|j: int| 0 <= j < 512 implies #[trigger] u64_in(now, j)
            == if j == k { value } else { u64_in(was, j) } by {
            if j == k {
                lemma_written_inside(was, 8 * k as int, eight@);
            } else {
                lemma_written_outside(was, 8 * k as int, eight@, 8 * j, 8);
            }
        }
    }
}
