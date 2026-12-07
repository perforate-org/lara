//! Allocating many extents of one class at once: all of them, or, after an error, none.

use super::{
    ByteClass, Directory, Extent, Pool, WriteError, allocate, open_chunk, release, settle,
    take_slot,
};
// The allocator's lemmas and specs, for the proofs.
#[cfg(verus_keep_ghost)]
use super::*;
use alloc::vec::Vec;

/// Allocates `count` extents of `class`, batching the chunk-page record updates: all of them, or,
/// after an error, none, the extents taken before it given back.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        valid(view(old(dir))),
        class.spec_id() <= 13,
    ensures
        valid(view(final(dir))),
        match r {
            Ok(out) => out@.len() == count
                && added(allocated(view(old(dir))), allocated(view(final(dir))), out@, class)
                && view(final(dir)).cells == view(old(dir)).cells,
            Err(_) => allocated(view(final(dir))) == allocated(view(old(dir))),
        },
))]
pub(in crate::store::page_store) fn allocate_many<D: Directory>(
    dir: &mut D,
    class: ByteClass,
    pool: Pool,
    count: u32,
) -> Result<Vec<Extent>, WriteError> {
    let mut out = Vec::with_capacity(usize::try_from(count).unwrap_or(0));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost a0 = allocated(view(dir));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_added_none(a0, class);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid(view(dir)),
            class.spec_id() <= 13,
            out@.len() <= count,
            added(a0, allocated(view(dir)), out@, class),
            a0 == allocated(view(old(dir))),
            view(dir).cells == view(old(dir)).cells,
        decreases count - out@.len(),
    ))]
    while below(out.len(), count) {
        // A whole page is its own chunk: taken one at a time.
        let step = if class.is_page() {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(a0));
            take_one(dir, class, pool, &mut out)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(a0));
            fill_chunk(dir, class, pool, count, &mut out)
        };
        if let Err(error) = step {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(a0), Ghost(class));
            unwind(dir, out);
            return Err(error);
        }
    }
    Ok(out)
}

/// Gives back the extents of `out`, last first, which a failed batch took: the directory holds
/// what it did before the batch.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with
        Ghost(a0): Ghost<ISet<Key>>,
        Ghost(class): Ghost<ByteClass>,
    requires
        valid(view(old(dir))),
        added(a0, allocated(view(old(dir))), out@, class),
    ensures
        valid(view(final(dir))),
        allocated(view(final(dir))) == a0,
))]
#[expect(
    clippy::while_let_loop,
    reason = "the proof names the list before each pop, which a `while let` condition leaves unnamed"
)]
fn unwind<D: Directory>(dir: &mut D, mut out: Vec<Extent>) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid(view(dir)),
            added(a0, allocated(view(dir)), out@, class),
        ensures
            allocated(view(dir)) == a0,
        decreases out@.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = out@;
            let ghost b0 = allocated(view(dir));
        }
        match out.pop() {
            Some(extent) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_added_pop(a0, b0, s0, class);
                }
                release(dir, extent);
            }
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_added_empty(a0, b0, s0, class);
                }
                break;
            }
        }
    }
}

/// Takes one extent of `class` into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(a0): Ghost<ISet<Key>>
    requires
        valid(view(old(dir))),
        class.spec_id() <= 13,
        added(a0, allocated(view(old(dir))), old(out)@, class),
    ensures
        valid(view(final(dir))),
        match r {
            Ok(()) => final(out)@.len() == old(out)@.len() + 1
                && added(a0, allocated(view(final(dir))), final(out)@, class),
            Err(_) => view(final(dir)) == view(old(dir)) && final(out)@ == old(out)@,
        },
        view(final(dir)).cells == view(old(dir)).cells,
))]
fn take_one<D: Directory>(
    dir: &mut D,
    class: ByteClass,
    pool: Pool,
    out: &mut Vec<Extent>,
) -> Result<(), WriteError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = allocated(view(dir));
    }
    let extent = allocate(dir, class, pool)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_added_push(a0, before, out@, class, extent);
    }
    out.push(extent);
    Ok(())
}

/// Takes free extents of one partial (or fresh) chunk page into `out` until it holds `count` or
/// the page is full, writing the page's record once.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(a0): Ghost<ISet<Key>>
    requires
        valid(view(old(dir))),
        class.spec_id() < 13,
        old(out)@.len() < count,
        added(a0, allocated(view(old(dir))), old(out)@, class),
    ensures
        valid(view(final(dir))),
        match r {
            Ok(()) => old(out)@.len() < final(out)@.len() <= count
                && added(a0, allocated(view(final(dir))), final(out)@, class),
            Err(_) => view(final(dir)) == view(old(dir)) && final(out)@ == old(out)@,
        },
        view(final(dir)).cells == view(old(dir)).cells,
))]
fn fill_chunk<D: Directory>(
    dir: &mut D,
    class: ByteClass,
    pool: Pool,
    count: u32,
    out: &mut Vec<Extent>,
) -> Result<(), WriteError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost v0 = view(dir);
        let ghost w = choose|w: Lists| holds(v0, w);
        let ghost len0 = out@.len();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_allocated(v0, w);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(w));
    let mut chunk = open_chunk(dir, class, pool)?;
    let page = chunk.page;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost v1 = view(dir);
        let ghost w1 = opened_lists(v0, w, chunk);
        let ghost mut wc = w1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_kept_set(v0, w.slabs, overlay(v1, chunk, class), w1.slabs);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            view(dir) == v1,
            class.spec_id() < 13,
            chunk.page == page,
            checked_out(v1, wc, chunk, class),
            chunk_canon(chunk, class),
            len0 < out@.len() + 1,
            out@.len() <= count,
            added(a0, allocated_with(overlay(v1, chunk, class), wc.slabs), out@, class),
        invariant_except_break
            chunk.used < per(class),
            out@.len() < count,
        ensures
            1 <= chunk.used,
            len0 < out@.len(),
        decreases count - out@.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c1 = chunk;
            let ghost free = (wc.slabs)(page.0);
            let ghost before = allocated_with(overlay(v1, c1, class), wc.slabs);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_checked_slots(v1, wc, c1, class);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(chunk.used), Ghost(free) => Ghost(free2));
        let (index, slots) = take_slot(dir, page, class, chunk.slots);
        chunk.slots = slots;
        chunk.used += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_take(v1, wc, c1, chunk, class, free2, index);
            let wt = Lists { slabs: put(wc.slabs, page.0, free2), ..wc };
            lemma_grew_set(overlay(v1, c1, class), wc.slabs, overlay(v1, chunk, class), wt.slabs, (page.0, class.spec_id(), index));
            lemma_key_at(page, index, class);
            wc = wt;
        }
        let extent = Extent::at(page, index, class);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_added_push(a0, before, out@, class, extent);
        }
        out.push(extent);
        if chunk.used >= class.per_page() || !below(out.len(), count) {
            break;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost c2 = chunk;
        let ghost mut w3 = wc;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        w3 = lemma_settle(v1, wc, c2, class);
        lemma_kept_set(overlay(v1, c2, class), wc.slabs, settled(v1, class, c2), w3.slabs);
    }
    settle(dir, class, &mut chunk);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_allocated(view(dir), w3);
        assert(holds(view(dir), w3));
    }
    Ok(())
}

/// Whether `len` extents are fewer than `count`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (len < count),
))]
fn below(len: usize, count: u32) -> bool {
    match u32::try_from(len) {
        Ok(len) => len < count,
        Err(_) => false,
    }
}
