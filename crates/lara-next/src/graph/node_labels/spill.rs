//! A node's labels kept aside when they do not fit its record: rising `u16`s, least
//! significant byte first, in an extent the graph holds aside, which the record's word names.
//!
//! ```text
//! bit 0        kind: 1, the labels are elsewhere
//! bits 1..=4   the extent's class
//! bits 5..=15  how many labels, at most MOST_SPILLED
//! bits 16..    the extent's offset over 16
//! ```

#[cfg(verus_keep_ghost)]
use super::inline::is_inline;
use crate::node::label::NodeLabel;
#[cfg(verus_keep_ghost)]
use crate::node::label::label_numbers;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u16, u16_bytes, u16_of};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The most labels kept aside.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::graph) const MOST_SPILLED: usize = 2047;

#[cfg(verus_keep_ghost)]
verus! {

/// The class of the extent a spilled word names.
pub(in crate::graph) open spec fn class_of(word: u64) -> int {
    ((word / 2) % 16) as int
}

/// How many labels a spilled word's extent holds.
pub(in crate::graph) open spec fn spilled_count(word: u64) -> nat {
    ((word / 32) % 2048) as nat
}

/// The offset of the extent a spilled word names.
pub(in crate::graph) open spec fn spilled_at(word: u64) -> int {
    (word / 65536) as int * 16
}

/// The `count` labels at the front of `bytes`.
pub(in crate::graph) open spec fn listed(bytes: Seq<u8>, count: nat) -> Seq<u16> {
    Seq::new(count, |i: int| u16_of(bytes.subrange(2 * i, 2 * i + 2)))
}

/// The word naming an extent of class `class` at `at` that holds `count` labels.
pub(in crate::graph) open spec fn spilled_word(class: int, count: nat, at: int) -> int {
    1 + 2 * class + 32 * count + 65536 * (at / 16)
}

/// A spilled word reads back the class, count and offset it was made of.
proof fn lemma_spilled_word(class: int, count: nat, at: int)
    requires
        0 <= class < 16,
        count < 2048,
        0 <= at,
        at % 16 == 0,
        spilled_word(class, count, at) <= u64::MAX,
    ensures
        ({
            let word = spilled_word(class, count, at) as u64;
            &&& word % 2 == 1
            &&& class_of(word) == class
            &&& spilled_count(word) == count
            &&& spilled_at(word) == at
        }),
{
    let word = spilled_word(class, count, at);
    let rest = class + 16 * count + 32768 * (at / 16);
    lemma_fundamental_div_mod_converse(word, 2, rest, 1);
    let more = count + 2048 * (at / 16);
    lemma_fundamental_div_mod_converse(rest, 16, more, class);
    lemma_fundamental_div_mod_converse(word, 32, more, 1 + 2 * class);
    lemma_fundamental_div_mod_converse(more, 2048, at / 16, count as int);
    lemma_fundamental_div_mod_converse(word, 65536, at / 16, 1 + 2 * class + 32 * count);
}

} // verus!

/// The word naming an extent of class `class` at `at` that holds `count` labels, if `at` is
/// below 16 TiB.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        class < 16,
        count < 2048,
        at % 16 == 0,
    ensures
        r matches Some(word) ==> word % 2 == 1 && class_of(word) == class && spilled_count(word) == count
            && spilled_at(word) == at && word < 0x100_0000_0000_0000,
))]
pub(super) fn word(class: u64, count: u64, at: u64) -> Option<u64> {
    if at >= 0x1000_0000_0000 {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(at / 16 < 0x100_0000_0000) by (nonlinear_arith)
            requires at < 0x1000_0000_0000u64;
        assert(65536 * (at / 16) < 0x100_0000_0000_0000) by (nonlinear_arith)
            requires at / 16 < 0x100_0000_0000;
    }
    let word = 1 + 2 * class + 32 * count + 65536 * (at / 16);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_spilled_word(class as int, count as nat, at as int);
    }
    Some(word)
}

/// The class, count and offset `word` names, if it is spilled.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is None <==> is_inline(word),
        r matches Some(f) ==> f.0 as int == class_of(word) && f.1 as nat == spilled_count(word)
            && f.2 as int == spilled_at(word) && f.1 < 2048 && f.2 < 0x10_0000_0000_0000,
))]
#[expect(
    clippy::inline_always,
    reason = "a call returning the three fields costs more than the shifts; measured"
)]
#[inline(always)]
pub(super) fn fields(word: u64) -> Option<(u64, u64, u64)> {
    if word & 1 == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((word & 1 == 0) ==> (word % 2 == 0)) by (bit_vector);
        }
        return None;
    }
    let class = (word >> 1) & 15;
    let count = (word >> 5) & 2047;
    let high = word >> 16;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((word & 1 != 0) ==> (word % 2 == 1)) by (bit_vector);
        assert(class == (word / 2) % 16) by (bit_vector)
            requires class == (word >> 1) & 15;
        assert(count == (word / 32) % 2048) by (bit_vector)
            requires count == (word >> 5) & 2047;
        assert(high == word / 65536) by (bit_vector)
            requires high == word >> 16;
        assert(high < 0x1_0000_0000_0000) by (bit_vector)
            requires high == word >> 16;
    }
    Some((class, count, high * 16))
}

/// `ls`'s numbers as bytes, two each, pushed onto `out`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(out)@.len() == old(out)@.len() + 2 * ls@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        listed(final(out)@.skip(old(out)@.len() as int), ls@.len()) == label_numbers(ls@),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
pub(super) fn encode(ls: &[NodeLabel], out: &mut Vec<u8>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = out@;
        lemma_u16();
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ls@.len(),
            out@.len() == start.len() + 2 * i,
            out@.subrange(0, start.len() as int) == start,
            forall|j: int| 0 <= j < i ==> #[trigger] u16_of(out@.subrange(start.len() + 2 * j, start.len() + 2 * j + 2))
                == ls@[j].number(),
        decreases ls@.len() - i,
    ))]
    while i < ls.len() {
        let id = ls[i].id();
        let mut two = [0; 2];
        le::put_u16(&mut two, 0, id);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = out@;
            lemma_u16();
            assert(u16_bytes(id).len() == 2);
            assert(two@ =~= u16_bytes(id));
        }
        out.push(two[0]);
        out.push(two[1]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(out@.subrange(start.len() + 2 * i, start.len() + 2 * i + 2) =~= u16_bytes(id));
            assert(u16_of(out@.subrange(start.len() + 2 * i, start.len() + 2 * i + 2)) == ls@[i as int].number());
            assert forall|j: int| 0 <= j < i implies #[trigger] u16_of(out@.subrange(start.len() + 2 * j, start.len() + 2 * j + 2))
                == ls@[j].number() by {
                assert(out@.subrange(start.len() + 2 * j, start.len() + 2 * j + 2)
                    =~= was.subrange(start.len() + 2 * j, start.len() + 2 * j + 2));
            }
            assert(out@.subrange(0, start.len() as int) =~= start);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let rest = out@.skip(start.len() as int);
        assert forall|j: int| 0 <= j < ls@.len() implies #[trigger] listed(rest, ls@.len())[j] == label_numbers(ls@)[j] by {
            assert(rest.subrange(2 * j, 2 * j + 2) =~= out@.subrange(start.len() + 2 * j, start.len() + 2 * j + 2));
        }
        assert(listed(rest, ls@.len()) =~= label_numbers(ls@));
    }
}

/// The `count` labels at the front of `bytes`, pushed onto `out`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        2 * count <= bytes@.len(),
    ensures
        label_numbers(final(out)@) == label_numbers(old(out)@) + listed(bytes@, count as nat),
))]
pub(super) fn decode(bytes: &[u8], count: usize, out: &mut Vec<NodeLabel>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = label_numbers(out@);
    }
    if count > bytes.len() / 2 {
        return;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= count,
            bytes@.len() <= usize::MAX,
            2 * count <= bytes@.len(),
            label_numbers(out@) == start + listed(bytes@, count as nat).subrange(0, i as int),
        decreases count - i,
    ))]
    while i < count {
        let label = NodeLabel::new(le::u16_at(bytes, 2 * i));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = out@;
        }
        out.push(label);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(label_numbers(out@) =~= label_numbers(was).push(label.number()));
            assert(label_numbers(out@) =~= start + listed(bytes@, count as nat).subrange(0, i + 1));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(listed(bytes@, count as nat).subrange(0, count as int) =~= listed(bytes@, count as nat));
    }
}
