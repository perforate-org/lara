//! Where an exact key map places a key's entry: the keys it maps before the key, in key order.
//!
//! An exact map's bits are its list's keys, a label below 32 and a direction each, and the list
//! is sorted by key: by label, then by direction (outgoing, incoming, undirected). So the entry of
//! a key is preceded by every mapped key of a lower label, then its label's mapped keys of a lower
//! direction. [`map_rank`] counts them with three masked population counts; Verus proves, for
//! every map and key, that the count is the number of mapped keys before the key in key order
//! (`mapped_before`, which walks the keys one at a time).
//!
//! Trusted: `u32::count_ones` counts the set bits (`ones_in`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Bit `i` of `w` is set.
pub(crate) open spec fn has_bit(w: u32, i: u32) -> bool {
    (w >> i) & 1 == 1
}

/// `1` when bit `i` of `w` is set, else `0`.
pub(crate) open spec fn bit_count(w: u32, i: u32) -> nat {
    if i < 32 && has_bit(w, i) { 1 } else { 0 }
}

/// The set bits of `w` below bit `n`.
pub(crate) open spec fn ones(w: u32, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        ones(w, (n - 1) as nat) + bit_count(w, (n - 1) as u32)
    }
}

/// The map's word for direction `d`: outgoing, incoming, undirected.
pub(crate) open spec fn word(words: [u32; 3], d: int) -> u32 {
    if d == 0 { words[0] } else if d == 1 { words[1] } else { words[2] }
}

/// The keys `words` maps among the first `k` keys in key order, the key of label `l` and
/// direction `d` being the `3l + d`-th.
pub(crate) open spec fn mapped_before(words: [u32; 3], k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0
    } else {
        let key = (k - 1) as nat;
        mapped_before(words, key) + bit_count(word(words, (key % 3) as int), (key / 3) as u32)
    }
}

proof fn lemma_ones_bound(w: u32, n: nat)
    ensures
        ones(w, n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_ones_bound(w, (n - 1) as nat);
    }
}

/// Masking `w` below bit `l` keeps its bits below `l` and clears the rest.
proof fn lemma_masked_bit(w: u32, l: u32, i: u32)
    requires
        l < 32,
        i < 32,
    ensures
        has_bit(w & (((1u32 << l) - 1) as u32), i) == (i < l && has_bit(w, i)),
{
    assert(has_bit(w & (((1u32 << l) - 1) as u32), i) == (i < l && has_bit(w, i))) by (bit_vector)
        requires
            l < 32,
            i < 32,
    ;
}

/// The set bits of `w` masked below bit `l` are its set bits below `l`.
proof fn lemma_masked_ones(w: u32, l: u32, n: nat)
    requires
        l < 32,
        n <= 32,
    ensures
        ones(w & (((1u32 << l) - 1) as u32), n) == ones(w, if n < l { n } else { l as nat }),
    decreases n,
{
    if n > 0 {
        lemma_masked_ones(w, l, (n - 1) as nat);
        lemma_masked_bit(w, l, (n - 1) as u32);
    }
}

/// The keys mapped before label `l` and direction `d`: the mapped keys of every lower label,
/// then those of `l` in a lower direction.
proof fn lemma_mapped_before(words: [u32; 3], l: nat, d: nat)
    requires
        d < 3,
    ensures
        mapped_before(words, 3 * l + d) == ones(words[0], l) + ones(words[1], l) + ones(
            words[2],
            l,
        ) + (if d >= 1 { bit_count(words[0], l as u32) } else { 0 }) + (if d >= 2 {
            bit_count(words[1], l as u32)
        } else {
            0
        }),
    decreases l, d,
{
    if d > 0 {
        lemma_mapped_before(words, l, (d - 1) as nat);
        let k = (3 * l + d - 1) as nat;
        assert(k % 3 == d - 1 && k / 3 == l) by (nonlinear_arith)
            requires
                k == 3 * l + d - 1,
                1 <= d < 3,
        ;
    } else if l > 0 {
        let p = (l - 1) as nat;
        lemma_mapped_before(words, p, 2);
        let k = (3 * p + 2) as nat;
        assert(k % 3 == 2 && k / 3 == p) by (nonlinear_arith)
            requires
                k == 3 * p + 2,
        ;
        assert(3 * l + d == k + 1) by (nonlinear_arith)
            requires
                l == p + 1,
                d == 0,
                k == 3 * p + 2,
        ;
    }
}

} // verus!

/// The set bits of `w`. Trusted: `count_ones` as `ones` counts.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == ones(w, 32),
))]
#[inline]
const fn ones_in(w: u32) -> u32 {
    w.count_ones()
}

/// `1` when `w` has bit `l` set.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        l < 32,
    ensures
        r == bit_count(w, l),
))]
#[expect(
    clippy::bool_to_int_with_if,
    reason = "Verus has no specification of `u32::from(bool)`"
)]
#[inline]
fn has(w: u32, l: u32) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((w & (1u32 << l) != 0) == has_bit(w, l)) by (bit_vector)
            requires
                l < 32,
        ;
    }
    if w & (1u32 << l) != 0 { 1 } else { 0 }
}

/// The index of the entry of the key of label `label` (below 32) and direction `direction` in the
/// list an exact map `[out, inc, und]` maps: the mapped keys before it in key order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        label < 32,
        direction < 3,
    ensures
        r == mapped_before([out, inc, und], 3 * label as nat + direction as nat),
))]
#[inline]
pub(crate) fn map_rank(out: u32, inc: u32, und: u32, label: u32, direction: usize) -> u32 {
    let bit = 1u32 << label;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bit >= 1) by (bit_vector)
            requires
                label < 32,
                bit == 1u32 << label,
        ;
        let words = [out, inc, und];
        lemma_mapped_before(words, label as nat, direction as nat);
        assert(words[0] == out && words[1] == inc && words[2] == und);
        lemma_masked_ones(out, label, 32);
        lemma_masked_ones(inc, label, 32);
        lemma_masked_ones(und, label, 32);
        lemma_ones_bound(out, label as nat);
        lemma_ones_bound(inc, label as nat);
        lemma_ones_bound(und, label as nat);
    }
    let below = bit - 1;
    let before = match direction {
        0 => 0,
        1 => has(out, label),
        _ => has(out, label) + has(inc, label),
    };
    ones_in(out & below) + ones_in(inc & below) + ones_in(und & below) + before
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The rank of every key in maps of up to four labels, against a plain count of the keys
    /// before it in key order.
    #[test]
    fn ranks_count_the_keys_before() {
        for code in 0..(1u32 << 12) {
            let mut words = [0u32; 3];
            for (k, word) in (0..12).map(|k| (k, k % 3)) {
                if code >> k & 1 == 1
                    && let Some(w) = words.get_mut(word)
                {
                    *w |= 1 << (k / 3);
                }
            }
            let [out, inc, und] = words;
            for label in 0..4u32 {
                for direction in 0..3usize {
                    let key = 3 * label + u32::try_from(direction).unwrap_or(0);
                    let want = (0..key).filter(|&k| code >> k & 1 == 1).count();
                    assert_eq!(
                        usize::try_from(map_rank(out, inc, und, label, direction)).ok(),
                        Some(want),
                        "{words:?} label {label} direction {direction}"
                    );
                }
            }
        }
    }
}
