//! A block's 512 bits as eight little-endian words: the bitmap of ids present, and the values
//! of a block coded a bit each.

/// Bytes of 512 bits.
pub(crate) const BYTES: usize = 64;

/// 512 bits, bit `i` of word `i / 64` at `i % 64`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Bits([u64; 8]);

impl Bits {
    /// The bits `bytes` hold, little-endian; missing bytes are zeros.
    pub(crate) fn from_bytes(bytes: &[u8]) -> Self {
        let mut words = [0u64; 8];
        for (word, chunk) in words.iter_mut().zip(bytes.chunks(8)) {
            let mut le = [0u8; 8];
            if let Some(dst) = le.get_mut(..chunk.len()) {
                dst.copy_from_slice(chunk);
            }
            *word = u64::from_le_bytes(le);
        }
        Self(words)
    }

    /// The first `len` bytes of the bits, little-endian.
    pub(crate) fn to_bytes(self, len: usize) -> [u8; BYTES] {
        let mut out = [0u8; BYTES];
        for (chunk, word) in out.chunks_exact_mut(8).zip(self.0) {
            chunk.copy_from_slice(&word.to_le_bytes());
        }
        if let Some(rest) = out.get_mut(len..) {
            rest.fill(0);
        }
        out
    }

    /// Bits `first..=last` set.
    pub(crate) fn span(first: u16, last: u16) -> Self {
        let mut bits = Self::default();
        for i in first..=last {
            bits.set(i);
        }
        bits
    }

    fn word(&mut self, i: u16) -> Option<&mut u64> {
        self.0.get_mut(usize::from(i / 64))
    }

    pub(crate) fn get(self, i: u16) -> bool {
        self.0
            .get(usize::from(i / 64))
            .is_some_and(|w| w >> (i % 64) & 1 == 1)
    }

    pub(crate) fn set(&mut self, i: u16) {
        if let Some(w) = self.word(i) {
            *w |= 1 << (i % 64);
        }
    }

    pub(crate) fn unset(&mut self, i: u16) {
        if let Some(w) = self.word(i) {
            *w &= !(1 << (i % 64));
        }
    }

    /// How many bits below `i` are set.
    pub(crate) fn rank(self, i: u16) -> u32 {
        let (word, bit) = (usize::from(i / 64), u32::from(i % 64));
        let before: u32 = self.0.iter().take(word).map(|w| w.count_ones()).sum();
        let mine = self.0.get(word).map_or(0, |w| w & ((1 << bit) - 1));
        before + mine.count_ones()
    }

    /// The set bits, ascending.
    pub(crate) fn ones(self) -> impl Iterator<Item = u16> {
        (0u16..)
            .step_by(64)
            .zip(self.0)
            .flat_map(|(base, mut word)| {
                core::iter::from_fn(move || {
                    let bit = u16::try_from(word.trailing_zeros())
                        .ok()
                        .filter(|&b| b < 64)?;
                    word &= word - 1;
                    Some(base + bit)
                })
            })
    }

    /// The lowest set bit above `i`.
    pub(crate) fn next_after(self, i: u16) -> Option<u16> {
        self.ones().find(|&o| o > i)
    }

    /// The highest set bit below `i`.
    pub(crate) fn last_before(self, i: u16) -> Option<u16> {
        self.ones().take_while(|&o| o < i).last()
    }

    /// Bit `i` inserted as zero: the bits from `i` move up one, the top one falls off.
    pub(crate) fn open(&mut self, i: u16) {
        let (word, bit) = (usize::from(i / 64), i % 64);
        let mut carry = 0;
        for (k, w) in self.0.iter_mut().enumerate().skip(word) {
            let out = *w >> 63;
            *w = if k == word {
                let low = *w & ((1 << bit) - 1);
                low | ((*w & !((1 << bit) - 1)) << 1)
            } else {
                (*w << 1) | carry
            };
            carry = out;
        }
    }

    /// Bit `i` taken out: the bits above it move down one.
    pub(crate) fn close(&mut self, i: u16) {
        let (word, bit) = (usize::from(i / 64), u32::from(i % 64));
        let mut carry = 0;
        for (k, w) in self.0.iter_mut().enumerate().skip(word).rev() {
            let out = *w & 1;
            *w = if k == word {
                let low = *w & ((1u64 << bit) - 1);
                let high = (*w >> 1) & !((1u64 << bit) - 1);
                low | high | carry << 63
            } else {
                (*w >> 1) | carry << 63
            };
            carry = out;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    fn naive(bits: Bits) -> Vec<bool> {
        (0..512).map(|i| bits.get(i)).collect()
    }

    #[test]
    fn opening_and_closing_move_the_bits_above() {
        let mut bits = Bits::default();
        for i in [0u16, 5, 63, 64, 100, 200, 511] {
            bits.set(i);
        }
        for at in [0u16, 3, 63, 64, 65, 300, 511] {
            let before = naive(bits);
            let mut opened = bits;
            opened.open(at);
            let mut want = before.clone();
            want.insert(usize::from(at), false);
            want.truncate(512);
            assert_eq!(naive(opened), want, "open {at}");
            let mut closed = opened;
            closed.close(at);
            let mut back = want;
            back.remove(usize::from(at));
            back.push(false);
            assert_eq!(naive(closed), back, "close {at}");
        }
        assert_eq!(bits.rank(100), 4);
        assert_eq!(
            bits.ones().collect::<Vec<_>>(),
            [0, 5, 63, 64, 100, 200, 511]
        );
        assert_eq!(bits.next_after(100), Some(200));
        assert_eq!(bits.last_before(64), Some(63));
    }
}
