//! Numbers that look random and are the same in every run.

/// Xorshift.
pub(crate) struct Rng(u64);

impl Rng {
    /// A generator from `seed`, which is not 0.
    pub(crate) fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub(crate) fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// A number below `n`.
    pub(crate) fn below(&mut self, n: usize) -> usize {
        usize::try_from((self.next() >> 16) % n as u64).unwrap_or(0)
    }

    /// Whether one time in `n` came up.
    pub(crate) fn once_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    pub(crate) fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }

    /// A number from 1 to `most`, each power of two up to it as likely as the next.
    pub(crate) fn sized(&mut self, most: u32) -> u32 {
        let top = 1_u32 << self.below(most.ilog2() as usize + 1);
        top + u32::try_from(self.below((most - top).min(top - 1) as usize + 1)).unwrap_or(0)
    }
}
