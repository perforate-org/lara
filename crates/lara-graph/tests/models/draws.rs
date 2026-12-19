//! The choices of a run of random operations, one step at a time: drawn by proptest, where a
//! failing run shrinks to fewer steps and each step's choices toward the first of each, or by the
//! fuzzer (`fuzz/`, which takes this file in as it is), which steers them toward code not yet run.
#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test stops at the first thing it did not expect"
)]

/// Words a step draws its choices from, more than any step makes.
pub(crate) const WORDS: usize = 8;

/// One step's choices.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Draws {
    words: [u64; WORDS],
    next: usize,
}

impl From<[u64; WORDS]> for Draws {
    fn from(words: [u64; WORDS]) -> Self {
        Self { words, next: 0 }
    }
}

impl Draws {
    /// A number below `n`.
    pub(crate) fn below(&mut self, n: usize) -> usize {
        let word = self.words[self.next % WORDS];
        self.next += 1;
        usize::try_from(word % u64::try_from(n).unwrap()).unwrap()
    }

    /// One of `of`.
    pub(crate) fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len())]
    }
}

/// What proptest draws.
#[cfg(test)]
pub(crate) mod strategy {
    use proptest::collection::vec;
    use proptest::prelude::*;
    use proptest::test_runner::{Config, RngSeed};

    use super::{Draws, WORDS};

    /// Runs of up to `steps` steps.
    pub(crate) fn runs(steps: usize) -> impl Strategy<Value = Vec<Draws>> {
        vec(any::<[u64; WORDS]>(), 0..=steps)
            .prop_map(|all| all.into_iter().map(Draws::from).collect())
    }

    /// `cases` runs, the same on every run of the tests, so none is kept to run again. A failing
    /// run shrinks as far as it goes: by default proptest stops after four tries a case.
    pub(crate) fn config(cases: u32) -> Config {
        Config {
            cases,
            rng_seed: RngSeed::Fixed(0x5EED),
            failure_persistence: None,
            max_shrink_iters: 100_000,
            ..Config::default()
        }
    }
}
