//! A hub from outside the library: its directory through every place it takes, and its leaves as
//! their edges turn over. Built without the library's test configuration, so the sizes are the
//! real ones.
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

extern crate alloc;

mod rooms;
mod turnover;

/// A small deterministic generator (xorshift).
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}
