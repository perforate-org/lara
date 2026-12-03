//! The response to inconsistent persistent metadata.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Stored metadata is inconsistent. Not recoverable: stop rather than corrupt further. On the
/// IC the trap rolls the whole message back.
#[cold]
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(requires false))]
pub(crate) fn corrupt(what: &str) -> ! {
    panic!("graph storage is corrupt: {what}")
}

/// Memory reserved before a multi-part update ran out: the reservation undercounted. A bug, not
/// a storage fault; the trap keeps the update from landing half-done.
#[cold]
pub(crate) fn reservation_exceeded() -> ! {
    panic!("an update needed more memory than it reserved")
}
