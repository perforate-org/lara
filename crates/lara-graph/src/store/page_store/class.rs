//! Byte classes and the slot bitmaps of the chunk pages they are carved from.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::PAGE_BYTES;

/// An allocation size from 16 bytes to a whole page, stored as its id: 16, the powers of two from
/// 32 to 4096 and three quarters of each from 64 to 1024, ascending. Between 32 and 1024 a class
/// is at most 1.5 times the one below it, so an extent wastes at most a third of itself. Above, a
/// 1536-byte class would fit two to a page like 2048 and save nothing.
///
/// The 16-byte class holds one-entry label bucket lists and the runs of three or four slots that
/// small buckets grow into first. Its 256 extents a page outnumber a directory record's 128-bit
/// bitmap, so its pages are slabs instead (see [`Slots`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct ByteClass(u8);

/// Bytes of each class, by id; ids past a page's read as a page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const CLASS_BYTES: [u16; 16] = [
    16, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 2048, 4096, 4096, 4096,
];
/// Extents of each class a page holds, by id.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const CLASS_PER_PAGE: [u16; 14] = [256, 128, 85, 64, 42, 32, 21, 16, 10, 8, 5, 4, 2, 1];
/// Bytes of the link a freed slab extent holds: the next free extent's index.
pub(super) const SLAB_LINK_BYTES: usize = 2;
/// A slab link to no extent.
const NO_SLAB_LINK: u16 = u16::MAX;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ByteClass {
    pub(crate) const PAGE_ID: u8 = 13;
    /// Chunk classes, i.e. classes below a page.
    pub(super) const CHUNK_CLASSES: u64 = 13;
}

// Outside what Verus checks, which reads a constant's value from its body; each is a class, as
// [`ByteClass`]'s invariant has it, checked below as it compiles.
impl ByteClass {
    pub(crate) const PAGE: Self = Self(Self::PAGE_ID);
    /// The smallest class: 16 bytes.
    pub(crate) const SMALLEST: Self = Self(0);
    /// 32 bytes: bucket headers and migration records.
    pub(crate) const B32: Self = Self(1);
    /// 2048 bytes, half a page: young index directories.
    pub(crate) const HALF_PAGE: Self = Self(12);
}

// The smallest class's id, 0, is one trivially.
const _: () = assert!(
    ByteClass::PAGE.0 <= ByteClass::PAGE_ID
        && ByteClass::B32.0 <= ByteClass::PAGE_ID
        && ByteClass::HALF_PAGE.0 <= ByteClass::PAGE_ID
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ByteClass {
    /// A whole page's class, as [`Self::PAGE`] is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_id() == 13,
    ))]
    pub(crate) const fn page() -> Self {
        Self(Self::PAGE_ID)
    }

    /// The smallest class holding `bytes`; `None` past a page. Trusted to make a class no larger
    /// than a page that holds `bytes`, checked by Kani (`classes_for_bytes_are_classes`).
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is None <==> bytes > 4096,
            r matches Some(c) ==> c.spec_bytes() >= bytes,
    ))]
    pub(crate) fn for_bytes(bytes: u32) -> Option<Self> {
        if bytes > PAGE_BYTES {
            return None;
        }
        if bytes <= 16 {
            return Some(Self::SMALLEST);
        }
        if bytes <= 32 {
            return Some(Self::B32);
        }
        // `bytes` lies in (2^(k-1), 2^k] with 6 <= k <= 12.
        let k = u8::try_from(bytes.next_power_of_two().trailing_zeros()).ok()?;
        let id = if k <= 10 {
            let power = 2 * (k - 5) + 1;
            if bytes <= 3 << (k - 2) {
                power - 1
            } else {
                power
            }
        } else {
            k + 1
        };
        Some(Self(id))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(c) ==> c.spec_id() == id,
            r is None ==> id > 13,
    ))]
    pub(crate) fn from_id(id: u8) -> Option<Self> {
        if id <= Self::PAGE_ID {
            Some(Self(id))
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_id(),
    ))]
    pub(crate) const fn id(self) -> u8 {
        self.0
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ByteClass {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == bytes(self),
    ))]
    pub(crate) fn bytes(self) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let x = self.0;
            assert(x & 15 < 16) by (bit_vector);
        }
        // Masked to the table's length, so the lookup needs no bounds check.
        u32::from(
            CLASS_BYTES
                .get(usize::from(self.0 & 15))
                .copied()
                .unwrap_or(4096),
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self.spec_id() == 13),
    ))]
    pub(crate) const fn is_page(self) -> bool {
        self.0 == Self::PAGE_ID
    }

    /// Extents of this class per chunk page, the in-page bitmap's included.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == per(self),
    ))]
    pub(super) fn per_page(self) -> u16 {
        CLASS_PER_PAGE
            .get(usize::from(self.0))
            .copied()
            .unwrap_or(1)
    }

    /// Whether the class's pages are slabs rather than bitmaps.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self.spec_id() == 0),
    ))]
    pub(super) const fn is_slab(self) -> bool {
        self.0 == 0
    }

    /// Position of this chunk class among the partial-list heads.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_id(),
    ))]
    pub(super) fn lane(self) -> u64 {
        u64::from(self.0)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// What a freed slab extent's link bytes decode to ([`read_slab_link`] defines it).
pub(in crate::store::page_store) uninterp spec fn slab_of(bytes: Seq<u8>) -> Option<u16>;

impl ByteClass {
    /// The class's id.
    pub(crate) closed spec fn spec_id(self) -> u8 {
        self.0
    }

    /// Bytes of the class, as [`ByteClass::bytes`] reads them.
    pub(crate) open spec fn spec_bytes(self) -> u32 {
        bytes(self)
    }

    /// A class is a chunk class or a page. Its id is private to this module, where verified code
    /// makes classes only so, as do the trusted makers: [`ByteClass::for_bytes`] (checked by Kani),
    /// [`CODES`] and the constants (checked as they compile).
    #[verifier::type_invariant]
    pub(crate) open spec fn within_a_page(self) -> bool {
        self.spec_id() <= 13
    }
}

/// A class is its id.
pub(crate) broadcast proof fn lemma_same_class(a: ByteClass, b: ByteClass)
    ensures
        #[trigger] a.spec_id() == #[trigger] b.spec_id() ==> a == b,
{
}

/// A whole page's class.
pub(crate) closed spec fn page_spec() -> ByteClass {
    ByteClass(13)
}

/// A whole page's class is id 13, of 4096 bytes.
pub(crate) proof fn lemma_page_spec()
    ensures
        page_spec().spec_id() == 13,
        bytes(page_spec()) == 4096,
{
    assert(13u8 & 15 == 13) by (bit_vector);
}

/// Bytes of class `c`, as [`ByteClass::bytes`] reads them.
pub(crate) open spec fn bytes(c: ByteClass) -> u32 {
    CLASS_BYTES[(c.spec_id() & 15) as int] as u32
}

/// Extents of class `c` a page holds, as [`ByteClass::per_page`] reads them.
pub(crate) open spec fn per(c: ByteClass) -> u16 {
    if c.spec_id() < 14 { CLASS_PER_PAGE[c.spec_id() as int] } else { 1 }
}

/// A chunk class's extents fit their page, at least two of them, and none past 256.
pub(super) proof fn lemma_class(c: ByteClass)
    requires
        c.spec_id() < 13,
    ensures
        c.spec_id() & 15 == c.spec_id(),
        2 <= per(c) <= 256,
        c.spec_id() != 0 ==> per(c) <= 128,
        16 <= bytes(c),
        per(c) * bytes(c) <= 4096,
{
    let x = c.0;
    assert(x & 15 == x) by (bit_vector)
        requires
            x < 13,
    ;
    assert(per(c) == CLASS_PER_PAGE[x as int] && bytes(c) == CLASS_BYTES[x as int]);
    if x == 0 {
    } else if x == 1 {
    } else if x == 2 {
    } else if x == 3 {
    } else if x == 4 {
    } else if x == 5 {
    } else if x == 6 {
    } else if x == 7 {
    } else if x == 8 {
    } else if x == 9 {
    } else if x == 10 {
    } else if x == 11 {
    } else {
        assert(x == 12);
    }
}

/// Every class's bytes are at least 16.
pub(super) proof fn lemma_bytes(c: ByteClass)
    ensures
        16 <= bytes(c) <= 4096,
{
    let x = c.0;
    assert(x & 15 < 16) by (bit_vector);
    assert(CLASS_BYTES[0] == 16 && CLASS_BYTES[1] == 32 && CLASS_BYTES[2] == 48);
    assert(CLASS_BYTES[3] == 64 && CLASS_BYTES[4] == 96 && CLASS_BYTES[5] == 128);
    assert(CLASS_BYTES[6] == 192 && CLASS_BYTES[7] == 256 && CLASS_BYTES[8] == 384);
    assert(CLASS_BYTES[9] == 512 && CLASS_BYTES[10] == 768 && CLASS_BYTES[11] == 1024);
    assert(CLASS_BYTES[12] == 2048 && CLASS_BYTES[13] == 4096 && CLASS_BYTES[14] == 4096);
    assert(CLASS_BYTES[15] == 4096);
}

} // verus!

/// What an extent's 4-bit class code stands for, so that decoding one is a single table load.
#[derive(Clone, Copy)]
pub(super) struct Code {
    pub(super) class: ByteClass,
    /// The index bits above the extent's 7: 128 for the 16-byte class's code 1.
    pub(super) high: u16,
    /// The class's last index.
    pub(super) last: u16,
    pub(super) bytes: u16,
}

/// Codes 0 and 1 are the 16-byte class's, 2 to 14 the other ids' plus one, 15 a page's (no
/// extent's: it clamps). A test checks the table against [`CLASS_BYTES`] and [`CLASS_PER_PAGE`].
pub(super) const CODES: [Code; 16] = [
    code(0, 0, 255, 16),
    code(0, 128, 255, 16),
    code(1, 0, 127, 32),
    code(2, 0, 84, 48),
    code(3, 0, 63, 64),
    code(4, 0, 41, 96),
    code(5, 0, 31, 128),
    code(6, 0, 20, 192),
    code(7, 0, 15, 256),
    code(8, 0, 9, 384),
    code(9, 0, 7, 512),
    code(10, 0, 4, 768),
    code(11, 0, 3, 1024),
    code(12, 0, 1, 2048),
    code(13, 0, 0, 4096),
    code(13, 0, 0, 4096),
];

// Every code names a class, as [`ByteClass`]'s invariant has it.
#[expect(
    clippy::indexing_slicing,
    reason = "evaluated as it compiles, below the table's length"
)]
const _: () = {
    let mut code = 0;
    while code < CODES.len() {
        assert!(CODES[code].class.0 <= ByteClass::PAGE_ID);
        code += 1;
    }
};

const fn code_of_page() -> Code {
    code(ByteClass::PAGE_ID, 0, 0, 4096)
}

const fn code(id: u8, high: u16, last: u16, bytes: u16) -> Code {
    Code {
        class: ByteClass(id),
        high,
        last,
        bytes,
    }
}

impl Code {
    /// The code in the low four bits of `bits`.
    pub(super) fn of(bits: u64) -> Self {
        let code = usize::try_from(bits & 15).unwrap_or(15);
        CODES.get(code).copied().unwrap_or(code_of_page())
    }
}

/// Which extents of a chunk page are free, as its directory record's 16 slot bytes hold them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Slots {
    /// A bit per extent, set while it is allocated: classes of at most 128 extents a page.
    Bitmap(u128),
    /// The 16-byte class's 256 extents: those from `bump` on were never handed out, and freed ones
    /// form a list through their first [`SLAB_LINK_BYTES`] bytes from `head`. Allocating takes
    /// `bump` without reading anything, or pops the list with one two-byte read; freeing writes
    /// one link into the freed extent.
    Slab { head: Option<u16>, bump: u16 },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slots {
    /// A fresh page's: nothing allocated.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (if class.spec_id() == 0 { Slots::Slab { head: None, bump: 0 } } else { Slots::Bitmap(0) }),
    ))]
    pub(super) const fn fresh(class: ByteClass) -> Self {
        if class.is_slab() {
            Self::Slab {
                head: None,
                bump: 0,
            }
        } else {
            Self::Bitmap(0)
        }
    }
}

impl Slots {
    /// Slots of `class` from a record's slot bytes.
    pub(super) fn decode(class: ByteClass, raw: u128) -> Self {
        if !class.is_slab() {
            return Self::Bitmap(raw);
        }
        let head = u16::try_from(raw & 0xFFFF).unwrap_or(NO_SLAB_LINK);
        // At most 256 were handed out.
        let bump = u16::try_from((raw >> 16) & 0x1FF).unwrap_or(0).min(256);
        Self::Slab {
            head: decode_slab_link(head),
            bump,
        }
    }

    pub(super) fn encode(self) -> u128 {
        match self {
            Self::Bitmap(bits) => bits,
            Self::Slab { head, bump } => {
                u128::from(encode_slab_link(head)) | (u128::from(bump) << 16)
            }
        }
    }
}

pub(super) const fn encode_slab_link(link: Option<u16>) -> u16 {
    match link {
        Some(index) => index,
        None => NO_SLAB_LINK,
    }
}

pub(super) fn decode_slab_link(raw: u16) -> Option<u16> {
    (raw != NO_SLAB_LINK).then_some(raw)
}

/// The link a freed slab extent's first bytes hold. Trusted, checked by Kani
/// (`slab_links_round_trip`).
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == slab_of(bytes@),
        r != Some(0xFFFFu16),
))]
pub(super) fn read_slab_link(bytes: [u8; SLAB_LINK_BYTES]) -> Option<u16> {
    decode_slab_link(u16::from_le_bytes(bytes))
}

/// The bytes a freed slab extent holds to link to `link`. Trusted, checked by Kani
/// (`slab_links_round_trip`).
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        link != Some(0xFFFFu16),
    ensures
        slab_of(r@) == link,
))]
pub(super) fn slab_link_bytes(link: Option<u16>) -> [u8; SLAB_LINK_BYTES] {
    encode_slab_link(link).to_le_bytes()
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// Any link but the sentinel reads back as written, and no bytes read as the sentinel.
    #[kani::proof]
    fn slab_links_round_trip() {
        let index: u16 = kani::any();
        kani::assume(index != NO_SLAB_LINK);
        let link = kani::any::<bool>().then_some(index);
        assert_eq!(read_slab_link(slab_link_bytes(link)), link);
        assert_ne!(read_slab_link(kani::any()), Some(NO_SLAB_LINK));
    }

    /// Whatever the size up to a page, the class for it is a chunk class or a page that holds
    /// it; past a page there is none.
    #[kani::proof]
    fn classes_for_bytes_are_classes() {
        let bytes = kani::any();
        match ByteClass::for_bytes(bytes) {
            Some(class) => {
                assert!(class.0 <= ByteClass::PAGE_ID);
                assert!(class.bytes() >= bytes);
                assert!(bytes <= PAGE_BYTES);
            }
            None => assert!(bytes > PAGE_BYTES),
        }
    }
}
