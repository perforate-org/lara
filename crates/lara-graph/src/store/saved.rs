//! What a store saved is there to read again, for the proofs: [`Saved::lemma_stored`] shows
//! that the memory a store gave back holds what [`Store::open_checked`] needs to open it.

#[cfg(verus_keep_ghost)]
use super::bytes::as_map;
#[cfg(verus_keep_ghost)]
use super::claims::Claims;
#[cfg(verus_keep_ghost)]
use super::header::{FIELDS, Header, MAGIC, field, field_at};
#[cfg(verus_keep_ghost)]
use super::le::u64_of;
#[cfg(verus_keep_ghost)]
use super::span::agrees;
#[cfg(verus_keep_ghost)]
use super::{PAGE, PartsModel, Saved, fresh, nodes, pages, parts_left, reads, slabs, stored};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

impl Saved {
    /// What the store saved of its parts: the free list, the slabs' model and the node table's
    /// model.
    pub(crate) closed spec fn model(self) -> PartsModel {
        (self.pages.free_list(), self.slabs.model(), self.nodes.model())
    }

    /// The memory a store gave back holding `bytes` holds what it saved: [`Store::open_checked`]
    /// opens it with this model.
    pub(crate) proof fn lemma_stored(tracked self, bytes: Seq<u8>)
        requires
            self.holds(bytes),
        ensures
            stored(bytes, self.model()),
    {
        let ghost model = self.model();
        let ghost hd = self.header;
        let ghost len = bytes.len();
        let tracked Saved { auth, header, pages, slabs, nodes, .. } = self;
        let tracked mut into = auth.empty();
        header.gather(&mut into);
        let ghost g1 = into@;
        pages.gather(&hd, len, &mut into);
        let ghost g2 = into@;
        slabs.gather(&hd, &mut into);
        let ghost g3 = into@;
        assert(g1.dom().contains(0));
        assert(g2.dom().contains(0));
        assert(g3.dom().contains(0));
        nodes.gather(&hd, &mut into);
        let ghost g4 = into@;
        into.agree(&auth);
        assert forall|a: nat| #[trigger] g4.dom().contains(a) implies a < len && bytes[a as int] == g4[a] by {
            assert(as_map(bytes).dom().contains(a));
        }
        assert(agrees(g4, bytes));
        assert forall|a: nat| #[trigger] g3.dom().contains(a) implies a < len && bytes[a as int] == g3[a] by {
            assert(g4.dom().contains(a));
        }
        assert(agrees(g3, bytes));
        assert forall|a: nat| #[trigger] g2.dom().contains(a) implies a < len && bytes[a as int] == g2[a] by {
            assert(g3.dom().contains(a));
        }
        assert(agrees(g2, bytes));
        assert forall|a: nat| #[trigger] g1.dom().contains(a) implies a < len && bytes[a as int] == g1[a] by {
            assert(g2.dom().contains(a));
        }
        assert(agrees(g1, bytes));
        assert(hd.named());
        let minted = hd.value(field::MINTED as int) as nat;
        assert forall|u: int| 0 <= u && #[trigger] slabs::unit(model.1, u) implies !pages::unit(model.0, minted, u) by {
            assert(g3.dom().contains((16 * u) as nat));
            assert(16 * u < len);
            assert(u < len / 16) by (nonlinear_arith) requires 16 * u < len, len % 4096 == 0;
        }
        assert forall|u: int| 0 <= u && #[trigger] nodes::unit(model.2, u)
            implies !pages::unit(model.0, minted, u) && !slabs::unit(model.1, u) by {
            assert(g4.dom().contains((16 * u) as nat));
            assert(16 * u < len);
            assert(u < len / 16) by (nonlinear_arith) requires 16 * u < len, len % 4096 == 0;
            if pages::unit(model.0, minted, u) {
                assert(g2.dom().contains((16 * u) as nat));
            }
        }
        assert forall|h: Header, claims: Claims| reads(&h, bytes) && fresh(claims, len)
            implies #[trigger] parts_left(model, &h, bytes, claims) by {
            assert forall|f: int| 0 <= f < FIELDS implies #[trigger] hd.value(f) == h.value(f) by {
                assert(hd.value(f) == field_at(bytes, f));
            }
            assert(h.value(field::MINTED as int) == hd.value(field::MINTED as int));
            assert(h.value(field::FREE_COUNT as int) == hd.value(field::FREE_COUNT as int));
            assert(h.value(field::FREE_HEAD as int) == hd.value(field::FREE_HEAD as int));
            assert(pages::lies(model.0, minted, bytes));
            assert forall|u: int| 0 <= u < claims.len() / 16 && model.0.contains((u / 256) as u32)
                implies !#[trigger] claims.taken(u) by {
                let i = choose|i: int| 0 <= i < model.0.len() && model.0[i] == (u / 256) as u32;
                assert(0 < model.0[i]);
            }
            assert forall|u: int| minted * 256 <= u < claims.len() / 16 implies !#[trigger] claims.taken(u) by {}
            assert(pages::left(&h, bytes, claims, model.0));
            slabs::lemma_same_fields(model.1, &hd, &h, bytes, claims);
            nodes::lemma_same_fields(model.2, &hd, &h, bytes);
            nodes::lemma_left_fresh(model.2, &h, bytes, claims);
        }
    }
}

} // verus!
