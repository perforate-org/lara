//! The columns as the tokens they name: what a checked open reads back of columns a graph
//! saved, whatever other tokens they held.

use super::{Columns, body_key, halved, index_key, seconds_key, table_key, top_key, values_key};
use crate::node::aside::{whole_units, within};
use crate::store::memory::Memory;
use crate::store::{PAGE, Span, Store, lemma_rebased, rebased};
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::map::GhostSubmap;

verus! {

/// A table page's key names its column and place.
proof fn lemma_table_key(c: int, t: int)
    requires
        0 <= c < 65536,
        0 <= t < 32768,
    ensures
        (table_key(c, t) - 0x400_0000) / 32768 == c,
        (table_key(c, t) - 0x400_0000) % 32768 == t,
{
}

impl Columns {
    /// Whether the columns name the page under key `k`: the root's slot, the root, a directory,
    /// an index, top or table page.
    pub(crate) closed spec fn names_page(&self, k: int) -> bool {
        ||| k == -2
        ||| k == -1 && self.root != 0
        ||| 0 <= k < 256 && self.dir_id(k) != 0
        ||| 256 <= k < 256 + 32 * 65536 && self.index_at((k - 256) / 32, (k - 256) % 32) != 0
        ||| 0x30_0000 <= k < 0x30_0000 + 65536 && self.top_of(k - 0x30_0000) != 0
        ||| 0x400_0000 <= k < 0x400_0000 + 32768 * 65536
            && self.table_of((k - 0x400_0000) / 32768, (k - 0x400_0000) % 32768) != 0
    }

    /// Whether the columns name the head or values under key `k`.
    pub(crate) closed spec fn names_body(&self, k: int) -> bool {
        ||| 0 <= k < 0x100_0000_0000 && self.entry(k / 0x100_0000, k % 0x100_0000) != 0
        ||| 0x100_0000_0000 <= k < 0x200_0000_0000
            && self.entry((k - 0x100_0000_0000) / 0x100_0000, (k - 0x100_0000_0000) % 0x100_0000) != 0
        ||| 0x200_0000_0000 <= k < 0x300_0000_0000
            && self.entry((k - 0x200_0000_0000) / 0x100_0000, (k - 0x200_0000_0000) % 0x100_0000) != 0
            && self.bodies@.contains_key(k) && halved(self.width_of((k - 0x200_0000_0000) / 0x100_0000) as int)
    }

    /// The columns holding only the tokens they name.
    pub(crate) closed spec fn named(&self) -> Self {
        Columns {
            root: self.root,
            copies: self.copies,
            pages: Tracked(self.pages@.restrict(self.pages@.dom().filter(|k: int| self.names_page(k)))),
            bodies: Tracked(self.bodies@.restrict(self.bodies@.dom().filter(|k: int| self.names_body(k)))),
        }
    }

    /// Columns holding only what they name are held as they were, and each token but the root's
    /// slot covers whole units.
    pub(crate) proof fn lemma_named(&self, id: Loc)
        requires
            self.held(id),
        ensures
            self.named().root_of() == self.root_of(),
            self.named().held(id),
            within(self.named().parts().0, self.parts().0),
            within(self.named().parts().1, self.parts().1),
            forall|k: int| #[trigger] self.named().parts().0.contains_key(k) && k != -2
                ==> whole_units(self.named().parts().0[k]),
            forall|k: int| #[trigger] self.named().parts().1.contains_key(k)
                ==> whole_units(self.named().parts().1[k]),
            forall|k: int| #[trigger] self.named().parts().0.contains_key(k)
                ==> self.named().parts().0[k].id() == id,
            forall|k: int| #[trigger] self.named().parts().1.contains_key(k)
                ==> self.named().parts().1[k].id() == id,
    {
        let n = self.named();
        assert(n.pages@.dom() == self.pages@.dom().filter(|k: int| self.names_page(k)));
        assert(n.bodies@.dom() == self.bodies@.dom().filter(|k: int| self.names_body(k)));
        assert(self.pages_ok(id));
        assert(self.root_ok(id));
        if self.root != 0 {
            assert(self.names_page(-1));
        }
        assert forall|d: int| #[trigger] n.dir_id(d) == self.dir_id(d) by {
            if self.root != 0 {
                assert(n.root_bytes() == self.root_bytes());
            }
        }
        assert(n.declared_to() == self.declared_to()) by {
            if self.root != 0 {
                assert(n.root_bytes() == self.root_bytes());
            }
        }
        assert forall|c: int, k: int| 0 <= c < 65536 implies #[trigger] n.cell(c, k) == self.cell(c, k) by {
            let d = c / 256;
            if self.dir_id(d) != 0 {
                assert(self.dir_ok(id, d));
                assert(self.names_page(d));
            }
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] n.index_at(c, i) == self.index_at(c, i) by {
            assert(n.cell(c, 1) == self.cell(c, 1));
            assert(n.cell(c, 2) == self.cell(c, 2));
            if i != 0 && self.top_of(c) != 0 {
                assert(self.index_ok(id, c));
                let k = top_key(c);
                assert(k - 0x30_0000 == c);
                assert(self.names_page(k));
            }
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] n.table_of(c, t) == self.table_of(c, t) by {
            let i = t / 1024;
            assert(n.index_at(c, i) == self.index_at(c, i));
            if self.index_at(c, i) != 0 {
                assert(self.index_page_ok(id, c, i));
                let k = index_key(c, i);
                assert((k - 256) / 32 == c && (k - 256) % 32 == i);
                assert(self.names_page(k));
            }
        }
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] n.entry(c, b) == self.entry(c, b) by {
            let t = b / 512;
            assert(n.table_of(c, t) == self.table_of(c, t));
            if self.table_of(c, t) != 0 {
                assert(self.table_ok(id, c, t));
                lemma_table_key(c, t);
                assert(self.names_page(table_key(c, t)));
            }
        }
        assert(n.slot_ok(id)) by {
            assert(self.slot_ok(id));
            assert(self.names_page(-2));
        }
        assert(n.root_ok(id));
        assert forall|d: int| 0 <= d < 256 implies #[trigger] n.dir_ok(id, d) by {
            assert(self.dir_ok(id, d));
            if self.dir_id(d) != 0 {
                assert(self.names_page(d));
            }
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] n.index_ok(id, c) by {
            assert(self.index_ok(id, c));
            assert(n.cell(c, 0) == self.cell(c, 0));
            assert(n.cell(c, 1) == self.cell(c, 1));
            assert(n.cell(c, 2) == self.cell(c, 2));
            if self.top_of(c) != 0 {
                let k = top_key(c);
                assert(k - 0x30_0000 == c);
                assert(self.names_page(k));
            }
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] n.index_page_ok(id, c, i) by {
            assert(self.index_page_ok(id, c, i));
            assert(n.index_at(c, i) == self.index_at(c, i));
            if self.index_at(c, i) != 0 {
                let k = index_key(c, i);
                assert((k - 256) / 32 == c && (k - 256) % 32 == i);
                assert(self.names_page(k));
            }
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] n.table_ok(id, c, t) by {
            assert(self.table_ok(id, c, t));
            assert(n.table_of(c, t) == self.table_of(c, t));
            if self.table_of(c, t) != 0 {
                let k = table_key(c, t);
                assert((k - 0x400_0000) / 32768 == c && (k - 0x400_0000) % 32768 == t);
                assert(self.names_page(k));
            }
        }
        assert(n.pages_ok(id));
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] n.body_ok(id, c, b) by {
            assert(self.body_ok(id, c, b));
            assert(n.entry(c, b) == self.entry(c, b));
            assert(n.cell(c, 0) == self.cell(c, 0));
            if self.entry(c, b) != 0 {
                let k = body_key(c, b);
                assert(k / 0x100_0000 == c && k % 0x100_0000 == b);
                assert(self.names_body(k));
                let v = values_key(c, b);
                assert((v - 0x100_0000_0000) / 0x100_0000 == c && (v - 0x100_0000_0000) % 0x100_0000 == b);
                assert(self.names_body(v));
                let s = seconds_key(c, b);
                assert((s - 0x200_0000_0000) / 0x100_0000 == c && (s - 0x200_0000_0000) % 0x100_0000 == b);
                if halved(self.width_of(c) as int) {
                    assert(self.second_ok(id, c, b, self.width_of(c) as int));
                    assert(self.names_body(s));
                    assert(n.second_entry(c, b) == self.second_entry(c, b));
                }
                assert(n.body(c, b) == self.body(c, b));
                assert(n.vals_entry(c, b) == self.vals_entry(c, b));
                assert(n.vals(c, b) == self.vals(c, b));
            }
        }
        assert(n.top_ok()) by {
            assert(self.top_ok());
            assert forall|c: int| n.declared_to() <= c < 65536 implies #[trigger] n.width_of(c) == 0 by {
                assert(n.cell(c, 0) == self.cell(c, 0));
                assert(self.width_of(c) == 0);
            }
        }
        assert forall|k: int| #[trigger] n.pages@.contains_key(k) && k != -2
            implies whole_units(n.pages@[k]) && n.pages@[k].id() == id by {
            assert(self.names_page(k));
            if k == -1 {
            } else if 0 <= k < 256 {
                assert(self.dir_ok(id, k));
            } else if 256 <= k < 256 + 32 * 65536 {
                let (c, i) = ((k - 256) / 32, (k - 256) % 32);
                assert(index_key(c, i) == k);
                assert(self.index_page_ok(id, c, i));
            } else if 0x30_0000 <= k < 0x30_0000 + 65536 {
                let c = k - 0x30_0000;
                assert(top_key(c) == k);
                assert(self.index_ok(id, c));
            } else {
                let (c, t) = ((k - 0x400_0000) / 32768, (k - 0x400_0000) % 32768);
                assert(table_key(c, t) == k);
                assert(self.table_ok(id, c, t));
            }
            assert((n.pages@[k].start() as int) % (PAGE as int) == 0 ==> n.pages@[k].start() % 16 == 0);
        }
        assert forall|k: int| #[trigger] n.bodies@.contains_key(k) implies whole_units(n.bodies@[k]) && n.bodies@[k].id() == id by {
            assert(self.names_body(k));
            if k < 0x100_0000_0000 {
                let (c, b) = (k / 0x100_0000, k % 0x100_0000);
                assert(body_key(c, b) == k);
                assert(self.body_ok(id, c, b));
            } else if k < 0x200_0000_0000 {
                let (c, b) = ((k - 0x100_0000_0000) / 0x100_0000, (k - 0x100_0000_0000) % 0x100_0000);
                assert(values_key(c, b) == k);
                assert(self.body_ok(id, c, b));
            } else {
                let (c, b) = ((k - 0x200_0000_0000) / 0x100_0000, (k - 0x200_0000_0000) % 0x100_0000);
                assert(seconds_key(c, b) == k);
                assert(self.body_ok(id, c, b));
            }
        }
    }
}

impl Columns {
    /// The columns with each token but the root's slot's as of the authority of `map`, holding
    /// what `map` holds over its range, and `slot` for the slot's: as a memory opened again
    /// holds them.
    pub(crate) closed spec fn rebased_to(&self, map: GhostSubmap<nat, u8>, slot: Span) -> Self {
        Columns {
            root: self.root,
            copies: self.copies,
            pages: Tracked(self.pages@.map_values(|t: Span| rebased(t, map)).insert(-2, slot)),
            bodies: Tracked(self.bodies@.map_values(|t: Span| rebased(t, map))),
        }
    }

    /// Columns moved where `map` holds what each token did, and `slot` what the slot's did, are
    /// held as they were, of `map`'s authority.
    pub(crate) proof fn lemma_rebased_to(&self, id: Loc, map: GhostSubmap<nat, u8>, slot: Span)
        requires
            self.held(id),
            slot.id() == map.id(),
            slot.start() == self.parts().0[-2].start(),
            slot.bytes() == self.parts().0[-2].bytes(),
            forall|k: int| #[trigger] self.parts().0.contains_key(k) && k != -2
                ==> rebased(self.parts().0[k], map).bytes() == self.parts().0[k].bytes(),
            forall|k: int| #[trigger] self.parts().1.contains_key(k)
                ==> rebased(self.parts().1[k], map).bytes() == self.parts().1[k].bytes(),
        ensures
            self.rebased_to(map, slot).root_of() == self.root_of(),
            self.rebased_to(map, slot).held(map.id()),
            self.rebased_to(map, slot).parts().0.dom() == self.parts().0.dom(),
            self.rebased_to(map, slot).parts().1.dom() == self.parts().1.dom(),
            forall|k: int| #[trigger] self.rebased_to(map, slot).parts().0.contains_key(k) ==> {
                &&& self.rebased_to(map, slot).parts().0[k].id() == map.id()
                &&& self.rebased_to(map, slot).parts().0[k].start() == self.parts().0[k].start()
                &&& self.rebased_to(map, slot).parts().0[k].bytes() == self.parts().0[k].bytes()
            },
            forall|k: int| #[trigger] self.rebased_to(map, slot).parts().1.contains_key(k) ==> {
                &&& self.rebased_to(map, slot).parts().1[k].id() == map.id()
                &&& self.rebased_to(map, slot).parts().1[k].start() == self.parts().1[k].start()
                &&& self.rebased_to(map, slot).parts().1[k].bytes() == self.parts().1[k].bytes()
            },
    {
        let n = self.rebased_to(map, slot);
        let nid = map.id();
        assert(self.slot_ok(id));
        assert(n.pages@.dom() =~= self.pages@.dom());
        assert(n.bodies@.dom() =~= self.bodies@.dom());
        assert forall|k: int| #[trigger] n.pages@.contains_key(k) implies {
            &&& n.pages@[k].id() == nid
            &&& n.pages@[k].start() == self.pages@[k].start()
            &&& n.pages@[k].bytes() == self.pages@[k].bytes()
        } by {
            if k != -2 {
                assert(self.parts().0.contains_key(k));
                assert(n.pages@[k] == rebased(self.pages@[k], map));
                lemma_rebased(self.pages@[k], map);
            }
        }
        assert forall|k: int| #[trigger] n.bodies@.contains_key(k) implies {
            &&& n.bodies@[k].id() == nid
            &&& n.bodies@[k].start() == self.bodies@[k].start()
            &&& n.bodies@[k].bytes() == self.bodies@[k].bytes()
        } by {
            assert(self.parts().1.contains_key(k));
            assert(n.bodies@[k] == rebased(self.bodies@[k], map));
            lemma_rebased(self.bodies@[k], map);
        }
        assert(self.pages_ok(id));
        assert(self.root_ok(id));
        assert forall|d: int| #[trigger] n.dir_id(d) == self.dir_id(d) by {
            if self.root != 0 {
                assert(n.root_bytes() == self.root_bytes());
            }
        }
        assert(n.declared_to() == self.declared_to()) by {
            if self.root != 0 {
                assert(n.root_bytes() == self.root_bytes());
            }
        }
        assert forall|c: int, k: int| 0 <= c < 65536 implies #[trigger] n.cell(c, k) == self.cell(c, k) by {
            let d = c / 256;
            if self.dir_id(d) != 0 {
                assert(self.dir_ok(id, d));
            }
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] n.index_at(c, i) == self.index_at(c, i) by {
            assert(n.cell(c, 1) == self.cell(c, 1));
            assert(n.cell(c, 2) == self.cell(c, 2));
            if i != 0 && self.top_of(c) != 0 {
                assert(self.index_ok(id, c));
                let k = top_key(c);
                assert(k - 0x30_0000 == c);
            }
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] n.table_of(c, t) == self.table_of(c, t) by {
            let i = t / 1024;
            assert(n.index_at(c, i) == self.index_at(c, i));
            if self.index_at(c, i) != 0 {
                assert(self.index_page_ok(id, c, i));
                let k = index_key(c, i);
                assert((k - 256) / 32 == c && (k - 256) % 32 == i);
            }
        }
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] n.entry(c, b) == self.entry(c, b) by {
            let t = b / 512;
            assert(n.table_of(c, t) == self.table_of(c, t));
            if self.table_of(c, t) != 0 {
                assert(self.table_ok(id, c, t));
                let k = table_key(c, t);
                assert((k - 0x400_0000) / 32768 == c && (k - 0x400_0000) % 32768 == t);
            }
        }
        assert(n.slot_ok(nid)) by {
            assert(self.slot_ok(id));
        }
        assert(n.root_ok(nid));
        assert forall|d: int| 0 <= d < 256 implies #[trigger] n.dir_ok(nid, d) by {
            assert(self.dir_ok(id, d));
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] n.index_ok(nid, c) by {
            assert(self.index_ok(id, c));
            assert(n.cell(c, 0) == self.cell(c, 0));
            assert(n.cell(c, 1) == self.cell(c, 1));
            assert(n.cell(c, 2) == self.cell(c, 2));
            if self.top_of(c) != 0 {
                let k = top_key(c);
                assert(k - 0x30_0000 == c);
            }
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] n.index_page_ok(nid, c, i) by {
            assert(self.index_page_ok(id, c, i));
            assert(n.index_at(c, i) == self.index_at(c, i));
            if self.index_at(c, i) != 0 {
                let k = index_key(c, i);
                assert((k - 256) / 32 == c && (k - 256) % 32 == i);
            }
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] n.table_ok(nid, c, t) by {
            assert(self.table_ok(id, c, t));
            assert(n.table_of(c, t) == self.table_of(c, t));
            if self.table_of(c, t) != 0 {
                let k = table_key(c, t);
                assert((k - 0x400_0000) / 32768 == c && (k - 0x400_0000) % 32768 == t);
            }
        }
        assert(n.pages_ok(nid));
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] n.body_ok(nid, c, b) by {
            assert(self.body_ok(id, c, b));
            assert(n.entry(c, b) == self.entry(c, b));
            assert(n.cell(c, 0) == self.cell(c, 0));
            if self.entry(c, b) != 0 {
                let k = body_key(c, b);
                assert(k / 0x100_0000 == c && k % 0x100_0000 == b);
                let v = values_key(c, b);
                assert((v - 0x100_0000_0000) / 0x100_0000 == c && (v - 0x100_0000_0000) % 0x100_0000 == b);
                let s = seconds_key(c, b);
                assert(n.body(c, b) == self.body(c, b));
                if halved(self.width_of(c) as int) {
                    assert(self.second_ok(id, c, b, self.width_of(c) as int));
                    assert(n.bodies@.contains_key(s));
                    assert(n.second_entry(c, b) == self.second_entry(c, b));
                }
                assert(n.vals_entry(c, b) == self.vals_entry(c, b));
                assert(n.vals(c, b) == self.vals(c, b));
            }
        }
        assert(n.top_ok()) by {
            assert(self.top_ok());
            assert forall|c: int| n.declared_to() <= c < 65536 implies #[trigger] n.width_of(c) == 0 by {
                assert(n.cell(c, 0) == self.cell(c, 0));
                assert(self.width_of(c) == 0);
            }
        }
    }
}

} // verus!
