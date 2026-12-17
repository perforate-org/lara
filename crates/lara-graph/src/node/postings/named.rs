//! The postings as the tokens they name: what a checked open reads back of postings a graph
//! saved, whatever other tokens they held.

use super::{CELLS, DIRECT, INDEX, Postings, count_of, index_key, list_key, table_key};
use crate::node::aside::{whole_units, within};
use crate::node::postings::check::held_below;
use crate::store::memory::Memory;
use crate::store::{PAGE, Span, Store, lemma_rebased, rebased};
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::map::GhostSubmap;

verus! {

/// A table page's key names its label and place.
proof fn lemma_table_key(l: int, t: int)
    requires
        0 <= l < 65536,
        0 <= t < 256,
    ensures
        (table_key(l, t) - 1024) / 256 == l,
        (table_key(l, t) - 1024) % 256 == t,
{
}

impl Postings {
    /// Whether the postings name the page under key `k`: the root's slot, the root, a directory,
    /// a table or an index page.
    pub(crate) closed spec fn names_page(&self, k: int) -> bool {
        ||| k == -2
        ||| k == -1 && self.root != 0
        ||| 0 <= k < 1024 && self.dir_id(k) != 0
        ||| 1024 <= k < 1024 + 256 * 65536 && self.table_id((k - 1024) / 256, (k - 1024) % 256) != 0
        ||| 1024 + 256 * 65536 <= k < 1024 + 256 * 65536 + 65536 && self.cell(k - (1024 + 256 * 65536), INDEX as int) != 0
    }

    /// Whether the postings name the list under key `k`.
    pub(crate) closed spec fn names_list(&self, k: int) -> bool {
        &&& 0 <= k < 65536 * 131072
        &&& count_of(self.entry(k / 131072, k % 131072)) != 0
    }

    /// The postings holding only the tokens they name.
    pub(crate) closed spec fn named(&self) -> Self {
        Postings {
            root: self.root,
            pages: Tracked(self.pages@.restrict(self.pages@.dom().filter(|k: int| self.names_page(k)))),
            lists: Tracked(self.lists@.restrict(self.lists@.dom().filter(|k: int| self.names_list(k)))),
        }
    }

    /// Postings holding only what they name say what they did, held as they were, and each token
    /// but the root's slot covers whole units.
    pub(crate) proof fn lemma_named<M: Memory>(&self, store: &Store<M>)
        requires
            self.wf(store),
        ensures
            self.named().root_of() == self.root_of(),
            self.named().wf(store),
            within(self.named().parts().0, self.parts().0),
            within(self.named().parts().1, self.parts().1),
            forall|l: int| 0 <= l < 65536 ==> #[trigger] self.named().spec_count(l) == self.spec_count(l),
            forall|l: int, b: int| 0 <= l < 65536 && 0 <= b <= 0x1_0000_0000
                ==> #[trigger] held_below(&self.named(), l, b) == held_below(self, l, b),
            forall|k: int| #[trigger] self.named().parts().0.contains_key(k) && k != -2
                ==> whole_units(self.named().parts().0[k]),
            forall|k: int| #[trigger] self.named().parts().1.contains_key(k)
                ==> whole_units(self.named().parts().1[k]),
            self.named().pages_ok(store.id()),
            forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072
                ==> #[trigger] self.named().list_ok(store.id(), l, c),
            forall|k: int| #[trigger] self.named().parts().0.contains_key(k)
                ==> self.named().parts().0[k].id() == store.id(),
            forall|k: int| #[trigger] self.named().parts().1.contains_key(k)
                ==> self.named().parts().1[k].id() == store.id(),
    {
        let n = self.named();
        let id = store.id();
        assert(n.pages@.dom() == self.pages@.dom().filter(|k: int| self.names_page(k)));
        assert(n.lists@.dom() == self.lists@.dom().filter(|k: int| self.names_list(k)));
        assert(self.root_ok(id));
        if self.root != 0 {
            assert(self.names_page(-1));
            assert(n.pages@.contains_key(-1));
        }
        assert forall|d: int| #[trigger] n.dir_id(d) == self.dir_id(d) by {
            if self.root != 0 {
                assert(n.root_bytes() == self.root_bytes());
            }
        }
        assert forall|l: int, k: int| 0 <= l < 65536 implies #[trigger] n.cell(l, k) == self.cell(l, k) by {
            let d = l / CELLS as int;
            if self.dir_id(d) != 0 {
                assert(self.dir_ok(id, d));
                assert(self.names_page(d));
            }
        }
        assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 implies #[trigger] n.table_id(l, t) == self.table_id(l, t) by {
            assert(n.cell(l, INDEX as int) == self.cell(l, INDEX as int));
            if t < DIRECT {
                assert(n.cell(l, 1 + t) == self.cell(l, 1 + t));
            } else if self.cell(l, INDEX as int) != 0 {
                assert(self.index_ok(id, l));
                let k = index_key(l);
                assert(k - (1024 + 256 * 65536) == l);
                assert(self.names_page(k));
            }
        }
        assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 implies #[trigger] n.entry(l, c) == self.entry(l, c) by {
            let t = c / 512;
            assert(n.table_id(l, t) == self.table_id(l, t));
            if self.table_id(l, t) != 0 {
                assert(self.table_ok(id, l, t));
                lemma_table_key(l, t);
                assert(self.names_page(table_key(l, t)));
            }
        }
        assert forall|l: int, m: int| 0 <= l < 65536 && 0 <= m < 0x1_0000_0000 implies #[trigger] n.has(l, m) == self.has(l, m) by {
            let c = m / 32768;
            assert(n.entry(l, c) == self.entry(l, c));
            if count_of(self.entry(l, c)) != 0 {
                assert(self.list_ok(id, l, c));
                let k = list_key(l, c);
                assert(k / 131072 == l && k % 131072 == c);
                assert(self.names_list(k));
            }
        }
        assert forall|l: int, b: int| 0 <= l < 65536 && 0 <= b <= 0x1_0000_0000
            implies #[trigger] held_below(&n, l, b) == held_below(self, l, b) by {
            assert(held_below(&n, l, b) =~= held_below(self, l, b));
        }
        assert forall|l: int| 0 <= l < 65536 implies #[trigger] n.spec_count(l) == self.spec_count(l) by {
            assert(n.cell(l, 0) == self.cell(l, 0));
        }
        assert(n.slot_ok(id)) by {
            assert(self.slot_ok(id));
            assert(self.names_page(-2));
        }
        assert(n.root_ok(id));
        assert forall|d: int| 0 <= d < 1024 implies #[trigger] n.dir_ok(id, d) by {
            assert(self.dir_ok(id, d));
            if self.dir_id(d) != 0 {
                assert(self.names_page(d));
            }
        }
        assert forall|l: int| 0 <= l < 65536 implies #[trigger] n.index_ok(id, l) by {
            assert(self.index_ok(id, l));
            assert(n.cell(l, INDEX as int) == self.cell(l, INDEX as int));
            if self.cell(l, INDEX as int) != 0 {
                let k = index_key(l);
                assert(k - (1024 + 256 * 65536) == l);
                assert(self.names_page(k));
            }
        }
        assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 implies #[trigger] n.table_ok(id, l, t) by {
            assert(self.table_ok(id, l, t));
            assert(n.table_id(l, t) == self.table_id(l, t));
            if self.table_id(l, t) != 0 {
                let k = table_key(l, t);
                assert((k - 1024) / 256 == l && (k - 1024) % 256 == t);
                assert(self.names_page(k));
            }
        }
        assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 implies #[trigger] n.list_ok(id, l, c) by {
            assert(self.list_ok(id, l, c));
            assert(n.entry(l, c) == self.entry(l, c));
            if count_of(self.entry(l, c)) != 0 {
                let k = list_key(l, c);
                assert(k / 131072 == l && k % 131072 == c);
                assert(self.names_list(k));
            }
        }
        assert(n.pages_ok(id));
        assert(n.slot_ok(id));
        assert forall|k: int| #[trigger] n.pages@.contains_key(k) && k != -2
            implies whole_units(n.pages@[k]) && n.pages@[k].id() == id by {
            assert(self.names_page(k));
            if k == -1 {
            } else if 0 <= k < 1024 {
                assert(self.dir_ok(id, k));
            } else if 1024 <= k < 1024 + 256 * 65536 {
                let (l, t) = ((k - 1024) / 256, (k - 1024) % 256);
                assert(table_key(l, t) == k);
                assert(self.table_ok(id, l, t));
            } else {
                let l = k - (1024 + 256 * 65536);
                assert(index_key(l) == k);
                assert(self.index_ok(id, l));
            }
            assert((n.pages@[k].start() as int) % (PAGE as int) == 0 ==> n.pages@[k].start() % 16 == 0);
        }
        assert forall|k: int| #[trigger] n.lists@.contains_key(k) implies whole_units(n.lists@[k]) && n.lists@[k].id() == id by {
            assert(self.names_list(k));
            let (l, c) = (k / 131072, k % 131072);
            assert(list_key(l, c) == k);
            assert(self.list_ok(id, l, c));
        }
    }
}

impl Postings {
    /// The postings with each token but the root's slot's as of the authority of `map`, holding
    /// what `map` holds over its range, and `slot` for the slot's: as a memory opened again
    /// holds them.
    pub(crate) closed spec fn rebased_to(&self, map: GhostSubmap<nat, u8>, slot: Span) -> Self {
        Postings {
            root: self.root,
            pages: Tracked(self.pages@.map_values(|t: Span| rebased(t, map)).insert(-2, slot)),
            lists: Tracked(self.lists@.map_values(|t: Span| rebased(t, map))),
        }
    }

    /// Postings moved where `map` holds what each token did, and `slot` what the slot's did, say
    /// what they did and are held as they were, of `map`'s authority.
    pub(crate) proof fn lemma_rebased_to(&self, id: Loc, map: GhostSubmap<nat, u8>, slot: Span)
        requires
            self.pages_ok(id),
            forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 ==> #[trigger] self.list_ok(id, l, c),
            slot.id() == map.id(),
            slot.start() == self.parts().0[-2].start(),
            slot.bytes() == self.parts().0[-2].bytes(),
            forall|k: int| #[trigger] self.parts().0.contains_key(k) && k != -2
                ==> rebased(self.parts().0[k], map).bytes() == self.parts().0[k].bytes(),
            forall|k: int| #[trigger] self.parts().1.contains_key(k)
                ==> rebased(self.parts().1[k], map).bytes() == self.parts().1[k].bytes(),
        ensures
            self.rebased_to(map, slot).root_of() == self.root_of(),
            self.rebased_to(map, slot).pages_ok(map.id()),
            forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072
                ==> #[trigger] self.rebased_to(map, slot).list_ok(map.id(), l, c),
            forall|l: int| 0 <= l < 65536 ==> #[trigger] self.rebased_to(map, slot).spec_count(l) == self.spec_count(l),
            forall|l: int, b: int| 0 <= l < 65536 && 0 <= b <= 0x1_0000_0000
                ==> #[trigger] held_below(&self.rebased_to(map, slot), l, b) == held_below(self, l, b),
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
        assert(n.lists@.dom() =~= self.lists@.dom());
        assert forall|k: int| #[trigger] n.pages@.contains_key(k) implies {
            &&& n.pages@[k].id() == nid
            &&& n.pages@[k].start() == self.pages@[k].start()
            &&& n.pages@[k].bytes() == self.pages@[k].bytes()
        } by {
            if k != -2 {
                lemma_rebased(self.pages@[k], map);
            }
        }
        assert forall|k: int| #[trigger] n.lists@.contains_key(k) implies {
            &&& n.lists@[k].id() == nid
            &&& n.lists@[k].start() == self.lists@[k].start()
            &&& n.lists@[k].bytes() == self.lists@[k].bytes()
        } by {
            assert(self.parts().1.contains_key(k));
            assert(n.lists@[k] == rebased(self.lists@[k], map));
            lemma_rebased(self.lists@[k], map);
        }
        assert(self.root_ok(id));
        assert forall|d: int| #[trigger] n.dir_id(d) == self.dir_id(d) by {
            if self.root != 0 {
                assert(n.root_bytes() == self.root_bytes());
            }
        }
        assert forall|l: int, k: int| 0 <= l < 65536 implies #[trigger] n.cell(l, k) == self.cell(l, k) by {
            let d = l / CELLS as int;
            if self.dir_id(d) != 0 {
                assert(self.dir_ok(id, d));
            }
        }
        assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 implies #[trigger] n.table_id(l, t) == self.table_id(l, t) by {
            assert(n.cell(l, INDEX as int) == self.cell(l, INDEX as int));
            if t < DIRECT {
                assert(n.cell(l, 1 + t) == self.cell(l, 1 + t));
            } else if self.cell(l, INDEX as int) != 0 {
                assert(self.index_ok(id, l));
            }
        }
        assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 implies #[trigger] n.entry(l, c) == self.entry(l, c) by {
            let t = c / 512;
            assert(n.table_id(l, t) == self.table_id(l, t));
            if self.table_id(l, t) != 0 {
                assert(self.table_ok(id, l, t));
            }
        }
        assert forall|l: int, m: int| 0 <= l < 65536 && 0 <= m < 0x1_0000_0000 implies #[trigger] n.has(l, m) == self.has(l, m) by {
            let c = m / 32768;
            assert(n.entry(l, c) == self.entry(l, c));
            if count_of(self.entry(l, c)) != 0 {
                assert(self.list_ok(id, l, c));
            }
        }
        assert forall|l: int, b: int| 0 <= l < 65536 && 0 <= b <= 0x1_0000_0000
            implies #[trigger] held_below(&n, l, b) == held_below(self, l, b) by {
            assert(held_below(&n, l, b) =~= held_below(self, l, b));
        }
        assert forall|l: int| 0 <= l < 65536 implies #[trigger] n.spec_count(l) == self.spec_count(l) by {
            assert(n.cell(l, 0) == self.cell(l, 0));
        }
        assert(n.slot_ok(nid));
        assert(n.root_ok(nid));
        assert forall|d: int| 0 <= d < 1024 implies #[trigger] n.dir_ok(nid, d) by {
            assert(self.dir_ok(id, d));
        }
        assert forall|l: int| 0 <= l < 65536 implies #[trigger] n.index_ok(nid, l) by {
            assert(self.index_ok(id, l));
            assert(n.cell(l, INDEX as int) == self.cell(l, INDEX as int));
        }
        assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 implies #[trigger] n.table_ok(nid, l, t) by {
            assert(self.table_ok(id, l, t));
            assert(n.table_id(l, t) == self.table_id(l, t));
        }
        assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 implies #[trigger] n.list_ok(nid, l, c) by {
            assert(self.list_ok(id, l, c));
            assert(n.entry(l, c) == self.entry(l, c));
        }
        assert(n.pages_ok(nid));
    }
}

} // verus!
