//! The postings as the tokens they name: what a checked open reads back of postings a graph
//! saved, whatever other tokens they held.

use super::{CELLS, DIRECT, INDEX, Postings, count_of, index_key, list_key, table_key};
use crate::node::aside::{whole_units, within};
use crate::node::postings::check::held_below;
use crate::store::memory::Memory;
use crate::store::{PAGE, Store};
use vstd::prelude::*;

verus! {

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
                let k = table_key(l, t);
                assert((k - 1024) / 256 == l && (k - 1024) % 256 == t);
                assert(self.names_page(k));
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
        assert forall|k: int| #[trigger] n.pages@.contains_key(k) && k != -2 implies whole_units(n.pages@[k]) by {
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
        assert forall|k: int| #[trigger] n.lists@.contains_key(k) implies whole_units(n.lists@[k]) by {
            assert(self.names_list(k));
            let (l, c) = (k / 131072, k % 131072);
            assert(list_key(l, c) == k);
            assert(self.list_ok(id, l, c));
        }
    }
}

} // verus!
