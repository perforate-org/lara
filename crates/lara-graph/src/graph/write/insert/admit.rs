//! Admitting an insert: every check that can fail, before anything changes.

use super::{Half, Place};
use crate::error::Error;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::NodeId;
use crate::node::label_bucket_list::{
    self, LABEL_BUCKET_LIST_REF_BYTES, LabelBucketList, Listed, Lookup,
};
use crate::node::layout::Layout;
use crate::node::record::{self, Record};
use crate::store::corrupt::corrupt;

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Fails as an insert of `halves` would, before anything changes; otherwise returns where
    /// each half goes. A cached half skips its node and list read.
    pub(super) fn admit_with<const N: usize>(
        &self,
        halves: &[Half; N],
        cached: &[Option<Place<L>>; N],
    ) -> Result<[Place<L>; N], Error> {
        let mut records: Records<L> = [None; 2];
        let mut places: [Option<Place<L>>; N] = [None; N];
        let mut fresh: [Fresh<L>; N] = [None; N];
        for i in 0..N {
            let half = halves
                .get(i)
                .copied()
                .unwrap_or_else(|| corrupt("an admitted half"));
            let planned = self.admit_half(&mut records, half, cached.get(i).copied().flatten())?;
            if let Place::Absent(_, record) = planned
                && let Some(slot) = fresh.get_mut(i)
            {
                *slot = Some((half.node, record.list));
            }
            if let Some(slot) = places.get_mut(i) {
                *slot = Some(planned);
            }
        }
        self.check_room(&fresh)?;
        Ok(places.map(|p| p.unwrap_or_else(|| corrupt("an admitted half"))))
    }

    /// Where `half` goes, from its cached place or its node's record and list; fails for a node
    /// that is not live or a bucket without a free position.
    #[inline]
    fn admit_half(
        &self,
        records: &mut Records<L>,
        half: Half,
        cached: Option<Place<L>>,
    ) -> Result<Place<L>, Error> {
        if half.node.is_proxy() && half.target.is_proxy() {
            return Err(Error::Proxy(half.node));
        }
        if let Some(place) = cached {
            Error::unless_live(place.state(), half.node)?;
            Ok(place.decoded())
        } else {
            self.place_checked(records, half)
        }
    }

    fn place_checked(&self, records: &mut Records<L>, half: Half) -> Result<Place<L>, Error> {
        let own = self.record_once(records, half.node)?;
        self.record_once(records, half.target)?;
        Ok(self.place_in(own, half).decoded())
    }

    pub(super) fn place(&self, half: Half) -> Result<Place<L>, Error> {
        self.check(half.node)?;
        let bytes = self.nodes.record_bytes(half.node);
        if let Some(&list) = bytes.first_chunk::<LABEL_BUCKET_LIST_REF_BYTES>()
            && let Some((entry, listed)) =
                label_bucket_list::listed_entry_in_record::<L>(half.node, list, half.key)
        {
            return Ok(Place::Present(record::state_of(bytes), entry, listed));
        }
        Ok(self.place_in(Record::decode(bytes), half))
    }

    fn place_in(&self, record: Record<L>, half: Half) -> Place<L> {
        match label_bucket_list::lookup(
            &self.edges.store().pages(),
            half.node,
            record.list,
            half.key,
        ) {
            Lookup::Present { entry, listed } => Place::Present(record.state, entry, listed),
            // A new key the node's mixed bucket can take goes there (see `write::mixed`), unless
            // its label has values, which a mixed bucket holds none of.
            Lookup::Mixable { entry, view, .. } if self.widths.schema(half.key.label).is_none() => {
                Place::Present(record.state, entry, Listed::mixed(view))
            }
            Lookup::Absent { gap } | Lookup::Mixable { gap, .. } => Place::Absent(gap, record),
        }
    }

    /// `v`'s record, read once per insert; a deleting or deleted node fails the insert.
    fn record_once(&self, records: &mut Records<L>, v: NodeId) -> Result<Record<L>, Error> {
        if let Some((_, record)) = records.iter().flatten().find(|(w, _)| *w == v) {
            return Ok(*record);
        }
        let record = self.record(v)?;
        Error::unless_live(record.state, v)?;
        let free = records
            .iter_mut()
            .find(|slot| slot.is_none())
            .unwrap_or_else(|| corrupt("an edge with more than two nodes"));
        *free = Some((v, record));
        Ok(record)
    }

    /// Fails when new buckets would not fit a node's label bucket list. `fresh` lists each new
    /// bucket's node with its current list.
    fn check_room(&self, fresh: &[Fresh<L>]) -> Result<(), Error> {
        let pages = self.edges.store().pages();
        for &(v, list) in fresh.iter().flatten() {
            let adding = fresh.iter().flatten().filter(|(w, _)| *w == v).count();
            if !label_bucket_list::has_room(&pages, list, adding) {
                return Err(Error::TooManyLabelBuckets(v));
            }
        }
        Ok(())
    }
}

/// The records of an insert's nodes: an edge touches at most two.
type Records<L> = [Option<(NodeId, Record<L>)>; 2];

/// A new bucket's node and the list it joins, if the half makes one.
type Fresh<L> = Option<(NodeId, Option<LabelBucketList<L>>)>;
