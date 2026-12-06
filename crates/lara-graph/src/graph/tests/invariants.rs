//! The structural invariants every graph test checks.

use super::*;
use crate::node::labels::set::LabelSet;

/// Every structural invariant: sorted bucket keys a record's filter admits, consistent counts,
/// per-page tombstone counts,
/// paired halves, and exactly the extents the label buckets and label bucket lists own are
/// allocated in the pages they share, each once.
pub(super) fn check<M: Memory, L: Layout>(g: &Graph<M, L>) {
    let mut seen = Seen::default();
    for i in 0..g.node_count() {
        check_node(g, i, &mut seen);
        check_node_labels(g, i, &mut seen);
    }
    for ordinal in 0..g.proxy_count() {
        check_node(g, NodeId::proxy(ordinal).index(), &mut seen);
    }
    for extent in values::extents(&g.edges.store().pages(), g.widths.plane()) {
        assert!(seen.extents.insert(key(extent)), "width table shared");
    }
    for extent in g.columns.checked_extents(&g.edges.store().pages()) {
        assert!(seen.extents.insert(key(extent)), "column extent shared");
    }
    check_postings(g, &mut seen);
    check_pairs(&seen.halves);
    let allocated: BTreeSet<_> = g.edges.store().allocated().into_iter().map(key).collect();
    assert_eq!(
        allocated, seen.extents,
        "page extents: none leaked or shared"
    );
}

/// A node's labels are sorted and distinct, kept inline when two or fewer, own their extent
/// once when spilled, and are gone once the node is deleted.
fn check_node_labels<M: Memory, L: Layout>(g: &Graph<M, L>, i: u32, seen: &mut Seen) {
    let cell = g.labels.cell(v(i));
    let mut labels = Vec::new();
    g.node_labels(v(i), &mut labels).unwrap();
    assert!(
        labels.is_sorted() && labels.windows(2).all(|w| w[0] != w[1]),
        "node {i} labels"
    );
    if g.node_state(v(i)).unwrap() == NodeState::Deleted {
        assert_eq!(cell, LabelSet::None, "deleted node {i} keeps labels");
    }
    if matches!(cell, LabelSet::Spilled(_)) {
        assert!(labels.len() > 2, "node {i} spills two labels or fewer");
    }
    for extent in cell.extents(&g.edges.store().pages()) {
        assert!(seen.extents.insert(key(extent)), "node label extent shared");
    }
}

/// The label postings are exactly the inverse of the nodes' label sets, and own their extents
/// once.
fn check_postings<M: Memory, L: Layout>(g: &Graph<M, L>, seen: &mut Seen) {
    let mut want: BTreeMap<NodeLabel, Vec<NodeId>> = BTreeMap::new();
    for i in 0..g.node_count() {
        let mut labels = Vec::new();
        g.node_labels(v(i), &mut labels).unwrap();
        for label in labels {
            want.entry(label).or_default().push(v(i));
        }
    }
    let view = g.edges.store().pages();
    let listed: Vec<(NodeLabel, u32)> =
        crate::node::labels::postings::labels(&view, g.labels.postings());
    let counts: Vec<(NodeLabel, u32)> = want
        .iter()
        .map(|(&l, nodes)| (l, u32::try_from(nodes.len()).unwrap()))
        .collect();
    assert_eq!(listed, counts, "postings count each label's nodes");
    for (&label, nodes) in &want {
        let mut got = Vec::new();
        g.visit_nodes_with_label(label, None, |x| {
            got.push(x);
            ControlFlow::<()>::Continue(())
        });
        assert_eq!(&got, nodes, "postings of {label:?}");
    }
    for extent in crate::node::labels::postings::extents(&view, g.labels.postings(), g.node_count())
    {
        assert!(
            seen.extents.insert(key(extent)),
            "label postings extent shared"
        );
    }
}

/// What [`check`] has seen so far.
#[derive(Default)]
struct Seen {
    /// The extents of the pages, the label buckets' and the label bucket lists' alike.
    extents: BTreeSet<(u32, u64, u8)>,
    /// (owner, label, side, other end) → live halves.
    halves: BTreeMap<(u32, EdgeLabel, Direction, u32), usize>,
}

fn check_node<M: Memory, L: Layout>(g: &Graph<M, L>, i: u32, seen: &mut Seen) {
    let list = g.label_bucket_list(v(i)).unwrap();
    if let Some(list) = list {
        label_bucket_list::check_shape(&g.edges.store().pages(), list);
        for extent in label_bucket_list::extents(&g.edges.store().pages(), list) {
            assert!(
                seen.extents.insert(key(extent)),
                "label bucket list extent shared"
            );
        }
    }
    let buckets = label_bucket_list::buckets(&g.edges.store().pages(), list);
    if list.is_some_and(|list| list.first_extent().is_some()) {
        label_bucket_list::check_filter::<L>(g.record(v(i)).unwrap().filter, buckets.len());
    }
    assert!(
        buckets.windows(2).all(|w| w[0].0 < w[1].0),
        "bucket keys sorted and unique"
    );
    for (bucket_key, stored) in buckets {
        let probe = g.label_bucket_list_for(v(i), bucket_key).unwrap();
        assert_eq!(
            label_bucket_list::probe_stored(&g.edges.store().pages(), probe, bucket_key),
            Some(stored),
            "node {i}'s filter loses {bucket_key:?}, a bucket it has"
        );
        let bucket = LabelBucket::resolve(&g.edges.store().pages(), stored);
        let state = g.record(v(i)).unwrap().state;
        check_values(g, &bucket, state, &mut seen.extents);
        for target in check_bucket(g, &bucket.slots, &mut seen.extents) {
            let entry = (i, bucket_key.label, bucket_key.direction, target);
            *seen.halves.entry(entry).or_default() += 1;
        }
    }
}

/// A bucket has a header exactly when it has values or a target index; a bucket with values is
/// never tiny; a paged bucket's index holds exactly the live edges of its complete blocks (and
/// is empty when there are none), unless it was dropped while its node detaches; the header,
/// value plane and index are owned once.
fn check_values<M: Memory, L: Layout>(
    g: &Graph<M, L>,
    bucket: &LabelBucket,
    state: NodeState,
    owned: &mut BTreeSet<(u32, u64, u8)>,
) {
    let view = g.edges.store().pages();
    assert_eq!(
        bucket.header.is_some(),
        bucket.extended(),
        "header iff values or index"
    );
    if bucket.values.is_some() {
        assert!(
            !matches!(bucket.slots, Descriptor::Tiny(_)),
            "a valued bucket is tiny"
        );
    }
    if bucket.index == Index::Dropped {
        assert_eq!(
            state,
            NodeState::Deleting,
            "an index dropped outside a detach"
        );
        assert!(
            matches!(bucket.slots, Descriptor::Paged(_)),
            "a dropped index on a small bucket"
        );
    }
    // What the index must cover, worked out here rather than through the code under test: a
    // paged bucket's complete blocks from the threshold on, or below it once a tree was built for
    // lookups, unless its index was dropped.
    let blocks = bucket.slots.stored() / target_index::BLOCK * target_index::BLOCK;
    let end = match (&bucket.slots, bucket.index) {
        (Descriptor::Paged(_), Index::Tree { .. }) => blocks,
        (Descriptor::Paged(_), Index::Empty)
            if bucket.slots.stored() >= target_index::INDEXED_FROM =>
        {
            blocks
        }
        (Descriptor::Paged(_) | Descriptor::Tiny(_) | Descriptor::Run(_), _) => 0,
    };
    let mut expected: BTreeMap<(u32, u32), u32> = BTreeMap::new();
    let mut live = Vec::new();
    slots::read(&bucket.slots, &view, &mut live);
    for e in live.iter().filter(|e| e.position().index() < end) {
        let key = (e.node().index(), e.position().index() / target_index::BLOCK);
        *expected.entry(key).or_default() += 1;
    }
    let mut postings: BTreeMap<(u32, u32), u32> =
        target_index::postings(&view, bucket.index.tree())
            .into_iter()
            .map(|p| (p.key(), p.count))
            .collect();
    if let Some(young) = bucket.index.young() {
        check_young(&view, young, &mut postings);
    }
    assert_eq!(postings, expected, "target index matches the slots");
    // Removals leave zero counts in place, so a tree may outlive its last indexed edge.
    if !expected.is_empty() {
        assert!(
            matches!(bucket.index, Index::Tree { .. }),
            "indexed live edges without an index tree"
        );
    }
    let plane = bucket
        .values
        .map_or_else(Vec::new, |cells| values::extents(&view, cells.plane));
    let mut index = target_index::extents(&view, bucket.index.tree());
    if let Some(young) = bucket.index.young() {
        index.extend(target_index::young::extents(&view, young));
    }
    let migration = crate::edge::migration_extents(&view, bucket);
    for extent in bucket
        .header
        .into_iter()
        .chain(plane)
        .chain(index)
        .chain(migration)
    {
        assert!(
            owned.insert(key(extent)),
            "header, value or index extent shared"
        );
    }
}

/// Checks one bucket; returns its live targets.
fn check_bucket<M: Memory, L: Layout>(
    g: &Graph<M, L>,
    d: &Descriptor,
    owned: &mut BTreeSet<(u32, u64, u8)>,
) -> Vec<u32> {
    let view = g.edges.store().pages();
    let mut out = Vec::new();
    slots::read(d, &view, &mut out);
    assert_eq!(u32::try_from(out.len()).unwrap(), d.live(), "live count");
    assert!(d.live() <= d.stored());
    match d {
        Descriptor::Tiny(_) => assert!(d.stored() <= u32::try_from(PACKED_SLOTS).unwrap()),
        Descriptor::Run(run) => assert!(u32::from(run.stored) <= run.capacity()),
        Descriptor::Paged(paged) => check_page_tombstones(&view, paged),
    }
    for extent in slots::owned_extents(d, &view) {
        assert!(owned.insert(key(extent)), "edge extent shared");
    }
    out.iter().map(|e| e.node().index()).collect()
}

/// Each data page's recorded tombstone count matches its slots.
/// Checks a young part against its tree's `postings`, then adds its own to them: each key on
/// the side that holds it, and each target's tree blocks below its young ones.
fn check_young<M: Memory>(
    view: &Pages<'_, M>,
    young: target_index::Young,
    postings: &mut BTreeMap<(u32, u32), u32>,
) {
    let from = target_index::young::from(view, young);
    // The tree holds the blocks below `from`, and a sweep's moved keys: those of the blocks
    // below its `until` that are below its cursor.
    let sweep = target_index::young::sweep(view, young);
    let in_tree = |(target, block): (u32, u32)| {
        block < from
            || sweep.is_some_and(|(until, at)| {
                block < until && target_index::young::key(target, block) < at
            })
    };
    assert!(
        postings.keys().all(|&key| in_tree(key)),
        "a tree posting in the young part's blocks"
    );
    let mut tree_last: BTreeMap<u32, u32> = BTreeMap::new();
    for &(target, block) in postings.keys() {
        tree_last.insert(target, block);
    }
    for p in target_index::young::postings(view, young) {
        assert!(
            !in_tree(p.key()),
            "a young key on the tree's side: {p:?} from {from} sweep {sweep:?}"
        );
        assert!(
            tree_last.get(&p.target).is_none_or(|&last| last < p.block),
            "a young block below a tree block of its target"
        );
        *postings.entry(p.key()).or_default() += p.count;
    }
}

fn check_page_tombstones<M: Memory>(view: &Pages<'_, M>, paged: &Paged) {
    assert!(paged.stored > PAGE_SLOTS);
    for (number, leaf) in (0u32..).zip(paged::leaves(view, paged)) {
        let count = (paged.stored - number * PAGE_SLOTS).min(PAGE_SLOTS);
        let dead = match leaf.page {
            Some(page) => {
                let bytes = view.read(page.offset(), usize::try_from(count * 4).unwrap());
                Slot::decode_all(&bytes)
                    .filter(|s| *s == Slot::Tombstone)
                    .count()
            }
            None => usize::try_from(count).unwrap(),
        };
        assert_eq!(
            usize::from(leaf.tombstones),
            dead,
            "page {number} tombstones"
        );
        if let Some(page) = leaf.page {
            let bytes = view.read(page.offset(), usize::try_from(count * 4).unwrap());
            let first = Slot::decode_all(&bytes)
                .position(|s| s == Slot::Tombstone)
                .map_or(paged::NO_HOLE, |i| u16::try_from(i).unwrap());
            assert_eq!(leaf.first_hole, first, "page {number} first hole");
        }
    }
    paged::check_hole_counts(view, paged);
}

/// Every bucket's live entries to a node are matched by as many entries back.
fn check_pairs(halves: &BTreeMap<(u32, EdgeLabel, Direction, u32), usize>) {
    for (&(owner, label, direction, other), &count) in halves {
        let paired = halves.get(&(other, label, direction.opposite(), owner));
        assert_eq!(
            paired,
            Some(&count),
            "halves of {owner} {label:?} {direction:?} → {other}"
        );
    }
}

pub(super) fn key(e: Extent) -> (u32, u64, u8) {
    (e.page().get(), e.offset().get(), e.class().id())
}
