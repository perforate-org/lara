# lara-graph

LARA (Labeled Adjacency Range Array) is a labeled multigraph store on paged memory. It runs on
any memory that reads, writes and grows by 64 KiB pages: the heap by default, a file, a mapped
file, or Internet Computer stable memory. The core is `no_std` + `alloc`, and the store, the
buckets and the graph's operations are checked by Verus.

Each node's edges of one label and direction are kept sorted by the other end, from a few bytes
inside the node's 32-byte record up to a hub's leaves of 4 KiB. So a node's edges to a range of
nodes are read as a range, and `contains_edge` and `common_neighbors` search instead of scanning.
Every edge is kept at both ends, so a node's in-edges read as fast as its out-edges. Edges are
directed or undirected, carry an `EdgeLabel` and, if the label has a value type, a fixed-width
value; parallel edges are a multiset. Nodes carry any set of `NodeLabel`s, and a `Property`
keeps a value of up to 8 bytes per node, read by node or by range of values.

**Status**: 0.1, not yet on crates.io, and not yet used in production. The persistent layout is
settled, but may still change before a release; see [Persistent layout](#persistent-layout).

## Install

```toml
[dependencies]
lara-graph = { git = "https://github.com/perforate-org/lara" }
```

| feature | default | adds |
|---|---|---|
| `std` | yes | `Graph::save` and `Graph::load` (snapshots in a file), `FileMemory` and `Graph::open_file` |
| `mmap` | | `memory::MmapMemory`, a memory that maps a file (memmap2) |
| `petgraph` | | a label's edges as a petgraph graph, for petgraph's algorithms |
| `ic-stable-structures` | | every ic-stable-structures memory is a lara-graph memory |
| `verus` | | for the proofs only (`just verus`); pulls a pinned `vstd` |

The minimum supported Rust version is 1.88 (edition 2024), checked in CI.

## Use

```rust
use lara_graph::{Direction, EdgeLabel, Graph};

const FOLLOWS: EdgeLabel = EdgeLabel::new(0);
const ROAD: EdgeLabel<u32> = EdgeLabel::new(1);

fn main() -> Result<(), lara_graph::Error> {
    let mut graph = Graph::new();
    let alice = graph.add_node()?;
    let bob = graph.add_node()?;
    graph.add_edge(alice, bob, FOLLOWS)?;
    graph.add_edge_with_value(alice, bob, ROAD, 120)?;

    assert_eq!(graph.neighbors(alice, FOLLOWS).iter().collect::<Vec<_>>(), [bob]);
    let incoming = graph.neighbors_directed(bob, FOLLOWS, Direction::Incoming);
    assert_eq!(incoming.iter().collect::<Vec<_>>(), [alice]);
    assert_eq!(graph.edge_value(alice, bob, ROAD)?, Some(120));
    assert_eq!(graph.neighbors_in_range(alice, FOLLOWS, Direction::Outgoing, bob..), [bob]);
    assert_eq!(graph.remove_edges_between(alice, bob, FOLLOWS), 1);
    Ok(())
}
```

Nodes carry labels and properties of a type:

```rust
use lara_graph::{Graph, NodeLabel, Property};

const PERSON: NodeLabel = NodeLabel::new(0);
const AGE: Property<u32> = Property::new(0);

fn main() -> Result<(), lara_graph::Error> {
    let mut graph = Graph::new();
    let alice = graph.add_node()?;
    graph.add_node_label(alice, PERSON)?;
    graph.set_property(alice, AGE, 31)?;

    assert_eq!(graph.nodes_with_label(PERSON).collect::<Vec<_>>(), [alice]);
    assert_eq!(graph.property(alice, AGE)?, Some(31));
    assert_eq!(graph.nodes_in_range(AGE, 20..=40).collect::<Vec<_>>(), [(alice, 31)]);
    Ok(())
}
```

Edges are named as petgraph names them: `add_edge(a, b, label)`, `contains_edge(a, b, label)`,
`neighbors_directed(a, label, direction)`. Failing operations change nothing. Besides the graph
at the crate root, `memory` holds the memories a graph runs on, and `low_level` the fast paths:
closures over neighbours, batched reads and writes with values, edges and values as bytes, and
deleting a large node in bounded steps.

A graph on the heap is saved to a file as a snapshot that a crash leaves old or new, never torn
(`save`, `load`); `open_file` instead works on a file in place, which is not crash-safe.

The [examples](crates/lara-graph/examples) run with `cargo run --example <name>`:

- [`people`](crates/lara-graph/examples/people.rs): labels, properties and common neighbours;
- [`roads`](crates/lara-graph/examples/roads.rs): edge values and petgraph's shortest paths
  (`--features petgraph`);
- [`canister`](crates/lara-graph/examples/canister.rs): a graph in a canister's stable memory,
  kept across an upgrade (`--features ic-stable-structures`).

The API documentation is built with `cargo doc -p lara-graph --all-features --open`.

## Performance

Against other Rust graph libraries that take updates, lara reads one hop as fast as a vector per
node and several hops up to four times faster on skewed graphs, in two to three times less
memory; a frozen CSR reads faster still. Inserts are where it loses: 1.7–3.3 times slower than
a vector per node, though its slowest insert stays near 50 µs where a vector's doubling reaches
up to 1 ms. [`docs/benchmarks.md`](docs/benchmarks.md) has the figures, wins and losses both, and the
comparison with dynamic graph structures from the literature; [`benches/`](benches/README.md)
has the code. The instruction counts of every operation on the Internet Computer are in
[`benches/ic/canbench_results.yml`](benches/ic/canbench_results.yml).

## What is proved

Verus (`just verus`) checks the following, trusting only that the memory keeps the `Memory`
trait's contract:

- the store and its allocator hand out each byte once, and every node's buckets, in each of
  their forms, stay well formed and apart;
- the out-buckets hold the same multiset of edges as the in-buckets, and every write changes that
  multiset as it says;
- every read hands out exactly a node's edges of a label, in order;
- `bulk_load` puts its edges in order and keeps every one;
- values are spelled into bytes that sort as the values do (integers, floats in `total_cmp`
  order, `bool`).

Kani (`just kani`) checks that decoding a bucket's head and checking a store's header are total.
CI runs both on every pull request.

Outside the proofs, by design:

- The memories themselves (heap, file, mapped file, stable memory), `save` and `load`: they keep
  the contract on the word of the platform under them. Tests cover them. They are also the only
  place with `unsafe` code: prefetch hints, which read nothing, and mapping a file, which is why
  `MmapMemory::open` is an `unsafe fn` (nothing else may change the file while it is mapped). The
  rest of the crate denies `unsafe`.
- What a memory holds when it is opened. `Graph::open`, `Graph::load` and `Graph::init` take a
  memory this crate wrote and nothing has changed since; they check its header, cheaply, so
  that a memory holding something else is refused, but not every structure in it. Do not open
  bytes from an untrusted source.
- Thin layers over the proved operations: the typed values and properties, the petgraph views,
  read buffers and error messages. Types and tests cover them.

## Limits

- Nodes: 2<sup>32</sup> − 1, with ids that are never reused.
- Edge labels, node labels and properties: 65,536 of each (`u16` ids); a node carries up to
  2,047 labels.
- Memory: 16 TiB of pages.
- The labels and directions of one node, and the edges of one bucket, are bounded too; a write
  past them fails with `Error::TooManyKeys` or `Error::BucketFull`.

## Persistent layout

A formatted memory starts with a name and a layout version, now 1. Opening a memory of another
version fails with `OpenError::UnsupportedVersion`; nothing is migrated. Until a release, a
change of layout bumps the version and old memories are not read.

## Contributing

`just gate` runs what CI runs on every push: fmt, clippy, tests, docs, deslop-please and qlty.
`just verus` needs the pinned Verus stack (`sh scripts/setup-verus-stack.sh`), and `just kani`
needs Kani. The lints in [`Cargo.toml`](Cargo.toml) say why each is there. Each module's
documentation (`cargo doc --document-private-items`) draws its persistent layout and gives the
reasons for its choices.

```text
crates/lara-graph/        the crate, its examples and tests
benches/ic/               canbench instruction counts on the IC
benches/compare/          against other Rust graph libraries
benches/research/         against dynamic graph structures from the literature (C++)
docs/benchmarks.md        the comparisons' latest results
paper/                    the paper's sources (Typst), reading figures from the repository
scripts/                  the pinned Verus stack
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT)
at your option.
