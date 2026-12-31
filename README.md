# lara-graph

LARA (Labeled Adjacency Range Array) is a labeled multigraph store on paged memory. It runs on
any memory that reads, writes and grows by 64 KiB pages: the heap by default, a file, a mapped
file, or Internet Computer stable memory. The core is `no_std` + `alloc`, and the store, the
buckets and the graph's operations are checked by Verus.

Each node keeps its edges of one label and direction sorted by the node at the other end. A few
edges fit inside the node's 32-byte record; a hub's edges are split into 4 KiB leaves. A node at
the other end takes two bytes where all those kept beside it are numbered below 65,536, and four
elsewhere. Because
the edges are sorted, a node's edges to a range of nodes are read as one range, and
`contains_edge` and `common_neighbors` search instead of scanning.
Every edge is kept at both ends, so a node's in-edges read as fast as its out-edges. Edges are
directed or undirected, carry an `EdgeLabel` and, if the label has a value type, a fixed-width
value of up to 32 bytes; parallel edges are a multiset. Nodes carry any set of `NodeLabel`s, and a
`Property` keeps a value of up to 32 bytes per node, read by node or by range of values.

**Status**: 0.1, not yet on crates.io, and not yet used in production. The persistent layout is
settled, but may still change before a release; see [Persistent layout](#persistent-layout).

[`blood/`](blood/README.md) holds an experiment: the same graph written in
[Blood](https://blood-lang.org/), which reads and writes the same files.

## Install

```toml
[dependencies]
lara-graph = { git = "https://github.com/perforate-org/lara" }
```

lara-graph depends on no other crate: not with the default features, and not with
`default-features = false` (`no_std` + `alloc`). Only an optional feature pulls one in.

| feature                | default | adds                                                                                       | pulls in                                                              |
| ---------------------- | ------- | ------------------------------------------------------------------------------------------ | --------------------------------------------------------------------- |
| `std`                  | yes     | `Graph::save` and `Graph::load` (snapshots in a file), `FileMemory` and `Graph::open_file` | -                                                                     |
| `mmap`                 |         | `memory::MmapMemory`, a memory that maps a file                                            | [memmap2](https://crates.io/crates/memmap2)                           |
| `petgraph`             |         | a label's edges as a petgraph graph, for petgraph's algorithms                             | [petgraph](https://crates.io/crates/petgraph)                         |
| `ic-stable-structures` |         | every ic-stable-structures memory is a lara-graph memory                                   | [ic-stable-structures](https://crates.io/crates/ic-stable-structures) |
| `verus`                |         | for the proofs only (`just verus`)                                                         | a pinned [`vstd`](https://crates.io/crates/vstd)                      |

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
`neighbors_directed(a, label, direction)`. `iter_neighbors(a, label, direction)` hands the same
nodes out one at a time as it reads them, gathering nothing first: on a memory that lends its
bytes, such as the heap, a run of targets is read where it lies, and `for_each`, `sum` and the
like walk it as a slice. `iter_edges(a, label, direction)` does the same with each edge's value,
handing out what `edges_directed` collects; `low_level::LowLevel::iter_values` and `visit_values`
hand each value out as the bytes where it lies, decoding nothing. An operation that fails changes
nothing.

Which read to use: the `iter_*` reads borrow the graph while they are walked, so nothing can be
written to it meanwhile. Walked with `for_each`, `fold` or `sum`, they are the fastest way through a
large node's edges (on the heap, about 0.25 ns per target on a node with 20 000 edges, against
2 ns for `neighbors_directed`, and 0.7 ns per edge with its value, against 2 ns for
`edges_directed`). `neighbors_directed` and `edges_directed` copy the edges out instead, so the
result can be kept and the graph changed while it is used. `LowLevel::neighbors_into` copies into
a buffer the caller reuses: across many nodes, the cheapest copy.

Besides the graph at the crate root, the `memory` module holds the memory types a graph runs on, and the
`low_level` module holds the fast paths: closures over neighbours, batched reads and writes with
values, edges and values as bytes, and deleting a large node in bounded steps.

`save` writes a graph on the heap to a file as a snapshot, and `load` reads it back; after a
crash the file holds the old snapshot or the new one, never a mix. `open_file` instead works on
a file in place, which is not crash-safe.
A graph keeps in the heap where each block of 256 nodes' values of a property lies, so that a
property is read without the pages that lead to it: 48 bytes a block, or 0.2 bytes a value where
every node has one. `open` reads them from the memory, one short read a block.
`CowMemory` opens a graph on bytes held elsewhere (a slice, an `Arc<[u8]>`, a read-only
mapping) without copying them: reads lend the bytes where they lie, and a write copies only the
page it lands on, leaving the bytes as they were.

On a memory that lends its bytes (the heap, `MmapMemory`, `CowMemory`), the reads are zero-copy:
the bytes the graph keeps are handed out or walked where they lie, never copied first. That
holds for `iter_neighbors` and `iter_edges` (the runs of targets and values), for
`LowLevel::iter_values` and `visit_values` (each value as its bytes), for reads in order of node
either way, such as `LowLevel::visit_range`, `neighbors_in_range` and `edges_in_range` (a hub's
leaves are merged where they lie), for `nodes_with_label` and `LowLevel::visit_nodes_with_label` (the label's lists
and bitmaps), and for `nodes_in_range` and `LowLevel::visit_node_values` (a property's values);
and `CowMemory` opens a graph without copying it. What still copies:

- a memory that does not lend, such as `FileMemory` or Internet Computer stable memory: every
  read copies into a buffer the graph reuses, as such memories only read into one;
- what a read collects or decodes by design: `neighbors_directed`, `edges_directed`, the typed
  values of `iter_edges`, the `Vec` of `neighbors_in_range`, `node_labels`;
- small bookkeeping: a hub's directory entry, 12 bytes for each leaf of up to 2016 edges, the
  label table read when a graph is opened, and in reads in order of node the targets of a leaf's
  recent edges, which are sorted aside before they are merged in.

The [examples](examples) run from the repository's top with `cargo run --example <name>`:

- [`people`](examples/people.rs): labels, properties and common neighbours;
- [`roads`](examples/roads.rs): edge values and petgraph's shortest paths;
- [`persist`](examples/persist.rs): keeping a graph in a file with `save`/`load`, `open_file` or
  `MmapMemory`, and what each promises after a crash;
- [`timeline`](examples/timeline.rs): nodes added in time order, so that `neighbors_in_range` and
  `edges_in_range` read only the edges to a span of time, the newest first with `.rev()`, and a
  home timeline that merges posts written to each follower with those of accounts too followed
  to write to all;
- [`bulk`](examples/bulk.rs): building a large graph with `Graph::from_edges` and reading many
  nodes per call with `neighbors_each` (run it with `--release`);
- [`icp`](examples/icp.rs): an Internet Computer canister that keeps a graph in stable memory
  across upgrades. It is built rather than run:
  `cargo build --example icp --target wasm32-unknown-unknown`.

The API documentation is built with `cargo doc -p lara-graph --all-features --open`.

## Performance

Against other Rust graph libraries that take updates, lara reads one hop about as fast as a
vector per node, and several hops on skewed graphs up to four times faster, in two to
three times less memory; a frozen CSR reads faster still. Inserts are where it loses: 1.5–3.3
times slower than a vector per node, though its slowest insert takes about 40 µs where a vector's
doubling reaches up to 0.9 ms. [`docs/benchmarks.md`](docs/benchmarks.md) has the figures, wins
and losses both, and the comparison with dynamic graph structures from the literature;
[`benches/`](benches/README.md) has the code. The instruction counts of every operation on the
Internet Computer are in [`benches/ic/canbench_results.yml`](benches/ic/canbench_results.yml).

## What you can rely on

In one place: what this crate promises, what the promise rests on, and how it is checked. The
sections after it give the details.

**Promised, by proof** (Verus, on every pull request):

- On any graph this crate built or opened checked, every operation does exactly what its
  specification says and changes nothing else; reads return exactly the edges, labels and
  values the graph holds. No operation panics, overflows or reads outside its memory, other than
  through the caller's own closures, `Value` impls or `Memory`.
- `Graph::open_checked` (and `load`, `read_from` and `open_file`, which use it) accepts exactly
  the memories that hold a well-formed graph, whatever the bytes, and never refuses one this
  crate wrote.
- A graph saved and opened again is the same graph.

**Promised on bytes opened on trust** (`Graph::open` and `Graph::init`, for a canister's own
stable memory): a memory whose header is wrong is refused. Past the header the bytes are taken
on trust, so on a memory something else has damaged an answer may be wrong. Every operation
still ends. Deleting a node, and reading or searching a hub, carry fuel bounded by the memory's
size, which the proofs show a well-formed graph never spends. Every other loop says, in a
`// Bound:` comment above it, what bounds it whatever the bytes hold: a constant or a count of a
small type, a slice in memory, a caller's argument, the node count (which `open` refuses past
what the memory's pages can hold), or fuel or a cap set from the memory's size. `just loops`
(`scripts/loops.py`, part of the gate) fails on a loop that says none. The proofs assume a
well-formed graph, so on other bytes they do not show these bounds themselves: each comment is
an argument from the code a reviewer checks, and nightly fuzzing tries it.

**What the promise rests on:**

- Verus, its Z3 solver and `vstd`; `rustc` and `core`/`alloc`.
- The specifications themselves saying what is meant. Each public operation is also tested
  against a plain reference model (`tests/models`), which would catch a specification that says
  the wrong thing.
- Memories other than `HeapMemory` (file, mapped file, IC stable memory) keeping the `Memory`
  trait's contract; they rest on the operating system or the IC. They hold the crate's only
  `unsafe`.
- Running out of memory aborts the process, as Rust's allocator does.
- The code left outside the proofs, each piece for a stated reason: `scripts/unproved.txt` lists
  every place and CI fails when the list changes unseen. Tests cover it.

**How it is checked:**

- Verus proves the whole crate on every pull request; Kani proves that decoding a bucket's head
  returns a result for every input.
- Every pull request runs the reference-model tests and property tests with fixed seeds.
- Every night, fuzzing feeds damaged graphs to both ways of opening for ten minutes each:
  `open_checked` must never panic, and `open` must never hang or grow without bound. Each input
  ever found failing is kept in `fuzz/regressions` and replayed.
- Every night, mutation testing changes the code to check that something notices. The tests
  must catch every mutant of the code outside the proofs. For the proved code, Verus must reject
  240 mutants a night, a different window each night; a full sweep over every mutant ran on
  2026-12-19. Mutants that change nothing observable are excluded in `.cargo/mutants.toml`,
  each with its reason.

## What is proved

Verus (`just verus`) proves the following. The one assumption is that the memory under the graph
behaves as the `Memory` trait documents. That is proved for `HeapMemory`, the default, and not for
the others.

- the store and its allocator never give the same byte to two owners, and every node's
  buckets, in each of their forms, stay well formed and do not overlap;
- the out-buckets hold the same multiset of edges as the in-buckets, and every write changes that
  multiset exactly as the operation documents;
- every read returns exactly a node's edges of a label, in order;
- `bulk_load` sorts its edges and keeps every one;
- `Graph::open_checked` opens only a memory that holds a well-formed graph, whatever its bytes: it
  checks every structure, that no two share a byte, that each edge is held at both of its ends,
  and that the label index and the header's counts agree with the nodes. It reads the whole
  graph, about 0.3 to 0.8 µs per edge natively;
- `Graph::open_checked` opens every memory that `Graph::into_memory` gave back, as long as nothing
  changed it since: the check never refuses a graph this crate wrote (fewer than `usize::MAX`
  nodes, which a 64-bit target always has);
- `Graph::open` and `Graph::init` check a memory's header, whatever its bytes, reading only
  inside the memory, and never refuse a memory that `Graph::into_memory` gave back unchanged: a
  canister's graph opens again after every upgrade, as the same graph (its nodes and their
  states and labels, its edges, its labels' widths, and its columns and property values);
- values are encoded as bytes that sort in the same order as the values (integers, floats in
  `total_cmp` order, `bool`);
- the typed interface over those operations (`Graph`'s methods for edges, values and properties,
  and `LowLevel`/`LowLevelMut`) changes the graph exactly as the operation it calls does, on the
  edge or node it names: each method carries its own specification in the same terms, which also
  says what it leaves alone (an edge write keeps every node, label width, column and property
  value; a node-label write keeps every edge; declaring a label or a property keeps every other's
  width and kind; deleting a node keeps every column's width and kind and every other node's
  values; taking a deleted node into use again leaves it live, with no edge, label or value, and
  changes nothing else);
- deleting a node stops after at most as many edge removals as the memory has bytes, plus
  twenty for each of the node's label-direction buckets, and a well-formed graph always finishes
  within that: a node's buckets hold at most half as many edges as the bytes they take,
  besides ten in each head. So on any memory, also one opened on trust that is not well formed,
  `delete_step` removes no more than that whatever its budget, and `remove_node` ends, with
  `Error::Corrupt` once the bound is spent;
- a read of a hub steps to no more leaves than the memory has pages, and a well-formed hub,
  each leaf a page of its own, never has more, so on a memory opened on trust a read ends
  however its directories name their leaves.

Kani (`just kani`) proves that decoding a bucket's head returns a result for every possible
input. CI runs both on every pull request.

Not proved, by design (`scripts/unproved.txt` lists every such place, and CI fails when it changes
unseen):

- The memories other than `HeapMemory` (file, mapped file, stable memory), `save` and `load`.
  They are assumed to behave as the `Memory` trait documents, which rests on the operating system
  or the IC beneath them; tests cover them. So is `CowMemory`, over bytes of any type that lends
  them (`AsRef<[u8]>`, which promises nothing a proof could rest on); a property test runs it
  against `HeapMemory` through grows, writes, reads and lent ranges. They are also the only code with `unsafe`: prefetch hints,
  which read nothing, and mapping a file, which is why `MmapMemory::open` is an `unsafe fn`
  (nothing else may change the file while it is mapped). The rest of the crate denies `unsafe`.
- What a memory holds when it is opened by `Graph::open` or `Graph::init`. They expect a memory
  that this crate wrote and that nothing else has changed since, such as a canister's stable
  memory after an upgrade. They check its header, which is cheap, so a memory holding something
  else is refused; they do not check every structure in it, so a memory changed past its header
  is taken on trust. Bytes from anywhere else open with
  `Graph::open_checked`, which checks them through; `Graph::load`, `Graph::read_from` and
  `Graph::open_file` do so, since a file may have been damaged.
- The methods that call a closure: the `visit_*` methods of `LowLevel`, which hand each edge,
  value or node to the caller's closure, and `LowLevel::edges_each`, which hands each node's
  edges. Verus does not take closures that change what they
  capture, so each is a thin wrapper that wraps the closure in a sink and calls a proved read
  that takes sinks (`visit_values` and `visit_valued` instead walk the proved read of
  `iter_edges` below, as its `fold` does, and `edges_each` hands out that read of each node, whose
  looks at many nodes at once are proved); the reads, and every method that collects what they find (`edges_directed`,
  `neighbors_in_range`, `nodes_in_range`, `nodes_with_label`, `edge_labels`,
  `LowLevel::edge_degrees`, the `*_in_range_into` methods), are proved. Also outside: the lazy
  iterators of `node_indices` and of `edges_in_range` (which reads a batch at a time from either
  end through the proved reads in order of node), the `fold` of `Graph::iter_neighbors`'s iterator (which hands out
  each run of bytes the memory lends as a slice and the rest through the proved `next`), that of
  `Neighbors`'s, which walks its targets as slices, and the
  `Drop` that returns its read buffer, and `Graph::iter_edges`'s iterator, which decodes each value
  of the proved read of targets and value bytes beneath it (the `Value` trait's decoding has no
  specification) and walks each lent run as `fold` does, collecting the caller's iterator in `extend_with_edges` (the rest
  of it is proved) and `from_edges`, the petgraph views, and `Debug` and `From` impls. Tests
  cover them.
- Glue around the proved code: `Display`, `Error` and `From` impls, `Clone for Graph` (which
  copies the memory and every field beside it: Verus cannot copy the tokens a graph holds of
  its memory, which belong to the memory they were made for; a verification build has a
  stand-in of the same signature, never run, so that a crate that copies graphs compiles under
  Verus too), the `save`, `load`, `open_file`
  and `flush` wrappers, and the iterators' `size_hint`, which returns a count proved exact.
- What the standard library's `as_chunks` returns, which `store::le::words` states, since Verus's
  library does not. Kani checks the statement for slices of up to 13 bytes.
- That the standard library's `copy_within` moves the bytes it is told to, which `HeapMemory`
  copies bytes in place with (`store::memory::move_in`), for the same reason. Kani checks it for
  slices of 8 bytes.
- Code with no `verus_verify` that Verus compiles but does not check (listed as `unmarked`):
  `Debug`, `Display`, `Error` and `Hash` impls, which hand fields to the formatter or hasher; the
  crate's `Value` impls, which Verus cannot check while they set the trait's `KIND` constant and
  which call the proved spellings of `Spelled` (`KIND` stays a constant by choice: it is the plainer
  form for callers, and turning it into a method would bring only these one-line impls into the
  proofs); and the float spellings, which go through `to_bits` and `from_bits`, which Verus does not
  model. The integer and `bool` spellings, the labels' and properties' `Eq` and `Ord`, `From<u32>
  for NodeId`, `Default for Graph` and the `Clone` impls are proved.
- A type's own `Value` impl: the bytes it spells a value as are its own. The proofs say which
  edge or property each typed write changes and that a read finds a value exactly when there is
  one, whatever those bytes are.

## Limits

- Nodes: 2<sup>32</sup> − 1, with ids given out once: `Graph::reuse_node` takes a deleted
  node into use again under its id, and nothing else does.
- Edge labels, node labels and properties: 65,536 of each (`u16` ids); a node carries up to
  2,047 labels.
- Memory: 16 TiB of pages.
- The labels and directions of one node, and the edges of one bucket, are bounded too; a write
  past them fails with `Error::TooManyKeys` or `Error::BucketFull`.
  `Graph::label_room` and `Graph::edge_room` say how many more a node takes for certain.

## Persistent layout

A memory that holds a graph starts with a name and a layout version, now 1. Opening a memory of
another version fails with `OpenError::UnsupportedVersion`, and nothing is migrated. Until the
first release, the layout may change with the version left at 1: build the graph anew when you move
to a later revision, as a memory of an older layout is not told apart from one of this.

## Contributing

`just gate` runs what CI runs on every push: fmt, clippy, tests, docs, deslop-please, qlty and
the list of what is not proved (`scripts/unproved.py`).
`just verus` needs the pinned Verus stack (`sh scripts/setup-verus-stack.sh`), and `just kani`
needs Kani. CI also runs `just deny` (cargo-deny: advisories, licenses and sources, as
[`deny.toml`](deny.toml) sets them), `just semver` (cargo-semver-checks against the last `v*`
release tag) and `just miri` (Miri over the tests that read and write the heap memory). The lints in [`Cargo.toml`](Cargo.toml) say why each is there. Each module's
documentation (`cargo doc --document-private-items`) draws its persistent layout and gives the
reasons for its choices.

```text
crates/lara-graph/        the crate and its tests
examples/                 the examples, a package of their own
benches/ic/               canbench instruction counts on the IC
benches/compare/          against other Rust graph libraries
benches/cost/             what each operation costs at each degree
benches/growth/           how that cost grows, declared and checked on every pull request
benches/research/         against dynamic graph structures from the literature (C++)
docs/benchmarks.md        the comparisons' latest results
paper/                    the paper's sources (Typst), reading figures from the repository
scripts/                  the pinned Verus stack
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT)
at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in
the work by you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any
additional terms or conditions. [`CONTRIBUTING.md`](CONTRIBUTING.md) says more.
