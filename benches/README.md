# Comparisons

How lara-graph compares with other graph stores, measured by code kept here so that anyone can
run it again. The latest results, with the machine and commit they were measured on, are in
[`docs/benchmarks.md`](../docs/benchmarks.md).

Neither comparison is part of the library's build: each is a workspace of its own, so the
libraries compared never become lara-graph's dependencies. CI only checks that `compare`
builds and is lint-clean (`just compare-check`). The instruction counts on the Internet Computer
are a separate matter: `benches/ic` holds them and CI checks them on every push to
`main`. They are measured with one codegen unit, as a canister's wasm is often built; its
`Cargo.toml` says why.

[`cost`](#cost-one-operation-at-each-degree) compares lara-graph only with itself, to find where an
operation does more than it needs.

## `compare`: Rust graph libraries

One binary, `lara-graph-compare`, runs one library on one graph per process:

| library | what it is |
|---|---|
| `lara` | this repository's lara-graph, on the heap |
| `petgraph` | petgraph 0.8 `StableDiGraph`, the label as the edge weight; `Graph::from_edges` for the bulk build |
| `graph-builder` | graph_builder 0.4 `DirectedALGraph`, a locked `Vec` per node; removes no edges |
| `oxgraph` | oxgraph 0.4.4, a builder frozen into a CSR, one per label; takes no inserts once frozen |

The graphs have 1,000,000 nodes and 10,000,000 directed edges by default:

- `skew`: heavy-tailed degrees, sources drawn as `u²` and targets as `u³` of the node range;
- `labels`: `skew` with one of four labels on each edge;
- `power`: a Chung–Lu power-law graph, exponent 2.1, hubs scattered;
- `ring`: ten edges per node, from `i` to `i + 7919 j`.

Each run builds the graph one edge at a time and prints the memory it took, then reads label 0's
outgoing edges: one hop from 200,000 random nodes (also in batches, where the library has a
batched read), every 2-hop path from 2,000 nodes and every 3-hop path from 200 (200 and 5 on
`power`). Then it removes a tenth of the edges, in random order. A `bulk` run times the
library's own build from the whole edge list, and a `latency` run times every insert, each the
least of three replays.

```sh
cd benches/compare
./run.sh                    # all of it, 1–2 hours; tables in target/compare-<date>/tables.md
cargo run --release -- ops lara power 100000 1000000   # one run, smaller
```

`run.sh` runs three rounds, the libraries interleaved within each so that a slow spell of the
machine falls on all of them, and `table.py` keeps each figure's least time. petgraph runs once
and not on `power`: its reads and removals take minutes per run there.

## `research`: dynamic graph structures from the literature

The same driver (`harness/bench.hpp`), run over each structure's own neighbour iteration:

| structure | source | measured as |
|---|---|---|
| VCSR | CCGrid'22, [DIR-LAB/VCSR](https://github.com/DIR-LAB/VCSR) | vertex-centric PMA CSR |
| DGAP | SC'23, [DIR-LAB/DGAP](https://github.com/DIR-LAB/DGAP) | PMA CSR for persistent memory, its pool on `/dev/shm` with `PMEM_IS_PMEM_FORCE=1 PMEM_NO_FLUSH=1`, so DRAM without flushes |
| Teseo | VLDB'21, [cwida/teseo](https://github.com/cwida/teseo) | one transaction per edge |
| LiveGraph | VLDB'20, [thu-pacman/LiveGraph](https://github.com/thu-pacman/LiveGraph) | one transaction per edge, its default group commit |
| Aspen | PLDI'19, [ldhulipala/aspen](https://github.com/ldhulipala/aspen) | one batch of two per edge, serial build |
| RadixGraph | SIGMOD'26, [ForwardStar/RadixGraph](https://github.com/ForwardStar/RadixGraph) | a snapshot and a log per node, its multi-versioning off (the default); read right after the inserts, and after `CreateSnapshots` |
| `vector<vector>`, static CSR | `harness/vecvec.cpp` | baselines; the CSR is built after the inserts |

lara's side is `lara-graph-compare undirected <edges.bin>` (`compare/src/research.rs`), which
prints the same line; `weighted` after the file gives each edge a 4-byte weight.

The graphs come from `harness/gen.cpp`: Graph500's Kronecker generator and a uniform one, both
at scale 20 (1,048,576 nodes, edge factor 16), self-loops and repeated pairs dropped, shuffled.
Every structure stores them undirected, one edge at a time, on one thread. Then:

- 1-hop: the neighbours of a million random nodes;
- scan: every node's degree;
- BFS from the node of highest degree;
- PageRank: ten push iterations;
- remove: every tenth edge, one at a time, where the structure can.

Then `threads` runs of lara, RadixGraph and the static CSR build the graph on one thread and time
1-hop, a level-by-level BFS and a pull PageRank over 1, 2, 4... threads that only read.

One insert in 64 is timed for the latency distribution, so its maximum is a sample's.

```sh
cd benches/research
./build.sh    # fetch the structures at the commits measured, build them, write the graphs
./run.sh      # about two hours; tables in target/research/tables.md
```

`build.sh` lists the system packages it needs (Ubuntu 24.04) and the changes each structure
takes to build and run here:

- DGAP's pool shrinks from 512 GiB to 6 GiB, enough for scale 20.
- Teseo's sources need `-include cstdint` on newer compilers.
- LiveGraph is compiled from its two sources, as its CMake script no longer finds a current TBB.
- RadixGraph is compiled from three of its sources, without its analytics.

Teseo, LiveGraph and Aspen keep a set of edges, so the input's reverse pairs (about 2% of the
Kronecker graph's edges) count once there and twice elsewhere.

Not measured:

- Sortledton: its official repository (TUM's GitLab) was out of reach, and the one GitHub
  copy deadlocks after a few hundred inserts.
- PCSR, in the VCSR repository: it loses edges.
- GraphOne and Terrace: not tried yet (Terrace needs a Cilk compiler).

## `cost`: one operation at each degree

`benches/ic` gives the total of many operations on a few graphs. `cost` gives what a single
operation takes on a node of each degree, where a bucket changes form and work done twice shows.
It runs the graph as a Wasm module in wasmtime and counts its instructions (wasmtime's fuel: about
one an instruction, and one a byte for a bulk copy), and its memory counts the reads and writes. The
counts are exact, so one run is enough and a change of one instruction is a real one. They are not
the instructions a canister is charged, which weigh each kind differently; `benches/ic` counts
those.

- `degrees`: every operation at degrees from 1 to 60,000, with its instructions, reads, bytes read,
  writes and bytes written;
- `worst`: the mean and the worst insertion and removal in each band of degrees, with edges added in
  ascending, descending and random order;
- `search`: the sequences of steps that make a step dearest. The tables above hold what someone
  thought to measure; this looks for what nobody did.

```sh
cd benches/cost
rustup target add wasm32-unknown-unknown
./run.sh                             # both tables, in target/cost: seconds, once wasmtime is built
./run.sh target/after target/cost    # again after a change, and the lines that differ
target/runner/lara-graph-cost search \
  target/wasm32-unknown-unknown/release/lara_graph_cost.wasm 6000 1    # 6,000 sequences, seed 1: a minute
```

`search` changes sequences at random and keeps, for each step, width of value and band of degrees,
the one that made it dearest, to change further (as
[PerfFuzz](https://wcventure.github.io/FuzzingPaper/Paper/ISSTA18_PerfFuzz.pdf) does with inputs). It
prints those furthest above what the same step takes in graphs of random edges, each cut down to
what matters. One seed always prints the same. A line is a lead, not a fault: a node of 60 labels
has more to look through than one of a single label. What to look for is work that grows faster
than the graph's shape explains, or that stays after the edges behind it are gone.

## `growth`: how the cost grows with a node's edges

Each operation declares how its cost grows, such as `if d <= 1024 { d } else { log(d) }` for adding an
edge to a node of `d`. [landaulet](https://github.com/perforate-org/landaulet) counts the x86-64
instructions it takes with Valgrind, measures right beside where the storage changes, and finds the
formula. CI fails when an operation grows faster than it declares, or costs over 5% more than
`growth/costs.json` says for the same degree.

```sh
just growth-install   # once: the landaulet command
just growth           # as CI does; needs Linux with Valgrind
just growth-record    # after a change that is meant to cost more
```

The record is of the compiler that `growth/rust-toolchain.toml` pins and of Ubuntu 24.04, whose C
library is part of the count.
