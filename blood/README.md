# lara, in Blood

LARA written again in [Blood](https://blood-lang.org/), beside the Rust crate and apart from it: a
labeled multigraph on paged memory, with values on edges, labels and properties on nodes, and hubs
split into sorted 4 KiB leaves. It keeps the Rust crate's
[persistent layout](../README.md#persistent-layout), version 1, so that each opens, changes and
saves the other's files.

**Status**: an experiment. Blood is itself in an early alpha; this is written for its version 0.0.22,
which `package.blood` names.

```blood
const FOLLOWS: lara.EdgeLabel<()> = lara.EdgeLabel { id: 0 }
const ROAD: lara.EdgeLabel<u32> = lara.EdgeLabel { id: 1 }

let g = lara.Graph.new()
let alice = g.add_node()?
let bob = g.add_node()?
g.add_edge(alice, bob, FOLLOWS)?
g.add_edge_with_value(alice, bob, ROAD, 120u32)?

assert g.neighbors(alice, FOLLOWS, .Outgoing).len() == 1
assert g.edge_value(alice, bob, ROAD)? == .Some(120u32)
g.save("graph.lara")?
```

## What is here

| file | holds |
|---|---|
| `src/store.blood` | the memory: pages, extents of fourteen sizes, the table of nodes |
| `src/head.blood`, `src/record.blood` | a bucket's head, and a node's record of heads |
| `src/bucket.blood`, `src/hub.blood` | a bucket's edges, inline, in an array or in a hub |
| `src/labels.blood`, `src/value.blood` | what each label's values are, and the types they can have |
| `src/graph.blood`, `src/node_labels.blood`, `src/properties.blood` | the graph's operations |
| `src/check.blood` | opening bytes, checked through, and saving |
| `src/tool.blood`, `src/bench.blood`, `interop/` | the checks and the benchmark against the Rust crate |

What the Rust crate has and this does not: the Verus proofs, memories other than the heap (mapped
files, stable memory), 128-bit values other than as bytes, deletion of a node in steps, adding a
batch of edges to a graph that has some already, and the `petgraph` feature.

## Check it

```sh
blood check
blood test                       # against a model, on damaged files, and on the Rust crate's fixture
interop/run.sh [ROUNDS] [STEPS]  # hands files between the two and compares all that they hold
interop/bench.sh [NODES] [EDGES] [ROUNDS]
```

CI runs none of these yet.

## Beside the Rust crate

`interop/bench.sh` gives both the same graph and the same work, one process each, and checks that
their answers are the same. `skew` has heavy-tailed degrees; in `ring` every node has ten edges out
and ten in. "Checked" is the Rust crate built with overflow checks, which a Blood release build
always has. The loads each check the whole file, in their own way. Measured on 2026-12-25 on a
shared 4-core cloud machine, on one thread, with Blood 0.0.22 and Rust 1.100.1: a difference of a
tenth is noise.

`skew`, 100,000 nodes and 1,000,000 edges, the least of 5 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 257.9 | 254.9 | 400.1 | 1.55 |
| bulk | 85.9 | 102.4 | 71.4 | 0.83 |
| 1-hop | 78.3 | 85.9 | 108.8 | 1.39 |
| scan | 4.3 | 4.3 | 6.7 | 1.57 |
| 2-hop | 848.4 | 1116.2 | 1631.0 | 1.92 |
| contains-hit | 113.6 | 114.7 | 149.4 | 1.31 |
| contains-miss | 106.4 | 105.7 | 138.7 | 1.30 |
| common | 501.9 | 519.2 | 600.8 | 1.20 |
| insert-valued | 341.0 | 348.0 | 486.3 | 1.43 |
| edge-value | 143.7 | 151.9 | 189.6 | 1.32 |
| set-property | 19.3 | 20.6 | 35.3 | 1.83 |
| get-property | 6.0 | 6.0 | 9.4 | 1.57 |
| label-nodes | 40.1 | 39.0 | 34.2 | 0.85 |
| save | 8.6 | 11.1 | 10.7 | 1.25 |
| load-checked | 83.3 | 81.0 | 99.1 | 1.19 |
| remove | 328.4 | 329.2 | 518.5 | 1.58 |
| memory, MiB | 12.3 | 12.3 | 12.9 | 1.05 |

`ring`, 100,000 nodes and 1,000,000 edges, the least of 5 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 128.0 | 136.8 | 207.7 | 1.62 |
| bulk | 71.5 | 82.1 | 59.5 | 0.83 |
| 1-hop | 101.3 | 84.8 | 92.3 | 0.91 |
| scan | 1.9 | 1.7 | 2.4 | 1.29 |
| 2-hop | 629.6 | 627.5 | 673.7 | 1.07 |
| contains-hit | 60.9 | 62.0 | 61.5 | 1.01 |
| contains-miss | 59.9 | 59.4 | 95.3 | 1.59 |
| common | 191.7 | 187.1 | 187.6 | 0.98 |
| insert-valued | 166.5 | 172.0 | 270.4 | 1.62 |
| edge-value | 78.5 | 80.5 | 97.0 | 1.24 |
| set-property | 19.7 | 21.0 | 35.4 | 1.80 |
| get-property | 5.8 | 5.8 | 9.1 | 1.56 |
| label-nodes | 39.3 | 37.9 | 33.6 | 0.86 |
| save | 12.4 | 13.0 | 11.3 | 0.91 |
| load-checked | 56.8 | 54.3 | 84.9 | 1.50 |
| remove | 192.3 | 216.6 | 173.1 | 0.90 |
| memory, MiB | 13.2 | 13.2 | 13.2 | 1.00 |

`skew`, 1,000,000 nodes and 10,000,000 edges, the least of 2 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 441.1 | 437.1 | 680.1 | 1.54 |
| bulk | 79.9 | 86.4 | 79.4 | 0.99 |
| 1-hop | 155.7 | 164.5 | 197.7 | 1.27 |
| scan | 7.3 | 7.3 | 11.5 | 1.58 |
| 2-hop | 2613.6 | 3279.7 | 4521.8 | 1.73 |
| contains-hit | 253.9 | 248.0 | 283.2 | 1.12 |
| contains-miss | 237.4 | 233.4 | 262.2 | 1.10 |
| common | 780.8 | 801.2 | 914.5 | 1.17 |
| insert-valued | 562.5 | 555.1 | 804.1 | 1.43 |
| edge-value | 293.6 | 296.6 | 352.6 | 1.20 |
| set-property | 19.5 | 21.2 | 34.9 | 1.79 |
| get-property | 25.8 | 25.8 | 35.2 | 1.36 |
| label-nodes | 39.6 | 39.4 | 33.9 | 0.85 |
| save | 8.7 | 11.3 | 10.6 | 1.22 |
| load-checked | 117.2 | 121.7 | 121.4 | 1.04 |
| remove | 431.2 | 480.1 | 834.5 | 1.94 |
| memory, MiB | 140.2 | 140.2 | 135.8 | 0.97 |

`ring`, 1,000,000 nodes and 10,000,000 edges, the least of 2 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 129.5 | 133.8 | 202.1 | 1.56 |
| bulk | 76.0 | 85.7 | 71.8 | 0.94 |
| 1-hop | 174.1 | 179.6 | 198.4 | 1.14 |
| scan | 2.3 | 2.2 | 2.7 | 1.19 |
| 2-hop | 2016.1 | 1986.1 | 2125.4 | 1.05 |
| contains-hit | 109.3 | 109.9 | 121.2 | 1.11 |
| contains-miss | 133.2 | 130.6 | 150.8 | 1.13 |
| common | 310.7 | 294.8 | 271.2 | 0.87 |
| insert-valued | 164.8 | 165.8 | 273.4 | 1.66 |
| edge-value | 133.3 | 130.3 | 147.7 | 1.11 |
| set-property | 19.5 | 21.1 | 34.8 | 1.78 |
| get-property | 28.0 | 26.7 | 35.3 | 1.26 |
| label-nodes | 40.3 | 39.1 | 33.6 | 0.83 |
| save | 11.0 | 10.6 | 10.2 | 0.93 |
| load-checked | 59.2 | 58.8 | 93.3 | 1.58 |
| remove | 242.3 | 253.7 | 214.6 | 0.89 |
| memory, MiB | 130.6 | 130.6 | 130.6 | 1.00 |
