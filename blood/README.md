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
| `src/edits.blood` | one edge put in or taken out where its bucket lies |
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
and ten in; `labels` has ends and four labels drawn evenly, so that most nodes keep a list of heads
beside their record. "1-hop-each" reads the nodes of "1-hop" a thousand to a call; Blood has no
prefetch to do that with, and reads a byte of each place instead. "range-tenth" and "range-half"
read a tenth and a half of the values of a property, drawn at random, per node; they were added after
the tables. The tables of 1,000,000 nodes are from before "1-hop-each" was added. "Checked" is the Rust crate built with overflow checks, which a Blood release build
always has. The loads each check the whole file, in their own way. Measured on 2026-12-25 on a
shared 4-core cloud machine, on one thread, with Blood 0.0.22 and Rust 1.100.1: a difference of a
fifth is noise.

`skew`, 100,000 nodes and 1,000,000 edges, the least of 6 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 325.4 | 325.8 | 410.4 | 1.26 |
| bulk | 88.5 | 101.8 | 78.7 | 0.89 |
| 1-hop | 107.3 | 106.5 | 132.2 | 1.23 |
| 1-hop-each | 66.1 | 68.2 | 114.2 | 1.73 |
| scan | 5.4 | 5.5 | 8.4 | 1.56 |
| 2-hop | 1369.1 | 1558.7 | 2251.7 | 1.64 |
| contains-hit | 176.3 | 177.3 | 203.2 | 1.15 |
| contains-miss | 165.0 | 177.1 | 183.5 | 1.11 |
| common | 607.8 | 644.0 | 814.8 | 1.34 |
| insert-valued | 428.7 | 432.8 | 506.4 | 1.18 |
| edge-value | 216.4 | 218.4 | 287.7 | 1.33 |
| set-property | 23.8 | 24.1 | 39.5 | 1.66 |
| get-property | 6.8 | 7.2 | 11.4 | 1.68 |
| label-nodes | 43.6 | 46.5 | 40.1 | 0.92 |
| save | 11.0 | 12.0 | 11.3 | 1.03 |
| load-checked | 92.7 | 91.0 | 113.2 | 1.22 |
| remove | 350.9 | 359.4 | 457.4 | 1.30 |
| memory, MiB | 12.3 | 12.3 | 12.4 | 1.01 |

`ring`, 100,000 nodes and 1,000,000 edges, the least of 6 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 130.9 | 126.7 | 165.1 | 1.26 |
| bulk | 71.7 | 79.1 | 64.7 | 0.90 |
| 1-hop | 122.9 | 121.0 | 132.1 | 1.07 |
| 1-hop-each | 56.6 | 58.6 | 134.6 | 2.38 |
| scan | 2.0 | 2.1 | 2.7 | 1.33 |
| 2-hop | 1072.0 | 919.9 | 1126.1 | 1.05 |
| contains-hit | 86.5 | 82.7 | 71.7 | 0.83 |
| contains-miss | 99.1 | 91.9 | 112.1 | 1.13 |
| common | 245.5 | 240.9 | 295.4 | 1.20 |
| insert-valued | 179.6 | 182.9 | 195.2 | 1.09 |
| edge-value | 149.9 | 145.3 | 134.3 | 0.90 |
| set-property | 24.2 | 25.0 | 38.0 | 1.57 |
| get-property | 7.1 | 7.6 | 10.6 | 1.48 |
| label-nodes | 43.9 | 46.1 | 40.2 | 0.92 |
| save | 13.5 | 13.3 | 12.1 | 0.90 |
| load-checked | 56.1 | 55.4 | 93.4 | 1.67 |
| remove | 184.4 | 209.3 | 209.0 | 1.13 |
| memory, MiB | 13.2 | 13.2 | 13.2 | 1.00 |

`labels`, 100,000 nodes and 1,000,000 edges, the least of 6 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 683.3 | 713.5 | 621.6 | 0.91 |
| bulk | 163.2 | 177.4 | 177.5 | 1.09 |
| 1-hop | 128.0 | 133.7 | 120.4 | 0.94 |
| 1-hop-each | 80.7 | 84.2 | 95.1 | 1.18 |
| scan | 9.4 | 10.4 | 9.5 | 1.00 |
| 2-hop | 516.7 | 562.0 | 526.6 | 1.02 |
| contains-hit | 273.9 | 260.5 | 252.6 | 0.92 |
| contains-miss | 263.3 | 253.7 | 221.6 | 0.84 |
| common | 641.2 | 636.5 | 467.5 | 0.73 |
| insert-valued | 397.0 | 402.4 | 455.7 | 1.15 |
| edge-value | 188.3 | 199.1 | 269.9 | 1.43 |
| set-property | 24.6 | 24.7 | 40.0 | 1.62 |
| get-property | 6.9 | 6.6 | 11.7 | 1.69 |
| label-nodes | 44.5 | 46.5 | 40.2 | 0.90 |
| save | 21.7 | 21.2 | 19.1 | 0.88 |
| load-checked | 300.6 | 295.3 | 180.4 | 0.60 |
| remove | 828.7 | 850.8 | 431.1 | 0.52 |
| memory, MiB | 23.2 | 23.2 | 20.9 | 0.90 |

`skew`, 1,000,000 nodes and 10,000,000 edges, the least of 4 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 465.1 | 474.3 | 532.8 | 1.15 |
| bulk | 83.0 | 94.6 | 82.3 | 0.99 |
| 1-hop | 165.1 | 180.3 | 199.5 | 1.21 |
| scan | 7.9 | 8.6 | 12.4 | 1.58 |
| 2-hop | 2897.4 | 3789.7 | 4720.2 | 1.63 |
| contains-hit | 273.8 | 280.4 | 305.0 | 1.11 |
| contains-miss | 272.5 | 276.4 | 276.4 | 1.01 |
| common | 826.2 | 838.0 | 1059.1 | 1.28 |
| insert-valued | 580.2 | 591.3 | 650.4 | 1.12 |
| edge-value | 319.9 | 315.5 | 363.4 | 1.14 |
| set-property | 20.1 | 21.1 | 34.9 | 1.74 |
| get-property | 28.0 | 28.6 | 36.5 | 1.31 |
| label-nodes | 40.5 | 38.4 | 33.9 | 0.84 |
| save | 9.4 | 12.2 | 11.3 | 1.19 |
| load-checked | 126.9 | 126.1 | 133.6 | 1.05 |
| remove | 455.6 | 477.6 | 637.5 | 1.40 |
| memory, MiB | 140.2 | 140.2 | 139.0 | 0.99 |

`ring`, 1,000,000 nodes and 10,000,000 edges, the least of 4 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 119.5 | 119.3 | 105.2 | 0.88 |
| bulk | 76.6 | 89.8 | 74.3 | 0.97 |
| 1-hop | 189.6 | 196.8 | 204.0 | 1.08 |
| scan | 2.4 | 2.3 | 2.7 | 1.15 |
| 2-hop | 2334.9 | 2319.9 | 2170.3 | 0.93 |
| contains-hit | 122.3 | 120.4 | 130.0 | 1.06 |
| contains-miss | 146.4 | 144.8 | 157.5 | 1.08 |
| common | 318.8 | 321.5 | 302.4 | 0.95 |
| insert-valued | 155.0 | 159.0 | 144.5 | 0.93 |
| edge-value | 141.0 | 139.4 | 157.0 | 1.11 |
| set-property | 19.6 | 21.2 | 34.4 | 1.75 |
| get-property | 27.9 | 26.1 | 36.1 | 1.29 |
| label-nodes | 41.4 | 39.9 | 34.5 | 0.83 |
| save | 11.9 | 11.0 | 10.9 | 0.92 |
| load-checked | 60.6 | 60.4 | 97.6 | 1.61 |
| remove | 209.7 | 235.0 | 237.1 | 1.13 |
| memory, MiB | 130.6 | 130.6 | 130.6 | 1.00 |
