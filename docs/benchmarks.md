# Benchmarks

How lara-graph compares with other graph stores: Rust graph libraries, and dynamic graph
structures from the research literature. The code that measured every figure here is in
[`benches/`](../benches/README.md), which also says what each run does and how to run it again.

These are figures from one machine on one day. They age as the code changes, and a cloud machine
varies by tens of percent between runs, so compare figures within a table, not across tables or
with other runs. Wins and losses are both shown.

## Rust graph libraries

Measured 2026-12-25 with `benches/compare/run.sh` on lara-graph `1c3a753`, on a cloud
machine with 4 cores of an Intel Xeon at 2.3 GHz and 15 GiB, Linux 6.18. Each figure is the least
of six interleaved rounds (petgraph: one round, and none on `power`). Graphs have
1,000,000 nodes and 10,000,000 directed edges; reads are of one label, outgoing. Times are ns;
memory is the growth of the resident set while building, in MiB.

### `skew` (heavy-tailed degrees)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 184 | 172 | 54 | 1583 |
| 1-hop in batches, per node | 80 | – | – | – |
| 2-hop, per start | 2382 | 3359 | 1013 | 165334 |
| 3-hop, per path | 0.8 | 1.3 | 0.4 | 85 |
| insert one by one, per edge | 452 | 224 | – | 34 |
| bulk build, per edge | 119 | 51 | 39 (append + freeze) | 18 |
| remove, per edge | 726 | – | – | 90912 |
| memory, MiB | 125 | 340 | 157 | 202 |

### `labels` (`skew` with four labels)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 196 | 191 | 36 | 1810 |
| 1-hop in batches, per node | 136 | – | – | – |
| 2-hop, per start | 885 | 1419 | 185 | 39578 |
| 3-hop, per path | 3.4 | 8.8 | 0.8 | 277 |
| insert one by one, per edge | 717 | 218 | – | 28 |
| bulk build, per edge | 164 | 56 | 38 (append + freeze) | 19 |
| remove, per edge | 1080 | – | – | 67940 |
| memory, MiB | 176 | 340 | 176 | 202 |

### `power` (power law, exponent 2.1)

| | lara | graph-builder | oxgraph |
|---|---|---|---|
| 1-hop, per node | 134 | 138 | 50 |
| 1-hop in batches, per node | 77 | – | – |
| 2-hop, per start | 25589 | 61397 | 20465 |
| 3-hop, per path | 0.1 | 0.6 | 0.2 |
| insert one by one, per edge | 469 | 179 | – |
| bulk build, per edge | 120 | 64 | 35 (append + freeze) |
| remove, per edge | 1076 | – | – |
| memory, MiB | 120 | 316 | 168 |

### `ring` (ten edges per node)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 198 | 183 | 54 | 703 |
| 1-hop in batches, per node | 88 | – | – | – |
| 2-hop, per start | 2361 | 1985 | 531 | 7443 |
| 3-hop, per path | 7.5 | 6.8 | 2.3 | 26 |
| insert one by one, per edge | 106 | 69 | – | 17 |
| bulk build, per edge | 109 | 41 | 23 (append + freeze) | 11 |
| remove, per edge | 668 | – | – | 492 |
| memory, MiB | 123 | 352 | 157 | 202 |

### Insert latency, ns

Every insert timed, each the least of three replays, and each figure the lesser of two runs;
lara on a heap reserved up front, so that growing the memory never copies it.

| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |
|---|---|---|---|---|---|---|---|
| labels | graph-builder | 386 | 353 | 770 | 1839 | 4795 | 224531 |
| labels | lara | 697 | 693 | 1145 | 1383 | 26275 | 35761 |
| labels | petgraph | 113 | 135 | 211 | 1327 | 1492 | 433590 |
| power | graph-builder | 299 | 316 | 631 | 1263 | 5365 | 903837 |
| power | lara | 501 | 460 | 1118 | 4113 | 6718 | 35357 |
| power | petgraph | 92 | 66 | 197 | 1297 | 1459 | 440305 |
| ring | graph-builder | 62 | 48 | 119 | 207 | 314 | 2596 |
| ring | lara | 116 | 115 | 157 | 466 | 1364 | 32358 |
| ring | petgraph | 33 | 28 | 29 | 1094 | 1224 | 428368 |
| skew | graph-builder | 386 | 353 | 765 | 1876 | 4868 | 224592 |
| skew | lara | 490 | 468 | 866 | 1362 | 23593 | 39020 |
| skew | petgraph | 108 | 75 | 209 | 1345 | 1512 | 432404 |

### Reading

- **Against the other stores that take updates, lara reads fast and is small.** One hop by node
  is on par with graph_builder's vector per node: level on `power`, and on `labels`, where
  graph_builder filters every edge by its label, and 1.1 times slower on `skew` and `ring`.
  Multi-hop reads are faster on the skewed graphs, 2-hop 1.4–2.4 times and 3-hop 1.6–4.2 times,
  and 1.1–1.2 times slower on `ring`. lara takes 1.9–2.9 times less memory than graph_builder and
  1.1–1.6 times less than petgraph, whose one-hop reads are 3.6–9.2 times slower.
- **A frozen CSR (oxgraph) reads 2.7–5.4 times faster** than lara node by node at one hop, and
  takes no inserts or removals: changing it means building it again. lara's batched read narrows
  the gap to 1.5–3.7 times. At 3-hop on `power` lara is 1.3 times faster. lara is smaller than
  oxgraph on three graphs and level with it on `labels`.
- **Inserts are where lara loses.** One at a time it is 1.5–3.3 times slower than graph_builder
  and far slower than petgraph, which appends to an edge list. Building from the whole edge list
  is 1.9–2.9 times slower than graph_builder's build. The cost buys the sorted buckets that the
  read and memory figures come from.
- **The slowest inserts are short.** lara's worst insert is 32–39 µs on every graph, where
  petgraph and graph_builder reach 0.22–0.90 ms on the skewed graphs when a vector doubles.
  lara's weak point is its p99.9 on `power`, 4.1 µs against graph_builder's 1.3 µs: a hub leaf
  merges its tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour. Its
  p99 there is 1.1 µs against 0.6 µs.

## Research structures

Measured 2026-12-25 with `benches/research/run.sh` on lara-graph `1c3a753`, on a cloud
machine with 4 cores of an Intel Xeon at 2.3 GHz and 15 GiB, Linux 6.18. Every structure stores the
graph undirected, one edge at a time, on one thread, each in its own transaction where it has
transactions; then it is read, and a tenth of the edges are removed one at a time (VCSR and DGAP
have no removal). Memory is the resident set's growth over the inserts, per undirected edge. The
latency percentiles come from one insert in 64, so the true maximum can be higher. Each figure is
the least of six rounds; Aspen, Teseo and LiveGraph ran once, a few hours before the others.

RadixGraph has two rows because its reads depend on when they come: right after the inserts,
when part of every node's edges is still in its log, and after `CreateSnapshots` has merged the
logs with writes paused, as its README advises before a read-heavy phase. Its inserts are the same
code in both, so the two rows also show how far one figure strays. Its edges carry a 4-byte
weight, as lara's do in the second lara row.

### Graph500, scale 20 (1,048,576 nodes, 16,084,507 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 47 | 167 | 652 | 36.6 | 44 | 14.1 | 56 | 0.19 | 178 | 1453 | 1093 |
| csr(static) | 14 | 28 | 42 | 3.5 | 48128 | 16.1 | 46 | 0.03 | 175 | 751 | – |
| lara | 528 | 508 | 3121 | 35.4 | 78 | 13.6 | 134 | 0.63 | 145 | 1804 | 928 |
| lara (4-byte weights) | 736 | 732 | 3100 | 37.3 | 98 | 23.2 | 182 | 0.63 | 188 | 2043 | 1242 |
| vcsr | 230 | 244 | 1115 | 37.5 | 300730 | 64.4 | 99 | 0.21 | 208 | 1366 | – |
| dgap | 520 | 693 | 1149 | 41.1 | 200 | 40.8 | 180 | 0.74 | 204 | 1287 | – |
| radixgraph | 338 | 530 | 1235 | 36.2 | 60 | 36.8 | 580 | 11.20 | 603 | 5065 | 403 |
| radixgraph (compacted) | 335 | 527 | 1236 | 36.1 | 75 | 36.8 | 107 | 0.65 | 294 | 2485 | 319 |
| aspen | 7673 | 7274 | 23150 | 58.7 | 424 | 16.7 | 1633 | 11.59 | 1270 | 6562 | 10514 |
| teseo | 4280 | 3159 | 16113 | 2753.0 | 6572 | 117.4 | 1620 | 24.81 | 1221 | 8634 | 3018 |
| livegraph | 32105 | 26866 | 80799 | 238.1 | 839 | 135.7 | 519 | 12.86 | 522 | 6167 | 42570 |

### Uniform, scale 20 (1,048,576 nodes, 16,777,090 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 100 | 277 | 1042 | 40.6 | 155 | 16.6 | 104 | 0.11 | 346 | 1907 | 274 |
| csr(static) | 14 | 28 | 41 | 0.3 | 51215 | 16.1 | 74 | 0.03 | 398 | 1020 | – |
| lara | 471 | 497 | 884 | 33.0 | 49 | 16.2 | 232 | 0.56 | 448 | 3643 | 404 |
| lara (4-byte weights) | 574 | 620 | 1116 | 34.2 | 117 | 30.1 | 236 | 0.52 | 456 | 3700 | 663 |
| vcsr | 341 | 366 | 1430 | 39.7 | 6450 | 77.2 | 165 | 0.15 | 429 | 1885 | – |
| dgap | 512 | 783 | 1175 | 26.2 | 145123 | 39.1 | 300 | 0.91 | 477 | 1857 | – |
| radixgraph | 455 | 731 | 1737 | 38.4 | 113 | 44.7 | 878 | 18.38 | 1091 | 8253 | 471 |
| radixgraph (compacted) | 452 | 721 | 1717 | 39.7 | 58 | 44.7 | 235 | 0.66 | 753 | 3838 | 423 |
| aspen | 8194 | 8046 | 29698 | 89.1 | 632 | 24.5 | 2156 | 18.65 | 2716 | 11381 | 10664 |
| teseo | 4042 | 3159 | 5993 | 2340.9 | 18092 | 121.9 | 1549 | 22.42 | 2042 | 9587 | 3754 |
| livegraph | 32470 | 27418 | 82807 | 266.0 | 36673 | 136.4 | 1246 | 35.24 | 1477 | 13144 | 33316 |

lara also ran PageRank reading 256 nodes per call (`neighbors_each`), which prefetches across
nodes: 1443 ms on Graph500 and 1982 ms on uniform, against 1804 and 3643 ms node by node; with
weights 1558 and 2114 ms. Merging RadixGraph's logs took 412 and 856 ms, and left 48.2 and 53.8
bytes per edge resident.

### Up to 65,536 nodes

A graph whose nodes all have ids below 65,536 is stored with 2 bytes per neighbour instead of 4.
The same run on graphs of 65,536 nodes, `SCALE=16`, six rounds; Aspen, Teseo and LiveGraph once.

Graph500, scale 16 (65,536 nodes, 955,306 undirected edges):

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 25 | 64 | 352 | 5.1 | 36 | 15.2 | 29 | 0.15 | 4 | 25 | 275 |
| csr(static) | 12 | 28 | 41 | 1420.2 | 3045 | 16.4 | 23 | 0.06 | 3 | 20 | – |
| lara | 232 | 239 | 536 | 24.8 | 32 | 13.2 | 44 | 0.49 | 4 | 32 | 296 |
| lara (4-byte weights) | 332 | 331 | 763 | 36.5 | 38 | 25.3 | 59 | 0.53 | 4 | 38 | 471 |
| vcsr | 145 | 85 | 690 | 34.6 | 281 | 70.0 | 43 | 0.13 | 4 | 27 | – |
| dgap | 497 | 549 | 944 | 35.7 | 2128 | 66.5 | 51 | 0.79 | 4 | 24 | – |
| radixgraph | 127 | 183 | 668 | 23.5 | 35 | 36.8 | 399 | 10.38 | 30 | 220 | 203 |
| radixgraph (compacted) | 120 | 174 | 640 | 16.4 | 33 | 36.8 | 47 | 0.33 | 6 | 41 | 107 |
| aspen | 4405 | 4080 | 12648 | 79.3 | 81 | 212.0 | 500 | 7.73 | 25 | 196 | 5671 |
| teseo | 3913 | 2074 | 33074 | 819.3 | 2214 | 522.3 | 1180 | 25.01 | 60 | 424 | 1967 |
| livegraph | 29615 | 24510 | 75844 | 179.6 | 362 | 154.6 | 469 | 17.82 | 34 | 357 | 34007 |

Uniform, scale 16 (65,536 nodes, 1,048,449 undirected edges):

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 43 | 97 | 446 | 29.5 | 35 | 16.7 | 34 | 0.08 | 6 | 31 | 104 |
| csr(static) | 11 | 28 | 38 | 1205.4 | 2775 | 16.4 | 25 | 0.06 | 6 | 22 | – |
| lara | 181 | 196 | 449 | 24.1 | 26 | 13.7 | 57 | 0.33 | 7 | 53 | 207 |
| lara (4-byte weights) | 274 | 267 | 700 | 30.4 | 31 | 26.2 | 75 | 0.32 | 8 | 69 | 325 |
| vcsr | 176 | 132 | 598 | 11.2 | 160 | 75.4 | 58 | 0.05 | 8 | 40 | – |
| dgap | 477 | 609 | 911 | 21.4 | 22 | 60.6 | 79 | 0.88 | 7 | 26 | – |
| radixgraph | 189 | 241 | 1030 | 34.0 | 35 | 45.3 | 599 | 14.82 | 47 | 310 | 230 |
| radixgraph (compacted) | 188 | 254 | 1031 | 6.0 | 22 | 45.3 | 75 | 0.25 | 13 | 81 | 160 |
| aspen | 2719 | 2632 | 4158 | 134.8 | 237 | 193.2 | 367 | 6.39 | 32 | 166 | 3170 |
| teseo | 3488 | 2006 | 36478 | 702.8 | 1789 | 406.6 | 1278 | 7.59 | 90 | 162 | 2610 |
| livegraph | 29788 | 26164 | 79663 | 224.8 | 436 | 144.6 | 904 | 25.33 | 52 | 546 | 30184 |

PageRank reading 256 nodes per call took lara 42 and 44 ms, 42 and 47 ms with weights: slower
than node by node on Graph500 and faster on uniform. Merging RadixGraph's logs took 20 and 39 ms,
and left 50.9 and 54.4 bytes per edge resident.

### Reads over several threads

The same graphs, each built on one thread and then read by several with no write running. BFS
goes level by level and PageRank pulls, so these are not the algorithms of the tables above.
Each figure is the least of three rounds in one process. The machine has four cores, so nothing
here says how any of them fares on more.

Graph500:

| library | 1-hop ns, 1 thr. | 1-hop ns, 2 thr. | 1-hop ns, 4 thr. | BFS ms, 1 thr. | BFS ms, 2 thr. | BFS ms, 4 thr. | PR×10 ms, 1 thr. | PR×10 ms, 2 thr. | PR×10 ms, 4 thr. |
|---|---|---|---|---|---|---|---|---|---|
| csr(static) | 51 | 27 | 19 | 188 | 118 | 65 | 878 | 480 | 328 |
| lara | 160 | 92 | 43 | 230 | 143 | 63 | 2745 | 1348 | 664 |
| lara (4-byte weights) | 204 | 96 | 51 | 263 | 127 | 66 | 2943 | 1459 | 690 |
| radixgraph | 618 | 350 | 179 | 626 | 324 | 194 | 4780 | 2435 | 1409 |
| radixgraph (compacted) | 128 | 74 | 40 | 335 | 200 | 105 | 2189 | 1107 | 632 |

Uniform:

| library | 1-hop ns, 1 thr. | 1-hop ns, 2 thr. | 1-hop ns, 4 thr. | BFS ms, 1 thr. | BFS ms, 2 thr. | BFS ms, 4 thr. | PR×10 ms, 1 thr. | PR×10 ms, 2 thr. | PR×10 ms, 4 thr. |
|---|---|---|---|---|---|---|---|---|---|
| csr(static) | 86 | 41 | 26 | 352 | 146 | 100 | 1182 | 602 | 345 |
| lara | 238 | 120 | 59 | 440 | 232 | 110 | 3981 | 2060 | 1025 |
| lara (4-byte weights) | 249 | 144 | 70 | 488 | 299 | 124 | 5006 | 2295 | 1187 |
| radixgraph | 1035 | 478 | 233 | 1448 | 599 | 297 | 9203 | 4694 | 2251 |
| radixgraph (compacted) | 241 | 115 | 63 | 664 | 313 | 175 | 2696 | 1553 | 690 |

### Reading

- **Memory: lara is the smallest of the structures that take updates,** at 13.6–16.2 bytes per
  undirected edge, both directions stored: as small as a vector per node, 2.4–4.8 times smaller
  than VCSR and DGAP, and 7.5–10 times smaller than Teseo and LiveGraph. With a 4-byte weight on
  each edge it takes 23.2–30.1 bytes, 1.5–1.6 times less than RadixGraph, which stores the same.
- **Against RadixGraph, lara loses on writes to skewed graphs** and wins on memory and on reads
  that come between writes:
  - Insert: RadixGraph is 1.6 times faster on Graph500, 2.2 times with weights on both sides. On
    uniform the two are level, and with weights RadixGraph is 1.3 times faster. Its p99 is 2.5
    times lower on Graph500 (1.2 against 3.1 µs) and lara's 1.9–2.0 times lower on uniform.
  - Remove: RadixGraph is 2.3–2.9 times faster on Graph500, and lara 1.1–1.2 times faster on
    uniform; with weights RadixGraph is 3.1–3.9 and 1.4–1.6 times faster. It appends a mark to the
    log and does not look for the edge, nor say whether there was one; lara finds the edge and
    takes it out of a sorted list.
  - Reads right after the inserts: lara, with weights or without, is 3.2–4.3 times faster at
    1-hop, 2.4–4.2 times at BFS and 2.2–2.8 times at PageRank, and scans 18–35 times faster.
    RadixGraph checks every neighbour against a bitmap there, to drop entries that a later one
    replaced.
  - Reads after merging every log: RadixGraph's 1-hop is 1.3 times faster on Graph500 (1.7 times
    against lara with weights) and level on uniform, for its neighbours lie in one array per node.
    lara's BFS is 1.7–2.0 times faster. PageRank node by node is 1.4 times faster in lara on
    Graph500 and level on uniform, and lara's batched read is 1.7–1.9 times faster than
    RadixGraph's.
- **Reads scale alike over four threads.** lara's run 3.6–4.3 times as fast as on one thread, and
  RadixGraph's 3.2–4.9 times; more than four times is the spread between runs. At four threads
  lara without weights is 2.1–4.2 times faster than RadixGraph with its logs unmerged. With them
  merged, the two are within 8% at 1-hop, PageRank is level on Graph500 and 1.5 times faster in
  RadixGraph on uniform, and lara is 1.6–1.7 times faster at BFS.
- **Against the transactional structures, lara wins every column.** Teseo, LiveGraph and Aspen
  pay for a transaction or a new version per edge: 4.0–32 µs per insert, against lara's 0.5 µs.
  Their removals are 3.3–82 times slower, 1-hop reads 3.9–12 times, BFS 3.3–8.8 times and
  PageRank 2.6–4.8 times. Their papers, and RadixGraph's, report updates over many threads, which
  this does not measure.
- **Against the packed-memory-array CSRs (VCSR, DGAP), lara loses on raw speed** and wins on
  memory and worst cases:
  - Mean insert: VCSR is 2.3 times faster on Graph500 and 1.4 times on uniform; DGAP is level
    with lara on Graph500 and 1.1 times slower on uniform.
  - 1-hop: VCSR is 1.4 times faster, and DGAP 1.3 times slower than lara.
  - BFS: lara is 1.4 times faster than both on Graph500, and within 6% of them on uniform.
  - PageRank node by node: both are 1.3–2.0 times faster. Against lara's batched read they are up
    to 1.1 times faster.
  - Worst insert: VCSR stops for 301 ms on Graph500 and DGAP for 145 ms on uniform, when they
    rebuild or resize the whole array. lara's worst sampled insert is 0.1 ms.
  - lara's p99 insert on Graph500 (3.1 µs) is worse than theirs (1.1 µs): a hub leaf merges its
    tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour.
- **Up to 65,536 nodes, lara is smaller than a vector per node,** at 13.2–13.7 bytes per edge
  against 15.2–16.7. That is 4.4–5.5 times less than VCSR and DGAP and 2.8–3.3 times less than
  RadixGraph; with weights, 1.5–1.7 times less than RadixGraph. The order of the rest is close to
  that of the large graphs. RadixGraph still inserts 1.8–1.9 times faster on Graph500, and on
  uniform the two are level. VCSR's 1-hop is level with lara's here, and lara's 1-hop is 1.1–1.3
  times faster than RadixGraph's with its logs merged.
- **Not every structure counts a repeated edge alike.** Teseo, LiveGraph and Aspen keep a set of
  edges, so the input's reverse pairs count once in them and twice in the others: about 2% of
  Graph500's edges. RadixGraph expects no repeats: it keeps both copies when it merges a log of
  inserts alone, and drops some when it reads one, so its reads right after the inserts see 1%
  fewer edges there.
