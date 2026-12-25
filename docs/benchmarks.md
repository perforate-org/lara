# Benchmarks

How lara-graph compares with other graph stores: Rust graph libraries, and dynamic graph
structures from the research literature. The code that measured every figure here is in
[`benches/`](../benches/README.md), which also says what each run does and how to run it again.

These are figures from one machine on one day. They age as the code changes, and a cloud machine
varies by tens of percent between runs, so compare figures within a table, not across tables or
with other runs. Wins and losses are both shown.

## Rust graph libraries

Measured 2026-12-24 and 25 with `benches/compare/run.sh` on lara-graph `0bf160c`, on a cloud
machine with 4 cores of an Intel Xeon at 2.3 GHz and 15 GiB, Linux 6.18. Each figure is the least
of six interleaved rounds in two runs (petgraph: four rounds, and none on `power`). Graphs have
1,000,000 nodes and 10,000,000 directed edges; reads are of one label, outgoing. Times are ns;
memory is the growth of the resident set while building, in MiB.

### `skew` (heavy-tailed degrees)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 199 | 216 | 68 | 1629 |
| 1-hop in batches, per node | 89 | – | – | – |
| 2-hop, per start | 2623 | 4137 | 1175 | 172070 |
| 3-hop, per path | 0.8 | 1.7 | 0.5 | 91 |
| insert one by one, per edge | 477 | 303 | – | 26 |
| bulk build, per edge | 115 | 67 | 45 (append + freeze) | 16 |
| remove, per edge | 786 | – | – | 84591 |
| memory, MiB | 125 | 340 | 157 | 202 |

### `labels` (`skew` with four labels)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 202 | 201 | 37 | 1815 |
| 1-hop in batches, per node | 133 | – | – | – |
| 2-hop, per start | 886 | 1660 | 207 | 40177 |
| 3-hop, per path | 3.4 | 9.6 | 0.8 | 295 |
| insert one by one, per edge | 815 | 240 | – | 24 |
| bulk build, per edge | 183 | 57 | 38 (append + freeze) | 17 |
| remove, per edge | 1272 | – | – | 92655 |
| memory, MiB | 176 | 340 | 176 | 202 |

### `power` (power law, exponent 2.1)

| | lara | graph-builder | oxgraph |
|---|---|---|---|
| 1-hop, per node | 164 | 153 | 47 |
| 1-hop in batches, per node | 75 | – | – |
| 2-hop, per start | 34056 | 64935 | 19728 |
| 3-hop, per path | 0.2 | 0.6 | 0.2 |
| insert one by one, per edge | 585 | 189 | – |
| bulk build, per edge | 114 | 75 | 34 (append + freeze) |
| remove, per edge | 1363 | – | – |
| memory, MiB | 120 | 316 | 168 |

### `ring` (ten edges per node)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 193 | 178 | 58 | 732 |
| 1-hop in batches, per node | 80 | – | – | – |
| 2-hop, per start | 2248 | 2183 | 558 | 7846 |
| 3-hop, per path | 6.8 | 6.9 | 2.4 | 27 |
| insert one by one, per edge | 108 | 68 | – | 14 |
| bulk build, per edge | 105 | 42 | 21 (append + freeze) | 9 |
| remove, per edge | 694 | – | – | 531 |
| memory, MiB | 123 | 352 | 157 | 202 |

### Insert latency, ns

Every insert timed, each the least of three replays, and each figure the lesser of the two runs;
lara on a heap reserved up front, so that growing the memory never copies it.

| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |
|---|---|---|---|---|---|---|---|
| skew | lara | 518 | 495 | 913 | 1501 | 16803 | 38283 |
| skew | graph-builder | 379 | 347 | 751 | 1773 | 4732 | 153966 |
| skew | petgraph | 115 | 131 | 229 | 308 | 391 | 488117 |
| labels | lara | 738 | 731 | 1249 | 1520 | 20046 | 39463 |
| labels | graph-builder | 376 | 346 | 738 | 1569 | 4421 | 137896 |
| labels | petgraph | 115 | 129 | 230 | 315 | 399 | 477591 |
| power | lara | 571 | 530 | 1277 | 4404 | 7305 | 33306 |
| power | graph-builder | 343 | 343 | 758 | 1273 | 5748 | 763222 |
| power | petgraph | 94 | 68 | 210 | 290 | 387 | 477712 |
| ring | lara | 119 | 118 | 155 | 477 | 1384 | 29506 |
| ring | graph-builder | 62 | 48 | 168 | 216 | 297 | 3707 |
| ring | petgraph | 29 | 28 | 29 | 40 | 41 | 436967 |

### Reading

- **Against the other stores that take updates, lara reads fast and is small.** One hop by node
  is on par with graph_builder's vector per node: 1.1 times faster on `skew`, level on `labels`,
  where graph_builder filters every edge by its label, and 1.1 times slower on `power` and
  `ring`. Multi-hop reads are faster on the skewed graphs, 2-hop 1.6–1.9 times and 3-hop 2.0–3.5
  times, and level on `ring`. lara takes 1.9–2.9 times less memory than graph_builder and 1.1–1.6
  times less than petgraph, whose one-hop reads are 3.8–9.0 times slower.
- **A frozen CSR (oxgraph) reads 2.9–5.5 times faster** than lara node by node at one hop, and
  takes no inserts or removals: changing it means building it again. lara's batched read narrows
  the gap to 1.3–3.6 times. At 3-hop on `power` the two are level. lara is smaller than oxgraph
  on three graphs and level with it on `labels`.
- **Inserts are where lara loses.** One at a time it is 1.6–3.4 times slower than graph_builder
  and far slower than petgraph, which appends to an edge list. Building from the whole edge list
  is 1.5–3.2 times slower than graph_builder's build. The cost buys the sorted buckets that the
  read and memory figures come from.
- **The slowest inserts are short.** lara's worst insert is 30–39 µs on every graph, where
  petgraph and graph_builder reach 0.14–0.76 ms on the skewed graphs when a vector doubles.
  lara's weak point is its p99.9 on `power`, 4.4 µs against graph_builder's 1.3 µs: a hub leaf
  merges its tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour. Its
  p99 there is 1.3 µs against 0.8 µs.

## Research structures

Measured 2026-12-24 and 25 with `benches/research/run.sh` on lara-graph `0bf160c`, on a cloud
machine with 4 cores of an Intel Xeon at 2.3 GHz and 15 GiB, Linux 6.18. Every structure stores the graph
undirected, one edge at a time, on one thread, each in its own transaction where it has
transactions; then it is read, and a tenth of the edges are removed one at a time (VCSR and DGAP
have no removal). Memory is the resident set's growth over the inserts, per undirected edge. The
latency percentiles come from one insert in 64, so the true maximum can be higher. Each figure is
the least of six rounds; Aspen, Teseo and LiveGraph ran once.

RadixGraph has two rows because its reads depend on when they come: right after the inserts,
when part of every node's edges is still in its log, and after `CreateSnapshots` has merged the
logs with writes paused, as its README advises before a read-heavy phase. Its inserts are the same
code in both, so the two rows also show how far one figure strays. Its edges carry a 4-byte
weight, as lara's do in the second lara row.

### Graph500, scale 20 (1,048,576 nodes, 16,084,507 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 55 | 205 | 772 | 39.2 | 54 | 14.1 | 65 | 0.20 | 194 | 1781 | 1515 |
| csr(static) | 11 | 27 | 41 | 0.3 | 42336 | 16.1 | 48 | 0.03 | 187 | 808 | – |
| lara | 636 | 635 | 3278 | 34.1 | 107 | 13.6 | 165 | 0.63 | 200 | 2173 | 1294 |
| lara (4-byte weights) | 1084 | 1060 | 3694 | 44.9 | 91 | 23.2 | 204 | 0.68 | 242 | 2579 | 1548 |
| vcsr | 262 | 281 | 1236 | 39.1 | 276316 | 64.4 | 105 | 0.20 | 228 | 1564 | – |
| dgap | 533 | 730 | 1242 | 34.2 | 211 | 40.8 | 201 | 0.78 | 217 | 1357 | – |
| radixgraph | 400 | 667 | 1397 | 39.3 | 77 | 36.8 | 638 | 12.09 | 654 | 5406 | 386 |
| radixgraph (compacted) | 375 | 611 | 1338 | 38.9 | 116 | 36.8 | 120 | 0.70 | 329 | 2693 | 380 |
| aspen | 7673 | 7274 | 23150 | 58.7 | 424 | 16.7 | 1633 | 11.59 | 1270 | 6562 | 10514 |
| teseo | 4280 | 3159 | 16113 | 2753.0 | 6572 | 117.4 | 1620 | 24.81 | 1221 | 8634 | 3018 |
| livegraph | 32105 | 26866 | 80799 | 238.1 | 839 | 135.7 | 519 | 12.86 | 522 | 6167 | 42570 |

### Uniform, scale 20 (1,048,576 nodes, 16,777,090 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 152 | 393 | 1222 | 46.5 | 280 | 16.6 | 148 | 0.12 | 441 | 2240 | 364 |
| csr(static) | 13 | 28 | 42 | 0.9 | 48594 | 16.1 | 68 | 0.03 | 338 | 1006 | – |
| lara | 550 | 573 | 1052 | 36.1 | 109 | 16.2 | 285 | 0.59 | 531 | 4414 | 583 |
| lara (4-byte weights) | 573 | 622 | 1097 | 32.4 | 124 | 30.1 | 242 | 0.54 | 453 | 4411 | 854 |
| vcsr | 370 | 379 | 1498 | 41.6 | 5731 | 77.2 | 182 | 0.14 | 480 | 2100 | – |
| dgap | 494 | 743 | 1095 | 27.1 | 136413 | 39.1 | 276 | 0.89 | 430 | 1783 | – |
| radixgraph | 422 | 675 | 1652 | 39.2 | 81 | 44.7 | 818 | 18.09 | 1072 | 8182 | 539 |
| radixgraph (compacted) | 522 | 766 | 1914 | 42.7 | 94 | 44.7 | 276 | 0.71 | 855 | 4677 | 566 |
| aspen | 8194 | 8046 | 29698 | 89.1 | 632 | 24.5 | 2156 | 18.65 | 2716 | 11381 | 10664 |
| teseo | 4042 | 3159 | 5993 | 2340.9 | 18092 | 121.9 | 1549 | 22.42 | 2042 | 9587 | 3754 |
| livegraph | 32470 | 27418 | 82807 | 266.0 | 36673 | 136.4 | 1246 | 35.24 | 1477 | 13144 | 33316 |

lara also ran PageRank reading 256 nodes per call (`neighbors_each`), which prefetches across
nodes: 1593 ms on Graph500 and 2821 ms on uniform, against 2173 and 4414 ms node by node; with
weights 1760 and 2689 ms. Merging RadixGraph's logs took 426 and 1003 ms, and left 48.2 and 53.8
bytes per edge resident.

### Up to 65,536 nodes

A graph whose nodes all have ids below 65,536 is stored with 2 bytes per neighbour instead of 4.
The same run on graphs of 65,536 nodes, `SCALE=16`, six rounds; Aspen, Teseo and LiveGraph once.

Graph500, scale 16 (65,536 nodes, 955,306 undirected edges):

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 24 | 65 | 352 | 5.5 | 43 | 15.2 | 29 | 0.13 | 4 | 25 | 283 |
| csr(static) | 9 | 27 | 30 | 1094.2 | 2153 | 16.4 | 24 | 0.05 | 3 | 20 | – |
| lara | 240 | 246 | 578 | 35.0 | 37 | 13.3 | 44 | 0.47 | 4 | 31 | 319 |
| lara (4-byte weights) | 343 | 340 | 822 | 37.1 | 42 | 25.4 | 62 | 0.53 | 4 | 38 | 535 |
| vcsr | 142 | 89 | 694 | 35.2 | 260 | 77.5 | 43 | 0.13 | 4 | 27 | – |
| dgap | 507 | 592 | 1009 | 38.1 | 2314 | 66.5 | 56 | 0.78 | 4 | 25 | – |
| radixgraph | 128 | 177 | 712 | 23.7 | 28 | 36.8 | 465 | 11.55 | 31 | 226 | 217 |
| radixgraph (compacted) | 129 | 177 | 712 | 13.0 | 16 | 36.8 | 50 | 0.32 | 7 | 44 | 120 |
| aspen | 4405 | 4080 | 12648 | 79.3 | 81 | 212.0 | 500 | 7.73 | 25 | 196 | 5671 |
| teseo | 3913 | 2074 | 33074 | 819.3 | 2214 | 522.3 | 1180 | 25.01 | 60 | 424 | 1967 |
| livegraph | 29615 | 24510 | 75844 | 179.6 | 362 | 154.6 | 469 | 17.82 | 34 | 357 | 34007 |

Uniform, scale 16 (65,536 nodes, 1,048,449 undirected edges):

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 44 | 102 | 483 | 18.4 | 40 | 16.7 | 33 | 0.06 | 6 | 31 | 106 |
| csr(static) | 9 | 27 | 36 | 1093.6 | 2176 | 16.4 | 25 | 0.04 | 6 | 22 | – |
| lara | 185 | 200 | 463 | 21.2 | 23 | 13.8 | 57 | 0.34 | 7 | 52 | 217 |
| lara (4-byte weights) | 262 | 260 | 669 | 25.5 | 38 | 26.2 | 71 | 0.35 | 8 | 65 | 356 |
| vcsr | 168 | 166 | 630 | 35.2 | 142 | 75.4 | 59 | 0.05 | 9 | 53 | – |
| dgap | 478 | 620 | 940 | 22.2 | 24 | 60.6 | 78 | 0.88 | 8 | 26 | – |
| radixgraph | 209 | 281 | 996 | 37.3 | 38 | 45.4 | 710 | 16.07 | 49 | 327 | 282 |
| radixgraph (compacted) | 202 | 273 | 952 | 35.2 | 41 | 45.4 | 84 | 0.30 | 14 | 100 | 198 |
| aspen | 2719 | 2632 | 4158 | 134.8 | 237 | 193.2 | 367 | 6.39 | 32 | 166 | 3170 |
| teseo | 3488 | 2006 | 36478 | 702.8 | 1789 | 406.6 | 1278 | 7.59 | 90 | 162 | 2610 |
| livegraph | 29788 | 26164 | 79663 | 224.8 | 436 | 144.6 | 904 | 25.33 | 52 | 546 | 30184 |

PageRank reading 256 nodes per call took lara 42 and 44 ms, 43 and 47 ms with weights: slower
than node by node on Graph500 and faster on uniform. Merging RadixGraph's logs took 20 and 47 ms, and left 50.9 and 54.4 bytes per edge
resident.

### Reads over several threads

The same graphs, each built on one thread and then read by several with no write running. BFS
goes level by level and PageRank pulls, so these are not the algorithms of the tables above.
Each figure is the least of three rounds in one process. The machine has four cores, so nothing
here says how any of them fares on more.

Graph500:

| library | 1-hop ns, 1 thr. | 1-hop ns, 2 thr. | 1-hop ns, 4 thr. | BFS ms, 1 thr. | BFS ms, 2 thr. | BFS ms, 4 thr. | PR×10 ms, 1 thr. | PR×10 ms, 2 thr. | PR×10 ms, 4 thr. |
|---|---|---|---|---|---|---|---|---|---|
| csr(static) | 62 | 31 | 17 | 222 | 118 | 67 | 1116 | 608 | 324 |
| lara | 167 | 95 | 49 | 255 | 156 | 81 | 2849 | 1403 | 690 |
| lara (4-byte weights) | 231 | 122 | 58 | 283 | 163 | 83 | 3046 | 1555 | 791 |
| radixgraph | 718 | 359 | 178 | 743 | 377 | 190 | 5886 | 2847 | 1456 |
| radixgraph (compacted) | 134 | 77 | 38 | 358 | 195 | 108 | 2592 | 1076 | 672 |

Uniform:

| library | 1-hop ns, 1 thr. | 1-hop ns, 2 thr. | 1-hop ns, 4 thr. | BFS ms, 1 thr. | BFS ms, 2 thr. | BFS ms, 4 thr. | PR×10 ms, 1 thr. | PR×10 ms, 2 thr. | PR×10 ms, 4 thr. |
|---|---|---|---|---|---|---|---|---|---|
| csr(static) | 79 | 47 | 25 | 374 | 180 | 107 | 1446 | 704 | 357 |
| lara | 233 | 120 | 68 | 452 | 300 | 141 | 4048 | 2253 | 1160 |
| lara (4-byte weights) | 282 | 149 | 69 | 603 | 306 | 159 | 5441 | 2393 | 1199 |
| radixgraph | 939 | 502 | 239 | 1193 | 641 | 315 | 10784 | 4896 | 2369 |
| radixgraph (compacted) | 261 | 133 | 62 | 833 | 413 | 192 | 3191 | 1689 | 862 |

### Reading

- **Memory: lara is the smallest of the structures that take updates,** at 13.6–16.2 bytes per
  undirected edge, both directions stored: as small as a vector per node, 2.4–4.8 times smaller
  than VCSR and DGAP, and 7.5–10 times smaller than Teseo and LiveGraph. With a 4-byte weight on
  each edge it takes 23.2–30.1 bytes, 1.5–1.6 times less than RadixGraph, which stores the same.
- **Against RadixGraph, lara loses on writes to skewed graphs** and wins on memory and on reads
  that come between writes:
  - Insert: RadixGraph is 1.6–1.7 times faster on Graph500, 2.7–2.9 times with weights on both
    sides. On uniform it is 1.1–1.3 times faster, and 1.1–1.4 times with weights. Its p99 is
    2.3–2.4 times lower on Graph500 (1.4 against 3.3 µs) and lara's 1.6–1.8 times lower on
    uniform.
  - Remove: RadixGraph is 3.4 times faster on Graph500 and within 9% of lara on uniform; with
    weights 4.0 and 1.5–1.6 times faster. It appends a mark to the log and does not look for the
    edge, nor say whether there was one; lara finds the edge and takes it out of a sorted list.
  - Reads right after the inserts: lara is 2.9–3.9 times faster at 1-hop, 2.0–3.3 times at BFS
    and 1.9–2.5 times at PageRank, and scans 19–31 times faster. RadixGraph checks every
    neighbour against a bitmap there, to drop entries that a later one replaced.
  - Reads after merging every log: RadixGraph's 1-hop is 1.4 times faster on Graph500 and level
    on uniform, for its neighbours lie in one array per node. lara's BFS is 1.6 times faster.
    PageRank node by node is 1.2 times faster in lara on Graph500 and 1.1 times on uniform, and
    lara's batched read is 1.7 times faster than RadixGraph's on both.
- **Reads scale alike over four threads.** lara's run 3.1–4.5 times as fast as on one thread, and
  RadixGraph's 3.3–4.5 times; more than four times is the spread between runs. At four threads
  lara is 2.0–3.6 times faster than RadixGraph with its logs unmerged. With them merged,
  RadixGraph is 1.1–1.3 times faster at 1-hop, level with lara at PageRank on Graph500 and 1.3
  times faster on uniform, and lara is 1.3–1.4 times faster at BFS.
- **Against the transactional structures, lara wins every column.** Teseo, LiveGraph and Aspen
  pay for a transaction or a new version per edge: 4.0–32 µs per insert, against lara's 0.6 µs.
  Their removals are 2.3–57 times slower, 1-hop reads 3.1–9.9 times, BFS 2.6–6.4 times and
  PageRank 2.2–4.0 times. Their papers, and RadixGraph's, report updates over many threads, which
  this does not measure.
- **Against the packed-memory-array CSRs (VCSR, DGAP), lara loses on raw speed** and wins on
  memory and worst cases:
  - Mean insert: VCSR is 2.4 times faster on Graph500 and 1.5 times on uniform; DGAP is 1.2 and
    1.1 times faster.
  - 1-hop: VCSR is 1.6 times faster; DGAP is 1.2 times slower than lara on Graph500 and level on
    uniform.
  - BFS: lara is 1.1 times faster than both on Graph500, and slower on uniform, 1.1 times than
    VCSR and 1.2 times than DGAP.
  - PageRank node by node: both are 1.4–2.5 times faster. Against lara's batched read they are up
    to 1.2 times faster on Graph500 and 1.3–1.6 times on uniform.
  - Worst insert: VCSR stops for 276 ms on Graph500 and DGAP for 136 ms on uniform, when they
    rebuild or resize the whole array. lara's worst sampled insert is 0.1 ms.
  - lara's p99 insert on Graph500 (3.3 µs) is worse than theirs (1.2 µs): a hub leaf merges its
    tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour.
- **Up to 65,536 nodes, lara is smaller than a vector per node,** at 13.3–13.8 bytes per edge
  against 15.2–16.7. That is 4.4–5.8 times less than VCSR and DGAP and 2.8–3.3 times less than
  RadixGraph; with weights, 1.4–1.7 times less than RadixGraph. The order of the rest is close to
  that of the large graphs. RadixGraph still inserts 1.9 times faster on Graph500, but on uniform
  lara is 1.1 times faster. VCSR's 1-hop is level with lara's here, and lara's 1-hop is 1.1–1.5
  times faster than RadixGraph's with its logs merged.
- **Not every structure counts a repeated edge alike.** Teseo, LiveGraph and Aspen keep a set of
  edges, so the input's reverse pairs count once in them and twice in the others: about 2% of
  Graph500's edges. RadixGraph expects no repeats: it keeps both copies when it merges a log of
  inserts alone, and drops some when it reads one, so its reads right after the inserts see 1%
  fewer edges there.
