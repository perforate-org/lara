# Benchmarks

How lara-graph compares with other graph stores: Rust graph libraries, and dynamic graph
structures from the research literature. The code that measured every figure here is in
[`benches/`](../benches/README.md), which also says what each run does and how to run it again.

These are figures from one machine on one day. They age as the code changes, and a cloud machine
varies by tens of percent between runs, so compare figures within a table, not across tables or
with other runs. Wins and losses are both shown.

## Rust graph libraries

Measured 2026-12-22 with `benches/compare/run.sh` on lara-graph `313492d`, on a cloud machine
with 4 cores of an Intel Xeon at 2.1 GHz and 15 GiB, Linux 6.18. Each figure is the least of
three interleaved rounds (petgraph: one round, and none on `power`). Graphs have 1,000,000 nodes
and 10,000,000 directed edges; reads are of one label, outgoing. Times are ns; memory is the
growth of the resident set while building, in MiB.

### `skew` (heavy-tailed degrees)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 176 | 172 | 61 | 1536 |
| 1-hop in batches, per node | 88 | – | – | – |
| 2-hop, per start | 3009 | 3788 | 1157 | 128359 |
| 3-hop, per path | 1.1 | 1.4 | 0.5 | 72 |
| insert one by one, per edge | 503 | 236 | – | 26 |
| bulk build, per edge | 188 | 55 | 42 (append + freeze) | 19 |
| remove, per edge | 820 | – | – | 45888 |
| memory, MiB | 126 | 340 | 157 | 202 |

### `labels` (`skew` with four labels)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 169 | 196 | 39 | 1514 |
| 1-hop in batches, per node | 124 | – | – | – |
| 2-hop, per start | 858 | 1886 | 206 | 33881 |
| 3-hop, per path | 3.4 | 15 | 0.9 | 271 |
| insert one by one, per edge | 749 | 234 | – | 25 |
| bulk build, per edge | 236 | 62 | 42 (append + freeze) | 19 |
| remove, per edge | 1157 | – | – | 45958 |
| memory, MiB | 178 | 340 | 176 | 202 |

### `power` (power law, exponent 2.1)

| | lara | graph-builder | oxgraph |
|---|---|---|---|
| 1-hop, per node | 146 | 167 | 49 |
| 1-hop in batches, per node | 77 | – | – |
| 2-hop, per start | 42746 | 69784 | 23583 |
| 3-hop, per path | 0.4 | 0.7 | 0.2 |
| insert one by one, per edge | 559 | 163 | – |
| bulk build, per edge | 181 | 62 | 37 (append + freeze) |
| remove, per edge | 1294 | – | – |
| memory, MiB | 121 | 316 | 168 |

### `ring` (ten edges per node)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 168 | 139 | 58 | 588 |
| 1-hop in batches, per node | 79 | – | – | – |
| 2-hop, per start | 1904 | 1573 | 598 | 6460 |
| 3-hop, per path | 6.2 | 6.5 | 2.6 | 23 |
| insert one by one, per edge | 125 | 78 | – | 19 |
| bulk build, per edge | 158 | 42 | 24 (append + freeze) | 13 |
| remove, per edge | 686 | – | – | 404 |
| memory, MiB | 124 | 352 | 157 | 202 |

### Insert latency, ns

Every insert timed, each the least of three replays; lara on a heap reserved up front, so that
growing the memory never copies it.

| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |
|---|---|---|---|---|---|---|---|
| skew | lara | 466 | 444 | 838 | 1292 | 27135 | 39341 |
| skew | graph-builder | 371 | 331 | 733 | 2131 | 5425 | 258967 |
| skew | petgraph | 93 | 76 | 165 | 1461 | 1642 | 584839 |
| labels | lara | 674 | 669 | 1096 | 1318 | 29512 | 40793 |
| labels | graph-builder | 359 | 320 | 711 | 2022 | 5145 | 249417 |
| labels | petgraph | 104 | 83 | 180 | 1504 | 1702 | 585528 |
| power | lara | 551 | 492 | 1184 | 5716 | 9932 | 40814 |
| power | graph-builder | 287 | 288 | 626 | 1259 | 5841 | 1053776 |
| power | petgraph | 91 | 73 | 170 | 1407 | 1596 | 538551 |
| ring | lara | 145 | 137 | 191 | 610 | 3706 | 40089 |
| ring | graph-builder | 97 | 69 | 184 | 288 | 1477 | 14988 |
| ring | petgraph | 44 | 38 | 39 | 1331 | 1498 | 578530 |

### Reading

- **Against the other stores that take updates, lara reads fast and is small.** One hop by node
  is on par with graph_builder's vector per node on `skew` (2% slower), 1.1 times faster on
  `power`, 1.2 times faster on `labels`, where graph_builder filters every edge by its label, and
  1.2 times slower on `ring`. Multi-hop reads are faster on the skewed graphs: 2-hop 1.3–2.2
  times, 3-hop 1.3–4.3 times, most on `labels`. On `ring` graph_builder's 2-hop is 1.2 times
  faster and 3-hop is level. lara takes 1.9–2.8 times less memory than graph_builder and 1.1–1.6
  times less than petgraph, whose one-hop reads are 3.5–9.0 times slower.
- **A frozen CSR (oxgraph) reads 2.9–4.4 times faster** than lara node by node at one hop, and
  takes no inserts or removals: changing it means building it again. lara's batched read narrows
  the gap to 1.4–3.2 times. lara is smaller than oxgraph on three graphs and level with it on
  `labels`.
- **Inserts are where lara loses.** One at a time it is 1.6–3.4 times slower than graph_builder
  and far slower than petgraph, which appends to an edge list. The cost buys the sorted buckets
  that the read and memory figures come from.
- **The slowest inserts are short.** lara's worst insert is 39–41 µs on every graph, where
  petgraph and graph_builder reach 0.25–1.1 ms on the skewed graphs when a vector doubles. lara's
  weak point is its p99.9 on `power`, 5.7 µs against graph_builder's 1.3 µs: a hub leaf merges
  its tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour. Its p99
  there is 1.2 µs against 0.6 µs.

## Research structures

Measured 2026-12-23 with `benches/research/run.sh` on lara-graph `0c706fb`, on a cloud machine
with 4 cores of an Intel Xeon at 2.3 GHz and 15 GiB, Linux 6.18. Every structure stores the graph
undirected, one edge at a time, on one thread, each in its own transaction where it has
transactions; then it is read, and a tenth of the edges are removed one at a time (VCSR and DGAP
have no removal). Memory is the resident set's growth over the inserts, per undirected edge. The
latency percentiles come from one insert in 64, so the true maximum can be higher. Each figure is
the least of three rounds; Aspen, Teseo and LiveGraph ran once.

RadixGraph has two rows because its reads depend on when they come: right after the inserts,
when part of every node's edges is still in its log, and after `CreateSnapshots` has merged the
logs with writes paused, as its README advises before a read-heavy phase. Its inserts are the same
code in both, so the two rows also show how far one figure strays. Its edges carry a 4-byte
weight, as lara's do in the second lara row.

### Graph500, scale 20 (1,048,576 nodes, 16,084,507 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 63 | 239 | 862 | 41.7 | 60 | 14.1 | 72 | 0.20 | 200 | 1830 | 1579 |
| csr(static) | 12 | 27 | 42 | 3.6 | 40726 | 16.1 | 52 | 0.04 | 204 | 848 | – |
| lara | 735 | 733 | 3708 | 40.9 | 162 | 13.6 | 226 | 0.85 | 265 | 2550 | 1552 |
| lara (4-byte weights) | 1001 | 968 | 3655 | 42.8 | 108 | 23.2 | 211 | 0.72 | 233 | 2315 | 1961 |
| vcsr | 338 | 358 | 1640 | 46.1 | 299940 | 71.4 | 134 | 0.21 | 270 | 1861 | – |
| dgap | 698 | 891 | 1530 | 51.2 | 218 | 40.8 | 238 | 0.78 | 291 | 1971 | – |
| radixgraph | 453 | 722 | 1505 | 41.0 | 86 | 36.8 | 625 | 12.32 | 650 | 5817 | 478 |
| radixgraph (compacted) | 513 | 752 | 1613 | 49.1 | 123 | 36.8 | 142 | 0.76 | 394 | 3748 | 445 |
| aspen | 8808 | 7990 | 29998 | 123.2 | 370 | 16.7 | 1314 | 10.34 | 919 | 5665 | 9664 |
| teseo | 6259 | 4724 | 22999 | 3910.8 | 8242 | 125.4 | 1340 | 5.40 | 918 | 4930 | 4943 |
| livegraph | 37046 | 28946 | 98747 | 346.8 | 3330 | 138.9 | 715 | 19.76 | 722 | 7800 | 49597 |

### Uniform, scale 20 (1,048,576 nodes, 16,777,090 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 131 | 368 | 1144 | 46.6 | 264 | 16.5 | 126 | 0.09 | 361 | 2088 | 323 |
| csr(static) | 12 | 27 | 42 | 3.1 | 42709 | 16.1 | 90 | 0.03 | 446 | 1372 | – |
| lara | 587 | 607 | 1129 | 40.8 | 156 | 16.2 | 312 | 0.63 | 569 | 4637 | 807 |
| lara (4-byte weights) | 647 | 704 | 1241 | 37.2 | 107 | 30.1 | 297 | 0.62 | 573 | 4782 | 960 |
| vcsr | 543 | 537 | 2014 | 46.2 | 7653 | 77.2 | 207 | 0.14 | 540 | 2169 | – |
| dgap | 596 | 831 | 1334 | 41.7 | 165289 | 39.1 | 349 | 0.92 | 622 | 2460 | – |
| radixgraph | 646 | 904 | 1719 | 41.9 | 95 | 44.7 | 929 | 19.49 | 1125 | 10744 | 545 |
| radixgraph (compacted) | 581 | 921 | 1839 | 43.0 | 151 | 44.7 | 280 | 0.69 | 887 | 4251 | 500 |
| aspen | 8698 | 8290 | 30779 | 98.2 | 270 | 24.5 | 2067 | 15.13 | 2604 | 9689 | 9188 |
| teseo | 4920 | 3733 | 8256 | 3256.8 | 8028 | 139.0 | 1696 | 20.61 | 2552 | 9400 | 3590 |
| livegraph | 34879 | 27884 | 86799 | 281.0 | 30010 | 136.4 | 1276 | 32.91 | 1658 | 15816 | 36752 |

lara also ran PageRank reading 256 nodes per call (`neighbors_each`), which prefetches across
nodes: 1691 ms on Graph500 and 2432 ms on uniform, against 2550 and 4637 ms node by node.
Merging RadixGraph's logs took 479 and 974 ms, and left 48.2 and 53.8 bytes per edge resident.

### Reads over several threads

The same graphs, each built on one thread and then read by several with no write running. BFS
goes level by level and PageRank pulls, so these are not the algorithms of the tables above.
Each figure is the least of three rounds in one process. The machine has four cores, so nothing
here says how any of them fares on more.

Graph500:

| library | 1-hop ns, 1 thr. | 1-hop ns, 2 thr. | 1-hop ns, 4 thr. | BFS ms, 1 thr. | BFS ms, 2 thr. | BFS ms, 4 thr. | PR×10 ms, 1 thr. | PR×10 ms, 2 thr. | PR×10 ms, 4 thr. |
|---|---|---|---|---|---|---|---|---|---|
| csr(static) | 49 | 23 | 15 | 183 | 88 | 52 | 912 | 452 | 331 |
| lara | 200 | 107 | 58 | 239 | 176 | 93 | 2769 | 1497 | 736 |
| lara (4-byte weights) | 221 | 126 | 58 | 305 | 178 | 90 | 3305 | 1726 | 793 |
| radixgraph | 675 | 360 | 191 | 692 | 376 | 212 | 5876 | 3196 | 1586 |
| radixgraph (compacted) | 133 | 79 | 43 | 355 | 208 | 112 | 2360 | 1300 | 681 |

Uniform:

| library | 1-hop ns, 1 thr. | 1-hop ns, 2 thr. | 1-hop ns, 4 thr. | BFS ms, 1 thr. | BFS ms, 2 thr. | BFS ms, 4 thr. | PR×10 ms, 1 thr. | PR×10 ms, 2 thr. | PR×10 ms, 4 thr. |
|---|---|---|---|---|---|---|---|---|---|
| csr(static) | 91 | 48 | 29 | 403 | 177 | 105 | 1240 | 684 | 420 |
| lara | 273 | 141 | 77 | 556 | 306 | 155 | 4548 | 2348 | 1162 |
| lara (4-byte weights) | 282 | 152 | 83 | 553 | 285 | 158 | 4308 | 2363 | 1220 |
| radixgraph | 988 | 486 | 246 | 1271 | 608 | 303 | 10406 | 5012 | 2458 |
| radixgraph (compacted) | 268 | 143 | 85 | 750 | 409 | 221 | 3384 | 2039 | 1008 |

### Reading

- **Memory: lara is the smallest of the structures that take updates,** at 13.6–16.2 bytes per
  undirected edge, both directions stored: as small as a vector per node, 2.4–5.3 times smaller
  than VCSR and DGAP, and 8–10 times smaller than Teseo and LiveGraph. With a 4-byte weight on
  each edge it takes 23.2–30.1 bytes, 1.5–1.6 times less than RadixGraph, which stores the same.
- **Against RadixGraph, lara loses on writes to skewed graphs** and wins on memory and on reads
  that come between writes:
  - Insert: RadixGraph is 1.6 times faster on Graph500, 2.2 times with weights on both sides. On
    uniform the two are level, and with weights RadixGraph is 1.1 times faster. Its p99 is 2.5
    times lower on Graph500 (1.5 against 3.7 µs) and lara's 1.5 times lower on uniform.
  - Remove: RadixGraph is 3.2–3.5 times faster on Graph500 and 1.5–1.6 times on uniform. It
    appends a mark to the log and does not look for the edge, nor say whether there was one;
    lara finds the edge and takes it out of a sorted list.
  - Reads right after the inserts: lara is 2.8–3.0 times faster at 1-hop, 2.0–2.5 times at BFS
    and 2.3 times at PageRank, and scans 14–31 times faster. RadixGraph checks every
    neighbour against a bitmap there, to drop entries that a later one replaced.
  - Reads after merging every log: RadixGraph's 1-hop is 1.6 times faster on Graph500 and 1.1
    times on uniform, for its neighbours lie in one array per node. lara's BFS is 1.5–1.6 times
    faster. PageRank node by node is 1.5 times faster in lara on Graph500 and 1.1 times slower
    on uniform; lara's batched read is 1.7–2.2 times faster than RadixGraph's.
- **Reads scale alike over four threads.** lara's run 2.6–3.9 times as fast as on one thread, and
  RadixGraph's 3.1–4.2 times. At four threads lara is 2.0–3.3 times faster than RadixGraph with
  its logs unmerged. With them merged, RadixGraph is 1.3 times faster at 1-hop on Graph500 and
  1.1–1.2 times at PageRank, and lara 1.1 times faster at 1-hop on uniform and 1.2–1.4 times at
  BFS.
- **Against the transactional structures, lara wins every column.** Teseo, LiveGraph and Aspen
  pay for a transaction or a new version per edge: 4.9–37 µs per insert, against lara's
  0.6–0.7 µs. Their removals are 3.2–46 times slower, 1-hop reads 3.2–6.6 times, BFS 2.7–4.6
  times and PageRank 1.9–3.4 times. Their papers, and RadixGraph's, report updates over many
  threads, which this does not measure.
- **Against the packed-memory-array CSRs (VCSR, DGAP), lara loses on raw speed** and wins on
  memory and worst cases:
  - Mean insert: VCSR is 2.2 times faster on Graph500 and 1.1 times on uniform; DGAP is level
    with lara.
  - 1-hop: VCSR is 1.5–1.7 times faster; DGAP is 1.1 times slower than lara.
  - BFS: lara and VCSR are within 5% of each other; DGAP is 1.1 times slower.
  - PageRank node by node: both are 1.3–2.1 times faster. With its batched read lara is 1.1–1.2
    times faster than both on Graph500; on uniform VCSR is 1.1 times faster and DGAP level.
  - Worst insert: VCSR stops for 300 ms on Graph500 and DGAP for 165 ms on uniform, when they
    rebuild or resize the whole array. lara's worst sampled insert is under 0.2 ms.
  - lara's p99 insert on Graph500 (3.7 µs) is worse than theirs (1.5–1.6 µs): a hub leaf merges
    its tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour.
- **Not every structure counts a repeated edge alike.** Teseo, LiveGraph and Aspen keep a set of
  edges, so the input's reverse pairs count once in them and twice in the others: about 2% of
  Graph500's edges. RadixGraph expects no repeats: it keeps both copies when it merges a log of
  inserts alone, and drops some when it reads one, so its reads right after the inserts see 1%
  fewer edges there.
