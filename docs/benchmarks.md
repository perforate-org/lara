# Benchmarks

How lara-graph compares with other graph stores: Rust graph libraries, and dynamic graph
structures from the research literature. The code that measured every figure here is in
[`benches/`](../benches/README.md), which also says what each run does and how to run it again.

These are figures from one machine on one day. They age as the code changes, and a cloud machine
varies by tens of percent between runs, so compare figures within a table, not across tables or
with other runs. Wins and losses are both shown.

## Rust graph libraries

Measured 2026-12-24 with `benches/compare/run.sh` on lara-graph `d7664e4`, on a cloud machine
with 4 cores of an Intel Xeon at 2.3 GHz and 15 GiB, Linux 6.18. Each figure is the least of
three interleaved rounds (petgraph: two rounds, and none on `power`). Graphs have 1,000,000 nodes
and 10,000,000 directed edges; reads are of one label, outgoing. Times are ns; memory is the
growth of the resident set while building, in MiB.

### `skew` (heavy-tailed degrees)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 177 | 166 | 51 | 1494 |
| 1-hop in batches, per node | 83 | – | – | – |
| 2-hop, per start | 2543 | 2969 | 972 | 126460 |
| 3-hop, per path | 0.8 | 1.1 | 0.4 | 72 |
| insert one by one, per edge | 439 | 211 | – | 19 |
| bulk build, per edge | 106 | 52 | 35 (append + freeze) | 16 |
| remove, per edge | 736 | – | – | 78656 |
| memory, MiB | 126 | 340 | 157 | 202 |

### `labels` (`skew` with four labels)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 185 | 196 | 36 | 1739 |
| 1-hop in batches, per node | 124 | – | – | – |
| 2-hop, per start | 870 | 1730 | 184 | 38277 |
| 3-hop, per path | 3.4 | 12 | 0.8 | 288 |
| insert one by one, per edge | 660 | 208 | – | 19 |
| bulk build, per edge | 145 | 48 | 37 (append + freeze) | 16 |
| remove, per edge | 1058 | – | – | 77142 |
| memory, MiB | 179 | 340 | 176 | 202 |

### `power` (power law, exponent 2.1)

| | lara | graph-builder | oxgraph |
|---|---|---|---|
| 1-hop, per node | 148 | 162 | 42 |
| 1-hop in batches, per node | 76 | – | – |
| 2-hop, per start | 36232 | 53866 | 19306 |
| 3-hop, per path | 0.3 | 0.5 | 0.2 |
| insert one by one, per edge | 476 | 146 | – |
| bulk build, per edge | 104 | 62 | 30 (append + freeze) |
| remove, per edge | 1136 | – | – |
| memory, MiB | 121 | 318 | 168 |

### `ring` (ten edges per node)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 187 | 133 | 45 | 646 |
| 1-hop in batches, per node | 74 | – | – | – |
| 2-hop, per start | 2145 | 1501 | 439 | 6740 |
| 3-hop, per path | 6.8 | 5.8 | 2.0 | 24 |
| insert one by one, per edge | 100 | 64 | – | 14 |
| bulk build, per edge | 91 | 40 | 17 (append + freeze) | 10 |
| remove, per edge | 657 | – | – | 388 |
| memory, MiB | 124 | 352 | 157 | 202 |

### Insert latency, ns

Every insert timed, each the least of three replays; lara on a heap reserved up front, so that
growing the memory never copies it.

| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |
|---|---|---|---|---|---|---|---|
| skew | lara | 463 | 443 | 852 | 1290 | 14766 | 32987 |
| skew | graph-builder | 354 | 330 | 691 | 1419 | 4077 | 136155 |
| skew | petgraph | 64 | 61 | 157 | 174 | 254 | 427509 |
| labels | lara | 794 | 796 | 1361 | 1641 | 22776 | 34756 |
| labels | graph-builder | 392 | 361 | 787 | 1593 | 4354 | 136329 |
| labels | petgraph | 68 | 62 | 160 | 185 | 289 | 465931 |
| power | lara | 549 | 497 | 1294 | 4583 | 7744 | 31447 |
| power | graph-builder | 273 | 297 | 590 | 945 | 4826 | 513040 |
| power | petgraph | 97 | 93 | 206 | 246 | 367 | 564036 |
| ring | lara | 113 | 113 | 150 | 476 | 3402 | 26379 |
| ring | graph-builder | 62 | 48 | 162 | 213 | 274 | 3826 |
| ring | petgraph | 28 | 28 | 29 | 40 | 43 | 455791 |

### Reading

- **Against the other stores that take updates, lara reads fast and is small.** One hop by node
  is on par with graph_builder's vector per node on `skew` (6% slower), 1.1 times faster on
  `power` and on `labels`, where graph_builder filters every edge by its label, and 1.4 times
  slower on `ring`. Multi-hop reads are faster on the skewed graphs: 2-hop 1.2–2.0 times, 3-hop
  1.3–3.3 times, most on `labels`. On `ring` graph_builder's 2-hop is 1.4 times faster and its
  3-hop 1.2 times. lara takes 1.9–2.8 times less memory than graph_builder and 1.1–1.6 times less
  than petgraph, whose one-hop reads are 3.5–9.4 times slower.
- **A frozen CSR (oxgraph) reads 3.4–5.1 times faster** than lara node by node at one hop, and
  takes no inserts or removals: changing it means building it again. lara's batched read narrows
  the gap to 1.6–3.4 times. lara is smaller than oxgraph on three graphs and level with it on
  `labels`.
- **Inserts are where lara loses.** One at a time it is 1.6–3.3 times slower than graph_builder
  and far slower than petgraph, which appends to an edge list. Building from the whole edge list
  is 1.7–3.0 times slower than graph_builder's build. The cost buys the sorted buckets that the
  read and memory figures come from.
- **The slowest inserts are short.** lara's worst insert is 26–35 µs on every graph, where
  petgraph and graph_builder reach 0.14–0.56 ms on the skewed graphs when a vector doubles.
  lara's weak point is its p99.9 on `power`, 4.6 µs against graph_builder's 0.9 µs: a hub leaf
  merges its tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour. Its
  p99 there is 1.3 µs against 0.6 µs.

## Research structures

Measured 2026-12-24 with `benches/research/run.sh` on lara-graph `3c34d1b`, on a cloud machine
with 4 cores of an Intel Xeon at 2.3 GHz and 15 GiB, Linux 6.18. Every structure stores the graph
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
| vector<vector> | 42 | 138 | 572 | 38.2 | 52 | 14.1 | 54 | 0.17 | 167 | 1426 | 1117 |
| csr(static) | 10 | 26 | 41 | 0.3 | 35916 | 16.1 | 41 | 0.03 | 169 | 776 | – |
| lara | 498 | 468 | 3396 | 41.5 | 103 | 13.6 | 175 | 0.76 | 177 | 1928 | 1001 |
| lara (4-byte weights) | 819 | 815 | 3400 | 41.3 | 98 | 23.2 | 207 | 0.74 | 234 | 2327 | 1659 |
| vcsr | 216 | 235 | 989 | 42.4 | 248445 | 71.4 | 90 | 0.19 | 192 | 1335 | – |
| dgap | 512 | 668 | 1087 | 36.2 | 188 | 40.8 | 174 | 0.78 | 192 | 1210 | – |
| radixgraph | 308 | 456 | 1174 | 40.4 | 72 | 36.8 | 576 | 10.84 | 596 | 5954 | 468 |
| radixgraph (compacted) | 350 | 565 | 1245 | 38.7 | 101 | 36.8 | 108 | 0.65 | 308 | 2428 | 335 |
| aspen | 8103 | 7675 | 27901 | 121.4 | 2726 | 16.7 | 1587 | 12.28 | 1292 | 6422 | 10821 |
| teseo | 3738 | 2833 | 10846 | 2200.6 | 9994 | 124.7 | 1123 | 4.66 | 556 | 2747 | 2714 |
| livegraph | 27010 | 23017 | 69243 | 239.0 | 377 | 138.9 | 534 | 12.91 | 499 | 4969 | 35516 |

### Uniform, scale 20 (1,048,576 nodes, 16,777,090 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms | remove ns/edge |
|---|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 87 | 239 | 904 | 43.4 | 147 | 16.5 | 97 | 0.08 | 326 | 1891 | 269 |
| csr(static) | 10 | 27 | 41 | 0.3 | 35186 | 16.1 | 62 | 0.03 | 315 | 1041 | – |
| lara | 462 | 482 | 864 | 35.8 | 79 | 16.2 | 241 | 0.60 | 435 | 4265 | 495 |
| lara (4-byte weights) | 567 | 615 | 1093 | 37.0 | 75 | 30.1 | 257 | 0.57 | 475 | 3627 | 624 |
| vcsr | 310 | 337 | 1419 | 43.8 | 4804 | 77.2 | 168 | 0.13 | 424 | 1902 | – |
| dgap | 499 | 757 | 1119 | 30.8 | 141769 | 39.1 | 289 | 0.92 | 461 | 1876 | – |
| radixgraph | 441 | 713 | 1450 | 43.4 | 88 | 44.7 | 855 | 17.19 | 1054 | 7872 | 463 |
| radixgraph (compacted) | 438 | 697 | 1468 | 43.7 | 139 | 44.7 | 222 | 0.60 | 685 | 3540 | 380 |
| aspen | 7652 | 7411 | 23273 | 92.2 | 303 | 24.5 | 1495 | 11.78 | 1890 | 9859 | 8572 |
| teseo | 4242 | 3269 | 6560 | 2776.7 | 10724 | 117.3 | 1758 | 28.91 | 2462 | 7065 | 3636 |
| livegraph | 30933 | 23518 | 82898 | 271.5 | 24745 | 136.4 | 908 | 23.53 | 1146 | 10470 | 31758 |

lara also ran PageRank reading 256 nodes per call (`neighbors_each`), which prefetches across
nodes: 1415 ms on Graph500 and 3379 ms on uniform, against 1928 and 4265 ms node by node. The
uniform figure lands near 2.2 s or above 3.3 s from one run to the next, older versions' too, and
all six rounds here fell on the slow side; with weights it was 2191 ms. Merging RadixGraph's logs
took 388 and 814 ms, and left 48.2 and 53.8 bytes per edge resident.

### Reads over several threads

The same graphs, each built on one thread and then read by several with no write running. BFS
goes level by level and PageRank pulls, so these are not the algorithms of the tables above.
Each figure is the least of three rounds in one process. The machine has four cores, so nothing
here says how any of them fares on more.

Graph500:

| library | 1-hop ns, 1 thr. | 1-hop ns, 2 thr. | 1-hop ns, 4 thr. | BFS ms, 1 thr. | BFS ms, 2 thr. | BFS ms, 4 thr. | PR×10 ms, 1 thr. | PR×10 ms, 2 thr. | PR×10 ms, 4 thr. |
|---|---|---|---|---|---|---|---|---|---|
| csr(static) | 44 | 24 | 12 | 166 | 85 | 41 | 761 | 373 | 219 |
| lara | 186 | 87 | 43 | 212 | 129 | 69 | 3431 | 1315 | 651 |
| lara (4-byte weights) | 211 | 118 | 51 | 275 | 155 | 72 | 3534 | 1524 | 766 |
| radixgraph | 616 | 303 | 147 | 614 | 312 | 155 | 5686 | 2433 | 1148 |
| radixgraph (compacted) | 126 | 64 | 33 | 325 | 166 | 83 | 1901 | 966 | 535 |

Uniform:

| library | 1-hop ns, 1 thr. | 1-hop ns, 2 thr. | 1-hop ns, 4 thr. | BFS ms, 1 thr. | BFS ms, 2 thr. | BFS ms, 4 thr. | PR×10 ms, 1 thr. | PR×10 ms, 2 thr. | PR×10 ms, 4 thr. |
|---|---|---|---|---|---|---|---|---|---|
| csr(static) | 75 | 37 | 20 | 374 | 137 | 70 | 1139 | 579 | 305 |
| lara | 250 | 128 | 64 | 522 | 258 | 127 | 3933 | 2017 | 1065 |
| lara (4-byte weights) | 256 | 131 | 69 | 549 | 263 | 141 | 4569 | 2113 | 1099 |
| radixgraph | 1093 | 420 | 250 | 1423 | 563 | 307 | 10912 | 5380 | 2116 |
| radixgraph (compacted) | 238 | 137 | 61 | 665 | 364 | 168 | 3234 | 1610 | 703 |

### Reading

- **Memory: lara is the smallest of the structures that take updates,** at 13.6–16.2 bytes per
  undirected edge, both directions stored: as small as a vector per node, 2.4–5.3 times smaller
  than VCSR and DGAP, and 7–10 times smaller than Teseo and LiveGraph. With a 4-byte weight on
  each edge it takes 23.2–30.1 bytes, 1.5–1.6 times less than RadixGraph, which stores the same.
- **Against RadixGraph, lara loses on writes to skewed graphs** and wins on memory and on reads
  that come between writes:
  - Insert: RadixGraph is 1.4–1.6 times faster on Graph500, 2.3–2.7 times with weights on both
    sides. On uniform the two are within 6%, and with weights RadixGraph is 1.3 times faster. Its
    p99 is 2.7–2.9 times lower on Graph500 (1.2 against 3.4 µs) and lara's 1.7 times lower on
    uniform.
  - Remove: RadixGraph is 2.1–3.0 times faster on Graph500 and 1.1–1.3 times on uniform; with
    weights 3.5–5.0 and 1.3–1.6 times. It appends a mark to the log and does not look for the
    edge, nor say whether there was one; lara finds the edge and takes it out of a sorted list.
  - Reads right after the inserts: lara is 3.3–3.5 times faster at 1-hop, 2.4–3.4 times at BFS
    and 1.8–3.1 times at PageRank, and scans 14–29 times faster. RadixGraph checks every
    neighbour against a bitmap there, to drop entries that a later one replaced.
  - Reads after merging every log: RadixGraph's 1-hop is 1.6 times faster on Graph500 and 1.1
    times on uniform, for its neighbours lie in one array per node. lara's BFS is 1.6–1.7 times
    faster. PageRank node by node is 1.3 times faster in lara on Graph500 and 1.2 times slower
    on uniform; lara's batched read is 1.7 times faster than RadixGraph's on Graph500 and level
    with it on uniform.
- **Reads scale alike over four threads.** lara's run 3.1–5.3 times as fast as on one thread, and
  RadixGraph's 3.6–5.2 times; more than four times is the spread between runs. At four threads
  lara is 1.8–3.9 times faster than RadixGraph with its logs unmerged. With them merged,
  RadixGraph is 1.3 times faster at 1-hop on Graph500, level on uniform, and 1.2–1.5 times faster
  at PageRank, and lara 1.2–1.3 times faster at BFS.
- **Against the transactional structures, lara wins every column.** Teseo, LiveGraph and Aspen
  pay for a transaction or a new version per edge: 3.7–31 µs per insert, against lara's 0.5 µs.
  Their removals are 2.7–64 times slower, 1-hop reads 3.0–9.1 times, BFS 2.6–7.3 times and
  PageRank 1.4–3.3 times. Their papers, and RadixGraph's, report updates over many threads, which
  this does not measure.
- **Against the packed-memory-array CSRs (VCSR, DGAP), lara loses on raw speed** and wins on
  memory and worst cases:
  - Mean insert: VCSR is 2.3 times faster on Graph500 and 1.5 times on uniform; DGAP is within 8%
    of lara.
  - 1-hop: VCSR is 1.4–1.9 times faster; DGAP is level with lara on Graph500 and 1.2 times slower
    on uniform.
  - BFS: all three are within 10% of each other.
  - PageRank node by node: both are 1.4–2.3 times faster. Against lara's batched read they are
    1.1–1.2 times faster on Graph500 and 1.8 times on uniform.
  - Worst insert: VCSR stops for 248 ms on Graph500 and DGAP for 142 ms on uniform, when they
    rebuild or resize the whole array. lara's worst sampled insert is 0.1 ms.
  - lara's p99 insert on Graph500 (3.4 µs) is worse than theirs (1.0–1.1 µs): a hub leaf merges
    its tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour.
- **Not every structure counts a repeated edge alike.** Teseo, LiveGraph and Aspen keep a set of
  edges, so the input's reverse pairs count once in them and twice in the others: about 2% of
  Graph500's edges. RadixGraph expects no repeats: it keeps both copies when it merges a log of
  inserts alone, and drops some when it reads one, so its reads right after the inserts see 1%
  fewer edges there.
