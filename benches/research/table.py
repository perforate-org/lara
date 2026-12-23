"""Tables from run.sh's JSON lines, each figure the least of the rounds. Usage: python3 table.py <results.jsonl> [machine.txt] [threads.jsonl]."""

import json
import sys

COLUMNS = [
    ("insert ns/edge", "insert_ns", "{:.0f}", 1),
    ("p50 ns", "p50_ns", "{:.0f}", 1),
    ("p99 ns", "p99_ns", "{:.0f}", 1),
    ("p99.99 µs", "p9999_ns", "{:.1f}", 1e-3),
    ("max µs", "max_us", "{:.0f}", 1),
    ("memory B/edge", "B_per_edge", "{:.1f}", 1),
    ("1-hop ns", "hop1_ns", "{:.0f}", 1),
    ("scan ns/edge", "scan_ns_per_edge", "{:.2f}", 1),
    ("BFS ms", "bfs_ms", "{:.0f}", 1),
    ("PR×10 ms", "pr10_ms", "{:.0f}", 1),
    ("remove ns/edge", "remove_ns", "{:.0f}", 1),
]


def least(rows):
    """One row per structure and graph: the least of its rounds, figure by figure."""
    best = {}
    for row in rows:
        kept = best.setdefault((row["lib"], row["m"]), dict(row))
        for key, value in row.items():
            if key not in ("lib", "m"):
                kept[key] = min(kept.get(key, value), value)
    return list(best.values())


def table(rows, edges):
    print(f"\n### {edges:,} undirected edges\n")
    print("| library | " + " | ".join(c[0] for c in COLUMNS) + " |")
    print("|---" * (len(COLUMNS) + 1) + "|")
    for row in rows:
        cells = [fmt.format(row[key] * scale) if key in row else "–" for _, key, fmt, scale in COLUMNS]
        print(f"| {row['lib']} | " + " | ".join(cells) + " |")


THREADED = [("1-hop ns", "hop1_ns"), ("BFS ms", "bfs_ms"), ("PR×10 ms", "pr10_ms")]


def threads(rows, edges):
    """A row per structure, a column per read and thread count."""
    counts = sorted({r["threads"] for r in rows})
    print(f"\n### Reads over threads, {edges:,} undirected edges\n")
    heads = [f"{name}, {t} thr." for name, _ in THREADED for t in counts]
    print("| library | " + " | ".join(heads) + " |")
    print("|---" * (len(heads) + 1) + "|")
    for lib in dict.fromkeys(r["lib"] for r in rows):
        by_count = {r["threads"]: r for r in rows if r["lib"] == lib}
        cells = [f"{by_count[t][key]:.0f}" for _, key in THREADED for t in counts]
        print(f"| {lib} | " + " | ".join(cells) + " |")


def by_edges(rows, show):
    for edges in dict.fromkeys(r["m"] for r in rows):
        show([r for r in rows if r["m"] == edges], edges)


def read(path):
    return [json.loads(line) for line in open(path) if line.startswith("{")]


def main():
    rows = least(read(sys.argv[1]))
    if len(sys.argv) > 2:
        print(open(sys.argv[2]).read().replace("# ", "- "))
    by_edges(rows, table)
    if len(sys.argv) > 3:
        by_edges(read(sys.argv[3]), threads)
    batched = [r for r in rows if "pr10_batched_ms" in r]
    for r in batched:
        print(f"\n{r['lib']}, {r['m']:,} edges: PageRank ×10 by batches of 256 nodes, {r['pr10_batched_ms']:.0f} ms")

    for r in rows:
        if "compacted" in r["lib"]:
            print(f"\n{r['lib']}, {r['m']:,} edges: {r['finish_ms']:.0f} ms to compact, "
                  f"{r['ready_B_per_edge']:.1f} B/edge resident after it")


main()
