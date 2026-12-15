"""Tables from run.sh's JSON lines. Usage: python3 table.py <results.jsonl> [machine.txt]."""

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
]


def table(rows, edges):
    print(f"\n### {edges:,} undirected edges\n")
    print("| library | " + " | ".join(c[0] for c in COLUMNS) + " |")
    print("|---" * (len(COLUMNS) + 1) + "|")
    for row in rows:
        cells = [fmt.format(row[key] * scale) for _, key, fmt, scale in COLUMNS]
        print(f"| {row['lib']} | " + " | ".join(cells) + " |")


def main():
    rows = [json.loads(line) for line in open(sys.argv[1]) if line.startswith("{")]
    if len(sys.argv) > 2:
        print(open(sys.argv[2]).read().replace("# ", "- "))
    for edges in dict.fromkeys(r["m"] for r in rows):
        table([r for r in rows if r["m"] == edges], edges)
    batched = [r for r in rows if "pr10_batched_ms" in r]
    for r in batched:
        print(f"\nlara, {r['m']:,} edges: PageRank ×10 by batches of 256 nodes, {r['pr10_batched_ms']:.0f} ms")


main()
