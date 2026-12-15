"""Tables from a run of run.sh: the least time per operation over the rounds, the memory, and the
insert latency distribution. Usage: python3 table.py <output directory>."""

import collections
import pathlib
import re
import sys

LIBRARIES = ["lara", "lara-old", "graph-builder", "oxgraph", "petgraph"]
GRAPHS = ["skew", "labels", "power", "ring"]
ROWS = [
    ("1-hop", "1-hop, ns per node"),
    ("1-hop (batch)", "1-hop in batches, ns per node"),
    ("2-hop", "2-hop, ns per start"),
    ("3-hop/path", "3-hop, ns per path"),
    ("add edge (one by one)", "insert one by one, ns per edge"),
    ("add edge (append)", "append, ns per edge"),
    ("freeze", "freeze, ns per edge"),
    ("bulk load", "bulk build, ns per edge"),
    ("remove edge", "remove, ns per edge"),
    ("memory", "memory, MiB"),
]


def parse(directory):
    best = collections.defaultdict(lambda: float("inf"))
    head = re.compile(r"== (\w+) (\S+): \d+ nodes, \d+ edges, (\w+) ==")
    current = None
    for line in (directory / "ops.txt").read_text().splitlines():
        if m := head.match(line):
            current = (m.group(3), m.group(2))
        elif current and (m := re.match(r"(\S.*?)\s{2,}\s*[\d.]+ s\s+([\d.]+) ns/op", line)):
            key = current + (m.group(1),)
            best[key] = min(best[key], float(m.group(2)))
        elif current and (m := re.match(r"\s+\(3-hop paths: \d+, ([\d.]+) ns/path", line)):
            key = current + ("3-hop/path",)
            best[key] = min(best[key], float(m.group(1)))
        elif current and (m := re.match(r"memory\s+(-?[\d.]+) MiB", line)):
            best[current + ("memory",)] = float(m.group(1))
    return best


def cell(value):
    if value is None:
        return "–"
    return f"{value:.1f}" if value < 100 else f"{value:.0f}"


def operations(best):
    for graph in GRAPHS:
        print(f"\n### {graph}\n")
        print("| | " + " | ".join(LIBRARIES) + " |")
        print("|---" * (len(LIBRARIES) + 1) + "|")
        for key, label in ROWS:
            cells = [best.get((graph, lib, key)) for lib in LIBRARIES]
            if any(c is not None for c in cells):
                print(f"| {label} | " + " | ".join(map(cell, cells)) + " |")


def latency(directory):
    path = directory / "latency.txt"
    if not path.exists():
        return
    print("\n### insert latency, ns (each insert the least of three replays)\n")
    print("| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |")
    print("|---|---|---|---|---|---|---|---|")
    graph = None
    for line in path.read_text().splitlines():
        if m := re.match(r"== latency \S+: .* (\w+) ==", line):
            graph = m.group(1)
        elif m := re.match(r"LAT (\S+)\s+(.*)", line):
            v = dict(re.findall(r"(\S+)\s+(\d+)", m.group(2)))
            cols = ["mean", "p50", "p99", "p99.9", "p99.99", "max"]
            print(f"| {graph} | {m.group(1)} | " + " | ".join(v[c] for c in cols) + " |")


def main():
    directory = pathlib.Path(sys.argv[1])
    print((directory / "machine.txt").read_text().replace("# ", "- "))
    operations(parse(directory))
    latency(directory)


main()
