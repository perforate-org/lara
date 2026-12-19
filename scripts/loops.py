"""Every loop of lara-graph, and what bounds how many times it runs on any bytes.

A graph opened on trust (`Graph::open`) may hold bytes it did not write, and the proofs, which
assume a well-formed graph, then say nothing about them. What keeps every operation finite there
is that each loop stops after a number of steps that its own code bounds by a constant or by the
memory's size, whatever the bytes say. `check` fails on a loop that shows no such bound.

A loop passes on its own when what its `decreases` counts down from is plainly bounded:

- a constant (`ROOTS - r`, `256 - t`);
- the length of a slice or vector in memory already allocated (`xs@.len() - i`);
- a variable of a small type (`u8`, `u16`, or `usize::from(..)` of one).

Any other loop carries a comment just above it, before its specification:

    // Bound: <kind>: <why>

where `<kind>` is one of `KINDS`. `list` prints every loop with its kind.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "crates" / "lara-graph" / "src"

KINDS = {
    # The loop counts down a constant, or a count of a small type, the code alone shows.
    "constant",
    # The loop walks a slice or vector in memory already allocated, or one of its runs.
    "slice",
    # The loop runs as many times as a caller's argument says (`add_nodes`, a delete's budget).
    "argument",
    # The loop runs once a node, and `open` refuses a count of nodes past what the pages made
    # can hold.
    "nodes",
    # The loop burns fuel set from the memory's size, and stops once it is spent.
    "fuel",
    # Each step halves what is left (a binary search): at most 64 steps.
    "halves",
    # What it counts down from is capped, in the code before it, by a constant or the memory's size.
    "capped",
    # The loop takes a part of the memory at each step (`open_checked`'s claims), or walks
    # the memory's units or pages themselves.
    "memory",
}

LOOP = re.compile(r"^\s*(?:'\w+:\s*)?(while|loop|for)\b")
DECREASES = re.compile(r"\bdecreases\s+(.*?),?\s*$")
MARK = re.compile(r"^\s*//\s*Bound:\s*(\w+):\s*\S")
SPEC_START = re.compile(r"^\s*#\[cfg_attr\(verus_keep_ghost,\s*verus_spec\(")
CONST = re.compile(r"^\(?\s*(\d|0x|[A-Z][A-Z0-9_]*\b|in_lanes\()")
SLICE = re.compile(r"^\(?\s*[\w\.]+(@|\(\))?\.len\(\)\s*(-|\+|$)|^\(?\s*\w+@\.len\(\)")
FN = re.compile(r"\bfn \w+")


def files():
    for path in sorted(SRC.rglob("*.rs")):
        rel = path.relative_to(SRC)
        if path.name == "tests.rs" or "tests" in rel.parts[:-1]:
            continue
        yield rel, path.read_text().split("\n")


def tests_start(lines):
    for i, line in enumerate(lines):
        if re.match(r"^\s*mod tests\b", line):
            # The `#[cfg(test)]` before it.
            return i
    return len(lines)


def small_variable(name, lines, start, end):
    base = name.split(".")[0]
    for line in reversed(lines[start:end]):
        m = re.search(r"\blet\s+(?:mut\s+)?" + re.escape(base) + r"\b(?:\s*:\s*(\w+))?\s*=\s*(.*)", line)
        if m:
            ty, rhs = m.group(1), m.group(2)
            return ty in ("u8", "u16") or rhs.startswith("usize::from(")
        if re.search(r"\b" + re.escape(base) + r"\s*:\s*(u8|u16)\b", line):
            return True
    return False


def spec_top(lines, at):
    """Where the specification just above loop `at` starts, or `at` when it has none."""
    for k in range(at - 1, max(-1, at - 80), -1):
        line = lines[k]
        if SPEC_START.match(line):
            return k
        if LOOP.match(line) or FN.search(line) or line.strip().endswith(";"):
            return at
    return at


def measure_of(lines, top, at):
    """What the loop's `decreases` counts down, if it says."""
    found = [DECREASES.search(line) for line in lines[top:at]]
    return next((d.group(1) for d in reversed(found) if d), None)


def mark_above(lines, top):
    """The kind a `// Bound:` comment just above names, if one does."""
    k = top - 1
    while k >= 0 and lines[k].strip().startswith(("//", "#[")):
        g = MARK.match(lines[k])
        if g:
            return g.group(1)
        k -= 1
    return None


def in_test(lines, fn):
    return any(lines[k].strip() == "#[cfg(test)]" for k in range(max(0, fn - 3), fn))


def loops():
    for rel, lines in files():
        end = tests_start(lines)
        for i, line in enumerate(lines[:end]):
            m = LOOP.match(line)
            if not m:
                continue
            fn = max((k for k in range(i) if FN.search(lines[k])), default=0)
            if in_test(lines, fn):
                continue
            top = spec_top(lines, i)
            yield rel, i + 1, m.group(1), measure_of(lines, top, i), mark_above(lines, top), lines, fn


def kind(measure, mark, lines, fn, at):
    if mark:
        return mark if mark in KINDS else "unknown kind " + mark
    name = re.match(r"\(?\s*([\w\.]+)", measure or "")
    plain = [
        (measure is not None and CONST.match(measure), "constant"),
        (measure is not None and SLICE.match(measure), "slice"),
        (name is not None and small_variable(name.group(1), lines, fn, at), "constant"),
    ]
    return next((k for shown, k in plain if shown), None)


def main():
    command = sys.argv[1] if len(sys.argv) > 1 else "check"
    bad = []
    for rel, line, word, measure, mark, lines, fn in loops():
        k = kind(measure, mark, lines, fn, line - 1)
        if command == "list":
            print(f"{rel}:{line}\t{word}\t{k}\t{measure}")
        if k is None or k.startswith("unknown"):
            bad.append(f"{rel}:{line}: {word} ({measure}): {k or 'no bound shown'}")
    if command == "check" and bad:
        print("Loops with no bound on any bytes (see scripts/loops.py):")
        print("\n".join(bad))
        sys.exit(1)


if __name__ == "__main__":
    main()
