"""Splits the crate's mutants between the tests and the proofs, and checks the proofs' share.

A mutant inside a function Verus verifies against a specification (one with `verus_spec` and not
`external`), or of a constant Verus verifies, is for the proofs to reject, and the tests need not
reach it; every other mutant is for the tests.

    python3 scripts/mutants.py split
        Writes target/mutants/tests.toml, .cargo/mutants.toml with the proofs' share excluded,
        for `cargo mutants --config`.
    python3 scripts/mutants.py judge
        Reads the outcomes of that run (mutants.out) and fails on a mutant the tests missed or
        that hung them. cargo-mutants excludes no mutant that deletes a field of a struct
        expression by name, so such a mutant of the proofs' share runs with the tests; the proofs
        judge it, and the tests need not.
    python3 scripts/mutants.py proved COUNT NIGHT PART/PARTS
        Applies part PART of PARTS of the COUNT mutants of the proofs' share that night NIGHT
        takes, one at a time, and verifies the module of each. The share is shuffled once, the
        same way every night, and night NIGHT takes the COUNT after night NIGHT - 1's, wrapping
        round: consecutive nights cover the whole share before any mutant comes again. A mutant the proofs accept changes nothing the specifications state,
        such as how compactly the store keeps what it holds: the tests then judge it, and a mutant
        they pass too is missed, and the run fails. It fails too on an exclusion of
        .cargo/mutants.toml that names no mutant any longer, such as one pinned to a line the code
        has since moved from: it would otherwise leave a mutant unexcluded and another unchecked.
"""

import json
import os
import random
import re
import subprocess
import sys
import tomllib
from pathlib import Path

CRATE = "lara-graph"
ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "target" / "mutants"
VERUS = ["sh", "scripts/verus-0.2026.10.18", "cargo", "verus", "focus", "-p", CRATE,
         "--features", "verus", "--", "--triggers-mode", "silent", "--verify-module"]
TESTS = ["cargo", "nextest", "run", "-p", CRATE, "--release", "--all-features", "--no-tests=warn"]
# The whole suite takes seconds in release: a mutant that runs it longer hangs it.
TEST_SECONDS = 600
RESULTS = re.compile(r"verification results:: (\d+) verified, (\d+) errors")


def mutants():
    """Every mutant cargo-mutants makes of the crate, with its diff."""
    listed = subprocess.run(
        ["cargo", "mutants", "-p", CRATE, "--list", "--json"],
        cwd=ROOT, check=True, capture_output=True, text=True,
    )
    return json.loads(listed.stdout)


def proved(mutant, sources):
    """Whether the mutant lies in a function the proofs verify against a specification, or in a
    constant they verify."""
    path = mutant["file"]
    if path not in sources:
        sources[path] = (ROOT / path).read_text().split("\n")
    function = mutant["function"]
    if not function:
        return verified_item(sources[path][:mutant["span"]["start"]["line"] - 1])
    span = function["span"]
    head = []
    for line in sources[path][span["start"]["line"] - 1:span["end"]["line"]]:
        head.append(line)
        if re.search(r"\bfn\s", line):
            break
    return any("verus_spec" in line for line in head) and not any(
        "external" in line for line in head
    )


def verified_item(above):
    """Whether `verus_verify` is among the attributes over an item, `above` its lines before."""
    for line in reversed(above):
        if not re.match(r"\s*(#\[|///)", line):
            return False
        if "verus_verify" in line:
            return True
    return False


def stale():
    """The exclusions of `.cargo/mutants.toml` that match no mutant of the crate."""
    listed = subprocess.run(
        ["cargo", "mutants", "-p", CRATE, "--list", "--no-config"],
        cwd=ROOT, check=True, capture_output=True, text=True,
        env={**os.environ, "CARGO_TERM_COLOR": "never"},
    ).stdout.splitlines()
    patterns = tomllib.loads((ROOT / ".cargo" / "mutants.toml").read_text()).get("exclude_re", [])
    return [pattern for pattern in patterns
            if not any(re.search(pattern, name) for name in listed)]


def share():
    """The mutants for the tests and those for the proofs."""
    sources = {}
    tests, proofs = [], []
    for mutant in mutants():
        (proofs if proved(mutant, sources) else tests).append(mutant)
    return tests, proofs


def toml_string(text):
    """`text` as a TOML basic string."""
    return json.dumps(text)


def split():
    """Writes the tests' configuration: the base one, the proofs' lines excluded."""
    tests, proofs = share()
    lines = {}
    for mutant in proofs:
        lines.setdefault(mutant["file"], set()).add(mutant["span"]["start"]["line"])
    base = tomllib.loads((ROOT / ".cargo" / "mutants.toml").read_text())
    exclude = list(base.pop("exclude_re", []))
    for path, numbers in sorted(lines.items()):
        alternatives = "|".join(str(n) for n in sorted(numbers))
        exclude.append(f"^{re.escape(path)}:({alternatives}):")
    out = []
    for key, value in base.items():
        if isinstance(value, list):
            out.append(f"{key} = [{', '.join(toml_string(v) for v in value)}]")
        elif isinstance(value, bool):
            out.append(f"{key} = {str(value).lower()}")
        else:
            out.append(f"{key} = {toml_string(value)}")
    out.append("exclude_re = [")
    out.extend(f"    {toml_string(pattern)}," for pattern in exclude)
    out.append("]")
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "tests.toml").write_text("\n".join(out) + "\n")
    print(f"{len(tests)} mutants for the tests, {len(proofs)} for the proofs")


def module(path):
    """The module a source file of the crate holds."""
    relative = Path(path).relative_to(f"crates/{CRATE}/src").with_suffix("")
    return "::".join(relative.parts)


def verify(mutant):
    """Verifies the module of `mutant` applied, then tests it if the proofs accept it: caught by
    the proofs, tested (caught by the tests), missed, or unviable."""
    path = ROOT / mutant["file"]
    original = path.read_text()
    try:
        subprocess.run(["patch", "--quiet", str(path)], input=mutant["diff"],
                       cwd=ROOT, check=True, text=True)
        run = subprocess.run(VERUS + [module(mutant["file"])], cwd=ROOT,
                             capture_output=True, text=True)
        found = RESULTS.search(run.stdout + run.stderr)
        if not found:
            return "unviable"
        if int(found.group(2)) > 0:
            return "caught"
        try:
            tested = subprocess.run(TESTS, cwd=ROOT, capture_output=True, text=True,
                                    timeout=TEST_SECONDS)
        except subprocess.TimeoutExpired:
            return "tested"
        return "tested" if tested.returncode != 0 else "missed"
    finally:
        path.write_text(original)


def check(count, night, part):
    """Verifies part `part` (index, parts) of the `count` mutants of the proofs' share that
    night `night` takes, past those the base configuration excludes; fails on a missed one."""
    _, proofs = share()
    excluded = [re.compile(pattern) for pattern in
                tomllib.loads((ROOT / ".cargo" / "mutants.toml").read_text()).get("exclude_re", [])]
    proofs = [mutant for mutant in proofs
              if not any(pattern.search(mutant["name"]) for pattern in excluded)]
    proofs.sort(key=lambda mutant: mutant["name"])
    random.Random("proofs").shuffle(proofs)
    start = night * count % max(len(proofs), 1)
    window = (proofs + proofs)[start:start + min(count, len(proofs))]
    index, parts = part
    picked = window[index::parts]
    outcomes = {}
    for mutant in picked:
        outcome = verify(mutant)
        outcomes.setdefault(outcome, []).append(mutant["name"])
        print(f"{outcome:9} {mutant['name']}", flush=True)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / f"proved-{index}.json").write_text(json.dumps(outcomes, indent=1))
    print({outcome: len(names) for outcome, names in outcomes.items()})
    rotten = stale()
    for pattern in rotten:
        print(f"an exclusion that matches no mutant: {pattern}")
    return 1 if outcomes.get("missed") or rotten else 0


def judge():
    """Fails on a mutant of the tests' share the tests did not catch, or on a run with none."""
    outcomes = json.loads((ROOT / "mutants.out" / "outcomes.json").read_text())["outcomes"]
    proofs = {mutant["name"] for mutant in share()[1]}
    failed = sum(not judged(outcome, proofs) for outcome in outcomes)
    return 1 if failed or not outcomes else 0


def judged(outcome, proofs):
    """Whether `outcome` passes: the tests caught its mutant, or the proofs are to."""
    mutant, summary = outcome["scenario"], outcome["summary"]
    if mutant == "Baseline":
        if summary != "Success":
            print(f"the tests fail unmutated: {summary}")
        return summary == "Success"
    if summary in ("CaughtMutant", "Unviable", "Success"):
        return True
    name = mutant["Mutant"]["name"]
    print(f"{'for the proofs: ' if name in proofs else ''}{summary:12} {name}")
    return name in proofs


def main(args):
    """Runs the command `args` names."""
    if args[:1] == ["split"]:
        split()
        return 0
    if args == ["judge"]:
        return judge()
    if len(args) == 4 and args[0] == "proved":
        index, parts = (int(n) for n in args[3].split("/"))
        return check(int(args[1]), int(args[2]), (index, parts))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
