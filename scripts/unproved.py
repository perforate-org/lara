"""The code of lara-graph that Verus does not prove, listed so that nothing joins it unseen.

`check` lists what lies outside the proofs now and fails when that differs from
`scripts/unproved.txt`; `update` writes the list anew. Whatever a change moves out of the proofs
(an `external_body`, an `external` function, a trusted specification, code compiled only outside
Verus or only with a feature Verus does not build, a module Verus never reads, a function no
`verus_verify` or `verus!` reaches) then shows in the diff of the list, to be argued for in review
and in the README's "Not proved" section, or proved instead.
"""

import itertools
import pathlib
from collections import Counter
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "crates" / "lara-graph" / "src"
LIST = ROOT / "scripts" / "unproved.txt"

# Attributes and calls that put code outside the proofs, or trust what is said of it.
MARKERS = [
    ("external_body", re.compile(r"external_body")),
    ("external", re.compile(r"verifier::external\b(?!_)|verus_verify\(external\)")),
    ("trusted spec", re.compile(r"external_fn_specification|external_trait_specification|"
                                r"external_type_specification|assume_specification")),
    ("assume", re.compile(r"\bassume\(|\badmit\(")),
    ("outside verus", re.compile(r"#\[cfg\((?:all\(.*)?not\(verus_keep_ghost\)")),
    # Verus builds with the default features and `verus`: code behind the others, or behind the
    # absence of `std`, is not read.
    ("feature not verified", re.compile(r"#\[cfg\((?:all\(|any\()?.*(?:feature = \"(?:mmap|petgraph|"
                                        r"ic-stable-structures)\"|not\(feature = \"std\"\))")),
]

ITEM = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:const\s+|unsafe\s+)?"
                  r"(fn|impl|mod|struct|enum|trait|let|type|macro_rules!)\b(.*)")


USE = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?use\b")

TESTS = re.compile(r"^\s*#\[cfg\(test\)\]")


def tested(path):
    """Test code, which no build of the library compiles."""
    parts = path.relative_to(SRC).parts
    return "tests" in parts or path.name == "tests.rs"


def short(found):
    """An item's keyword and name, from its `ITEM` match."""
    rest = re.sub(r"\s+", " ", found.group(2)).strip()
    if found.group(1) == "impl":
        return f"impl {rest.split('{')[0].strip()}"
    name = re.split(r"[({<=:;]| where ", rest, maxsplit=1)[0].strip()
    return f"{found.group(1)} {name}".strip()


def next_code(lines, j):
    """The first line from `j` on that is code: past comments, blank lines and attributes."""
    open_brackets = 0
    for line in lines[j:]:
        bare = line.strip()
        if open_brackets > 0 or bare.startswith("#"):
            open_brackets += bare.count("[") - bare.count("]")
        elif bare and not bare.startswith("//"):
            return line
    return ""


def enclosing(lines, i):
    """The item around line `i`: the nearest before it that is indented less."""
    depth = len(lines[i]) - len(lines[i].lstrip())
    for line in reversed(lines[:i]):
        found = ITEM.match(line)
        if found and found.group(1) != "let" and len(line) - len(line.lstrip()) < depth:
            return f"in {short(found)}"
    return "?"


def item_at(lines, i):
    """The item the attribute on line `i` applies to, in short: the item it is on, or, on a
    statement or a field, the item around it. None for an import."""
    attribute = lines[i]
    inline = attribute.split("]", 1)[1].strip() if "]" in attribute else ""
    target = inline or next_code(lines, i + 1)
    if USE.match(target):
        return None
    found = ITEM.match(target)
    return short(found) if found and not inline else enclosing(lines, i)


def kinds_in(line):
    """The markers on `line` that leave the proofs, unless it is a comment."""
    if line.lstrip().startswith("//"):
        return []
    return [kind for kind, marker in MARKERS if marker.search(line)]


def marked(lines):
    """The kind and item of each place in a module's `lines` outside the proofs, up to its tests."""
    code = list(itertools.takewhile(lambda line: not TESTS.match(line), lines))
    places = ((kind, "call" if kind == "assume" else item_at(code, i))
              for i, line in enumerate(code) for kind in kinds_in(line))
    return [(kind, item) for kind, item in places if item is not None]


FN = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:const\s+)?(?:unsafe\s+)?fn\s+(\w+)")

BLOCK = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:impl|trait|mod)\b|^\s*verus!\s*\{")

# Attributes that put an item in the proofs: Verus verifies it, or holds it as a specification.
VERIFIED = re.compile(r"verus_verify|verus_spec|verifier::")


def statements(code):
    """Each line of `code` that is code, with the attributes on it joined."""
    attributes, open_brackets = [], 0
    for line in code:
        bare = line.strip()
        if open_brackets > 0 or bare.startswith("#"):
            attributes.append(bare)
            open_brackets += bare.count("[") - bare.count("]")
        elif bare and not bare.startswith("//"):
            yield line, " ".join(attributes)
            attributes = []


def checked(said):
    """Whether the attributes `said` put an item in the proofs, in Kani's proofs, or in the list
    already."""
    return VERIFIED.search(said) is not None or "cfg(kani)" in said or any(kinds_in(said))


def unmarked(lines):
    """The functions of a module's `lines` that Verus compiles but never verifies: outside
    `verus!` and with no `verus_verify`, neither on them nor on an item around them, and not
    already listed by a marker of their own or of an item around them."""
    code = list(itertools.takewhile(lambda line: not TESTS.match(line), lines))
    out, around, depth = [], [], 0
    for line, said in statements(code):
        covered = checked(said) or any(covers for _, covers in around)
        found = FN.match(line)
        if found and not covered:
            out.append(("unmarked", f"fn {found.group(1)}"))
        if BLOCK.match(line) and "{" in line:
            around.append((depth, covered or line.strip().startswith("verus!")))
        depth += line.count("{") - line.count("}")
        while around and depth <= around[-1][0]:
            around.pop()
    return out


def unread(path, text):
    """Whether the parent of the module at `path` declares it behind a feature Verus does not
    build, so that Verus never reads it."""
    parent = path.parent.with_suffix(".rs")
    behind = ("feature not verified", f"mod {path.stem}")
    return parent.exists() and behind in marked(parent.read_text().splitlines())


def places(path):
    """The kind and item of each place in the module at `path` outside the proofs."""
    text = path.read_text()
    if "verus" not in text:
        return [("module", "never read by Verus")]
    lines = text.splitlines()
    return marked(lines) + ([] if unread(path, text) else unmarked(lines))


def listed():
    """Every place outside the proofs, as `path: kind: item` lines."""
    return sorted(f"{path.relative_to(ROOT).as_posix()}: {kind}: {item}"
                  for path in SRC.rglob("*.rs") if not tested(path)
                  for kind, item in places(path))


def main():
    """Checks the list, or writes it."""
    now = listed()
    if sys.argv[1:] == ["update"]:
        LIST.write_text("".join(f"{line}\n" for line in now))
        return 0
    if sys.argv[1:] != ["check"]:
        print("usage: unproved.py check|update", file=sys.stderr)
        return 2
    kept = LIST.read_text().splitlines() if LIST.exists() else []
    added = sorted((Counter(now) - Counter(kept)).elements())
    gone = sorted((Counter(kept) - Counter(now)).elements())
    for line in added:
        print(f"+ {line}")
    for line in gone:
        print(f"- {line}")
    if added or gone:
        print("The code outside the proofs changed: prove it, or run "
              "`python3 -B scripts/unproved.py update` and say why in the README.",
              file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
