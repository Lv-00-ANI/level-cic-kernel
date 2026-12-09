#!/usr/bin/env python3
"""check_shared_cases.py -- every shared `case` branch must be registered.

WHY THIS GATE EXISTS

    Eight defects in this kernel had one shape: two or more `case` labels fell through
    to the same body, but the tags were not actually the same shape. Each was found by
    hand, and none by a failing criterion:

        FIX and CONSTRUCT sharing a branch        field order read inverted
        the shared `two_children` label           a scalar pushed as a term handle
        `mentions` looking at `a` but not `c`     indirect self-reference missed
        `invariant` checking Construct but not Case
        Fix still jumping to `two_children`       a table header pushed as a term
        `mentions` returning 0 for four tags      same miss, four more shapes
        `inf_idx_has_var` returning 0             opposite to its own contract
        `LetIn` treated as absent in head position  a zeta-redex hides the body

    All eight were reachable, all eight were silent, and the suite was green throughout.

WHAT IS CHECKED

    A "shared branch" is a run of two or more consecutive `case LZ2_...:` labels with
    no body between them, followed by a body. Each such run is identified by
    (file, first label, sorted set of labels) and must appear in the baseline file.

    The baseline may only shrink. Adding a shared branch requires adding it to the
    baseline, which is a visible act: it puts the question "are these tags the same
    shape?" in front of a reviewer.

WHAT IS NOT CHECKED

    Whether the registered branches are actually safe. The baseline records what was
    audited and what conclusion was reached; it cannot re-derive the conclusion. A gate
    that claimed to decide shape-equivalence would be wrong in exactly the cases that
    matter -- the ones where someone believed the shapes matched.
"""

import io
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
BASE = os.path.join(ROOT, "tools", "shared_cases.baseline.tsv")

CASE = re.compile(r"^\s*case\s+([A-Z][A-Z0-9_]*)\s*:\s*(\{)?\s*$")


def strip_comments(text):
    text = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    text = re.sub(r"//[^\n]*", "", text)
    return text


def scan():
    """Yield (file, labels) for each run of two or more unbroken case labels."""
    found = []
    for name in sorted(os.listdir(SRC)):
        if not name.endswith(".c"):
            continue
        raw = io.open(os.path.join(SRC, name), encoding="utf-8", errors="replace").read()
        lines = strip_comments(raw).split("\n")
        run = []
        for line in lines:
            m = CASE.match(line)
            if m:
                run.append(m.group(1))
                continue
            if run:
                if len(run) >= 2:
                    found.append((name, tuple(run)))
                run = []
        if len(run) >= 2:
            found.append((name, tuple(run)))
    return found


def load_baseline():
    if not os.path.exists(BASE):
        return None
    entries = set()
    for line in io.open(BASE, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split("\t")
        if len(parts) != 2:
            continue
        entries.add((parts[0], tuple(sorted(parts[1].split(",")))))
    return entries


def main():
    found = scan()
    base = load_baseline()
    if base is None:
        print("check_shared_cases: FAIL  baseline missing: %s" % BASE)
        return 1

    cur = {(f, tuple(sorted(labels))) for f, labels in found}
    new = sorted(cur - base)
    gone = sorted(base - cur)

    print("check_shared_cases: %d shared branches, baseline %d" % (len(cur), len(base)))
    if new:
        print()
        for f, labels in new:
            print("  NEW  %-16s %s" % (f, ", ".join(labels)))
        print()
        print("  A shared branch was added. Answer, for each of these labels:")
        print("    are the tags the same shape on every field this body touches?")
        print("  If yes, register it in %s with a note." % os.path.basename(BASE))
        print("  If no, split the branch.")
        return 1
    if gone:
        for f, labels in gone:
            print("  GONE %-16s %s  (remove from the baseline)" % (f, ", ".join(labels)))
        print()
        print("  check_shared_cases: the baseline may only shrink -- please update it.")
        return 1
    print("  OK  every shared branch is registered")
    return 0


if __name__ == "__main__":
    sys.exit(main())
