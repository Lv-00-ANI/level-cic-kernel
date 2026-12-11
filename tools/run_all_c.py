#!/usr/bin/env python3
"""run_all_c.py -- build and run every criterion in ``tests/``.

Each criterion is a self-contained C program: it compiles against every source file in
``src/`` and prints a final ``PASS n/m`` line. This runner compiles them one at a time,
runs them, and reports a summary.

Deliberately minimal: there is no cache, no parallelism and no source-level locking --
the package is meant to be inspectable, and a reader should be able to predict exactly
what this script does.

Exit status: 0 if every criterion reported ``PASS n/n`` and exited 0, else 1.
"""

import io
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.join(ROOT, "tests")
BUILD = os.path.join(ROOT, "build")

CC = os.environ.get("CC", "gcc")
CFLAGS = ["-std=c11", "-O2", "-pedantic", "-Wall", "-Wextra",
          "-Isrc", "-Itests", "-DLZ2_TEST_BUILD"]

BASELINE = os.path.join(ROOT, "tools", "assert_counts.baseline.tsv")


def parse_counts(line):
    """`PASS a/b` -> b, the number of assertions the criterion actually ran. None if the
    line is not of that shape (a few criteria print a different summary; they have no
    denominator to compare)."""
    m = re.search(r"PASS\s+(\d+)\s*/\s*(\d+)", line or "")
    if not m:
        return None
    return int(m.group(2))


def load_baseline():
    """test name -> assertion count. Absent file means "not established yet"."""
    if not os.path.exists(BASELINE):
        return None
    out = {}
    for raw in io.open(BASELINE, encoding="utf-8"):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split("\t")
        if len(parts) >= 2 and parts[1].isdigit():
            out[parts[0]] = int(parts[1])
    return out


def save_baseline(seen):
    lines = [
        "# assert_counts.baseline.tsv -- how many assertions each criterion runs.",
        "#",
        "# A criterion that runs fewer assertions still prints 'PASS n/n' and still exits",
        "# 0. The denominator is therefore part of what is being pinned: it may grow,",
        "# never shrink. Lower it here on purpose, never by accident.",
        "#",
        "# Regenerate with: python tools/run_all_c.py --update-baseline",
    ]
    for t in sorted(seen):
        lines.append("%s\t%d" % (t, seen[t]))
    io.open(BASELINE, "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
    print("  baseline written: %s (%d criteria)" % (os.path.basename(BASELINE), len(seen)))



def sources():
    out = []
    for dirpath, _dirs, files in os.walk(SRC):
        for f in sorted(files):
            if f.endswith(".c"):
                out.append(os.path.relpath(os.path.join(dirpath, f), ROOT))
    return out


def main():
    update = "--update-baseline" in sys.argv
    seen = {}
    baseline = None if update else load_baseline()
    os.makedirs(BUILD, exist_ok=True)
    srcs = sources()
    if not srcs:
        print("FAIL: no sources under src/")
        return 1

    tests = sorted(f for f in os.listdir(TESTS) if f.endswith(".c"))
    if not tests:
        print("FAIL: no criteria under tests/")
        return 1

    print("=" * 72)
    print("level-cic-kernel: %d source files, %d criteria" % (len(srcs), len(tests)))
    print("=" * 72)

    ok = 0
    bad = []
    for t in tests:
        exe = os.path.join(BUILD, t[:-2] + (".exe" if os.name == "nt" else ""))
        rel_t = os.path.join("tests", t)
        # Remove a stale binary before linking.
        #
        # Without this the link fails with "cannot open output file" whenever a
        # previous run left the same executable still running or otherwise held open.
        # That failure is reported as COMPILE FAIL, which is a false alarm: the
        # criterion itself is fine. It was observed on Windows, on a different test
        # each run, which is what made it worth fixing rather than working around.
        try:
            os.remove(exe)
        except OSError:
            pass
        b = subprocess.run([CC] + CFLAGS + ["-o", exe, rel_t] + srcs,
                           cwd=ROOT, capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        if b.returncode != 0:
            print("  %-40s COMPILE FAIL" % t)
            first = [l for l in (b.stderr or "").split("\n") if "error" in l]
            if first:
                print("      %s" % first[0].strip()[:100])
            bad.append((t, "compile"))
            continue

        r = subprocess.run([exe], capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        tail = [l.strip() for l in (r.stdout or "").split("\n") if l.strip().startswith("PASS ")]
        line = tail[-1] if tail else "(no PASS line)"
        counts = parse_counts(line)
        if counts is not None:
            seen[t] = counts
        if r.returncode == 0:
            ok += 1
            print("  %-40s %s" % (t, line))
        else:
            print("  %-40s %s  <-- FAILED" % (t, line))
            bad.append((t, line))

    # ------------------------------------------------------------------
    # Did any criterion run FEWER assertions than it used to?
    #
    # The check above only looks at exit status, and a criterion that skips assertions
    # still exits 0 when the ones it did run all passed. The printed line then reads
    # "PASS 12/12" instead of "PASS 16/16": the denominator shrank, the verdict stayed
    # green, and nothing said so.
    #
    # This is not hypothetical. Enlarging `struct lz2_tnode` pushed fourteen criteria over
    # their fixed buffer sizes; `arena_init` failed, the `(void)` in front of it swallowed
    # the error, and those criteria quietly ran nothing while reporting success.
    #
    # A denominator is therefore part of the criterion: it may grow, never shrink.
    # ------------------------------------------------------------------
    shrunk = []
    if baseline is not None:
        for t in sorted(seen):
            was = baseline.get(t)
            now = seen[t]
            if was is not None and now < was:
                shrunk.append((t, was, now))

    print()
    print("  %d passed / %d failed (of %d)" % (ok, len(bad), len(tests)))
    if shrunk:
        print()
        for t, was, now in shrunk:
            print("  SHRUNK %-38s %d -> %d assertions" % (t, was, now))
        print("      A criterion that runs fewer assertions still reports n/n.")
        print("      Grow the count, or lower the baseline on purpose with")
        print("      `python tools/run_all_c.py --update-baseline`.")
    if bad:
        print()
        for t, why in bad:
            print("  FAIL  %-40s %s" % (t, why))
    if update:
        save_baseline(seen)
        return 0
    if baseline is None and seen:
        print()
        print("  NOTE  no baseline yet; run --update-baseline once to pin the counts.")
    return 1 if (bad or shrunk) else 0


if __name__ == "__main__":
    sys.exit(main())
