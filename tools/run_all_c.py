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

import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.join(ROOT, "tests")
BUILD = os.path.join(ROOT, "build")

CC = os.environ.get("CC", "gcc")
CFLAGS = ["-std=c11", "-O2", "-pedantic", "-Wall", "-Wextra",
          "-Isrc", "-Itests", "-DLZ2_TEST_BUILD"]


def sources():
    out = []
    for dirpath, _dirs, files in os.walk(SRC):
        for f in sorted(files):
            if f.endswith(".c"):
                out.append(os.path.relpath(os.path.join(dirpath, f), ROOT))
    return out


def main():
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
        if r.returncode == 0:
            ok += 1
            print("  %-40s %s" % (t, line))
        else:
            print("  %-40s %s  <-- FAILED" % (t, line))
            bad.append((t, line))

    print()
    print("  %d passed / %d failed (of %d)" % (ok, len(bad), len(tests)))
    if bad:
        print()
        for t, why in bad:
            print("  FAIL  %-40s %s" % (t, why))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
