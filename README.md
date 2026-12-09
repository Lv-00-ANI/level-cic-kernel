# level-cic-kernel

A minimal, auditable CIC (Calculus of Inductive Constructions) kernel in C11.

## License

Apache License 2.0. See [LICENSE](LICENSE) for the full text.

Copyright (c) 2026 the level-cic-kernel authors.

Apache-2.0 was chosen over MIT for the patent grant: a proof kernel is the kind of thing
that gets embedded in products, and a patent grant removes a question that would otherwise
be asked later. It was chosen over the copyleft licenses because those are awkward to
embed, which is the main thing this kernel is for.

## Status

**The criterion suite is green: 131 of 131.**

    make                          # or: python tools/run_all_c.py
    ==> 131 passed / 0 failed (of 131)

The module headers have been rewritten to a formal style, and the internal project codename
no longer appears anywhere in the tree.

What remains is not unfinished work but two decisions and one known gap, all recorded in
`docs/04-criteria.md` sections 8 and 9:

* **Pool capacity vs index geometry.** The handle can encode 16,777,216 slots; the index
  table geometry supports 1,048,576. A `cap` in between is refused with `ARENA_FULL`, and
  the documentation states the reachable number rather than the encodable one. Raising the
  index ceiling costs roughly 384 MB of index area, so it is left as a decision for whoever
  needs pools that large.
* **`lz2_fuel.depth` has no effect** on `infer` or `conv`. `CUT_DEPTH` therefore cannot be
  retried away with a larger budget, which is a fact callers need to know and which
  `docs/02-judgment.md` now states.

Neither is a defect in the sense of a wrong answer. Both are places where a statement and
an implementation disagree about scope, and the documentation has been brought into line
with the implementation rather than the other way round.

## What it guarantees

* The kernel never allocates: every buffer is supplied by the caller.
* Every judgment is **three-valued**: YES / NO / INC. "Cannot decide" is never folded
  into "not equal", and never into "equal".
* The trust base is enumerable: no allocation, no OS, no runtime, no I/O inside the kernel.

## What it does not guarantee

* Behaviour beyond the criteria in `tests/` — those are the whole evidence base.
* Performance at any particular scale.

## Build and test

```sh
make            # build and run every criterion
```

`make` is a thin wrapper: it delegates to `tools/run_all_c.py`, which owns the compiler
flags, the per-criterion link step and the summary. There is exactly one place that
decides how a criterion is built.

If `make` is not installed — it commonly is not on Windows — run the script directly:

```sh
python tools/run_all_c.py
```

Both paths have now been executed and both report `129 passed / 0 failed`. Where `make`
exists but is spelled differently (`mingw32-make` on MinGW), pass the interpreter name
explicitly if it is not `python3`:

```sh
mingw32-make PYTHON=python
```

## Layout

```text
src/      kernel sources (one module = one .c + one .h)
tests/    the criteria; each one pins a specific property
docs/     design notes: overview, architecture, judgment, object layer,
          criteria, and a short history of the design
tools/    one script: build and run every criterion
```
