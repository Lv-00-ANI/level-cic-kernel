# open-kernel

A minimal, auditable CIC (Calculus of Inductive Constructions) kernel in C11.

> **Status: usable, still being polished.** The kernel and its criteria build and run
> as they stand; the package builds with `make` and the criteria report their results.
>
> Two items are outstanding and are stated here rather than discovered later:
>
> * **No license file.** The license has not been chosen, so this tree is not yet
>   redistributable. Nothing else here depends on that choice.
> * **Comment style is uneven.** The four core headers and the architecture notes have
>   been rewritten to a formal style; roughly a third of the remaining files still
>   carry narration that belongs in `docs/05-history.md` rather than beside the code.
>
> Measured: 20 modules, 125 criteria, 122 passing. The three that do not pass are
> documented in `docs/04-criteria.md` section 2, with the assertion that fails in each.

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

That path is the one used for every result quoted in `docs/`; the `make` target has not
been exercised in this tree, because the development machine has no `make`. The target
does nothing except call the script, so the two agree by construction rather than by
test — a distinction worth keeping in mind.

## Layout

```text
src/      kernel sources (one module = one .c + one .h)
tests/    the criteria; each one pins a specific property
docs/     design notes: overview, architecture, judgment, object layer,
          criteria, and a short history of the design
tools/    one script: build and run every criterion
```
