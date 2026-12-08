# open-kernel

A minimal, auditable CIC (Calculus of Inductive Constructions) kernel in C11.

> **Status: export in progress.** This tree is a verbatim copy of the kernel and its
> criteria; the comments are being rewritten to a formal style and the historical
> narrative is being moved into `docs/`. Until that is finished, expect comments that
> still carry process history.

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

## Layout

```text
src/      kernel sources (one module = one .c + one .h)
tests/    the criteria; each one pins a specific property
docs/     design notes (being reorganised)
tools/    the few scripts needed to run the criteria
```
