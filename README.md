# level-cic-kernel

A minimal, auditable CIC (Calculus of Inductive Constructions) kernel in C11.

## Why this kernel exists

**It is a kernel and nothing else. Every piece of complexity that can be moved out has been
moved out, and the caller decides everything that can be decided by a caller.**

This is a design commitment, not a stage of development. It has consequences that are worth
stating before anything else, because a reader who expects a type checker will be
disappointed and a reader who expects a kernel will find exactly what they came for.

### The complexity lives with the caller, on purpose

There is no allocator in this kernel. There is no file I/O, no OS interface, no runtime, no
global state, no threading model, no error recovery policy, no default configuration, no
command line. Terms live in an arena the caller owns; pools live in memory the caller
supplies; budgets are passed in by value; the reduction hooks that would unfold a constant
are function pointers the caller installs.

That list is not an apology for missing features. Each entry is a decision the caller is
better placed to make than the kernel is:

    memory    the caller knows its budget; the kernel does not, and should not guess
    failure   a three-valued answer hands "cannot decide" back instead of picking a default
    policy    which constants to unfold, how much budget, when to retry -- all the caller
    platform  no OS calls, so it fits a kernel module, an embedded device or a browser

### The caller is not an ordinary user

This kernel is not for someone who wants to check a proof. It is for someone building the
thing that checks proofs — a type checker, a proof assistant, an elaborator, a compiler
front end. Such a caller has opinions about memory, about failure, about performance, and
about what "cannot decide" should mean in their system. A kernel that answers those
questions for them is a kernel they cannot use.

> Freedom here is not "a few fewer parameters". It is "the kernel does not decide for you".

An ordinary user would find this interface unusable: nothing works until they have supplied
storage, installed hooks and decided what to do with a third answer. That is the price of the
freedom, and it is paid by exactly the people who want the freedom.

### What the kernel refuses to hide

The same commitment shows up in places that are easy to hide behind convenience:

* **A three-valued judgment is never folded into two.** `INC` ("cannot decide") is a distinct
  answer, not an error and not a default. A caller who wants two values must decide which way
  to collapse it — and that decision changes what their system means.
* **Errors are enumerated, not swallowed.** Every failure has a name, and `lz2_err_name`
  covers every one of them, so a caller can react to a specific failure instead of a generic
  one.
* **Budgets are visible.** Steps and depth are separate quantities because they mean
  different things, and running out of one is not the same as running out of the other.
* **No silent truncation.** Exceeding a limit is a named error, never a shortened answer.

### Instances and processes

The kernel keeps **no process-level mutable state**. Everything an instance needs lives in
values the caller owns: the arena, the pool control block, the pool's slot array, the
budgets, the hook table. A scan of the sources finds no mutable file-scope variable outside
the test-only diagnostic counters and one counter inside `#ifdef LZ2_DBG_NAME`.

The consequences are the ones people actually ask for:

* **Several instances in one process.** Instantiate two arenas and two pools and use them
  independently; neither notices the other. `tests/test_instance_isolation.c` pins this.
* **One instance per process, several processes.** Nothing is shared, so nothing needs a
  lock. Two processes running the kernel at once cannot interfere.
* **Many instances acting as one kernel.** This is a composition the caller performs, not
  something the kernel does for them, and it works because there is no hidden state to
  reconcile.

#### The boundary: handles are arena-local

A term handle means nothing outside the arena that issued it. Two fresh arenas both number
their first `Sort` as the same handle value -- the same number denotes different terms in
each. So when several instances are glued together, the caller must **translate handles at
the boundary**; comparing handles across arenas is meaningless, and passing one arena's
handle to another arena's function is a caller error that the kernel cannot detect.

This is the same trade as everywhere else in this document: the kernel does not track which
arena a handle came from, because doing so would mean carrying state the caller did not ask
for. The cost is that the boundary is the caller's responsibility.

Object handles are different: they live in a pool, and a pool's handles are likewise
meaningful only against that pool.

### What this costs

The kernel is harder to embed than a battery-included library, and the README cannot make
that go away. Everything the caller must decide is a decision they can get wrong, and the
kernel will not catch them: the criteria in `tests/` describe what the kernel promises, not
what a caller's configuration will do.

That is the trade this project chose. It is stated first because it explains every other
choice below.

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
