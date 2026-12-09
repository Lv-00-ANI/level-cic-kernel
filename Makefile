# level-cic-kernel -- build and run every criterion.
#
#   make          build and run the whole criterion suite
#   make check    same, quiet
#   make clean    remove build/
#
# This file is a thin wrapper. It does NOT compile anything itself: it delegates to
# `tools/run_all_c.py`, which owns the compiler flags, the per-criterion link step and
# the summary line. There is exactly one place that decides how a criterion is built.
#
# An earlier version of this file also declared SRCS / TESTS / CFLAGS. Nothing used
# them, and a reader would reasonably conclude that `make` drives the compiler. It did
# not. Declaring a compile recipe that is never invoked is worse than having no recipe:
# it invites someone to "fix" the flags here and wonder why nothing changes.
#
# Override the interpreter if `python3` is not the name on your system:
#
#   make PYTHON=python
#
# On Windows `make` itself is often absent. Use the script directly instead:
#
#   python tools/run_all_c.py

PYTHON ?= python3
BIN    := build

.PHONY: all check clean

all: check

$(BIN):
	@mkdir -p $(BIN)

check: | $(BIN)
	@$(PYTHON) tools/run_all_c.py

clean:
	@rm -rf $(BIN)