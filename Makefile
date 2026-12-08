# open-kernel -- build and run every criterion.
#
#   make          build and run the whole criterion suite
#   make check    same, quiet
#   make clean

CC      ?= gcc
CSTD    ?= -std=c11
OPT     ?= -O2
WARN    ?= -pedantic -Wall -Wextra -Wconversion -Wshadow -Wswitch -Werror=switch
INC     ?= -Isrc -Itests
DEFS    ?= -DLZ2_TEST_BUILD
CFLAGS  ?= $(CSTD) $(OPT) $(WARN) $(INC) $(DEFS)

SRCS    := $(wildcard src/*.c)
TESTS   := $(wildcard tests/*.c)
BIN     := build

.PHONY: all check clean
all: check

$(BIN):
	@mkdir -p $(BIN)

check: | $(BIN)
	@python3 tools/run_all_c.py

clean:
	@rm -rf $(BIN)
