# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lemon4ksan

# Make recipes for hiss, the same as the Justfile's (which stays). `make`
# lists them. Recipes that take arguments read variables instead:
#
#   make check TARGET=src          make test PATTERN=tests/lean
#   make crap TARGET=. THRESHOLD=30
#
# The tools are variables too, e.g. make lean-gen PYTHON=python3.12 or
# make build-cli GOOSE=/path/to/goose. On Windows, run it from a POSIX shell
# (Git Bash or MSYS2) with GNU make; build-cli then builds bin/hiss.exe with
# tools/gcc_noavx.cmd as the C compiler, as the Justfile does.

GOOSE     ?= goose
GOOSE_LIT ?= goose-lit
LAKE      ?= lake
RUFF      ?= ruff
TARGET    ?= .
PATTERN   ?= tests
THRESHOLD ?= 25.0

ifeq ($(OS),Windows_NT)
PYTHON   ?= python
EXE      := .exe
CLI_ENV  := GOOSE_CC="$(CURDIR)/tools/gcc_noavx.cmd"
else
PYTHON   ?= python3
EXE      :=
CLI_ENV  :=
endif

LEAN_TARGETS := Hiss HissTests HissAnserProofs HissIcuProofs

.DEFAULT_GOAL := help

.PHONY: help check test lit crap fmt fmt-check build-cli lean-build lean-gen \
        lean-gen-check lean-test anser-gen anser-gen-check anser-proofs icu-gen \
        icu-gen-check verify-all license-check license-fix lint

help: ## list the targets
	@grep -E '^[a-z-]+:.*## ' $(MAKEFILE_LIST) | sed -e 's/:.*## /\t/' | expand -t 18

check: ## goose-lit check TARGET (default .)
	$(GOOSE_LIT) check "$(TARGET)"

test: ## goose-lit PATTERN (default tests)
	$(GOOSE_LIT) "$(PATTERN)"

lit: ## the same as test
	$(GOOSE_LIT) "$(PATTERN)"

crap: ## goose-lit crap TARGET, THRESHOLD (default 25.0)
	$(GOOSE_LIT) crap "$(TARGET)" --threshold $(THRESHOLD)

fmt: ## goose format .
	$(GOOSE) format .

fmt-check: ## goose format --check .
	$(GOOSE) format --check .

build-cli: ## bin/hiss, built with goose -O2
	mkdir -p bin
	$(CLI_ENV) $(GOOSE) build -O2 -o bin/hiss$(EXE) cli/main.goose

lean-build: ## lake build in lean/
	cd lean && $(LAKE) build

lean-gen: ## tools/lean_gen.py
	$(PYTHON) tools/lean_gen.py

lean-gen-check: ## tools/lean_gen.py --check
	$(PYTHON) tools/lean_gen.py --check

lean-test: build-cli lean-gen ## build-cli, lean-gen, then the Lean targets
	cd lean && $(LAKE) build $(LEAN_TARGETS)

anser-gen: ## tools/verify_anser.py
	$(PYTHON) tools/verify_anser.py

anser-gen-check: ## tools/verify_anser.py --check
	$(PYTHON) tools/verify_anser.py --check

anser-proofs: ## lake build HissAnserProofs
	cd lean && $(LAKE) build HissAnserProofs

icu-gen: ## tools/verify_icu.py
	$(PYTHON) tools/verify_icu.py

icu-gen-check: ## tools/verify_icu.py --check
	$(PYTHON) tools/verify_icu.py --check

verify-all: fmt-check check test build-cli lean-gen-check anser-gen-check license-check ## every check, then the Lean targets
	cd lean && $(LAKE) build $(LEAN_TARGETS)

license-check: ## tools/licensing.py --check
	$(PYTHON) tools/licensing.py --check

license-fix: ## tools/licensing.py --fix
	$(PYTHON) tools/licensing.py --fix

lint: ## ruff check tools/
	$(RUFF) check tools/
