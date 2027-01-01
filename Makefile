LAKE        ?= lake
SCAN        ?= .lake/build/bin/c17scan
BENCH       ?= .lake/build/bin/c17bench
BASE_BIN    ?=
CASE_DIR    ?= .lake/bench/cases
CASE_SIZE   ?= 1048576
ONLY        ?=
RUNS        ?= 11
TOP         ?= 20
MIN_MS      ?= 10
IR_DIR      ?= .lake/build/ir
BASE_IR_DIR ?=
FILE        ?=
FILES       ?=
SLOWER      ?=
MIN_DIFF    ?=
SHRINK_OUT  ?=
FUZZ_ITERS  ?= 5000
FUZZ_SEED   ?= 1
FUZZ_MAX    ?= 4096

ONLY_FLAG   := $(if $(ONLY),--only $(ONLY),)

.PHONY: help build build-bench build-quirks build-n2176 build-all test test-outer clean \
        scan scan-dump scan-model scan-validate \
        bench-gen bench-list bench-profile bench-profile-check bench-reads \
        bench-wall bench-instr bench-dump bench-build bench-build-clean bench-shrink bench-fuzz \
        trace-elab trace-elab-simp trace-elab-kernel \
        trace-ir trace-ir-check trace-ir-diff

help:
	@echo "Build & test:"
	@echo "  make build                 Build default targets (C17, c17scan)"
	@echo "  make build-bench           Build c17bench"
	@echo "  make build-quirks          Build Quirks library"
	@echo "  make build-n2176           Build the tools for the text of the standard"
	@echo "  make build-all             Build all of the above"
	@echo "  make test                  Run lake test (C17Examples)"
	@echo "  make test-outer            Run outer-layer OS/errno/signal/concurrency tests"
	@echo "  make clean                 Run lake clean"
	@echo ""
	@echo "Scanner (set FILE=...):"
	@echo "  make scan FILE=...         Scan FILE with timing"
	@echo "  make scan-dump FILE=...    Dump fast-path lexemes"
	@echo "  make scan-model FILE=...   Dump verified-model lexemes"
	@echo "  make scan-validate FILE=.. Validate UTF-8 only"
	@echo ""
	@echo "Benchmarks (optional: ONLY=..., CASE_DIR=..., CASE_SIZE=..., RUNS=..., BASE_BIN=...):"
	@echo "  make bench-gen             Generate benchmark cases"
	@echo "  make bench-list            List benchmark families"
	@echo "  make bench-profile         Show fast-path route coverage"
	@echo "  make bench-profile-check   Verify route coverage expectations"
	@echo "  make bench-reads           Count per-layer stream reads"
	@echo "  make bench-wall            Interleaved wall time (set BASE_BIN=... to compare)"
	@echo "  make bench-instr           Callgrind instruction counts (needs valgrind)"
	@echo "  make bench-dump            Byte-for-byte dump diff (requires BASE_BIN=...)"
	@echo "  make bench-build           Time lake build and critical path"
	@echo "  make bench-build-clean     Time clean lake build from scratch"
	@echo "  make bench-shrink FILE=... Delta-debug FILE (optional: BASE_BIN=..., SLOWER=PCT, MIN_DIFF=N)"
	@echo "  make bench-fuzz            Run coverage-guided differential fuzzer (FUZZ_ITERS=..., FUZZ_SEED=...)"
	@echo ""
	@echo "Tracing & IR (optional: ONLY=..., TOP=..., MIN_MS=..., FILES=..., BASE_IR_DIR=...):"
	@echo "  make trace-elab            Lean elaboration profiler across C17 (or FILES=...)"
	@echo "  make trace-elab-simp       Elaboration profiler filtered to simp"
	@echo "  make trace-elab-kernel     Elaboration profiler filtered to Kernel"
	@echo "  make trace-ir              Inspect emitted C (size, allocs, closures, generic calls)"
	@echo "  make trace-ir-check        Fail if any specialized C function makes a generic call"
	@echo "  make trace-ir-diff         Compare emitted C against BASE_IR_DIR=..."

# --- Build & Test ---

build:
	$(LAKE) build

build-bench:
	$(LAKE) build c17bench

build-quirks:
	$(LAKE) build Quirks

build-n2176:
	$(LAKE) build N2176

build-all: build build-bench build-quirks build-n2176

test:
	$(LAKE) test

test-outer: build build-bench
	SCAN=$(SCAN) BENCH=$(BENCH) env -u BASH_ENV bash scripts/test_outer.sh

clean:
	$(LAKE) clean

# --- Scanner ---

scan: build
	@test -n "$(FILE)" || (echo "Usage: make scan FILE=<path>" >&2; exit 2)
	$(SCAN) --time "$(FILE)"

scan-dump: build
	@test -n "$(FILE)" || (echo "Usage: make scan-dump FILE=<path>" >&2; exit 2)
	$(SCAN) --dump "$(FILE)"

scan-model: build
	@test -n "$(FILE)" || (echo "Usage: make scan-model FILE=<path>" >&2; exit 2)
	$(SCAN) --dump --model "$(FILE)"

scan-validate: build
	@test -n "$(FILE)" || (echo "Usage: make scan-validate FILE=<path>" >&2; exit 2)
	$(SCAN) --validate-only "$(FILE)"

# --- Benchmarks ---

bench-gen: build-bench
	$(BENCH) gen --dir "$(CASE_DIR)" --size "$(CASE_SIZE)" $(ONLY_FLAG)

bench-list: build-bench
	$(BENCH) list

bench-profile: build-bench
	$(BENCH) profile --dir "$(CASE_DIR)" $(ONLY_FLAG)

bench-profile-check: build-bench
	$(BENCH) profile --dir "$(CASE_DIR)" $(ONLY_FLAG) --check

bench-reads: build-bench
	$(BENCH) reads --dir "$(CASE_DIR)" $(ONLY_FLAG) --top "$(TOP)"

bench-wall: build-all
	$(BENCH) wall --dir "$(CASE_DIR)" $(ONLY_FLAG) --runs "$(RUNS)" $(BASE_BIN) $(SCAN)

bench-instr: build-all
	$(BENCH) instr --dir "$(CASE_DIR)" $(ONLY_FLAG) $(BASE_BIN) $(SCAN)

bench-dump: build-all
	@test -n "$(BASE_BIN)" || (echo "Usage: make bench-dump BASE_BIN=<path/to/c17scan>" >&2; exit 2)
	$(BENCH) dump --dir "$(CASE_DIR)" $(ONLY_FLAG) "$(BASE_BIN)" "$(SCAN)"

bench-build: build-bench
	$(BENCH) build

bench-build-clean: build-bench
	$(BENCH) build --clean

bench-shrink: build-all
	@test -n "$(FILE)" || (echo "Usage: make bench-shrink FILE=<path> [BASE_BIN=...] [SLOWER=PCT] [MIN_DIFF=N]" >&2; exit 2)
	$(BENCH) shrink \
		$(if $(SLOWER),--slower $(SLOWER),) \
		$(if $(MIN_DIFF),--min-diff $(MIN_DIFF),) \
		$(if $(SHRINK_OUT),--out "$(SHRINK_OUT)",) \
		$(BASE_BIN) "$(SCAN)" "$(FILE)"

bench-fuzz: build-bench
	$(BENCH) fuzz --dir "$(CASE_DIR)" $(ONLY_FLAG) --iters "$(FUZZ_ITERS)" --seed "$(FUZZ_SEED)" --max-size "$(FUZZ_MAX)"

# --- Tracing & IR ---

trace-elab: build-all
	$(BENCH) elab --min "$(MIN_MS)" --top "$(TOP)" $(ONLY_FLAG) $(FILES)

trace-elab-simp: build-all
	$(BENCH) elab --min "$(MIN_MS)" --top "$(TOP)" --only simp $(FILES)

trace-elab-kernel: build-all
	$(BENCH) elab --min "$(MIN_MS)" --top "$(TOP)" --only Kernel $(FILES)

trace-ir: build-all
	$(BENCH) ir --top "$(TOP)" $(ONLY_FLAG) "$(IR_DIR)"

trace-ir-check: build-all
	$(BENCH) ir --check $(ONLY_FLAG) "$(IR_DIR)"

trace-ir-diff: build-all
	@test -n "$(BASE_IR_DIR)" || (echo "Usage: make trace-ir-diff BASE_IR_DIR=<path/to/ir>" >&2; exit 2)
	$(BENCH) ir --top "$(TOP)" $(ONLY_FLAG) "$(BASE_IR_DIR)" "$(IR_DIR)"

.PHONY: elan
ELAN_HOME ?= $(HOME)/.elan
elan: $(ELAN_HOME)/bin/lake
$(ELAN_HOME)/bin/lake:
	curl -fsSL https://elan.lean-lang.org/elan-init.sh | \
	ELAN_HOME="$(ELAN_HOME)" sh -s -- \
		-y $(and ,noninteractive installation process)\
		--default-toolchain none $(and ,don't install a toolchain just yet)\
		--no-modify-path $(and ,don't inject PATH in .*profile)
