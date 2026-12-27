PYTHON ?= python3
export SOURCE_DATE_EPOCH := 1798243200
export FORCE_SOURCE_DATE := 1
export TZ := UTC
export OPENBLAS_NUM_THREADS := 1
export OMP_NUM_THREADS := 1
export XDG_CACHE_HOME := $(CURDIR)/build/cache
export MKL_NUM_THREADS := 1
export PYTHONDONTWRITEBYTECODE := 1
export PYTHONHASHSEED := 0
export MPLCONFIGDIR := $(CURDIR)/build/mplconfig
export TMPDIR := $(CURDIR)/build/tmp

.NOTPARALLEL:
.PHONY: all setup paper diagrams figures data check evidence verify reproduce bundle
.PHONY: integer numeric recurrences initial-decay refine-contact replay
all: paper

setup:
	mkdir -p build/tmp build/mplconfig

paper: export SOURCE_DATE_EPOCH := 1798329600
paper: setup
	cd paper && latexmk -norc -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=../build first-return.tex > ../build/latexmk-output.txt 2>&1 || { tail -70 ../build/latexmk-output.txt; exit 1; }
	cp build/first-return.pdf paper/first-return.pdf

integer: setup
	$(PYTHON) replication/bounds.py
	$(PYTHON) replication/bounds.py --refine
	$(PYTHON) replication/clock.py
	$(PYTHON) replication/clock.py --refine

numeric: setup
	$(PYTHON) replication/merger.py
	$(PYTHON) replication/signed.py
	$(PYTHON) replication/contacts.py
	$(PYTHON) replication/prefactors.py

data: integer numeric

diagrams: export SOURCE_DATE_EPOCH := 1798329600
diagrams: setup
	mkdir -p build/diagrams paper/figures
	cd diagrams && for name in passage matching; do \
	  pdflatex -no-shell-escape -recorder -interaction=nonstopmode -halt-on-error -file-line-error \
	    -output-directory=../build/diagrams "$$name.tex" >"../build/diagrams/$$name.out" \
	    || { tail -40 "../build/diagrams/$$name.out"; exit 1; }; \
	done
	cp build/diagrams/passage.pdf build/diagrams/matching.pdf paper/figures/

figures: diagrams
	$(PYTHON) replication/figures.py

check: setup
	$(PYTHON) scripts/check.py
	$(PYTHON) replication/observables.py

evidence: setup
	$(PYTHON) scripts/verify_evidence.py

initial-decay: setup
	$(PYTHON) scripts/initial_decay.py

refine-contact: setup
	$(PYTHON) replication/observables.py --refine

recurrences: setup
	$(PYTHON) scripts/check_recurrences.py

reproduce: data figures paper recurrences initial-decay refine-contact check

verify:
	sha256sum --check --quiet SHA256SUMS

bundle: verify evidence check
	$(PYTHON) scripts/package.py

replay: setup verify
	$(PYTHON) scripts/replay.py
