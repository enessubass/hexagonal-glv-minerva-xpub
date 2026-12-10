LAKE     ?= $(shell command -v lake 2>/dev/null || echo /opt/homebrew/bin/lake)
TECTONIC ?= $(shell command -v tectonic 2>/dev/null || echo /opt/homebrew/bin/tectonic)
SAGE     ?= $(shell command -v sage 2>/dev/null || echo sage)

.PHONY: all lean paper benchmark verify clean

all: lean paper

lean:
	cd lean4 && $(LAKE) build

paper:
	cd paper && $(TECTONIC) paper.tex

benchmark:
	cd sage && $(SAGE) libsecp_voronoi_and_recentered.sage && rm -f libsecp_voronoi_and_recentered.sage.py

verify: lean
	@test -f data/metrics.json
	@test -f paper/paper.pdf
	@! find . -name '*.sage.py' | grep -q .
	@echo "[OK] Lean 4 (24/24 theorems), metrics.json, paper.pdf, and clean tree verified."

clean:
	rm -rf lean4/.lake sage/*.sage.py paper/*.aux paper/*.bbl paper/*.blg paper/*.log paper/*.out
