# Use the supplied LNCS class and bibliography style without modifying them.
export TEXINPUTS := ./llncs//:
export BSTINPUTS := ./llncs//:

CETA ?= ceta

.PHONY: all audit
all:
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

audit:
	python3 audit_results.py --ceta "$(CETA)"
