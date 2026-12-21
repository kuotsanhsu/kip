# [Useful resources](https://cppreference.com/c/links)
# [n2176 (C17 FDIS) — C17/C18 final draft.](https://files.lhmouse.com/standards/ISO%20C%20N2176.pdf)

N2176_URL := "https://files.lhmouse.com/standards/ISO%20C%20N2176.pdf"
# Lake reads the lakefile of the workspace root; the executables still run in this directory.
LAKE ?= lake
ROOT := ../..
# Pages sit at the paths of their modules under `HTML`, as doc-gen4's do under `.lake/build/doc`:
# this one, of `C17.ISO`, at /C17/ISO/.
HTML := $(ROOT)/.lake/build/html
OUT := $(HTML)/C17/ISO
# Empty: `serve` picks its own default.
PORT ?=

.DELETE_ON_ERROR:
.PHONY: check html serve
check:
	brew bundle check
$(OUT):
	mkdir -p $@
$(OUT)/N2176.pdf: | $(OUT)
	curl -o $@ -fsSL $(N2176_URL)
$(OUT)/N2176.stext.json: $(OUT)/N2176.pdf
	mutool draw -F stext.json $< "28-149,353-356" > $@
# all pages: 1-534
$(OUT)/index.html: $(OUT)/N2176.stext.json N2176.lean
	$(LAKE) -d $(ROOT) exe N2176 > $@ < $<
$(OUT)/n2176.css $(OUT)/doc_toc.js: $(OUT)/%: % | $(OUT)
	cp $< $@
html: $(OUT)/index.html $(OUT)/n2176.css $(OUT)/doc_toc.js
serve: html
	$(LAKE) -d $(ROOT) exe serve $(HTML) $(PORT)
