# [Useful resources](https://cppreference.com/c/links)
# [n2176 (C17 FDIS) — C17/C18 final draft.](https://files.lhmouse.com/standards/ISO%20C%20N2176.pdf)

N2176_URL := "https://files.lhmouse.com/standards/ISO%20C%20N2176.pdf"

.PHONY: check
check:
	brew bundle check
N2176.pdf:
	curl -o $@ -fsSL $(N2176_URL)
N2176.stext.json: N2176.pdf
	mutool draw -F stext.json $< "28-149,353-356" > $@
# all pages: 1-534
N2176.html: N2176.stext.json
	lake exe N2176 > $@ < $<
