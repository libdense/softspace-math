.PHONY: lean verify pdf clean

PYTHON ?= python3

lean:
	$(PYTHON) -B -O scripts/verify_all.py --only-lean

verify:
	$(PYTHON) -B -O scripts/verify_all.py

pdf:
	$(PYTHON) -B -O paper/build_pdf.py

clean:
	find lean -name '*.olean' -delete
	rm -f paper/*.html
