#!/usr/bin/env python3
"""extract_intel.py SDM.pdf: the mnemonics of Intel's manual (combined volumes 1-4), from the "Instruction Set Reference"
table of contents (chapters 3 to the end of volume 2's own listing, which also holds VMX, SGX, Key Locker, AMX and the
rest): one line "MNEMONIC<TAB>title<TAB>line" per chapter heading, mnemonics with a "/" (two forms, one heading) kept
together. Needs pdftotext (poppler-utils). Order number 325462; fetched from https://cdrdv2.intel.com/v1/dl/getContent/671200 .
AMD's own instructions (SVM, clzero, monitorx, rdpru, invlpgb, skinit, ...) are not in this manual: see AMD64 APM vol 3."""
import re, subprocess, sys
text = subprocess.run(["pdftotext", sys.argv[1], "-"], capture_output=True, check=True).stdout.decode("utf-8")
pat = re.compile(r"^([A-Z][A-Z0-9/]{1,40})\u2014(.*?)\.? *(?:\. ){3,}.*\d+-\d+\s*$")
seen = set()
for ln, line in enumerate(text.splitlines(), 1):
    m = pat.match(line.rstrip("\n"))
    if m and m.group(1) not in seen:
        seen.add(m.group(1))
        print(f"{m.group(1)}\t{m.group(2).strip()}\t{ln}")
