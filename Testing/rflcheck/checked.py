#!/usr/bin/env python3
"""checked.py: the gate's check of CHECKED.md, without Lean. A line whose text, nano (B2.bin) or code no longer has its hash is
rewritten to ONLY TESTED, and the status is 1."""
import os, sys, tempfile
import check

HEAD = """# Programs compiled with nano, and whether nano's reading of their text was checked

Written by `check.sh`; `checked.py` compares the hashes. Anything not listed here, or listed as ONLY TESTED, is not proved.

| program | sha256 of the text | sha256 of the code | processor | label | sha256 of B2.bin |
|---|---|---|---|---|---|
"""

def main():
    table = open(check.TABLE).read()
    assert table.startswith(HEAD), "CHECKED.md: unknown heading"
    version = check.sha(open(check.B2, "rb").read())
    rows, stale = [], []
    for line in table[len(HEAD):].split("\n"):
        if not line:
            continue
        name, text_sha, code_sha, proc, label, b2 = line.strip("| ").split(" | ")
        assert proc == "riscv" and label in ("PROVED BY RFL", "PROVED AFTER REWRITING", "ONLY TESTED"), line
        with tempfile.TemporaryDirectory() as out:
            text = b"".join(open(f, "rb").read() for f in check.files_of(check.R + "/" + name))
            open(out + "/text.nano", "wb").write(text)
            fits = check.sha(text) == text_sha and b2 == version and check.sha(check.code_of(out + "/text.nano", out) or b"") == code_sha
        if not fits:
            stale.append(name)
            label = "ONLY TESTED"
        rows.append(f"| {name} | {text_sha} | {code_sha} | {proc} | {label} | {b2} |")
    open(check.TABLE, "w").write(HEAD + "\n".join(rows) + "\n")
    for name in stale:
        print("ONLY TESTED (hashes no longer fit):", name)
    print(f"{len(rows)} lines, {len(stale)} stale")
    return 1 if stale else 0

if __name__ == "__main__":
    sys.exit(main())
