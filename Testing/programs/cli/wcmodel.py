#!/usr/bin/env python3
"""wcmodel.py [OPTION|FILE ..]: what `wc` of POSIX writes (a word is any run without white space), laid out as the GNU one
does. fuzz.py compares with it, because GNU counts only words with a visible character in them."""
import os, sys
a = sys.argv[1:]; ops = []; asked = set()
for k, w in enumerate(a):
    if w == "--": ops += a[k + 1:]; break
    if len(w) > 1 and w[0] == "-" and not ops:
        if set(w[1:]) - set("lwcm"): sys.exit("wc: wrong option")
        asked |= set(w[1:])
    else: ops.append(w)
cols = [c for c in "lwmc" if c in asked] or list("lwc"); i = sys.stdin.buffer.read(); names = []; data = []; status = 0
for p in ops or [None]:
    try: data.append(i if p in (None, "-") else open(p, "rb").read()); names.append(p); i = b"" if p in (None, "-") else i
    except OSError: status = 1; sys.stderr.write("wc: cannot read\n")
count = lambda d: [d.count(b"\n") if c == "l" else len(d.split()) if c == "w" else len(d) for c in cols]
rows = [count(d) for d in data]
z = 1 if len(cols) == 1 and len(ops) <= 1 else max(len(str(sum(map(len, data)))), 7 if not ops or "-" in ops else 1)
line = lambda r, p: b" ".join(b"%*d" % (z, n) for n in r) + (b"" if p is None else b" " + os.fsencode(p)) + b"\n"
sys.stdout.buffer.write(b"".join(map(line, rows, names)) + (line([sum(c) for c in zip(*rows)] or [0] * len(cols), "total") if len(ops) > 1 else b""))
sys.exit(status)
