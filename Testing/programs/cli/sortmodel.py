#!/usr/bin/env python3
"""sortmodel.py [-rubdfinmcC ..]: what `sort` of POSIX writes in the C locale. fuzz.py compares with it: GNU writes no
padding here either, but with -u it keeps another one of the lines that compare equal, and with -d it ignores -i."""
import sys
from fractions import Fraction
o = set("".join(w[1:] for w in sys.argv[1:] if w.startswith("-")))
if o - set("rubdfinmcC") or any(not w.startswith("-") or len(w) < 2 for w in sys.argv[1:]): sys.exit(2)
i = sys.stdin.buffer.read(); L = i.split(b"\n")[:-1] if i.endswith(b"\n") else i.split(b"\n") if i else []
def key(l):
    if "n" in o:
        s = l.lstrip(b" \t"); neg = s[:1] == b"-"; s = s[neg:]; k = 0
        while s[k:k + 1].isdigit(): k += 1
        ip, fp = s[:k], b""
        if s[k:k + 1] == b".":
            j = k + 1
            while s[j:j + 1].isdigit(): j += 1
            fp = s[k + 1:j]
        v = Fraction(int(ip + fp or b"0"), 10 ** len(fp)); return -v if neg else v
    if "b" in o: l = l.lstrip(b" \t")
    if "d" in o: l = bytes(c for c in l if c in b" \t" or bytes([c]).isalnum())
    if "i" in o: l = bytes(c for c in l if 32 <= c <= 126)
    return l.upper() if "f" in o else l
full = lambda l: (key(l), l); rev = "r" in o
if "c" in o or "C" in o:
    for k in range(1, len(L)):
        if (full(L[k - 1]) < full(L[k]) if rev else full(L[k - 1]) > full(L[k])) or "u" in o and key(L[k - 1]) == key(L[k]):
            if "C" not in o: sys.stderr.write("sort: disorder at line %d\n" % (k + 1))
            sys.exit(1)
    sys.exit(0)
S = sorted(L, key=full, reverse=rev)
if "u" in o: S = [l for k, l in enumerate(S) if not k or key(S[k - 1]) != key(l)]
sys.stdout.buffer.write(b"".join(l + b"\n" for l in S))
