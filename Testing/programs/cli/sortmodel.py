#!/usr/bin/env python3
"""sortmodel.py [-rubdfinmcC] [-t CHAR] [-k KEYDEF ..]: what `sort` of POSIX writes in the C locale. fuzz.py compares with
it: with -u GNU keeps another one of the lines that compare equal, and with -d it ignores -i."""
import functools, re, sys
from fractions import Fraction
o = set(); t = None; K = []; a = sys.argv[1:]
while a:
    w = a.pop(0)
    if len(w) < 2 or w[0] != "-": sys.exit(2)
    for j, c in enumerate(w[1:], 1):
        if c in "kt":
            v = w[j + 1:] or (a.pop(0) if a else None)
            if v is None: sys.exit(2)
            if c == "k": K.append(v)
            else:
                if len(v) != 1: sys.exit(2)
                t = v.encode("utf8", "surrogateescape")
                if len(t) != 1: sys.exit(2)
            break
        if c not in "rubdfinmcC": sys.exit(2)
        o.add(c)
def parse(v):
    m = re.fullmatch(r"(\d+)(?:\.(\d+))?([bdfinr]*)(?:,(\d+)(?:\.(\d+))?([bdfinr]*))?", v)
    if not m: sys.exit(2)
    f1, c1, m1, f2, c2, m2 = m.groups()
    if int(f1) == 0 or c1 is not None and int(c1) == 0 or f2 is not None and int(f2) == 0: sys.exit(2)
    own = set(m1) | set(m2 or "")
    return int(f1), int(c1 or 1), f2 and int(f2), int(c2 or 0), (own - {"b"}) if own else o - {"b"}, "b" in (m1 if own else o), "b" in ((m2 or "") if own else o)
def blanks(l, i):
    while l[i:i + 1] in (b" ", b"\t"): i += 1
    return i
def past(l, i):  # past the field that starts at i (not past a -t byte)
    if t is None:
        i = blanks(l, i)
        while i < len(l) and l[i:i + 1] not in (b" ", b"\t"): i += 1
        return i
    j = l.find(t, i); return len(l) if j < 0 else j
def field(l, f):
    i = 0
    for _ in range(min(f - 1, len(l) + 1)):
        i = past(l, i)
        if t is not None and i < len(l): i += 1
    return i
def part(l, k):
    f1, c1, f2, c2, _, b1, b2 = k
    i = field(l, f1); i = blanks(l, i) if b1 else i; i = min(i + c1 - 1, len(l))
    if f2 is None: return l[i:]
    j = field(l, f2)
    if c2 == 0: j = past(l, j)
    else: j = blanks(l, j) if b2 else j; j = min(j + c2, len(l))
    return l[i:max(i, j)]
def value(l, m):
    if "n" in m:
        s = l.lstrip(b" \t"); neg = s[:1] == b"-"; s = s[neg:]; k = 0
        while s[k:k + 1].isdigit(): k += 1
        ip, fp = s[:k], b""
        if s[k:k + 1] == b".":
            j = k + 1
            while s[j:j + 1].isdigit(): j += 1
            fp = s[k + 1:j]
        v = Fraction(int(ip + fp or b"0"), 10 ** len(fp)); return -v if neg else v
    if "d" in m: l = bytes(c for c in l if c in b" \t" or bytes([c]).isalnum())
    if "i" in m: l = bytes(c for c in l if 32 <= c <= 126)
    return l.upper() if "f" in m else l
keys = [parse(v) for v in K] or [(1, 1, None, 0, o - {"b"}, "b" in o, "b" in o)]
def cmp(x, y): return (x > y) - (x < y)
def bykeys(x, y):
    for k in keys:
        c = cmp(value(part(x, k), k[4]), value(part(y, k), k[4]))
        if c: return -c if "r" in k[4] else c
    return 0
full = lambda x, y: bykeys(x, y) or (-cmp(x, y) if "r" in o else cmp(x, y))
i = sys.stdin.buffer.read(); L = i.split(b"\n")[:-1] if i.endswith(b"\n") else i.split(b"\n") if i else []
if "c" in o or "C" in o:
    for k in range(1, len(L)):
        if full(L[k - 1], L[k]) > 0 or "u" in o and not bykeys(L[k - 1], L[k]):
            if "C" not in o: sys.stderr.write("sort: disorder at line %d\n" % (k + 1))
            sys.exit(1)
    sys.exit(0)
S = sorted(L, key=functools.cmp_to_key(full))
if "u" in o: S = [l for k, l in enumerate(S) if not k or bykeys(S[k - 1], l)]
sys.stdout.buffer.write(b"".join(l + b"\n" for l in S))
