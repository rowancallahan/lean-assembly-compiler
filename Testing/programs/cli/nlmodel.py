#!/usr/bin/env python3
"""nlmodel.py [OPTIONS]: what `nl` of POSIX writes (-b p: only patterns of characters, ".", "*", "^", "$" and "[..]"). fuzz.py compares with it. GNU writes blanks of the width
of number and separator before a line without number; the standard says both are suppressed."""
import re, sys
o = {"b": b"t", "h": b"n", "f": b"n", "d": b"\\:", "l": b"1", "n": b"rn", "w": b"6", "s": b"\t", "v": b"1", "i": b"1"}; p = False
a = sys.argv[1:]
while a:
    word = a.pop(0)
    if len(word) < 2 or word[0] != "-": sys.exit(1)
    for j in range(1, len(word)):
        c = word[j]
        if c == "p": p = True
        elif c in o:
            v = word[j + 1:] or (a.pop(0) if a else None)
            if v is None: sys.exit(1)
            o[c] = v.encode("utf8", "surrogateescape"); break
        else: sys.exit(1)
def num(k, low, high):
    v = o[k]
    if not v.isdigit() or not low <= int(v) <= high: sys.exit(1)
    return int(v)
neg = o["v"][:1] == b"-"
if neg: o["v"] = o["v"][1:]
w, v, i, l = num("w", 1, 4096), num("v", 0, 2 ** 40), num("i", 0, 2 ** 30), num("l", 1, 2 ** 30)
if neg: v = -v
def bre(p):  # a basic regular expression as Python's; no backslash, no group
    if b"\\" in p: sys.exit(1)
    out, i = b"", 0
    while i < len(p):
        c = p[i:i + 1]
        if c == b"[":
            j = p.index(b"]", i + 2); out += p[i:j + 1]; i = j + 1; continue
        if c == b"^" and i == 0 or c == b"$" and i == len(p) - 1 or c == b"." or c == b"*" and i and p[:i] != b"^": out += c
        else: out += re.escape(c)
        i += 1
    return re.compile(out, re.S)
pats = {k: bre(o[k][1:]) for k in "bhf" if o[k][:1] == b"p"}
if any(o[k] not in (b"a", b"t", b"n") and k not in pats for k in "bhf") or o["n"] not in (b"rn", b"ln", b"rz") or len(o["d"]) not in (1, 2): sys.exit(1)
d = (o["d"] + b":")[:2]
text = sys.stdin.buffer.read(); lines = text.split(b"\n")[:-1] if text.endswith(b"\n") else text.split(b"\n") if text else []
section, k, blank, out = "b", v, 0, []
for line in lines:
    if line in (d * 3, d * 2, d):
        section = {6: "h", 4: "b", 2: "f"}[len(line)]; blank = 0
        if section == "h" and not p: k = v
        out.append(b""); continue
    kind = o[section]; blank = 0 if line else blank + 1
    if kind == b"a" and (line or blank >= l) or kind == b"t" and line or kind[:1] == b"p" and pats[section].search(line):
        s = b"%d" % k
        s = s.rjust(w) if o["n"] == b"rn" else s.ljust(w) if o["n"] == b"ln" else b"%0*d" % (w, k)
        out.append(s + o["s"] + line); k += i; blank = 0
    else: out.append(line)
sys.stdout.buffer.write(b"".join(x + b"\n" for x in out))
