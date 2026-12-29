#!/usr/bin/env python3
"""build.py OUT: write OUT/why.lean = the compiler's text without `m` + copies of its two loops over the bytes (w8, w9) + why.lean.in with the texts packed into numbers."""
import re, sys, pathlib
here = pathlib.Path(__file__).parent
src = (here / "../v2self/self_S_input.txt").read_text()
head, tail = src.rsplit("\ndef m ", 1)
assert tail.count("\n") <= 2, "m is not the last definition"

def loop(name):
    ms = re.findall(rf"^def {name} :.*?(?=^def )", src, re.S | re.M)
    assert len(ms) == 1, name
    return ms[0].rstrip() + "\n"

def swap(t, old, new, k):
    assert t.count(old) == k, (old, t.count(old), k)
    return t.replace(old, new)

def args(t, i):
    "the arguments of the call that starts at t[i]: list of (start, end)"
    r = []
    while i < len(t) and t[i] == " ":
        i += 1; a = i; d = 0
        while i < len(t) and (d > 0 or t[i] not in " )\n"):
            d += {"(": 1, ")": -1}.get(t[i], 0); i += 1
        r.append((a, i))
    return r

def calls(t, name, n, f):
    "every call `name n ..` with its argument number n (from 0) mapped by f"
    out, i = "", 0
    for m in re.finditer(rf"\b{name}(?= n )", t):
        a, b = args(t, m.end())[n]
        out += t[i:a] + f(t[a:b]); i = b
    return out + t[i:]

# the layout loop: instead of the sites, the byte of the step before; it ends where the state says "refused" (h[7] = 0)
l = loop("l9")
def step(a):
    assert a in ("o", "(l24 o r i)"), a
    return "i"
l = calls(l, "l9", 2, step)
l = swap(l, "Nat → List UInt8 → Buf → UInt64 → Buf → Buf", "Nat → List UInt8 → UInt64 → UInt64 → Buf → UInt64", 1)
l = swap(l, "| 0, x, o, i, h => bpush o (if i < len x then 0 else bget h 7)", "| 0, x, o, i, h => o", 1)
l = swap(l, "    if i < len x then\n      let c", "    if bget h 7 == 0 then o else if i < len x then\n      let c", 1)
l = swap(l, "    else bpush o (bget h 7)", "    else o", 1)
l = re.sub(r"\bl9\b", "w8", l)

# the lexer's loop: the byte p of every word instead of the word; at the end the last byte and 1, or 0 if it refuses
s = loop("s9")
def word(a):
    if a == "o": return a
    two = "(q0 (q0 o m) 14)" in a
    assert a.count("q0") == (2 if two else 1), a
    return "(bpush (bpush o p) p)" if two else "(bpush o p)"
s = calls(s, "s9", 3, word)
s = swap(s, "if j + 1 == bsize w then o else bnew", "if j + 1 == bsize w then bpush (bpush o p) 1 else bnew", 1)
s = re.sub(r"\bbnew\b", "(bpush (bpush o p) 0)", s)
s = re.sub(r"\bs9\b", "w9", s)

w = (here / "why.lean.in").read_text()
def text(m):
    "«text»( .. ) -> w60 calls around the argument"
    b = m.group(1).encode()
    ks = [int.from_bytes(b[i:i + 8], "little") for i in range(0, len(b), 8)]
    assert ks and 0 not in b
    return "".join(f"w60 8 x {k:#x} (" for k in reversed(ks)), len(ks)
def pack(w):
    while (m := re.search(r"«([^»\n]*)»\(", w)):
        d, i = 1, m.end()
        while d:                      # the end of the argument; texts inside may hold brackets
            if w[i] == "«": i = w.index("»", i)
            d += {"(": 1, ")": -1}.get(w[i], 0); i += 1
        t, k = text(m)
        w = w[:m.start()] + "(" + t + w[m.end():i - 1] + ")" * k + ")" + w[i:]
    return w
i = w.index("/-! ### the text -/")
w = w[:i] + pack(w[i:])
out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
(out / "why.lean").write_text(head + "\n\n" + l + "\n" + s + "\n" + w)
