#!/usr/bin/env python3
"""many.py CHECK OUT [NANORUN B2.bin [SEED]] : types with 1 to 256 constructors and `match` on them, on both sides of the borders (62: above it the arms stand in the order of the declaration; 244: the most; Lean refuses a constructor with fields whose number is above 244).  UNPROVEN test glue.
Every program gives the value of its match for EVERY constructor.  What nano must accept is computed here from the arms; an accepted one must have Lean's values, in the front end and in the compiler."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../texts"); import texts, both
both.B = 8; r = random.Random(int(sys.argv[5]) if sys.argv[5:] else 1); T = []
def decl(n, kind):
    f = lambda i: " (a b : UInt64)" if kind == "sum" and i == n - 1 else " (a : UInt64)" if kind == "sum" and i in (3, 62) else ""   # few fields: an arm that names one takes places for the fields of all
    return "inductive T where\n" + "".join(f"  | c{i}{f(i)}\n" for i in range(n)) + ("deriving DecidableEq\n" if kind == "eq" else ""), [f(i).count("a") + f(i).count("b") for i in range(n)]
def prog(n, kind, arms):
    """arms: lists of constructors, `None` is `_`"""
    d, ar = decl(n, kind); s = d + "def g (t : T) : UInt64 := match t with\n"
    for j, a in enumerate(arms):
        if a is None: s += f"  | _ => {j + 1000}\n"; continue
        one = len(a) == 1; s += "  | " + " | ".join(f".c{i}" + "".join(" " + (f"x{q}" if one else "_") for q in range(ar[i] if i < n else 0)) for i in a) + " => " + (f"x{j % ar[a[0]]} + " if one and a[0] < n and ar[a[0]] else "") + f"{j + 1}\n"
    if kind == "eq": s += "def h (t : T) : UInt64 := if t == .c0 then 1 else if t == .c%d then 2 else 3\n" % (n - 1)
    # all constructors, 40 in a def
    k = [f"T.c{i}" + "".join(f" (b + {i * 7 + q})" for q in range(ar[i])) for i in range(n)]; f = lambda e: f"let y := g ({e}); let o := put (put o y) (y >>> 8); " + (f"let o := put o (h ({e})); " if kind == "eq" else "")
    c = [k[i:i + 40] for i in range(0, n, 40)]
    for i, p in enumerate(c): s += f"def p{i} (b : UInt64) (o : Bytes) : List UInt8 :=\n  " + "\n  ".join(f(e) for e in p) + "\n  o\n"
    return s + "def m (x : List UInt8) : List UInt8 :=\n  let b := rd x 0\n  " + "\n  ".join(f"let o := p{i} b {'o' if i else '[]'}" for i in range(len(c))) + "\n  o\n"
def good(n, arms, ar):
    seen = []; full = False
    for a in arms:
        if a is None or full:   # `_` must be the last arm and must have a constructor left; nothing may stand behind the last constructor
            return a is None and not full and a is arms[-1] and len([x for x in arms if x is None]) == 1 and len(seen) < n and bool(seen)
        if len(a) > 1 and any(i < n and ar[i] for i in a): return False   # `| .a _ | .b =>`: nano has `|` only between constructors without fields
        for i in a:
            if i >= n or i in seen or (n > 62 and i != len(seen)): return False
            seen.append(i)
        full = len(seen) == n
    return full
def add(n, kind, arms): T.append(("+" if n <= 244 and good(n, arms, decl(n, kind)[1]) else "-") + prog(n, kind, arms))
def cut(l, ar):   # some neighbours without fields in one arm
    o = []
    while l:
        k = r.choice([1, 1, 1, 2, 5]); k = next((j for j in range(k) if ar[l[j:j + 1][0] if j < len(l) else 0]), k) or 1; o.append(l[:k]); l = l[k:]
    return o
Q = os.environ.get("QUICK") == "1"   # only the order rule with 63 constructors: for ../optionnative/plant.py
for n in (63,) if Q else (2, 61, 62, 63, 64, 65, 66, 100, 127, 128, 129, 243, 244, 245, 246, 255, 256, 300):
    for kind in ("enum",) if Q else ("enum", "eq", "sum"):
        A = [[i] for i in range(n)]; add(n, kind, A)
        if n not in (62, 63, 100, 244): continue
        add(n, kind, cut(list(range(n)), decl(n, kind)[1]))
        i = r.randrange(n - 1); add(n, kind, A[:i] + [A[i + 1], A[i]] + A[i + 2:])       # two in the other order
        if kind == "eq": continue
        i = r.randrange(1, n); add(n, kind, A[:i] + [None])                                # the rest is `_`
        add(n, kind, A[:-1]); add(n, kind, A[:-1] + [None]); add(n, kind, A + [None])      # the last is missing, is `_`, nothing left for `_`
        i = r.randrange(n); add(n, kind, A[:i] + A[i + 1:]); add(n, kind, A[:i] + [A[i]] + A[i:])   # one is missing, one twice
        i = r.randrange(n - 1); add(n, kind, A[:i] + [[i + 1, i]] + A[i + 2:]); add(n, kind, A[:i] + [[i, i]] + A[i + 1:]); add(n, kind, A + [[n]]); add(n, kind, A[1:]); add(n, kind, A[1:] + [None]); add(n, kind, A[:i + 1] + [None] + A[i + 1:])
        add(n, kind, [[n - 1], None]); add(n, kind, [[0], None])
        l = list(range(n)); r.shuffle(l); add(n, kind, cut(l, decl(n, kind)[1]))
def tx(n, k): return "".join(f"def a{i} (o : Bytes) : List UInt8 := puts o \"{'t%d' % i * k}\"\n" for i in range(n)) + "def m (x : List UInt8) : List UInt8 :=\n  " + "\n  ".join(f"let o := a{i} {'o' if i else '[]'}" for i in range(n)) + "\n  o\n"
for n, k in ((61, 1), (62, 1), (63, 1), (64, 9), (100, 3), (125, 1), (126, 20)) if not Q else (): T.append("+" + tx(n, k))
for n in (127, 128, 256) if not Q else (): T.append("-" + tx(n, 1))
W = lambda n: "".join(chr(33 + (i * i + i // 7) % 90) for i in range(n)).replace("\\", "z").replace('"', "q")
for n in (31, 32, 33, 1000, 3000) if not Q else (): T.append("+" + f'def m (x : List UInt8) : List UInt8 := puts [] "{W(n)}"\n')
# long texts, for the compiler only (the rules, run as a program, need minutes): a text nests 1,021 calls of 32 bytes, all texts together 3,276 blocks of 32 bytes
L = [([7936], 1), ([7937], 1), ([7968], 1), ([32672], 1), ([32672, 5], 1), ([5, 32672], 1), ([32673, 5], 0), ([32672, 32001, 100], 1), ([800] * 126, 1), ([801] * 126, 0), ([26176] * 4, 1), ([26177] * 4, 0), ([60000], 0)]
def long(ns): w = [W(n + i)[i:] for i, n in enumerate(ns)]; return "".join(f'def a{i} (o : Bytes) : List UInt8 := puts o "{t}"\n' for i, t in enumerate(w)) + "def m (x : List UInt8) : List UInt8 :=\n  " + "\n  ".join(f"let o := a{i} {'o' if i else '[]'}" for i in range(len(w))) + "\n  o\n", " ".join(str(ord(c)) for t in w for c in t)
if __name__ == "__main__":
    texts.T = T; bad = q = 0; R = both.run(os.path.abspath(sys.argv[1]), sys.argv[2], [t[1:] for t in T])
    for i, (t, (l, n)) in enumerate(zip(T, R)):
        ok = n.startswith("ok"); w = "wrong accept" if ok and l is None else "wrong value" if ok and n[5:] != l else "must be accepted" if not ok and t[0] == "+" else "must be refused" if ok and t[0] == "-" else ""
        if not w and sys.argv[3:] and texts.native(sys.argv[3], sys.argv[4], sys.argv[2], t[1:]) != (n[5:] if ok else None): w = "the compiler says something else"
        q += (not ok) and l is not None; bad += bool(w)
        if w: print(f"BAD: {w}: program {i}, Lean {str(l)[:80]}, nano {n[:80]}")
    for ns, a in L if sys.argv[3:] else ():
        t, v = long(ns); g = texts.native(sys.argv[3], sys.argv[4], sys.argv[2], t); w = g != (";".join([v] * len(both.IN)) if a else None); bad += w
        if w: print(f"BAD: texts of {ns[:3]} .. bytes: {'refused' if g is None else 'accepted'}, {'must' if a else 'must not'} be accepted or have other bytes")
    print(f"many: {len(T)} programs, Lean accepts {sum(l is not None for l, _ in R)}, nano {sum(n.startswith('ok') for _, n in R)}, valid ones refused {q}; bad {bad}"); sys.exit(bad > 0)
