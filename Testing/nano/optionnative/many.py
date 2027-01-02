#!/usr/bin/env python3
"""many.py B2.bin NANORUN DIR : one program with 60 matches on numbers and 60 on an enum, with 60 on an Option or 60 structures, must compile in the native runners' 896 MB
(before one work list served all of them, 34, 23, 21 and 30 were the most), and the code must give the right bytes.  Each kind also alone.  Exit 1 otherwise.  UNPROVEN test glue."""
import os, subprocess, sys
B, R, D = map(os.path.abspath, sys.argv[1:4]); os.makedirs(D, exist_ok=True); N = 60
C = "inductive C where\n  | red | blue | green\nderiving DecidableEq\n"
# kind: (before all, the i-th declarations with the def h{i}, its value)
K = {"number": ("", lambda i: f"match a with | {i} => 1 | {i + 1} => 5 | _ => 7", lambda i, a: 1 if a == i else 5 if a == i + 1 else 7),
     "enum": (C, lambda i: f"let c : C := if a == {i} then C.red else if a < {i} then C.blue else C.green; match c with | .red => 1 | .blue => 7 | .green => 9", lambda i, a: 1 if a == i else 7 if a < i else 9),
     "Option": ("", lambda i: f"let q : Option UInt64 := if a == {i} then none else some a; match q with | none => 1 | some b => b + {i}", lambda i, a: 1 if a == i else a + i),
     "structure": ("", lambda i: f"let s : S{i} := ⟨a, {i}⟩; s.x * 2 + s.y", lambda i, a: a * 2 + i)}
def prog(ks):
    t = "".join(K[k][0] for k in ks); v = []
    for n, k in enumerate(ks):
        for i in range(N):
            if k == "structure": t += f"structure S{i} where\n  x : UInt64\n  y : UInt64\n"
            t += f"def h{n}_{i} (a : UInt64) : UInt64 := {K[k][1](i)}\n"; v.append((f"h{n}_{i}", lambda a, i=i, k=k: K[k][2](i, a) % 256))
    return t + "def m (x : List UInt8) : List UInt8 :=\n  let a := rd x 0;\n" + "".join(f"  let o{j + 1} := put {f'o{j}' if j else '[]'} ({h} a);\n" for j, (h, _) in enumerate(v)) + f"  o{len(v)}\n", [f for _, f in v]
def run(code, inp, out):
    p = subprocess.run([R, code, inp, out, "896"], capture_output=True, text=True); assert "status 0 " in p.stderr, p.stderr; return open(out, "rb").read()
bad = 0
for ks in [[k] for k in K] + [['number', 'enum', 'Option'], ['number', 'enum', 'structure']]:   # not Option with structures: each type declared beside `Option` still takes a list, about 28 are the most
    t, v = prog(ks); f = f"{D}/{'_'.join(ks)}"; open(f, "w").write(t); r = "ok"
    try:
        c = run(B, f, f + ".bin"); assert c, "refused"
        for a in (0, 3, 59, 60, 255):
            open(f + ".in", "wb").write(bytes([a])); assert list(run(f + ".bin", f + ".in", f + ".out")) == [g(a) for g in v], f"wrong bytes for {a}"
    except AssertionError as e: r = f"BAD {e}"; bad += 1
    print(f"{N} of {', '.join(ks)}: {r}")
sys.exit(1 if bad else 0)
