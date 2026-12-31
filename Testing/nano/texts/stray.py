#!/usr/bin/env python3
"""stray.py CHECK OUT : words where a declaration must stand (Testing/notes/STRICT_GAPS.md): behind scope lines, behind an enum, in front of the program.  nano must not accept what Lean refuses, and must accept the programs without the words.  UNPROVEN test glue."""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../enumnative"); import both
W = ["foo", "foo bar", "Bool", "Bool foo", "foo Bool", "true", "Option", "some", "none", "String", "puts", "| foo", ".foo", "1", ":= 1", "+ 1", "( )", "def", "where", "deriving BEq", "end", "[]", "_", "x : UInt64", "foo : Bool"]
E = "inductive C where\n  | red | blue"
F = ["{w}\n", "section\n{w}\n", "section\n{w}\nend\n", "section\nsection\n{w}\nend\n", "namespace A1\n{w}\n", "namespace A1\nsection\n{w}\n", E + " {w}\n", E + "\n{w}\n", E + "\nderiving BEq {w}\n", E + "\nderiving DecidableEq\n{w}\n", "inductive C where\n  | red (a : UInt64) | blue {w}\n",
     "inductive C where\n  | red | blue (a : UInt64) {w}\n", "structure P where\n  a : UInt64 {w}\n", "structure P where\n  a : UInt64\n{w}\n", "section\n" + E + "\nend\n{w}\n", "def f (a : UInt64) : UInt64 := a\nsection\n{w}\nend\n", "def f (a : UInt64) : UInt64 := a\n{w}\n"]
D = {"plain": "def m (x : List UInt8) : List UInt8 := put [] 1\n", "true": "def m (x : List UInt8) : List UInt8 := if true then put [] 1 else []\n", "Option": "def m (x : List UInt8) : List UInt8 := let q : Option UInt64 := some (rd x 0); match q with | some a => put [] a | none => []\n",
     "text": "def m (x : List UInt8) : List UInt8 := puts [] \"ab\"\n"}
P = [(f, w, d, f.replace("{w}", w) + t + "end\n" * (f.count("section\n") - f.count("end\n")) + ("end A1\n" if "namespace" in f else "")) for f in F for w in ["", *W] for d, t in D.items() if w or "{w}\nend" not in f]   # an empty section in front of everything is refused, as before
CH, O = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); os.makedirs(O, exist_ok=True)
for i, p in enumerate(P): open(f"{O}/n{i}", "w").write(p[3])
open(O + "/list", "w").write("".join(f"{O}/n{i}\n" for i in range(len(P)))); open(O + "/ins", "w").write("0 0\n")
V = [l.split(" ", 1)[1].strip() for l in subprocess.run([CH, O + "/list", O + "/ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(V) == len(P)
bad = [p[3] for p, v in zip(P, V) if p[1] == "" and not v.startswith("ok")]; A = [p[3] for p, v in zip(P, V) if v.startswith("ok") and "namespace" not in p[0]]   # Lean is asked only about what nano accepts
n = [p for p, v in zip(P, V) if v.startswith("ok") and "namespace" in p[0]]; W1 = [p[3] for p in n if p[1]]; bad += W1   # the harness does not see an `m` in a namespace; none of W may stand there
for t in W1: print("BAD: wrong accept", repr(t))
for t in bad[:len(bad) - len(W1)]: print("BAD: refused", repr(t))
for t, (l, n) in zip(A, both.run(CH, O + "/b", A)):
    if n[5:] != l: bad.append(t); print("BAD:", "wrong accept" if l is None else "wrong value", repr(t), "| Lean", l, "| nano", n)
print(f"stray: {len(P)} programs, nano accepts {len(A) + len(n)}; bad {len(bad)}"); sys.exit(bool(bad))
