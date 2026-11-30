#!/usr/bin/env python3
"""build_D.py OUT : the decoder D's source text in nano's self-language: E's phrase table (to expand E's ` !k`), D's
tables (DecStr) and the decoder (Dec), and the driver `m x = w99 x`. Lean-only lines are dropped (as build_E.py)."""
import os, re, sys
OUT = os.path.abspath(sys.argv[1])
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../.."))
out = []
for p in ["Nano/Expr/EmitStr", "Nano/Expr/DecStr", "Nano/Expr/Dec"]:
    t = re.sub(r"/-.*?-/", "", open(p + ".lean").read(), flags=re.S)
    t = "\n".join(l.split("--")[0].rstrip() for l in t.split("\n")
                  if not l.startswith(("import", "namespace", "end C", "set_option", "open")))
    out.append(t.strip("\n") + "\n")
out.append("def m (x : List UInt8) : List UInt8 := w99 x\n")
s = re.sub(r"\n\n+", "\n\n", "\n".join(out))
assert "--" not in s and "/-" not in s
open(OUT, "w").write(s)
