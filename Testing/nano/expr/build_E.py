#!/usr/bin/env python3
"""build_E.py OUT : E's source text in nano's self-language: C's base + lexer + desugarer (t10) + parser text (as build_self_S.py),
the numeral check NumC (with Gen's g33), the phrase table, the emitter, and the driver `m x = if l10 x == 1 then e99 x else []` (the layout check first, as C). Lean-only lines (imports, namespace, set_option,
comments) are dropped, as in boot/fixpoint.sh."""
import os, re, sys
OUT = os.path.abspath(sys.argv[1])
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../.."))
parts = ["Nano/Main/Chain", "Nano/Lexer/Lex2", "Nano/Lexer/Lay", "Nano/Lexer/NameTab", "Nano/Lexer/NameC", "Nano/Lexer/Dsg", "Nano/Lexer/Sml", "Nano/Lexer/Dsm", "Nano/Lexer/Byt", "Nano/Lexer/Str", "Nano/Lexer/Typ", "Nano/Parser/Par1", "Nano/Parser/NumC", "Nano/Expr/EmitStr", "Nano/Expr/Emit"]
out = []
# NumC (u10, the numeral check) calls Gen's prim-arity table g33 only
g = open("Nano/Codegen/Gen.lean").read()
out.append(re.search(r"^def g33 .*?\n\n", g, re.M | re.S).group(0))
for p in parts:
    t = re.sub(r"/-.*?-/", "", open(p + ".lean").read(), flags=re.S)
    t = "\n".join(l.split("--")[0].rstrip() for l in t.split("\n")
                  if not l.startswith(("import", "namespace", "end C", "set_option", "open", "attribute [")))
    out.append(t.strip("\n") + "\n")
out.append("def m (x : List UInt8) : List UInt8 := if l10 x == 1 then e99 x else []\n")
s = re.sub(r"\n\n+", "\n\n", "\n".join(out))
assert "--" not in s and "/-" not in s
open(OUT, "w").write(s)
