#!/bin/bash
# eplant.sh WORKDIR : emut.py must find a planted mistake.  In a copy of the tree the type check of the types stage (rules and code) takes every enum and
# structure for the same type; the compiler is built from it.  About 5 min.  UNPROVEN test glue.
set -euo pipefail
W=$(mkdir -p "$1" && cd "$1" && pwd); R=$(cd "$(dirname "$0")/../../.." && pwd); rm -rf "$W/src"; mkdir -p "$W/src"
cp -r "$R/Nano" "$R/Spec" "$R/Testing" "$R/lean-toolchain" "$W/src/"; cd "$W/src"
python3 - <<'P'
def edit(p, L):
    s = open(p).read()
    for a, b in L: assert s.count(a) == 1, f"the planted mistake no longer fits: {a}"; s = s.replace(a, b)
    open(p, "w").write(s)
edit("Nano/Lexer/TypSpec.lean", [("if want s ≠ 0 ∧ want s ≠ t then none", "if want s ≠ 0 ∧ want s ≠ t ∧ (want s < 2 ∨ t < 2) then none"), ("else if e ≠ 0 ∧ e ≠ res then none", "else if e ≠ 0 ∧ e ≠ res ∧ (e < 2 ∨ res < 2) then none")])
edit("Nano/Lexer/Typ.lean", [("-- an operand of type c of the part of row r is complete", "def t9p (a b : UInt64) : UInt64 := if a == b then 1 else if a < 11 then 0 else if b < 11 then 0 else 1\n\n-- an operand of type c of the part of row r is complete"),
  ("if bget u (b + 1) == c then i else 0", "if t9p (bget u (b + 1)) c == 1 then i else 0"), ("else if w == v then j else 0", "else if t9p w v == 1 then j else 0"), ("else if e == c then i else 0", "else if t9p e c == 1 then i else 0")])
P
Testing/nano/v2self/boot/fixpoint.sh "$W/fx" > "$W/fx.log" 2>&1 || { tail -5 "$W/fx.log"; exit 1; }
cp "$W/fx/B2.bin" Testing/nano/v2self/B2.bin; export OUT=$W/out; mkdir -p "$OUT"; Testing/nano/structnative/build.sh > "$W/build.log" 2>&1 || { tail -5 "$W/build.log"; exit 1; }
python3 Testing/nano/structnative/emut.py "${2:-1}" "${3:-25}" plant
