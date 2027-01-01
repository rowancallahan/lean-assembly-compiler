#!/usr/bin/env python3
"""nat4_planted.py DIR : mistakes in the trial rules for `Nat`'s operations, one at a time; fuzz4.py must notice each and find nothing without one.  DIR: a checkout used for nothing else, with the package chk/ (chk.sh DIR)."""
import os, subprocess, sys
D = os.path.abspath(sys.argv[1]); H = os.path.dirname(os.path.abspath(__file__)); N = os.environ.get("N", "1500")
P, U, S = "Nano/Parser/ParSpec.lean", "Nano/Parser/NumSpec.lean", "Nano/Main/SemCore.lean"
X = "Nano/Expr/ExprSpec.lean"
# name, (file, old, new) ..
M = [("+ wraps", (S, "if a.toNat + b.toNat < 2 ^ 64 then .ok [.w (a + b)] else .error .big", ".ok [.w (a + b)]")),
 ("* wraps", (S, "if a.toNat * b.toNat < 2 ^ 64 then .ok [.w (a * b)] else .error .big", ".ok [.w (a * b)]")),
 ("- wraps", (S, ".ok [.w (if a < b then 0 else a - b)]", ".ok [.w (a - b)]")),
 ("/ and % exchanged", (P, "some (.pair [.bin op a b]) else none", "some (.pair [.bin (19 - op) a b]) else none")),
 # two locks: the parser and the writer of the Lean term
 ("Nat and UInt64 mix", (P, "if isNum tb ∧ ta.join tb = some (.s .nt) then", "if isNum tb then"), (X, "      if sa = some .nt ∧ sb = some .nt then some (binN (p - 10)", "      if true then some (binN (p - 10)")),
 ("a late type at + - *", (U, "    let t ← (join (ev b) p q).map opT\n    some (fit x t)\n  | .prim _ as", "    let t ← (join false p q).map opT\n    some (fit x t)\n  | .prim _ as")),
 ("a late type at / %", (U, "    let t ← (join (ev b) p q).map opT\n    some (fit x t)\n  | .pair cs", "    let t ← (join false p q).map opT\n    some (fit x t)\n  | .pair cs")),
 ("a waiting number in the value of a typed `let`", (U, "  | .prim q [a, b] => decide (10 < q) && (isC a || isC b)\n", ""))]
E = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin:") + os.environ["PATH"], SHOW="1")
def run():
    subprocess.run(["lake", "build", "check"], cwd=D + "/chk", env=E, check=True, capture_output=True, text=True)
    for k in ([], ["order"]):
        o = subprocess.run([sys.executable, H + "/fuzz4.py", D + "/chk/.lake/build/bin/check", E.get("TMP4", "/tmp/nat4p"), "31", N] + k, env=E, capture_output=True, text=True); assert "wrong accepts" in o.stdout, o.stderr[-1500:]
        if o.returncode: return (k or ["dense"])[0] + ": " + o.stdout.splitlines()[0].split("; ")[-1]
    return None
miss = 0
for name, *L in [("NO MISTAKE",)] + M:
    O = {f: open(f"{D}/{f}").read() for f, _, _ in L}
    for f, a, _ in L: assert O[f].count(a) == 1, (name, O[f].count(a))
    try:
        for f, a, b in L: open(f"{D}/{f}", "w").write(O[f].replace(a, b))
        r = run()
    finally:
        for f in O: open(f"{D}/{f}", "w").write(O[f])
    ok = (r is None) == (name == "NO MISTAKE"); miss += not ok; print("ok  " if ok else "NOT NOTICED" if r is None else "BROKEN", name, r or "", flush=True)
print("planted ended, not noticed:", miss); sys.exit(miss > 0)
