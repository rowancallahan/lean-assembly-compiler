#!/usr/bin/env python3
"""clash.py NANORUN DIR : names that `deriving` makes (`instBEqC`, …).  A later declaration of that name is an error in Lean.  The rules of the types stage accept it; the compiler B2.bin must refuse it
(NameC.lean, `j4`: no declared name is `inst` + capital letter).  Exit 1 if B2.bin accepts a program that Lean refuses."""
import os, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.append(H + "/../enumnative")
import both
from cases import G, M, F, I
RUN, W = map(os.path.abspath, sys.argv[1:3]); os.makedirs(W, exist_ok=True); B2 = H + "/../v2self/B2.bin"; T = {}
for cl in ("BEq", "DecidableEq", "Repr", "Inhabited"):
    for nm in (f"inst{cl}C", f"inst{cl}", f"decEqC", "beqC", "reprC", "instr", "install"):
        t = I("  deriving " + cl); d = f"def {nm} (y : UInt64) : UInt64 := y + 1\n"; s = f"structure {nm} where\n  x1 : UInt64\n  x2 : UInt64\n"; n = f"inductive {nm} where | x1 | x2 deriving {cl}\n"
        T.update({(cl, nm, "def after"): t + F + d + G(f"{nm} a") + M, (cl, nm, "def before"): d + t + F + G(f"{nm} a") + M, (cl, nm, "structure after"): t + s + F + G("a") + M, (cl, nm, "enum after"): t + n + F + G("a") + M})
pre = open(H + "/../../../Nano/Main/Prelude.lean").read() + "\n"; bad = acc = ref = 0
for i, (k, t) in enumerate(T.items()):
    open(f"{W}/p{i}", "w").write(t); p = subprocess.run([RUN, B2, f"{W}/p{i}", W + "/b", "1900"], capture_output=True, text=True); yes = "status 0 " in p.stderr; assert yes or "nano: program refused" in p.stderr, p.stderr
    acc += yes
    lean = "error" not in both.lean(W + "/l.lean", pre + both.ns(0, t)); ref += not lean
    if yes and not lean: bad += 1; print("  WRONG ACCEPT", k)
assert ref >= 12 and acc >= 40, (ref, acc)
print(f"enumeq/clash: {len(T)} programs, Lean refuses {ref}, the compiler accepts {acc}, {bad} wrong accepts"); sys.exit(1 if bad else 0)
