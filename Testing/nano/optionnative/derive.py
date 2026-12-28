#!/usr/bin/env python3
"""derive.py CHECK DIR [-v] : words that nano reads and then DROPS: Lean may refuse a program because of one, and nano does not look.  UNPROVEN test glue.
1. `deriving`: every class, every pair, all four, on a structure, an enum and a type whose constructors have fields, for every type of a field (other types with and without the same class).
   (Until 2026-12-28 nano accepted `inductive E where | a (p : P) | b deriving DecidableEq` although `P` has no such instance: Lean refuses.)
2. comments, doc comments, attributes, `private`, `section`, defaults and the like, at every place of a program with every kind of declaration.
Exit 1 if nano accepts what Lean refuses, or on another value.  -v: also the valid programs that nano refuses."""
import itertools, os, subprocess, sys
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H + "/../enumnative"); import both
CL = ["DecidableEq", "BEq", "Repr", "Inhabited"]; DER = [""] + CL + [f"{a}, {b}" for a, b in itertools.product(CL, CL)] + [", ".join(CL), "Repr, BEq, Inhabited", "Hashable", "Ord", ""][:4]
d = lambda c: f"\n  deriving {c}" if c else ""
M = "\ndef m (i : List UInt8) : List UInt8 := put [] (rd i 0)\n"
CE = "inductive C where\n  | r | g%s\n"; PS = "structure P where\n  x : UInt64\n  y : UInt64%s\n"; SU = "inductive D where\n  | u (z : UInt64) | v%s\n"
FT = [("UInt64", ""), ("Bool", ""), ("UInt8", ""), ("Nat", ""), ("Buf", ""), ("List UInt8", ""), ("Option UInt64", "")] + [(t, s % d(c)) for t, s in (("C", CE), ("P", PS), ("D", SU)) for c in [""] + CL + ["DecidableEq, Repr"]] + [("Option C", CE % ""), ("Option C", CE % d("Repr")), ("Option P", PS % ""), ("Option D", SU % "")]
T = [p + f"inductive E where\n  | a (x : {t}) | b{d(c)}" + M for t, p in FT for c in DER] + [p + f"inductive E where\n  | b | c | a (y : UInt64) (x : {t}){d(c)}" + M for t, p in FT for c in [""] + CL]
T += [p + f"structure E where\n  x : {t}\n  y : UInt64{d(c)}" + M for t, p in FT for c in [""] + CL] + [f"inductive E where{b}{d(c)}" + M for c in DER for b in ("\n  | a", "\n  | a | b", " | a | b | c")]
T += [f"inductive E where\n  | a | b{d(c)}\ndef f (e g : E) : UInt64 := if e {o} g then 1 else 2" + M for c in DER for o in ("==", "=", "!=")]; n1 = len(T)
W = ["-- c\n", "/- c -/", "/-- d -/", "/-! m -/", "@[inline]", "@[specialize, noinline]", "@[simp]", "@[ext]", "private", "protected", "noncomputable", "partial", "unsafe", "section", "end", "section\nend", "namespace N1", "open C", "open C in", "where", "deriving Repr", "deriving BEq, Repr", "deriving",
  "deriving instance Repr for C", ":= 3", ": Type", "()", ";", ",", "|", "mutual", "set_option autoImplicit true", "set_option autoImplicit true in", "local", "variable (q : UInt64)", "universe u", "@[inline] private", "/-- d -/ private", "/-- d -/ @[inline]", "private /- c -/", "extends P", "termination_by n", "decreasing_by skip"]
L = ["structure P where", "  x : UInt64", "  y : UInt64", "inductive C where", "  | r", "  | g", "  deriving BEq", "inductive S where", "  | a (u : UInt64) (p : P)", "  | b (c : C)", "def f (s : S) : UInt64 :=", "  match s with", "  | .a u p => u + p.x", "  | .b c => if c == .r then 1 else 2", "def l : Nat → UInt64 → UInt64", "  | 0, a => a", "  | n + 1, a => l n (a + 1)",
  "def m (i : List UInt8) : List UInt8 :=", "  put [] (f (.a (rd i 0) ⟨l 3 (rd i 1), 2⟩))"]
SC = [w for w in W if any(k in w for k in ('section', 'end', 'namespace', 'mutual', 'open', 'local', 'variable', 'universe', 'set_option'))]   # these go on after their line: one Lean run each, no namespace around
W = [w for w in W if w not in SC]
for w in W + SC:
    if w == SC[0]: n2 = len(T)
    for k in range(len(L) + 1):
        T.append("\n".join(L[:k] + [w.rstrip("\n")] + L[k:]) + "\n")
        if k < len(L):
            a = L[k].lstrip(); T.append("\n".join(L[:k] + [L[k][:len(L[k]) - len(a)] + w + (" " if w[-1] != "\n" else "    ") + a] + L[k + 1:]) + "\n"); T.append("\n".join(L[:k] + [L[k] + " " + w.rstrip("\n")] + L[k + 1:]) + "\n")
def alone(z):
    A, i = z; f = f"{A}/{i}.lean"; open(f, "w").write(both.PRE + "\n" + open(f"{A}/p{i}").read()); return i, "error" not in subprocess.run(["lean", "-Dlinter.all=false", f], capture_output=True, text=True).stdout
if __name__ == "__main__":
    CH, D = map(os.path.abspath, sys.argv[1:3]); R = both.run(CH, D, T[:n2]); bad = 0; A = D + "/alone"; os.makedirs(A, exist_ok=True); X = T[n2:]
    for i, t in enumerate(X): open(f"{A}/p{i}", "w").write(t)
    open(A + "/list", "w").write("".join(f"{A}/p{i}\n" for i in range(len(X)))); open(A + "/ins", "w").write("0 0\n"); v = [l.split(" ", 1)[1].strip() for l in subprocess.run([CH, A + "/list", A + "/ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(v) == len(X)
    with Pool(4) as p: L = p.map(alone, [(A, i) for i, w in enumerate(v) if w.startswith("ok") or "-v" in sys.argv], chunksize=4)
    ok = dict(L); W1 = [i for i, w in enumerate(v) if w.startswith("ok") and not ok[i]]; bad += len(W1); print(f"== scopes: {len(X)} programs; nano accepts {sum(w.startswith('ok') for w in v)}; wrong accepts {len(W1)}")
    for i in W1[:6]: print("  BAD", X[i].replace("\n", " ⏎ "))
    for n, (I, J) in {"deriving": (0, n1), "dropped words": (n1, n2)}.items(): print("==", n, end=": "); a, b = both.report(T[I:J], R[I:J]); bad += len(a) + len(b)
    if "-v" in sys.argv:
        for t, (l, v) in zip(T, R):
            if l is not None and not v.startswith("ok"): print("valid, refused", v, t[:-1].replace("\n", " ⏎ ")[:300])
    print(f"derive: {len(T)} programs, bad {bad}"); sys.exit(1 if bad else 0)
