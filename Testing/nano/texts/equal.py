#!/usr/bin/env python3
"""equal.py OUT : Lean's kernel proves, for the programs below, that what the text stage writes (Show.lean) computes the same as the program with `puts` and `String`: every def, for all arguments.
A `String` in the program is a constructor of the hidden type; `toS` gives the text back.  SABOTAGE=1: the program for Lean gets one letter of one text changed: no proof may go through.  Needs `lake build Nano.Lexer.DsSpec` in Main.  UNPROVEN test glue."""
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.abspath(H + "/../../.."); O = os.path.abspath(sys.argv[1]); os.makedirs(O, exist_ok=True); SAB = os.environ.get("SABOTAGE") == "1"
import texts
P = [t[1:] for t in texts.T if t[0] == "+" and 'puts' in t and not re.search(r"\b(structure|inductive|section)\b|/-|--", t)]; assert len(P) >= 25, len(P)
PRE = open(R + "/Nano/Main/Prelude.lean").read()
LIT = re.compile(r'"(?:[^"\\]|\\.)*"')
def sab(p):
    """one more letter at the end of the last text that is not empty"""
    m = [x for x in LIT.finditer(p) if len(x[0]) > 2][-1]; return p[:m.end() - 1] + "Z" + p[m.end() - 1:]
def job(k):
    p = P[k]; L = sab(p) if SAB and any(len(x) > 2 for x in LIT.findall(p)) else p; n = open(f"{O}/{k}.shown").read(); q = LIT.findall(L); s = PRE
    s += f"namespace L\n{L}\nend L\nnamespace N\n{n}\nend N\nopen N\n"
    s += "def toS : q_T → String\n" + "".join(f"  | .c_{i + 1} => {x}\n" for i, x in enumerate(q)) + "\n"
    s += "theorem b_app (n : Nat) : ∀ s o, q_b n s o = o ++ q_b n s [] := by\n  induction n with\n  | zero => simp [q_b]\n  | succ n ih => intro s o; simp only [q_b]; split\n                 · simp\n                 · rw [ih _ (put o s), ih _ (put [] s)]; simp [put]\n"
    s += "def w0 (a b c d : UInt64) : List UInt8 := q_w [] a b c d\ntheorem w_app (o : List UInt8) (a b c d : UInt64) : q_w o a b c d = o ++ w0 a b c d := by\n  simp only [w0, q_w]; rw [b_app 8 d, b_app 8 c, b_app 8 b, b_app 8 a, b_app 8 d (q_b 8 c _), b_app 8 c (q_b 8 b _), b_app 8 b (q_b 8 a _)]; simp\n"
    s += "theorem p_eq (o : List UInt8) (t : q_T) : q_p o t = puts o (toS t) := by\n  cases t <;> simp only [q_p, toS, puts, w_app, List.append_assoc] <;> first | exact congrArg (o ++ ·) (by decide +kernel) | exact (List.append_nil o).symm\n"
    s += "theorem i_eq (t : q_T) : q_i t = t := rfl\ntheorem toS_ite (c : Prop) [Decidable c] (a b : q_T) : toS (if c then a else b) = if c then toS a else toS b := by split <;> rfl\n"
    done = ["p_eq", "i_eq", "toS_ite"]
    for f, a, r in sigs(L):
        if a is None:   # a loop: `Nat → ..` with clauses
            s += f"theorem e_{f} : N.{f} = L.{f} := by\n  funext n; induction n <;> funext x o <;> simp_all only [N.{f}, L.{f}, {', '.join(done)}] <;> try rfl\n"
        else:
            v = [x for g, _ in a for x in g.split()]; ty = {x: y for g, y in a for x in g.split()}
            b = "".join(f" ({x} : {'q_T' if ty[x] == 'String' else ty[x]})" for x in v); l = f"N.{f} " + " ".join(v); l = f"toS ({l})" if r == "String" else l
            s += f"theorem e_{f}{b} : {l} = L.{f} " + " ".join(f"(toS {x})" if ty[x] == "String" else x for x in v) + f" := by\n  first | (simp only [N.{f}, L.{f}, {', '.join(done)}]; done) | (simp only [N.{f}, L.{f}, {', '.join(done)}]; rfl) | (simp only [N.{f}, L.{f}, {', '.join(done)}]; (repeat' split) <;> first | rfl | simp_all)\n"
        done.append(f"e_{f}")
    s += "#print axioms e_m\n"; open(f"{O}/{k}.lean", "w").write(s)
    r = subprocess.run(["lean", "-Dlinter.all=false", f"{O}/{k}.lean"], capture_output=True, text=True); out = r.stdout + r.stderr
    ok = r.returncode == 0 and "sorry" not in out and "e_m' depends on axioms: [" in out and not re.search(r"ofReduceBool|native", out)
    return ok, out, L != p
def sigs(p):
    """per def: name, parameters (names, type) or None for a loop, result type"""
    r = []
    for m in re.finditer(r"(?m)^def (\w+)((?: \([^)]*\))*) : ([^\n]*)", p):
        if "→" in m[3]: r.append((m[1], None, None))
        else: r.append((m[1], [(a.strip(), b.strip()) for a, b in re.findall(r"\(([^:)]*):([^)]*)\)", m[2])], m[3].split(":=")[0].strip()))
    return r
for k, p in enumerate(P): open(f"{O}/{k}", "w").write(p)
subprocess.run(["lake", "env", "lean", "--run", H + "/Show.lean", *[f"{O}/{k}" for k in range(len(P))]], cwd=R + "/Main", check=True)
with ThreadPoolExecutor(4) as e: V = list(e.map(job, range(len(P))))
bad = [(k, o) for k, (ok, o, ch) in enumerate(V) if ok == (SAB and ch)]
for k, o in bad[:6]: print("BAD", P[k], "\n", o[:700])
print(f"equal: {len(P)} programs, {sum(v[0] for v in V)} proved by the kernel, {sum(v[2] for v in V)} changed on purpose; bad {len(bad)}"); sys.exit(bool(bad))
