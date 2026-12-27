#!/usr/bin/env python3
"""terms_nat.py BUILT DIR FILE.. : the TERM CHECK (Testing/nano/expr/terms_main.lean, TERM_CHECK.md) with the prototype's `NatPass.emitXs`: for each program (texts, @LIST = a file
with one path per line) that the prototype accepts, its Lean term for each def against the one Lean makes of the text; equal, or proved equal by Lean's kernel.  Exit 1 on a difference.
BUILT: a directory made by build.sh.  SABOTAGE=1: Lean gets each text with ONE operator, comparison or number of the def `g` changed: every one must be reported."""
import collections, os, random, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
B, O = map(os.path.abspath, sys.argv[1:3]); H = os.path.dirname(os.path.abspath(__file__)); E = f"{H}/../../nano/expr"; os.makedirs(O, exist_ok=True); JOBS = int(os.environ.get("JOBS", "4"))
F = [y for x in sys.argv[3:] for y in ([l.strip() for l in open(x[1:])] if x[0] == "@" else [x])]; SAB = os.environ.get("SABOTAGE") == "1"
le = open(f"{E}/lean_expr.lean").read(); a, b = le.index("def rhsOf"), le.index("/-- S format (EXPR.md)"); t = open(f"{E}/terms_main.lean").read()
assert t.count("match ExprSpec.emitXs nsrc.toList with") == 1; t = t.replace("match ExprSpec.emitXs nsrc.toList with", "match NatPass.emitXs nsrc.toList with")
open(f"{O}/TermsTool.lean", "w").write("import Lean\nimport NatPass\nopen Lean Meta\ndef preDefs : List Name := []\n" + le[a:b] + t)
open(f"{O}/TermsRun.lean", "w").write("import TermsTool\nunsafe def main (args : List String) : IO Unit := termsMain args\n")
open(f"{O}/Pre.lean", "w").write(open(f"{H}/../../../Nano/Main/Prelude.lean").read() + "\ndef toN (a : UInt64) : Nat := a.toNat\ndef ofN (n : Nat) : UInt64 := UInt64.ofNat n\n")
env = dict(os.environ, LEAN_PATH=O); r = subprocess.run(["lake", "env", "lean", "-R", O, "-o", f"{O}/TermsTool.olean", f"{O}/TermsTool.lean"], cwd=B, env=env, capture_output=True, text=True); assert r.returncode == 0, (r.stdout + r.stderr)[-3000:]
TOK = re.compile(r"\s+|[A-Za-z_][A-Za-z0-9_'.]*|\d+|<<<|>>>|&&&|\|\|\||\^\^\^|&&|\|\||:=|=>|==|!=|<=|>=|→|.", re.S); AR, CM = ["+", "-", "*", "/", "%"], ["<", "==", ">", "<=", ">=", "!="]
def sab(r, s):
    i = s.index("def g "); j = s.index("\ndef ", i + 5); k = TOK.findall(s[i:j]); st = k.index(":=")
    c = [n for n, x in enumerate(k) if n > st and (x in AR + CM or x.isdigit())]
    if not c: return None
    n = r.choice(c); x = k[n]; k[n] = r.choice([y for y in AR if y != x]) if x in AR else r.choice([y for y in CM if y != x]) if x in CM else str(int(x) + 1); return s[:i] + "".join(k) + s[j:]
r = random.Random(5); L = []
for n, f in enumerate(F):
    if SAB:
        s = sab(r, open(f).read())
        if s: open(f"{O}/{n}.lean", "w").write(s); L.append(f"{f}\t{O}/{n}.lean")
    else: L.append(f)
def run(j):
    open(f"{O}/list{j}", "w").write("".join(l + "\n" for l in L[j::JOBS]))
    p = subprocess.run(["lake", "env", "lean", "--tstack=1000000", "--run", f"{O}/TermsRun.lean", f"{O}/Pre.lean", f"{E}/terms_lemmas.lean", f"{O}/list{j}"], cwd=B, env=env, capture_output=True, text=True); assert p.returncode == 0, (p.stderr + p.stdout)[-1500:]
    R = collections.defaultdict(list)
    for l in p.stdout.splitlines(): k, i, x = l.split(" ", 2); R[L[j::JOBS][int(i)]].append((k, x))
    assert len(R) == len(L[j::JOBS]); return R
C = collections.Counter(); D = []; miss = []
with ThreadPoolExecutor(JOBS) as ex: RR = list(ex.map(run, range(JOBS)))
for R in RR:
    for f, rows in R.items():
        d = [x.split(" ", 2)[:3] for k, x in rows if k == "D"]; p = [x for k, x in rows if k == "P"]; ok = any(x.startswith("ok") for x in p); C["programs"] += 1
        if any(x.startswith("nano-rejects") for x in p): C["refused by the prototype"] += 1; continue
        if any(x.startswith("lean-rejects") for x in p): C["rejected by Lean"] += 1; D += [] if SAB else [(f, p)]; continue
        assert ok, (f, rows); b = [x for x in d if x[1] != "equal" and not x[1].startswith("proved")]
        C["compared"] += 1; C["defs"] += len(d); C["the same term"] += sum(x[1] == "equal" for x in d); C["proved equal"] += sum(x[1].startswith("proved") for x in d); C["DIFFERENT"] += len(b)
        if SAB and not b: miss.append((f, [x[:2] for x in d if x[1] != "equal"]))
        if b and not SAB: D.append((f, [" ".join(x) for x in b][:2]))
print(", ".join(f"{v} {k}" for k, v in C.items()))
if SAB: print(f"self-test: {C['compared'] - len(miss)} of {C['compared']} changes reported; proved equal {sum(bool(m[1]) for m in miss)}, not seen {sum(not m[1] for m in miss)}"); [print(m) for m in miss[:12]]; sys.exit(any(not m[1] for m in miss))
for d in D[:10]: print(d)
sys.exit(bool(D))
