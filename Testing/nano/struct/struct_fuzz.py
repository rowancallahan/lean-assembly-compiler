#!/usr/bin/env python3
"""struct_fuzz.py [WORKDIR] [SEED] [N]: mutation fuzz of the structure prototype against Lean 4.35.0-rc3.
N mutants (default 300) of the ACCEPT programs of cases.py: one or two random token edits each (delete, duplicate, swap
neighbours, replace a name by another name of the program (any, or of the same kind), replace a punctuation token by
another, change a whitespace token: layout).  For every mutant
that nano accepts (StructSpec.lower, then ExprSpec.emitXs on the lowered text) Lean must elaborate the ORIGINAL mutant
without error, and `m` must agree between the mutant and its lowering on the inputs.  FAIL otherwise.
Fixed seed (default 20261226).  UNPROVEN test glue."""
import os, random, re, subprocess, sys, tempfile
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cases import ACCEPT
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../.."))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 20261226
N = int(sys.argv[3]) if len(sys.argv) > 3 else 300
os.makedirs(W, exist_ok=True)
PRE = open(f"{ROOT}/Nano/Main/Prelude.lean").read().split("-/", 1)[1]
TOK = re.compile(r"\s+|[A-Za-z_][A-Za-z0-9_']*|[0-9]+|:=|=>|==|<<<|>>>|&&&|\|\|\||\^\^\^|--|/-|-/|.", re.S)
PUNCT = ["(", ")", "{", "}", "⟨", "⟩", ",", ".", ":=", ":", ";", "|", "=>", "with", "+", "<", "=="]
INS = [[], [1], [3, 4], [200, 100, 7]]

def mutate(rnd, src):
    t = TOK.findall(src)
    idx = [i for i, x in enumerate(t) if not x.isspace()]
    ws = [i for i, x in enumerate(t) if x.isspace()]
    isn = lambda x: re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", x) is not None
    names = sorted({x for x in t if isn(x)})
    for _ in range(rnd.choice([1, 1, 2])):
        i = rnd.choice(idx); k = rnd.randrange(8)
        if k == 0: t[i] = ""
        elif k == 1: t[i] = t[i] + " " + t[i]
        elif k == 2:
            j = idx[min(idx.index(i) + 1, len(idx) - 1)]; t[i], t[j] = t[j], t[i]
        elif k == 3: t[i] = rnd.choice(names)
        elif k == 4: t[i] = rnd.choice(PUNCT)
        elif k == 5:   # a name by another name of the same kind (type-like: capitalised; else value-like)
            i = rnd.choice([j for j in idx if isn(t[j])])
            t[i] = rnd.choice([n for n in names if n[0].isupper() == t[i][0].isupper()] + ["UInt64"] * t[i][0].isupper())
        else:          # layout: a whitespace token by another
            i = rnd.choice(ws); t[i] = rnd.choice([" ", "", "\n", "\n  ", "\n    ", "  ", "\n "])
    return "".join(t)

def lean_case(name):
    body = PRE + "\nnamespace Orig\n" + open(f"{W}/{name}.src").read() + "\nend Orig\nnamespace Low\n" + \
        open(f"{W}/{name}.low").read() + "\nend Low\n"
    for i in INS: body += f"#eval s!\"EQ {{decide (Orig.m {i} = Low.m {i})}}\"\n"
    fn = f"{W}/{name}.lean"; open(fn, "w").write(body)
    p = subprocess.run(["lake", "env", "lean", fn], cwd=f"{ROOT}/Main", capture_output=True, text=True, timeout=600)
    return name, p.stdout + p.stderr

def main():
    for f in os.listdir(W):
        if f.endswith((".low", ".src")): os.remove(f"{W}/{f}")
    rnd = random.Random(SEED); seen = set(s for _, s, _ in ACCEPT); k = 0
    while k < N:
        m = mutate(rnd, rnd.choice(ACCEPT)[1])
        if m in seen: continue
        seen.add(m); open(f"{W}/f{k:04d}.src", "w").write(m); k += 1
    out = subprocess.run(["lake", "env", "lean", "--run", f"{ROOT}/Testing/nano/struct/Lower.lean", W], cwd=f"{ROOT}/Main",
                         capture_output=True, text=True, timeout=3600)
    nano = dict(l.split(" ", 1) for l in out.stdout.strip().split("\n") if " " in l)
    assert len(nano) == N, out.stdout[-2000:] + out.stderr[-2000:]
    acc = sorted(n for n, v in nano.items() if v == "ACCEPT")
    with Pool(4) as pool: res = pool.map(lean_case, acc)
    fail = 0
    for name, o in res:
        eqs = [l for l in o.split("\n") if l.startswith('"EQ ')]
        if "error" in o or len(eqs) != len(INS) or not all(l.startswith('"EQ true') for l in eqs):
            fail += 1; print(f"FAIL {name}: nano accepts, Lean: {o[:600]}\n--- source:\n{open(f'{W}/{name}.src').read()}")
    rl = sum(v == "REJECT lower" for v in nano.values())
    print(f"seed {SEED}: {N} mutants; nano accepts {len(acc)} (all checked in Lean), rejects {N - len(acc)} ({rl} in the lowering, {N - len(acc) - rl} in the unchanged front end); {fail} FAIL")
    sys.exit(1 if fail else 0)

if __name__ == "__main__": main()
