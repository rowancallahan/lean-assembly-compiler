#!/usr/bin/env python3
"""terms.py [fast|full] [OUTDIR] : the TERM CHECK (Testing/notes/TERM_CHECK.md): on many programs, the Lean term nano says
each def means (`ExprSpec.emitXs`) against the term Lean's elaborator makes of the same text, per def (terms_main.lean).
Prints a table; every def that is not equal and every program nano accepts and Lean rejects must be a line of
terms_baseline.txt (key: hash of the text, def, kind, hash of both terms), else exit 1.  Also exit 1: fewer programs or
equal defs in a set than the baseline's floors (a check that compares nothing must not pass), or a mutation missed.
  fast  examples, kernels, all probes, hand probes, FUZZ=150 programs of nanogen.py and 12 per feature of feat_fuzz.py;
        mutations on the examples and kernels
  full  nanogen.py x 1500, feat_fuzz.py x 100 per feature with as many mutants, C's and E's source, mutations on
        everything but C, E and the fuzz programs
  UPDATE_BASELINE=1  (full) rewrites the baseline: read its diff line by line
  SABOTAGE=1         self-test: Lean gets each program with ONE token changed; every changed def must be reported
UNPROVEN glue.  Needs Lean (elan) and `lake build Nano.Expr.ExprSpec` (the root package or Main/; env REFPKG)."""
import collections, glob, hashlib, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); TOP = os.path.abspath(f"{H}/../../.."); V = f"{TOP}/Testing/nano/v2self"
MODE = sys.argv[1] if len(sys.argv) > 1 else "fast"; assert MODE in ("fast", "full"), __doc__
O = os.path.abspath(sys.argv[2]) if len(sys.argv) > 2 else tempfile.mkdtemp(); os.makedirs(f"{O}/src", exist_ok=True)
FULL = MODE == "full"; SEED = 20261226   # fixed: the baseline is for these programs
UPD, SAB = os.environ.get("UPDATE_BASELINE") == "1", os.environ.get("SABOTAGE") == "1"
JOBS = int(os.environ.get("JOBS", os.cpu_count() or 4)); PKG = os.environ.get("REFPKG", TOP)
BASE = f"{H}/terms_baseline.txt"; PRE = f"{TOP}/Nano/Main/Prelude.lean"
assert not (UPD and (SAB or not FULL)), "the baseline is written by a plain full run"
sha = lambda s: hashlib.sha256(s if isinstance(s, bytes) else s.encode()).hexdigest()[:12]
rd = lambda f: open(f, "rb").read()

# ---------------------------------------------------------------- the programs: (set, name, text)
P = []
def add(s, n, t): P.append((s, n, t if isinstance(t, bytes) else t.encode()))
for f in sorted(glob.glob(f"{V}/examples/*.lean")): add("examples", os.path.basename(f)[:-5], rd(f))
LIB = rd(f"{TOP}/Nano/Lib/Math.lean")
for f in sorted(glob.glob(f"{TOP}/Testing/programs/kernels/*.lean") + glob.glob(f"{TOP}/Testing/programs/kernels/natural/*.lean")):
    t = rd(f); add("kernels-natural" if "/natural/" in f else "kernels", os.path.basename(f)[:-5], (LIB if re.search(rb"^-- lib: math$", t, re.M) else b"") + t)
for f in sorted(glob.glob(f"{TOP}/Testing/nano/probeset/*/*.lean")): add("probes", os.path.relpath(f, f"{TOP}/Testing/nano/probeset")[:-5], rd(f))
NF, NP = 150, 12; nf = 1500 if FULL else NF   # the fast programs are the first ones of the full run
with tempfile.TemporaryDirectory() as d:
    subprocess.run([sys.executable, f"{V}/fuzz/nanogen.py", str(SEED), str(nf), d], check=True, stdout=subprocess.DEVNULL)
    fs = sorted(glob.glob(f"{d}/*.src"), key=lambda f: int(re.search(r"\d+", os.path.basename(f))[0])); assert len(fs) == nf
    for f in fs: add("fuzz-nanogen", os.path.basename(f)[:-4], rd(f))
    # feat_fuzz.py is a script: give it a directory with (empty) compilers; only its generators are used
    for x in ("B2.bin", "shim_rv"): open(f"{d}/{x}", "w").close()
    argv, sys.argv = sys.argv, ["feat_hand", d]; sys.path.insert(0, f"{V}/fuzz"); sys.dont_write_bytecode = True
    import feat_hand as FH; F = FH.F; sys.argv = argv
for f in sorted(glob.glob(f"{V}/fuzz/feat_hand/*.txt")):
    for i, b in enumerate(x for x in open(f).read().split("\n====\n") if x.strip()):   # wrapped as feat_hand.py's `one`
        t = b.strip("\n") + "\n" if "def m " in b else (F.RD + "\n" + FH.H + "def g (a b c : UInt64) : UInt64 :=\n" + b.rstrip("\n") + "\n\n"
            + F.WR("[]") + "\ndef m (x : List UInt8) : List UInt8 := w x (g (r x 0) (r x 8) (r x 16))\n")
        add("base-gaps" if "base_gaps" in f else "hand-probes", f"{os.path.basename(f)[:-4]}{i}", t)
for feat in F.ALLF:
    r = random.Random(f"{SEED}/{feat}"); ps = [F.program(r, feat)[0] for _ in range(100 if FULL else NP)]
    for i, t in enumerate(ps): add("fuzz-feat", f"{feat}{i}", t)
    if FULL:
        for i in range(100): add("fuzz-feat-mutants", f"{feat}m{i}", F.mutate(r, r.choice(ps)))
if FULL:   # C (also the step `leanc`, in the kernel) and E, the emitter in nano (Nano/Expr/Emit.lean)
    e = f"{O}/E.src"; subprocess.run([sys.executable, f"{H}/build_E.py", e], check=True, stdout=subprocess.DEVNULL); add("E", "E", rd(e))
    add("C", "self_S_input", rd(f"{V}/self_S_input.txt"))

# ---------------------------------------------------------------- self-test texts: one token of the program changed
TOK = re.compile(rb"--[^\n]*|/-.*?-/|\s+|[A-Za-z_][A-Za-z0-9_'.]*|\d+|<<<|>>>|&&&|\|\|\||\^\^\^|:=|=>|==|.", re.S)
OPS = [b"+", b"-", b"*", b"/", b"%", b"&&&", b"|||", b"^^^"]
def sabotage(r, t):
    k = TOK.findall(t); c = [i for i, x in enumerate(k) if x in OPS + [b"<<<", b">>>", b"==", b"<"] or (x.isdigit() and k[i-2:i-1] != [b"|"] and k[i+1:i+2] != [b","])]
    if not c: return None
    i = r.choice(c); x = k[i]
    k[i] = (r.choice([o for o in OPS if o != x]) if x in OPS else {b"<<<": b">>>", b">>>": b"<<<", b"==": b"<", b"<": b"=="}.get(x) or str(int(x) + 1).encode())
    return b"".join(k)

# ---------------------------------------------------------------- run
tool = f"{O}/Terms.lean"; le = open(f"{H}/lean_expr.lean").read()
a, b = le.index("def rhsOf"), le.index("/-- S format (EXPR.md)"); assert 0 < a < b and "def unfoldMatchers" in le[a:b]
open(tool, "w").write("import Lean\nimport Nano.Expr.ExprSpec\nopen Lean Meta\ndef preDefs : List Name := []\n" + le[a:b] + open(f"{H}/terms_main.lean").read())
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
if SAB:
    r = random.Random(SEED); P = [(s, n, t, sabotage(r, t)) for s, n, t in P if s not in ("C", "E")]; P = [p for p in P if p[3]]
else: P = [(s, n, t, None) for s, n, t in P]
for i, (_, _, t, u) in enumerate(P):
    open(f"{O}/src/{i}", "wb").write(t)
    if u: open(f"{O}/src/{i}.lean", "wb").write(u)
rows = {}   # program index -> output lines
def run(job):
    j, ix, mut = job
    open(f"{O}/list{j}", "w").write("".join(f"{O}/src/{i}" + (f"\t{O}/src/{i}.lean" if P[i][3] else "") + "\n" for i in ix))
    with open(f"{O}/out{j}", "w") as o, open(f"{O}/err{j}", "w") as e:
        r = subprocess.run(["lake", "env", "lean", "--tstack=1000000", "--run", tool, PRE, f"{O}/list{j}"] + (["mutate"] if mut else []), cwd=PKG, env=env, stdout=o, stderr=e)
    if r.returncode: raise SystemExit(f"terms: the tool failed (exit {r.returncode}) on {O}/list{j}: " + (rd(f"{O}/err{j}") + rd(f"{O}/out{j}")).decode()[-600:])
    for l in open(f"{O}/out{j}"):
        k, i, x = l.rstrip("\n").split(" ", 2); rows.setdefault(ix[int(i)], []).append((k, x))
wantmut = lambda s: not SAB and (s in ("examples", "kernels") or FULL and s in ("kernels-natural", "probes", "hand-probes"))
big = [i for i, p in enumerate(P) if p[0] in ("C", "E")]; J = [(f"b{i}", [i], False) for i in big]
for m in (False, True):
    ix = [i for i, p in enumerate(P) if i not in big and wantmut(p[0]) == m]; n = max(1, min(4 * JOBS, len(ix) // 20)) if ix else 0
    J += [(f"{int(m)}_{j}", ix[j::n], m) for j in range(n)]
with ThreadPoolExecutor(JOBS) as ex: list(ex.map(run, J))

# ---------------------------------------------------------------- results
num = lambda t: "NUM" if ("UInt64" in t or "Nat" in t) and t != "Nat.casesOn.{1}" else t
def label(d):   # a LABEL, never a match: equal once every UInt64 / Nat constant is renamed NUM
    m = re.search(r"nano (.*)\tlean (.*)$", d)
    return "numeral-typing" if m and [num(x) for x in m[1].split()] == [num(x) for x in m[2].split()] else None
LIM = {"C": 0, "E": 0, "fuzz-feat-mutants": 0, "fuzz-nanogen": NF, "fuzz-feat": NP}
infast = lambda s, n: s not in LIM or int(re.search(r"\d*$", n)[0] or 0) < LIM[s]
C = collections.defaultdict(collections.Counter); fast = collections.defaultdict(collections.Counter); diffs = []; missed = []
for i, (s, n, t, u) in enumerate(P):
    c = C[s]; c["programs"] += 1; assert i in rows, f"no output for {s}/{n} (see {O}/err*)"
    done = False
    for k, x in rows[i]:
        w = x.split(" ", 2)
        if k == "P":
            done |= w[0] in ("ok", "nano-rejects", "lean-rejects")
            if w[0] == "nano-rejects": c["nano rejects"] += 1
            elif w[0] == "ok": c["compared"] += 1
            elif w[0] == "lean-rejects": c["Lean rejects"] += 1; diffs.append((s, n, "-", "lean-rejects", x, sha(t), "-"))
            else: c["unhandled"] += 1; diffs.append((s, n, "-", "unhandled", x, sha(t), sha(x)))
        elif k == "D":
            c["defs"] += 1
            if w[1] == "equal": c["equal"] += 1; continue
            kind = (None if w[1].startswith("proved") else label(x)) or {"type": "different", "value": "different"}.get(w[1], w[1])
            c[kind] += 1; diffs.append((s, n, w[0], kind, x, sha(t), sha(w[2])))
        elif k == "L": c["(kernel limit)"] += 1
        elif k == "M": c["mutations"] += int(w[1]); c["caught"] += int(w[2])
        elif k == "m": missed.append(f"{s}/{n} {x}")
    if infast(s, n): fast[s]["compared"] += any(k == "P" and x.startswith("ok") for k, x in rows[i]); fast[s]["equal"] += sum(k == "D" and x.split(" ")[1] == "equal" for k, x in rows[i])
    assert done, f"the tool stopped in {s}/{n} (see {O}/err*)"
cols = ["programs", "nano rejects", "Lean rejects", "compared", "defs", "equal", "(kernel limit)", "proved-let", "proved-match", "different", "numeral-typing", "unhandled", "kernel", "mutations", "caught"]
C["TOTAL"] = sum(C.values(), collections.Counter())
print("| set | " + " | ".join(cols) + " |\n|" + "---|" * (len(cols) + 1))
for s, c in C.items(): print(f"| {s} | " + " | ".join(str(c[k]) for k in cols) + " |")
with open(f"{O}/diffs.txt", "w") as f:
    for s, n, d, k, x, h, g in diffs: f.write(f"{s}/{n} {d} {k} {h} {g}\n  {x}\n")
line = lambda e: f"{e[5]} {e[2]} {e[3]} {e[6]}"
if UPD:
    floor = [f"floor {m} {s} {c['compared']} {c['equal']}" for m, T in (("fast", fast), ("full", C)) for s, c in T.items() if s != "TOTAL"]
    seen = {}
    for e in diffs: seen.setdefault(line(e), f"{line(e)}  # {e[0]}/{e[1]}")
    open(BASE, "w").write("# terms.py: known differences (`TEXTHASH def kind TERMSHASH`) and floors (`floor MODE set compared equal`). TERM_CHECK.md\n"
                          + "\n".join(floor + sorted(seen.values(), key=lambda l: (l.split("# ")[1], l))) + "\n")
    print("baseline rewritten:", BASE)
B = [l.split("  #")[0].strip() for l in open(BASE) if not l.startswith("#")]; known = set(B); fail = False
new = [e for e in diffs if line(e) not in known]
if SAB:   # nano's table is of the original text, Lean's of the changed one: every compared program must have a NEW difference
    bad = {(s, n) for s, n, *_ in new}
    ok = [f"{s}/{n}" for i, (s, n, _, _) in enumerate(P) if (s, n) not in bad and any(x.startswith("ok") for _, x in rows[i])]
    dead = bad - {(s, n) for s, n, _, k, *_ in new if not k.startswith("proved")}   # the change is in an unused `let`
    print(f"self-test: {C['TOTAL']['compared']} changed programs compared, {len(ok)} not reported, {len(dead)} reported as equal by proof" + ("".join(" " + x for x in ok[:20])))
    sys.exit(1 if ok or C["TOTAL"]["compared"] < 100 else 0)
if new:
    fail = True; print(f"NEW DIFFERENCES: {len(new)} (all: {O}/diffs.txt)")
    for s, n, d, k, x, _, _ in new[:12]: print(f"  {s}/{n} def {d}: {k}: {x.split(' ', 2)[-1][:300]}")
fl = {tuple(l.split()[1:3]): list(map(int, l.split()[3:])) for l in B if l.startswith("floor ")}
for s, c in C.items():
    if s == "TOTAL": continue
    m = fl.get((MODE, s))
    if m is None: fail = True; print(f"no floor for {MODE} {s} in the baseline")
    elif c["compared"] < m[0] or c["equal"] < m[1]: fail = True; print(f"TOO FEW in {s}: compared {c['compared']} (floor {m[0]}), equal {c['equal']} (floor {m[1]})")
if missed or C["TOTAL"]["mutations"] == 0: fail = True; print(f"MUTATIONS MISSED: {len(missed)}\n  " + "\n  ".join(missed[:12]))
t = C["TOTAL"]
print(f"terms ({MODE}): {t['compared']} programs, {t['defs']} defs: {t['equal']} equal, {t['defs'] - t['equal']} not, {t['Lean rejects']} programs Lean rejects "
      f"({len(new)} new); mutations {t['caught']}/{t['mutations']} caught" + (" FAILED" if fail else ""))
sys.exit(1 if fail else 0)
