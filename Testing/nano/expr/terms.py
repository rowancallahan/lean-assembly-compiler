#!/usr/bin/env python3
"""terms.py [fast|full] [OUTDIR] : the TERM CHECK (Testing/notes/TERM_CHECK.md): on many programs, the Lean term nano says
each def means (`ExprSpec.emitXs`) against the term Lean's elaborator makes of the same text, per def (terms_main.lean).
A def passes when the terms are the same, or when Lean's KERNEL accepts a proof that they are equal for all arguments
(columns proved-*; the rules for the source rewrites are lemmas, terms_lemmas.lean).  Exit 1 on: any other difference,
or a program nano accepts and Lean rejects, that is not a line of terms_baseline.txt (key: hash of the text, def, kind,
hash of both terms); fewer programs or same terms in a set than 90% of the baseline's floors; a mutation missed or hidden.
  fast  examples, kernels, all probes, hand probes, FUZZ=150 programs of nanogen.py and 12 per feature of feat_fuzz.py;
        mutations on the examples and kernels, 1 + 1 on every def shown equal by a rule
  full  nanogen.py x 1500, feat_fuzz.py x 100 per feature with as many mutants, C's and E's source, mutations on
        everything but C, E and the fuzz programs, 8 + 8 on every def shown equal by a rule
  UPDATE_BASELINE=1  (full) rewrites the baseline: read its diff line by line
  SABOTAGE=1         self-test: Lean gets each program with ONE token changed (fast: one program in 3), and ordered pairs of the forms in
                     PAIRS: every change of meaning must be reported
SRC: read the feature probe scripts (cmp_probe.py, ..) of another checkout.  REFPKG: the package to run in (its
ExprSpec is what is checked).  UNPROVEN glue.  Needs Lean (elan) and `lake build Nano.Expr.ExprSpec` in REFPKG."""
import collections, glob, hashlib, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); TOP = os.path.abspath(f"{H}/../../.."); V = f"{TOP}/Testing/nano/v2self"
MODE = sys.argv[1] if len(sys.argv) > 1 else "fast"; assert MODE in ("fast", "full"), __doc__
O = os.path.abspath(sys.argv[2]) if len(sys.argv) > 2 else tempfile.mkdtemp(); os.makedirs(f"{O}/src", exist_ok=True)
FULL = MODE == "full"; SEED = 20261226   # fixed: the baseline is for these programs
UPD, SAB = os.environ.get("UPDATE_BASELINE") == "1", os.environ.get("SABOTAGE") == "1"
SRC = os.environ.get("SRC", TOP)   # the checkout whose probe scripts are read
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
# the probe scripts of the features (their list `P` of (name, text, ..)), if they are there; only the lists are used
for f in ("cmp_probe", "match_probe", "lit_probe", "widen_probe", "letnl_probe", "layout_probe", "fun_probe", "op_probe", "prop_probe"):
    g = f"{SRC}/Testing/nano/v2self/fuzz/{f}.py"
    if not os.path.exists(g): continue
    ns = {"__file__": g, "__name__": f}; argv, sys.argv = sys.argv, [f, O]
    exec(re.split(r"(?m)^(?:TARGETS\b|for i, \(|def lean_ok)", open(g).read())[0], ns); sys.argv = argv
    for i, p in enumerate(ns["P"]): add(f, f"p{i}", p[2] if f == "letnl_probe" else p[1])
g = f"{SRC}/Testing/nano/v2self/fuzz/asc_fuzz.py"   # its generator
if os.path.exists(g):
    ns = {"__file__": g, "__name__": "asc_fuzz"}; argv, sys.argv = sys.argv, ["asc_fuzz", O, "1", "1"]
    exec(re.split(r"(?m)^def rewrite", open(g).read())[0], ns); sys.argv = argv; r = random.Random(SEED)
    for i in range(150): add("asc_fuzz", f"p{i}", ns["program"](r))
g = f"{SRC}/Testing/nano/v2self/counter/ctr_fuzz.py"   # its generator
if os.path.exists(g):
    ns = {"__file__": g, "__name__": "ctr_fuzz"}; exec(re.split(r"(?m)^INS=", open(g).read())[0], ns)
    for i in range(300): add("ctr_fuzz", f"p{i}", ns["prog"](random.Random(f"{SEED}/{i}"))[0])
sys.path.insert(0, f"{TOP}/Testing/nano/nat3"); import fuzz3a   # `Nat` as the type of parameters, results and variables
for i in range(400): add("nat3", f"p{i}", fuzz3a.G(random.Random(f"{SEED}/{i}")).prog()[1])
for feat in F.ALLF:
    r = random.Random(f"{SEED}/{feat}"); ps = [F.program(r, feat)[0] for _ in range(100 if FULL else NP)]
    for i, t in enumerate(ps): add("fuzz-feat", f"{feat}{i}", t)
    if FULL:
        for i in range(100): add("fuzz-feat-mutants", f"{feat}m{i}", F.mutate(r, r.choice(ps)))
if FULL:   # C (also the step `leanc`, in the kernel) and E, the emitter in nano (Nano/Expr/Emit.lean)
    e = f"{O}/E.src"; subprocess.run([sys.executable, f"{H}/build_E.py", e], check=True, stdout=subprocess.DEVNULL); add("E", "E", rd(e))
    add("C", "self_S_input", rd(f"{V}/self_S_input.txt"))

# programs that are valid Lean and refused on purpose (numrule/refused.txt): the set gets them with written types, the originals are a set of their own
GEN = ("C", "E", "ctr_fuzz", "nat3", "fuzz-nanogen", "fuzz-feat", "fuzz-feat-mutants")
if os.environ.get("DUMP"):   # for numrule/refused.py: the fixed programs, one file each; DUMP_GEN=1 (numrule/run.sh): the generated ones too
    for s, n, t in P:
        if s not in GEN or os.environ.get("DUMP_GEN"): f = f"{os.environ['DUMP']}/{s}/{n.replace('/', '_')}"; os.makedirs(os.path.dirname(f), exist_ok=True); open(f, "wb").write(t)
    sys.exit(0)
# a program with a `structure`, an `inductive` or `Bool`: nano's term has pairs and numbers where Lean's has the structure, the constructor, the truth value, so the terms
# cannot be compared def by def (the same for a `UInt8` outside `List UInt8`: nano's term has the word that holds it; values: lists/uint8).  terms_struct.py proves for each that nano's term of the whole program computes Lean's `m`
STP = []; ST = {(s, n) for s, n, t in P if re.search(rb"(?m)^\s*(structure|inductive)\b|\bBool\b|(?<!List )\bUInt8\b", re.sub(rb"--.*", b"", t))}; STP = [p for p in P if p[:2] in ST]; P = [p for p in P if p[:2] not in ST]
print(f"not compared def by def: {len(ST)} programs of {len(ST) + len(P)} (structures, enums, Bool, UInt8):", *sorted("/".join(x) for x in ST))
import terms_struct; terms_struct.run(STP, f"{O}/struct", JOBS, planted=SAB)   # exits if one is not proved, or a planted mistake is
sys.path.insert(0, f"{V}/numrule"); import refused as RF
REF = RF.load(); Q = []; here = set()
for s, n, t in P:
    h = RF.sha(t)
    if s in GEN or h not in REF: Q.append((s, n, t)); continue
    here.add(h); Q.append(("refused-on-purpose", f"{s}/{n}", t))
    if REF[h][1] is not None: Q.append((s, n + "+types", RF.typed(t, REF[h][1])))
assert here == set(REF), f"numrule/refused.txt lists programs that are no longer in the sets (rerun refused.py): {sorted(REF[h][0] for h in set(REF) - here)[:5]}"
P = Q; print(f"valid Lean, refused on purpose by the number rule: {sum(s == 'refused-on-purpose' for s, _, _ in P)} programs of the fixed sets, {sum(k is None for _, k in REF.values())} of them not helped by a written type")

# ---------------------------------------------------------------- self-test texts: one token of the program changed
TOK = re.compile(rb"--[^\n]*|/-.*?-/|\s+|[A-Za-z_][A-Za-z0-9_'.]*|\d+|<<<|>>>|~~~|&&&|\|\|\||\^\^\^|:=|=>|==|.", re.S)
OPS = [b"+", b"-", b"*", b"/", b"%", b"&&&", b"|||", b"^^^"]
def sabotage(r, t):
    k = TOK.findall(t); c = [i for i, x in enumerate(k) if x in OPS + [b"<<<", b">>>", b"==", b"<"] or (x.isdigit() and k[i-2:i-1] != [b"|"] and k[i+1:i+2] != [b","])]
    if not c: return None
    i = r.choice(c); x = k[i]
    k[i] = (r.choice([o for o in OPS if o != x]) if x in OPS else {b"<<<": b">>>", b">>>": b"<<<", b"==": b"<", b"<": b"=="}.get(x) or str(int(x) + 1).encode())
    return b"".join(k)

# ---------------------------------------------------------------- self-test pairs: nano gets one form, Lean another
M64 = 2 ** 64 - 1; X63 = 2 ** 63
CONDS = [("a > b", lambda a, b: a > b), ("a < b", lambda a, b: a < b), ("a >= b", lambda a, b: a >= b), ("a <= b", lambda a, b: a <= b),
  ("a != b", lambda a, b: a != b), ("a == b", lambda a, b: a == b), ("b > a", lambda a, b: b > a), ("b >= a", lambda a, b: b >= a),
  ("! a < b", lambda a, b: not a < b), ("! ( a > b )", lambda a, b: not a > b), ("a > b && b > 3", lambda a, b: a > b and b > 3),
  ("a > b || b > 3", lambda a, b: a > b or b > 3), ("a >= b && b > 3", lambda a, b: a >= b and b > 3), ("b > 3 && a > b", lambda a, b: b > 3 and a > b),
  ("a > b && ! b > 3", lambda a, b: a > b and not b > 3), ("! ( a > b && b > 3 )", lambda a, b: not (a > b and b > 3)),
  ("! a > b || ! b > 3", lambda a, b: not a > b or not b > 3), ("a < b || a == b", lambda a, b: a <= b),
  (f"(a ^^^ {M64}) < (b ^^^ {M64})", lambda a, b: a > b), (f"(a ^^^ {M64}) < b", lambda a, b: a ^ M64 < b),   # a mask that exchanges the order: both sides, all bits
  (f"(a ^^^ {X63}) < (b ^^^ {X63})", lambda a, b: a ^ X63 < b ^ X63), (f"(a ^^^ {M64 - 1}) < (b ^^^ {M64 - 1})", lambda a, b: a ^ (M64 - 1) < b ^ (M64 - 1))]
PROP = [("a = b", lambda a, b: a == b), ("a == b", lambda a, b: a == b), ("a ≠ b", lambda a, b: a != b), ("a ≤ b", lambda a, b: a <= b), ("a ≥ b", lambda a, b: a >= b), ("¬ a < b", lambda a, b: not a < b),
  ("a > b ∧ b > 3", lambda a, b: a > b and b > 3), ("a > b ∨ b > 3", lambda a, b: a > b or b > 3), ("¬ ( a > b ∨ ¬ b = 3 )", lambda a, b: not (a > b or b != 3)), ("a ≠ b ∧ ¬ a ≤ 3 ∨ b = 3", lambda a, b: a != b and a > 3 or b == 3)]
two = lambda f: "match a, b with " + f
MATCH = [("match a with | 3 => b | _ => 9", lambda a, b: b if a == 3 else 9), ("match a with | 3 | 7 => b | _ => 9", lambda a, b: b if a in (3, 7) else 9),
  ("match a with | 7 | 3 => b | _ => 9", lambda a, b: b if a in (3, 7) else 9), ("match a with | 3 | 8 => b | _ => 9", lambda a, b: b if a in (3, 8) else 9),
  ("match a with | 3 => b | 7 => b | _ => 9", lambda a, b: b if a in (3, 7) else 9), ("match a with | 3 => 9 | 7 => b | _ => 9", lambda a, b: b if a == 7 else 9),
  (two("| 3 , 7 => 1 | 3 , _ => 2 | _ , _ => 3"), lambda a, b: (1 if b == 7 else 2) if a == 3 else 3),
  (two("| 3 , 7 => 2 | 3 , _ => 1 | _ , _ => 3"), lambda a, b: (2 if b == 7 else 1) if a == 3 else 3),
  (two("| 7 , 3 => 1 | 3 , _ => 2 | _ , _ => 3"), lambda a, b: 1 if (a, b) == (7, 3) else 2 if a == 3 else 3),
  (two("| _ , 7 => 1 | 3 , _ => 2 | _ , _ => 3"), lambda a, b: 1 if b == 7 else 2 if a == 3 else 3),
  (two("| 3 , _ => 2 | _ , 7 => 1 | _ , _ => 3"), lambda a, b: 2 if a == 3 else 1 if b == 7 else 3)]
ASC = [(f"let y{t} := {e}; y * 2", g) for t in ("", " : UInt64") for e, g in [("a + b", lambda a, b: (a + b) * 2 & M64), ("a - b", lambda a, b: (a - b) * 2 & M64),
  ("a + b ||| 1", lambda a, b: ((a + b & M64) | 1) * 2 & M64), ("a + b &&& 0", lambda a, b: 0)]]
UN = [("-a", lambda a, b: -a & M64), ("~~~a", lambda a, b: a ^ M64), ("a", lambda a, b: a), ("- -a", lambda a, b: a), ("-a + b", lambda a, b: b - a & M64), ("-(a + b)", lambda a, b: -(a + b) & M64),
  ("~~~a &&& b", lambda a, b: (a ^ M64) & b), ("~~~(a &&& b)", lambda a, b: (a & b) ^ M64), ("-a <<< 3", lambda a, b: -(a << 3) & M64), ("(-a) <<< 3", lambda a, b: -(a << 3) & M64),
  ("~~~a <<< 3", lambda a, b: (a ^ M64) << 3 & M64), ("~~~(a <<< 3)", lambda a, b: (a << 3 & M64) ^ M64), ("a * -b", lambda a, b: -a * b & M64), ("-a >>> 3", lambda a, b: -(a >> 3) & M64), ("(-a) >>> 3", lambda a, b: (-a & M64) >> 3),
  ("UInt64.sub a b", lambda a, b: a - b & M64), ("UInt64.sub b a", lambda a, b: b - a & M64), ("a - b", lambda a, b: a - b & M64), ("UInt64.shiftLeft a 3", lambda a, b: a << 3 & M64), ("UInt64.shiftRight a 3", lambda a, b: a >> 3), ("UInt64.mod a b", lambda a, b: a % b if b else a), ("UInt64.div a b", lambda a, b: a // b if b else 0),
  ("max a b", max), ("max b a", max), ("min a b", min), ("min a 3", lambda a, b: min(a, 3)), ("min a 4", lambda a, b: min(a, 4)), ("if a < b then b else a", max)]
VS = [0, 1, 2, 3, 4, 7, 8, 9, X63 - 1, X63, X63 + 1, M64 - 1, M64]
wrap = lambda b: f"def g (a b : UInt64) : UInt64 := {b}\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n".encode()
# built lists: nano gets the first text, Lean the second (any Lean: nano never sees it); True: the same list, else a mistake that the lemmas on copies and on lists written out must not hide
HL = "def m (x : List UInt8) : List UInt8 := "
LISTS = [("x", "x", True), ("x", "x.dropLast", False), ("x", "x.drop 1", False), ("x", "x.reverse", False), ("x", "x ++ [0]", False), ("x", "[]", False),
  ("[1, 2, 3]", "[1, 2, 3]", True), ("[1, 2, 3]", "[1, 3, 2]", False), ("[1, 2, 3]", "[1, 2]", False), ("[1, 2, 3]", "[1, 2, 3, 0]", False), ("[1, 2, 3]", "[1, 2, 4]", False),
  ("put [] (rd [1, 2] 0)", "put [] (rd [1, 2] 0)", True), ("put [] (rd [1, 2] 0)", "put [] (rd [2, 1] 0)", False),
  ("x ++ [7]", "x ++ [7]", True), ("x ++ [7]", "[7] ++ x", False), ("x ++ [7]", "x.dropLast ++ [7]", False), ("(rd x 0).toUInt8 :: x", "(rd x 0).toUInt8 :: x", True), ("(rd x 0).toUInt8 :: x", "(rd x 1).toUInt8 :: x", False),
  ("if len x == 0 then [] else x", "if len x == 0 then [] else x", True), ("if len x == 0 then [] else x", "if len x == 0 then x else []", False)]
def pairs():
    for fam in ([(f"if {c} then 1 else 2", g) for c, g in CONDS], [(f"if {c} then 1 else 2", g) for c, g in PROP], MATCH, ASC, UN):
        for i, (x, f) in enumerate(fam):
            for j, (y, g) in enumerate(fam):
                yield x, y, all(f(a, b) == g(a, b) for a in VS for b in VS), i == j or max(i, j) < 8 or str(M64) in x + y or str(X63) in x + y

# ---------------------------------------------------------------- run
tool = f"{O}/TermsRun.lean"; le = open(f"{H}/lean_expr.lean").read()
a, b = le.index("def rhsOf"), le.index("/-- S format (EXPR.md)"); assert 0 < a < b and "def unfoldMatchers" in le[a:b]
open(f"{O}/TermsTool.lean", "w").write("import Lean\nimport Nano.Expr.ExprSpec\nopen Lean Meta\ndef preDefs : List Name := []\n" + le[a:b] + open(f"{H}/terms_main.lean").read())
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"], LEAN_PATH=O)
open(tool, "w").write("import TermsTool\nunsafe def main (args : List String) : IO Unit := termsMain args\n")   # compiled once, run by every job
r = subprocess.run(["lake", "env", "lean", "-R", O, "-o", f"{O}/TermsTool.olean", f"{O}/TermsTool.lean"], cwd=PKG, env=env, capture_output=True, text=True)
if r.returncode: raise SystemExit("terms: terms_main.lean does not build (`lake build Nano.Expr.ExprSpec` first?):\n" + (r.stdout + r.stderr)[-2000:])
if SAB:
    r = random.Random(SEED); P = [(s, n, t, sabotage(r, t)) for k, (s, n, t) in enumerate(P) if s not in ("C", "E") and (FULL or k % 3 == 0)]; P = [p for p in P if p[3]]
    # fast: the pairs of the first 8 forms and of the mask forms, and every third of the others
    PR = [(x, y, e) for k, (x, y, e, key) in enumerate(pairs()) if FULL or key or k % 3 == 0]
    SAME = {f"{x}  /  {y}": (x == y, e) for x, y, e in PR}; P += [("pairs", f"{x}  /  {y}", wrap(x), wrap(y)) for x, y, _ in PR]
    for x, y, e in LISTS: SAME[f"{x}  /  {y}"] = (x == y, e); P.append(("pairs", f"{x}  /  {y}", (HL + x + "\n").encode(), (HL + y + "\n").encode()))
else: P = [(s, n, t, None) for s, n, t in P]
for i, (_, _, t, u) in enumerate(P):
    open(f"{O}/src/{i}", "wb").write(t)
    if u: open(f"{O}/src/{i}.lean", "wb").write(u)
rows = {}   # program index -> output lines
def run(job):
    j, ix, mut = job
    open(f"{O}/list{j}", "w").write("".join(f"{O}/src/{i}" + (f"\t{O}/src/{i}.lean" if P[i][3] else "") + "\n" for i in ix))
    with open(f"{O}/out{j}", "w") as o, open(f"{O}/err{j}", "w") as e:
        r = subprocess.run(["lake", "env", "lean", "--tstack=1000000", "--run", tool, PRE, f"{H}/terms_lemmas.lean", f"{O}/list{j}"] + (["mutate"] if mut else []) + ([] if SAB else ["rules=8" if FULL else "rules=1"]), cwd=PKG, env=env, stdout=o, stderr=e)
    if r.returncode: raise SystemExit(f"terms: the tool failed (exit {r.returncode}) on {O}/list{j}: " + (rd(f"{O}/err{j}") + rd(f"{O}/out{j}")).decode()[-600:])
    for l in open(f"{O}/out{j}"):
        k, i, x = l.rstrip("\n").split(" ", 2); rows.setdefault(ix[int(i)], []).append((k, x))
wantmut = lambda s: not SAB and (s in ("examples", "kernels") or FULL and s in ("kernels-natural", "probes", "hand-probes"))
big = [i for i, p in enumerate(P) if p[0] in ("C", "E")]; J = [(f"b{i}", [i], False) for i in big]
for m in (False, True):
    ix = [i for i, p in enumerate(P) if i not in big and wantmut(p[0]) == m]; n = min((1 if m else 3) * JOBS, len(ix) // 4 + 1) if ix else 0
    J += [(f"{int(m)}_{j}", ix[j::n], m) for j in range(n)]
with ThreadPoolExecutor(JOBS) as ex: list(ex.map(run, J))

# ---------------------------------------------------------------- results
num = lambda t: "NUM" if ("UInt64" in t or "Nat" in t) and t != "Nat.casesOn.{1}" else t
def label(d):   # a LABEL, never a match: equal once every UInt64 / Nat constant is renamed NUM
    m = re.search(r"nano (.*)\tlean (.*)$", d)
    return "numeral-typing" if m and [num(x) for x in m[1].split()] == [num(x) for x in m[2].split()] else None
LIM = {"C": 0, "E": 0, "fuzz-feat-mutants": 0, "fuzz-nanogen": NF, "fuzz-feat": NP}
infast = lambda s, n: s not in LIM or int(re.search(r"\d*$", n)[0] or 0) < LIM[s]
C = collections.defaultdict(collections.Counter); fast = collections.defaultdict(collections.Counter); diffs = []; missed = []; unch = set(); byproof = collections.defaultdict(set)
for i, (s, n, t, u) in enumerate(P):
    c = C[s]; c["programs"] += 1; assert i in rows, f"no output for {s}/{n} (see {O}/err*)"
    done = False
    for k, x in rows[i]:
        w = x.split(" ", 2)
        if k == "D" and w[1].startswith("proved"): c["defs"] += 1; c[w[1]] += 1; byproof[i].add(w[0]); continue
        if k == "P":
            done |= w[0] in ("ok", "nano-rejects", "lean-rejects")
            if w[0] == "nano-rejects": c["nano rejects"] += 1
            elif w[0] == "ok": c["compared"] += 1
            elif w[0] == "lean-rejects": c["Lean rejects"] += 1; diffs.append((s, n, "-", "lean-rejects", x, sha(t), "-"))
            else: c["unhandled"] += 1; diffs.append((s, n, "-", "unhandled", x, sha(t), sha(x)))
        elif k == "D":
            c["defs"] += 1
            if w[1] == "equal": c["equal"] += 1; continue
            kind = label(x) or {"type": "different", "value": "different"}.get(w[1], w[1])
            c[kind] += 1; diffs.append((s, n, w[0], kind, x, sha(t), sha(w[2])))
        elif k == "L": c["(kernel limit)"] += 1
        elif k == "U": unch.add(i)
        elif k == "R": c["rule mutations"] += int(w[1]); c["harmless"] += int(w[2])
        elif k == "r": missed.append(f"{s}/{n} {x}")
        elif k == "M": c["mutations"] += int(w[1]); c["caught"] += int(w[2])
        elif k == "m": missed.append(f"{s}/{n} {x}")
    if infast(s, n): fast[s]["compared"] += any(k == "P" and x.startswith("ok") for k, x in rows[i]); fast[s]["equal"] += sum(k == "D" and x.split(" ")[1] == "equal" for k, x in rows[i])
    assert done, f"the tool stopped in {s}/{n} (see {O}/err*)"
cols = ["programs", "nano rejects", "Lean rejects", "compared", "defs", "equal", "(kernel limit)", "proved-let", "proved-rules", "proved-split", "proved-lists", "different", "numeral-typing", "unhandled", "kernel", "mutations", "caught", "rule mutations", "harmless"]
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
if C["refused-on-purpose"]["compared"]: raise SystemExit(f"terms: nano accepts {C['refused-on-purpose']['compared']} programs of numrule/refused.txt: rerun refused.py")
B = [l.split("  #")[0].strip() for l in open(BASE) if not l.startswith("#")]; known = set(B); fail = False
new = [e for e in diffs if line(e) not in known]
if SAB:   # nano's table is of the original text, Lean's of the changed one
    bad = {(s, n) for s, n, *_ in new}; ok, dead, wrong, narrow, cmpd = [], 0, [], [], collections.Counter()
    for i, (s, n, _, _) in enumerate(P):
        if not any(k == "P" and x.startswith("ok") for k, x in rows[i]): continue
        cmpd[s == "pairs"] += 1; rep = (s, n) in bad
        if s == "pairs":
            same, e = SAME[n]
            if (same or not e) and rep == same: wrong.append(n)   # the same text must pass; another meaning must not
            if e and rep: narrow.append(n)
        elif not rep:   # every def the same or proved equal: right only if the kernel had something to prove
            if i in unch or not byproof[i]: ok.append(f"{s}/{n}")
            else: dead += 1
    print(f"self-test: {cmpd[False]} changed programs, {len(ok)} not reported, {dead} proved equal (the change is in an unused let); {cmpd[True]} pairs of forms, "
          f"{len(wrong)} wrong, {len(narrow)} equal but not proved" + "".join("\n  " + x for x in (ok + wrong)[:20]) + "".join("\n  not proved: " + x for x in narrow))
    sys.exit(1 if ok or wrong or cmpd[False] < 100 else 0)
if new:
    fail = True; print(f"NEW DIFFERENCES: {len(new)} (all: {O}/diffs.txt)")
    for s, n, d, k, x, _, _ in new[:12]: print(f"  {s}/{n} def {d}: {k}: {x.split(' ', 2)[-1][:300]}")
fl = {tuple(l.split()[1:3]): list(map(int, l.split()[3:])) for l in B if l.startswith("floor ")}
for s, c in C.items():   # 0.9: a stricter front end may reject a few
    if s == "TOTAL": continue
    m = fl.get((MODE, s))
    if m is None: print(f"note: no floor for {MODE} {s} in the baseline (UPDATE_BASELINE=1)")
    elif c["compared"] < 0.9 * m[0] or c["equal"] < 0.9 * m[1]: fail = True; print(f"TOO FEW in {s}: compared {c['compared']} (floor {m[0]}), equal {c['equal']} (floor {m[1]})")
if missed or C["TOTAL"]["mutations"] == 0: fail = True; print(f"MUTATIONS MISSED OR HIDDEN: {len(missed)}\n  " + "\n  ".join(missed[:12]))
t = C["TOTAL"]; pr = sum(t[k] for k in t if k.startswith("proved"))
print(f"terms ({MODE}): {t['compared']} programs, {t['defs']} defs: {t['equal']} the same term, {pr} equal by proof, {t['defs'] - t['equal'] - pr} different, {t['Lean rejects']} programs Lean rejects "
      f"({len(new)} new); mutations {t['caught']}/{t['mutations']} caught, {t['rule mutations']} on proved defs, {t['harmless']} of them harmless by proof" + (" FAILED" if fail else ""))
sys.exit(1 if fail else 0)
