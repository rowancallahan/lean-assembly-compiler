"""terms_struct.py: the part of terms.py for programs with a `structure`, an `inductive`, `Option`, `Bool` or `UInt8`.  UNPROVEN glue around a proof.
nano's term has pairs and numbers where Lean's has the type, so the defs cannot be compared one by one.  The proof tool (Testing/trialexport/oracle.py) shows for the whole program, with a proof
that Lean's kernel accepts, that nano's term computes Lean's `m` (`proved`).  Every other answer on a program that both accept is a failure.
The programs: those that terms.py leaves out, the pairs of structpairs.txt, one or two by hand for each kind of type (HAND), and random ones of structnative/fuzz.py and nat4/fuzz4.py.
KINDS: every kind must have LEAST proved programs, and its number is printed.  PLANTED: nano gets the first text, Lean the second, another
program: never `proved`.  Needs `lake build Oracle` in Testing/trialexport."""
import collections, json, os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); T = os.path.abspath(f"{H}/../../trialexport"); N = 60
S2 = "structure P where\n  x : UInt64\n  y : UInt64\n"; M = "def m (x : List UInt8) : List UInt8 := "
PLANTED = {   # name: (text, a word of it, what Lean gets instead)
  "Nat, a - b": ("def g (a b : Nat) : Nat := (a - b) * 3 + a % 4 + b / 2\ndef m (x : List UInt8) : List UInt8 := put [] (if g (len' x) 2 < 9 then rd x 0 else 7)\n", "a - b", "b - a"),
  "Nat, in a loop": ("def l : Nat → Nat → Nat → Nat\n  | 0, _, s => s\n  | n + 1, i, s => l n (i + 1) (s + i * 2)\ndef m (x : List UInt8) : List UInt8 := put [] (if l (len' x) 1 0 == 2 then 1 else 2)\n", "i * 2", "i * 2 + 1"),
  "other field": (S2 + M + "let p : P := { x := rd x 0, y := rd x 1 }; put [] p.x\n", "put [] p.x", "put [] p.y"),
  "fields exchanged": (S2 + "def f (a b : UInt64) : P := ⟨a, b⟩\n" + M + "let p := f (rd x 0) 7; put (put [] p.x) p.y\n", "⟨a, b⟩", "⟨b, a⟩"),
  "update of the other field": (S2 + "def f (p : P) : P := { p with x := p.y + 1 }\n" + M + "let p := f ⟨rd x 0, rd x 1⟩; put (put [] p.x) p.y\n", "with x :=", "with y :="),
  "declaration order": (S2 + "def f (a b : UInt64) : P := ⟨a, b⟩\n" + M + "let p := f (rd x 0) 7; put [] p.x\n", "  x : UInt64\n  y : UInt64\n", "  y : UInt64\n  x : UInt64\n"),
  "other constructor": ("inductive C where\n  | r\n  | g\n  | b\ndef f (a : UInt64) : C := if a < 3 then .r else .g\ndef k (c : C) : UInt64 := match c with | .r => 1 | .g => 2 | .b => 3\n" + M + "put [] (k (f (rd x 0)))\n", "else .g", "else .b"),
  "none for some": ("def f (a : UInt64) : Option UInt64 := if a < 3 then none else some a\n" + M + "match f (rd x 0) with | some v => put [] v | none => put [] 9\n", "a < 3 then none", "a < 2 then none"),
  "loop over a structure": (S2 + "def l : Nat → P → P\n  | 0, p => p\n  | n + 1, p => l n ⟨p.y, p.x + 1⟩\n" + M + "let p := l 5 ⟨rd x 0, rd x 1⟩; put [] p.x\n", "p.x + 1⟩", "p.x + 2⟩")}
HAND = {
  "sum": "inductive S where\n  | no\n  | one (a : UInt64)\n  | two (a b : UInt64)\ndef f (a : UInt64) : S := if a < 3 then .no else if a < 9 then .one a else .two a 5\ndef g (s : S) : UInt64 := match s with | .no => 1 | .one a => a + 1 | .two a b => a * b\n" + M + "put [] (g (f (rd x 0)))\n",
  "option in a structure": "structure Q where\n  r : Option UInt64\n  s : UInt64\ndef l : Nat → UInt64 → Q\n  | 0, s => ⟨none, s⟩\n  | n + 1, s => if s > 100 then ⟨some (s + 7), s⟩ else l n (s * 3 + 1)\n" + M + "let q := l 9 (rd x 0); match q.r with | some v => put [] v | none => put [] q.s\n",
  "nat field": "structure N where\n  k : Nat\n  s : UInt64\ndef l : Nat → Nat → UInt64 → N\n  | 0, k, s => ⟨k, s⟩\n  | n + 1, k, s => l n (k + 2) (s * 3)\n" + M + "let q := l 9 (len' x) (rd x 0); let k : Nat := q.k; if k % 2 == 1 then put [] q.s else put [] 4\n",
  "buf field": "structure B where\n  b : Buf\n  s : UInt64\ndef f (a : UInt64) : B := ⟨bpush bnew a, a + 1⟩\n" + M + "let q := f (rd x 0); put (put [] q.s) (bget q.b 0)\n",
  "bool": "def f (a : UInt64) : Bool := if a < 3 then true else false\n" + M + "if f (rd x 0) then put [] 1 else put [] 2\n"}
KINDS = {"structure": r"(?m)^structure ", "structure with a Nat field": r"(?m)^structure (?s:(?:(?!\ndef ).)*): Nat", "structure with a list (Buf) field": r"(?m)^structure (?s:(?:(?!\ndef ).)*): Buf",
  "enum": r"(?m)^inductive (?!(?s:(?:(?!\ndef ).)*)\| \w+ \()", "type with fields in several constructors": r"(?m)^inductive (?s:(?:(?!\ndef ).)*)\| \w+ \(", "Option": r"\bOption\b", "Option in a structure": r"(?m)^structure (?s:(?:(?!\ndef ).)*): Option",
  "Bool": r"\bBool\b", "+ - * / % on Nat": None}   # the last: the programs of fuzz4.py
# accepted by nano, but the proof tool has no rule for it, so nothing is proved: it must be refused, and is printed.  When the tool has the rule, this fails: move the entry to HAND
GAP = {"UInt8 (calculating with it)": "def f (a : UInt8) : UInt8 := a + 200\n" + M + "if f (rd x 0).toUInt8 < 9 then put [] 1 else put [] 2\n"}
# variations for the two kinds that the other sets hardly have: what a round does to the `Nat` field, and when a search stops
for i, (e, c) in enumerate([("k + 2", "k % 2 == 1"), ("k * 3", "k > 20"), ("k - 1", "k == 0"), ("k / 2 + 1", "k < 3"), ("(k + 7) % 5", "k == 2"), ("n + k", "k != 9"), ("if k > 4 then 0 else k + 1", "k <= 3"), ("2 - k", "k == 2"), ("k * k % 11", "k >= 4"), ("k + len' [1, 2]", "k == 18")]):
    HAND[f"nat field {i}"] = f"structure N where\n  k : Nat\n  s : UInt64\ndef l : Nat → Nat → UInt64 → N\n  | 0, k, s => ⟨k, s⟩\n  | n + 1, k, s => let j : Nat := {e.replace("len' [1, 2]", '2')}; l n j (s * 3 + 1)\n" + M + f"let q := l 9 (len' x) (rd x 0); let k : Nat := q.k; if {c} then put [] q.s else put [] 4\n"
for i, (c, e) in enumerate([("s > 100", "s + 7"), ("s == 40", "s"), ("s % 7 == 0", "s / 7"), ("s < 50", "50 - s"), ("s &&& 64 != 0", "s ^^^ 64"), ("s >>> 5 == 3", "s <<< 1"), ("s != 13", "13"), ("s * s > 9000", "s * s"), ("s ||| 1 == 255", "1"), ("s % 2 == 1", "s * 3 + 1")]):
    HAND[f"option in a structure {i}"] = f"structure Q where\n  r : Option UInt64\n  s : UInt64\ndef l : Nat → UInt64 → Q\n  | 0, s => ⟨none, s⟩\n  | n + 1, s => if {c} then ⟨some ({e}), s⟩ else l n (s * 3 + 1)\n" + M + "let q := l 9 (rd x 0); match q.r with | some v => put [] v | none => put [] q.s\n"
LEAST = 10   # proved programs per kind
def others():
    """programs of the sets that are wide (their own steps run all of them): until each kind has 15 to try"""
    L = []
    for d, c in (("enumnative", "import cases; L = list(cases.ACC.values())"), ("optionnative", "import grid, attack, natural; L = [t[1:] for t in attack.T if t[0] == '+'] + [t[2] for t in natural.T if t[1] == 1]"), ("structnative", "import bufcases; L = [c[1] for c in bufcases.C if c[0].startswith('u_')]")):
        L += json.loads(subprocess.run([sys.executable, "-c", "import json, sys; sys.path.insert(0, '.'); " + c + "; print(json.dumps(L))"], cwd=f"{H}/../{d}", capture_output=True, text=True, check=True).stdout.splitlines()[-1])   # each folder has its own `grid`, `cases`
    o, n = [], collections.Counter()
    for t in L:
        k = [k for k, e in KINDS.items() if e and re.search(e, t)]
        if any(n[x] < 15 for x in k): o.append(t); n.update(k)
    return o
def run(programs, W, jobs, planted=False):
    os.makedirs(W, exist_ok=True); sys.path[:0] = [T, f"{H}/../structnative"]; os.environ.setdefault("OUT", W + "/out")
    if not os.path.exists(f"{T}/.lake/build/lib/lean/Oracle.olean"): sys.exit("terms: the proof tool is not built: lake build Oracle in Testing/trialexport")
    import oracle, fuzz, random, re; sys.path.insert(0, f"{H}/../nat4"); import fuzz4
    def ask(L):   # [(name, nano's text, Lean's text)]
        I = []
        for i, (n, a, b) in enumerate(L):
            for x, t in (("nano", a), ("lean", b)): open(f"{W}/{i}.{x}", "wb").write(t if isinstance(t, bytes) else t.encode())
            I.append((n, f"{W}/{i}.lean", f"{W}/{i}.nano"))
        return oracle.check(I, jobs=min(jobs, 4))
    if planted:
        L = []
        for n, (t, a, b) in PLANTED.items(): assert t.count(a) == 1, (n, a); L.append((n, t, t.replace(a, b))); L.append((n + ", unchanged", t, t))
        R = ask(L); bad = [(r["id"], r["verdict"], r["detail"][:200]) for r in R if (r["verdict"] != "proved") if r["id"].endswith("unchanged")] + [(r["id"], r["verdict"]) for r in R if r["verdict"] not in ("different", "refused") and not r["id"].endswith("unchanged")]
        c = collections.Counter(r["verdict"] for r in R if not r["id"].endswith("unchanged")); print(f"structures, self-test: {len(PLANTED)} programs proved, and with another meaning on Lean's side {dict(c)}; {len(bad)} wrong", *bad, sep="\n  ")
        if bad or c["different"] * 2 < len(PLANTED): sys.exit("terms: the proof for programs with structures does not notice a planted mistake, or proves no program")
        return
    F = [(p.split("\n", 1)[0], p.split("\n", 1)[1].split("\n-- nano:\n")[0] + "\n") for p in re.split(r"(?m)^## ", open(f"{T}/structpairs.txt").read())[1:]]
    sets = [("left out", [(f"{s}/{n}", t, t) for s, n, t in programs]), ("structpairs.txt", [(n, t, t) for n, t in F]), ("by hand", [(n, t, t) for n, t in HAND.items()]), ("of the wide sets", [(f"o{i}", t, t) for i, t in enumerate(others())]), ("Nat, random", [(f"n{i}", t, t) for i in range(N) for t in [fuzz4.G(random.Random(f"terms{i}"), False).prog()[1]]]), ("random", [(f"f{i}", t, t) for i in range(N) for t in [fuzz.small(9000 + i) if i % 2 else fuzz.prog(9000 + i)]])]
    fail = []; kinds = collections.Counter({k: 0 for k in KINDS})
    for name, L in sets:
        R = ask(L); c = collections.Counter(r["verdict"] for r in R); print(f"structures, {name}: {len(L)} programs, {dict(c)}")
        fail += [(name, r["id"], r["verdict"], r["detail"][:300]) for r in R if r["verdict"] not in ("proved", "nano_rejects", "lean_rejects")]
        for (_, t, _), r in zip(L, R):
            t = t.decode() if isinstance(t, bytes) else t
            if r["verdict"] == "proved": kinds.update(k for k, e in KINDS.items() if (name == "Nat, random" if e is None else re.search(e, t)))
        if c["proved"] * 5 < len(L): fail.append((name, "too few proved", dict(c)))
    for (k, t), q in zip(GAP.items(), ask([(f"gap{i}", t, t) for i, t in enumerate(GAP.values())])):
        print(f"structures, NOT COVERED, {k}: accepted by nano, {q['verdict']} by the proof tool")
        if q["verdict"] != "refused": fail.append(("a gap that is none any more, or a wrong program", k, q["verdict"], q["detail"][:300]))
    print("structures, proved programs per kind:", ", ".join(f"{k} {v}" for k, v in kinds.items())); fail += [(f"fewer than {LEAST} proved programs of the kind", k) for k, v in kinds.items() if v < LEAST]
    if fail: print(*fail, sep="\n  "); sys.exit("terms: a program with structures that nano accepts is not proved")
