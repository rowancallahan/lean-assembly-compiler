"""terms_struct.py: the part of terms.py for programs with a `structure`, an `inductive`, `Option`, `Bool` or `UInt8`.  UNPROVEN glue around a proof.
nano's term has pairs and numbers where Lean's has the type, so the defs cannot be compared one by one.  The proof tool (Testing/trialexport/oracle.py) shows for the whole program, with a proof
that Lean's kernel accepts, that nano's term computes Lean's `m` (`proved`).  Every other answer on a program that both accept is a failure.
The programs: those that terms.py leaves out, the pairs of structpairs.txt, and random ones of structnative/fuzz.py.  PLANTED: nano gets the first text, Lean the second, another
program: never `proved`.  Needs `lake build Oracle` in Testing/trialexport."""
import collections, os, sys
H = os.path.dirname(os.path.abspath(__file__)); T = os.path.abspath(f"{H}/../../trialexport"); N = 60
S2 = "structure P where\n  x : UInt64\n  y : UInt64\n"; M = "def m (x : List UInt8) : List UInt8 := "
PLANTED = {   # name: (text, a word of it, what Lean gets instead)
  "other field": (S2 + M + "let p : P := { x := rd x 0, y := rd x 1 }; put [] p.x\n", "put [] p.x", "put [] p.y"),
  "fields exchanged": (S2 + "def f (a b : UInt64) : P := ⟨a, b⟩\n" + M + "let p := f (rd x 0) 7; put (put [] p.x) p.y\n", "⟨a, b⟩", "⟨b, a⟩"),
  "update of the other field": (S2 + "def f (p : P) : P := { p with x := p.y + 1 }\n" + M + "let p := f ⟨rd x 0, rd x 1⟩; put (put [] p.x) p.y\n", "with x :=", "with y :="),
  "declaration order": (S2 + "def f (a b : UInt64) : P := ⟨a, b⟩\n" + M + "let p := f (rd x 0) 7; put [] p.x\n", "  x : UInt64\n  y : UInt64\n", "  y : UInt64\n  x : UInt64\n"),
  "other constructor": ("inductive C where\n  | r\n  | g\n  | b\ndef f (a : UInt64) : C := if a < 3 then .r else .g\ndef k (c : C) : UInt64 := match c with | .r => 1 | .g => 2 | .b => 3\n" + M + "put [] (k (f (rd x 0)))\n", "else .g", "else .b"),
  "none for some": ("def f (a : UInt64) : Option UInt64 := if a < 3 then none else some a\n" + M + "match f (rd x 0) with | some v => put [] v | none => put [] 9\n", "a < 3 then none", "a < 2 then none"),
  "loop over a structure": (S2 + "def l : Nat → P → P\n  | 0, p => p\n  | n + 1, p => l n ⟨p.y, p.x + 1⟩\n" + M + "let p := l 5 ⟨rd x 0, rd x 1⟩; put [] p.x\n", "p.x + 1⟩", "p.x + 2⟩")}
def run(programs, W, jobs, planted=False):
    os.makedirs(W, exist_ok=True); sys.path[:0] = [T, f"{H}/../structnative"]; os.environ.setdefault("OUT", W + "/out")
    if not os.path.exists(f"{T}/.lake/build/lib/lean/Oracle.olean"): sys.exit("terms: the proof tool is not built: lake build Oracle in Testing/trialexport")
    import oracle, fuzz, re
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
    sets = [("left out", [(f"{s}/{n}", t, t) for s, n, t in programs]), ("structpairs.txt", [(n, t, t) for n, t in F]), ("random", [(f"f{i}", t, t) for i in range(N) for t in [fuzz.small(9000 + i) if i % 2 else fuzz.prog(9000 + i)]])]
    fail = []
    for name, L in sets:
        R = ask(L); c = collections.Counter(r["verdict"] for r in R); print(f"structures, {name}: {len(L)} programs, {dict(c)}")
        fail += [(name, r["id"], r["verdict"], r["detail"][:300]) for r in R if r["verdict"] not in ("proved", "nano_rejects", "lean_rejects")]
        if c["proved"] * 5 < len(L): fail.append((name, "too few proved", dict(c)))
    if fail: print(*fail, sep="\n  "); sys.exit("terms: a program with structures that nano accepts is not proved")
