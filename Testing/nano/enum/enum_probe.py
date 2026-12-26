#!/usr/bin/env python3
"""enum_probe.py [WORKDIR] : the enum PROTOTYPE (Nano/Enum/EnumSpec.lean, Testing/notes/PROTO_ENUM.md) vs REAL Lean.
Every probe text is (1) given to the reference `EnumSpec.emitXsE` (enum_run.lean), (2) elaborated by Lean as written
(Prelude inlined, `#eval m` on fixed inputs), and, when the reference accepts, (3) its LOWERED text (today's nano
language) is elaborated by Lean too.  FAIL (exit 1): GAP (the reference accepts a text Lean rejects), MEANING (Lean's
outputs for the text and for its lowering differ), LOWERED (Lean rejects the lowered text), or a probe marked `ok` that
the reference rejects / marked `rej` that it accepts.  Lean-valid texts the reference rejects are counted as narrow.
Run from the repo root; needs bridge/ built (`lake build Nano.Enum.EnumSpec` there).  UNPROVEN test glue."""
import os, re, subprocess, sys, tempfile
from multiprocessing import Pool
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../.."))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
os.makedirs(W, exist_ok=True)
PRE = "".join(l for l in open(f"{R}/Nano/Main/Prelude.lean").read().split("-/", 1)[1].splitlines(True))
INPS = ["[7, 200, 3, 0, 255]", "[0, 0, 0, 0, 0]", "[150, 99, 201, 100, 1]", "[]"]
C3 = "inductive Color where\n  | red | green | blue\n\n"
CODE = "def code (c : Color) : UInt64 :=\n  match c with\n  | .red => 10\n  | .green => 20\n  | .blue => 30\n\n"
PICK = "def pick (a : UInt64) : Color := if a < 100 then Color.red else if a < 201 then Color.green else Color.blue\n\n"
M = lambda body: f"def m (x : List UInt8) : List UInt8 := {body}\n"
MAIN = M("put (put [] (code (pick (rd x 0)))) (code (pick (rd x 1)))")
B = C3 + CODE + PICK
P = [
 # ---- accepted forms
 ("ok", "basic: decl, match with every constructor, constructor terms", B + MAIN),
 ("ok", "decl on one line", "inductive Color where | red | green | blue\n" + CODE + PICK + MAIN),
 ("ok", "decl: one constructor per line, deriving BEq", "inductive Color where\n  | red\n  | green\n  | blue\n  deriving BEq\n\n" + CODE + PICK + MAIN),
 ("ok", "deriving DecidableEq, Repr", "inductive Color where\n  | red | green | blue\nderiving DecidableEq, Repr\n" + CODE + PICK + MAIN),
 ("ok", "decl with comments inside", "inductive Color where -- colours\n  | red /- r -/ | green\n  | blue\n" + CODE + PICK + MAIN),
 ("ok", "qualified patterns", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | Color.red => 10\n  | Color.green => 20\n  | Color.blue => 30\n\n" + PICK + MAIN),
 ("ok", "arms in another order", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .blue => 30\n  | .red => 10\n  | .green => 20\n\n" + PICK + MAIN),
 ("ok", "wildcard arm", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .green => 20\n  | _ => 7\n\n" + PICK + MAIN),
 ("ok", "arms on one line", C3 + "def code (c : Color) : UInt64 := match c with | .red => 10 | .green => 20 | .blue => 30\n" + PICK + MAIN),
 ("ok", "enum result of a match (enum to enum)", B + "def nxt (c : Color) : Color :=\n  match c with\n  | .red => Color.green\n  | .green => Color.blue\n  | .blue => Color.red\n\n" + M("put (put [] (code (nxt (pick (rd x 0))))) (code (nxt (nxt (pick (rd x 2)))))")),
 ("ok", "let-bound enum value", B + M("let c := pick (rd x 0); let d := Color.blue; put (put [] (code c)) (code d)")),
 ("ok", "enum in a tuple", B + "def two (a : UInt64) : Color × UInt64 := (pick a, a + 1)\n\n" + M("let (c, n) := two (rd x 0); put (put [] (code c)) n")),
 ("ok", "enum as a fuel-loop state", B + "def nxt (c : Color) : Color :=\n  match c with\n  | .red => Color.green\n  | .green => Color.blue\n  | .blue => Color.red\n\ndef it : Nat → Color → Color\n  | 0, c => c\n  | n + 1, c => it n (nxt c)\n\n" + M("put [] (code (it 5 (pick (rd x 0))))")),
 ("ok", "match on a constructor term", B + M("put [] (match Color.green with | .red => 1 | .green => rd x 0 | .blue => 3)")),
 ("rej", "narrow: parenthesised match as an operand (NumSpec: Lean postpones a match)", B + M("put [] ((match pick (rd x 0) with | .red => rd x 1 | .green => rd x 2 | .blue => rd x 3) + rd x 1)")),
 ("ok", "nested enum match in the last arm", B + "def two (c d : Color) : UInt64 :=\n  match c with\n  | .red => 1\n  | .green => 2\n  | .blue => match d with\n    | .red => 3\n    | _ => 4\n\n" + M("put [] (two (pick (rd x 0)) (pick (rd x 2)))")),
 ("ok", "enum match inside the catch-all arm of a literal match", B + "def two (a : UInt64) (d : Color) : UInt64 :=\n  match a with\n  | 7 => 1\n  | _ => match d with\n    | .red => 3\n    | .green => 5\n    | .blue => 4\n\n" + M("put (put [] (two (rd x 0) (pick (rd x 1)))) (two (rd x 1) (pick (rd x 0)))")),
 ("ok", "literal match inside the last arm of an enum match", B + "def two (a : UInt64) (d : Color) : UInt64 :=\n  match d with\n  | .red => 1\n  | .green => 5\n  | .blue => match a with\n    | 3 => 9\n    | _ => 4\n\n" + M("put (put [] (two (rd x 2) (pick (rd x 2)))) (two (rd x 1) (pick (rd x 0)))")),
 ("ok", "one constructor", "inductive Unit1 where | u\n\ndef f (c : Unit1) : UInt64 := match c with | .u => 5\n\n" + M("put [] (f Unit1.u)")),
 ("ok", "two enums, different constructor names", B + "inductive Size where\n  | small | big\n\ndef sz (s : Size) (c : Color) : UInt64 :=\n  match s with\n  | .small => code c\n  | .big => code c + 100\n\n" + M("put (put [] (sz Size.small (pick (rd x 0)))) (sz Size.big (pick (rd x 1)))")),
 ("ok", "two enums sharing a constructor name, qualified patterns", B + "inductive Lamp where\n  | red | off\n\ndef lp (s : Lamp) : UInt64 :=\n  match s with\n  | Lamp.red => 1\n  | Lamp.off => 2\n\n" + M("put (put [] (lp Lamp.red)) (code Color.red + lp Lamp.off)")),
 ("ok", "inside a namespace", "namespace Ab1\n" + B + MAIN + "end Ab1\n"),
 ("ok", "enum constant def", B + "def dflt : Color := Color.green\n\n" + M("put [] (code dflt)")),
 ("ok", "if with enum branches as an argument", B + M("put [] (code (if rd x 0 < 9 then Color.red else Color.blue))")),
 ("ok", "CR LF line ends", (B + MAIN).replace("\n", "\r\n")),
 ("ok", "constructor names that are Lean keywords elsewhere (where, at, below)", "inductive Kw where\n  | where | at | below\n\ndef f (c : Kw) : UInt64 := match c with | .where => 1 | .at => 2 | .below => 3\n\n" + M("put (put [] (f Kw.where)) (f Kw.below)")),
 # ---- Lean rejects: the reference must reject (nominal typing)
 ("rej", "constructor + 1", B + M("put [] (Color.red + 1)")),
 ("rej", "constructor where a UInt64 is expected (call)", B + "def f (a : UInt64) : UInt64 := a\n\n" + M("put [] (f Color.red)")),
 ("rej", "constructor as a prim argument", B + M("put [] Color.red")),
 ("rej", "UInt64 variable where an enum is expected", B + M("put [] (code (rd x 0))")),
 ("rej", "numeral where an enum is expected", B + M("put [] (code 1)")),
 ("rej", "numeral as an enum result", C3 + "def k : Color := 0\n\n" + M("[]")),
 ("rej", "enum as a UInt64 result", C3 + "def k : UInt64 := Color.red\n\n" + M("[]")),
 ("rej", "== on enum values without deriving", B + M("put [] (if pick (rd x 0) == Color.red then 1 else 2)")),
 ("rej", "< on enum values", B + M("put [] (if pick (rd x 0) < Color.red then 1 else 2)")),
 ("rej", "numeral arm in an enum match", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .red => 10\n  | 5 => 20\n  | _ => 30\n\n" + M("[]")),
 ("rej", "numeral first arm on an enum scrutinee", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | 0 => 10\n  | _ => 30\n\n" + M("[]")),
 ("rej", "constructor arm on a UInt64 scrutinee", C3 + "def code (c : UInt64) : UInt64 :=\n  match c with\n  | .red => 10\n  | _ => 30\n\n" + M("[]")),
 ("rej", "qualified constructor arm after a numeral arm", C3 + "def code (c : UInt64) : UInt64 :=\n  match c with\n  | 0 => 10\n  | Color.red => 30\n\n" + M("[]")),
 ("rej", "missing constructor", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .red => 10\n  | .green => 20\n\n" + M("[]")),
 ("rej", "constructor twice", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .red => 10\n  | .red => 20\n  | .green => 1\n  | .blue => 2\n\n" + M("[]")),
 ("rej", "wildcard after every constructor", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .red => 10\n  | .green => 20\n  | .blue => 30\n  | _ => 1\n\n" + M("[]")),
 ("rej", "arm after the wildcard", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .red => 10\n  | _ => 1\n  | .green => 20\n\n" + M("[]")),
 ("rej", "unknown constructor (term)", B + M("put [] (code Color.pink)")),
 ("rej", "unknown constructor (pattern)", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .pink => 10\n  | _ => 1\n\n" + M("[]")),
 ("rej", "constructor of another enum (pattern)", B + "inductive Size where\n  | small | big\n\ndef sz (c : Color) : UInt64 :=\n  match c with\n  | .small => 1\n  | .big => 2\n\n" + M("[]")),
 ("rej", "value of another enum (argument)", B + "inductive Size where\n  | small | big\n\n" + M("put [] (code Size.small)")),
 ("rej", "two enums of the same shape are different types", C3 + "inductive Tint where\n  | red | green | blue\n\ndef f (c : Color) : Tint := c\n\n" + M("[]")),
 ("rej", "if branches of different enums", B + "inductive Size where\n  | small | big\n\n" + M("put [] (code (if rd x 0 < 1 then Color.red else Size.small))")),
 ("rej", "narrow: .c as a let value (Lean postpones it)", B + M("let c := .red; put [] (code c)")),
 ("rej", "enum declared twice", C3 + C3 + M("[]")),
 ("rej", "def with the enum's name before it", "def Color : UInt64 := 1\n\n" + C3 + M("[]")),
 ("rej", "def with the enum's name after it", C3 + "def Color : UInt64 := 1\n\n" + M("[]")),
 ("rej", "constructor twice in the declaration", "inductive Color where\n  | red | red\n\n" + M("[]")),
 ("rej", "inductive inside parentheses", M("put [] (1 +\ninductive Color where | red\n 2)")),
 ("rej", "use before the declaration", "def k : Color := Color.red\n\n" + C3 + M("[]")),
 ("rej", "Color . red", B + M("put [] (code (Color . red))")),
 ("rej", "Color .red", B + M("put [] (code (Color .red))")),
 ("rej", "Color. red", B + M("put [] (code (Color. red))")),
 ("rej", "Color.red.x", B + M("put [] (code Color.red.x)")),
 ("rej", "shift by a constructor", B + M("put [] (rd x 0 <<< Color.green)")),
 ("rej", "constructor as fuel", B + "def it : Nat → UInt64 → UInt64\n  | 0, c => c\n  | n + 1, c => it n (c + 1)\n\n" + M("put [] (it Color.blue 1)")),
 ("rej", "bsize of an enum value", B + M("put [] (bsize Color.red)")),
 ("rej", "enum in a tuple component of another type", B + "def two (a : UInt64) : Color × UInt64 := (a, pick a)\n\n" + M("[]")),
 ("rej", "deriving of an unknown class", "inductive Color where\n  | red\n  deriving Foo\n\n" + M("[]")),
 ("rej", "constructor named rec", "inductive Color where\n  | red | rec\n\n" + M("[]")),
 ("rej", "enum named Option", "inductive Option where\n  | a | b\n\n" + M("[]")),
 ("rej", "enum named Std (a namespace of Init)", "inductive Std where\n  | a | b\n\n" + M("[]")),
 ("rej", "enum named Type", "inductive Type where\n  | a | b\n\n" + M("[]")),
 ("rej", "enum named Buf", "inductive Buf where\n  | a | b\n\n" + M("[]")),
 ("ok", "match on a call as an argument", B + "def idc (a : UInt64) : UInt64 := a\n\n" + M("put [] (idc (match pick (rd x 0) with | .red => rd x 1 | .green => rd x 2 | .blue => rd x 3))")),
 ("rej", "enum value as a tuple-let source of a word", B + M("let (a, b) := Color.red; put [] a")),
 ("rej", "constructor applied to an argument", B + M("put [] (code (Color.red 1))")),
 ("rej", "or-pattern", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .red | .green => 10\n  | .blue => 30\n\n" + M("[]")),
 ("rej", "constructor pattern in a fuel def", C3 + "def it : Nat → Color → UInt64\n  | 0, .red => 1\n  | n + 1, c => it n c\n\n" + M("[]")),
 ("rej", "enum state compared with ==", B + "def it : Nat → Color → UInt64\n  | 0, c => 1\n  | n + 1, c => if c == c then 1 else it n c\n\n" + M("[]")),
 ("rej", "enum where Buf is expected", B + M("put [] (bget Color.red 0)")),
 ("rej", "Buf where an enum is expected", B + M("put [] (code bnew)")),
 ("rej", "List UInt8 value where an enum is expected", B + M("put [] (code [])")),
 ("rej", "constructor as a fuel-def arm binder", B + "def it : Nat → Color → UInt64\n  | 0, Color.red => 1\n  | n + 1, c => it n c\n\n" + M("[]")),
 ("rej", "constructor as a let binder", B + M("let Color.red := 1; put [] 1")),
 ("rej", "constructor in a tuple-let binder", B + M("let (Color.red, b) := (1, 2); put [] b")),
 ("rej", "constructor as a parameter name", C3 + "def f (Color.red : UInt64) : UInt64 := 1\n\n" + M("[]")),
 ("rej", "constructor as a def name", C3 + "def Color.red : UInt64 := 1\n\n" + M("[]")),
 ("rej", "enum name as a let binder", B + M("let Color := 1; put [] 1")),
 ("rej", "enum named like a fragment type", "inductive Bool where\n  | a | b\n\n" + M("[]")),
 ("rej", "narrow: declaration without constructors at the end of the text", M("[]") + "inductive Color where"),
 ("rej", "junk after the declaration", "inductive Color where\n  | red\n  5\n" + M("[]")),
 # ---- Lean accepts, the reference is narrower (must reject)
 ("rej", "narrow: == with deriving BEq", "inductive Color where\n  | red | green | blue\n  deriving BEq\n\n" + PICK + M("put [] (if pick (rd x 0) == Color.red then 1 else 2)")),
 ("rej", "narrow: .c as an argument", B + M("put [] (code .red)")),
 ("rej", "narrow: variable pattern in an enum match", C3 + "def code (c : Color) : UInt64 :=\n  match c with\n  | .red => 10\n  | d => 20\n\n" + M("put [] (code Color.red)")),
 ("rej", "narrow: no `where`", "inductive Color\n  | red | green | blue\n\n" + CODE + PICK + MAIN),
 ("rej", "narrow: constructor with a field", "inductive Sh where\n  | dot | sq (a : UInt64)\n\n" + M("[]")),
 ("rej", "narrow: constructor name with a capital", "inductive Color where\n  | Red | Green\n\n" + M("[]")),
 ("rej", "narrow: .c shared by two enums", B + "inductive Lamp where\n  | red | off\n\ndef lp (s : Lamp) : UInt64 :=\n  match s with\n  | .red => 1\n  | .off => 2\n\n" + M("put [] (lp Lamp.red)")),
 ("rej", "narrow: doc comment before inductive", "/-- colours -/\n" + B + MAIN),
 # ---- layout (Lean's offside rule must still be modelled around a declaration)
 ("rej", "layout: argument on the def's column after a declaration", C3 + CODE + PICK + "def m (x : List UInt8) : List UInt8 := put []\n(code (pick (rd x 0)))\n"),
 ("ok", "layout: declaration between defs, body of the def before it ends", "def one : UInt64 := 1\ninductive Color where\n| red | green | blue\n" + CODE + PICK + MAIN),
]

def lean(fn):
    p = subprocess.run(["lean", fn], capture_output=True, text=True, timeout=600)
    return p.stdout + p.stderr

def lean_eval(args):
    fn, text = args
    ns = re.search(r"^namespace (\w+)", text, re.M)
    mn = (ns.group(1) + "." if ns else "") + "m"
    open(fn, "w").write(PRE + "\n" + text + "\n" + "".join(f"#eval {mn} {i}\n" for i in INPS))
    out = lean(fn)
    if "error" in out: return None, out
    vals = [l for l in out.split("\n") if l.startswith("[")]
    assert len(vals) == len(INPS), out
    return vals, out

if __name__ == "__main__":
    os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"]
    for i, (_, _, t) in enumerate(P): open(f"{W}/p{i}.txt", "wb").write(t.encode())
    r = subprocess.run(["lake", "env", "lean", "--run", "../Testing/nano/enum/enum_run.lean", W, str(len(P))], cwd=f"{R}/bridge", capture_output=True, text=True)
    lines = r.stdout.strip().split("\n")
    # the spec's root-name list against this Lean
    spec = set(subprocess.run(["lake", "env", "lean", "--run", "../Testing/nano/enum/enum_run.lean", "roots"], cwd=f"{R}/bridge", capture_output=True, text=True).stdout.split())
    real = set(lean(f"{R}/Testing/nano/enum/roots.lean").split()) | {"Type", "Sort", "Prop", "StateRefT", "Buf"}
    if spec != real: print("FAIL enum_probe: EnumSpec.leanRoots differs from Lean's root names:", sorted(spec ^ real)); sys.exit(1)
    assert len(lines) == len(P), r.stdout + r.stderr
    acc = [l.split()[1] == "ACCEPT" for l in lines]
    jobs = [(f"{W}/o{i}.lean", t) for i, (_, _, t) in enumerate(P)] + [(f"{W}/l{i}.lean", open(f"{W}/low{i}.txt").read()) for i in range(len(P)) if acc[i]]
    with Pool(4) as pool: res = pool.map(lean_eval, jobs)
    orig = res[:len(P)]; low = dict(zip([i for i in range(len(P)) if acc[i]], res[len(P):]))
    fails, narrow, both = [], 0, 0
    for i, (exp, name, _) in enumerate(P):
        lo = orig[i][0]
        if acc[i]:
            if lo is None: fails.append(f"GAP      {i} {name}: reference accepts, Lean rejects\n{orig[i][1][:400]}")
            elif low[i][0] is None: fails.append(f"LOWERED  {i} {name}: Lean rejects the lowered text\n{low[i][1][:400]}")
            elif low[i][0] != lo: fails.append(f"MEANING  {i} {name}: {lo!r} vs lowered {low[i][0]!r}")
            if exp != "ok": fails.append(f"EXPECT   {i} {name}: marked rej, reference accepts")
        else:
            if lo is None: both += 1
            else: narrow += 1
            if exp == "ok": fails.append(f"EXPECT   {i} {name}: marked ok, reference rejects ({lines[i]}); Lean {'accepts' if lo is not None else 'rejects'}")
            if name.startswith("narrow") and lo is None: fails.append(f"NOTE     {i} {name}: marked narrow but Lean rejects it")
            if exp == "rej" and not name.startswith("narrow") and not name.startswith("layout") and lo is not None: fails.append(f"NOTE     {i} {name}: Lean accepts it (narrow, not a Lean reject)")
    print(f"{len(P)} probes: {sum(acc)} accepted (Lean agrees on text and lowering unless listed), {both} rejected by both, {narrow} narrow")
    for f in fails: print(f)
    hard = [f for f in fails if not f.startswith("NOTE")]
    print("PASS enum_probe" if not hard else f"FAIL enum_probe ({len(hard)})")
    sys.exit(1 if hard else 0)
