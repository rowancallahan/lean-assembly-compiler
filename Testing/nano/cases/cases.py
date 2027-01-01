#!/usr/bin/env python3
"""cases.py CHECK PART [EVERY] : the trial rules for `match` and equations on types with constructors (Testing/notes/CASES.md) against Lean: verdict and values.
CHECK: numrule/check.lean built over the trial rules (build.sh).  0 wrong: what the rules accept Lean accepts, and `f` has Lean's value on EVERY combination of the values below.
A gap is a program that Lean takes and the rules refuse; they are counted by their kind.
tables   ALL tables of 1 to 3 rows with two scrutinees `C` (red, green) and `A` (z, n x), of 1 to 4 rows with one `A`; each as a `match` and as equations; every program once more with a last row `_`
deep     random tables: 1 to 3 scrutinees of 6 types, patterns up to 3 deep, `|` between patterns, numbers; two thirds have a mistake: a row too many, one missing, a name twice, a constructor of another type, too many or too few arguments
fields   as deep, always with a type that has two fields of the SAME type (planted.py: without it nobody notices fields in the wrong order)
names    every name of a pattern replaced by every name of the program, by constructors without a dot, types, nano's words
muts     every token of 8 programs replaced by, or followed by, every other token of the list
nest     a table inside a table: in an arm, with and without `( )`, in a `let` value, in a condition, in a scrutinee, in a call
fixed    a few programs by hand, all of them run, for what the parts above do not make
pairs    the new forms with every older feature and with each other, in the 8 ways of adv/pairs.py"""
import collections, itertools, json, os, random, re, subprocess, sys
from multiprocessing import Pool
A = os.environ.get("ADV") or os.path.dirname(os.path.abspath(__file__)) + "/../adv"; sys.path.insert(0, A); os.chdir(A)
from judge import W, alone, batch, INS
CHECK = ""
DECL = """inductive C where
  | red | green
inductive A where
  | z
  | n (x : UInt64)
inductive B where
  | l (a : A)
  | q (a : A) (k : UInt64)
  | w (c : C)
structure S where
  u : UInt64
  a : A
"""
VAL = {"C": [".red", ".green"], "A": [".z", "(.n 0)", "(.n 1)", "(.n 7)"], "B": ["(.l .z)", "(.l (.n 1))", "(.l (.n 7))", "(.q .z 0)", "(.q (.n 0) 1)", "(.q (.n 7) 7)", "(.w .red)", "(.w .green)"], "S": ["⟨0, .z⟩", "⟨1, .n 1⟩", "⟨7, .n 7⟩"], "UInt64": ["0", "1", "7"], "Option UInt64": ["none", "(some 0)", "(some 7)"], "Bool": ["true", "false"], "Option A": ["none", "(some .z)", "(some (.n 1))", "(some (.n 7))"]}
def main_(ty):
    e = "[]"
    for v in itertools.product(*[VAL[t] for t in ty]): e = f"put ({e}) (f {' '.join(v)})" if e != "[]" else f"put [] (f {' '.join(v)})"
    # helper defs keep a line short; one def per 8 calls
    c = [f"(f {' '.join(v)})" for v in itertools.product(*[VAL[t] for t in ty])]; o = ""; l = "[]"
    for k in range(0, len(c), 8):
        x = "o"
        for y in c[k:k + 8]: x = f"(put {x} {y})"
        o += f"def h{k // 8} (o : Bytes) : Bytes := {x[1:-1]}\n"; l = f"(h{k // 8} {l})"
    return o + f"def m (i : List UInt8) : List UInt8 := {l[1:-1]}\n"
def head(ty, eq, names="abc"): return f"def f : {' → '.join(ty)} → UInt64\n" if eq else "def f " + " ".join(f"({x} : {t})" for x, t in zip(names, ty)) + f" : UInt64 := match {', '.join(names[:len(ty)])} with\n"
def prog(ty, rows, eq, pre="", post=""): return pre + DECL + head(ty, eq) + "".join(f"  | {p} => {e}\n" for p, e in rows) + main_(ty) + post
def body(p, k): v = sorted(set(re.findall(r"(?<![.\w])[a-y]\d?\b", p))); return " + ".join([str(10 * k)] + [f"{x} * {j + 2}" for j, x in enumerate(v)]) if v else str(10 * k)
def tables():
    PA = ["_", ".z", ".n _", ".n x", ".n 0", ".n 1"]; PC = ["_", ".red", ".green"]; P = {}
    def add(ty, R):
        for w in (0, 1):
            R2 = list(R) + (["_, _" if len(ty) == 2 else "_"] if w else [])
            for eq in (0, 1): P.setdefault(prog(ty, [(p, body(p, k + 1)) for k, p in enumerate(R2)], eq), (R2, eq))
    for n in (1, 2, 3, 4):
        for R in itertools.product(PA, repeat=n): add(["A"], R)
    Q = [f"{c}, {a}" for c in PC for a in PA]
    for n in (1, 2, 3):
        for R in itertools.product(Q, repeat=n): add(["C", "A"], R)
    return P
class G:
    def __init__(s, r, bad): s.r, s.bad, s.k = r, bad, 0
    def nm(s): s.k += 1; return s.r.choice("xyuvw") + str(s.k)
    def p(s, t, d, a=False):
        r = s.r; x = r.random()
        if s.bad and x < .02: t = r.choice(list(VAL))
        if d == 0 or x < .3: return s.nm() if r.random() < .5 and t in ("UInt64",) else "_"
        par = lambda e: f"({e})" if a else e
        if t == "UInt64": return r.choice(["0", "1", "7", "2"])
        if t == "C": return r.choice([".red", ".green", "C.red"])
        if t == "Bool": return r.choice(["true", "false"])
        extra = r.random() < .03 and s.bad
        if t == "A": return r.choice([".z", par(".n " + s.p("UInt64", d - 1, True) + (" _" if extra else ""))])
        if t == "B": return par(r.choice([".l " + s.p("A", d - 1, True), ".q " + s.p("A", d - 1, True) + (" " + s.p("UInt64", d - 1, True) if not extra else ""), "B.w " + s.p("C", d - 1, True)]))
        if t == "E": return r.choice([par(".p " + s.p("UInt64", d - 1, True) + " " + s.p("UInt64", d - 1, True) + (" _" if extra else "")), ".o", par("E.r " + " ".join(s.p("UInt64", d - 1, True) for _ in range(3 - extra)))])
        if t == "T": return f"⟨{s.p('UInt64', d - 1)}, {s.p('UInt64', d - 1)}⟩"
        if t == "S": return f"⟨{s.p('UInt64', d - 1)}, {s.p('A', d - 1)}⟩"
        return r.choice(["none", par("some " + s.p(t[7:], d - 1, True))])
def table(r, bad, first=None):
    """rows that Lean may take: a random table, then rows that are never reached are dropped and missing ones added by a last `_` (unless bad)"""
    g = G(r, bad); ty = [r.choice(list(VAL)) for _ in range(r.choice([1, 1, 2, 2, 3]))]; ty = [first] + ty[1:] if first else ty; ty = ty if len(list(itertools.product(*[VAL[t] for t in ty]))) <= 40 else ty[:2]; ty = ty if len(list(itertools.product(*[VAL[t] for t in ty]))) <= 40 else ty[:1]
    R = []
    for _ in range(r.randint(1, 6)): R.append(", ".join(g.p(t, 3) for t in ty))
    if r.random() < .8: R.append(", ".join("_" for _ in ty))
    if r.random() < .3 and len(R) > 1:   # two patterns in one row; their names must be the same
        k = r.randrange(len(R) - 1); q = R[k + 1]; v, w = [re.findall(r"\b[xyuvw]\d+\b", e) for e in (R[k], q)]
        if len(v) == len(w) or bad and r.random() < .3:
            for a, b in zip(w, v): q = re.sub(rf"\b{a}\b", b, q)
            R[k:k + 2] = [R[k] + " | " + q]
    if bad and r.random() < .1:
        v = re.findall(r"\b[xyuvw]\d+\b", " ".join(R))
        if len(v) > 1: R = [re.sub(rf"\b{v[1]}\b", v[0], e) for e in R]
    return ty, [(p, body(p.split("|")[0], k + 1)) for k, p in enumerate(R)]
def fits(p, v):
    """(for deep) a rough model is not needed: Lean judges"""
TAB = {}
def deep(n=60000):
    P = {}
    for j in range(n):
        r = random.Random(f"d{j}"); ty, R = table(r, r.random() < .5); w = r.random()
        t = prog(ty, R, r.random() < .5, *(("section\n", "end\n") if w < .1 else ("namespace Nn7\n", "end Nn7\n") if w < .2 else ("", ""))); TAB.setdefault(t, (ty, R)); P.setdefault(t, j)
    return P
def fields(n=12000):
    P = {}; VAL.update(E=["(.p 0 1)", "(.p 1 0)", "(.p 7 2)", "(.p 2 7)", ".o", "(.r 0 1 2)", "(.r 2 1 0)", "(.r 1 7 7)"], T=["⟨0, 1⟩", "⟨1, 0⟩", "⟨7, 2⟩", "⟨1, 1⟩"])
    for j in range(n):
        r = random.Random(f"f{j}"); ty, R = table(r, r.random() < .4, r.choice("ET")); P.setdefault(prog(ty, R, r.random() < .5, "inductive E where\n  | p (x y : UInt64) | o | r (x y z : UInt64)\nstructure T where\n  p : UInt64\n  q : UInt64\n"), j)
    Q = [".l x", ".q x _", ".q _ x", ".w x", ".q x 1", ".q (.n x) _", ".l (.n x)"]   # `A | B` with the same name, of the same type or not; the arm uses it or not
    for p, q in itertools.product(Q, Q):
        for e in ("5", "x", "x + 1", "(match x with | .z => 1 | .n y => y + 2)", "(match x with | .red => 1 | .green => 2)", "(let y := x; 7)"):
            for eq in (0, 1): P.setdefault(prog(["B"], [(p + " | " + q, e), ("_", "30")], eq), "or")
    return P
BASE = [prog(["A", "C"], [(".n x, .red", "x"), (".n 0, _", "5"), (".z, c | .n _, c", "(match c with | .red => 6 | .green => 7)")], 1), prog(["B"], [(".q (.n x) 7", "x"), (".q a k", "(match a with | .n x => x + k | .z => k)"), ("B.l (.n x) | .q (.n x) _", "x * 2") if 0 else (".l (.n x)", "x * 2"), ("_", "9")], 0),
 prog(["S", "UInt64"], [("⟨0, _⟩, k", "k"), ("⟨u, .n x⟩, 1", "u + x"), ("_, _", "3")], 0), prog(["Option A", "Bool"], [("some (.n x), true", "x"), ("none, b", "if b then 1 else 2"), ("some _, _", "4")], 1),
 prog(["A", "A"], [(".n x, .z | .z, .n x", "x + 1"), (".n x, .n y", "x * y"), (".z, .z", "0")], 0), prog(["C", "C", "A"], [(".red, _, .n x", "let y := x + 1; y * 2"), ("_, .green, _", "2"), ("_, .red, _", "3")], 1)]
def names():
    P = {}; T = ["z", "n", "red", "none", "some", "true", "A", "C", "A.z", ".z", "C.red", "f", "m", "h0", "i", "o", "a", "b", "c", "x", "y", "k", "u", "put", "len", "match", "with", "Option", "Bool", "UInt64", "S", "_", "rfl", "fun", "let", "x'", "S.mk", "A.n", ".n", "a.x", "UInt64.add", "Nat", "B", "l", "q"]
    for j, b in enumerate(BASE):
        i = b.index("def f"); e = b.index("def h0")
        for x in re.finditer(r"[A-Za-z_.][\w.']*", b[i:e]):
            for t in T: P.setdefault(b[:i + x.start()] + t + b[i + x.end():], (j, x[0], t))
    return P
def muts():
    P = {}; T = ["|", "=>", ",", "(", ")", "_", "x", ".z", ".n", "0", "7", "match", "with", ":=", "let", ";", "⟨", "⟩", "+", ".red", "[]", "::", ":", "→", "if", "then", "else", "==", "some", "none", "true", "(.n x)", "| _, _ => 1\n", "| _ => 1\n", "\n", "@", "..", "-1", "fun"]
    for j, b in enumerate(BASE):
        i = b.index("def f"); e = b.index("def h0")
        for x in re.finditer(r"[A-Za-z_.][\w.']*|\d+|:=|=>|\S", b[i:e]):
            P.setdefault(b[:i + x.start()] + b[i + x.end():], (j, x[0], "gone"))
            for t in T: P.setdefault(b[:i + x.start()] + t + b[i + x.end():], (j, x[0], t)); P.setdefault(b[:i + x.end()] + " " + t + " " + b[i + x.end():], (j, x[0], "+" + t))
    return P
OKF = os.environ.get("OKF", "")   # the tables of `deep` that Lean takes (written by that part)
INNER = {"C": ["| .red => 60 | .green => 61", "| .green => 60 | _ => 61", "| c => (match c with | .red => 62 | .green => 63)", "| .red | .green => 64", "| .red => 60"], "A": ["| .n x => x + 60 | .z => 61", "| .n 0 | .z => 60 | .n k => k", "| .z => 60 | q => (match q with | .n x => x | _ => 61)", "| .n 1 => 60 | .n 1 => 61 | _ => 62", "| .n b => b | _ => 62"],
 "UInt64": ["| 0 => 60 | 5 => 61 | _ => 62", "| 1 | 7 => 60 | n => n + 1", "| n => n * 2", "| 0 => 60 | 1 => 61", "| 1 => 60 | 0 | 1 => 61 | _ => 62"], "Option UInt64": ["| none => 60 | some x => x", "| some 0 => 60 | some a => a | none => 61", "| some _ => 60 | none => 61 | _ => 62"],
 "C2": ["| .red, .red => 60 | .green, _ => 61 | _, .green => 62", "| .red, c | c, .red => (match c with | .red => 63 | _ => 64) | _, _ => 65"]}
def nest(n=30000):
    P = {}; O = json.load(open(OKF))
    for j in range(n):
        r = random.Random(f"n{j}"); ty, R = r.choice(O); R = [tuple(x) for x in R]; t2 = r.choice(list(INNER)); I = r.choice(INNER[t2])
        s = r.choice({"C": [".red", "C.green"], "A": ["(.n 3)", ".z", "A.n 5"], "UInt64": ["(5 : UInt64)", "(2 + 3)", "e0"], "Option UInt64": ["(some 4)", "none"], "C2": [".red, .green", "C.green, C.red"]}[t2]); k = r.randrange(len(R)); p, e = R[k]; eq = r.random() < .5
        own = [(x, t) for x, t in zip("abc", ty) if not eq and t == t2]   # a parameter of the outer table as scrutinee
        if own and r.random() < .7: s = r.choice(own)[0]
        s = s.replace("e0", r.choice(re.findall(r"\b[xyuvw]\d+\b", p) or ["7"])); I = f"match {s} with {I}"; w = r.randrange(10)
        e = [f"({I})", I, f"let q := ({I}); q + {e}", f"let q := {I}; q + {e}", f"if ({I}) < 61 then {e} else 77", f"{e} + ({I})", f"g ({I})", f"(let q := {e}; {I})", f"let q := {e}; {I}", f"let q : UInt64 := ({I}); if q < 5 then q else {e}"][w]; R = R[:k] + [(p, e)] + R[k + 1:]
        P.setdefault(prog(ty, R, eq).replace("def f", "def g (e : UInt64) : UInt64 := e * 3\ndef f", 1), (w, eq))
    return P
# the new forms, as adv/pairs.py writes a feature: name, declarations (§: a letter of its own), body with {} for a UInt64
T9 = "inductive C§ where\n  | r§ | s§\ninductive D§ where\n  | z§ | n§ (x : UInt64)\ndef c§ (x : UInt64) : C§ := if x < 3 then .r§ else .s§\ndef d§ (x : UInt64) : D§ := if x < 5 then .z§ else .n§ (x - 4)\n"
NEW = [("match two types", T9, "match c§ a, d§ b with | .r§, .z§ => {} | .s§, .n§ x => x + a | .r§, .n§ x => x * 2 | _, _ => 9"),
 ("or with fields", T9 + "inductive H§ where\n  | p§ (x : UInt64) | q§ (x : UInt64) | o§\ndef h§ (x : UInt64) : H§ := if x < 9 then .p§ x else if x < 99 then .q§ 5 else .o§\n", "match h§ a with | .p§ x | .q§ x => x + {} | .o§ => b"),
 ("number in pattern", T9, "match d§ a with | .n§ 0 => {} | .n§ 7 => 3 | .n§ k => k + b | .z§ => 8"),
 ("equations, enum", T9 + "def e§ : C§ → UInt64 → UInt64\n  | .r§, x => x + 1\n  | .s§, 0 => 7\n  | .s§, x => x * 2\n", "e§ (c§ a) ({})"),
 ("equations, two types", T9 + "def e§ : D§ → C§ → D§\n  | .n§ x, .r§ => .n§ (x + 1)\n  | .n§ _, .s§ => .z§\n  | .z§, _ => .n§ 6\n", "match e§ (d§ a) (c§ b) with | .n§ x => x + {} | .z§ => b"),
 ("nested pattern", T9 + "inductive H§ where\n  | p§ (d : D§) (c : C§) | o§\ndef h§ (x y : UInt64) : H§ := if x < 200 then .p§ (d§ x) (c§ y) else .o§\n", "match h§ a b with | .p§ (.n§ 3) _ => {} | .p§ (.n§ x) .r§ => x | .p§ .z§ .s§ => 5 | _ => b"),
 ("structure pattern", "structure S§ where\n  x : UInt64\n  y : UInt64\ndef e§ : S§ → UInt64 → UInt64\n  | ⟨0, y⟩, _ => y\n  | ⟨x, 1⟩, k => x + k\n  | ⟨x, y⟩, k => x * y - k\n", "e§ ⟨a, b⟩ ({})"),
 ("Option and number", "def o§ (x : UInt64) : Option UInt64 := if x < 5 then some x else none\n", "match o§ a, b with | some 0, _ => {} | some x, 1 => x | none, k => k | some x, k => x + k")]
def pairs():
    """every new form with every feature of adv/pairs.py and with each other, in its 8 ways"""
    from pairs import FEATS, make
    P = {}
    for j, f in enumerate(NEW):
        for g in NEW[j:] + FEATS:
            for w, t in enumerate(make(f, g)): P.setdefault(t, (g[0], f[0], w))
    return P
def fixed():
    """programs Lean refuses that the random parts did not make (planted.py: a pattern with arguments without ( ), a type's name as a variable): the rules must refuse them"""
    def text(body): return DECL + "def f (n : UInt64) : UInt64 := match n with\n  | 0 => 1\n  | " + body + "\n" + "def m (i : List UInt8) : List UInt8 := put (put (put [] (f 0)) (f 1)) (f 7)\n"
    P = {prog([t], [(p, e), ("_", "9")], 0): name for name, t, p, e in (("`.l .n x`", "B", ".l .n x", "x"), ("`.q .n x k`", "B", ".q .n x k", "x + k"), ("`some .n x`", "Option A", "some .n x", "x"))}
    P[text("C => (let y : C := .red; match y with | .red => C | .green => 2)")] = "a variable named as the type C, then `: C`"
    P[text("S => (let y : S := ⟨S, .z⟩; y.u)")] = "a variable named as the structure S, then `: S`"
    assert len(P) == 5
    return P
def rules(a):
    k, T = a; d = f"{W}/c{os.getpid()}"; os.makedirs(d, exist_ok=True)
    for i, t in enumerate(T): open(f"{d}/{i}", "w").write(t)
    open(d + "/list", "w").write("".join(f"{d}/{i}\n" for i in range(len(T)))); open(d + "/inp", "w").write("".join(" ".join(map(str, json.loads(i))) + "\n" for i in INS))
    o = subprocess.run([CHECK, d + "/list", d + "/inp"], capture_output=True, text=True, check=True).stdout.splitlines(); assert len(o) == len(T); subprocess.run(["rm", "-r", d], check=True)
    return [([[int(x) for x in v.split()] for v in l.split(" = ")[1].split(";")] if " ok" in l.split(" = ")[0] else None) for l in o], [l.split(" ", 1)[1].split(" = ")[0][:30] for l in o]
def lean(a): return batch(a)
if __name__ == "__main__":
    CHECK = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True); bad = 0
    for part in [sys.argv[2]] if sys.argv[2] != "all" else ["fixed", "tables", "deep", "fields", "names", "muts", "nest", "pairs"]:
        P = globals()[part](); T = list(P)[::int((sys.argv[3:] + ["1"])[0])]
        with Pool(int(os.environ.get("J", 3))) as p:
            X = p.map(rules, [(k, T[k:k + 100]) for k in range(0, len(T), 100)], chunksize=1); N = [v for x, _ in X for v in x]; V = [v for _, x in X for v in x]
            L = [x for l in p.imap(lean, [(f"q{k}", T[k:k + 100]) for k in range(0, len(T), 100)]) for x in l]
        D = [i for i, (n, l) in enumerate(zip(N, L)) if n is not None and l != "slow" and n != l]; D = [i for i in D if alone(T[i])[0] != N[i]]; gap = [i for i, (n, l) in enumerate(zip(N, L)) if n is None and l not in (None, "slow")]
        print(f"{part}: {len(T)} programs, Lean takes {sum(l not in (None, 'slow') for l in L)}, the rules {sum(n is not None for n in N)}, WRONG {len(D)}, gaps {len(gap)}, no answer from Lean {sum(l == 'slow' for l in L)}", flush=True); bad += len(D)
        for i in D[:int(os.environ.get("SHOW", 5))]: print("  WRONG", P[T[i]], "Lean", "refuses" if L[i] is None else "other value", "\n" + T[i].replace(DECL, "")[:900])
        if part == "deep" and OKF: json.dump([TAB[t] for t, l in zip(T, L) if l not in (None, "slow")], open(OKF, "w"))
        print("  gaps:", collections.Counter((str(P[T[i]][0]) if part in ("nest", "pairs") else "", V[i]) for i in gap).most_common(12)); [print("   GAP", P[T[i]], repr(T[i].replace(DECL, "")[:260] if part != "pairs" else T[i][:700])) for i in gap[:int(os.environ.get("GAPS", 4))]]
    sys.exit(bad > 0)
