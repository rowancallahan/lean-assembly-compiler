#!/usr/bin/env python3
"""deadarm.py NANORUN B2 DIR [EVERY [FROM]] : a value of the type F used as a value of the type T in an arm that never runs (or does: `some`, `sum live`), against REAL Lean.  UNPROVEN test glue.
B2: a B2.bin or a commit.  EVERY = 0, the gate's set (about a minute): every way x every field type, wanted as UInt64 and as its own type, as the def's result; every field type x every use, the ways to an absent payload in turn; every 3001st of all.
B2 = `-`: NANORUN is numrule/check.lean's program, nano's rules (for planted mistakes: optionnative/plant.py, `zeros`).  In a dead arm no wrong OUTPUT can show that a type was not checked, so only Lean's verdict can.  The programs are written from Lean's typing rules, not from nano's:
field type F (and for the structure Q the type of its own field) x use (with the type T that it wants) x way to the arm x alias.  nano accepts => Lean accepts, with the same bytes on 4 inputs.  Exit 1 otherwise.
EVERY: every n-th combination from FROM on; WAYS="none;some": only these ways (CARS, ALIASES, USES the same).  First finding, 2026-12-29 (the coordinator's fuzzer): `structure B where b : Nat; n : UInt64`, `let q : Option B := none; match q with | none => 1 | some r => r.b` in a UInt64 def."""
import collections, os, re, subprocess, sys
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); R0 = os.path.abspath(H + "/../../.."); sys.path.insert(0, R0 + "/Testing/scripts")
PRE = open(R0 + "/Nano/Main/Prelude.lean").read(); IN = [(0, 0), (1, 200), (3, 1), (8, 5)]; B = 250
DC = "inductive C where\n  | red | blue\nderiving DecidableEq\n"; DP = "structure P where\n  x : UInt64\n  y : UInt64\n"; DQ = "structure Q where\n  x : UInt64\n  k : Nat\n  u : Buf\n"
# type: (its text, its declaration, a value, `z` as a UInt64)
TY = {"U64": ("UInt64", "", "7", "z + 1"), "Nat": ("Nat", "", "3", "if z == 3 then 5 else 6"), "Buf": ("Buf", "", "(bpush bnew 4)", "bget z 0 + bsize z"), "Bool": ("Bool", "", "true", "if z then 5 else 6"),
      "U8": ("UInt8", "", "3", "z.toUInt64"), "Enum": ("C", DC, "C.red", "match z with | .red => 5 | .blue => 6"), "P": ("P", DP, "⟨1, 2⟩", "z.x + z.y"), "Opt": ("Option UInt64", "", "none", "match z with | none => 5 | some w => w"),
      "List": ("List UInt8", "", "[]", "rd z 0"), "Tup": ("UInt64 × UInt64", "", "(1, 2)", "let (s, t) := z; s - t"), "Q": ("Q", DQ, "⟨1, 2, bnew⟩", "z.x + bsize z.u")}
PATH = [(f, "", f) for f in TY] + [("Q", ".x", "U64"), ("Q", ".k", "Nat"), ("Q", ".u", "Buf"), ("P", ".y", "U64"), ("Nat", "!n", "U64"), ("Buf", "!n", "U64")]   # (F, path, type at the end of the path); `!n`: not that field, but the number `n` beside it: right, and nano should accept it
VT = [t for t in TY if t != "Q"]   # the types that a use wants
# use: (types T, extra defs, result type of the def or None for UInt64, the arm's text; $e the value, $T the type's text, $v a value of it)
TK = "def tk (z : $T) : UInt64 := $c\n"
USE = {"result": (VT, TK, "$T", "$e"), "result if": (["U64", "Nat", "Buf", "Bool"], TK, "$T", "if a < 3 then $e else $v"), "let": (VT, TK, None, "let y : $T := $e; tk y"), "arg": (VT, TK, None, "tk $e"), "arg 2": (["U64", "Nat", "Bool", "Buf"], "def tl (w : UInt64) (z : $T) : UInt64 := $c\n", None, "tl a $e"),
       "==": (["U64", "Nat", "Bool", "Enum", "U8"], "", None, "if $e == $v then 1 else 2"), "== r": (["U64", "Nat", "Bool", "Enum"], "def kk (y : $T) : UInt64 := 1\ndef vv (w : UInt64) : $T := $v\n", None, "if vv a == $e then 1 else 2"), "<": (["U64", "Nat"], "def vv (w : UInt64) : $T := $v\n", None, "if $e < vv a then 1 else 2"), "== a": (["U64"], "", None, "if $e == a then 1 else 2"),
       "field": (VT, "structure S where\n  s : $T\n  t : UInt64\ndef ts (g : S) : UInt64 := let z := g.s; $c\n", None, "ts ⟨$e, 1⟩"), "field let": (["U64", "Nat", "Buf", "Bool", "Enum"], "structure S where\n  t : UInt64\n  s : $T\n", None, "let g : S := ⟨1, $e⟩; g.t"), "if": (["Bool"], "", None, "if $e then 1 else 2"), "if &&": (["Bool"], "", None, "if a < 3 && $e then 1 else 2"),
       "loop": (["U64", "Nat", "Buf", "Bool", "Enum"], "def lp : Nat → $T → UInt64\n  | 0, z => $c\n  | n + 1, z => lp n z\n", None, "lp 2 $e"), "counter": (["Nat"], "def lq : Nat → UInt64 → UInt64\n  | 0, c => c\n  | n + 1, c => lq n (c * 3 + 1)\n", None, "lq $e a"),
       "+": (["U64"], "", None, "$e + 1"), "a -": (["U64"], "", None, "a - $e"), "<<<": (["U64"], "", None, "a <<< $e"), "match": (["Enum"], "", None, "match $e with | .red => 1 | .blue => 2"), "match num": (["U64"], "", None, "match $e with | 3 => 1 | _ => 2"), "match opt": (["Opt"], "", None, "match $e with | none => 1 | some w => w"),
       "some": (VT, "def to (o : Option $Q) : UInt64 := match o with | none => 3 | some z => 4\n", None, "to (some $e)"), "bget": (["Buf"], "", None, "bget $e 0"), "bpush": (["Buf"], "", None, "bsize (bpush $e a)"), "tuple": (["U64", "Nat", "Bool"], "def tt (z : $T × UInt64) : UInt64 := let (s, t) := z; t\n", None, "tt ($e, a)")}
# way: (the record: "q" the arm binds it, "p" it is a parameter; extra defs; the body: $B the bound type, $N the arm that runs, $U the dead arm, $V a value of the type $B).  An alias of the scrutinee is a way of its own.
SUM = "inductive E where\n  | ab (p : $B) | no\n"
WAY = {"none": ("", "let q : Option $P := none; match q with | none => $N | some r => $U"), "none, some first": ("", "let q : Option $P := none; match q with | some r => $U | none => $N"), "none, alias": ("", "let q : Option $P := none; let p := q; match p with | none => $N | some r => $U"),
       "if none none": ("", "let q : Option $P := if a < 3 then none else none; match q with | none => $N | some r => $U"), "def none": ("def nn (a : UInt64) : Option $P := none\n", "match nn a with | none => $N | some r => $U"), "let def none": ("def nn (a : UInt64) : Option $P := none\n", "let q := nn a; match q with | none => $N | some r => $U"),
       "none in a field": ("structure G where\n  o : Option $P\n  t : UInt64\n", "let h : G := ⟨none, 1⟩; match h.o with | none => $N | some r => $U"), "none in a block": ("", "let q : Option $P := (let c := a; none); match q with | none => $N | some r => $U"),
       "if none some": ("def mk (a : UInt64) : $B := $V\n", "let q : Option $P := if a < 3 then none else some (mk a); match q with | none => $N | some r => $U"), "sum .no": (SUM, "let q : E := .no; match q with | .ab r => $U | .no => $N"),
       "param none": ("def fq (q : Option $P) (a : UInt64) : $R := match q with | none => $N | some r => $U\n", "fq none a"), "some": ("def mk (a : UInt64) : $B := $V\n", "let q : Option $P := some (mk a); match q with | none => $N | some r => $U"),
       "sum const": (SUM, "let q : E := E.no; match q with | .ab r => $U | .no => $N"), "sum param": (SUM + "def fq (q : E) (a : UInt64) : $R := match q with | .no => $N | .ab r => $U\n", "fq E.no a"), "sum other": (SUM.replace("| no", "| cd (s : UInt64) | no"), "let q : E := .cd 5; match q with | .ab r => $U | .cd s => $N | .no => $N"),
       "sum live": (SUM + "def mk (a : UInt64) : $B := $V\n", "let q : E := E.ab (mk a); match q with | .ab r => $U | .no => $N"),
       "enum const": ("inductive K where\n  | lo | hi\ndef fr (r : $B) (a : UInt64) : $R := let c : K := K.lo; match c with | .lo => $N | .hi => $U\n", "let r : $B := $V; fr r a"), "if 1 == 2": ("def fr (r : $B) (a : UInt64) : $R := if 1 == 2 then $U else $N\n", "let r : $B := $V; fr r a"),
       "if true": ("def fr (r : $B) (a : UInt64) : $R := if true then $N else $U\n", "let r : $B := $V; fr r a"), "match 0": ("def fr (r : $B) (a : UInt64) : $R := let k : UInt64 := 0; match k with | 1 => $U | _ => $N\n", "let r : $B := $V; fr r a"),
       "loop 0": ("def fl : Nat → $B → UInt64 → $R\n  | 0, r, a => $N\n  | n + 1, r, a => $U\n", "let r : $B := $V; fl 0 r a"), "uncalled": ("def fr (r : $B) (a : UInt64) : $R := $U\n", "$N")}
CAR = ["field", "field 2", "direct"]   # the record is a structure with F as its first or second field, or the value itself
ALIAS = {"": "{U}", "value": "let s := {e}; {U}", "record": "let r2 := r; {U}", "typed value": "let s : {F} := {e}; {U}"}
# refused by design, right or wrong: a constructor that leaves out a field with a `Buf` in it has no value for it (TypSpec.zeroW)
NONE = {(w, "Buf") for w in ("none", "none, some first", "none, alias", "if none none", "def none", "let def none", "none in a field", "none in a block", "if none some", "sum .no", "param none", "sum const", "sum param", "sum other")}
def program(c):
    (f, path, ft), u, t, w, car, al = c; F = TY[f]; T = TY[t]; Bt = "B" if car != "direct" else F[0]; use = USE[u]; dec = []
    for x in (F[1], T[1]):
        if x and x not in dec: dec.append(x)
    if car != "direct": dec.append("structure B where\n" + (f"  b : {F[0]}\n  n : UInt64\n" if car == "field" else f"  n : UInt64\n  b : {F[0]}\n"))
    e = ("r2" if al == "record" else "r") + (".n" if path == "!n" else (".b" if car != "direct" else "") + path); al = ALIAS[al].replace("{e}", e).replace("{F}", TY[ft][0]); e = "s" if "let s" in al else e
    V = F[2] if car == "direct" else f"⟨{F[2]}, a⟩" if car == "field" else f"⟨a, {F[2]}⟩"
    R = (use[2] or "UInt64").replace("$T", T[0]); par = lambda t: f"({t})" if " " in t else t; fin = lambda s: s.replace("$Q", par(T[0])).replace("$T", T[0]).replace("$v", T[2]).replace("$c", T[3])
    arm = al.replace("{U}", fin(use[3]).replace("$e", e)); arm = f"({arm})" if re.search(r"^let|match", arm) else arm; N = T[2] if use[2] else "1"
    g = lambda s: s.replace("$P", par(Bt)).replace("$B", Bt).replace("$N", N).replace("$U", arm).replace("$V", V).replace("$R", R)
    return "".join(dec) + fin(use[1]) + g(WAY[w][0]) + f"def g (a : UInt64) : {R} := {g(WAY[w][1])}\ndef m (x : List UInt8) : List UInt8 := put [] ({'tk (g (rd x 0))' if use[2] else 'g (rd x 0)'} + rd x 1)\n"
ALL = [(p, u, t, w, car, al) for p in PATH for u in USE for t in USE[u][0] for w in WAY for car in CAR for al in ALIAS if not (p[1] == "!n" and car == "direct")]
for j, k in ((3, "WAYS"), (4, "CARS"), (5, "ALIASES"), (1, "USES")):   # only these, separated by `;`
    if k in os.environ: ALL = [c for c in ALL if c[j] in os.environ[k].split(";")]
ABSENT = ["none", "none, some first", "none, alias", "if none none", "none in a field", "sum .no", "sum const", "sum other"]   # the payload is not there: its words are zeros that nano writes
def PAIRS():
    """each field type (and path) x each use, wanted as UInt64 where the use has it"""
    P = [(p, u) for p in PATH for u in USE]; L = [(p, u, "U64" if "U64" in USE[u][0] else USE[u][0][0], ABSENT[i % len(ABSENT)], "field", "") for i, (p, u) in enumerate(P)]; assert set(L) <= set(ALL) and len(set(L)) == len(PATH) * len(USE); return L
def lean(f, s): open(f, "w").write(s); r = subprocess.run(["lean", "-DmaxErrors=1000000", "-Dlinter.all=false", f], capture_output=True, text=True); assert r.returncode in (0, 1), r.stderr; return r.stdout
def ns(i, t): return f"namespace N{i}\n{t}\nexample : _root_.List _root_.UInt8 → _root_.List _root_.UInt8 := m\nend N{i}\n"
def comp(n, f, o): r = subprocess.run([NR, n, f, o, "1900"], capture_output=True, text=True); return r
def job(z):
    k0, T = z; f = f"{W}/{k0}"; ok = []
    if B2 == "-":
        for i, t in enumerate(T): open(f"{W}/p{k0 + i}", "w").write(t)
        open(f + ".list", "w").write("".join(f"{W}/p{k0 + i}\n" for i in range(len(T)))); open(f + ".ins", "w").write("".join(f"{a} {b}\n" for a, b in IN))
        ok = [l.split(" ", 1)[1].strip() for l in subprocess.run([NR, f + ".list", f + ".ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(ok) == len(T); ok = [v[5:] if v.startswith("ok = ") else None for v in ok]
    for i, t in enumerate(T if B2 != "-" else []):   # nano: the binary, and what its code computes
        p = f"{W}/p{k0 + i}"; open(p, "w").write(t); r = comp(B2, p, p + ".bin"); c = open(p + ".bin", "rb").read(); assert r.returncode == (0 if c else 4), (p, r.stderr)   # nanorun: 4 = refused
        if not c: ok.append(None); continue
        v = []
        for a, b in IN: open(p + ".in", "wb").write(bytes([a, b])); q = subprocess.run([NR, p + ".bin", p + ".in", p + ".out", "64"], capture_output=True, text=True); assert q.returncode == 0, (p, q.stderr); v.append(" ".join(map(str, open(p + ".out", "rb").read())))
        ok.append(";".join(v))
    H1 = PRE + "\n"; at = []; body = ""; line = H1.count("\n") + 1
    for i, t in enumerate(T): s = ns(i, t); body += s; at += [i] * s.count("\n")
    er = [int(x) for x in re.findall(r"\.lean:(\d+):\d+: error", lean(f + ".lean", H1 + body))]; assert all(e >= line for e in er); bad = {at[min(e - line, len(at) - 1)] for e in er}
    # an error can only be blamed on a neighbour by a text that does not end: so every disagreement is asked again, alone
    for i in list(bad):
        if ok[i] is not None and "error" not in lean(f + "s.lean", H1 + ns(i, T[i])): bad.discard(i)
    good = [i for i in range(len(T)) if i not in bad]; L = {}
    out = lean(f + "v.lean", H1 + "".join(ns(i, T[i]) for i in good) + "".join(f'#eval IO.println s!"V {i} ' + ";".join(f"{{N{i}.m [{a}, {b}]}}" for a, b in IN) + '"\n' for i in good))
    for i, v in re.findall(r"^V (\d+) (.*)$", out, re.M): L[int(i)] = re.sub(r"[\[\],]", "", v)
    assert set(L) == set(good), (f, set(good) ^ set(L)); return [(L.get(i), ok[i]) for i in range(len(T))]
if __name__ == "__main__":
    from accept_cmp import comp as commit
    NR, W = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[3]); B2 = "-" if sys.argv[2] == "-" else commit(sys.argv[2], "b2"); E = int(sys.argv[4]) if sys.argv[4:] else 1; F0 = int(sys.argv[5]) if sys.argv[5:] else 0; os.makedirs(W, exist_ok=True)
    BASE = [c for c in ALL if c[1] == "result" and c[2] in ("U64", c[0][2]) and c[4] == "field" and c[5] == ""]; assert E or len(BASE) == len(WAY) * (2 * len(PATH) - 6)
    I = ALL[F0::E] if E else list(dict.fromkeys(BASE + PAIRS() + ALL[::3001])); T = [program(c) for c in I]
    with Pool(int(os.environ.get("J", 4))) as p: R = [x for l in p.map(job, [(k, T[k:k + B]) for k in range(0, len(T), B)], chunksize=1) for x in l]
    n = collections.Counter(); show = collections.Counter(); shapes = collections.Counter()
    for c, t, (l, v) in zip(I, T, R):
        same = c[0][2] == c[2]; k = "WRONG ACCEPT" if l is None and v is not None else "WRONG VALUE" if v is not None and l != v else "right, accepted" if v is not None else "right, refused by nano" if l is not None else "wrong, refused by both"
        n[k] += 1; n["same type, Lean refuses"] += same and l is None; n["other type, Lean accepts"] += (not same) and l is not None
        if k.startswith("WRONG"):
            shapes[(k, c[0][0] + c[0][1], c[1], c[2], c[3], c[4], c[5])] += 1; show[k] += 1
            if show[k] <= int(os.environ.get("SHOW", 6)): print(k, c, t.replace("\n", " ⏎ "), "Lean", l, "nano", v)
    if os.environ.get("SHAPES"): open(os.environ["SHAPES"], "w").write("".join("\t".join(map(str, k)) + "\n" for k in shapes))
    for j, name in ((1, "field"), (2, "use"), (3, "wanted"), (4, "way"), (5, "carrier"), (6, "alias")):
        if shapes: print("  per", name, dict(collections.Counter(k[j] for k in shapes)))
    print(f"deadarm: {len(I)} of {len(ALL)} programs; {dict(n)}"); assert n["right, accepted"] > len(I) // 200, "nano accepts too little: the grid says nothing"
    if not E:   # a way where nano accepts nothing tests nothing (that hid the sums at first: `mk` is no name for a constructor in nano)
        dead = {(w, f) for w in WAY for f in ("U64", "Nat", "Buf")} - {(c[3], c[0][0]) for c, (l, v) in zip(I, R) if l is not None and v is not None and c[0][1:] in (("!n", "U64"), ("", "U64"))}; print("  nothing accepted, so nothing tested:", sorted(dead)); assert not [x for x in dead if x not in NONE], sorted(dead - NONE)
    sys.exit(1 if shapes else 0)
