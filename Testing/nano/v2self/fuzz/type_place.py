#!/usr/bin/env python3
"""type_place.py [WORKDIR] : every VALUE TYPE in every PLACE, nano vs REAL Lean.  UNPROVEN test glue.
A program = a place with a hole x a value x a carrier (the value written in the hole, or first bound by `let w := V`, by a pattern
`let (w, z) := (V, a)`, or by a parameter).  Nothing here knows which combinations are well typed: Lean decides.
FAIL (exit 1): nano (B2.bin on run/nanorun.c) accepts a program Lean rejects (GAP), or its output differs from Lean's `#eval`
(MEANING).  Many places never use the value afterwards: there only a type check can refuse it.  A program nano rejects is never a
failure, so floors keep the test from passing on nothing: programs accepted, places and values with an accepted program, accepted
programs per carrier, and off-diagonal programs (refused by nano AND by Lean, a sample).  Two planted faults per run must be found.
A fixed accepted program per place (type_place_good.txt; UPDATE=1 writes it from the programs of that run) is in every run and must stay accepted.
STRUCT=1: the programs with structures, for a nano that has them: S and Q (the same two UInt64 fields), W (one UInt64 field), R (a field S and
a UInt64) as value types, as places (each field in each way to build one, projections, patterns, `with`), and as ways a value travels.
ENUM=1: the programs with enums or Bool, for a nano that has them: E and G (enums of the same shape), Bool, D (a structure of an E, a Bool and a UInt64).
  B2=path    another compiler binary        STEP=n    every n-th program (default 7, about 4 min; with STRUCT=1 or ENUM=1 61, about 2 min; 1: all)        LIST=1    print the accepted programs
Needs cc, lean (elan).  No lake build, no qemu."""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); R = os.path.abspath(HERE + "/../../../..")
sys.path.insert(0, HERE + "/../run"); import runcode as RC   # accept / reject / crash
T = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else tempfile.mkdtemp()
os.makedirs(T, exist_ok=True)
B2 = os.environ.get("B2", R + "/Testing/nano/v2self/B2.bin"); STEP = int(os.environ.get("STEP", "61" if "1" in (os.environ.get("STRUCT"), os.environ.get("ENUM")) else "7"))
LEAN = os.path.expanduser("~/.elan/bin/lean"); NR = T + "/nanorun"; JOBS = int(os.environ.get("JOBS", "4")); STRUCT = os.environ.get("STRUCT") == "1"; ENUM = os.environ.get("ENUM") == "1"; assert not (STRUCT and ENUM)
KIND = "struct" if STRUCT else "enum" if ENUM else "plain"
subprocess.run(["cc", "-O2", R + "/Testing/nano/v2self/run/nanorun.c", "-o", NR], check=True)
PRE = open(R + "/Nano/Main/Prelude.lean").read()
INP = [[], [1], [7, 200, 3], [200, 7, 0, 9], [5, 5, 255]]
for k, i in enumerate(INP): open(f"{T}/in{k}", "wb").write(bytes(i))
# floors: programs accepted, places with an accepted program, values, accepted `arms` programs, sampled off-diagonal programs
FLOOR = {("plain", 7): (1400, 400, 22, 8, 880), ("struct", 61): (950, 700, 14, 5, 340)}   # measured on 1f62dd88: 1461 406 and 922 sampled; 990 713 and 370 sampled
BIG = "18446744073709551616"
U, B, L = "UInt64", "Buf", "List UInt8"
P, N, N2, PB, PL = f"{U} × {U}", f"({U} × {U}) × {U}", f"{U} × {U} × {U}", f"{U} × {B}", f"{U} × {L}"
TYPES = {"U": U, "B": B, "L": L, "P": P, "N": N, "N2": N2, "PB": PB, "PL": PL, "Nat": "Nat", "U8": "UInt8", "Bool": "Bool", "F": f"{U} → {U}"}
# in scope of a value: a b : UInt64, x : List UInt8 (and n : Nat in the loop places)
VALS = [  # (name, its type for the parameter carrier, text)
    ("u-expr", "U", "a + 1"), ("u-name", "U", "a"), ("u-lit", "U", "5"), ("u-lits", "U", "5 + 6"), ("u-bget", "U", "bget (bpush bnew a) 0"),
    ("u-len", "U", "len x"), ("u-call", "U", "s1 a"), ("u-if", "U", "if a < b then a else 3"), ("u-max", "U", "max a b"),
    ("b-new", "B", "bnew"), ("b-push", "B", "bpush bnew a"), ("b-call", "B", "mb a"),
    ("l-input", "L", "x"), ("l-put", "L", "put [] a"), ("l-nil", "L", "[]"), ("l-call", "L", "ml a"),
    ("p-pair", "P", "(a, b)"), ("p-lits", "P", "(5, 6)"), ("p-call", "P", "mp a b"), ("pb", "PB", "(a, bpush bnew b)"), ("pl", "PL", "(a, x)"),
    ("n-left", "N", "((a, b), a)"), ("n-right", "N2", "(a, b, a)"),
    ("big", "U", BIG), ("big-nat", "Nat", BIG), ("nat-len", "Nat", "len' x"), ("nat-call", "Nat", "nt x"), ("nat-param", "Nat", "e0"), ("nat-param + 1", "Nat", "e0 + 1"), ("cmp-lt", "Bool", "a < b"), ("cmp-eq", "Bool", "a = b"), ("cmp-beq", "Bool", "a == b"), ("cmp-and", "Bool", "a < b && b < 9"),
    ("bool", "Bool", "true"), ("u8-asc", "U8", "(5 : UInt8)"), ("u8-conv", "U8", "a.toUInt8"), ("unit", "U", "()"),
    ("fun", "F", "fun y => y + 1"), ("def-name", "F", "s1"), ("partial", "F", "mp a"), ("prim-name", "F", "len"),
]
HELP = {"s1": f"def s1 (c : {U}) : {U} := c + 1\n", "mb": f"def mb (c : {U}) : Buf := bpush bnew c\n", "ml": f"def ml (c : {U}) : {L} := put [] c\n",
        "nt": f"def nt (o : {L}) : Nat := len' o\n", "s2": f"def s2 (c d : {U}) : {U} := d\n",
        "mp": f"def mp (c d : {U}) : {P} := (c + 1, d)\n"}
USE = {  # how v is used afterwards; "no": not at all
    "no": "put [] a", "U": "put [] (v + 1)", "B": "put [] (bget v 0)", "Bpush": "put [] (bsize (bpush v a))", "L": "put [] (rd v 0)", "Lput": "put v a", "Lres": "v",
    "P": "let (p, q) := v; put [] (p + q)", "P1": "let (p, q) := v; put [] a", "N": "let ((p, q), r) := v; put [] (p + r)", "N2": "let (p, q, r) := v; put [] (p + r)",
    "PB": "let (p, q) := v; put [] (bget q 0)", "PL": "let (p, q) := v; put q p", "Nat": "put [] v.toUInt64"}
UT = {"no": None, "U": "U", "B": "B", "L": "L", "P": "P", "N": "N", "N2": "N2", "PB": "PB", "PL": "PL"}
TY = ["U", "B", "L", "P", "N", "N2", "PB", "PL", "Nat"]
STR = ["S", "Q", "W", "R"] if STRUCT else ["E", "G", "Bool", "D"] if ENUM else []
if STR:
    VALS = [v for v in VALS if v[0] in ("u-expr", "u-name", "u-lit", "b-new", "b-push", "l-input", "l-put", "p-pair", "p-call", "pb", "n-left", "big", "nat-len", "nat-call", "nat-param", "cmp-lt", "u8-conv", "fun")]   # one or two of a type
    TRAVEL = ("u-expr", "nat-len", "nat-param", "b-push", "l-put", "p-call", "s-anon", "s-call", "q-call", "w-call", "r-call", "u-field", "e-ctor", "e-dot", "g-call", "true", "eq", "lt", "bool-call", "d-call")   # the values taken through the longer ways
if STRUCT:
    TYPES |= {k: k for k in STR}
    DECL = {"S": f"structure S where\n  i : {U}\n  j : {U}\n", "Q": f"structure Q where\n  i : {U}\n  j : {U}\n", "W": f"structure W where\n  k : {U}\n", "R": f"structure R where\n  u : S\n  t : {U}\n",
            "ms": f"def ms (c d : {U}) : S := ⟨c + 1, d⟩\n", "mq": f"def mq (c d : {U}) : Q := ⟨c + 1, d⟩\n", "mw": f"def mw (c : {U}) : W := ⟨c + 1⟩\n", "mr": f"def mr (c d : {U}) : R := ⟨⟨c + 1, d⟩, c⟩\n",
            "ids": "def ids (o : S) : S := o\n", "idr": "def idr (o : R) : R := o\n", "idw": "def idw (o : W) : W := o\n", "gs": f"def gs (o : S) (c : {U}) : {U} := c\n", "gr": f"def gr (o : R) (c : {U}) : {U} := c\n", "gw": f"def gw (o : W) (c : {U}) : {U} := c\n"}
    HELP = DECL | HELP
    VALS += [("s-mk", "S", "S.mk a b"), ("s-anon", "S", "⟨a, b⟩"), ("s-rec", "S", "{ i := a, j := b }"), ("s-call", "S", "ms a b"), ("s-with", "S", "let s1 := ms a b; { s1 with i := b }"), ("s-field", "S", "(mr a b).u"),
             ("q-mk", "Q", "Q.mk a b"), ("q-call", "Q", "mq a b"), ("w-mk", "W", "W.mk a"), ("w-call", "W", "mw a"), ("r-mk", "R", "R.mk (S.mk a b) a"), ("r-anon", "R", "⟨⟨a, b⟩, a⟩"), ("r-call", "R", "mr a b"),
             ("u-field", "U", "(ms a b).i"), ("u-field 2", "U", "(mr a b).u.j"), ("s in a pair", "P", "(ms a b, a)")]
    USE |= {"S": "put [] (v.i + v.j)", "Q": "put [] v.j", "W": "put [] v.k", "R": "put [] (v.u.i + v.t)", "S pattern": "match v with | ⟨p, q⟩ => put [] p", "S pattern, unused": "match v with | ⟨p, q⟩ => put [] a", "R.t": "put [] v.t", "S with": "let s : S := { v with i := a }; put [] s.i"}
if ENUM:
    TYPES |= {"E": "E", "G": "G", "D": "D"}
    HELP = {"E": "inductive E where\n  | ea | eb | ec\n  deriving DecidableEq\n", "G": "inductive G where\n  | ga | gb | gc\n  deriving DecidableEq\n", "D": f"structure D where\n  c : E\n  d : Bool\n  k : {U}\n",
            "me": f"def me (c : {U}) : E := if c < 5 then E.eb else E.ec\n", "mg": f"def mg (c : {U}) : G := if c < 5 then G.gb else G.gc\n", "bt": f"def bt (c : {U}) : Bool := c == 7\n", "md": f"def md (c : {U}) : D := ⟨me c, bt c, c⟩\n",
            "ide": "def ide (o : E) : E := o\n", "idt": "def idt (o : Bool) : Bool := o\n", "ge": f"def ge (o : E) (c : {U}) : {U} := c\n", "gt": f"def gt (o : Bool) (c : {U}) : {U} := c\n", "gd": f"def gd (o : D) (c : {U}) : {U} := c\n"} | HELP
    VALS += [("e-ctor", "E", "E.eb"), ("e-dot", "E", ".eb"), ("e-call", "E", "me a"), ("e-if", "E", "if a < b then E.ea else E.ec"), ("e-field", "E", "(md a).c"), ("g-ctor", "G", "G.gb"), ("g-call", "G", "mg a"), ("true", "Bool", "true"), ("false", "Bool", "false"),
             ("eq", "Bool", "a == b"), ("ne", "Bool", "a != b"), ("lt", "Bool", "a < b"), ("prop", "Bool", "a = b"), ("and", "Bool", "a < b && b < 9"), ("not", "Bool", "!(a == b)"), ("bool-call", "Bool", "bt a"), ("bool-field", "Bool", "(md a).d"), ("e-eq", "Bool", "me a == E.eb"),
             ("bool-if", "Bool", "if a < b then true else false"), ("d-mk", "D", "D.mk (me a) (bt a) a"), ("d-anon", "D", "⟨E.ea, true, a⟩"), ("d-call", "D", "md a"), ("u-field", "U", "(md a).k"), ("pair of enums", "P", "(me a, a)"), ("pair of Bools", "P", "(bt a, a)")]
    USE |= {"E": "match v with | .ea => put [] 1 | .eb => put [] 2 | .ec => put [] 3", "E ==": "if v == E.eb then put [] 1 else put [] 2", "E =": "if v = E.eb then put [] 1 else put [] 2", "G": "match v with | .ga => put [] 1 | _ => put [] 2", "Bool": "if v then put [] 1 else put [] 2",
            "Bool match": "match v with | true => put [] 1 | false => put [] 2", "Bool &&": "if v && a < b then put [] 1 else put [] 2", "Bool !": "if !v then put [] 1 else put [] 2", "D": "if v.d then put [] v.k else put [] 9", "D.c": "match v.c with | .ea => put [] 1 | _ => put [] 2"}
TY += STR
PLACES = []  # (name, text of the helper defs, body); `@` the hole, `%` where the carrier's binding goes
def m(name, body, defs=""): PLACES.append((name, defs, body))
OPS = ["+", "-", "*", "/", "%", "&&&", "|||", "^^^", "<<<", ">>>"]
for k, t in USE.items(): m(f"let, use {k}", f"%let v := @; {t}")
for ty in TY:
    m(f"let : {ty}, unused", f"%let v : {TYPES[ty]} := @; put [] a")
    m(f"let : {ty}, used", f"%let v : {TYPES[ty]} := @; {USE[ty]}")
for k in ["no", "U", "B", "L", "Lput", "P"]:
    m(f"tuple part 1, use {k}", f"%let (v, w1) := (@, a); {USE[k]}"); m(f"tuple part 2, use {k}", f"%let (w1, v) := (a, @); {USE[k]}")
    m(f"tuple in a tuple, use {k}", f"%let ((w1, v), w2) := ((a, @), b); {USE[k]}")
    m(f"if value, then, use {k}", f"%let v := if a < b then @ else a; {USE[k]}"); m(f"if value, else, use {k}", f"%let v := if a < b then a else @; {USE[k]}")
    m(f"if value, both, use {k}", f"%let v := if a < b then @ else @; {USE[k]}")
    m(f"match value, use {k}", f"%let v := match a with | 0 => @ | _ => a; {USE[k]}"); m(f"match value, last arm, use {k}", f"%let v := match a with | 0 => a | _ => @; {USE[k]}")
    m(f"match value, both arms, use {k}", f"%let v := match a with | 0 => @ | _ => @; {USE[k]}")
m("tuple kept", "%let v := (@, a); put [] a"); m("tuple kept, part 2", "%let v := (a, @); put [] a")
m("nested tuple kept", "%let v := ((a, @), b); put [] a")
for nm, pat in [("(p, q)", "(p, q)"), ("(_, _)", "(_, _)"), ("((p, q), r)", "((p, q), r)"), ("(p, q, r)", "(p, q, r)")]:
    m(f"pattern {nm}, unused", f"%let {pat} := @; put [] a"); m(f"match {nm}, unused", f"%match @ with | {pat} => put [] a")
for ty in TY:
    t = TYPES[ty]; use = USE[ty].replace("v", "p", 1) if ty not in ("P", "N", "N2", "PB", "PL") else USE[ty].replace(":= v", ":= v")
    use = USE[ty]
    G = f"def g (v : {t}) (a : {U}) : {L} := "
    m(f"parameter {ty}, unused", "%g @ a", G + "put [] a\n"); m(f"parameter {ty}, used", "%g @ a", G + use + "\n")
    m(f"parameter {ty} 2nd, unused", "%g a @", f"def g (a : {U}) (v : {t}) : {L} := put [] a\n")
    m(f"fun parameter {ty}, unused", "%g @ a", f"def g : {'(' + t + ')' if '×' in t else t} → {U} → {L} := fun v a => put [] a\n")
    m(f"clause parameter {ty}, unused", "%g @ a", f"def g : {'(' + t + ')' if '×' in t else t} → {U} → {L}\n  | v, a => put [] a\n")
    m(f"pipe into parameter {ty}", "%@ |> g", f"def g (v : {t}) : {L} := put [] 7\n"); m(f"<| into parameter {ty}", "%g <| @", f"def g (v : {t}) : {L} := put [] 7\n")
    D = f"(a b : {U}) (x : {L}) : {t}"
    for k, call in [("unused", "let v := g a b x; put [] a"), ("used", "let v := g a b x; " + use)]:
        m(f"result {ty}, {k}", call, f"def g {D} := %@\n")
        m(f"result {ty} under if, {k}", call, f"def g {D} := %if a < b then @ else @\n")
        m(f"result {ty} under match, {k}", call, f"def g {D} := %match a with\n  | 0 => @\n  | _ => @\n")
    m(f"result {ty} of fun", "let v := g a b x; put [] a", f"def g : {U} → {U} → {L} → {t} := fun a b x => %@\n")
    m(f"result {ty} of clauses", "let v := g a b x; put [] a", f"def g : {U} → {U} → {L} → {t}\n  | 0, b, x => {'0' if ty in ('U', 'Nat') else 'bnew' if ty == 'B' else '[]' if ty == 'L' else 'mr b b' if ty == 'R' else 'W.mk b' if ty == 'W' else {'E': 'E.ea', 'G': 'G.ga', 'Bool': 'false', 'D': 'md b'}[ty] if ENUM and ty in STR else ty + '.mk b b' if ty in STR else '(b, b)'}\n  | a, b, x => %@\n")
    tt = f"({t})" if "×" in t else t
    loop = lambda z, s, r=L: f"def f : Nat → {tt} → {U} → {U} → {L} → {r}\n  | 0, v, a, b, x => {z}\n  | n + 1, v, a, b, x => {s}\n"
    m(f"loop start {ty}, unused", "%f 3 @ a b x", loop("put [] a", "f n v (a + 1) b x"))
    m(f"loop start {ty}, used", "%f 3 @ a b x", loop(use, "f n v (a + 1) b x"))
    zero = {"U": "a", "B": "bnew", "L": "[]", "P": "(a, b)", "N": "((a, b), a)", "N2": "(a, b, a)", "PB": "(a, bnew)", "PL": "(a, [])", "Nat": "0", "S": "(S.mk a b)", "Q": "(Q.mk a b)", "W": "(W.mk a)", "R": "(mr a b)", "E": "E.ea", "G": "G.ga", "Bool": "false", "D": "(md a)"}[ty]
    m(f"loop state {ty}, unused", f"f 3 {zero} a b x", loop("put [] a", "%f n @ (a + 1) b x"))
    m(f"loop state {ty}, used", f"f 3 {zero} a b x", loop(use, "%f n @ (a + 1) b x"))
    m(f"loop result {ty}", f"let v := f 1 {zero} a b x; put [] a", loop("%@", "f n v a b x", t)); m(f"loop result {ty} at n + 1", f"let v := f 1 {zero} a b x; put [] a", loop(zero.replace("[]", "[]"), "%@", t))
CNT = f"def f : Nat → {U} → {U}\n  | 0, c => c\n  | n + 1, c => f n (c + 3)\n"
m("counter", "%put [] (f @ a)", CNT); m("counter, unused", "%let v := f @ a; put [] a", CNT); m("counter - 1", "%put [] (f (@ - 1) a)", CNT); m("counter .toNat", "%put [] (f (@).toNat a)", CNT)
# the predecessor n itself in the places of a value of every type: the hole is written `n` too (see NVALS)
for k, t in USE.items(): m(f"in a loop: let, use {k}", "f 3 a b x", f"def f : Nat → {U} → {U} → {L} → {L}\n  | 0, a, b, x => put [] a\n  | n + 1, a, b, x => %let v := @; {t}\n")
def inloop(name, e): m("in a loop: " + name, "f 3 a b x", f"def f : Nat → {U} → {U} → {L} → {L}\n  | 0, a, b, x => put [] a\n  | n + 1, a, b, x => %{e}\n")
for name, e in [("operand", "put [] (a + @)"), ("operand, unused", "let v := a + @; put [] a"), ("bpush value", "let v := bpush bnew @; put [] a"), ("put value", "put [] @"), ("rd index", "put [] (rd x @)"), ("state", "f n @ b x"),
                ("state 3", "f n a b @"), ("counter", "f @ a b x"), ("counter - 1", "f (@ - 1) a b x"), ("condition", "if @ = 0 then put [] 1 else put [] 2"), ("scrutinee", "match @ with\n    | 0 => put [] 1\n    | _ => put [] 2"), ("tuple part", "let v := (@, a); put [] a"), ("max", "put [] (max @ a)")]: inloop(name, e)
for lit, nm in [("0", "0"), ("300", "300")]:
    m(f"scrutinee, literal {nm}", f"%match @ with | {lit} => put [] 1 | _ => put [] 2"); m(f"scrutinee, literal {nm}, named rest", f"%match @ with | {lit} => put [] 1 | c => put [] 2")
m("scrutinee, value", "%let v := match @ with | 0 => a | _ => b; put [] a"); m("scrutinee, name only", "%match @ with | c => put [] a"); m("scrutinee, `_` only", "%match @ with | _ => put [] a")
m("scrutinee pair, 1st", "%match @, a with | 0, 0 => put [] 1 | _, _ => put [] 2"); m("scrutinee pair, 2nd", "%match a, @ with | 0, 0 => put [] 1 | _, _ => put [] 2")
for o in OPS:
    for s, e in [("left", f"@ {o} a"), ("right", f"a {o} @"), ("both", f"@ {o} @")]:
        m(f"{o} {s}, unused", f"%let v := {e}; put [] a"); m(f"{o} {s}, used", f"%put [] ({e})")
for o in ["<", "≤", "=", "≠", "==", "!=", ">", "≥"]:
    for s, e in [("left", f"@ {o} a"), ("right", f"a {o} @"), ("both", f"@ {o} @")]:
        m(f"if {o} {s}", f"%if {e} then put [] 1 else put [] 2"); m(f"if {o} {s}, value unused", f"%let v := if {e} then a else b; put [] a")
m("condition", "%if @ then put [] 1 else put [] 2"); m("condition &&", "%if @ && a < b then put [] 1 else put [] 2"); m("condition ∧", "%if a < b ∧ @ then put [] 1 else put [] 2"); m("condition ||", "%if a < b || @ then put [] 1 else put [] 2"); m("condition ¬", "%if ¬ @ then put [] 1 else put [] 2"); m("condition !", "%if !@ then put [] 1 else put [] 2")
m("unary -", "%let v := -@; put [] a"); m("unary ~~~", "%let v := ~~~@; put [] a")
PR = [("bpush 1", "bpush @ a"), ("bpush 2", "bpush bnew @"), ("bget 1", "bget @ 0"), ("bget 2", "bget (bpush bnew a) @"), ("bset 1", "bset @ 0 a"), ("bset 2", "bset (bpush bnew a) @ b"), ("bset 3", "bset (bpush bnew a) 0 @"),
      ("bsize", "bsize @"), ("rd 1", "rd @ 0"), ("rd 2", "rd x @"), ("len", "len @"), ("len'", "len' @"), ("put 1", "put @ a"), ("put 2", "put [] @"), ("max 1", "max @ a"), ("max 2", "max a @"), ("min 1", "min @ a"), ("min 2", "min a @"),
      ("list literal", "[@]"), (".1", "@.1"), (".2", "@.2"), (".toNat", "@.toNat"), (".toUInt64", "@.toUInt64"), ("applied", "@ a"), ("shift amount +", "a <<< (@ + 1)")]
for nm, e in PR:
    m(f"{nm}, unused", f"%let v := {e}; put [] a")
    m(f"{nm}, used", f"%let v := {e}; {USE['L' if nm in ('put 1', 'put 2', 'list literal') else 'Bpush' if nm in ('bpush 1', 'bpush 2', 'bset 1', 'bset 2', 'bset 3') else 'U']}")
m("result of m", "%@"); m("result of m, if", "%if a < b then @ else put [] a"); m("result of m, match", "%match a with | 0 => put [] a | _ => @")
for nm, e in [("bpush bnew", "@ |> bpush bnew"), ("put []", "@ |> put []"), ("rd x", "@ |> rd x"), ("len", "@ |> len"), ("bsize", "@ |> bsize"), ("max a", "@ |> max a"), ("fun", "@ |> fun c => a"), ("fun, used", "@ |> fun c => c + 1")]:
    m(f"pipe |> {nm}", f"%let v := {e}; put [] a"); m(f"pipe <| {nm}", f"%let v := {e[5:].strip()} <| @; put [] a")
# the spellings nano reads: a match as an argument or a body, nested pairs taken apart in two steps, clauses of one argument
for nm, a1, a2 in [("1st arm", "@", "a"), ("last arm", "a", "@"), ("both arms", "@", "@")]:
    mt = f"(match a with | 0 => {a1} | _ => {a2})"
    m(f"match argument, {nm}, put", f"%put [] {mt}"); m(f"match argument, {nm}, bpush", f"%let v := bpush bnew {mt}; put [] a"); m(f"match argument, {nm}, bget", f"%let v := bget {mt} 0; put [] a")
    for ty in [t for t in TY if t != "PL"]: m(f"match argument, {nm}, parameter {ty} unused", f"%g {mt} a", f"def g (v : {TYPES[ty]}) (a : {U}) : {L} := put [] a\n")
    for ty in [t for t in TY if t != "PL"]:
        m(f"if argument, {nm}, parameter {ty} unused", f"%g (if a < b then {a1} else {a2}) a", f"def g (v : {TYPES[ty]}) (a : {U}) : {L} := put [] a\n")
m("match argument, scrutinee", "%put [] (match @ with | 0 => a | _ => b)"); m("match argument, scrutinee and rest", "%put [] (match @ with | 0 => a | c => b)")
for nm, t in [("left, inner used", "let (p, q) := v; let (r, s) := p; put [] (r + q)"), ("left, inner unused", "let (p, q) := v; let (r, s) := p; put [] a"), ("right, inner used", "let (p, q) := v; let (r, s) := q; put [] (r + p)"),
              ("right, inner unused", "let (p, q) := v; let (r, s) := q; put [] a"), ("outer only", "let (p, q) := v; put [] a")]: m(f"nested in two steps, {nm}", f"%let v := @; {t}")
for nm, e in [("left", "((@, a), b)"), ("left 2nd", "((a, @), b)"), ("right", "(a, @, b)"), ("right last", "(a, b, @)")]:
    for k, u in [("unused", "a"), ("used", "(r + s)")]: m(f"part of a nested pair, {nm}, {k}", f"%let v := {e}; let (p, q) := v; let (r, s) := {'p' if 'left' in nm else 'q'}; put [] {u}")
for ty in ["U", "B", "P", "N", "PB"] + STR:
    m(f"one clause argument, result {ty}", "let v := g a; put [] a", f"def g : {U} → {TYPES[ty]}\n  | a => let b := a; let x := put [] a; %@\n")
    m(f"predecessor match, result {ty}", "let v := g 2 a b; put [] a", f"def g (n : Nat) (a b : {U}) : {TYPES[ty]} := match n with\n  | 0 => %@\n  | j + 1 => g j a b\n")
if STRUCT:
    BUILD = [("S", "S.mk @ a"), ("S", "S.mk a @"), ("S", "⟨@, a⟩"), ("S", "⟨a, @⟩"), ("S", "{ i := @, j := a }"), ("S", "{ i := a, j := @ }"), ("S", "{ j := @, i := a }"), ("S", "{ s0 with i := @ }"), ("S", "{ s0 with j := @ }"), ("S", "{ @ with i := a }"), ("S", "{ @ with j := a }"),
             ("Q", "Q.mk @ a"), ("Q", "⟨a, @⟩"), ("Q", "{ s0 with i := @ }"), ("W", "W.mk @"), ("W", "⟨@⟩"), ("W", "{ k := @ }"), ("W", "{ s0 with k := @ }"), ("R", "R.mk @ a"), ("R", "R.mk (ms a b) @"), ("R", "R.mk (S.mk @ a) b"), ("R", "R.mk (S.mk a @) b"), ("R", "⟨@, a⟩"), ("R", "⟨ms a b, @⟩"),
             ("R", "⟨⟨@, a⟩, b⟩"), ("R", "⟨⟨a, @⟩, b⟩"), ("R", "{ u := @, t := a }"), ("R", "{ u := ms a b, t := @ }"), ("R", "{ u := ⟨a, @⟩, t := b }"), ("R", "{ s0 with u := @ }"), ("R", "{ s0 with t := @ }"), ("R", "{ @ with u := ms a b }"), ("R", "{ @ with t := a }")]
    FU = {"S": ["v.i", "v.j"], "Q": ["v.i", "v.j"], "W": ["v.k"], "R": ["v.t", "v.u.i", "v.u.j"]}
    for ty, e in BUILD:
        s0 = "" if "{ s0" not in e else "let s0 := " + {"S": "ms a b", "Q": "mq a b", "W": "mw a", "R": "mr a b"}[ty] + "; "
        for k, b in [("untyped", f"let v := {e}; "), ("typed", f"let v : {ty} := {e}; "), ("in if", f"let v : {ty} := if a < b then {e} else {e}; ")]:
            for un, u in [("unused", "put [] a")] + [(f, f"put [] {f}") for f in FU[ty]] + [("Buf read", f"put [] (bsize {FU[ty][0]})")]: m(f"field {e}, {k}, {un}", "%" + s0 + b + u)
        m(f"field {e}, in a pair", f"%{s0}let v := ({e}, a); let (p, q) := v; put [] q")
        m(f"field {e}, parameter", f"%{s0}put [] (g{ty.lower()} ({e}) a)" if ty != "Q" else f"%{s0}put [] (h ({e}) a)", "" if ty != "Q" else f"def h (o : Q) (c : {U}) : {U} := c\n")
        if ty != "Q": m(f"field {e}, through a call", f"%{s0}let v := id{ty.lower()} ({e}); put [] a")
        m(f"field {e}, read at once", f"%{s0}put [] (({e}).{FU[ty][-1][2:]})")
        m(f"field {e}, result", "let v := h a b x; put [] a", f"def h (a b : {U}) (x : {L}) : {ty} := %{s0}{e}\n")
        m(f"field {e}, loop state", "f 2 (" + ("mr a b" if ty == "R" else "mw a" if ty == "W" else f"{ty}.mk a b") + ") a b x", f"def f : Nat → {ty} → {U} → {U} → {L} → {L}\n  | 0, v, a, b, x => put [] a\n  | n + 1, v, a, b, x => %{s0}f n ({e}) (a + 1) b x\n")
        m(f"field {e}, matched", "%" + s0 + "match (" + e + ") with | " + ("⟨p⟩" if ty == "W" else "⟨p, q⟩") + " => put [] a")
    for f in ["i", "j", "k", "t", "u", "u.i", "u.j", "1", "2", "1.1", "1.2"]: m(f"projection .{f}, unused", f"%let v := (@).{f}; put [] a"); m(f"projection .{f}, used", f"%put [] ((@).{f})"); m(f"projection .{f} of a name", f"%let v := @; put [] v.{f}"); m(f"projection .{f} of a name, unused", f"%let v := @; let w1 := v.{f}; put [] a")
    for p in ["⟨p⟩", "⟨p, q⟩", "⟨p, _⟩", "⟨⟨p, q⟩, r⟩", "⟨_, _⟩"]: m(f"match {p}, unused", f"%match @ with | {p} => put [] a"); m(f"match {p} of a name, unused", f"%let v := @; match v with | {p} => put [] a"); m(f"let {p}, unused", f"%let {p} := @; put [] a")
if ENUM:
    for o in ["==", "!=", "=", "≠", "<"]:
        for w in ["E.eb", ".eb", "me a", "G.gb", "true", "bt a", "(1 : UInt64)"]:
            m(f"compared {o} {w}", f"%if @ {o} {w} then put [] 1 else put [] 2"); m(f"compared {o} {w}, a value", f"%let v := @ {o} {w}; put [] a"); m(f"compared {o} {w}, turned", f"%if {w} {o} @ then put [] 1 else put [] 2")
    for nm, arms in [("E", ".ea => put [] 1 | .eb => put [] 2 | .ec => put [] 3"), ("E, `_`", ".eb => put [] 1 | _ => put [] 2"), ("E, |", ".ea | .ec => put [] 1 | .eb => put [] 2"), ("E, full names", "E.ea => put [] 1 | E.eb => put [] 2 | E.ec => put [] 3"), ("E, one missing", ".ea => put [] 1 | .eb => put [] 2"),
                     ("G, full names", "G.ga => put [] 1 | _ => put [] 2"), ("Bool", "true => put [] 1 | false => put [] 2"), ("Bool, `_`", "false => put [] 1 | _ => put [] 2"), ("a name", "c => put [] a"), ("a number", "0 => put [] 1 | _ => put [] 2"), ("D", "⟨p, q, r⟩ => put [] a")]:
        m(f"match arms {nm}", f"%match @ with | {arms}"); m(f"match arms {nm}, of a name", f"%let v := @; match v with | {arms}")
    m("enum arm value", "%let v := match me a with | .ea => @ | _ => @; put [] a"); m("Bool arm value", "%let v := match bt a with | true => @ | false => @; put [] a"); m("enum arm argument", "%put [] (s2 (match me a with | .ea => @ | _ => @) a)"); m("Bool arm argument", "%put [] (ge (match bt a with | true => @ | false => @) a)")
    m("if of an enum test", "%let v := if me a == E.eb then @ else @; put [] a"); m("condition and Bool", "%if bt a && @ then put [] 1 else put [] 2"); m("condition Bool or", "%if @ || bt a then put [] 1 else put [] 2")
    for g in ["ge", "gt", "gd"]: m(f"argument {g}", f"%put [] ({g} @ a)"); m(f"pipe into {g}", f"%let v := @ |> {g}; put [] a")
    m("argument ide, unused", "%let v := ide @; put [] a"); m("argument idt, unused", "%let v := idt @; put [] a")
    for e in ["D.mk @ (bt a) a", "D.mk (me a) @ a", "D.mk (me a) (bt a) @", "⟨@, true, a⟩", "⟨E.ea, @, a⟩", "⟨E.ea, true, @⟩", "{ c := @, d := true, k := a }", "{ c := E.ea, d := @, k := a }", "{ c := E.ea, d := true, k := @ }", "{ s0 with c := @ }", "{ s0 with d := @ }", "{ s0 with k := @ }", "{ @ with k := a }"]:
        s0 = "let s0 := md a; " if "{ s0" in e else ""
        for k, b in [("untyped", f"let v := {e}; "), ("typed", f"let v : D := {e}; ")]:
            for un, u in [("unused", "put [] a"), ("k", "put [] v.k"), ("d", USE["D"]), ("c", USE["D.c"]), ("c out", "let w1 := v.c; put [] a"), ("d out", "let w1 := v.d; put [] a")]: m(f"field {e}, {k}, {un}", "%" + s0 + b + u)
        m(f"field {e}, parameter", f"%{s0}put [] (gd ({e}) a)"); m(f"field {e}, result", "let v := h a b x; put [] a", f"def h (a b : {U}) (x : {L}) : D := %{s0}{e}\n")
        m(f"field {e}, loop state", "f 2 (md a) a b x", f"def f : Nat → D → {U} → {U} → {L} → {L}\n  | 0, v, a, b, x => put [] a\n  | n + 1, v, a, b, x => %{s0}f n ({e}) (a + 1) b x\n")
    for f in ["c", "d", "k", "1", "2", "2.1", "2.2"]: m(f"projection .{f}, unused", f"%let v := (@).{f}; put [] a"); m(f"projection .{f} of a name, unused", f"%let v := @; let w1 := v.{f}; put [] a")
NVALS = [("pred", "Nat", "n"), ("pred + 1", "Nat", "n + 1"), ("pred.toUInt64", "U", "n.toUInt64")]
CARR = [("direct", ""), ("let", "let w := @; "), ("typed let", "let w : # := @; "), ("pattern", "let (w, z) := (@, a); ")]
if STRUCT: CARR += [("alias", "let w0 := @; let w := w0; "), ("through W", "let w0 := W.mk (@); let w := w0.k; "), ("through S.j", "let w0 : S := ⟨a, @⟩; let w := w0.j; "), ("through R.u", "let w0 := R.mk (@) a; let w := w0.u; "),
                    ("through a pair", "let w0 := (a, @); let (w1, w) := w0; "), ("through if", "let w := if a < b then @ else @; "), ("through ids", "let w := ids (@); "), ("through with", "let s1 := ms a b; let w0 : S := { s1 with j := @ }; let w := w0.j; "), ("through a pattern", "match S.mk a (@) with | ⟨w1, w⟩ => ")]
if ENUM: CARR += [("alias", "let w0 := @; let w := w0; "), ("through D.c", "let w0 : D := ⟨@, true, a⟩; let w := w0.c; "), ("through D.d", "let w0 : D := ⟨E.ea, @, a⟩; let w := w0.d; "), ("through D.k", "let w0 : D := ⟨E.ea, true, @⟩; let w := w0.k; "), ("through a pair", "let w0 := (a, @); let (w1, w) := w0; "),
                  ("through if", "let w := if a < b then @ else @; "), ("through ide", "let w := ide (@); "), ("through idt", "let w := idt (@); "), ("through typed Bool", "let w : Bool := @; "), ("through with", "let s1 := md a; let w0 : D := { s1 with d := @ }; let w := w0.d; ")]
PAIR = [("u", "a + 1"), ("lit", "5"), ("b", "bpush bnew a"), ("l", "put [] a"), ("x", "x"), ("nil", "[]"), ("p", "(a, b)"), ("n", "((a, b), a)"), ("n2", "(a, b, a)"), ("cmp", "a < b"), ("big", BIG), ("pb", "(a, bpush bnew a)")]
if STRUCT: PAIR += [("s", "S.mk a b"), ("s2", "ms a b"), ("s anon", "⟨a, b⟩"), ("q", "Q.mk a b"), ("w", "W.mk a"), ("r", "mr a b"), ("s.i", "(ms a b).i")]
if ENUM: PAIR += [("e", "E.ea"), ("e dot", ".ea"), ("e call", "me a"), ("g", "G.ga"), ("true", "true"), ("eq", "a == b"), ("bool call", "bt a"), ("d", "md a"), ("d.k", "(md a).k"), ("prop", "a = b")]
ARMS = [("if", "let v := if a < b then $1 else $2; put [] a"), ("match", "let v := match a with | 0 => $1 | _ => $2; put [] a"), ("if in tuple", "let v := (if a < b then $1 else $2, a); put [] a"), ("if operand", "put [] ((if a < b then $1 else $2) + 1)"),
        ("if result", "if a < b then $1 else $2"), ("match argument", "put [] (match a with | 0 => $1 | _ => $2)"), ("match to unused parameter", "put [] (s2 (match a with | 0 => $1 | _ => $2) a)"), ("compared", "if $1 = $2 then put [] 1 else put [] 2"), ("nested if", "let v := if a < b then $1 else if a = b then $2 else $1; put [] a"), ("match 3", "let v := match a with | 0 => $1 | 1 => $2 | _ => $1; put [] a"), ("tuple if", "let (v, w) := if a < b then ($1, a) else ($2, b); put [] w")]
HEAD = f"def m (x : {L}) : {L} := let a := rd x 0; let b := rd x 1; "
def helpers(t):
    """the declarations a text names, and those they name"""
    need = set()
    while new := (set(re.findall(r"\w+", t)) & HELP.keys()) - need: need |= new; t = "".join(HELP[k] for k in new)
    return "".join(h for k, h in HELP.items() if k in need)
HEADN = f"def mm (e0 : Nat) (a b : {U}) (x : {L}) : {L} := "   # a value that names the parameter e0
ENDN = f"def m (x : {L}) : {L} := mm 3 (rd x 0) (rd x 1) x\n"
C = []  # (place, value, carrier, text)
for name, defs, body in PLACES:
    for vn, ty, v in VALS + (NVALS if "n + 1" in defs else []):
        for cn, c in CARR if not STR or vn in TRAVEL else CARR[:4]:
            w = f"({v})" if " " in v and not v.startswith("(") else v
            hole, bind = (w, "") if not c else ("w", c.replace("@", v).replace("#", TYPES[ty]))
            fill = lambda s: s.replace("@", hole).replace("%", bind, 1) if "%" in s else s
            d = "\n".join(fill(l) for l in defs.split("\n")) if "@" not in body else defs
            # a binding of several lines' hole stands on the clause's own line; `%` the operator is written ` % ` and only the first `%` is the mark
            t = (bind + body[1:].replace("@", hole)) if body.startswith("%") else body
            if "@" in defs: k = defs.index("%"); d = defs[:k] + bind + defs[k + 1:].replace("@", hole)
            C.append((name, vn, cn, helpers(d + t) + d + (HEADN + t + "\n" + ENDN if "e0" in t else HEAD + t + "\n")))
for name, body in ARMS:
    for n1, v1 in PAIR:
        for n2, v2 in PAIR: C.append((f"arms: {name}", f"{n1}/{n2}", "arms", helpers(body + v1 + " " + v2) + HEAD + body.replace("$1", v1).replace("$2", v2) + "\n"))
GOOD = HEAD + "let v := (a, a); put [] a\n"
PLANT = [("GAP", GOOD, HEAD + "let v : UInt64 := (a, a); put [] a\n"), ("MEANING", HEAD + "let v := (a, a); put [] b\n", GOOD)]   # (the finding, nano's text, Lean's text)
if STRUCT: C = [c for c in C if "structure " in c[3]]
if ENUM: C = [c for c in C if re.search(r"inductive |\bBool\b|\btrue\b|\bfalse\b", c[3])]   # the rest is the run without STRUCT
seen = set(); C = [c for c in C if not (c[3] in seen or seen.add(c[3]))]
# the floor per place: type_place_good.txt names one accepted program of every place that has one; each is in every run and must stay accepted
GOODF = HERE + "/type_place_good.txt"; UPDATE = os.environ.get("UPDATE") == "1"
KEEP = [l.rstrip("\n").split(" :: ") for l in open(GOODF)]; MINE = {tuple(k[1:]) for k in KEEP if k[0] == KIND}
assert UPDATE or MINE and MINE <= {c[:3] for c in C}, f"no such programs: {sorted(MINE - {c[:3] for c in C})[:5]}"
C = [c for i, c in enumerate(C) if i % STEP == 0 or c[:3] in MINE] + [("planted", k, "planted", l) for k, _, l in PLANT]
NT = [c[3] for c in C[:-2]] + [n for _, n, _ in PLANT]
# a counter of 2^64 or more: Lean would run for ever, so nano must refuse the text (Testing/notes/MUST_FIX_NAT_64BIT.md)
ENDLESS = lambda c: c[0].startswith(("counter", "in a loop: counter")) and BIG in c[3]

def nano(i, src):
    open(f"{T}/p{i}.src", "w").write(src)
    code = RC.nanorun_compiled(NR, B2, f"{T}/p{i}.src", f"{T}/p{i}.bin")
    return None if code is None else [str(list(RC.nanorun(NR, f"{T}/p{i}.bin", f"{T}/in{k}", f"{T}/p{i}.out")[1])) for k in range(len(INP))]
def lean(i, srcs, run):
    """the texts, each in a namespace of its own: for each the first error, or the outputs (run; a program nano refuses only needs a verdict: Lean may crash on a huge Nat in it)"""
    txt = PRE; at = []
    for j, s in enumerate(srcs):
        at.append(txt.count("\n") + 1)
        txt += f"\nnamespace Q{j}\n{s}" + "".join(run * f'#eval IO.println s!"OUT {j} {{m {x}}}"\n' for x in INP) + f"end Q{j}\n"
    open(f"{T}/b{i}.lean", "w").write(txt)
    p = subprocess.run([LEAN, "-DmaxErrors=1000000", f"{T}/b{i}.lean"], capture_output=True, text=True, timeout=3000); o = p.stdout + p.stderr
    err = {}; out = {j: [] for j in range(len(srcs))}
    for l in o.split("\n"):
        e = re.match(r".*?\.lean:(\d+):\d+: error[^:]*: ?(.*)", l)
        if e: j = max(j for j in range(len(srcs)) if at[j] <= int(e[1])); err.setdefault(j, e[2])
        e = re.match(r"OUT (\d+) (.*)", l)
        if e: out[int(e[1])].append(e[2])
    assert p.returncode in (0, 1) and (p.returncode == 1) == bool(err), o[-2000:]
    r = [("REJ", err[j]) if j in err else ("ok", out[j]) for j in range(len(srcs))]
    assert not run or all(a == "REJ" or len(b) == len(INP) for a, b in r), o[-2000:]
    return r
def judge(n, l): return None if n is None else "GAP" if l[0] == "REJ" else "MEANING" if n != l[1] else None
def leans(idx, tag):
    ch = [idx[k:k + 150] for k in range(0, len(idx), 150)]
    with ThreadPoolExecutor(JOBS) as ex: rs = list(ex.map(lambda a: lean(f"{tag}{a[0]}", [C[i][3] for i in a[1]], tag == "a"), enumerate(ch)))
    return {i: r for c, rr in zip(ch, rs) for i, r in zip(c, rr)}

# `_` is not a value: nano must refuse these for ever, as Lean does (a trial's `|` rows read `_` as a variable, Testing/notes/CASES.md)
EN = "inductive C where\n  | red | green\n"; G2 = "def m (i : List UInt8) : List UInt8 := put (put [] (f .red)) (f .green)\n"; G0 = "def m (i : List UInt8) : List UInt8 := put (put [] (f 0)) (f 5)\n"
OR = EN + "def f (c : C) : UInt64 := match c with\n  | .red | .green => "
HOLES = [OR + v + "\n" + G2 for v in ("_", "(match _ with | .red => 6 | .green => 7)", "let y := _; 1", "_ + 1")] + [
    "def f (x : UInt64) : UInt64 := match x with\n  | 0 | 1 => _\n  | _ => 3\n" + G0,
    EN + "def f : C → UInt64\n  | .red | .green => _\n" + G2,
    EN + "def f (c : C) (d : C) : UInt64 := match c, d with\n  | .red, _ | .green, _ => _\ndef m (i : List UInt8) : List UInt8 := put [] (f .red .green)\n",
    EN + "def f (c : C) (x : UInt64) : UInt64 := match c with\n  | .red | .green => _ + x\ndef m (i : List UInt8) : List UInt8 := put [] (f .red 4)\n",
    EN + "def f : C → C → UInt64\n  | .red, c | .green, c => (match _ with | .red => 6 | .green => 7)\ndef m (i : List UInt8) : List UInt8 := put (put [] (f .red .red)) (f .green .green)\n"]
assert nano("ctl", OR + "5\n" + G2) is not None, "the control of the `_` programs is refused: their refusals show nothing"
for k, s in enumerate(HOLES): assert nano(f"h{k}", s) is None, f"nano accepts `_` as a value:\n{s}"
HL = lean("h", HOLES, False); assert len(HL) == 9 and all(r[0] == "REJ" for r in HL), HL
print(f"`_` as a value: {len(HOLES)} programs, nano and Lean refuse all", flush=True)
with ThreadPoolExecutor(JOBS) as ex: NN = list(ex.map(lambda a: nano(*a), enumerate(NT)))
acc = [i for i in range(len(C)) if NN[i] is not None]
print(f"type_place: {len(C) - 2} programs, nano accepts {len(acc)}", flush=True)
bad = 0; planted = []
for i in [i for i in acc if ENDLESS(C[i])]: bad += 1; print(f"FAIL COUNTER of 2^64 accepted :: {C[i][:3]}\n{C[i][3]}")
acc = [i for i in acc if not ENDLESS(C[i])]
LL = leans(acc, "a")
for i in acc:
    f = judge(NN[i], LL[i])
    if C[i][0] == "planted": planted.append((C[i][1], f))
    elif f: bad += 1; print(f"FAIL {f} :: {C[i][0]} :: {C[i][1]} :: {C[i][2]}\n{C[i][3]}  nano {NN[i]}\n  Lean {LL[i]}")
    elif os.environ.get("LIST"): print("ok", *C[i][:3], sep=" :: ")
rej = [i for i in range(len(C)) if NN[i] is None and not ENDLESS(C[i])][::11]
RL = leans(rej, "r"); off = [i for i in rej if RL[i][0] == "REJ"]
places = {c[0] for c in C}; pa = {C[i][0] for i in acc}; va = {C[i][1] for i in acc if C[i][2] not in ("arms", "planted")}
print("places with no accepted program:", "; ".join(sorted(places - pa)) or "none")
print("values with no accepted program:", "; ".join(v[0] for v in VALS + NVALS if v[0] not in va))
per = {cn: sum(C[i][2] == cn for i in acc) for cn in [c[0] for c in CARR] + ["arms"]}
print(f"accepted per carrier: {per}; of {len(rej)} rejected programs sampled Lean rejects {len(off)}")
acc = [i for i in acc if C[i][0] != "planted"]
print(f"type_place: {len(C) - 2} programs, {len(places) - 1} places, accepted {len(acc)} (places {len(pa) - 1}), planted {planted}, FAIL {bad}")
assert planted == [("GAP", "GAP"), ("MEANING", "MEANING")], "a planted fault was not found"
assert bad == 0
if (KIND, STEP) in FLOOR: got = (len(acc), len(pa) - 1, len(va), per["arms"], len(off)); assert all(g >= f for g, f in zip(got, FLOOR[KIND, STEP])), f"nano accepts less than the floors: {got} {FLOOR[KIND, STEP]}"
if UPDATE:
    good = {}; [good.setdefault(C[i][0], C[i][:3]) for i in acc]
    open(GOODF, "w").write("".join(sorted(" :: ".join(k) + "\n" for k in [k for k in KEEP if k[0] != KIND] + [[KIND, *g] for g in good.values()])))
else:
    lost = sorted(MINE - {C[i][:3] for i in acc}); assert not lost, f"places that lost their accepted program ({len(lost)}): {lost[:20]}"
    print(f"floor per place: {len(MINE)} places, each with an accepted program")
print("type_place: OK")
