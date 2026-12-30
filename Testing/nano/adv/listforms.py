#!/usr/bin/env python3
"""listforms.py [PART [EVERY]] : programs for the compiler that reads lists with `| [] | b :: t` (Testing/notes/LISTS.md); Lean judges what nano accepts.
pool    a def over a list: name and number of its parameters, the place of the list, both ways to write it, type of the list and of the result, every kind of value in both arms, calls of it from everywhere; around it nothing, a section, a namespace, enums, `Bool`, structures, `Option`
names   one name for two things: the byte, the rest, the list, the def, other parameters, defs, structures, enums, fields, constructors, reserved words
muts    every token of rich programs left out, doubled, exchanged with the next, and every word of nano and `::`, `[]`, `b`, `t`, `b.toUInt64` in its place and in front of it
stray   one or two words in front of every token (lexgen.every on these programs)
rounds  300 calls of such a def, each on a list built in that round
long    many defs over lists, calls of each other, nesting, long bodies
As lexgen.py: 0 wrong.  After prep.sh."""
import itertools, random, re, sys
import lexgen as X
from judge import judge
IN = "def m (i : List UInt8) : List UInt8 :=\n  let a := rd i 0; let b := rd i 1; let q := put (put (put [] 300) a) 511; "
RES = {"UInt64": ("0 1 a a+1 7*a 18446744073709551615 (0:UInt64) len(put[]a) rd(put[]a)0 k".split() + ["if a < 3 then 1 else a", "let c := a; c * 2", "match a with | 3 => 1 | _ => a", "f0 a"],
    ["b.toUInt64 + f {t}", "f {t} + b.toUInt64", "f {t}", "f {t} * 2 + f {t}", "b.toUInt64 - f {t} * 3", "b.toUInt64", "a", "1 + f {t}", "let c := b.toUInt64; c + f {t}", "let c := f {t}; c + b.toUInt64 * c", "if b.toUInt64 < 5 then f {t} else b.toUInt64 + f {t}", "if f {t} < 5 then 1 else 2", "max b.toUInt64 (f {t})", "match b.toUInt64 with | 1 => f {t} | c => c + f {t}", "f0 (f {t})", "f {t} |> f0", "f0 <| f {t}", "~~~(f {t})", "-b.toUInt64 + f {t}", "(f {t})", "len (put [] b.toUInt64) + f {t}", "rd (put [] b.toUInt64) 0 + f {t}", "let (c, d) := (b.toUInt64, f {t}); c - d", "b.toUInt64 >>> 1 ||| f {t} <<< 1", "(b.toUInt64 : UInt64) + f {t}",
     "(b).toUInt64", "b.toUInt64.toUInt64", "UInt8.toUInt64 b", "b.toNat.toUInt64", "len t + f {t}", "rd t 0 + f {t}", "f0 b", "b + f {t}", "let u := t; f {t}", "(t |> f)", "b.toUInt64+f {t}+a", "let t := 3; t", "let b := 3; b", "if b == 3 then 1 else f {t}", "if t == [] then 1 else f {t}", "match t with | [] => 1 | c :: s => f {t}", "f (b :: t)", "f (t)", "f []", "len (b :: t)"]),
 "Bytes": (["[]", "bnew", "put [] a", "q9 a", "put (put [] 300) a", "if a < 3 then [] else put [] a"], ["f {t}", "put (f {t}) b.toUInt64", "put [] b.toUInt64", "b :: f {t}", "f {t} ++ [b]", "t", "let o := f {t}; put o (len o)", "if b.toUInt64 < 9 then put (f {t}) 300 else f {t}", "put (put [] (len (f {t}))) b.toUInt64", "[b]", "b :: t"]),
 "Bool": (["true", "false", "a < 3", "a == 3", "!(a == 1)"], ["f {t}", "b.toUInt64 < 9 && f {t}", "f {t} || b.toUInt64 == a", "!(f {t})", "if f {t} then b.toUInt64 < 3 else true", "b == 3"]),
 "Option UInt64": (["none", "some a", "if a < 3 then none else some 1"], ["f {t}", "some b.toUInt64", "match f {t} with | none => some b.toUInt64 | some c => some (c + 1)", "if b.toUInt64 < 3 then none else f {t}", "some b"]),
 "UInt64 × UInt64": (["(a, 1)", "(0, 0)"], ["f {t}", "let (c, d) := f {t}; (c + 1, d + b.toUInt64)", "(b.toUInt64, a)", "((f {t}).2, b.toUInt64)"]),
 "S": (["⟨a, []⟩", "{ n := 1, l := put [] a }"], ["f {t}", "⟨b.toUInt64, put [] a⟩", "let s := f {t}; { s with n := s.n + b.toUInt64 }", "let s := f {t}; ⟨s.n + 1, put s.l b.toUInt64⟩", "{ n := b.toUInt64, l := t }"]),
 "C": ([".red", "C.green", "if a < 3 then .red else .blue"], ["f {t}", ".blue", "match f {t} with | .red => .green | c => c", "if b.toUInt64 < 3 then .red else f {t}"]),
 "Nat": (["0", "3", "k"], ["f {t}", "f {t} + 1", "b.toNat", "2"])}
HEAD = "structure S where\n  n : UInt64\n  l : Bytes\ninductive C where\n  | red | green | blue\nderiving DecidableEq\ndef k : UInt64 := 6\ndef f0 (x : UInt64) : UInt64 := x * 3 + 1\ndef q9 (x : UInt64) : Bytes := put (put [] x) (x * 300)\n"
SHOW = {"UInt64": "put (put [] {}) ({} >>> 8)", "Bytes": "let o := {}; put (put (put [] (len o)) (rd o 0)) (rd o 1)", "Bool": "put [] (if {} then 1 else 2)", "Option UInt64": "put [] (match {} with | none => 77 | some c => c)", "UInt64 × UInt64": "let (c, d) := {}; put (put [] c) d", "S": "let s := {}; put (put (put [] s.n) (len s.l)) (rd s.l 0)", "C": "put [] (match {} with | .red => 1 | .green => 2 | .blue => 3)", "Nat": "put [] (match {} with | 0 => 1 | j + 1 => 2)"}
def defn(way, lt, res, z, s, swap=False, bn="b", tn="t", xn="x"):
    """a def f over a list; `way`: the place of the list and of a UInt64 `a`; the call's arguments: what stands for `{t}` in S and in `m`"""
    A = [f"| [] => {z}", f"| {bn} :: {tn} => {s}"]; A = A[::-1] if swap else A
    h, t, c = {"eq": (f"def f (a : UInt64) : {lt} → {res}\n  ", "a t", "a {}"), "match": (f"def f (a : UInt64) ({xn} : {lt}) : {res} := match {xn} with\n  ", "(a + 1) t", "a {}"), "matchfirst": (f"def f ({xn} : {lt}) (a : UInt64) : {res} := match {xn} with\n  ", "t (a + 1)", "{} a"),
      "eq2": (f"def f : UInt64 → {lt} → {res}\n  ", "(a * 3) t", "a {}"), "eq1": (f"def f : {lt} → UInt64 → {res}\n  ", "t (a + 1)", "{} a"), "nat": (f"def f (n : Nat) (a : UInt64) ({xn} : {lt}) : {res} := match {xn} with\n  ", "n a t", "3 a {}"), "two": (f"def f ({xn} : {lt}) (a : UInt64) (p : Bytes) : {res} := match {xn} with\n  ", "t (a + rd p 0) p", "{} a (put [] a)")}[way]
    if way == "eq2": A = [x.replace("| ", "| a, ", 1) for x in A]
    if way == "eq1": A = [x.replace(" =>", ", a =>", 1) for x in A]
    if t.endswith(" t") or t.startswith("t "): t = re.sub(r"\bt\b", tn, t)
    return h + "\n  ".join(A).replace("{t}", t) + "\n", c
def wrap(t, w):
    d, m = t.split("def m (", 1)
    return {"": t, "section": "section\n" + d + "end\ndef m (" + m, "namespace": "namespace Nn7\n" + t + "end Nn7\n", "true": "def uu (x : UInt64) : UInt64 := if true then x else 1\n" + t, "private": re.sub(r"(?m)^def f ", "private def f ", d) + "def m (" + m, "inline": re.sub(r"(?m)^def f ", "/-- d -/\n@[inline] def f ", d) + "def m (" + m, "section true": "section\ndef uu (x : Bool) : Bool := !x\n" + d + "end\ndef m (" + m}[w]
W = ("", "section", "namespace", "true", "private", "inline", "section true"); WAYS = ("eq", "match", "matchfirst", "eq2", "eq1", "nat", "two"); LT = ("List UInt8", "List UInt8", "Bytes", "Bytes", "Buf")
def pool():
    P = {}; r = random.Random(3)
    for res, (Z, S) in RES.items():
        for way, lt, s in itertools.product(WAYS, LT, S):
            for z in r.sample(Z, min(4, len(Z))):
                z = re.sub(r"^(len|rd)\(put\[\]a\)", r"\1 (put [] a) ", z); d, c = defn(way, lt, res, z, s, r.random() < .3)
                # nano wants one type per def: the input or a built list
                arg = r.choice(["i"] * 9 + ["q"]) if lt != "Bytes" else r.choice(["q", "s.l"] * 6 + ["i", "(put [] a)", "[]"]); call = "(f " + c.replace("{}", arg) + ")"; w = r.choice(W)
                P.setdefault(wrap(HEAD + d + IN + "let s : S := ⟨a, q⟩; " + SHOW[res].replace("{}", call) + "\n", w), (res, way, lt, z, s, arg, w))
    return P
def names():
    N = "b t x f a k f0 m i S C red n l c some none true false Bool UInt64 List Nat _ nil cons toUInt64 len rd put len' List.nil _x t' b1 %n lo".split() + X.CMP[::9]; P = {}; r = random.Random(4)
    for way, u, v in itertools.product(("eq", "match", "eq1"), N, N[:16]):
        for role in ("b", "t", "x", "bt"):
            bn, tn, xn = (u, v, "x") if role == "bt" else (u, "t", v) if role == "b" else ("b", u, v) if role == "t" else ("b", "t", u)
            if role in ("b", "t") and way != "match" and v != "x" or role == "x" and (way != "match" or v != "b"): continue
            for s in (f"{bn}.toUInt64 + f {{t}}", "f {t}" if tn != "_" else "a", f"let c := {v}; f {{t}}", f"{u} + 1", "k + f0 a"):
                d, c = defn(way, "List UInt8", "UInt64", "k", s, False, bn, tn, xn); P.setdefault(wrap(HEAD + d + IN + "let r := f " + c.replace("{}", "i") + "; put [] r\n", r.choice(W)), (way, role, u, v, s))
    for n in N:   # the def, a parameter, a def in front, a def behind it, a field, a local name in m
        for F in ("def {n} : List UInt8 → UInt64\n  | [] => 0\n  | b :: t => b.toUInt64 + {n} t\n" + IN + "put [] ({n} i)\n", "def f ({n} : UInt64) (x : List UInt8) : UInt64 := match x with | [] => {n} | b :: t => f ({n} + b.toUInt64) t\n" + IN + "put [] (f a i)\n", "def {n} : UInt64 := 9\ndef f : List UInt8 → UInt64\n  | [] => {n}\n  | b :: t => f t\n" + IN + "put [] (f i + {n})\n",
                  "def f : List UInt8 → UInt64\n  | [] => 4\n  | b :: t => 1 + f t\ndef {n} (z : UInt64) : UInt64 := z + 1\n" + IN + "put [] ({n} (f i))\n", "structure S where\n  {n} : UInt64\n  l : Bytes\ndef f : List UInt8 → UInt64\n  | [] => 4\n  | b :: t => b.toUInt64 + f t\n" + IN + "let s : S := ⟨5, q⟩; put [] (s.{n} + f s.l)\n",
                  "def f : List UInt8 → UInt64\n  | [] => 4\n  | b :: t => b.toUInt64 + f t\n" + IN + "let {n} := put q 9; put [] (f {n})\n", "def f : List UInt8 → UInt64\n  | [] => 4\n  | b :: t => b.toUInt64 + f t\ndef g ({n} : Bytes) (z : UInt64) : UInt64 := f {n} + z\n" + IN + "put [] (g q 3)\n", "inductive D where\n  | {n} | zz\ndef f : List UInt8 → D\n  | [] => .{n}\n  | b :: t => if b.toUInt64 < 9 then .zz else f t\n" + IN + "put [] (match f i with | .{n} => 1 | .zz => 2)\n",
                  "def f : UInt64 → List UInt8 → UInt64 → UInt64\n  | {n}, [], c => c\n  | a, b :: t, {n} => f a t b.toUInt64\n" + IN + "put [] (f a i 3)\n"): P.setdefault(F.replace("{n}", n), ("role", n))
    return P
BASE = [HEAD + "def f : List UInt8 → UInt64\n  | [] => 0\n  | b :: t => b.toUInt64 + f t\n" + IN + "let r := f i; put (put [] r) (f i)\n",
 "inductive C where\n  | red | green\ndef f (c : C) (x : List UInt8) (a : UInt64) : UInt64 := match x with\n  | b :: t => if b.toUInt64 < 9 then f .green t (a + 1) else f c t (a * 3 + b.toUInt64)\n  | [] => match c with | .red => a | .green => a + 7\n" + IN + "put [] (f .red i a)\n",
 "section\ndef f : UInt64 → List UInt8 → Bytes → Bytes\n  | _, [], o => o\n  | a, b :: t, o => f (a + 1) t (put o (b.toUInt64 + a * 256))\nend\n" + IN + "f 1 i q\n",
 "namespace Nn7\ndef g : List UInt8 → UInt64\n  | [] => 1\n  | _ :: t => 1 + g t\ndef f (x : List UInt8) : UInt64 :=\n  match x with\n  | [] => 5\n  | b :: t =>\n    let c := g t\n    let d := f t\n    c * 10 + d - b.toUInt64\n" + IN + "put [] (f i + g i)\nend Nn7\n",
 "structure S where\n  n : UInt64\n  l : Bytes\ndef f (s : S) (x : List UInt8) : S := match x with\n  | [] => s\n  | b :: t => f ⟨s.n + b.toUInt64, put s.l 300⟩ t\n" + IN + "let s := f { n := a, l := q } i; put (put [] s.n) (len s.l)\n",
 "def f : List UInt8 → Option UInt64\n  | [] => none\n  | b :: t => if b.toUInt64 == 5 then some b.toUInt64 else f t\ndef p : List UInt8 → Bool\n  | [] => true\n  | b :: t => b.toUInt64 < 200 && p t\n" + IN + "match f i with | none => put [] 1 | some c => if p i then put [] c else q\n",
 "def f : List UInt8 → UInt64 × UInt64\n  | [] => (0, 1)\n  | b :: t => let (c, d) := f t; (c + b.toUInt64, d * 3)\n" + IN + "let (c, d) := f i; put (put [] c) d\n",
 "def f (n : Nat) (x : List UInt8) : UInt64 := match x with\n  | [] => 1\n  | b :: t => b.toUInt64 + 2 * f n t\n" + IN + "put [] (f 2 i)\n",
 "def f : List UInt8 → UInt64\n  | [] => 0\n  | b :: t => match b.toUInt64 with\n    | 1 | 2 => 5 + f t\n    | 7 => 9\n    | c => c * f t\n" + IN + "put [] (f i)\n",
 "def f : Bytes → UInt64 → UInt64\n  | [], a => a\n  | b :: t, a => f t (a * 256 + b.toUInt64)\ndef uu (x : Bool) : Bool := !x\n" + IN + "let r := f q 1; if uu (a == b) then put [] r else put q r\n", "def f : List UInt8 → Bytes → Bytes\n  | [], o => o\n  | b :: t, o => f t (put o b.toUInt64)\n" + IN + "f i []\n"]
MORE = ["/-- doc -/\ndef m (i : List UInt8) : List UInt8 := match i with\n  | [] => []\n  | b :: t => put [] b.toUInt64\n", "def f : List UInt8 → Bytes → Bytes\n  | [], o => o\n  | b :: t, o => f t (put o b.toUInt64)\ndef m : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => f t (put [] b.toUInt64)\n"]   # refused by nano
TOK = re.compile("::|b\\.toUInt64|" + X.TOK.pattern, re.S)
def muts():
    P = {}; O = X.OWN + ["::", "[]", "t", "b.toUInt64", "f", "x", "| [] =>", "| b :: t =>", "nil", "i", "b.1", "t.length", "b.toNat"]
    for k, b in enumerate(BASE + MORE):
        B = list(TOK.finditer(b))
        for i, x in enumerate(B):
            a, z = x.span(); P.setdefault(b[:a] + b[z:], (k, x[0], "left out")); P.setdefault(b[:z] + " " + b[a:], (k, x[0], "doubled"))
            for w in O: P.setdefault(b[:a] + w + b[z:], (k, x[0], w)); P.setdefault(b[:a] + w + " " + b[a:], (k, "in front of", x[0], w))
            if i + 1 < len(B): y = B[i + 1]; P.setdefault(b[:a] + y[0] + " " + x[0] + b[y.end():], (k, x[0], y[0], "exchanged"))
    return P
def stray():
    S = X.RICH, X.body
    try: X.RICH, X.body = BASE, lambda t: list(TOK.finditer(t)); return X.every()
    finally: X.RICH, X.body = S
def long():
    P = {}
    for n in (2, 5, 20, 60, 120):
        for k in range(16):
            r = random.Random(n * 100 + k); d = "structure S where\n  n : UInt64\n  l : Bytes\n" if k % 2 else ""; F = []
            T1 = r.choice(LT[1:3])
            for j in range(n):
                g = r.choice(F) if F else None; w = r.randrange(5); other = f"{g[0]} {'a t' if g[1] else 't'}" if g else "0"; e = r.choice([f"b.toUInt64 + {other}", f"{other} * 3", f"b.toUInt64 * {j}", "1"])
                if w < 2: d += f"def f{j} : {T1 if r.random() < .98 else r.choice(LT[1:3])} → UInt64\n  | [] => {j}\n  | b :: t => {e.replace('a t', '7 t')} - f{j} t\n"; F.append((f"f{j}", False))
                elif w < 4: d += f"def f{j} (a : UInt64) (x : {T1 if r.random() < .98 else r.choice(LT[1:3])}) : UInt64 := match x with\n  | [] => a + {j}\n  | b :: t => f{j} (a * 3 + {e}) t\n"; F.append((f"f{j}", True))
                else: d += f"def f{j} (a : UInt64) (x : {T1}) : UInt64 := {(g[0] + (' a' if g[1] else '') + ' x') if g else 'len x'} + rd x {r.randrange(4)}\n"; F.append((f"f{j}", True))
            U = r.sample(F, min(6, len(F))); P[d + IN + "let r := " + " + ".join(f"{x} {'a ' if y else ''}{'q' if re.search(rf'def {x} .*Bytes', d) else 'i'}" for x, y in U) + "; put (put [] r) (r >>> 8)\n"] = (n, k)
    return P
def rounds():
    """a def over a list called 300 times on a list that the program builds in each round (or on the input): what is not given back runs out of 1 GB"""
    P = {}; r = random.Random(6)
    for res in ("UInt64", "Bytes", "Bool", "Option UInt64", "UInt64 × UInt64", "S", "C"):
        Z, S = RES[res]
        for way, lt, s in itertools.product(WAYS, ("Bytes", "List UInt8"), S[:34]):
            for z in r.sample(Z, min(2, len(Z))):
                z = re.sub(r"^(len|rd)\(put\[\]a\)", r"\1 (put [] a) ", z); d, c = defn(way, lt, res, z, s, r.random() < .3); arg = "q" if lt == "Bytes" else "x"
                v = {"UInt64": "let w := {}; w", "Bytes": "let w := {}; len w + rd w 0", "Bool": "let w := {}; if w then 1 else 2", "Option UInt64": "match {} with | none => 7 | some c => c", "UInt64 × UInt64": "let (c, d) := {}; c + d", "S": "let w := {}; w.n + len w.l", "C": "match {} with | .red => 1 | .green => 2 | .blue => 3"}[res].replace("{}", "f " + c.replace("{}", arg))
                e = f"def e1 (x : List UInt8) (a : UInt64) : UInt64 := let q := put (put (put [] a) 300) 5; {v}\ndef rr : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => rr n x (a * 3 + e1 x a)\n"
                P.setdefault(HEAD + d + e + "def m (i : List UInt8) : List UInt8 := let r := rr 300 i 1; put (put [] r) (r >>> 8)\n", (res, way, lt, z, s))
    return P
if __name__ == "__main__":
    bad = []
    for f in sys.argv[1:2] or ("pool", "names", "muts", "stray", "long", "rounds"):
        P = globals()[f](); L = list(P)[::int(sys.argv[2]) if sys.argv[2:] else 1]
        if f in ("long", "rounds"):   # with the run's status: no stop for lack of memory
            import frees; b, stop = frees.test(L, [P[t] for t in L]); b = b or stop
        else: b = judge(f, L, [P[t] for t in L])
        if b: bad.append(f)
    print("listforms: " + ("wrong in " + ", ".join(bad) if bad else "OK")); sys.exit(len(bad) > 0)
