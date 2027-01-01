#!/usr/bin/env python3
"""buildforms.py [PART [EVERY]] : programs for the compiler that BUILDS lists as Lean writes them, `e :: r`, `r ++ q`, `[e]` (LISTS.md, step 2; written after its plan, so parts may be refused).  Lean judges what nano accepts.
gram    random defs from the plan's grammar (R, A, Q, E) and beside it: every form in every place, over the input or a built list, with other parameters
elem    every way to write a byte, right and wrong in Lean, as element of `::`, `[ ]`, `++`
uses    a built list used again: after a copy, twice, in a structure, an `if`, by another def, given back, its length and bytes read
lines   a line break in front of every token, the next one at column 0 to 13
muts, stray   as listforms.py, on programs that build lists
rounds  300 rounds that build and drop lists: nothing may run out of 1 GB
The complete small set of these forms is small.py build.  As lexgen.py: 0 wrong.  After prep.sh."""
import itertools, random, re, sys
import lexgen as X
import listforms as L
from judge import judge
IN = L.IN; W = L.W; wrap = L.wrap
HEAD = "structure S where\n  n : UInt64\n  l : Bytes\ndef up (x : UInt64) : UInt64 := if x < 97 then x else x - 32\ndef g (a : UInt64) : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => b :: g a t\ndef z3 (a : UInt64) : List UInt8 := a.toUInt8 :: 300 :: [7]\n"
GOOD = "b|7|0|255|256|300|a.toUInt8|(a + 1).toUInt8|(up b.toUInt64).toUInt8|(a >>> 8).toUInt8|(b.toUInt64 + a).toUInt8|(if a < 3 then 1 else a).toUInt8|(~~~a).toUInt8".split("|")
ODD = "b + 1|b - 1|(5 - 7).toUInt8|(3 - 4 + 1).toUInt8|5 - 7|(300 : UInt8)|(300).toUInt8|(256 * 256 + 1).toUInt8|(5 - a).toUInt8|(a - 5).toUInt8|-1|(-1).toUInt8|(-a).toUInt8|b.toUInt64|a|a + 1|b.toUInt64.toUInt8|b.toUInt64 + 1|b.toNat.toUInt8|97.toUInt8|0x41|1_0|3 * 100|(b)|(7)|b.toUInt8|(b.toUInt64).toUInt8|(b).toUInt8|len t|(len t).toUInt8|UInt64.toUInt8 a|a.toNat.toUInt8|b % 10|(b % 10)|b ||| 1|~~~b|max b 7|(rd t 0).toUInt8|'a'|'a'.toNat.toUInt8|\"a\"|k|k.toUInt8|n.toUInt8|(7 : UInt64).toUInt8|(7 / 2).toUInt8|(2 ^ 3).toUInt8|(1 <<< 9).toUInt8|(511 &&& 257).toUInt8|(3 - 5 : UInt64).toUInt8|(18446744073709551615 + 2).toUInt8|(a == 3).toUInt8|(let c := a; c).toUInt8|if a < 3 then b else 7|(if a < 3 then b else 7)|[b]|t|s.n.toUInt8|s.l.toUInt8".split("|")
class R:
    def __init__(s, r, bad): s.r, s.bad, s.k = r, bad, 0
    def e(s): return s.r.choice(ODD) if s.r.random() < s.bad else s.r.choice(GOOD)
    def q(s, d):
        k = s.r.randrange(9 if d else 6)
        if k == 0: return "[]"
        if k == 1: return f"[{s.e()}]"
        if k == 2: return s.r.choice(["f a t", "f (a + 1) t", "g a t", "z3 a", "g 3 t"])
        if k == 3: return "t"
        if k == 4: return s.r.choice(["o", "o", "s.l", "x"] if s.bad else ["o"])
        if k == 5: return f"[{s.e()}, {s.e()}]" if s.r.random() < s.bad * 3 else f"[{s.e()}]"
        if k == 6: return f"({s.q(d - 1)})"
        if k == 7: return f"(if {s.c()} then {s.q(d - 1)} else {s.q(d - 1)})"
        return f"({s.e()} :: {s.q(d - 1)})" if s.r.random() < s.bad * 3 else f"({s.q(d - 1)})"
    def c(s): return s.r.choice(["a < 3", "b.toUInt64 == 32", "a == b.toUInt64", "len o < 2", "b.toUInt64 < 65 || 90 < b.toUInt64"])
    def a(s, d): return "[" + ", ".join(s.e() for _ in range(s.r.randint(1, 4))) + "]" if s.r.random() < .5 else s.q(d)
    def t(s, d, ind="    "):
        k = s.r.randrange(10) if d else 0; n = "\n" + ind; i2 = ind + "  "
        if k <= 1: return s.q(1)
        if k <= 4: return f"{s.e()} :: {s.t(d - 1, ind)}"
        if k <= 6: return f"{s.a(d - 1)} ++ {s.t(d - 1, ind)}"
        if k == 7: x, y = s.t(d - 1, i2), s.t(d - 1, i2); return s.r.choice([f"if {s.c()} then {x} else {y}", f"if {s.c()} then\n{i2}{x}\n{ind}else\n{i2}{y}", f"(if {s.c()} then {x} else {y})", f"match a with | 3 => {x} | _ => {y}"])
        if k == 8: s.k += 1; v = f"y{s.k}"; e = s.r.choice([("up b.toUInt64", f"{v}.toUInt8"), ("a + 1", f"({v} * 2).toUInt8")]); r = s.t(d - 1, ind); return s.r.choice([f"let {v} := {e[0]}; {e[1]} :: {r}", f"let {v} := {e[0]}{n}{e[1]} :: {r}"])
        if s.r.random() < s.bad: return s.r.choice([f"let r := f a t; {s.e()} :: r", f"let r := {s.a(1)} ++ t; r", "let r := f a t; r ++ r", f"f a (b :: o)", f"({s.t(d - 1, ind)})"])
        return f"({s.t(d - 1, ind)})"
def prog(r, bad):
    s = R(r, bad); res = r.choice(["List UInt8", "List UInt8", "Bytes"]); lt = "List UInt8"; way = r.randrange(3); z, c = s.t(r.randint(0, 2)), s.t(r.randint(1, 4)); z = re.sub(r"\b[fg] (?:\w+|\([^()]*\)) t\b", "[]", z); z = re.sub(r"\bt\b", "o", re.sub(r"\bb\b(?!\.)", "7", z.replace("b.toUInt64", "a")))
    if way == 0: d = f"def f (a : UInt64) (x : {lt}) (o : Bytes) : {res} := match x with\n  | [] => {z}\n  | b :: t => {c}\n"
    elif way == 1: d = f"def f (x : {lt}) (a : UInt64) (o : Bytes) : {res} :=\n  match x with\n  | [] => {z}\n  | b :: t =>\n    {c}\n"
    else:   # nano takes no `Bytes` in front of the input list, so no `o` here
        c = re.sub(r"\bo\b", "(z3 a)", c); z = re.sub(r"\bo\b", "(z3 a)", z); d = f"def f (a : UInt64) : {lt} → {res}\n  | b :: t => {c}\n  | [] => {z}\n"
    d = re.sub(r"\bf (\w+|\([^()]*\)) t\b", lambda m: f"f {m[1]} t o" if way == 0 else f"f t {m[1]} o" if way == 1 else m[0], d); call = ("f a i q", "f i a q", "f a i")[way]
    return wrap(HEAD + d + IN + r.choice([f"{call}\n", f"let r := {call}; put r (len r)\n", f"({call}) ++ [1]\n", f"7 :: {call}\n"]), r.choice(W))
def gram():
    P = {}
    for j in range(40000): r = random.Random(f"g{j}"); P.setdefault(prog(r, r.choice([0, 0, .05, .2])), j)
    return P
def elem():
    P = {}; F = ["def f (a : UInt64) : List UInt8 → List UInt8\n  | [] => {z}\n  | b :: t => {}\n"]; k = "def k : UInt64 := 6\n"
    C = ["{} :: f a t", "[{}] ++ f a t", "f a t ++ [{}]", "[{}]", "{} :: []", "[{}, {}] ++ f a t", "{} :: {} :: f a t", "({} :: f a t)", "[b, {}, 7]", "{} :: [{}]", "let y := a; {} :: f y t", "if a < 3 then {} :: t else [{}]", "{}::f a t", "[{}]++f a t", "f a t++[{}]", "put (f a t) {}", "let y := {}; y :: f a t", "let y := {}; [y.toUInt8]"]
    for e in GOOD + ODD:
        for c in C:
            for w in ("", "section", "true"): P.setdefault(wrap(HEAD + k + F[0].replace("{z}", "[]").replace("{}", c.replace("{}", e)) + IN + "f a i\n", w), (e, c, w))
            z = c.replace("{}", e).replace("f a t", "[]"); z = re.sub(r"\bt\b", "[]", z)
            if not re.search(r"\bb\b", z): P.setdefault(HEAD + k + F[0].replace("{z}", z).replace("{}", "b :: f a t") + IN + "f a i\n", (e, c, "nil arm")); P.setdefault(HEAD + k + f"def f (a : UInt64) : List UInt8 := {z}\n" + IN + "f a\n", (e, c, "no list")); P.setdefault(HEAD + k + IN + z + "\n", (e, c, "in m"))
    return P
def uses():
    D = "def f (a : UInt64) : List UInt8 → {R}\n  | [] => {z}\n  | b :: t => {s}\ndef h (x : {T}) : UInt64 := len x + rd x 0 * 3\n"; P = {}
    S = ["b :: f a t", "f a t ++ [b]", "b :: t", "t", "t ++ [b]", "b :: b :: f a t", "[b] ++ t", "(if a < 3 then [b] else []) ++ f (a + 1) t", "t ++ t", "f a t ++ f a t"]; Z = ["[]", "[7]", "z3 a", "300 :: []"]
    U = ["f a i", "let r := f a i; r", "let r := f a i; let c := h r; put r c", "let r := f a i; let c := h r; r ++ [c.toUInt8]", "let r := f a i; r ++ r", "let r := f a i; i ++ r", "let r := f a i; r ++ i", "let r := f a i; 1 :: r", "let r := f a i; let u := f 9 i; u ++ r", "let r := f a i; put (put [] (len r)) (rd r 1)", "let s : S := ⟨a, f a i⟩; s.l", "let s : S := ⟨a, f a i⟩; s.l ++ [s.n.toUInt8]", "let s : S := ⟨a, f a i⟩; let s : S := { s with n := len s.l }; put s.l s.n", "if a < 3 then f a i else i", "if a < 3 then 1 :: f a i else i ++ [2]", "let r := if a < 3 then f a i else i; r", "let r := i; let u := f a r; u", "let q := put [] a; let r := f a i; put r (h q)", "let r := put (f a i) 1; let c := rd r 0; put r c", "f a (f a i)", "let r := f a i; f a r", "f a q", "let r := f a q; r ++ q", "let r := q; r ++ q", "q ++ q", "i", "i ++ i", "i ++ [1]", "1 :: i", "[a.toUInt8] ++ i", "let (r, c) := (f a i, a); put r c", "let r := f a i; let r := f a i; r", "match a with | 3 => f a i | _ => 1 :: i", "(f a i)", "f a i |> f 3", "let r := [1] ++ i; r", "let r := 1 :: i; r", "let r := [1, 2]; r ++ i", "let r : List UInt8 := f a i; r", "len (f a i) :: i", "(len (f a i)).toUInt8 :: i", "[] ++ i", "[] ++ [] ++ f a i", "(i ++ i) ++ i", "i ++ (i ++ i)", "f a i ++ [1, 2, 3] ++ i"]
    for s, z, u, (t, r) in itertools.product(S, Z, U, (("List UInt8", "List UInt8"), ("Bytes", "Bytes"), ("Bytes", "List UInt8"))): y = random.Random(f"{s}{z}{u}{t}{r}"); P.setdefault(wrap(HEAD + D.replace("{R}", r).replace("{T}", t).replace("{z}", z).replace("{s}", s) + IN.replace("let q := put (put (put [] 300) a) 511; ", "let q := put (put (put [] 300) a) 511; " if "q" in u else "") + u + "\n", y.choice(W)), (s, z, u, t, r))
    return P
BASE = [HEAD + "def f : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => (up b.toUInt64).toUInt8 :: f t\n" + IN + "f i\n",
 HEAD + "def rev : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => rev t ++ [b]\n" + IN + "rev i ++ [1, a.toUInt8]\n",
 "section\ndef f (a : UInt64) (x : List UInt8) : List UInt8 :=\n  match x with\n  | [] => [10]\n  | b :: t =>\n    if b.toUInt64 == 32 then\n      f (a + 1) t\n    else\n      [b, 45] ++ f a t\nend\n" + IN + "7 :: f 0 i\n",
 "namespace Nn7\ninductive C where\n  | red | green\ndef f (c : C) : List UInt8 → List UInt8\n  | [] => match c with | .red => [] | .green => 1 :: [2]\n  | b :: t => let y := b.toUInt64 * 2; (if y < 100 then [b] else []) ++ (y + 1).toUInt8 :: f .green t\n" + IN + "f (if a == b then .red else .green) i\nend Nn7\n",
 "structure S where\n  n : UInt64\n  l : Bytes\ndef skip (n : UInt64) (x : List UInt8) : List UInt8 := match x with\n  | [] => []\n  | b :: t => if n == 0 then b :: t else skip (n - 1) t\n" + IN + "let s : S := ⟨a, skip b i⟩\n  s.l ++ [s.n.toUInt8]\n"]
def lines():
    P = {}
    for k, b in enumerate(BASE):
        for x in L.TOK.finditer(b):
            a = x.start()
            for c in range(14): P.setdefault(b[:a].rstrip(" ") + "\n" + " " * c + b[a:], (k, x[0], c))
            P.setdefault(b[:a] + "-- c\n" + b[a:], (k, x[0], "comment")); P.setdefault(b[:a].rstrip(" ") + b[a:], (k, x[0], "no space"))
    return P
def with_base(f):
    S = L.BASE, L.MORE
    try: L.BASE, L.MORE = BASE, []; return f()
    finally: L.BASE, L.MORE = S
def muts():
    O = X.OWN[:]; X.OWN += ["++", "[b]", "[b, 7]", "7 ::", "b ::", "++ t", ":: t", "b.toUInt8", ".toUInt8", "[1]", "(5 - 7).toUInt8"]
    try: return with_base(L.muts)
    finally: X.OWN[:] = O
def stray(): return with_base(L.stray)
def rounds():
    P = {}
    for j in range(3000):
        r = random.Random(f"r{j}"); s = R(r, 0); z, c = r.choice(["[]", "[7]", "o"]), s.t(r.randint(1, 3)); c = re.sub(r"\bf (\w+|\([^()]*\)) t\b", r"f t \1 o", c)
        P.setdefault(HEAD + f"def f (x : List UInt8) (a : UInt64) (o : Bytes) : List UInt8 := match x with\n  | [] => {z}\n  | b :: t => {c}\ndef e1 (x : List UInt8) (a : UInt64) : UInt64 := let q := put (put [] a) 300; let w := f x a q; len w + rd w 0\ndef rr : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => rr n x (a * 3 + e1 x a)\n" + "def m (i : List UInt8) : List UInt8 := let r := rr 300 i 1; put (put [] r) (r >>> 8)\n", (j, c))
    return P
if __name__ == "__main__":
    bad = []
    for f in sys.argv[1:2] or ("gram", "elem", "uses", "lines", "muts", "stray", "rounds"):
        P = globals()[f](); A = list(P)[::int(sys.argv[2]) if sys.argv[2:] else 1]
        if f == "rounds": import frees; b, stop = frees.test(A, [P[t] for t in A]); b = b or stop
        else: b = judge(f, A, [P[t] for t in A])
        if b: bad.append(f)
    print("buildforms: " + ("wrong in " + ", ".join(bad) if bad else "OK")); sys.exit(len(bad) > 0)
