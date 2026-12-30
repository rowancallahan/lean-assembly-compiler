#!/usr/bin/env python3
"""small.py [KIND [OPS [EVERY]]] : COMPLETE small sets: every expression with up to OPS operations (3), written without any bracket of our own, so that Lean's grammar decides what belongs to what; each number in it is another one, so a wrong grouping gives another value.
build   lists of bytes: [k], y, `k ::`, `++`, ( ), if, let, match; also with OPS 4 (about 200,000)
word    UInt64: k, y, `-`, `*`, `|> f`, `f <|`, ( ), if, let, match
bool    Bool: a < k, y, `&&`, `||`, `!`, `==`, ( ), if, let; prop: with ∧ ∨ ¬ as well, behind an `if`
put     lists as older compilers have them: [], y, `put _ k`, `|> pt`, ( ), if, let, match
Places: the body of a def, the value of a `let`, the end behind one, an argument, an operand on both sides, an arm of a `match`, a branch of an `if`, a field, the arm of a def over a list or a loop.  With 3 operations all places, with 4 one place each in turn.
As lexgen.py: 0 wrong.  After prep.sh."""
import functools, sys
from judge import judge
CS = ["a < 3", "b == 0", "a == 5", "b < 7", "a == b"]
# operations: name -> (number of parts, text); # is the next number, ? the next condition, 0 and 1 the parts, y in the last part of a let is its name
OPS = {"build": {"cons": (1, "# :: {0}"), "app": (2, "{0} ++ {1}"), "par": (1, "({0})"), "if": (2, "if ? then {0} else {1}"), "let": (2, "let Z := {0}; {1}"), "match": (2, "match a with | 3 => {0} | _ => {1}")},
       "word": {"sub": (2, "{0} - {1}"), "mul": (2, "{0} * {1}"), "pipe": (1, "{0} |> f"), "app": (1, "f <| {0}"), "par": (1, "({0})"), "if": (2, "if ? then {0} else {1}"), "let": (2, "let Z := {0}; {1}"), "match": (2, "match a with | 3 => {0} | _ => {1}")},
       "bool": {"and": (2, "{0} && {1}"), "or": (2, "{0} || {1}"), "not": (1, "!{0}"), "eq": (2, "{0} == {1}"), "par": (1, "({0})"), "if": (2, "if ? then {0} else {1}"), "let": (2, "let Z := {0}; {1}")},
       "prop": {"and": (2, "{0} ∧ {1}"), "or": (2, "{0} ∨ {1}"), "not": (1, "¬ {0}"), "eq": (2, "{0} = {1}"), "band": (2, "{0} && {1}"), "bor": (2, "{0} || {1}"), "bnot": (1, "!{0}"), "par": (1, "({0})")},
       "put": {"put": (1, "put {0} #"), "putp": (1, "put ({0}) #"), "pipe": (1, "{0} |> pt"), "par": (1, "({0})"), "if": (2, "if ? then {0} else {1}"), "let": (2, "let Z := {0}; {1}"), "match": (2, "match a with | 3 => {0} | _ => {1}")}}
LEAF = {"build": ["[#]", "y"], "word": ["#", "y"], "bool": ["a < #", "y"], "prop": ["a < #", "y == b"], "put": ["[]", "y"]}
@functools.cache
def trees(kind, n):
    if n == 0: return [(l,) for l in LEAF[kind]]
    T = []
    for op, (k, _) in OPS[kind].items():
        if k == 1: T += [(op, t) for t in trees(kind, n - 1)]
        else: T += [(op, s, t) for i in range(n) for s in trees(kind, i) for t in trees(kind, n - 1 - i)]
    return T
class Show:
    def __init__(s, kind, y): s.kind, s.k, s.c, s.z, s.y = kind, 10, 0, 0, y
    def num(s, t):
        while "#" in t: s.k += 1; t = t.replace("#", str(s.k if s.kind != "bool" and s.kind != "prop" else (s.k * 7) % 11), 1)
        return t
    def go(s, t, y):
        if len(t) == 1: return y if t[0] == "y" else s.num(t[0].replace("y", y) if t[0] != "y" else y)
        f = OPS[s.kind][t[0]][1]; o = ""; i = 0
        if "?" in f: f = f.replace("?", CS[s.c % 5]); s.c += 1
        if t[0] == "let": s.z += 1; z = f"z{s.z}"; f = f.replace("Z", z)
        else: z = y
        while i < len(f):   # from left to right, so that the numbers grow
            if f[i:i + 3] in ("{0}", "{1}"): j = int(f[i + 1]); o += s.go(t[1 + j], z if j == 1 else y); i += 3
            elif f[i] == "#": o += s.num("#"); i += 1
            else: o += f[i]; i += 1
        return o
IN = "def m (i : List UInt8) : List UInt8 :=\n  let a := rd i 0; let b := rd i 1; "
def places(kind):
    """(the def's text with {} for the expression, the name that y is)"""
    if kind in ("build", "put"):
        R = "List UInt8"; H = "structure S where\n  n : UInt64\n  l : Bytes\ndef pt (o : Bytes) : Bytes := put o 99\ndef id2 (o : Bytes) : Bytes := o\n"; E = IN + "let q := put (put [] 1) 2; g a b q\n"; D = H + f"def g (a b : UInt64) (y : Bytes) : {R} := "
        P = [(D + "{}\n" + E, "y"), (D + "let r := {}; r\n" + E, "y"), (D + "let r := {}; put r 98\n" + E, "y"), (D + "let y := put y 97; {}\n" + E, "y"), (D + "id2 ({})\n" + E, "y"), (D + "if a < 6 then {} else put [] 96\n" + E, "y"), (D + "if 6 < a then put [] 96 else {}\n" + E, "y"), (D + "match b with | 3 => put [] 95 | _ => {}\n" + E, "y"), (D + "match b with | 0 => {} | _ => put [] 95\n" + E, "y"), (D + "let s : S := ⟨a, {}⟩; put s.l 94\n" + E, "y"), (D + "let s : S := { n := 1, l := {} }; s.l\n".replace("{ n", "{{ n").replace("} }", "} }}").replace("{{", "{").replace("}}", "}") + E, "y"),
             (H + "def g : Nat → UInt64 → UInt64 → Bytes → Bytes\n  | 0, a, b, y => y\n  | n + 1, a, b, y => g n b (a + 1) ({})\n" + IN + "g 2 a b (put [] 1)\n", "y")]
        if kind == "build": P += [(D + "{} ++ [93]\n" + E, "y"), (D + "[92] ++ {}\n" + E, "y"), (D + "91 :: {}\n" + E, "y"), (D + "let r := y ++ {}; r\n" + E, "y"), (H + "def g (a : UInt64) : List UInt8 → List UInt8\n  | [] => [90]\n  | b :: t => {}\n".replace("{}", "let b := b.toUInt64; {}") + IN + "g a i\n", "g a t"), (H + "def g (a : UInt64) (x : List UInt8) : List UInt8 := match x with\n  | [] => {}\n  | c :: t => c :: g (a + 1) t\n".replace("{}", "let b := a * 3; {}") + IN + "g a i\n", "[89]")]
        return P
    R = "UInt64" if kind == "word" else "Bool"; H = "structure S where\n  n : UInt64\n  c : " + R + "\ndef f (x : UInt64) : UInt64 := x * 3 + 1\ndef h (c : Bool) : UInt64 := if c then 5 else 6\n"; X = "put (put [] r) (r >>> 8)\n" if kind == "word" else "put [] (h r)\n"; E = IN + ("let r := g a b (a + 2); " if kind == "word" else "let r := g a b (b < 9); ") + X; Y = "UInt64" if kind == "word" else "Bool"; D = H + f"def g (a b : UInt64) (y : {Y}) : {R} := "; k = "f" if kind == "word" else "!"
    if kind == "prop":
        D = H + "def g (a b : UInt64) (y : UInt64) : Bool := "; E = E.replace("(b < 9)", "(a + 2)"); return [(D + p + "\n" + E, "y") for p in ("if {} then true else false", "if ({}) then true else false", "(if {} then 1 else 2) == 1", "let c := if {} then a else 9; c == 9", "if a < 9 then (if {} then true else false) else y == 3", "if {} then if b < 3 then true else false else false")]
    return [(D + p + "\n" + E, "y") for p in ("{}", "let r := {}; r", f"let r := {{}}; {'r * 7 - a' if kind == 'word' else 'r == y'}", "let y := y; {}", f"{k}({{}})".replace("f(", "f ("), "if a < 6 then {} else y", "if 6 < a then y else {}", "match b with | 3 => y | _ => {}", "match b with | 0 => {} | _ => y", "let s : S := ⟨a, {}⟩; s.c", "let s : S := { n := a, c := {} }; s.c", "let s : S := { n := a, c := y }; let s : S := { s with c := {} }; s.c", "let (r, u) := ({}, a); r", "let (u, r) := (a, {}); r") + (("{} - 88", "87 - {}", "{} * 86", "85 * {}", "f {}", "{} |> f", "f <| {}", "max a {}", "~~~{}", "(if {} < 40 then 1 else 2)", "rd (put (put [] a) b) {}", "len (put [] {})") if kind == "word" else ("{} && y", "y || {}", "!{}", "{} == y", "if {} then a < 3 else b < 3", "h {} == 5", "a < 7 && {}"))]
def programs(kind, ops):
    P = {}
    for n in range(ops + 1):
        for j, t in enumerate(trees(kind, n)):
            L = places(kind)
            for i, (p, y) in enumerate(L):
                if n == 4 and i != j % len(L): continue
                e = Show(kind, y).go(t, y); P.setdefault(p.replace("{}", e, 1), (e, i))
    return P
if __name__ == "__main__":
    bad = []
    for kind in sys.argv[1:2] or ("word", "bool", "prop", "put", "build"):
        P = programs(kind, int((sys.argv[2:] + ["3"])[0])); L = list(P)[::int((sys.argv[3:] + ["1"])[0])]
        if judge(f"small {kind}", L, [P[t] for t in L]): bad.append(kind)
    print("small: " + ("wrong in " + ", ".join(bad) if bad else "OK")); sys.exit(len(bad) > 0)
