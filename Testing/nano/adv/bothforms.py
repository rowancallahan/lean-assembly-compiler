#!/usr/bin/env python3
"""bothforms.py [PART [EVERY]] : programs with a text AND a def over a list (textforms.py and listforms.py have one of them only): the list stage also reads the hidden defs of the texts.
pool   a def over a list with texts in its arms, a String parameter before and behind the list, `'a'` compared with `b.toUInt64`, its call as an argument of `puts`, a loop and a structure beside it; in sections, namespaces, behind enums, with Bool and Option
base   the rich programs of textforms with a def over a list added in front, behind, and called; those of listforms with a text added
muts, stray   every token changed, and stray words in front of every token, on programs that have both
As lexgen.py: 0 wrong.  After prep.sh."""
import itertools, random, re, sys
import listforms as L
import textforms as T
from judge import judge
IN = L.IN; W = sorted(set(L.W) | set(T.W)); wrap = lambda t, w: (L.wrap if w in L.W else T.wrap)(t, w)
H = "structure S where\n  n : UInt64\n  s : String\ninductive C where\n  | red | green\ninductive E where\n  | no | t (z : String)\ndef cnt : List UInt8 → UInt64\n  | [] => 0\n  | _ :: t => 1 + cnt t\ndef nm (k : UInt64) : String := match k with | 0 => \"zero\" | 1 => \"b :: t\" | _ => \"\"\n"
def pool():
    P = {}; TX = ['"ab"', '""', '"::"', '"| [] => 0"', "s", "(nm b.toUInt64)", '(if b.toUInt64 == \'a\'.val.toUInt64 then "x" else s)', "p.s", "(w t)"]
    # nano takes no `Bytes` in front of the input
    F = [("def f : String → List UInt8 → Bytes → Bytes\n  | s, [], o => {z}\n  | s, b :: t, o => {c}\n", "f s t {o}", 'f {x} i []'), ("def f (x : List UInt8) (s : String) (o : Bytes) : Bytes := match x with\n  | [] => {z}\n  | b :: t => {c}\n", "f t s {o}", "f i {x} []"), ("def f (s : String) (x : List UInt8) (o : Bytes) : Bytes := match x with\n  | b :: t => {c}\n  | [] => {z}\n", "f s t {o}", "f {x} i []"),
         ("def f : List UInt8 → String → Bytes → Bytes\n  | b :: t, s, o => {c}\n  | [], s, o => {z}\n", "f t s {o}", "f i {x} []"), ("def f (k : UInt64) (s : String) (x : List UInt8) (o : Bytes) : List UInt8 := match x with\n  | [] => {z}\n  | b :: t => {c}\n", "f (k + 1) s t {o}", "f 1 {x} i (put [] a)")]
    Z = ["o", "puts o s", 'puts o "end"', "puts (puts o s) (nm 0)"]
    C = ["puts ({r}) {t}", "{r:puts o {t}}", "if b.toUInt64 == 'a'.val.toUInt64 then puts o {t} else {r}", "match b.toUInt64 with | 5 => puts o {t} | _ => {r}", "let o := puts o {t}; {r}", "if b.toUInt64 < '\\n'.val.toUInt64 then {r} else puts ({r}) {t}", "put (puts o {t}) (b.toUInt64 + cnt t)", "let v := {t}; let o := {r}; puts o v", "let p : S := ⟨b.toUInt64, {t}⟩; puts (put o p.n) p.s", "let q : E := if a0 == 1 then .no else .t {t}; match q with | .no => o | .t z => puts o z", "puts o {t} |> pt", "{r}"]
    for (d, rec, call), z, c, t in itertools.product(F, Z, C, TX):
        r = random.Random(f"{d}{z}{c}{t}"); c = c.replace("{r:puts o {t}}", rec.replace("{o}", f"(puts o {t})")).replace("{r}", rec.replace("{o}", "o")).replace("{t}", t).replace("a0", "b.toUInt64"); z1 = z
        if "p.s" in c and "let p" not in c: c = "let p : S := ⟨1, s⟩; " + c
        x = r.choice(['"ess"', "(nm a)", 'q.s', '(if a < b then "l" else "ge")', '""']); m = "let q : S := ⟨a, \"field\"⟩; " if x == "q.s" else ""
        P.setdefault(wrap(H + "def pt (o : Bytes) : Bytes := put o 7\n" + ("def w : List UInt8 → String\n  | [] => \"nil\"\n  | b :: _ => nm b.toUInt64\n" if "(w t)" in c else "") + d.replace("{z}", z1).replace("{c}", c) + "def m (i : List UInt8) : List UInt8 :=\n  let a := rd i 0; let b := rd i 1; " + m + r.choice(["{}", "puts ({}) \"tail\"", "let o := {}; put o (len o)", "let o := {}; put (puts o (nm b)) (cnt i)"]).replace("{}", call.replace("{x}", x)) + "\n", r.choice(W)), (d[:40], z, c, t, x))
    for d in ("def f : List UInt8 → String\n  | [] => \"nil\"\n  | b :: t => if b.toUInt64 < 'c'.val.toUInt64 then f t else \"cons\"\n", "def f (s : String) (x : List UInt8) : String := match x with\n  | [] => s\n  | b :: t => f (if b.toUInt64 == 5 then \"five\" else s) t\n", "def f : List UInt8 → Option String\n  | [] => none\n  | b :: t => if b.toUInt64 == 9 then some \"nine\" else f t\n", "def f : List UInt8 → E\n  | [] => .no\n  | b :: t => .t \"e\"\n", "def f : List UInt8 → S\n  | [] => ⟨0, \"s0\"⟩\n  | b :: t => let p := f t; { p with n := p.n + b.toUInt64 }\n", "def f : List UInt8 → Bool\n  | [] => true\n  | b :: t => b.toUInt64 == 'a'.val.toUInt64 || f t\n", "def f : List UInt8 → UInt64\n  | [] => 'z'.val.toUInt64\n  | b :: t => b.toUInt64 - ' '.val.toUInt64 + f t\n", "def f (n : Nat) : List UInt8 → UInt64\n  | [] => match n with | 0 => 1 | _ => 2\n  | b :: t => f n t\n"):
        for u in ("puts [] (f i)", "puts [] (f \"ab\" i)", "match f i with | none => puts [] \"-\" | some s => puts [] s", "match f i with | .no => [] | .t s => puts [] s", "let p := f i; puts (put [] p.n) p.s", "puts [] (if f i then \"yes\" else \"no\")", "puts (put [] (f i)) \"x\"", "let s := f i; puts (puts [] s) s", "puts [] (f 'a'.toNat i)", "put (puts [] \"::\") (f 'b'.toNat i)"):
            for w in W: P.setdefault(wrap(H + d + "def m (i : List UInt8) : List UInt8 :=\n  let a := rd i 0; " + u + "\n", w), (d, u, w))
    return P
CNT = "def cnt2 : List UInt8 → UInt64\n  | [] => 0\n  | _ :: t => 1 + cnt2 t\n"; TXT = "def tx2 (o : Bytes) (s : String) : Bytes := puts (puts o s) \"| [] => b :: t\"\n"
def mix(b, d):
    """the def d in different places of the program b (texts keep their spaces)"""
    c = [m.start() for m in re.finditer(r"(?m)^(?:def|private def|structure|inductive|section|/--)", b)]; o = [b[:i] + d + b[i:] for i in c if not re.search(r"(?m)^(?:@\[inline\]|/--.*)\n\Z", b[:i])]; return o
def bases(): return [t for b in T.BASE for t in mix(b, CNT)] + [t for b in L.BASE for t in mix(b, TXT)]
def base():
    P = {}
    for t in bases():
        P[t] = "added"
        if "cnt2" in t:
            P[re.sub(r"\brd i 1\b", "cnt2 i", t)] = "called"; P[re.sub(r"\brd i 0\b", "(cnt2 i)", t)] = "called 0"
        else: P[re.sub(r"(?m)^(  .*\bput \(put \[\] )(\w+)\)", r"\1\2)", t)] = "same"
        for w in W:
            if "namespace" not in t and "section" not in t: P[wrap(t, w)] = w
    return P
def both(): B = [b for b in bases() if len(b) < 700]; return random.Random(8).sample(B, min(8, len(B)))
def muts():
    S = T.BASE
    try: T.BASE = both(); P = T.muts(); return {p: P[p] for p in list(P)[::2]}
    finally: T.BASE = S
def stray():
    S = T.BASE
    try: T.BASE = both(); return T.stray()
    finally: T.BASE = S
if __name__ == "__main__":
    bad = []
    for f in sys.argv[1:2] or ("pool", "base", "muts", "stray"):
        P = globals()[f](); A = list(P)[::int(sys.argv[2]) if sys.argv[2:] else 1]
        if judge(f"both {f}", A, [P[t] for t in A]): bad.append(f)
    print("bothforms: " + ("wrong in " + ", ".join(bad) if bad else "OK")); sys.exit(len(bad) > 0)
