#!/usr/bin/env python3
"""optforms.py [PART [EVERY]] : programs for the forms that the merged compiler (3ead5591) accepts since e3b217c8, each also with lists that the program builds; Lean judges what nano accepts.
pct     `a%b` with every kind of short name, with and without a digit, and the 34 words that Lean ends in `%`, their beginnings, and names one letter off them
typed   `(8 : UInt64)`, `(3 : Nat)`: numbers, types, spacing, in every place of a value, as a counter, as an index of a list
nil     `if c then f x else []`: every kind of branch, both orders, nested, for the words of a list, in a let, a call, a loop; then the list is read, extended, given back
many    110 to 260 matches and structures in one program, with and without lists
As lexgen.py: 0 wrong.  After prep.sh."""
import itertools, random, re, sys
import lexgen as X
from judge import H, comp, judge
G, M = X.G, X.M; L1 = "def lo : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => lo n (a + 1)\n"; IN = "def m (i : List UInt8) : List UInt8 :=\n  let a := rd i 0; let b := rd i 1; "
def out(e): return IN + f"let r := {e}; put (put [] r) (r >>> 8)\n"
def pct():
    W = [w[:-1] for w in open(H + "/tokens_init.txt").read().split("\n") if re.fullmatch(r"[A-Za-z_][\w']*%", w)]; assert len(W) == 34, len(W); r = random.Random(9); A = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_"; D = A + "0123456789'"
    N = dict.fromkeys(list(A) + W + [w[:k] for w in W for k in range(1, len(w))] + [v for w in W for v in X.changed(w, r)] + [w[:k] + c + w[k:] for w in W for k in range(1, len(w) + 1) for c in "17"] + ["".join([r.choice(A)] + [r.choice(D) for _ in range(k)]) for k in (1, 2, 3, 4) for _ in range(400)] + [v + d for v in ("no", "nat", "decl", "type", "bin", "x", "is", "by", "a_", "_a", "a'") for d in ("", "1", "_", "'", "1a", "a1")]); P = {}
    F = [G + "let {w} := a; {w}%b\n" + M, G + "let {w} := a + 7; {w}%3\n" + M, G + "let {w} := a; let b := a + 7; b + {w}%b * 2\n" + M, G + "let {w} := a; {w}%(b + 1)\n" + M, G + "let {w} := a; {w}%{w}\n" + M, G + "let {w} := a; b%{w} + {w} % b\n" + M, "def {w} (x : UInt64) : UInt64 := x + 1\n" + G + "{w} a%b\n" + M, "def g ({w} b : UInt64) : UInt64 := if {w}%2 == 0 then {w}%b else b%{w}\n" + M, "structure Q where\n  {w} : UInt64\n  y : UInt64\n" + G + "let p : Q := ⟨a, b⟩; p.{w}%b\n" + M,
         G + "match a with | 3 => 1 | {w} => {w}%b\n" + M, IN + "let l := put (put [] (a * 300)) b; let {w} := rd l 0; put [] ({w}%7 + rd l ({w}%2))\n", IN + "let {w} := put (put [] (a * 300)) b; put [] (rd {w} (b%2) + len {w}%2)\n", "def f (o : Bytes) ({w} : UInt64) : UInt64 := rd o ({w}%len o) + {w}%3\n" + IN + "put [] (f (put (put [] 300) a) b)\n", L1 + "def l : Nat → UInt64 → Bytes → UInt64\n  | 0, {w}, o => {w}%9 + rd o 0\n  | n + 1, {w}, o => l n ({w}%5 + 1) (put o {w})\n" + out("l 3 a (put [] b)"), G + "let {w} := a; {w} %b + {w}% b\n" + M, G + "let {w} := a; {w}%-b\n" + M, G + "let {w} := a; {w}%~~~b\n" + M]
    for w in N:
        for f in F: P.setdefault(f.replace("{w}", w), w)
    return P
def typed():
    N = "0 1 3 8 255 256 0x10 0b101 1_000 4294967296 18446744073709551615 18446744073709551616 1152921504606846976 08 a (a) b 3+1 a+1 -1 ~~~3 (3) 3.0".split(); T = "UInt64 Nat UInt8 Int Bool Bytes USize".split(); P = {}
    V = [f"({n}{c}{t})" for n in N for t in T for c in (" : ", ":")] + [x.format(t=t) for t in ("UInt64", "Nat") for x in ("((3 : {t}))", "((3) : {t})", "((3 : {t}) : {t})", "(3 : ({t}))", "( 3 : {t} )", "(3\n   : {t})", "(3 : {t} )", "(3 : /- c -/ {t})", "(3 :{t})", "3 : {t}", "(3 : {t}", "(: {t})", "(3 : {t} : {t})", "(3, 4 : {t})", "((3 : {t}), 4).1", "(3 : {t}).toNat", "(3 : {t}) + (4 : {t})", "((3 : {t}) + 4 : {t})")]
    E = ["{v}", "{v} + a", "a + {v}", "a - {v} * 2", "a >>> {v}", "{v} <<< {v}", "a % {v}", "-{v}", "~~~{v}", "max {v} b", "f {v}", "f ({v})", "f {v} + f a", "lo {v} a", "lo ({v}) {v}", "nn {v} a", "let c := {v}; c + b", "let c : UInt64 := {v}; c + b", "let k : Nat := {v}; lo k b", "let k := {v}; lo k b", "if a < {v} then {v} else b", "if {v} == a then 1 else 2", "if {v} < {v} then 1 else 2", "match {v} with | 3 => a | _ => b", "match a with | {v} => 1 | _ => b", "match a with | 3 => {v} | _ => b", "(if a < b then {v} else {v}) + 1", "let c := if a < b then {v} else {v}; c + a", "let c := if a < b then 3 else {v}; c + a", "let (c, d) := ({v}, b); c - d", "({v}, b).1", "a |> f |> max {v}", "f <| {v}",
         "bget (bpush bnew a) {v}", "bget (bpush (bpush bnew {v}) b) 0", "rd (put (put [] a) b) {v}", "rd (put [] {v}) 0", "len (put [] {v}) + {v}", "let o := put (put [] {v}) (a * 300); rd o 0 + rd o {v} * 2", "u (put [] {v}) {v}", "let s : S := ⟨{v}, put [] {v}⟩; s.n + rd s.l {v}", "let s : S := { n := {v}, l := put [] b }; rd s.l 0 - s.n", "lb {v} (put [] {v}) {v}", "let o := if a < b then put [] {v} else []; rd o 0 + {v}", "let c := K.one {v}; match c with | .one x => x | .no => {v}", "match some {v} with | some x => x | none => b"]
    H1 = L1 + "def f (x : UInt64) : UInt64 := x * 3 + 1\ndef nn (k : Nat) (x : UInt64) : UInt64 := if k < 3 then x else x + 1\ndef u (o : Bytes) (x : UInt64) : UInt64 := rd o x + len o\nstructure S where\n  n : UInt64\n  l : Bytes\ninductive K where\n  | no | one (x : UInt64)\ndef lb : Nat → Bytes → UInt64 → UInt64\n  | 0, o, k => k + rd o k + len o\n  | n + 1, o, k => lb n (put o k) (k + (1 : UInt64))\n"
    for v in V:
        big = re.search(r"\d{10}|-1|~~~", v)   # no loop runs that often, in Lean neither
        for e in E:
            if not (big and re.search(r"\blo |\blb ", e)): P.setdefault(H1 + out(e.replace("{v}", v)), (e, v))
        P.setdefault(f"def g (a b : UInt64) : UInt64 := {v}\n" + M, v); P.setdefault(f"def z : Nat := {v}\n" + (out("a") if big else L1 + out("lo z a")), v); P.setdefault(f"def z : UInt64 := {v}\n" + out("z + a"), v)
    return P
def nil():
    T = ("Bytes", "List UInt8", "Buf"); C = "a < b|a == 3 && b < 9|rd i 2 < 5|len i < 3|true|!(a == b)|rd q 0 < b".split("|"); P = {}
    B = "[]|bnew|q|mk a b|put [] a|put q 511|mk a b |> idb|idb q|i|s.l|(q)|([])|(mk a b)|lp 2 [] a|(if b < 7 then [] else q)|if b < 7 then q else []|if b < 7 then mk b a else mk a b|let w := put [] 7; w|match a with | 3 => q | _ => mk a b|(p2 a b).1|bpush bnew a|[a]|3|f a".split("|")
    U = ["put (put [] (rd g 0)) (len g)", "g", "put g 3", "put (put g 300) (rd g 1 >>> 1)", "let h := put g 7; put h (rd g 0)", "put [] (lb 3 g a)", "lp 3 g a", "if len g < 1 then put [] 9 else g", "let s2 : S := ⟨3, g⟩; put s2.l (rd s2.l 0)", "put [] (rd g 0 + rd q 0)", "let h := if b < 3 then g else []; put h (len h)", "put [] (two g q)"]
    for (t, c, x, y), k in itertools.product(itertools.product(T[:2], C, B, B), range(3)):
        r = random.Random(f"{t}{c}{x}{y}{k}"); H1 = f"structure S where\n  n : UInt64\n  l : {t}\ndef mk (a b : UInt64) : {t} := put (put (put [] (a + 256)) (b * 257)) 65535\ndef idb (o : {t}) : {t} := o\ndef p2 (a b : UInt64) : {t} × UInt64 := (mk a b, 3)\ndef f (x : UInt64) : UInt64 := x + 1\ndef two (x y : Bytes) : UInt64 := rd x 0 * 2 + len y\ndef lp : Nat → Bytes → UInt64 → {t}\n  | 0, o, _ => o\n  | n + 1, o, a => lp n (put o (a * 300 + 511)) (a + 1)\ndef lb : Nat → Bytes → UInt64 → UInt64\n  | 0, o, k => k + len o\n  | n + 1, o, k =>\n    let g := if k % 2 == 0 then put o k else []\n    lb n g (k + rd g 0 + 1)\n"
        D = IN + "let q := put (put [] 1023) (a ||| 512); let s : S := ⟨5, mk b a⟩; "; v = f"if {c} then {x} else {y}"; u = r.choice(U)
        if k == 0: P.setdefault(H1 + D + f"let g := {v}; {u}\n", (c, x, y, u))
        elif k == 1: P.setdefault(H1 + D + r.choice([f"let g : {t} := {v}; {u}\n", f"let g := mk a b; let g := {v}; {u}\n", f"put [] (two ({v}) q)\n", f"put ({v}) 7\n", f"idb ({v})\n", f"{v}\n", f"let (g, e) := ({v}, a); put g e\n", f"let s : S := ⟨a, {v}⟩; put s.l s.n\n", f"let s : S := {{ s with l := {v} }}; put s.l s.n\n"]), (c, x, y, k))
        else: w = v.replace("rd i 2", "rd q 1").replace("len i", "len q"); P.setdefault(H1 + f"def h (s : S) (q : {t}) (a b : UInt64) : {t} :=\n  let g := {w}\n  {u}\ndef hl : Nat → S → {t} → UInt64 → UInt64 → {t}\n  | 0, _, q, _, _ => q\n  | n + 1, s, q, a, b => hl n s (h s (put q a) a b) (a + 3) b\n" + D + r.choice(["h s q a b", "hl 5 s q a b", "hl 2 s [] a b", "let z := h s q b a; put z (rd (h s z a b) 0)"]) + "\n", (c, x, y, u, "def"))
    return P
def many():
    P = {}
    for n in (30, 60, 101, 110, 150, 200, 260):
        for k in range(12):
            r = random.Random(n * 100 + k); L = k % 3; s = "inductive C where\n  | red | green | blue\n" if k % 2 else ""; b = []; pre = "a"
            for j in range(n):
                z = r.randrange(5 if L else 3); q = r.randrange(9)
                if z == 0: s += f"def f{j} (x : UInt64) : UInt64 := match x with | {q} => x + {j} | {q + 1} | 200 => {j} | _ => x * 3\n"; b.append(f"f{j} r")
                elif z == 1: s += f"structure S{j} where\n  x : UInt64\n  y : UInt64\ndef f{j} (a : UInt64) : UInt64 := let p : S{j} := ⟨a, {j}⟩; let q : S{j} := {{ p with x := a + 1 }}; q.x * 2 - p.y\n"; b.append(f"f{j} r")
                elif z == 2: s += f"def f{j} (x : UInt64) : UInt64 := if x % 2 == 0 then (match x >>> 1 with | {q} => 1 | y => y) else x%{q + 1}\n"; b.append(f"f{j} r")
                elif z == 3: s += f"structure S{j} where\n  l : Bytes\n  y : UInt64\ndef f{j} (a : UInt64) : UInt64 := let p : S{j} := ⟨put (put [] a) 300, {j}⟩; match rd p.l 0 with | {q} => p.y | _ => rd p.l 1 + a\n"; b.append(f"f{j} r")
                else: s += f"def f{j} (o : Bytes) (x : UInt64) : UInt64 := let g := if x < {q * 9} then put o x else []; match len g with | 0 => x + 1 | _ => rd g 0 + (3 : UInt64)\n"; b.append(f"f{j} (put [] r) r")
            for w in ("lets", "loop"):
                if w == "lets": t = s + IN + "let r := a; " + "".join(f"let r := {e}; " for e in b) + "put (put [] r) (r >>> 8)\n"
                else: t = s + "def go : Nat → UInt64 → UInt64\n  | 0, r => r\n  | n + 1, r =>\n" + "".join(f"    let r := {e}\n" for e in b) + "    go n r\n" + out("go 80 (a + b)")
                P[t] = (n, k, w)
    return P
if __name__ == "__main__":
    bad = []
    for f in sys.argv[1:2] or ("pct", "typed", "nil", "many"):
        P = globals()[f](); L = list(P)[::int(sys.argv[2]) if sys.argv[2:] else 1]
        if judge(f, L, [P[t] for t in L]): bad.append(f)
    print("optforms: " + ("wrong in " + ", ".join(bad) if bad else "OK")); sys.exit(len(bad) > 0)
