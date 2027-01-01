#!/usr/bin/env python3
"""textforms.py [PART [EVERY]] : programs for the compiler that knows texts (`puts o "abc"`, `'a'.toNat`, `'a'.val.toUInt64`); Lean judges what nano accepts.
chars   every byte 0 to 127, every escape `\\\\X`, `\\\\xHH`, `\\\\u..`, some above 127, inside a text, alone, as a character of both kinds
length  texts of 0 to 100, 255, 256, 1,000, 60,000 bytes; 1 to 70 texts in one program, equal and different ones; written behind a list whose length is not a multiple of 8
place   a text in every place of a value, of a type, of a pattern, with and without `Option`, `Bool`, enums, structures, sections, namespaces, loops
border  a text or a character next to every token without a space, at the start of a line, in and beside comments, comment signs and quotes in a text
names   the program's own names like the hidden ones: b w T i p, puts, String, Char, val, toNat, in every declaring place
muts    every token of rich programs left out, doubled, exchanged with the next, and every word of nano and of the texts in its place and in front of it
stray   one or two words in front of every token (lexgen.every on these programs)
As lexgen.py: 0 wrong.  After prep.sh; Pre.lean needs `puts`."""
import itertools, random, re, sys
import lexgen as X
from judge import judge
IN = "def m (i : List UInt8) : List UInt8 :=\n  let a := rd i 0; let b := rd i 1; "
HEAD = "structure S where\n  n : UInt64\n  s : String\ninductive C where\n  | red | green (x : UInt64)\ninductive E where\n  | u | v\nderiving DecidableEq\ndef f0 (x : UInt64) : UInt64 := x * 3 + 1\ndef q9 (o : Bytes) (s : String) : Bytes := puts (puts o s) s\ndef lp : Nat → Bytes → String → Bytes\n  | 0, o, _ => o\n  | n + 1, o, s => lp n (puts o s) s\n"
def wrap(t, w):
    d, m = t.split("def m (", 1)
    return {"": t, "section": "section\n" + d + "end\ndef m (" + m, "namespace": "namespace Nn7\n" + t + "end Nn7\n", "namespace section": "namespace Nn7\nsection\n" + d + "end\ndef m (" + m + "end Nn7\n", "true": "def uu (x : UInt64) : UInt64 := if true then x else 1\n" + t, "Option": "def ov (x : Option UInt64) : UInt64 := match x with | some y => y | none => 2\n" + t, "doc": "/-- a \"doc\" 'x' -/\n" + t}[w]
W = ("", "section", "namespace", "namespace section", "true", "Option", "doc")
def chars():
    P = {}; C = [chr(k) for k in range(128)] + list("äéß€😀\u00a0\u2028") + ["\\" + chr(k) for k in range(128)] + [f"\\x{h}" for k in range(256) for h in {f"{k:02x}", f"{k:02X}"}] + ["\\x", "\\x4", "\\xg0", "\\x0g", "\\u", "\\u0041", "\\u00e4", "\\u41", "\\u{41}", "\\U0041", "\\0", "\\00", "\\x414", "\\\\n", "\\\\", "\\\\\\", "\\\"\\\"", "''", "\"\"", "\\\n  b", "\\\n", "\n", "\r\n", "\t", "ab", ""]
    for c in C:
        for s in (c, "x" + c, c + "y", "1234567" + c, "12345678" + c, "1234567" + c + "9", c * 3): P[IN + f'puts [] "{s}"\n'] = (c, "text")
        P[IN + f'let o := puts [] "{c}"; put o (len o)\n'] = (c, "len")
        for e in (".toNat", ".val.toUInt64", ".val", "", ".toNat.toUInt64", ".val.toNat", ".toUInt8", ".val.toUInt64.toNat"):
            P[IN + f"put [] ('{c}'{e})\n"] = (c, "char", e); P[f"def k (n : Nat) : UInt64 := match n with | 0 => 1 | _ => 2\n" + IN + f"put [] (k '{c}'{e})\n"] = (c, "nat", e); P[IN + f"if a == '{c}'{e} then i else put [] ('{c}'{e} + 1)\n"] = (c, "cmp", e)
    return P
def length():
    P = {}; r = random.Random(1); A = "abcdefghijklmnopqrstuvwxyz ABC{}()[]:=|0123456789"
    for n in [*range(101), 127, 128, 129, 255, 256, 257, 1000, 4096, 10000, 60000]:
        s = "".join(r.choice(A) for _ in range(n)); z = "\\x7f" * (n % 40) + s[:n - n % 40]
        for t in (s, z):
            for e in ('puts [] "{}"', 'puts (put [] a) "{}"', 'let o := puts (puts (put (put [] a) b) "{}") "."; put o (len o)'): P[IN + e.replace("{}", t) + "\n"] = (n, e)
    for n in [*range(1, 10), 30, 31, 32, 60, 61, 62, 63, 64, 70, 120, 200]:
        for k, T in enumerate((["ab"] * n, [f"t{j}" for j in range(n)], [""] * n, ["".join(r.choice(A) for _ in range(r.randrange(40))) for _ in range(n)])):
            P[IN + "let o := put [] a; " + "".join(f'let o := puts o "{t}"; ' for t in T) + "o\n"] = (n, k, "lets")
            P["".join(f'def d{j} (o : Bytes) : Bytes := puts o "{t}"\n' for j, t in enumerate(T)) + IN + "let o := put [] a; " + "".join(f"let o := d{j} o; " for j in range(n)) + "o\n"] = (n, k, "defs")
            P[HEAD + "def w (k : UInt64) : String := match k with " + "".join(f'| {j} => "{t}" ' for j, t in enumerate(T[:-1])) + f'| _ => "{T[-1]}"\n' + IN + "puts (puts [] (w a)) (w b)\n"] = (n, k, "match")
            for w in W: P[wrap(HEAD + IN + "let s : S := ⟨a, \"" + T[0] + "\"⟩; let o := puts [] s.s; " + "".join(f'let o := puts o "{t}"; ' for t in T[1:]) + "o\n", w)] = (n, k, "struct", w)
    return P
def place():
    T = ['"ab"', '""', "s", '(if a < b then "x" else "yz")', '(w a)', "p.s", '("q")', '(match a with | 3 => "3" | _ => "other")', '("ab" : String)', "('a')", "3", "[]"]
    E = ["puts [] {}", "puts (put [] a) {}", "puts i {}", "puts (puts [] {}) {}", "let t := {}; puts [] t", "let t : String := {}; puts (puts [] t) t", "let t := if a < b then {} else {}; puts [] t", "if a < b then puts [] {} else puts (put [] 1) {}", "match a with | 3 => puts [] {} | _ => puts [] \"n\"", "{} |> puts []", "puts [] <| {}", "puts <| [] <| {}", "[] |> puts <| {}", "let q : S := ⟨a, {}⟩; puts (put [] q.n) q.s", "let q : S := { n := a, s := {} }; let q : S := { q with s := {} }; puts [] q.s", "let q : S := { p with n := 3 }; puts [] q.s", "let t : Option String := some {}; match t with | none => [] | some s => puts [] s", "let t := some {}; match t with | none => [] | some z => puts [] z", "match some {} with | none => [] | some z => puts [] z", "q9 [] {}", "lp 3 [] {}", "lp 9 (puts [] {}) {}", "let o := lp 2 (put [] 300) {}; put o (len o)",
         "match {} with | \"ab\" => [] | _ => i", "if {} == {} then i else []", "if {} = {} then i else []", "if {} ≠ \"\" then i else []", "puts [] ({} ++ {})", "put [] {}.length", "{}.toUTF8", "let (c, d) := ({}, a); puts [] c", "let t := [{}]; i", "puts {}", "puts {} []", "let g := puts []; g {}", "let o := {}; o", "put [] {}", "let t := {}; let t := {}; puts [] t", "let t := {}; let u := t; puts (puts [] u) t", "put (puts (put [] 1) {}) 2", "let o := puts [] {}; let r := rd o 0; put (put o r) (rd o 1)", "let c : D := .t {}; match c with | .no => [] | .t z => puts [] z", "puts [] (h {} {} a)", "let o := bnew; puts o {}", "puts bnew {}", "let o : Bytes := puts [] {}; put o 1", "let z := len (puts [] {}); put [] z", "puts [] (w (len (puts [] {})))", "{}", "let c := ({}); puts [] c", "puts ([]) ({})", "(puts [] {})", "let o := if a < b then puts [] {} else []; puts o {}", "puts [] {}.1", "puts [] (id {})", "puts [] {} 3", "String.toUTF8 {}", "puts [] (max {} {})"]
    H = HEAD + "inductive D where\n  | no | t (z : String)\ndef w (k : UInt64) : String := match k with | 0 => \"zero\" | 1 | 2 => \"few\" | _ => \"\\\"many\\\"\"\ndef h (s t : String) (k : UInt64) : String := if k < 5 then s else t\n"; P = {}; r = random.Random(2)
    for e in E:
        for t in T:
            for w in r.sample(W, 3): P.setdefault(wrap(H + IN + 'let s := "ess"; let p : S := ⟨b, "pes"⟩; ' + e.replace("{}", t) + "\n", w), (e, t, w)); P.setdefault(wrap(H + IN + 'let s := "ess"; let p : S := ⟨b, "pes"⟩; ' + "".join(x + (r.choice(T[:8]) if j < e.count("{}") else "") for j, x in enumerate(e.split("{}"))) + "\n", w), (e, "mixed", w))
    for ty in ("String", "Char", "Option String", "String × UInt64", "List String", "(String)", "String → String", "Bytes"):   # as a type
        for d in ("def g (s : {}) : UInt64 := 1\n", "def g (a : UInt64) (s t : {}) : {} := if a < 3 then s else t\n", "structure G where\n  s : {}\n  t : {}\n", "structure G where\n  s : {}\nderiving DecidableEq\n", "inductive G where\n  | x (s : {}) | y\n", "inductive G where\n  | x (s : {}) | y\nderiving DecidableEq\n", "def g : Nat → {} → UInt64\n  | 0, s => 1\n  | n + 1, s => g n s\n", "def g : {} := \"abc\"\n", "def g : {} := 'a'\n", "def g (s : {}) : Bool := s == s\n", "def g (s : {}) : {} := s\n"):
            for w in W: P.setdefault(wrap(d.replace("{}", ty) + IN + "i\n", w), (d, ty, w)); P.setdefault(wrap(d.replace("{}", ty) + IN + 'puts [] "a"\n', w), (d, ty, w, "used"))
    for d in ("def puts (o : Bytes) (s : UInt64) : Bytes := put o s\n", "def g (puts : UInt64) : UInt64 := puts\n", "def g : String := \"abc\"\n", "def g (o : Bytes) (s : String) : Bytes := o\n", "def g (o : List UInt8) (s : String) : List UInt8 := puts o s\n", "def g (o : List UInt8) (s : String) : Bytes := puts o s\n", "def g (o : Bytes) (s : String) : List UInt8 := puts o s\n"):
        for e in ("i", 'g i "a"', 'g [] "a"', "g [] g", "puts [] g", 'puts i "a"', 'puts (g i "x") "a"', 'g (puts [] "x") "a"'):
            for w in W: P.setdefault(wrap(d + IN + e + "\n", w), (d, e, w))
    return P
def border():
    P = {}; T = ["\"ab\"", "'a'.toNat", "'a'.val.toUInt64", "\"\"", "'\"'.val.toUInt64", "'\\''.val.toUInt64", "\"'\"", "\"--\"", "\"/-\"", "\"-/\"", "\"\\\"\"", "\"def x := 1\"", "\"\\\\\"", "\"'a'\"", "' '.val.toUInt64"]
    N = X.OWN + ["puts", "\"b\"", "'b'", "'", "\"", "--c\n", "/- c -/", "/- \" -/", "-- \"\n", "/- ' -/", "/- \"-/\" -/", "/-- \" -/", "\n", "\n  ", "\n    ", "\t", "\r\n", "x'", "x\"", "r", "s!", "r#", "f!", "m!", "\\", "`", "@", "#", "_", "1", "0x", "'a", "a'", "a''", "''", ".", "..", "?", "!"]; F = ["let o := puts [] {}; o", "let c := {}; put [] c", "let c := {}; puts [] c", "put [] ({} + 1)", "puts [] (if a < b then {} else {})"]
    for t in T:
        for f in F:
            for n in N:
                for y in (n + t, t + n, n + t + n, t + " " + n, n + " " + t): P.setdefault(IN + f.replace("{}", y) + "\n", (t, f, n))
        for g in ("let s :=\n  {}\n  puts [] s", "let s :=\n{}\n  puts [] s", "let s := if a < b then\n    {}\n  else\n    {}\n  puts [] s", "let s := if a < b then {}\n    else {}\n  puts [] s", "match a with\n  | 3 =>\n    puts [] {}\n  | _ =>\n    puts []\n      {}", "puts\n    []\n    {}", "puts\n  []\n  {}", "puts []\n{}", "let s := {} -- {}\n  puts [] s", "let s := {} /- {} -/\n  puts [] s", "let s := {}; -- \"\n  puts [] s", "/- {} -/ let s := {}; puts [] s", "let s := {}\n  let t := {}\n  puts (puts [] t) s", "let s := {}\n   puts [] s", "let s := {}\n puts [] s"):
            for x in ("", "a"): P.setdefault(IN.replace("  let a", "\n  let a") + g.replace("{}", t) + ("" if x else "\n"), (t, g, x)); P.setdefault("/-- " + t + " -/\ndef g : UInt64 := 1\n-- " + t + "\n/- " + t + " -/\n" + IN + g.replace("{}", t) + "\n", ("com", t, g))
    return P
def names():
    P = {}; N = "b w T i p puts String Char val toNat toUInt64 s o a n str char Str string b1 w1 T1 Text strs putss Puts put toUTF8 append length mk data toList some none red x".split() + X.CMP[::7]
    F = ["def {n} (x : UInt64) : UInt64 := x + 1\n" + IN + 'let o := puts [] "abc"; put o ({n} 3)\n', "def {n} (o : Bytes) (s : String) : Bytes := puts o s\n" + IN + '{n} [] "abc"\n', "def {n} : String := \"abc\"\n" + IN + "puts [] {n}\n", "def g (o : Bytes) ({n} : String) : Bytes := puts o {n}\n" + IN + 'g [] "abc"\n', "def g ({n} : Bytes) (s : String) : Bytes := puts {n} s\n" + IN + 'g [] "abc"\n', "structure {n} where\n  z : String\n" + IN + 'let q : {n} := ⟨"abc"⟩; puts [] q.z\n', "structure Z where\n  {n} : String\n  c : UInt64\n" + IN + 'let q : Z := ⟨"abc", \'a\'.val.toUInt64⟩; puts (put [] q.c) q.{n}\n', "inductive {n} where\n  | r | h\n" + IN + 'let q : {n} := .h; match q with | .r => i | .h => puts [] "abc"\n',
         "inductive Z where\n  | {n} | h (z : String)\n" + IN + 'let q : Z := if a < 3 then .{n} else .h "abc"; match q with | .{n} => i | .h z => puts [] z\n', "inductive Z where\n  | r | h ({n} : String)\n" + IN + 'let q : Z := .h "abc"; match q with | .r => i | .h {n} => puts [] {n}\n', IN + 'let {n} := "abc"; puts [] {n}\n', IN + 'match some "abc" with | some {n} => puts [] {n} | none => i\n', "namespace {n}\n" + IN + 'puts [] "abc"\nend {n}\n', "def g : Nat → Bytes → String → Bytes\n  | 0, {n}, s => {n}\n  | n + 1, {n}, s => g n (puts {n} s) s\n" + IN + 'g 2 [] "abc"\n']
    for n in dict.fromkeys(N):
        for f in F: [P.setdefault(wrap(f.replace("{n}", n), w), (f[:30], n, w)) for w in (("", "true", "section") if "namespace" not in f else ("", "true"))]
    return P
BASE = [HEAD + IN + 'let s := "ab"; let o := q9 [] s; puts (lp 2 o "xyz") (if a < b then "less\\n" else "")\n',
 "inductive E where\n  | u | v\ndef w (e : E) (k : UInt64) : String := match e with\n  | .u => \"you\"\n  | .v => if k == 'a'.val.toUInt64 then \"-- a\" else \"\\\"\\\\\"\n" + IN + "puts (puts (put [] a) (w .u b)) (w .v a) -- \"end\"\n",
 "structure S where\n  n : UInt64\n  s : String\nsection\ndef g (p : S) (o : Bytes) : Bytes :=\n  let o := puts o p.s\n  let o := puts o \" = \"\n  put o p.n\nend\n" + IN + 'let p : S := { n := a, s := "twelve bytes" }\n  g { p with s := "0123456789" } (g p [])\n',
 "namespace Nn7\ninductive D where\n  | no | t (z : String)\ndef g (d : D) (o : Bytes) : Bytes := match d with | .no => o | .t z => puts o z\n" + IN + 'let d : D := if a < 3 then .no else .t "tee"; g d (put [] \'\\n\'.val.toUInt64)\nend Nn7\n',
 "def g (x : Option String) (y : Bool) : String := match x with | none => if y then \"yes\" else \"no\" | some s => s\ndef h (k : Nat) (o : Bytes) : Bytes := match k with | 0 => o | _ => puts o \"k\"\n" + IN + "h 'a'.toNat (puts (puts [] (g none (a == b))) (g (some \"ome\") true))\n",
 "/-- \"doc\" -/\n@[inline]\nprivate def g : Nat → Bytes → Bytes\n  | 0, o => o\n  | n + 1, o => g n (puts o \"/- -/\")\n" + IN + '"tail" |> puts (g (len\' i) [])\n']
TOK = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])\'|' + X.TOK.pattern, re.S)
def muts():
    P = {}; O = X.OWN + ['"ab"', '""', "'a'", "'a'.toNat", "'a'.val.toUInt64", "puts", "String", "Char", "s", "o", ".val", ".toNat", ".toUInt64", "++", "\"", "'", ".length", "String.mk", "88", "89", "122"]
    for k, b in enumerate(BASE):
        B = list(TOK.finditer(b))
        for i, x in enumerate(B):
            a, z = x.span(); P.setdefault(b[:a] + b[z:], (k, x[0], "left out")); P.setdefault(b[:z] + " " + b[a:], (k, x[0], "doubled"))
            for w in O: P.setdefault(b[:a] + w + b[z:], (k, x[0], w)); P.setdefault(b[:a] + w + " " + b[a:], (k, "in front of", x[0], w)); P.setdefault(b[:a] + w + b[a:], (k, "touching", x[0], w))
            if i + 1 < len(B): y = B[i + 1]; P.setdefault(b[:a] + y[0] + " " + x[0] + b[y.end():], (k, x[0], y[0], "exchanged")); P.setdefault(b[:z] + b[y.start():], (k, x[0], y[0], "no space"))
    return P
def stray():
    S = X.RICH, X.body
    try:
        X.RICH, X.body = BASE, lambda t: list(TOK.finditer(t)); P = X.every()
        for b in BASE:
            for x in TOK.finditer(b): a = x.start(); [P.setdefault(b[:a] + w + " " + b[a:], (x[0], w)) for w in ('"ab"', "'a'.toNat", '"ab" "cd"', '"ab" Bool', 'Bool "ab"', "String", "String Bool", "puts", 'puts "ab"', 'foo "ab"', '"ab" foo')]
        return P
    finally: X.RICH, X.body = S
if __name__ == "__main__":
    bad = []
    for f in sys.argv[1:2] or ("chars", "length", "place", "border", "names", "muts", "stray"):
        P = globals()[f](); L = list(P)[::int(sys.argv[2]) if sys.argv[2:] else 1]
        if judge(f, L, [P[t] for t in L]): bad.append(f)
    print("textforms: " + ("wrong in " + ", ".join(bad) if bad else "OK")); sys.exit(len(bad) > 0)
