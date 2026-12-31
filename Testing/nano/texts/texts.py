#!/usr/bin/env python3
"""texts.py CHECK OUT [NANORUN B2.bin] : constant texts and characters (Testing/notes/TEXTS.md): nano's front end against real Lean, verdict and values.  UNPROVEN test glue.
A line `+`: nano must accept it; `-`: nano must refuse it, whatever Lean says.  Every accepted program must be accepted by Lean with the same bytes; with B2.bin the compiler itself must say what the front end says, and its code must give Lean's bytes."""
import os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../enumnative"); import both; both.B = 1   # each program alone: an open quote takes the next one with it
M = "def m (x : List UInt8) : List UInt8 := "
def e(s): return M + s          # the body of m
G = "def g (a : UInt64) : UInt64 := "
T = [l for l in (
 # texts
 "+" + e('puts [] "abc"'), "+" + e('puts (put [] 7) "abcdefgh"'), "+" + e('puts [] ""'), "+" + e('puts (puts [] "a") "b"'), "+" + e('puts (puts [] "") "x"'),
 "+" + e('puts [] "0123456789abcdef0123456789ABCDEF"'), "+" + e('puts [] "0123456789abcdef0123456789ABCDEFG"'), "+" + e('puts [] "' + "x y" * 60 + '"'),
 "+" + e(r'puts [] "a\n\t\\\"\'\r\x41\x7f"'), "+" + e('puts [] "-- no comment /- nor this -/ ; let | => ( [ {"'), "+" + e("puts [] \"it's 'a'\""), "+" + e('puts [] "let let ;;;; ,"'),
 "+" + e('let s := "a"; puts [] s'), "+" + e('puts [] (if rd x 0 == 1 then "one" else "more")'), "+" + e('let s := if rd x 0 == 1 then "one" else "more"; puts (puts [] s) s'),
 "+def f (s : String) (o : Bytes) : List UInt8 := puts (puts o s) s\n" + e('f "ab" (f "c" [])'), "+def f (a : UInt64) : String := if a == 1 then \"one\" else \"more\"\n" + e('puts [] (f (rd x 0))'),
 "+def f (o : Bytes) (s : String) (t : String) : List UInt8 := puts (puts o t) s\n" + e('f [] "ab" "cd"'), "+section\n" + e('puts [] "abc"') + "\nend",
 "+" + M + '\n  let o := puts [] "abc"\n  let p := puts o "def"\n  puts p "g"', "+" + M + '\n  if len x == 0 then puts [] "none"\n  else\n    puts [] "some"', "+" + e('put (puts [] "a") (rd x 0)'),
 "+" + e('puts [] "a" -- "b'), "+" + e('/- " -/ puts [] "a"'), "+def f : Nat → List UInt8 → Bytes → List UInt8\n  | 0, x, o => o\n  | n + 1, x, o => f n x (puts o \"ab\\n\")\n" + e("f (len' x) x []"),
 "+def g (a : UInt64) : UInt64 := match a with | 3 => 1 | _ => 2\n" + e('puts [] (match g (rd x 0) with | 1 => "three" | _ => "other")'),
 "+structure P where\n  s : String\n  a : UInt64\n" + e('let p : P := ⟨"ab", 5⟩; put (puts [] p.s) p.a'),
 "+" + e('puts [] "a"') + "\n-- the end \"", "+" + e('puts [] ("a")'), "+def a1 : String := \"abc\"\n" + e('puts [] a1'),
 # characters
 "+" + G + "a + 'a'.val.toUInt64\n" + e("put [] (g 1)"), "+" + G + "if a == 'z'.val.toUInt64 then 1 else 0\n" + e("put [] (g (rd x 0))"), "+" + G + "if ' '.val.toUInt64 < a then 1 else 0\n" + e("put [] (g (rd x 0))"),
 "+def g (n : Nat) : UInt64 := if n == 'a'.toNat then 1 else 2\n" + e("put [] (g 97)"), "+def g : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => g n (a + 1)\n" + e(r"put [] (g '\t'.toNat 1)"), "+" + e("let k := 'a'.toNat; if k == 97 then put [] 1 else []"),
 *["+" + e(f"put [] {c}.val.toUInt64") for c in ("'('", "')'", "'\"'", r"'\''", r"'\\'", r"'\n'", r"'\t'", r"'\x41'", "';'", "'.'", "'-'", "'0'", "'''"[:0] or "'~'", "'_'")],
 "+" + e("put (put [] 'a'.val.toUInt64) 'b'.val.toUInt64"),
 # traps
 "-" + e('let s := "a" + "b"; []'), "-" + e('put [] "a"'), "-" + G + 'a + "b"\n' + e("[]"), "-" + e('if "a" == "a" then put [] 1 else put [] 2'), "-" + e('if "a" = "a" then put [] 1 else put [] 2'), "-" + e('if "a" == "b" then put [] 1 else put [] 2'),
 "-" + e('match "a" with | "a" => put [] 1 | _ => put [] 2'), "-" + e('match "a" with | "b" => put [] 1'), "-" + e('match "a" with | "a" => put [] 1 | "b" => put [] 2'), "-" + e('puts "a" []'), "-" + e('puts [] "a" "b"'), "-" + e('puts []'), "-" + e('puts'),
 "-" + e('puts [] 5'), "-" + e('puts [] x'), "-" + e('puts [] a'), "-" + e('puts []"a"'), "-" + e('puts [] "a'), "-" + e('puts [] "a\n"'), "-" + e('puts [] "é"'), "-" + e(r'puts [] "\q"'), "-" + e(r'puts [] "\x4"'), "-" + e(r'puts [] "\x80"'), "-" + e(r'puts [] "\0"'),
 "-" + e(r'puts [] "\x00"'), "-" + e('puts [] r"a"'), "-" + e('puts [] s!"a"'), "-" + e('puts [] "a""b"'), "-" + e('puts [] "a"5'), "-" + e('puts [] ("a" : String)'), "+" + e('let s : String := "a"; puts [] s'), "-" + e('puts [] "a".x'), "-" + e('put [] "a".length'),
 "-" + e("put [] 'a'"), "-" + e("put [] 'a'.val"), "-" + e("put [] 'a'.toNat"), "-" + e("put [] 'a'.val.toUInt64x"), "-" + e("put [] 'ab'.val.toUInt64"), "-" + e("put [] ''.val.toUInt64"), "-" + e("put [] 'a.val.toUInt64"), "-" + e("put [] 'a' .val.toUInt64"), "-" + e("put [] '''.val.toUInt64"),
 "-" + e("put [] 'é'.val.toUInt64"), "-" + e("put [] 'a'.val.toUInt64!"), "-" + e("put [] x'a'.val.toUInt64"), "-" + G + "match a with | 'a'.val.toUInt64 => 1 | _ => 2\n" + e("[]"),
 "-def puts (a : UInt64) : UInt64 := a\n" + e("[]"), "-def f (puts : UInt64) : UInt64 := puts\n" + e("[]"), "-def String (a : UInt64) : UInt64 := a\n" + e("[]"), "-def f (s : String) : UInt64 := 1\n" + e("[]"), "-" + e('let String := "a"; []'),
 "-structure P where\n  s : String\n  a : UInt64\nderiving DecidableEq\n" + e('let p : P := ⟨"a", 5⟩; let q : P := ⟨"a", 5⟩; if p == q then put [] 1 else put [] 2'),
 "-structure P where\n  s : String\nderiving BEq\n" + e('let p : P := ⟨"a"⟩; let q : P := ⟨"a"⟩; if p == q then put [] 1 else put [] 2'),
 "-inductive S where\n  | a (s : String)\n  | b (n : UInt64)\nderiving DecidableEq\n" + e('if S.a "x" == S.a "x" then put [] 1 else put [] 2'),
 "-" + e('let q : Option String := some "a"; if q == some "a" then put [] 1 else put [] 2'), "-" + e('puts [] "a"\n"b"'), "-\"a\"\n" + e("[]"), "-" + e("[]") + "\n\"a\"", "-" + e('puts [] ."a"'), "-" + e('puts [] "a" + 1'),
 # hostile: lengths around the blocks of 8 and 32 bytes; texts that look like code or a comment; quotes and backslashes at the edges
 *["+" + e(f'puts [] "{("0123456789abcdefghijklmnopqrstuvwxyzABCDEF")[:n]}"') for n in (0, 1, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33, 40)], "+" + e('puts [] "' + "k" * 257 + '"'),
 *["+" + e(f"puts [] {s}") for s in ('"--"', '"/-"', '"-/"', '"/- -/"', '"def m"', '"def m (x : List UInt8) : List UInt8 := []"', '"| _ => o"', '"."', '".x"', '" "', '"  "', '"$"', '"@[inline]"', '"namespace N"', '"end"', '"section"', '"#eval 1"', '"0x"', '"88"',
   '"\\""', '"\\"\\""', '"\\\\"', '"\\\\\\\\"', '"\\\\\\""', '"a\\\\"', '"\\"a"', "\"'\"", "\"'a'\"", '"\\\'"', '"\\n"', '"\\x01"', '"\\x7f"', '"~"')],
 *["-" + e(f"puts [] {s}") for s in ('"\\"', '"\\\\\\"', '"\\x"', '"\\xg0"', '"\\u0041"', '"a\tb"', '"\x7f"', '"""', '"" ""', '"a" "b"', '" -- "a"')],
 "+" + e('puts (puts [] "same") "same"'), "+" + e('puts (puts (puts [] "") "a") ""'), "+def f (o : Bytes) : List UInt8 := puts o \"same\"\n" + e('puts (f []) "same"'),
 "+def f (s : String) : String := s\n" + e('puts [] (f "a")'), "+def f (a : UInt64) (s : String) (b : UInt64) : UInt64 := a + b\n" + e('put [] (f 1 "a" 2)'), "-def f (s : String) : UInt64 := s\n" + e('put [] (f "a")'), "-def f (a : UInt64) : UInt64 := a\n" + e('put [] (f "a")'),
 "-" + e('let s := "a"; if s == s then [] else [1]'), "-" + e('let s := "a"; puts [] s.1'), "-" + e('let s := "a"; put [] s.toUInt64'), "-" + e('match "a" with | .1 => [] | _ => []'), "-" + e('puts [] ⟨1⟩'), "-" + e('puts [] (String.append "a" "b")'), "-" + e('puts [] String'),
 # names of ours, and a type of the program beside the hidden one
 "-structure String where\n  a : UInt64\n" + e('puts [] "a"'), "-inductive String where\n  | a\n  | b\n" + e('puts [] "a"'), "-inductive T where\n  | puts\n  | b\n" + e("[]"), "-def puts (o : Bytes) (s : String) : List UInt8 := o\n" + e('puts [] "a"'),
 "-def a\" (x : UInt64) : UInt64 := x\n" + e('puts [] "a"'), "-def \"T (x : UInt64) : UInt64 := x\n" + e('puts [] "a"'), "-" + e('"p [] "a"'), "-" + e('puts [] "T."1'),
 "+inductive T where\n" + "".join(f"  | c{i}\n" for i in range(60)) + "def g (t : T) : UInt64 := match t with | .c0 => 1 | .c59 => 2 | _ => 3\n" + e('puts (put [] (g .c59)) "ab"'),
 "+def T (a : UInt64) : UInt64 := a + 1\ndef w (a : UInt64) : UInt64 := T a\ndef b (a : UInt64) : UInt64 := w a\ndef i (a : UInt64) : UInt64 := b a\ndef p (a : UInt64) : UInt64 := i a\n" + e('puts (put [] (p 5)) "ab"'),
 # an enum has at most 62 constructors, so a program has at most 62 texts
 "+" + "".join(f"def a{i} (o : Bytes) : List UInt8 := puts o \"t{i}\"\n" for i in range(62)) + e("a61 []"), "-" + "".join(f"def a{i} (o : Bytes) : List UInt8 := puts o \"t{i}\"\n" for i in range(63)) + e("a62 []"), "-" + "".join(f"def a{i} (o : Bytes) : List UInt8 := puts o \"t{i}\"\n" for i in range(130)) + e("a129 []"),
 # a conversion that runs into the next word: `toUInt64b` is one word in Lean, not `toUInt64` and an argument `b`
 *["-def g (a b : UInt64) : UInt64 := a + b\n" + e(f"let b := rd x 0; put [] (g 'a'.val.toUInt64{s})") for s in ("b", "'", "_", "1", ".b", "!")], "-def g (n : Nat) (b : UInt64) : UInt64 := if n == 97 then b else 1\n" + e("let b := rd x 0; put [] (g 'a'.toNatb)"),
 # a text as a pattern is a test in Lean; its hidden constructor would be one of the cases
 *["-" + e(s) for s in ('match some "a" with | some "a" => [] | _ => put [] 1', 'match some "a" with | some "a" => [] | none => put [] 1', 'let s := "a"; match s with | "a" => []', 'let s := "a"; match s with | ("a") => []', 'let s := "a"; match s, 3 with | "a", 3 => [] | _, _ => put [] 1',
   'let s := "a"; match s with | "a" | "b" => []')],
 "-structure P where\n  s : String\n  a : UInt64\n" + e('let p : P := ⟨"a", 5⟩; match p with | ⟨"a", a⟩ => put [] a'), "-def f : String → UInt64\n  | \"a\" => 1\n" + e('put [] (f "a")'),
 # characters and names with a prime
 "+" + e("let a' := rd x 0; put [] a'"), "+" + e("let a' := rd x 0; put (put [] a') 'a'.val.toUInt64"), "+def x' (a : UInt64) : UInt64 := a\n" + e("put [] (x' 'b'.val.toUInt64)"), "-" + e("let x := 1; put [] x'a'"), "-" + e("let a' := rd x 0; put [] a''a'.val.toUInt64"),
 "-" + e("put [] ('a')"), "-" + e("let c := 'a'; put [] c.val.toUInt64"), "-" + e("put [] 'a'.toUInt64"), "-" + e("put [] 'a'.val.toUInt64.toNat"), "-" + e("put [] ('a'.val + 1).toUInt64"), "-" + e("puts [] 'a'"), "-" + G + "a + 'a'\n" + e("[]"), "-" + e("put [] '\\0'.val.toUInt64"),
 "-" + G + "if 'a'.val.toUInt64 == 'a' then 1 else 0\n" + e("[]"), "-def Char (a : UInt64) : UInt64 := a\n" + e("put [] (Char 'a'.val.toUInt64)"), "-" + e("put [] '\n'.val.toUInt64"), "+" + e("put [] '\"'.val.toUInt64"), "+" + e("put [] ' '.val.toUInt64"),
 # words before the first declaration: they must not continue the hidden defs that the stage writes in front
 *["-" + w + "\n" + e('puts [] "ab"') for w in ("| _ => o", "| _, _ => o", "++ [65]", "x", "|> fun o => put o 65", "|> (fun o => put o 65)", "$ o", ".x", ".1", ".getD 0", "; o", ": Bytes", "== o", "+ 1", "[0]", "5", "(o)", "let o := put o 65; o", "deriving DecidableEq", "where", "end")],
) if l]
def native(nr, b2, D, t):
    """the compiler's own answer for the text t: None, or the outputs of its code as Lean's"""
    def run(b, i, o):
        s = subprocess.run([nr, b, i, o, "896"], capture_output=True, text=True).stderr; m = re.search(r"a0 = (\d+)", s); assert m and m[1] in "01", (i, s); return open(o, "rb").read()
    f = D + "/n"; open(f, "w").write(t)
    if not run(b2, f, f + ".bin"): return None
    r = []
    for i in both.IN: open(f + ".in", "wb").write(bytes(i)); r.append(" ".join(map(str, run(f + ".bin", f + ".in", f + ".out"))))
    return ";".join(r)
if __name__ == "__main__":
    R = both.run(os.path.abspath(sys.argv[1]), sys.argv[2], [t[1:] for t in T]); bad = 0; q = 0
    for t, (l, n) in zip(T, R):
        ok = n.startswith("ok"); w = "BAD: wrong accept" if ok and l is None else "BAD: wrong value" if ok and n[5:] != l else "BAD: must be accepted" if not ok and t[0] == "+" else "BAD: must be refused" if ok and t[0] == "-" else ""
        q += not ok and l is not None
        if w or os.environ.get("SHOW"): print(w, "| Lean", l, "| nano", n, "\n   " + t[1:].replace("\n", "\n   ")); bad += bool(w)
    for t, (l, n) in zip(T, R) if sys.argv[3:] else ():
        v = native(sys.argv[3], sys.argv[4], sys.argv[2], t[1:])
        if v != (n[5:] if n.startswith("ok") else None): print("BAD: the compiler says", v, "| the front end", n, "\n   " + t[1:]); bad += 1
    print(f"texts: {len(T)} programs, Lean accepts {sum(l is not None for l, _ in R)}, nano {sum(n.startswith('ok') for _, n in R)}, valid ones refused {q}; bad {bad}"); sys.exit(bad > 0)
