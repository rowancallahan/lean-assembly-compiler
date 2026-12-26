#!/usr/bin/env python3
"""probe.py: Lean-valid probes that nano may reject. Usage: probe.py OUTDIR. Needs nanorun (cc run/nanorun.c), lean on PATH.
probe.py --dump DIR: only write the probes as DIR/pNNN.lean and DIR/classes.txt (`pNNN class`), run nothing; this is how
Testing/nano/probeset/narrow/ (the input of Testing/scripts/probe_count.sh) was made.
Each probe = (class, name, source). Lean verdict: Prelude + source elaborates with no error. Nano verdict: B2 emits code.
Prints rows `class name nano lean`. UNPROVEN glue."""
import os, subprocess, sys, itertools
from concurrent.futures import ThreadPoolExecutor
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../.."))
DUMP = sys.argv[1] == "--dump"
OUT = sys.argv[2] if DUMP else sys.argv[1]; os.makedirs(OUT, exist_ok=True)
NR = os.environ.get("NANORUN", "nanorun"); B2 = f"{R}/Testing/nano/v2self/B2.bin"
PRE = open(f"{R}/Nano/Main/Prelude.lean").read()
W = ("def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) "
     "(v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)\n")
M = "def m (x : List UInt8) : List UInt8 := w (g (rd x 0) (rd x 1) (rd x 2))\n"
def E(e, cls): return (cls, f"def g (a b c : UInt64) : UInt64 := {e}\n{W}{M}")
P = []
def add(cls, src):
    if isinstance(src, tuple): cls = cls if cls != '-' else src[0]; src = src[1]
    P.append((cls, src))
# ---- expression probes (all ops UInt64 with a,b,c)
for e in ["7 + (b <<< 3)", "(a + b) * c", "a + (b + c)", "a - (b - c)", "(a)", "((a))", "a * (b + 1)", "(a <<< 3) + b", "a <<< (3)", "a >>> (b)",
          "a <<< b", "a >>> b", "a <<< 3 <<< 2", "(a &&& b) ||| c", "a &&& (b ||| c)", "a + b <<< 2", "a ^^^ b", "a / b", "a % b", "(a / b) % c", "a / (b + 1)",
          "a <<< (1 + 2)", "a >>> 64", "a <<< 100"]:
    add("shift/paren/op", E(e, ""))
for e in ["0", "1", "5 + a", "a + 5", "5", "(5 : UInt64)", "a + (5 : UInt64)", "(a : UInt64)", "0xFF", "0xff + a", "0b101 + a", "a + 0xFF", "0x10", "1_000 + a", "a + 1_000",
          "18446744073709551615", "18446744073709551616 + a", "a + 0", "a + 00", "a + 007", "2 * 3 + a", "a + 2 * 3", "(2 + 3) + a", "7 + 8", "2 * 3"]:
    add("literal", E(e, ""))
for e in ["if a == 1 then b else c", "if a < 1 then b else c", "if (a == 1) then b else c", "if a != 1 then b else c", "if a > 1 then b else c", "if a <= 1 then b else c",
          "if a >= 1 then b else c", "if a == 1 && b == 2 then b else c", "if a == 1 || b == 2 then b else c", "if !(a == 1) then b else c", "if a == b + 1 then b else c",
          "if a + 1 == b then b else c", "if a == (b + 1) then b else c", "if 1 == a then b else c", "if a == 1 then (if b == 2 then 1 else 2) else c", "if a == 1 then b else if b == 2 then c else a",
          "if (a < b) = true then a else c", "if a < b ∧ b < c then a else c", "if a == 1 then b + 1 else c + 1", "(if a == 1 then b else c) + 1", "1 + (if a == 1 then b else c)",
          "(if a == 1 then b else c)", "a + if a == 1 then b else c", "a * (if a < 1 then b else c)", "if a == 1 then b else c + 1", "(if a < 1 then b else c) &&& 255",
          "if a == 1 then if b == 2 then 1 else 2 else 3", "if a == 1 then 1 else if b == 2 then 2 else if c == 3 then 3 else 4",
          "if a == 0 then b else\n  c", "if a == 0 then\n  b\nelse\n  c", "if a == 0 then b\n  else c", "if a == 0\n  then b\n  else c"]:
    add("if", E(e, ""))
for e in ["let v := a + 1; v + b", "let v := a + 1\n  v + b", "let v := a + 1; let w := v + 1; w", "let v : UInt64 := a + 1; v", "let v := a + 1; let v := v + 1; v",
          "let v := (if a == 1 then b else c); v", "let v := if a == 1 then b else c; v", "(let v := a; v) + 1", "a + (let v := b; v)", "let v := a; v + (let u := v; u)",
          "let v := 5; v + a", "let v := 5; v", "let v := a; let w := b; let z := c; v + w + z", "let _v := a; a", "let v := a;\n  let u := v + 1;\n  u",
          "if a == 1 then let v := b; v else c", "if a == 1 then b else let v := c; v", "let v := a + 1; if v == 1 then b else c", "let v := a; v", "let v := a + 1; v + v",
          "let (v, u) := (a, b); v + u", "let v := a; v := 3; v", "have v := a; v", "let v := a\n  let u := v\n  u", "let v := a + 1; (v)"]:
    add("let", E(e, ""))
# identifier rules
for nm in ["f", "ab", "foo", "x1", "v_", "x'", "a1b", "f2", "xyz_1", "_x", "x_y", "I", "A", "Foo", "aa", "x1y2", "x.y", "αβ", "u8", "len2", "rd2", "m2", "put2", "if_"]:
    add("ident", ("", f"def {nm} (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := w ({nm} (rd x 0) (rd x 1) (rd x 2))\n"))
for nm in ["a", "ab", "foo", "x1", "v_", "x'", "A", "a1b", "_a", "y.z", "let_", "xs"]:
    add("ident-param", ("", f"def g ({nm} b c : UInt64) : UInt64 := {nm} + b\n{W}{M}"))
for nm in ["a", "ab", "foo", "x1", "v_", "x'", "A", "a1b", "xs", "s_1"]:
    add("ident-let", E(f"let {nm} := a + 1; {nm} + b", ""))
for nm in ["x", "ab", "input", "xs", "x1"]:
    add("ident-m", ("", f"{W}def m ({nm} : List UInt8) : List UInt8 := w (rd {nm} 0)\n"))
add("ident-fn", ("", f"def g (a b c : UInt64) : UInt64 := a\n{W}def m (x : List UInt8) : List UInt8 := w (g (rd x 0) (rd x 1) (rd x 2))\n"))
# layout / syntax forms
L = lambda body: ("layout", f"{body}")
G = "def g (a b c : UInt64) : UInt64 := a + b\n"
add("layout", ("", f"def g (a b c : UInt64) : UInt64 :=\n  a + b\n{W}{M}"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 :=\n    a +\n    b\n{W}{M}"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a +\n  b\n{W}{M}"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a\n  + b\n{W}{M}"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n\n\n{W}\n{M}"))
add("layout", ("", f"def g(a b c : UInt64) : UInt64 := a + b\n{W}{M}"))
add("layout", ("", f"def g (a b c: UInt64) : UInt64 := a + b\n{W}{M}"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}{M}".replace("\n", "\n\t") if False else f"def g (a b c : UInt64) :UInt64:= a+b\n{W}{M}"))
add("layout", ("", f"def g (a b : UInt64) (c : UInt64) : UInt64 := a + b\n{W}{M}"))
add("layout", ("", f"def g (a : UInt64) (b : UInt64) (c : UInt64) : UInt64 := a + b\n{W}{M}"))
add("layout", ("", f"def g : UInt64 → UInt64 → UInt64 → UInt64 := fun a b c => a + b\n{W}{M}"))
add("layout", ("", f"def g : UInt64 → UInt64 → UInt64 → UInt64\n  | a, b, c => a + b\n{W}{M}"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b -- c\n{W}{M}"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a /- x -/ + b\n{W}{M}"))
add("layout", ("", f"/-- doc -/\ndef g (a b c : UInt64) : UInt64 := a + b\n{W}{M}"))
add("layout", ("", f"@[inline] def g (a b c : UInt64) : UInt64 := a + b\n{W}{M}"))
add("layout", ("", f"private def g (a b c : UInt64) : UInt64 := a + b\n{W}{M}"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}{M}".replace("def w ", "@[simp]\ndef w ")))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}{M}".replace("def w ", "set_option maxRecDepth 100 in\ndef w ")))
add("layout", ("", f"namespace N\ndef g (a b c : UInt64) : UInt64 := a + b\nend N\n{W}def m (x : List UInt8) : List UInt8 := w (N.g (rd x 0) (rd x 1) (rd x 2))\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}{M}".replace(":= a + b", ":= (a + b)")))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 :=\n  w (g (rd x 0) (rd x 1) (rd x 2))\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := w <| g (rd x 0) (rd x 1) (rd x 2)\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := w $ g (rd x 0) (rd x 1) (rd x 2)\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := g (rd x 0) (rd x 1) (rd x 2) |> w\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := w (g (rd x 0) (rd x 1) (rd x 2)) \n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := put (put [] (g (rd x 0) (rd x 1) (rd x 2))) 7\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := [] |> fun o => w (g (rd x 0) (rd x 1) (rd x 2))\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := ([] : List UInt8)\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := []\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := x\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := put [] (len x)\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := put [] (rd x 0 + rd x (rd x 1))\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := put [] (rd x (0 + 1))\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := w (g 1 2 3)\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := w (g (rd x 0) 2 (len x))\n"))
add("layout", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := w (g (g 1 2 3) 2 3)\n"))
# unused params / unused defs / param order / multiple defs / forward-use
add("misc", ("", f"def h (a : UInt64) : UInt64 := a\ndef g (a b c : UInt64) : UInt64 := h a + b\n{W}{M}"))
add("misc", ("", f"def h : UInt64 := 5\ndef g (a b c : UInt64) : UInt64 := h + b\n{W}{M}"))
add("misc", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}{M}def z (x : List UInt8) : List UInt8 := x\n"))
add("misc", ("", f"def g (a b c : UInt64) : UInt64 := 3\n{W}{M}"))
add("misc", ("", f"def g (a b c : UInt64) : UInt64 := a\n{W}{M}"))
add("misc", ("", f"def g (a : UInt64) : UInt64 := a\n{W}def m (x : List UInt8) : List UInt8 := w (g (rd x 0))\n"))
add("misc", ("", f"def g (a b c d e f : UInt64) : UInt64 := a+b+c+d+e+f\n{W}def m (x : List UInt8) : List UInt8 := w (g 1 2 3 4 5 6)\n"))
add("misc", ("", f"def g (a b c d e f h i j : UInt64) : UInt64 := a+b+c+d+e+f+h+i+j\n{W}def m (x : List UInt8) : List UInt8 := w (g 1 2 3 4 5 6 7 8 9)\n"))
add("misc", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := let v := g 1 2 3; w v\n"))
add("misc", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := let o := put [] 1; put o 2\n"))
add("misc", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := if len x == 0 then [] else x\n"))
add("misc", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := if len x == 0 then put [] 1 else put [] 2\n"))
add("misc", ("", f"def g (a b c : UInt64) : UInt64 := a + b\n{W}def m (x : List UInt8) : List UInt8 := put (if len x == 0 then [] else []) 1\n"))
# buffers
B = f"{W}"
for body in ["bsize bnew", "bget (bpush bnew 5) 0", "bsize (bset (bpush bnew 5) 0 7)", "bget (bset (bpush (bpush bnew 1) 2) 1 9) 1", "let t := bpush bnew a; bget t 0 + b",
             "let t := bpush bnew a; let t := bpush t b; bget t 0 + bget t 1", "bget (bpush bnew (a + 1)) 0", "bget (bpush bnew a) (b + 0)", "bsize (bpush (bpush bnew 1) 2) + a"]:
    add("buf", E(body, ""))
# fuel recursion shapes
def REC(fuelty, pats, body, call_fuel="n", extra="", ret="UInt64", m="w (f (len' x) x 0 0)"):
    return ("rec", f"def f : {fuelty} → List UInt8 → UInt64 → UInt64 → UInt64\n{pats[0]}\n{pats[1]}\n{W}def m (x : List UInt8) : List UInt8 := {m}\n")
base_z = "  | 0, x, i, a => a"
base_s = "  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)"
add("rec", REC("Nat", (base_z, base_s), ""))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n+1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | Nat.succ n, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f 100 x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x + 1) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x * 2) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len x).toNat x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f x.length x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f 0 x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => if a == 3 then a else f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => if a == 3 then f n x (i + 1) (a + 1) else f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a + 1\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => let v := rd x i; f n x (i + 1) (a + v)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a ||| (rd x i <<< 8))\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a * 3 + (rd x i))\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (if rd x i == 0 then a else a + 1)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + 1)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, _, _, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | (n + 1), x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n".replace("| 0,", "| Nat.zero,")))
add("rec", ("rec", f"def f (n : Nat) (x : List UInt8) (i a : UInt64) : UInt64 :=\n  match n with\n  | 0 => a\n  | n + 1 => f n x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f (n : Nat) (x : List UInt8) (i a : UInt64) : UInt64 :=\n  match n with\n  | 0 => a\n  | k + 1 => f k x (i + 1) (a + rd x i)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) x 0 0)\n"))
add("rec", ("rec", f"def f (x : List UInt8) (i a : UInt64) (n : Nat) : UInt64 :=\n  match n with\n  | 0 => a\n  | n + 1 => f x (i + 1) (a + rd x i) n\n{W}def m (x : List UInt8) : List UInt8 := w (f x 0 0 (len' x))\n"))
add("rec", ("rec", f"def f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => f n (a + 1)\n{W}def m (x : List UInt8) : List UInt8 := w (f 5 0)\n"))
add("rec", ("rec", f"def f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => f n (a + 1)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) 0)\n"))
add("rec", ("rec", f"def f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => f n (a + 1)\n{W}def m (x : List UInt8) : List UInt8 := w (f (len' x) (rd x 0))\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => f n x (i + 1) (put o (rd x i))\ndef m (x : List UInt8) : List UInt8 := f (len' x) x 0 []\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => f n x (i + 1) (put o (rd x i + 1))\ndef m (x : List UInt8) : List UInt8 := f (len' x) x 0 []\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => f n x (i + 1) (put o (rd x i))\ndef m (x : List UInt8) : List UInt8 := f (len' x) x 0 ([] : List UInt8)\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => if rd x i == 0 then f n x (i + 1) o else f n x (i + 1) (put o (rd x i))\ndef m (x : List UInt8) : List UInt8 := f (len' x) x 0 []\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => f n x (i + 1) (put (put o (rd x i)) (rd x i))\ndef m (x : List UInt8) : List UInt8 := f (len' x) x 0 []\n"))
add("rec", ("rec", f"def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => f n x (i + 1) (put o (rd x i))\ndef m (x : List UInt8) : List UInt8 := f (len' x) x 0 [] |> fun o => o\n"))
# mutual / non-self recursion, two-level
add("rec", ("rec", f"def f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => f n (a + 1)\ndef g : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => g n (f 3 a)\n{W}def m (x : List UInt8) : List UInt8 := w (g (len' x) 0)\n"))
# match on literals
add("match", ("match", f"def g (a b c : UInt64) : UInt64 := match a with\n  | 0 => b\n  | 1 => c\n  | _ => a\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  match a with\n  | 0 => b\n  | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  match a with\n  | 0 => b\n  | n => n + c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  match a, b with\n  | 0, 0 => c\n  | _, _ => a\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  match a + 1 with\n  | 0 => b\n  | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  (match a with\n  | 0 => b\n  | _ => c) + 1\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  1 + match a with\n  | 0 => b\n  | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  let v := match a with\n  | 0 => b\n  | _ => c\n  v\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  if b == 0 then match a with\n    | 0 => b\n    | _ => c\n  else a\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  match a with\n  | 0 => (match b with\n    | 0 => c\n    | _ => a)\n  | _ => b\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  match a with\n  | 0 | 1 => b\n  | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  match a with\n  | 0x10 => b\n  | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  match a with\n  | 0 => b\n  | 1 => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 :=\n  match h : a with\n  | 0 => b\n  | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 := match a with | 0 => b | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 := match rd [1,2] 0 with | 0 => b | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 := match (a) with | 0 => b | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 := match a with | (0) => b | _ => c\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 := match a, b with | 0, 0 => c | 0, _ => c | _, 0 => b | _, _ => a\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 := match (a, b) with | (0, _) => c | _ => a\n{W}{M}"))
add("match", ("match", f"def g (a b c : UInt64) : UInt64 := match a with | 0 => b | _ => match b with | 0 => c | _ => a\n{W}{M}"))


# ---- round 2: typing of literals around shifts, parens at each syntactic position
for e in ["(7 + (b <<< 3) : UInt64)", "7 + (b <<< (3 : UInt64))", "(7 : UInt64) + (b <<< 3)", "7 + b <<< 3", "7 + (b >>> 3)", "(b <<< 3) + 7", "1 + (a &&& b)", "1 + (a * b)", "1 - (a + 1)",
          "7 + (a ||| b)", "7 + (a / b)", "7 + (a % b)", "(7 + a)", "7 + a", "2 * (a + b)", "(a + b) * 2", "(1 <<< 3) + a", "1 <<< 3", "(a <<< 3) <<< 2", "a <<< 3 + 1", "(a + 1) <<< 3", "(a + b) >>> 1"]:
    add("typing/paren", E(e, ""))
def MX(e): return ("", f"def m (x : List UInt8) : List UInt8 := put [] ({e})\n")
for e in ["7 + (rd x 0 <<< 3)", "7 + (rd x 0)", "(7) + rd x 0", "rd x (0)", "rd (x) 0", "rd x ((0))", "rd x (0 + 1)", "(rd x 0)", "((rd x 0))", "len (x)", "(len x)", "rd x (len x - 1)", "rd x (rd x 0)", "(rd x 0) + (rd x 1)",
          "rd x 0 + rd x 1 * 2", "if rd x 0 == 1 then 2 else 3", "if (rd x 0) == 1 then 2 else 3", "if rd x 0 == (1) then 2 else 3", "if (rd x 0 == 1) then 2 else 3", "if rd x 0 < len x then 2 else 3",
          "if len x == 0 then 0 else rd x 0", "(if len x == 0 then 0 else rd x 0)", "(let v := rd x 0; v)", "let v := (rd x 0); v", "let v := rd x 0; (v)", "let v := rd x 0; (v + 1)"]:
    add("pos-paren", MX(e))
def RC(call, fuel="(len' x)", init="0 0", extra=""):
    return ("rec-paren", f"def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => {call}\ndef m (x : List UInt8) : List UInt8 := put [] (f {fuel} x {init})\n")
for call in ["f n x (i + 1) (a + rd x i)", "(f n x (i + 1) (a + rd x i))", "f (n) x (i + 1) (a + rd x i)", "(f) n x (i + 1) (a + rd x i)", "f n (x) (i + 1) (a + rd x i)", "f n x ((i + 1)) (a + rd x i)",
             "f n x (i) (a)", "f n x i a", "f n x (i + 1) a", "f n x (1 + i) (a + rd x i)", "f n x (i + 1) (rd x i + a)", "f n x (i + 1) (a + (rd x i))", "f n x (i + 1) ((a) + rd x i)",
             "f n x (i + 1) (a + rd x (i))", "f n x (i + 1) (a + rd (x) i)", "f n x (i + 1) (a + 1)", "f n x (i + 1) (a + 0xFF)", "f n x (i + 1) (a + (rd x i <<< 8))", "f n x (i + 1) (a + rd x i <<< 8)",
             "f n x (i + 1) ((a <<< 8) + rd x i)", "f n x (i + 1) (a <<< 8 + rd x i)", "f n x (i + 1) (a * 31 + rd x i)", "f n x (i + 1) (if rd x i == 0 then a else a + 1)",
             "f n x (i + 1) (a + if rd x i == 0 then 0 else 1)", "(if rd x i == 0 then f n x (i + 1) a else f n x (i + 1) (a + 1))", "if rd x i == 0 then (f n x (i + 1) a) else f n x (i + 1) (a + 1)",
             "if rd x i == 0 then f n x (i + 1) a else (f n x (i + 1) (a + 1))", "let v := rd x i; f n x (i + 1) (a + v)", "let v := (rd x i); f n x (i + 1) (a + v)",
             "let v := rd x i\n    f n x (i + 1) (a + v)", "if i < len x then f n x (i + 1) (a + rd x i) else a", "if i == len x then a else f n x (i + 1) (a + rd x i)",
             "if len x == i then a else f n x (i + 1) (a + rd x i)", "if a == 99 then a else f n x (i + 1) (a + rd x i)", "if a < 99 then f n x (i + 1) (a + rd x i) else a",
             "if i + 1 < len x then f n x (i + 1) (a + rd x i) else a", "if i < len x - 1 then f n x (i + 1) (a + rd x i) else a", "if rd x i == rd x (i + 1) then f n x (i + 1) a else f n x (i + 1) (a + 1)"]:
    add("rec-paren", RC(call))
for fuel in ["(len' x)", "len' x", "((len' x))", "(len x).toNat", "10", "(10)", "0x10", "1000000", "len' x + 0", "(len' x + 1)", "Nat.succ (len' x)"]:
    add("fuel", RC("f n x (i + 1) (a + rd x i)", fuel=fuel))
for init in ["(0) 0", "0 (0)", "(0 + 1) 0", "0 0", "(rd x 0) 0", "0 (rd x 0)", "1 0", "0 0x0", "((0)) 0"]:
    add("init-arg", RC("f n x (i + 1) (a + rd x i)", init=init))


# ---- round 3
FB = "def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n"
MM = "def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)\n"
def F(fb, mm=MM, cls="rec3"): add(cls, ("", fb + mm))
F(FB.replace("→", "->"))
F(FB.replace("=>", "↦"))
F(FB + "termination_by 0\n" if False else FB.replace("\n  | n + 1", "\n  | n + 1"))
F("partial " + FB)
F("@[inline] " + FB)
F("@[simp] " + FB)
F("private " + FB)
F("protected " + FB)
F("@[specialize]\n" + FB)
F("/-- fuel loop -/\n" + FB)
F(FB, "open List in\n" + MM)
F("section\n" + FB + "end\n")
F(FB, MM + "#eval m [1,2,3]\n")
F(FB, MM + "example : True := trivial\n")
F(FB.replace("a + rd x i)", "a + rd x i)\n    ") + "")
F(FB.replace("f n x (i + 1) (a + rd x i)", "f n x\n    (i + 1)\n    (a + rd x i)"))
F(FB.replace("f n x (i + 1) (a + rd x i)", "f n x (i + 1)\n    (a + rd x i)"))
F(FB.replace("(a + rd x i)", "(a\n      + rd x i)"))
F(FB.replace("(a + rd x i)", "(a +\n      rd x i)"))
F(FB.replace("  | 0, x, i, a => a\n", "  | 0, x, i, a =>\n    a\n"))
F(FB.replace("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n", "def f :\n    Nat → List UInt8 → UInt64 → UInt64 → UInt64\n"))
F(FB.replace("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n", "def f : Nat → List UInt8 →\n    UInt64 → UInt64 → UInt64\n"))
F(FB.replace("def f : Nat", "def f :\n  Nat"))
F(FB.replace("    ", "").replace("  | ", "| "))
F(FB.replace("\n  | ", " | "))
F(FB.replace("| 0, x, i, a => a", "| 0, x, i, a => a;") if False else FB.replace("  | ", "   | "))
F(FB.replace(" | n + 1", " | n+1"))
F(FB.replace("(i + 1)", "(i+1)"))
F(FB.replace("(i + 1)", "(1 + i)"))
F(FB.replace("→ UInt64 → UInt64 → UInt64", "→ (UInt64) → UInt64 → UInt64"))
F(FB.replace("List UInt8 → UInt64 → UInt64 → UInt64", "(List UInt8) → UInt64 → UInt64 → UInt64"))
F(FB.replace("Nat →", "(Nat) →"))
F("def f (n : Nat) : List UInt8 → UInt64 → UInt64 → UInt64\n  | x, i, a => a\n" if False else "def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | .zero, x, i, a => a\n  | .succ n, x, i, a => f n x (i + 1) (a + rd x i)\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\ntermination_by n => n\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n\ndef f2 := 0\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n  | n + 1, x, i, a => a\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n  | 0, x, i, a => a\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => if i < len x then f n x (i + 1) (a + rd x i) else f n x (i + 1) a\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + f n x (i + 1) 0)\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + g (rd x i))\n".replace("def f", "def g (a : UInt64) : UInt64 := a + 1\ndef f"))
# lambda / point-free / tuple / structure forms
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64 := fun n x i a => match n with | 0 => a | n + 1 => f n x (i + 1) (a + rd x i)\n")
F("def f (n : Nat) (x : List UInt8) (i a : UInt64) : UInt64 := if n == 0 then a else f (n - 1) x (i + 1) (a + rd x i)\n")
F("def f (n : Nat) (x : List UInt8) (i a : UInt64) : UInt64 :=\n  match n with\n  | 0 => a\n  | Nat.succ k => f k x (i + 1) (a + rd x i)\n")
F("def f (n : Nat) (x : List UInt8) (i a : UInt64) : UInt64 :=\n  match n with\n  | 0 => a\n  | k + 1 => f k x (i + 1) (a + rd x i)\n")
F("def f : (n : Nat) → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n")
F("def f : Nat → (x : List UInt8) → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n", "def m (x : List UInt8) : List UInt8 :=\n  put [] (f (len' x) x 0 0)\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n", "def m (x : List UInt8) : List UInt8 := Id.run do\n  return put [] (f (len' x) x 0 0)\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n", "def m (input : List UInt8) : List UInt8 := put [] (f (len' input) input 0 0)\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n", "def m (x : List UInt8) : List UInt8 := put [] <| f (len' x) x 0 0\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n", "def m (x : List UInt8) : List UInt8 := let r := f (len' x) x 0 0; put [] r\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n", "def m (x : List UInt8) : List UInt8 := let r := f (len' x) x 0 0\n  put [] r\n")
F("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n", "def m (x : List UInt8) : List UInt8 := put (put [] (f (len' x) x 0 0)) (f (len' x) x 1 0)\n")

if DUMP:
    for i, (cls, src) in enumerate(P):
        assert cls and " " not in cls, (i, cls)
        open(f"{OUT}/p{i:03d}.lean", "w").write(src)
    open(f"{OUT}/classes.txt", "w").write("".join(f"p{i:03d} {cls}\n" for i, (cls, _) in enumerate(P)))
    print(len(P), "probes written to", OUT); sys.exit(0)
rows = []
def nano(i, src):
    d = f"{OUT}/p{i}"; open(d + ".lean", "w").write(src)
    r = subprocess.run([NR, B2, d + ".lean", d + ".bin"], capture_output=True, text=True, timeout=600)
    return os.path.getsize(d + ".bin") > 0 if os.path.exists(d + ".bin") else False
def lean(i, src):
    d = f"{OUT}/p{i}"; open(d + "_l.lean", "w").write(PRE + "\n" + src)
    p = subprocess.run(["lean", d + "_l.lean"], capture_output=True, text=True, timeout=600)
    open(d + "_l.out", "w").write(p.stdout + p.stderr)
    return "error" not in (p.stdout + p.stderr).split("warning")[0] and "error:" not in p.stdout + p.stderr
def one(a):
    i, (cls, src) = a; return (i, cls, nano(i, src), lean(i, src), src)
with ThreadPoolExecutor(8) as ex: rows = list(ex.map(one, enumerate(P)))
import json
json.dump(rows, open(f"{OUT}/rows.json", "w"))
for i, cls, n, l, src in rows: print(i, cls or "-", "NANO_ok" if n else "NANO_REJ", "LEAN_ok" if l else "LEAN_err")
