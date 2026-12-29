#!/usr/bin/env python3
"""fun_probe.py DIR [SEED [STEP]] : definitions written with `fun` / `λ` or with equations, and the names in patterns
(Testing/notes/FE_FUN.md), nano vs REAL Lean.  Fixed texts (accept, reject, layout, attributes, constructor names and
repeated names in patterns), and lit_probe.py's LITERAL-ONLY operands in every position the rewrite touches (the body of a
`fun`, of a clause of names, of a literal clause, operands inside them, arguments at the call).  nano must reject the text
or print what Lean's `#eval` prints, accept the texts marked must (`+`) and refuse the ones marked `-`.  STEP k: every position with every k-th
literal (default 3).  DIR as feat_fuzz.py's.  Exit 1 on any finding.  Random programs: feat_fuzz.py, feature `fun`.
UNPROVEN test glue."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
STEP = int(sys.argv[3]) if len(sys.argv) > 3 else 3
W = ("def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)\n")
M = "def m (x : List UInt8) : List UInt8 := w (g (rd x 0) (rd x 1))\n"
H = "def h (a : UInt64) : UInt64 := a * 3 + 1\n"
A = "UInt64 → "
P = []   # (name, text, must)
def add(d, call, must, nm=None):
    P.append(((nm or d).replace("\n", "⏎"), f"{H}{d}\ndef g (a b : UInt64) : UInt64 := {call}\n{W}{M}" if call else f"{H}{d}\n", must))
C3, C2, C1 = "k a b 7", "k a b", "k a + b"
# ---- three parameters; `+` first: nano must accept
for b in ["+fun a b c => a + b * c", "+λ a b c => a + b * c", "+fun a b c ↦ a + b * c", "+λ a b _ ↦ a + b", "+fun _ _ _ => 5", "+fun (a b c : UInt64) => a - c",
          "+fun (a : UInt64) (b : UInt64) (c : UInt64) => a - c", "+fun (a : UInt64) b (_ : UInt64) => a - b", "+fun a => fun b c => a - c", "+fun a => fun b => fun c => a - c",
          "+fun (a : UInt64) => λ (b c : UInt64) ↦ a - c", "+\n  fun a b c => a - b", "+fun\n    a b\n    c =>\n    a - b", "+fun a b c => let d := a + b; d * c",
          "+fun a b c =>\n  let d := a + b\n  d * c", "+fun a b c => if a < b then c else a", "+fun a b c => if a > b && b != 3 then 1 else 0",
          "+fun a b c => match a with | 0 => b | n => n + c", "+fun a b c => match a, b with | 0, _ => c | _, 3 => 1 | _, _ => 2", "+fun a a b => a - b", "+fun h k c => h - k",
          "+fun a b c => a |> h", "+fun a b c => h <| a + b", "+λa b c=>a-b", "+fun a b c =>\na - b", "+fun a b => fun | 0 => a | n => n - b", "+fun a => fun b => fun | c => c - a", "fun none b c => none - b",
          "fun a => fun | 0, c => c | _, _ => a", "fun a b => a", "fun a b c d => a", "fun a b => fun c => h", "(fun a b c => a)", "fun (a b : UInt64 → UInt64) c => a", "fun (a b c : Nat) => a",
          "fun (a b c : Buf) => a", "fun (a b) c => a", "fun a b c : UInt64 => a", "fun a b c -> a", "fun a b c = a", "fun a, b, c => a", "fun a b (c) => a", "fun match b c => b", "fun 1 b c => b",
          "fun a b c => k a b c", "fun(a b c : UInt64) => a", "fun a b c => a > b", "fun a b c =>", "fun => a", "fun () => 1", "fun", "λ", "fun a b c => fun => a", "fun a b c => ↦ a", "fun a b => ↦ c => a",
          "fun a b c => (fun d => d) a", "fun a b c => let d := fun e => e; a", "h", "fun {a} b c => b", "fun a b c => a\n", "fun (a b c : UInt64 := 3) => a", "fun ((a b c) : UInt64) => a", "@fun a b c => a"]:
    add(f"def k : {A * 3}UInt64 := {b.lstrip('+')}", C3, b[0] == "+")
for b in ["+| a, b, c => a - b", "+\n  | a, b, c => a - b", "+\n| a, b, c => a - b", "+| a, _, _ => a", "+| _, _, _ => 5", "+\n  | a, b, c =>\n    let d := a - b\n    d * c",
          "+| a, b, c => match a with | 0 => b | _ => c", "+| a, b => fun c => a - b + c", "| a, a, b => a", "| 0, _, _ => 1 | _, _, _ => 3", "| a, b, c ↦ a", "| none, b, c => b", "| a, b, c => a | 0, _, _ => 5",
          "| match, b, c => b", "| a, b => a", "| (a), b, c => a", "| a b c => a", "| a, b, c, d => a", "| a, b, c => fun d => a", "| a, b, => a", "| , a, b => a", "| a, b, c", "| a, b, c => a,", "\n  | a, b,\n    c => a - c"]:
    b1 = b.lstrip("+"); add(f"def k : {A * 3}UInt64{'' if b1[0] == chr(10) else ' '}{b1}", C3, b[0] == "+")
# ---- two and one parameters by equations
for b in ["+| 0, _ => 5 | _, 3 => 7 | _, _ => 9", "+\n  | 0, _ => 5\n  | _, 3 => 7\n  | _, _ => 9", "+| _, 0 => 5 | 1, 1 => 7 | _, _ => 9", "+:= fun | 0, _ => 5 | _, _ => 9", "+| 0, 1 => 5 | 1, 0 => 7 | _, _ => 9",
          "| 0, 1 => 5 | 0, 1 => 7 | _, _ => 9", "| 0, _ => 5", "| 0, a => a | _, _ => 5", "| (a, b), c => a", "| 0 => fun b => b | n => fun b => n", "| 0, _ => 5 | _ => 9", "| _, _ => 1 | 0, 0 => 2"]:
    b1 = b.lstrip("+"); add(f"def k : {A * 2}UInt64{'' if b1[0] == chr(10) else ' '}{b1}", C2, b[0] == "+")
for b in ["+| 0 => 5 | n => n + 1", "+\n  | 0 => 5\n  | 1 => 6\n  | n => n - 1", "+\n  | 0 | 3 => 5\n  | _ => 1", "+| n => n + 1", "+| _ => 7", "+:= fun | 0 => 5 | n => n", "+:= fun\n  | 0 => 5\n  | n => n + 2",
          "+:= fun n => match n with | 0 => 5 | m => m", "+| 0x10 => 1 | _ => 2", "+| 18446744073709551615 => 1 | _ => 2", "+\n| 0 => 5\n| n => n", "+| n => match n with | 0 => 1 | _ => 2",
          "| 0 => (match 3 with | 0 => 1 | _ => 2) | n => n", "| 0 => 1 | n => (let d := n; d) + 1", "| 0 => 1 | n => let d := (match n with | 1 => 4 | _ => 5); if d < 3 then 1 else 2", "| 0 => 1 | n => if (match n with | 1 => 4 | _ => 5) < 3 then 1 else 2", "| n => let d := (let (y, _) := (n, 3); y); if d == 4 then 1 else 2", "+| 0 => 1 | n => let d := n + 1; match d with | 3 => 4 | _ => 5", "+| 0 => 5 | n => if n > 3 && n != 7 then n else 1", "+:= λ | 0 => 5 | n => n", "| 0 => 5 | 0 => 6 | n => n", "| n => n | 0 => 5", "| 0 => 5",
          "| 5 - 7 => 1 | _ => 2", "| 0 => k 1 | n => n", "| 0 => 5 | none => none", "| n + 1 => n | 0 => 1", ":= fun | 0 ↦ 5 | n ↦ n", "| 0 ↦ 5 | n ↦ n", ":= h", ":= h 1", "",
          "| 18446744073709551616 => 1 | _ => 2", "\n| 0 => 5\n  | n => n", "\n  | 0 => 5\n| n => n", "| true => 1", "| 0 => match 3 with | 0 => 1 | _ => 2 | n => n", ":= | 0 => 5 | n => n", ":= fun 0 => 5",
          ":= fun | 0 => 5 | n => n\nwhere z := 1", "| 0 => 5 | n@m => n", "| .zero => 5 | n => n", "| (0) => 5 | n => n"]:
    b1 = b.lstrip("+"); add(f"def k : {A}UInt64{'' if b1[:1] == chr(10) else ' '}{b1}", C1, b[:1] == "+")
# ---- headers and types
for d, c in [("+def k (c : UInt64) : UInt64 → UInt64 := fun b => c - b", C2), ("+def k (c : UInt64) : UInt64 → UInt64 := fun c => c", C2), ("+def k (c : UInt64) : UInt64 → UInt64 | 0 => c | n => n", C2),
             ("+def k (c : UInt64) : UInt64 → UInt64 | 0 => c | c => c + 1", C2), ("+def k (c d : UInt64) : UInt64 → UInt64 | n => n - d", "k a b 9"), ("+def k : (UInt64) → (UInt64) := fun b => b + 1", C1),
             ("+def k : UInt64 -> UInt64 -> UInt64 := fun b c => b - c", C2), ("+def k : UInt64 → UInt64 × UInt64 := fun b => (b, b + 1)", "let (c, d) := k a; c * d"),
             ("+def k : UInt64 × UInt64 → UInt64 := fun p => let (b, c) := p; b - c", "k (a, 3)"), ("+def k : UInt64 × UInt64 → UInt64 | (b, c) => b - c", "k (a, 3)"),
             ("+def k : UInt64 × UInt64 → UInt64 → UInt64 := fun p c => let (b, d) := p; b - c + d", "k (a, 3) b"), ("+def k : Buf → UInt64 → Buf := fun b i => bpush b i", "bget (k bnew a) 0"),
             ("+def k : UInt64 → Buf → UInt64 | i, b => bget b i", "k 0 (bpush bnew a)"), ("+def fun1 : UInt64 → UInt64 := fun funx => funx", "fun1 a"),
             ("+def k : UInt64 → UInt64 := fun b => b\ndef l : UInt64 → UInt64 | 0 => 3 | n => k n\ndef p : UInt64 → UInt64 → UInt64 := fun a b => l a + k b", "p a b"),
             ("def k (e : UInt64) : UInt64 := fun b => b", C2), ("def k (c : UInt64) : UInt64 → UInt64 := fun b c => b", C2), ("def k : (UInt64 → UInt64) := fun b => b + 1", C1), ("def k : (UInt64 → UInt64) → UInt64 := fun b => 1", "k h"),
             ("def k : (UInt64 → UInt64) → UInt64 → UInt64 := fun f b => f b", "k h a"), ("def k : UInt64 → (UInt64 → UInt64) := fun b c => b + c", C2), ("def k : UInt64 := fun b => b", C1), ("def k := fun b => b + 1", C1),
             ("def k : UInt64 × UInt64 → UInt64 | (b, b) => b - 3", "k (a, 3)"), ("def k : UInt64 × UInt64 → UInt64 := fun (b, c) => b - c", "k (a, 3)"),
             ("def k : Nat → UInt64 → UInt64 := fun n a => a", "k 3 a"), ("def k : Nat → UInt64 → UInt64 := fun | 0, a => a | n + 1, a => k n (a + 1)", "k 3 a"),
             ("+def k : Nat → UInt64 → UInt64 := fun n a => match n with | 0 => a | n + 1 => k n (a + 1)", "k 3 a"), ("def k (c : UInt64) : Nat → UInt64 → UInt64 | 0, a => c | n + 1, a => k c n (a + 1)", "k b 3 a"),
             ("+def k : UInt64 → Nat → UInt64\n  | a, 0 => a\n  | a, n + 1 => k (a + 1) n", "k a 3"), ("+def k : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => k n (a + 1)", "k 3 a"),
             ("def k : UInt64 → UInt64 → UInt64 := fun b => | 0 => b | n => n", C2), ("def k : UInt64 → Nat := fun b => 3", C1), ("def k : UInt64 → UInt32 := fun b => 3", C1), ("def k : α → UInt64 := fun b => 3", C1)]:
    add(d.lstrip("+"), c, d[0] == "+")
for d in ["def m : List UInt8 → List UInt8 := fun x => put [] (rd x 0)", "def m : List UInt8 → List UInt8 | x => put [] (rd x 0)",
          "def k : List UInt8 → UInt64 → UInt64 := fun x i => rd x i + 1\ndef m (x : List UInt8) : List UInt8 := put [] (k x 1)"]: add(d, None, True)   # (whole programs)
for at in ["@[inline] ", "private ", "@[specialize] ", "@[noinline] ", "/-- doc -/\n"]:
    for d in ["def k : UInt64 → UInt64 := fun b => b + 1", "def k : UInt64 → UInt64 | 0 => 5 | n => n + 1", "def k : UInt64 → UInt64 | n => n + 1"]: add(at + d, C1, True)
add("section\ndef k : UInt64 → UInt64 | b => b + 1\nend", C1, True)
add("def k : /- c -/ UInt64 → -- c\n  UInt64 := /- c -/ fun -- c\n  b /- c -/ => b + 1", C1, True)
# ---- a `match` on the def's own counter (Testing/notes/COUNTER.md); mark `-`: nano must refuse it, whatever Lean says
Z, N = "| 0 => a", "| j + 1 => k j (a + 3)"
for mk, d, c in [
    ("+", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {Z} {N}", "k 3 a"), ("+", f"def k (n : Nat) (a : UInt64) : UInt64 :=\n  match n with\n  {Z}\n  {N}", "k 3 a"),
    ("+", f"def k : Nat → UInt64 → UInt64 := fun n a => match n with {Z} {N}", "k 3 a"), ("+", f"def k (n : Nat) : UInt64 → UInt64 := fun a => match n with {Z} {N}", "k 3 a"),
    ("+", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | n + 1 => k n (a + 3)", "k 3 a"),      # the predecessor has the counter's name
    ("+", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {N} {Z}", "k 3 a"),                            # the step clause first: Lean reads the same function
    ("+", "def k (n : Nat) (a b : UInt64) (c : UInt64) : UInt64 := match n with | 0 => a - b + c | j + 1 => k j b (c + 1) a", "k 4 a b 2"),
    ("+", "def k (n : Nat) (a b c : UInt64) (d : Buf) : UInt64 := match n with | 0 => a - b + c + bget d 0 | j + 1 => k j b c a (bpush d a)", "k 4 a b 2 bnew"),
    ("+", "def k (n : Nat) (p : UInt64 × UInt64) (a : UInt64) : UInt64 := match n with | 0 => (let (x, y) := p; x - y + a) | j + 1 => let (x, y) := p; k j (y, x + a) (a + 1)", "k 3 (a, b) 5"),
    ("+", "def k (n : Nat) (p : (UInt64 × UInt64)) (a : UInt64) : UInt64 × UInt64 := match n with | 0 => (a, a) | j + 1 => let (x, y) := p; k j (y, x + a) (a + 1)", "let (c, d) := k 3 (a, b) 5; c - d"),
    ("+", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => (match a with | 0 => 7 | x => x + 1) | j + 1 => if a < 5 then 9 else k j (a - 3)", "k 9 a"),
    ("+", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | j + 1 => let v : UInt64 := k j (a + 1); v * 3", "k 3 a"),
    ("+", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {Z} {N}\ndef l (i : Nat) (a : UInt64) : UInt64 := match i with | 0 => k 2 a | j + 1 => l j (k 1 a)", "l 2 a"),
    ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | j + 1 => j + a", "k 3 a"),            # the predecessor as a number
    ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | j + 1 => k j (a + j)", "k 3 a"), ("+", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | j + 1 => if j == 1 then 7 else k j a", "k 3 a"),
    ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | j + 1 => k (j - 1) a", "k 3 a"), ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | j + 1 => k (j) a", "k 3 a"),
    ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | j + 1 => let i := j; k i a", "k 3 a"), ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | j + 1 => k j (UInt64.ofNat j)", "k 3 a"),
    ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | j + 1 => k n (a + 1)", "k 3 a"),       # the whole counter in an arm
    ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => n | j + 1 => k j a", "k 3 a"), ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => k n a | j + 1 => k j a", "k 3 a"),
    ("-", f"def n (a : UInt64) : UInt64 := a * 5\ndef k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => n a {N}", "k 3 a"), ("-", f"def n (a : UInt64) : UInt64 := a * 5\ndef k (n : Nat) (a : UInt64) : UInt64 := match n with {Z} | j + 1 => k j (n a)", "k 3 a"),
    ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match a with {Z} {N}", "k 3 a"),                              # a match on something else than the counter
    ("-", "def k (a : UInt64) : UInt64 := match a with | 0 => 1 | j + 1 => j", "k a"), ("-", "def k (a b : UInt64) : UInt64 := match a with | 0 => b | j + 1 => k j b", "k a b"),
    ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n + 1 with | 0 => a | j + 1 => k j a", "k 3 a"), ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match (n) with {Z} {N}", "k 3 a"),
    ("-", "def k (x : List UInt8) (a : UInt64) : UInt64 := match x with | 0 => a | j + 1 => a", "a"), ("-", "def o (a : UInt64) : UInt64 := a\ndef k (a : UInt64) : UInt64 := match o with | 0 => a | j + 1 => a", "k a"),
    ("-", f"def k (n : Nat) (n : UInt64) (a : UInt64) : UInt64 := match n with {Z} | j + 1 => k j a a", "k 3 a b"),  # the counter's name taken by another parameter
    ("-", f"def k (n : Nat) (a : UInt64) (n : UInt64) : UInt64 := match n with {Z} | j + 1 => a", "k 3 a b"), ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := let n := a; match n with {Z} {N}", "k 3 a"),
    ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | a + 1 => a", "k 3 a"), ("-", "def k (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | a + 1 => k a a", "k 3 a"),
    ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {N}", "k 3 a"), ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {Z}", "k 3 a"),   # an arm too few, too many, of another shape
    ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {Z} {N} | _ => a", "k 3 a"), ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {Z} {Z} {N}", "k 3 a"),
    ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with | 1 => a {N}", "k 3 a"), ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {Z} | j + 2 => k j a", "k 3 a"),
    ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {N} {N}", "k 3 a"), ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with | j => a {N}", "k 3 a"),
    ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n, a with | 0, a => a | j + 1, a => k j a", "k 3 a"), ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := match n with {Z} | j + 1 => k j a a", "k 3 a"),
    ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := 1 + match n with {Z} {N}", "k 3 a"), ("-", f"def k (n : Nat) (a : UInt64) : UInt64 := (match n with {Z} {N})", "k 3 a"),
    ("+", "def k (a : UInt64) (n : Nat) : UInt64 := match n with | 0 => a | j + 1 => k (a + 3) j", "k a 3"),           # the counter at any place
    ("+", "def k (a : UInt64) (n : Nat) (c : UInt64) : UInt64 := match n with | 0 => a - c | j + 1 => k c j (a * 3)", "k a 5 b"), ("+", "def k : UInt64 → Nat → UInt64 → UInt64 := fun a n c => match n with | 0 => a - c | j + 1 => k c j (a + 1)", "k a 4 b"),
    ("+", "def k : UInt64 → UInt64 → Nat → UInt64\n  | a, c, n + 1 => k c (a + 1) n\n  | a, c, 0 => a - c", "k a b 3"), ("+", "def k (a : UInt64) (n : Nat) (c : UInt64) : UInt64 := match n with | 0 => a | j + 1 => k (k a j c) j (c + 1)", "k a 3 b"),
    ("+", "def k (a : UInt64) (n : Nat) (p : Nat) : UInt64 := match n with | 0 => a | j + 1 => k (a + 1) j p", "k a 3 4"), ("-", "def k (a : UInt64) (n : Nat) (p : Nat) : UInt64 := match n with | 0 => a | j + 1 => k (a + 1) p j", "k a 3 4"),
    ("-", "def k (a : UInt64) (n : Nat) : UInt64 := match n with | 0 => a | j + 1 => k (a + j) j", "k a 3"), ("-", "def k (a : UInt64) (n : Nat) : UInt64 := match n with | 0 => a | j + 1 => k j a", "k a 3"),
    ("-", "def k (a : UInt64) (n : Nat) : UInt64 := match n with | 0 => a | j + 1 => k (a + 1) (j - 1)", "k a 3"), ("-", "def k : UInt64 → Nat → UInt64\n  | a, 0 => a\n  | n + 1, a => k n a", "k a 3"),
    ("-", "def k (a : UInt64) (n : Nat) : UInt64 := match n with | 0 => a | j + 1 => k (a + 1) j", "k a (let z := 3; z)"), ("-", "def k (a : UInt64) (n : Nat) : UInt64 := match n with | 0 => a | a + 1 => k a a", "k a 3")]:
    add(d, c, {"+": True, "-": None}[mk])
# ---- `fun` anywhere else: closures, out of scope
for e in ["let f := fun z => z + 1; f a", "a |> fun z => z + 1", "(fun z => z + 1) a", "(λ z ↦ z + 1) a", "h (fun z => z)", "let λ := a; a", "a ↦ a", "let fun := a; a", "if a == 1 then fun else b", "match a with | 0 => 1 | n ↦ n"]:
    add("", e, False, e)
add("def fun (a : UInt64) : UInt64 := a", "a", False); add("def k : UInt64 → UInt64 := fun fun => fun", C1, False)
# ---- names in patterns: Lean's constructors and repeated names (accepted before this stage)
for c in ["none", "some", "true", "false", "isTrue", "isFalse", "rfl"]:
    for e in [f"match a with | {c} => 1", f"match a with | 0 => 1 | {c} => 2", f"let ({c}, y) := (a, b); y", f"let (y, {c}) := (a, b); y", f"match (a, b) with | (y, {c}) => y"]: add("", e, False, e)
    add("", f"let {c} := a; {c} + b", c not in ("rfl", "true", "false", "none", "some"), f"let {c}"); add(f"def k ({c} : UInt64) : UInt64 := {c}", C1, c not in ("rfl", "true", "false", "none", "some"))   # `true`, `false`: values of `Bool`, `none`, `some`: values of `Option`: no local names in nano (OPTION_DESIGN.md, decision 5)
    add(f"def f : Nat → UInt64 → UInt64\n  | 0, {c} => 1\n  | n + 1, a => f n a", "f 3 a", False); add(f"def f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | {c} + 1, a => 7", "f 3 a", False)
for e in ["let (y, y) := (a, b); y", "match (a, b) with | (y, y) => y", "let (y, y) := (b, a); 3"]: add("", e, False, e)
for c in ["trivial", "pure", "default", "id", "get", "none1", "nones", "non", "ok", "error", "nil", "isTrue1", "Some", "h", "zero"]: add("", f"match a with | 0 => 1 | {c} => {c} + b", True, f"pattern {c}")
add("", "let (y, _) := (a, b); let (y, z) := (y + 1, b); y - z", True, "shadowing in a second let"); add("", "let (_, _) := (a, b); a", True, "let (_, _)")
# ---- pattern variables named like a def, a parameter, a namespaced constructor; repeated names in nested patterns and fuel clauses
for c in ["h", "k", "g", "a", "nil", "cons", "zero", "succ", "mk", "inl", "__", "_x", "x_"]:
    add(f"def k (a : UInt64) : UInt64 → UInt64 | 0 => a | {c} => {c} + 1", C2, True, f"equation pattern {c}")
    add("", f"match a with | 0 => 1 | {c} => {c} + b", True, f"match pattern {c}"); add("", f"let ({c}, y) := (a, b); {c} - y", True, f"let pattern {c}")
for e in ["let (x, (y, x)) := (a, (b, a)); x", "let ((x, x), y) := ((a, b), a); x", "match (a, (b, a)) with | (x, (y, x)) => x", "match a, b with | x, x => x"]: add("", e, False, e)
for z, st in [("0, a, a", "n + 1, a, b"), ("0, a, b", "n + 1, a, a"), ("0, a, b", "n + 1, n, b"), ("0, a, b", "a + 1, a, b"), ("0, none, b", "n + 1, a, b"), ("0, a, b", "n + 1, a, some")]:
    add(f"def k : Nat → {A * 2}UInt64\n  | {z} => 1\n  | {st} => 2", "k 3 a b", False, f"fuel | {z} | {st}")
# ---- the multi-byte tokens next to names, numbers, parentheses, comments, and at the end of the text
for b in ["+λa↦a", "+λa b↦a-b", "+fun a↦(a)", "+λ_↦5", "+λ(a : UInt64)↦a", "+fun a↦-- c\n a", "+λ/- c -/a↦a", "aλ => a", "λ1 => a", "λλ a => a", "fun a ↦↦ a", "fun a ↦=> a", "funa => a", "fun a =>↦ a", "fun a → a", "Λ a => a"]:
    n = b.count("a b") + 1; add(f"def k : {A * n}UInt64 := {b.lstrip('+')}", "k a b" if n == 2 else "k a", b[0] == "+")
for t in ["λ", "↦", "fun", "λ a", "fun a ↦", "def z : UInt64 → UInt64 := λ", "def z : UInt64 → UInt64 := fun a ↦", "def z : UInt64 → UInt64 := fun a", "\u03bb".encode().decode("unicode_escape") + "a"]:
    P.append((f"text ends with {t}", f"{H}def g (a b : UInt64) : UInt64 := a\n{W}{M}{t}", False))
# ---- literal-only operands
from lit_probe import LIT
CT = [(f"def k : {A * 2}UInt64 := fun x y => @", C2), (f"def k : {A * 2}UInt64 := fun x y => (@) + x", C2), (f"def k : {A * 2}UInt64 := fun x y => if @ > 1 && x == 0 then 111 else 222", C2),
      (f"def k : {A * 2}UInt64 := fun x y => match @, y with | 0, 0 => 111 | _, _ => 222", C2), (f"def k : {A * 2}UInt64 := fun x => fun y => let c := @; if c == 0 then x else y", C2),
      (f"def k : {A * 2}UInt64 := fun (x y : UInt64) => h (@)", C2), (f"def k : {A * 2}UInt64 | x, y => @", C2), (f"def k : {A * 2}UInt64 | x, y => (@) + y", C2),
      (f"def k : {A * 2}UInt64 | x, y => if @ < 1 then x else y", C2), (f"def k : {A * 2}UInt64 | 0, _ => @ | _, 0 => 5 | _, _ => 222", C2), (f"def k : {A * 2}UInt64 | 0, 0 => 111 | _, _ => @", C2),
      (f"def k : {A * 2}UInt64 | 0, 0 => 111 | _, _ => 222", "k (@) b"), (f"def k : {A * 2}UInt64 | 0, 0 => 111 | _, _ => 222", "k b (@)"), (f"def k : {A}UInt64 | 0 => @ | n => n + 1", C1),
      (f"def k : {A}UInt64 | 0 => 111 | n => @", C1), (f"def k : {A}UInt64 | 0 => 111 | n => if @ == 0 then n else 222", C1), (f"def k : {A}UInt64 | 0 | 1 => 111 | _ => 222", "k (@)"),
      (f"def k : {A}UInt64 := fun x => if x == 0 then 111 else 222", "k (@)"), (f"def k : {A}UInt64 := fun x => if x == 0 then 111 else 222", "k <| @"), (f"def k : {A}UInt64 := fun | 0 => 111 | _ => 222", "@ |> k"),
      (f"def k : {A}UInt64 × UInt64 := fun x => (@, x)", "let (c, d) := k a; if c == 0 then d else 222")]
for j, (d, c) in enumerate(CT):
    for i, l in enumerate(LIT):
        if (i + j) % STEP == 0 or l.isdigit(): add(d.replace("@", l), c.replace("@", l), l == "7" and "&&" not in d)

if __name__ == "__main__":
    # the names Lean reads as constants in a pattern = FunSpec.ctors and the reserved word `rfl`
    import re, subprocess
    R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../..")
    dump = subprocess.run(["lean", "--run", f"{R}/Testing/nano/v2self/names/dump_ctors.lean"], capture_output=True, text=True, check=True).stdout.split()
    spec = open(f"{R}/Nano/Lexer/FunSpec.lean").read().split("def ctors", 1)[1].split("/--")[0]
    ct = ["".join(chr(int(b)) for b in re.findall(r"1, (\d+)", w)) for w in re.findall(r"\[(14, [^\]]*)\]", spec)]
    assert sorted(ct + ["rfl"]) == dump, (ct, dump)
    argv, sys.argv = sys.argv, ["feat_fuzz", sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else "1", "0"]
    import feat_fuzz as F
    from multiprocessing import Pool
    INS = [[0, 0], [1, 0], [3, 7], [0, 1], [1, 1], [16, 3], [255, 2]]
    with Pool(F.JOBS) as pool:
        nres = pool.map(F.nano, [(f"u{i}", t, INS) for i, (_, t, _) in enumerate(P)], 8)
        items = [(f"u{i}", t, "m", INS, any(v is not None for v in n.values())) for i, ((_, t, _), n) in enumerate(zip(P, nres))]
        # a text nano accepts is checked alone (no namespace wrapper), the others in batches
        lres = dict(zip([it[0] for it in items if it[4]], pool.map(F.lean_one, [it[:4] for it in items if it[4]], 4)))
        rest = [it for it in items if not it[4]]
        for d in pool.imap_unordered(F.lean_batch, [(f"u{j}", rest[j:j + 1]) for j in range(len(rest))], 4): lres.update(d)
    acc = both = fails = 0; nar = []
    for i, ((name, t, must), n) in enumerate(zip(P, nres)):
        l = lres[f"u{i}"]; x = F.verdict(n, l)
        if must is None and any(v is not None for v in n.values()): fails += 1; print(f"ACCEPTED (nano must refuse it): {name}")
        elif x is None: acc += 1
        elif x != "skip": fails += 1; print(f"{x[0]}: {name}: {x[1]}")
        elif must: fails += 1; print(f"REJECTED (a supported form; Lean {'rejects it too' if l is None else 'accepts it'}): {name}")
        elif l is None: both += 1
        else: nar.append(name)
    if "-v" in argv: print("\n".join("narrow: " + n for n in nar))
    print(f"fun_probe: {len(P)} texts on {' '.join(t[0] for t in F.TARGETS)}: {acc} accepted with Lean's output, {len(nar)} narrow (Lean-valid, nano rejects), {both} rejected by both, {fails} FAIL")
    sys.exit(1 if fails or acc < 200 else 0)
