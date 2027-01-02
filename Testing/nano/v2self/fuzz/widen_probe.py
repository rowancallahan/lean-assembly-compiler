#!/usr/bin/env python3
"""widen_probe.py DIR : the front-end widenings (keep_round1_frontnarrow, keep_round1_fetrivia; fuel-loop spellings, keep_round1_fefuel) vs REAL Lean.  Every probe is elaborated by Lean
(Prelude inlined, plain `lean`, with `#eval m` on a fixed input) and compiled by B2 (RISC-V) and GA_arm (native A64)
under qemu, and by N_x86 (native x86-64; main_checks X86=1) when DIR has N_x86.bin and shim_x86.  FAIL (exit 1): nano accepts a text Lean rejects (GAP), or nano's output differs from Lean's `#eval`
(MEANING), or a `attr refused:` text is accepted, or an `attr:` text (not marked narrow) is rejected.  Lean-valid texts nano rejects are listed as narrow (allowed).  DIR holds B2.bin GA_arm.bin shim_rv shim_arm (and N_x86.bin shim_x86).
UNPROVEN test glue."""
import os, re, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
D = sys.argv[1]
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
INP = bytes([7, 200, 3, 0, 255])
M = lambda body: f"def m ( x : List UInt8 ) : List UInt8 := {body}\n"
FU = "def f : Nat ARR UInt64 ARR UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("put [ ] ( f 3 ( rd x 0 ) )")
G1 = "def g1 ( a : UInt64 ) : UInt64 := a * 3 + 1\n\n"
G3 = "def g ( a : UInt64 ) ( b : UInt64 ) ( c : UInt64 ) : UInt64 := a + b\n\n"
WD = "def w ( a : UInt64 ) : List UInt8 := put [ ] a\n\n"
FH = "def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n"
FM = "\n" + M("put [ ] ( f (len' x) x 0 0 )")
P = [
 # hex numerals (Lean's numberLit: 0x / 0X, hex digits of either case)
 ("hex: 0xFF", M("put [ ] ( 0xFF + rd x 0 )")),
 ("hex: 0xff lower", M("put [ ] ( 0xff &&& rd x 1 )")),
 ("hex: 0X1f prefix X", M("put [ ] ( rd x 2 * 0X1f )")),
 ("hex: largest 0xFFFFFFFFFFFFFFFF", M("put ( put [ ] ( rd x 0 + 0xFFFFFFFFFFFFFFFF ) ) ( ( rd x 1 + 0xFFFFFFFFFFFFFFFF ) >>> 56 )")),
 ("hex: 0x0", M("put [ ] ( 0x0 + rd x 3 )")),
 ("hex: fuel 0x10", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("put [ ] ( f 0x10 ( rd x 0 ) )")),
 ("hex: match arm on a hex value", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 0x70\n  | _ => 0xA\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("hex: shift amount 0x3", M("put [ ] ( rd x 1 >>> 0x3 )")),
 ("hex reject: 0x (no digits)", M("put [ ] ( 0x + rd x 0 )")),
 ("hex reject: 0xG", M("put [ ] ( 0xG + rd x 0 )")),
 ("hex reject: 0x1G", M("put [ ] ( 0x1G + rd x 0 )")),
 ("hex reject: 2^64 = 0x10000000000000000 (narrow: Lean wraps)", M("put [ ] ( 0x10000000000000000 + rd x 0 )")),
 ("hex reject: 00x1", M("put [ ] ( 00x1 + rd x 0 )")),
 # `_` digit separators (Lean's takeDigitsFn: `_`s only before a digit; decodeNatLitVal? skips them; `0_…` is ill-formed)
 ("sep: 1_000", M("put ( put [ ] ( 1_000 + rd x 0 ) ) ( ( 1_000 + rd x 0 ) >>> 8 )")),
 ("sep: 1__0 double", M("put [ ] ( 1__0 + rd x 0 )")),
 ("sep: 1_2_3 several", M("put [ ] ( 1_2_3 + rd x 0 )")),
 ("sep: 00_1 leading zeros", M("put [ ] ( 00_1 + rd x 0 )")),
 ("sep: largest 18_446_744_073_709_551_615", M("put [ ] ( rd x 0 + 18_446_744_073_709_551_615 )")),
 ("sep: hex 0x1_0", M("put [ ] ( 0x1_0 + rd x 0 )")),
 ("sep: hex 0x_1F after the prefix", M("put [ ] ( 0x_1F + rd x 0 )")),
 ("sep: hex 0X_a__b", M("put [ ] ( 0X_a__b &&& rd x 1 )")),
 ("sep: hex 0xFFFF_FFFF_FFFF_FFFF", M("put [ ] ( rd x 0 + 0xFFFF_FFFF_FFFF_FFFF )")),
 ("sep: fuel 1_0", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("put [ ] ( f 1_0 ( rd x 0 ) )")),
 ("sep: match arm pattern and value", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 1_0 => 1_1\n  | _ => 0x_A\n\n" + M("put ( put [ ] ( g ( rd x 0 + 3 ) ) ) ( g ( rd x 2 ) )")),
 ("sep: shift amount 00_3", M("put [ ] ( rd x 1 >>> 00_3 )")),
 ("sep reject: 1_ trailing", M("put [ ] ( 1_ + rd x 0 )")),
 ("sep reject: 1_000_ trailing", M("put [ ] ( 1_000_ + rd x 0 )")),
 ("sep reject: 0_1 (ill-formed in Lean)", M("put [ ] ( 0_1 + rd x 0 )")),
 ("sep reject: 0__1", M("put [ ] ( 0__1 + rd x 0 )")),
 ("sep reject: 0_", M("put [ ] ( 0_ + rd x 0 )")),
 ("sep reject: 0x1_ trailing", M("put [ ] ( 0x1_ + rd x 0 )")),
 ("sep reject: 0x_ no digit", M("put [ ] ( 0x_ + rd x 0 )")),
 ("sep reject: 1_a", M("put [ ] ( 1_a + rd x 0 )")),
 ("sep reject: 1_0e2 (scientific)", M("put [ ] ( 1_0e2 + rd x 0 )")),
 ("sep reject: 2^64 = 18_446_744_073_709_551_616 (narrow: Lean wraps)", M("put [ ] ( 18_446_744_073_709_551_616 + rd x 0 )")),
 ("sep reject: 0x1_0000_0000_0000_0000 = 2^64 (narrow: Lean wraps)", M("put [ ] ( 0x1_0000_0000_0000_0000 + rd x 0 )")),
 ("sep: _1 is a name, not a numeral (unbound: rejected)", M("put [ ] ( _1 + rd x 0 )")),
 ("sep: a name x_1 stays a name", "def x_1 : UInt64 := 5\n\n" + M("put [ ] ( x_1 + rd x 0 )")),
 # binary 0b / 0B and octal 0o / 0O numerals (Lean's binNumberFn / octalNumberFn, the same takeDigitsFn)
 ("bin: 0b101", M("put [ ] ( 0b101 + rd x 0 )")),
 ("bin: 0B1111_0000 prefix B, separator", M("put [ ] ( 0B1111_0000 &&& rd x 1 )")),
 ("bin: 0b_1 separator after the prefix", M("put [ ] ( 0b_1 + rd x 0 )")),
 ("bin: 0b0", M("put [ ] ( 0b0 + rd x 3 )")),
 ("bin: largest 2^64 - 1", M("put [ ] ( rd x 0 + 0b" + "1" * 64 + " )")),
 ("oct: 0o17", M("put [ ] ( 0o17 + rd x 0 )")),
 ("oct: 0O7_7 prefix O, separator", M("put [ ] ( rd x 2 * 0O7_7 )")),
 ("oct: largest 0o1777777777777777777777", M("put [ ] ( rd x 0 + 0o1777777777777777777777 )")),
 ("bin/oct: fuel 0b11, shift 0o3", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("put [ ] ( f 0b11 ( rd x 0 ) >>> 0o3 )")),
 ("bin/oct: match arm pattern and value", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 0b111 => 0o70\n  | _ => 0b1010\n\n" + M("put ( put [ ] ( g ( rd x 0 ) ) ) ( g ( rd x 2 ) )")),
 ("bin reject: 0b (no digits)", M("put [ ] ( 0b + rd x 0 )")),
 ("bin reject: 0b2", M("put [ ] ( 0b2 + rd x 0 )")),
 ("bin reject: 0b12", M("put [ ] ( 0b12 + rd x 0 )")),
 ("bin reject: 0b1_ trailing", M("put [ ] ( 0b1_ + rd x 0 )")),
 ("bin reject: 0b1a", M("put [ ] ( 0b1a + rd x 0 )")),
 ("bin reject: 2^64 (narrow: Lean wraps)", M("put [ ] ( 0b1" + "0" * 64 + " + rd x 0 )")),
 ("oct reject: 0o (no digits)", M("put [ ] ( 0o + rd x 0 )")),
 ("oct reject: 0o8", M("put [ ] ( 0o8 + rd x 0 )")),
 ("oct reject: 0o18", M("put [ ] ( 0o18 + rd x 0 )")),
 ("oct reject: 0o7_ trailing", M("put [ ] ( 0o7_ + rd x 0 )")),
 ("oct reject: 0o_ no digit", M("put [ ] ( 0o_ + rd x 0 )")),
 ("oct reject: 2^64 = 0o2000000000000000000000 (narrow: Lean wraps)", M("put [ ] ( 0o2000000000000000000000 + rd x 0 )")),
 ("oct reject: 00o7", M("put [ ] ( 00o7 + rd x 0 )")),
 ("bin: a name b101 / o17 stays a name (unbound: rejected)", M("put [ ] ( b101 + rd x 0 )")),
 # pipeline sugar (FE-PIPE; Lean's Init/Notation: `f a <| x` = `f a $ x` = `f a x`, right-assoc, lowest precedence;
 # `x |> f a` = `f a x`, left-assoc).  "pipe:" probes MUST be accepted by nano; "pipe narrow:" Lean accepts, nano may not
 ("pipe: NN-9 w <| g ..", G3 + WD + M("w <| g ( rd x 0 ) ( rd x 1 ) ( rd x 2 )")),
 ("pipe: NN-9 w $ g ..", G3 + WD + M("w $ g ( rd x 0 ) ( rd x 1 ) ( rd x 2 )")),
 ("pipe: NN-9 g .. |> w", G3 + WD + M("g ( rd x 0 ) ( rd x 1 ) ( rd x 2 ) |> w")),
 ("pipe: put [ ] <| operators", M("put [ ] <| rd x 0 + 3 * rd x 1")),
 ("pipe: put [ ] $ operators", M("put [ ] $ rd x 0 + 3 * rd x 1")),
 ("pipe: operators |> put [ ]", M("rd x 0 + 3 * rd x 1 |> put [ ]")),
 ("pipe: <| is right-assoc", G1 + M("put [ ] <| g1 <| g1 <| rd x 0")),
 ("pipe: $ chain, mixed with <|", G1 + M("put [ ] $ g1 <| g1 $ rd x 0 + 1")),
 ("pipe: |> is left-assoc", G1 + M("rd x 0 |> g1 |> g1 |> put [ ]")),
 ("pipe: partial application on both sides", G3 + M("put ( put [ ] <| g ( rd x 0 ) 1 <| rd x 2 ) <| g 2 3 $ 4")),
 ("pipe: x |> f a (argument goes last)", "def h ( a : UInt64 ) ( b : UInt64 ) : UInt64 := a * 16 + b\n\n" + M("rd x 2 |> h ( rd x 0 ) |> put [ ]")),
 ("pipe: inside parentheses", G1 + M("put ( rd x 0 |> g1 |> put [ ] ) ( g1 $ rd x 1 )")),
 ("pipe: nested parentheses", G1 + M("put [ ] <| g1 ( g1 <| rd x 0 ) + ( rd x 1 |> g1 )")),
 ("pipe: no spaces", G1 + M("put [ ]<|g1<|rd x 0")),
 ("pipe: no spaces |>", G1 + M("rd x 0|>g1|>put [ ]")),
 ("pipe: $ without a space before", G1 + M("put [ ]$ g1$ rd x 0")),
 ("pipe: in a let value and the body", G1 + "def m ( x : List UInt8 ) : List UInt8 :=\n  let a := g1 <| rd x 0 ;\n  let b := a + 1 |> g1 ;\n  put ( put [ ] $ a ) <| b\n"),
 ("pipe: in if branches", G1 + M("if rd x 0 == 7 then put [ ] <| g1 $ rd x 1 else rd x 2 |> put [ ]")),
 ("pipe: in match arms and the scrutinee", G1 + "def k ( a : UInt64 ) : UInt64 := match g1 <| a with\n  | 22 => g1 <| 70\n  | _ => a + 1 |> g1\n\n" + M("put ( put [ ] <| k ( rd x 0 ) ) <| k $ rd x 2")),
 ("pipe: fuel recursion", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n <| a + 1\n\n" + M("f 3 ( rd x 0 ) |> put [ ]")),
 ("pipe: RHS on the next line", M("put [ ] <|\n    rd x 0 + 1")),
 ("pipe: |> at a line start", M("rd x 0 + 1\n    |> put [ ]")),
 ("pipe: CR LF", M("put [ ] <|\n    rd x 0 + 1").replace("\n", "\r\n")),
 ("pipe: a numeral function argument", M("put [ ] <| 0x10")),
 ("pipe reject: nothing after <|", M("put [ ] <|")),
 ("pipe reject: nothing after $", M("put [ ] $ ")),
 ("pipe reject: nothing before |>", M("|> put [ ]")),
 ("pipe reject: nothing after |>", M("rd x 0 |>")),
 ("pipe reject: $x without a space", "def y : UInt64 := 5\n\n" + M("put [ ] $y")),
 ("pipe reject: <|> is another token", G1 + M("put [ ] ( g1 <|> rd x 0 )")),
 ("pipe reject: operator LHS of <| (applies the whole LHS)", G1 + M("put [ ] ( 1 + g1 <| rd x 0 )")),
 ("pipe reject: operator RHS of |> (applies the whole RHS)", G1 + M("put [ ] ( rd x 0 |> g1 + 1 )")),
 ("pipe reject: <| in an if condition applies to the comparison", G1 + M("if g1 <| rd x 0 == 7 then put [ ] 1 else put [ ] 2")),
 ("pipe reject: unbalanced ( after <|", M("put [ ] <| ( rd x 0")),
 ("pipe reject: a lone <|", M("<|")),
 ("pipe reject: <| <|", M("put [ ] <| <| rd x 0")),
 ("pipe narrow: x |> f <| y = f x y", "def h ( a : UInt64 ) ( b : UInt64 ) : UInt64 := a * 16 + b\n\n" + M("put [ ] ( rd x 0 |> h <| rd x 1 )")),
 ("pipe narrow: f <| x |> g = f (g x)", G1 + M("put [ ] <| rd x 0 |> g1")),
 ("pipe narrow: if as the RHS of <|", M("put [ ] <| if rd x 0 == 7 then 1 else 2")),
 ("pipe narrow: parenthesized function", G1 + M("put [ ] ( ( g1 ) <| rd x 0 )")),
 ("pipe narrow: $ at a line end", M("put [ ] $\n    rd x 0 + 1")),
 ("pipe narrow: |>. field", M("put [ ] ( rd x 0 |>.toUInt8 |>.toUInt64 )")),
 # attribute lists (not a widening: Lean rejects a second `reducible`, "failed to set `[reducible]`"; a repeated `inline` is fine)
 ("attr refused: @[reducible]", "@[reducible] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: @[inline, inline]", "@[inline, inline] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr refused: @[inline, reducible, inline]", "@[inline, reducible, inline] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr refused: @[reducible, inline]", "@[reducible, inline] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[reducible, reducible]", "@[reducible, reducible] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[reducible, inline, reducible]", "@[reducible, inline, reducible] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[ reducible , reducible ] on m", "def k : UInt64 := 5\n\n@[ reducible , reducible ] " + M("put [ ] ( k + rd x 0 )")),
 # FE_TRIVIA: attribute names `noinline`, `specialize` (repeated, in any order, mixed with `inline`); other names and attribute
 # arguments stay rejected.  `simp` and `reducible` are refused on purpose ("attr refused"): Lean does work for them that fails for some programs
 ("attr refused: @[simp] on every def shape", "@[simp] def k : UInt64 := 5\n\n@[simp] def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\n  | _ => let b := a + k ; b * 2\n\n"
   "@[simp] def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0 , x , i , a => a\n  | n + 1 , x , i , a => if i < len x then f n x ( i + 1 ) ( a + rd x i ) else a\n\n"
   "@[simp] def h : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => if a < 2 then a else h n ( a - 1 ) + h n ( a - 2 )\n\n"
   "@[simp] " + M("put ( put [ ] ( f ( len' x ) x 0 0 ) ) ( g ( h 5 ( rd x 0 ) ) )")),
 ("attr: @[noinline] on every def shape", "@[noinline] def k : UInt64 := 5\n\n@[noinline] def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\n  | _ => let b := a + k ; b * 2\n\n"
   "@[noinline] def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0 , x , i , a => a\n  | n + 1 , x , i , a => if i < len x then f n x ( i + 1 ) ( a + rd x i ) else a\n\n"
   "@[noinline] def h : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => if a < 2 then a else h n ( a - 1 ) + h n ( a - 2 )\n\n"
   "@[noinline] " + M("put ( put [ ] ( f ( len' x ) x 0 0 ) ) ( g ( h 5 ( rd x 0 ) ) )")),
 ("attr: @[specialize]", "@[specialize] def g ( a : UInt64 ) : UInt64 := a + 1\n\n@[specialize] " + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: @[noinline]", "@[noinline] def g ( a : UInt64 ) : UInt64 := a + 1\n\n@[noinline] " + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr refused: @[simp, simp]", "@[simp, simp] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: @[noinline, noinline]", "@[noinline, noinline] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: @[noinline, inline] (Lean accepts both)", "@[noinline, inline] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr refused: @[ specialize , simp , noinline , inline , reducible ]", "@[ specialize , simp , noinline , inline , reducible ] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: @[ specialize , noinline , inline ]", "@[ specialize , noinline , inline ] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr refused: @[simp] on a Buf def and a pair let", "@[simp] def b ( o : Buf ) ( a : UInt64 ) : Buf := bpush o a\n\n@[simp, noinline] def p ( a : UInt64 ) : UInt64 × UInt64 := ( a , a + 1 )\n\n"
   "@[specialize] def q ( a : UInt64 ) : UInt64 := let ( c , d ) := p a ; c + d + bsize ( b bnew a )\n\n" + M("put [ ] ( q ( rd x 0 ) )")),
 ("attr: @[noinline] on a Buf def and a pair let", "@[noinline] def b ( o : Buf ) ( a : UInt64 ) : Buf := bpush o a\n\n@[specialize, noinline] def p ( a : UInt64 ) : UInt64 × UInt64 := ( a , a + 1 )\n\n"
   "@[specialize] def q ( a : UInt64 ) : UInt64 := let ( c , d ) := p a ; c + d + bsize ( b bnew a )\n\n" + M("put [ ] ( q ( rd x 0 ) )")),
 ("attr refused: /-- doc -/ @[simp] private def", "/-- doc -/ @[simp] private def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: /-- doc -/ @[noinline] private def", "/-- doc -/ @[noinline] private def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[simp, reducible, reducible]", "@[simp, reducible, reducible] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[simp ←]", "@[simp ←] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[specialize a] (narrow: Lean accepts a parameter name)", "@[specialize a] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[specialize z] (no such parameter)", "@[specialize z] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[macro_inline] (Lean: not on a recursive def)", "@[macro_inline] def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("put [ ] ( f 3 ( rd x 0 ) )")),
 ("attr reject: @[semireducible] (Lean: already semireducible)", "@[semireducible] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[simp] @[inline] (two lists)", "@[simp] @[inline] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: private @[simp]", "private @[simp] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[simp] on nothing", M("put [ ] ( rd x 0 )") + "@[simp]\n"),
 ("attr: names simp / noinline / specialize stay usable as identifiers", "def simp ( noinline : UInt64 ) : UInt64 := noinline + 1\n\n" + M("let specialize := simp ( rd x 0 ) ; put [ ] specialize")),
 ("attr: @[always_inline] (narrow: not in the list)", "@[always_inline] def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr refused: nested literal match (Lean: failed to generate equational theorem)", "@[simp] def g : UInt64 → UInt64\n  | 7 => 64\n  | a => match a with\n    | 7 => 1\n    | _ => a\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: noinline, specialize, inline on: nested literal match", "@[noinline, specialize, inline] def g : UInt64 → UInt64\n  | 7 => 64\n  | a => match a with\n    | 7 => 1\n    | _ => a\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr refused: 256 patterns (Lean: maximum recursion depth)", "@[simp] def g ( a : UInt64 ) : UInt64 := match a with\n  | " + " | ".join(map(str, range(256))) + " => 1\n  | _ => a\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: noinline, specialize, inline on: 256 patterns", "@[noinline, specialize, inline] def g ( a : UInt64 ) : UInt64 := match a with\n  | " + " | ".join(map(str, range(256))) + " => 1\n  | _ => a\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr refused: nested literal match in a fuel loop (Lean rejects)", "@[simp] def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => match a with\n    | 7 => f n 3\n    | b => match b with\n      | 7 => 1\n      | _ => f n ( b + 1 )\n\n" + M("put [ ] ( f 3 ( rd x 0 ) )")),
 ("attr: noinline, specialize, inline on: nested literal match in a fuel loop", "@[noinline, specialize, inline] def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => match a with\n    | 7 => f n 3\n    | b => match b with\n      | 7 => 1\n      | _ => f n ( b + 1 )\n\n" + M("put [ ] ( f 3 ( rd x 0 ) )")),
 ("attr refused: reducible on a fuel loop whose result is compared (Lean: typeclass instance problem is stuck)", "@[reducible] def f : Nat → List UInt8 → UInt64 → UInt64\n  | 0 , x , i => i\n  | n + 1 , x , i => if rd x i == 0 then i else f n x ( i + 1 )\n\ndef g ( x : List UInt8 ) ( b : UInt64 ) : UInt64 := let j := f ( len' x ) x 0 ; if j < b then 1 else 2\n\n" + M("put [ ] ( g x 3 )")),
 ("attr: inline, noinline, specialize on a fuel loop whose result is compared", "@[inline, noinline, specialize] def f : Nat → List UInt8 → UInt64 → UInt64\n  | 0 , x , i => i\n  | n + 1 , x , i => if rd x i == 0 then i else f n x ( i + 1 )\n\n@[inline] def g ( x : List UInt8 ) ( b : UInt64 ) : UInt64 := let j := f ( len' x ) x 0 ; if j < b then 1 else 2\n\n" + M("put [ ] ( g x 3 )")),
 # FE_TRIVIA: an unnamed `section` … `end` between two definitions (where Lean reads a command)
 ("sec: around a middle def", "def k : UInt64 := 5\n\nsection\ndef g ( a : UInt64 ) : UInt64 := a + k\nend\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec: nested, closed at different places", "section\ndef k : UInt64 := 5\nsection\nsection\ndef g ( a : UInt64 ) : UInt64 := a + k\nend\n"
   "def h ( a : UInt64 ) : UInt64 := g a * 2\nend\n" + M("put [ ] ( h ( rd x 0 ) )") + "end\n"),
 ("sec: empty sections between defs", "def k : UInt64 := 5\nsection\nend\nsection\nsection\nend\nend\n" + M("put [ ] ( k + rd x 0 )")),
 ("sec: before a doc comment, an attribute, private", "def k : UInt64 := 5\nsection\n/-- d -/ def g ( a : UInt64 ) : UInt64 := a + k\nend\nsection\n@[inline] def h ( a : UInt64 ) : UInt64 := g a\nend\n"
   "section\nprivate def j ( a : UInt64 ) : UInt64 := h a\nend\n" + M("put [ ] ( j ( rd x 0 ) )")),
 ("sec: after a match def and a fuel def", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\n  | _ => 1\nsection\n"
   "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\nend\n" + M("put [ ] ( f 3 ( g ( rd x 0 ) ) )")),
 ("sec: indented lines, comments between", "def k : UInt64 := 5\n  section\n/- c -/\n  def g ( a : UInt64 ) : UInt64 := a + k\n  end\n-- c\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec: a comment on the `section` line (narrow: the line must end after the word)", "def k : UInt64 := 5\nsection -- c\ndef g ( a : UInt64 ) : UInt64 := a + k\nend\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec: `section` on the line of a def's end (a command may follow on one line)", "def k : UInt64 := 5 section\ndef g ( a : UInt64 ) : UInt64 := a + k end\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec: CR LF", ("def k : UInt64 := 5\nsection\ndef g ( a : UInt64 ) : UInt64 := a + k\nend\n" + M("put [ ] ( g ( rd x 0 ) )")).replace("\n", "\r\n")),
 ("sec: module doc before a section", "def k : UInt64 := 5\n/-! m -/\nsection\ndef g ( a : UInt64 ) : UInt64 := a + k\nend\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec reject: `section` inside an expression", "def g ( a : UInt64 ) : UInt64 := a +\nsection\n 1\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec reject: `end` inside an expression", "section\ndef g ( a : UInt64 ) : UInt64 := a +\nend\n 1\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec reject: `section` inside parentheses", "def g ( a : UInt64 ) : UInt64 := ( a +\nsection\n 1 )\nend\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec reject: `section` between match arms", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\nsection\n  | _ => 1\nend\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec reject: `end` without a section", "def k : UInt64 := 5\nend\n" + M("put [ ] ( k + rd x 0 )")),
 ("sec reject: one `end` too many", "def k : UInt64 := 5\nsection\ndef g ( a : UInt64 ) : UInt64 := a + k\nend\nend\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec reject: doc comment before `section`", "def k : UInt64 := 5\n/-- d -/\nsection\ndef g ( a : UInt64 ) : UInt64 := a + k\nend\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec reject: attribute before `section`", "def k : UInt64 := 5\n@[inline]\nsection\ndef g ( a : UInt64 ) : UInt64 := a + k\nend\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec reject: named `end` for an unnamed section", "def k : UInt64 := 5\nsection\ndef g ( a : UInt64 ) : UInt64 := a + k\nend Ab1\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec reject: namespace between defs (the later def cannot see the short name)", "def k : UInt64 := 5\nnamespace Ab1\ndef g ( a : UInt64 ) : UInt64 := a + k\nend Ab1\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("sec: namespace between defs, nothing inside used later (narrow)", "def k : UInt64 := 5\nnamespace Ab1\ndef g ( a : UInt64 ) : UInt64 := a + k\nend Ab1\n" + M("put [ ] ( k + rd x 0 )")),
 ("sec: named section (narrow)", "def k : UInt64 := 5\nsection Ab1\ndef g ( a : UInt64 ) : UInt64 := a + k\nend Ab1\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("protected def (narrow here: valid inside the probe's namespace; at the root Lean rejects it too)", "protected def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( rd x 0 )")),
 ("`open Nat` between defs (narrow)", "def k : UInt64 := 5\nopen Nat\n" + M("put [ ] ( k + rd x 0 )")),
 # CR LF line ends (Lean's whitespace: a CR is whitespace only right before a LF)
 ("crlf: one-line def", M("put [ ] ( rd x 0 + 1 )").replace("\n", "\r\n")),
 ("crlf: match arms, layout", ("def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\n  | _ =>\n    a + 1\n\n"
   + M("put ( put [ ] ( g ( rd x 0 ) ) ) ( g ( rd x 2 ) )")).replace("\n", "\r\n")),
 ("crlf: let block, comments", ("-- a comment\n/- block\n comment -/\n/-- doc -/\n"
   "def m ( x : List UInt8 ) : List UInt8 :=\n  let a := rd x 0 ;\n  let b := a + rd x 1 ; -- tail\n  put [ ] b\n").replace("\n", "\r\n")),
 ("crlf: section lines", ("section\n" + M("put [ ] ( 5 + rd x 0 )") + "end\n").replace("\n", "\r\n")),
 ("crlf: fuel recursion", ("def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n"
   + M("put [ ] ( f 3 ( rd x 0 ) )")).replace("\n", "\r\n")),
 ("crlf: mixed LF and CR LF", "def k : UInt64 := 5\r\n\n" + M("put [ ] ( k + rd x 0 )")),
 ("crlf reject: lone CR between tokens", M("put [ ]\r( rd x 0 + 1 )")),
 ("crlf reject: lone CR line end", "def k : UInt64 := 5\r\r\n" + M("put [ ] ( k + rd x 0 )")),
 ("crlf reject: CR CR LF", M("put [ ] ( rd x 0 + 1 )").replace("\n", "\r\r\n")),
 ("crlf reject: offside arm under CR LF", ("def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\n | _ => 1\n\n"
   + M("put [ ] ( g ( rd x 0 ) )")).replace("\n", "\r\n")),
 # ASCII arrow `->` (Lean's arrow syntax: unicodeSymbol " → " " -> "): the same token as `→`
 ("arrow: Nat -> UInt64 -> UInt64", FU.replace("ARR", "->")),
 ("arrow: mixed -> and →", FU.replace("ARR", "->", 1).replace("ARR", "→")),
 ("arrow: mixed → and ->", FU.replace("ARR", "→", 1).replace("ARR", "->")),
 ("arrow: tight Nat->UInt64->UInt64", FU.replace(" ARR ", "->")),
 ("arrow: line break after ->", FU.replace("Nat ARR", "Nat ->\n    ").replace("ARR", "->")),
 ("arrow: comment after ->", FU.replace("Nat ARR", "Nat -> /- c -/").replace("ARR", "->")),
 ("arrow: list and buffer types", "def f : Nat -> List UInt8 -> UInt64 -> List UInt8 -> List UInt8\n  | 0 , x , i , o => o\n"
   "  | n + 1 , x , i , o => f n x ( i + 1 ) ( put o ( rd x i + 1 ) )\n\n" + M("f ( len' x ) x 0 [ ]")),
 ("arrow: CR LF", FU.replace("ARR", "->").replace("\n", "\r\n")),
 ("arrow: a - then a line comment is still a comment", M("put [ ] ( rd x 0 - 1 ) --> not an arrow")),
 ("arrow reject: - > apart", FU.replace("ARR", "- >")),
 ("arrow reject: ->> ", FU.replace("ARR", "->>")),
 ("arrow reject: --> is a comment", FU.replace("ARR", "-->")),
 ("arrow reject: -> for => in an arm", FU.replace("ARR", "→").replace("=>", "->")),
 ("arrow reject: -> in a term", M("put [ ] ( rd x 0 -> 1 )")),
 ("arrow reject: <- in a term", M("put [ ] ( rd x 0 <- 1 )")),
 ("arrow reject: >- ", FU.replace("ARR", ">-")),
 ("arrow reject: => for → in a type", FU.replace("ARR", "=>")),
 # `have x := v ; b` (Lean's term-mode `have`: the value of `let x := v ; b`): the same token as `let`
 ("have: one binding", M("have a := rd x 0 + 1 ; put [ ] a")),
 ("have: chain, shadowing", M("have a := rd x 0 ; have a := a * a ; have b := a + rd x 1 ; put ( put [ ] a ) b")),
 ("have: mixed with let", M("let a := rd x 0 ; have b := a + 1 ; let c := b * 2 ; put [ ] c")),
 ("have: pair pattern", "def f ( a b : UInt64 ) : UInt64 × UInt64 := have c := a + b ; have ( d , e ) := ( c , a ) ; if d < e then ( d , e ) else ( e , d )\n\n"
   + M("have ( u , w ) := f ( rd x 0 ) ( rd x 1 ) ; put ( put [ ] u ) w")),
 ("have: in parentheses and if branches", M("put [ ] ( if rd x 0 == 7 then have a := rd x 1 ; a + 1 else ( have b := 2 ; b ) )")),
 ("have: in a fuel arm, non-tail self call", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => have q := f n a ; q + 1\n\n" + M("put [ ] ( f 3 ( rd x 0 ) )")),
 ("have: list and buffer values", M("have o := put [ ] ( rd x 0 ) ; have b := bpush bnew ( rd x 1 ) ; put o ( bget b 0 )")),
 ("have: match in the value", M("have c := match rd x 0 with\n    | 7 => 65\n    | _ => 66 ;\n  put [ ] c")),
 ("have: body on the next line", M("\n  have a := rd x 0 ;\n  have b := a + 1 ;\n  put [ ] b")),
 ("have: a name haven stays a name", "def haven : UInt64 := 5\n\n" + M("put [ ] ( haven + rd x 0 )")),
 ("have reject: have as a variable name", M("let have := rd x 0 ; put [ ] have")),
 ("have reject: have as a def name", "def have : UInt64 := 5\n\n" + M("put [ ] ( have + rd x 0 )")),
 ("have reject: no body", M("have a := rd x 0 ;")),
 ("have reject: = for :=", M("have a = rd x 0 ; put [ ] a")),
 ("have reject: Have", M("Have a := rd x 0 ; put [ ] a")),
 ("have reject: unbound body name", M("have a := rd x 0 ; put [ ] b")),
 ("have reject: offside value argument", "def h ( a : UInt64 ) : UInt64 := a\n\n" + M("\n  have y := h\n  ( rd x 0 ) ;\n  put [ ] y")),
 ("have: a Nat value (narrow: fuel is not data, as for let)", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("have k := len' x ; put [ ] ( f k 0 )")),
 # fuel-loop spellings (keep_round1_fefuel, FE_FUEL.md): wildcards in a clause's patterns, step clause first
 ("fuel: two wildcards in the zero clause", FH + "  | 0, _, _, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel: one wildcard (was accepted before)", FH + "  | 0, _, i, a => a + i\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel: wildcards in the step clause, fuel `_ + 1`", FH + "  | 0, _, _, a => a + 7\n  | _ + 1, _, i, _ => i + 9\n" + FM),
 ("fuel: every pattern a wildcard", FH + "  | 0, _, _, _ => 3\n  | _ + 1, _, _, _ => 4\n" + FM),
 ("fuel: a match ends the zero clause (narrow, as before)", FH + "  | 0, _, _, a => match a with\n    | 0 => 5\n    | _ => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel reject: `_` in a body is not a binder", FH + "  | 0, _, _, a => a + _\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel reject: `_` as the fuel of the self-call", FH + "  | 0, _, _, a => a\n  | _ + 1, x, i, a => f _ x (i + 1) (a + rd x i)\n" + FM),
 ("fuel reject: wildcard for the zero literal", FH + "  | _, _, _, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel: step clause first", FH + "  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n  | 0, x, i, a => a\n" + FM),
 ("fuel: step clause first, wildcards", FH + "  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n  | 0, _, _, a => a\n" + FM),
 ("fuel: step clause first, non-tail self-call", "def g : Nat → UInt64 → UInt64\n  | n + 1, a => g n (a + 1) + g n a\n  | 0, a => a\n\n" + M("put [ ] ( g 3 ( rd x 0 ) )")),
 ("fuel: step clause first, two loops and a plain def", "def g : Nat → UInt64 → UInt64\n  | n + 1, a => g n (a + 2)\n  | 0, a => a\n\ndef k (a : UInt64) : UInt64 := a * 3\n\n"
   + FH + "  | _ + 1, _, _, a => k a\n  | 0, _, i, _ => i\n" + M("put ( put [ ] ( g 4 ( rd x 0 ) ) ) ( f (len' x) x 5 ( rd x 1 ) )")),
 ("fuel: step clause first, parenthesised match in the step", FH + "  | n + 1, x, i, a => f n x (i + 1) (match rd x i with\n    | 200 => a\n    | _ => a + rd x i)\n  | 0, x, i, a => a\n" + FM),
 ("fuel: step clause first after a def with a match", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\n  | _ => 1\n\n" + FH + "  | n + 1, x, i, a => f n x (i + 1) (a + g (rd x i))\n  | 0, x, i, a => a\n" + FM),
 ("fuel reject: step clause only", FH + "  | n + 1, x, i, a => a\n" + FM),
 ("fuel reject: step clause twice", FH + "  | n + 1, x, i, a => a\n  | k + 1, x, i, a => a\n" + FM),
 ("fuel reject: three clauses", FH + "  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n  | 0, x, i, a => a\n  | n + 1, x, i, a => a\n" + FM),
 ("fuel reject: zero clause twice", FH + "  | 0, x, i, a => a\n  | 0, x, i, a => a\n" + FM),
 ("fuel: step first, a match ends the step clause (narrow: nano ends a match at the next clause)", FH + "  | n + 1, x, i, a => match a with\n    | 3 => 1\n    | _ => f n x (i + 1) a\n  | 0, x, i, a => a\n" + FM),
 ("fuel reject: a variable clause before the zero clause", FH + "  | n, x, i, a => a\n  | 0, x, i, a => a\n" + FM),
]
# the compilers: B2 (RISC-V) and GA_arm (A64) under qemu; N_x86 (C with the x86-64 back end, native) when DIR has it
TARGETS = [("rv", ["qemu-riscv64"], "shim_rv", "B2.bin"), ("arm", ["qemu-aarch64"], "shim_arm", "GA_arm.bin")]
if os.path.exists(f"{D}/N_x86.bin") and os.path.exists(f"{D}/shim_x86"): TARGETS.append(("x86", [], "shim_x86", "N_x86.bin"))
pre = open(f"{R}/Nano/Main/Prelude.lean").read()
T = tempfile.mkdtemp()
lean = os.path.expanduser("~/.elan/bin/lean")
fails = narrow = 0
open(f"{T}/inp", "wb").write(INP)
for i, (name, src) in enumerate(P):
    lsrc = pre + f"\nnamespace P{i}\n{src}\n#eval (m {list(INP)}).map (·.toNat)\nend P{i}\n"
    open(f"{T}/p{i}.lean", "w", newline="").write(lsrc)
    out = subprocess.run([lean, f"{T}/p{i}.lean"], capture_output=True, text=True)
    lout = out.stdout + out.stderr
    L = "REJ" if "error" in lout else "ok"
    lv = re.findall(r"\[[0-9, ]*\]", out.stdout)
    lv = lv[-1].replace(" ", "") if (L == "ok" and lv) else None
    open(f"{T}/s{i}.src", "wb").write(src.encode())
    n = {}
    for tag, q, b, c in TARGETS:
        code = RC.compiled(q + [f"{D}/{b}", f"{D}/{c}"], src.encode())
        if not code: n[tag] = None; continue
        open(f"{T}/c{i}.{tag}", "wb").write(code)
        r = RC.output(q + [f"{D}/{b}", f"{T}/c{i}.{tag}"], INP)
        n[tag] = "[" + ",".join(str(v) for v in r) + "]"
    assert len({n[t[0]] is None for t in TARGETS}) == 1, f"the compilers disagree on {name}: {n}"
    N = "REJ" if n["rv"] is None else "ok"
    flag = ""
    if L == "REJ" and N == "ok": flag = "  <== GAP"; fails += 1
    elif name.startswith("pipe: ") and not (L == "ok" and N == "ok"): flag = f"  <== NOT ACCEPTED lean={L} nano={N}"; fails += 1
    elif (name.startswith("attr: ") and "narrow" not in name and not (L == "ok" and N == "ok")) or (name.startswith("attr refused: ") and N != "REJ"): flag = f"  <== WRONG VERDICT lean={L} nano={N}"; fails += 1
    elif L == "ok" and N == "REJ": flag = "  (narrow)"; narrow += 1
    elif L == "ok" and N == "ok" and not all(n[t[0]] == lv for t in TARGETS): flag = f"  <== MEANING lean={lv} nano={n}"; fails += 1
    print(f"lean={L:3} nano={N:3} :: {name}{flag}")
print(f"widen_probe: {len(P)} probes on {' '.join(t[0] for t in TARGETS)}, {fails} FAIL, {narrow} narrow")
sys.exit(1 if fails else 0)
