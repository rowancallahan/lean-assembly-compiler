#!/usr/bin/env python3
"""op_probe.py DIR : the operator forms of Nano/Lexer/OpSpec.lean (prefix `-a`, `~~~a`; the names
`UInt64.add a b`; `max a b`, `min a b`) in every context, nano vs REAL Lean
(Testing/notes/FE_UNARY.md).  MUST: accepted, with Lean's `#eval`.  OTHER: rejected, or accepted with Lean's `#eval`; the ones
Lean accepts are counted as narrow.  LAYOUT: the same for whole texts with an operator at a line start.  The two-operand bodies run on
all pairs of 0, 1, 7, 2^64-2, 2^64-1.  Literal-only operands in all contexts: lit_probe.py.  DIR as feat_fuzz.py's.  Exit 1 on any
finding.  UNPROVEN test glue."""
import sys
W = ("def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)\n"
     "def z (k : UInt64) : UInt64 := if k < 128 then k else 18446744073709551615 - (255 - k)\n"
     "def m (x : List UInt8) : List UInt8 := w (g (z (rd x 0)) (z (rd x 1)))\n")
H = "def f (x y : UInt64) : UInt64 := x * 3 + y\n"
C = "then 111 else 222"
MUST = ["-a", "~~~a", "-a + b", "a - -b", "a * -b", "-a * b", "-a / 3", "-a % 7", "-a <<< 3", "-a >>> (b &&& 63)", "-a >>> b", "~~~a <<< 3", "~~~a >>> b", "a <<< ~~~b", "a >>> (-b)",
  "- -a", "-~~~a", "~~~ ~~~a", "~~~~~~a", "- - ~~~a", "-(a + b)", "~~~(a ||| b) &&& a", "~~~f a b", "-f a b <<< 2", "f (-a) (~~~b)", "f (-f a b) b", "-a - b", "~~~a - b", "~~~a ^^^ -b",
  "-a &&& b ||| ~~~a", "a ^^^ ~~~b", "a^^^-b", "a*-1", "a -b", "a-b", "a- b", "-1 * a", "-5 + a", "a + -5", "~~~0 ^^^ a", "a &&& ~~~0", "-(3 - 5) + a", "a + -(3 - 5)", "~~~(3 - 5) + a",
  "-0", "~~~0", "-5", "-(3 - 5)", "~~~7 + 1", "f (-5) (~~~0)", "f (3 - -5) b", f"if -a < b {C}", f"if a == ~~~b {C}", f"if a > -b && ~~~a != b {C}", f"if !(-a <= b) {C}", f"if ! ~~~a < b {C}",
  f"if -a >= ~~~b || a < -5 {C}", f"if -5 < a {C}", f"if a == -1 {C}", f"if a != ~~~0 {C}", "if a < b then -a else ~~~b", "-(if a < b then a else b)", "~~~(if a < b then 5 else b)",
  "match -a with | 0 => 5 | 1 | 2 => b | x => x", "match ~~~a, -b with | 0, 0 => 5 | 1, _ => 6 | _, 1 => 7 | _, _ => a", "match a with | 0 => -b | 1 => ~~~0 | _ => -5", "f a <| -b", "f a $ ~~~b", "-a |> f b",
  "~~~a |> f b", "f (-a) <| f b <| ~~~a", "let c := -a; c * c", "let c := ~~~a\n  c", "have c := -a; ~~~c", "let (c, d) := (-a, ~~~b); c - d", "let c : UInt64 := -5; c + a", "let c : UInt64 := ~~~0; f c a",
  "(-a)", "((~~~a))", "-(-(-a))", "-a\n    - b", "- a", "~~~ a", "-(a) * b", "-\n    a", "a >>> (-(2 - 5))", "bget (bpush bnew (-a)) 0"]
OTHER = ["let c := -5; c + a", "let c := ~~~0; f c a", "~~~rd (put [] (-a)) 0", "a <<< -b", "~~~-a", "f -a b", "f a -b", "f ~~~a b", "f a ~~~b", "-", "a ~~~", "a ~~~b", "~~~", "a -", "-if a < b then a else b", "~~~if a < b then a else b", "-let x := a; x", "- match a with | x => x",
  "let -x := a; a", "match a with | -1 => b | _ => a", "match a with | ~~~0 => b | _ => a", "match a with | (-1) => b | _ => a", "match a, b with | -1, 0 => b | _, _ => a", "a--b", "-- a", "~~a", "~a", "~~ ~a",
  "-f <| a", "-f a <| b", "a |> -f b", f"if ~~~a {C}", f"if -a {C}", "-a < b", "let c := -5; if c < 3 then a else b", f"if -5 < 3 {C}", f"if -5 == ~~~3 {C}", "let c := -5; b", "~~~[]", "-[]", "-bnew", "bsize (-a)",
  "a ~~~ b", "a - ~~~ - b", "a !-b", "-a b", "-(a) b", "~~~(a) (b)", "-()", "(-)", "(~~~)", "(-, a)", "~~~a + (b >>> 3)", "-a ^^^ (b <<< 2)", "let c := a\n  -b", "let c := a\n  ~~~b", "let c := a\n  -b\n  c",
  "let c := -a\n  -c", "match -5 with | 3 => a | _ => b", "match -5, b with | 3, _ => a | _, _ => b", "match ~~~0 with | x => a", "match -(3 - 5) with | 2 => a | _ => b", "(-5 : UInt64) + a", "(-a : UInt64)",
  "-a -> b", "a ==> -b", "a &&-b", "a || ~~~b", "-a : UInt64", "-UInt64", "a - -", "- - -", "-a.b", "-5.3", "-0x10 + a", "~~~0xff &&& a", "a -5", "f a -5", "a (-5)", "-_", "let _ := -a; ~~~_", "f (-a", "-a)"]
# the names: every operator, both spellings; the operands of a shift by name
NAMES = ["add", "sub", "mul", "div", "mod", "land", "lor", "xor", "shiftLeft", "shiftRight"]
for o in NAMES:
    MUST += [f"UInt64.{o} a b", f"UInt64.{o} (UInt64.{o} b 3) (a + 1)", f"~~~UInt64.{o} a b", f"-UInt64.{o} a (-b) * 3", f"f (UInt64.{o} a b) (UInt64.{o} b a)",
      f"let k : UInt64 := 7; UInt64.{o} a b + k", f"let k : UInt64 := 7; UInt64.{o} a k"]
    # 2027-01-01: `UInt64.shiftLeft`/`shiftRight` rewrite to `( A OP B &&& M )` (M = 2^64-1) like the other 8 names, but a
    # shift's own M then stands inside the same operator tree as the OUTER `+`'s M when these three forms nest a second
    # named call or a `<` beside it, and NUM_RULE.md refuses a numeral to the left of a shift in one tree: refused now,
    # accepted before (FE_UNARY.md's "Open" trade-off table has this exact row).  Safe (a narrowing), not a hole; the
    # other 8 names are unaffected (only a shift's own M interacts with NUM_RULE.md this way).  On keep_round1_nat4
    # (coordinator, 2027-01-01) these same three forms are ACCEPTED AGAIN: Nat arithmetic's own numeral handling doesn't
    # hit the same tree-shape restriction, so the table's answer genuinely differs by branch, not by mistake on either.
    if o in ("shiftLeft", "shiftRight"):
        OTHER += [f"UInt64.{o} b a + UInt64.{o} a 67 * 3", f"UInt64.{o} a 1 + UInt64.{o} b 2", f"if UInt64.{o} a b < UInt64.{o} b a {C}"]
    else:
        MUST += [f"UInt64.{o} b a + UInt64.{o} a 67 * 3", f"UInt64.{o} a 1 + UInt64.{o} b 2", f"if UInt64.{o} a b < UInt64.{o} b a {C}"]
    # `a.add b`: rejected (nano has no cheap mark for "the receiver has its type now"); never accepted with another value
    OTHER += [f"let k := 7; UInt64.{o} a b + k", f"let k := 7; UInt64.{o} a k",   # refused without the type (NUM_RULE.md)
      f"a.{o} b", f"a.{o} b + 1", f"let c := 5; c.{o} 3", f"let c := 5; a + c.{o} 7"]
for o in ["sub", "div", "shiftRight"]:   # the operator is a table row: the wrong forms for three of them
    OTHER += [f"UInt64.{o}", f"UInt64.{o} a", f"UInt64.{o} a b 1", f"a.{o}", f"a.{o} b 1", f"a.{o} b b", f"5.{o} a", f"(5).{o} a", f"(a).{o} b", f"(a + b).{o} b", f"UInt64.{o} 3 5", f"UInt64.{o} 3 5 + a", f"a + UInt64.{o} 3 5", f"UInt64.{o} a 5",
      f"UInt64.{o} 5 a", f"let c := 5; c.{o} 3", f"let c := 5; c.{o} a", f"let c := 5; a.{o} c", f"let c := 5; UInt64.{o} c 7", f"let c := 3 - 5; UInt64.{o} c a", f"(UInt64.{o} 3 5) - 9 + a", f"if UInt64.{o} 3 5 < 7 {C}", f"if UInt64.{o} 3 5 == a {C}",
      f"let c := UInt64.{o} 3 5; c - 9", f"match UInt64.{o} 3 5 with | 0 => a | _ => b", f"a.{o} (3 - 5)", f"UInt64.{o} (3 - 5) a", f"UInt64.{o} a (3 - 5)", f"a >>> UInt64.{o} 3 5", f"UInt64.{o} 3 5 >>> 1", f"f (UInt64.{o} 3 5) a", f"a.{o} -5", f"a.{o} (-5)",
      f"a.{o} ~~~b", f"UInt64.{o} -a b", f"~~~UInt64.{o} a b", f"-UInt64.{o} (-5) a", f"a |> UInt64.{o} b", f"UInt64.{o} a <| b", f"a.{o} <| b", f"UInt64.{o} (if a < b then a else b) 3", f"a.{o} (let c := b; c)"]
MUST += ["UInt64.add a b + 1", "UInt64.add a (UInt64.sub b 1)", "(UInt64.sub a b)", "((UInt64.sub a b))", "UInt64.sub (UInt64.sub a b) (UInt64.sub b a)", "f a (UInt64.sub b a)", "a - UInt64.sub b a - 1", "UInt64.sub a b - UInt64.sub b a", "UInt64.shiftLeft a 3 + 1", "UInt64.shiftRight a (b &&& 63)", "a >>> (UInt64.sub b 1)", "UInt64.sub a b >>> 1", "a <<< (UInt64.add b 1)", "let c := UInt64.sub a b; UInt64.mul c c", "let (c, d) := (UInt64.sub a b, UInt64.sub b a); UInt64.xor c d", "match UInt64.sub a b with | 0 => UInt64.sub b 1 | x => UInt64.add x b", "UInt64.sub a b |> f b", "f b <| UInt64.sub a b", "UInt64.sub a\n    b", "UInt64.sub a\n    b", "UInt64.add a (bget (bpush bnew b) 0)", "let sub := a; UInt64.sub sub b", "let add := a; add + UInt64.add add add", "bget ((bpush bnew (UInt64.sub a b))) 0", "- UInt64.sub a b", "~~~UInt64.sub a b", "if UInt64.sub a b == 0 || !(UInt64.div a b < 3) then a else b"]
OTHER += ["a.add b + 1", "a.add (b.sub 1)", "(a.sub b)", "((a.sub b))", "f a (b.sub a)", "a - b.sub a - 1", "a.sub b - b.sub a", "a.shiftLeft 3 + 1", "a.shiftRight (b &&& 63)", "a >>> b.sub 1", "a.sub b >>> 1", "a <<< (b.add 1)", "let c := a.sub b; c.mul c", "let (c, d) := (a.sub b, UInt64.sub b a); c.xor d", "match a.sub b with | 0 => b.sub 1 | x => x.add b", "a.sub b |> f b", "f b <| a.sub b", "a.sub\n    b", "a.add (bget (bpush bnew b) 0)", "let sub := a; sub.sub b", "let add := a; add + add.add add", "bget ((bpush bnew (a.sub b))) 0", "- a.sub b", "if a.sub b == 0 || !(a.div b < 3) then a else b"]
OTHER += ["a.add 1 + b.add 2", "1 + a.add b", "5 * b.add 2", "UInt64.add (a + 1) (b.sub 3)", "UInt64.add (rd (put [] a) 0) b", "f a.sub b", "f a.sub b b", "f a (b).sub", "a.sub b.sub 1", "a.sub (b).sub 1", "a .sub b", "a. sub b", "a . sub b", "UInt64 .sub a b", "UInt64. sub a b", "a.\n    sub b", "a\n    .sub b", "a.subx b", "a.Sub b", "a.su b", "a.sub' b", "a.sub1 b", "a._sub b",
  "a.log2", "a.toNat", "a.pow b", "a.neg", "a.complement", "UInt64.complement a", "UInt64.neg a", "UInt64.lt a b", "a.sub.add b", "a.sub b |>.add 1", "UInt64.UInt64.sub a b", "uint64.sub a b", "Nat.sub a b", "Nat.sub 3 5", "UInt32.sub a b", "HSub.hSub a b", "Sub.sub a b",
  ".sub a b", "(.sub a b)", ".5", "a.5", "a.1", "(a, b).1", "(a, b).fst", "f.sub a b", "g.sub a b", "f a b.sub", "f a (b.sub)", "..", "a..b", "a.", "a . ", ".", ".a", "a.sub.", "a.sub b.", "bnew.sub a", "[].sub a", "let c := (a, b); c.sub a", "let c := bnew; c.sub a", "let c := [] ; a",
  "let (c, d) := (5, a); c.sub d", "let (c, d) := (5, a); d.sub c", "let c := a; let d := c; d.sub 1", "let c := a + 0; c.sub 1", "let c := if a < b then a else b; c.sub 1", "let c := if a < b then 5 else 6; c.sub 7", "let c := 5; let d := c.sub 7; a + d", "let c := rd [] 0; c.sub 1", "let c := 5; f (c.sub 7) a",
  "let c := 5; let d := a + c; c.sub 7 + d", "let c := 5; a + c.sub 7", "match a with | x => x.sub 1", "match 5 with | x => x.sub 7", "match a, 5 with | x, y => y.sub 7", "match b with | 0 => a | n => n.sub 9", "fun x => x.sub 1", "match a - b with | 0 => a.sub 1 | _ => b.sub 1",
  "let UInt64 := a; UInt64.sub b", "a.sub b; b", "let _ := a.sub b; b", "a.sub b.toNat", "a.sub (b", "a.sub b)", "a.sub []", "[a.sub b]", "a.sub ()", "a.sub _", "UInt64.sub _ a", "a.sub UInt64", "a.mod 0", "a.div 0", "a.shiftLeft 64", "a.shiftRight 64", "UInt64.shiftLeft 1 64 + a", "UInt64.shiftLeft 3 a", "UInt64.shiftRight 5 a >>> 1",
  "3 + a.sub b", "3 - a.sub b * 2", "if 3 < a.sub b then a else b", "if a.sub b < 3 then a else b", "if a.sub b then a else b", "f 3 (a.sub b)", "f (3 + a.sub b) a", "let c := 3; c + a.sub b"]
for o, O in (("max", "min"), ("min", "max")):
    MUST += [s.replace("@", o).replace("$", O) for s in ["@ a b", "@ b a", "@ a 5", "@ 5 a", "@ 0 a", "(@ a b)", "((@ a b))", "@ a b + 1", "@ a b * @ b 3", "a - @ a b", "~~~@ a b", "-@ a b", "- @ a b * 2", "@ a b <<< 3", "@ a b >>> b", "f (@ a b) ($ a b)", "f (@ 3 5) a",
      "let c := @ a b; c * c", "let c := a + 1; @ c b", "let c := @ a 7\n  @ c b", "UInt64.add a (@ a b)", "UInt64.sub (@ a b) ($ a b)", "if @ a b == a then 111 else 222", "if @ a 3 > $ b 9 && a < 4 then 111 else 222", "match @ a b with | 0 => 5 | 7 => b | x => x",
      "match a with | 0 => @ b 3 | x => @ x b", "if a < b then @ a 3 else $ b 9", "@ a b |> f b", "f a <| @ a b", "let (c, d) := (@ a b, $ a b); c - d", "let c := (@ a b); c", "@\n    a b", "@ a\n    b", "bget (bpush bnew (@ a b)) 0", "@ a a", "@ a 18446744073709551615", "let c := a + b; let d := @ c 9; $ d b"]]
for o, O in [("max", "min")]:   # both names are one table row each: the wrong forms for one of them
    OTHER += [s.replace("@", o).replace("&", O) for s in ["@ 3 5", "@ 5 3 + a", "a + @ 5 3", "@ 5 3 - 9 + a", "let c := @ 3 5; c - 9 + a", "let c := @ 3 5; a", "let c := 5; @ c 3 + a", "let c := 5; @ c a", "let c := 5; @ a c", "let c := 3 - 5; @ c 1 + a", "let c := 3 - 5; @ c a", "let c := 3 - 5; let d := @ c 1; if d == 1 then a else b",
      "if @ 3 5 < 7 then 111 else 222", "if @ 3 5 == a then 111 else 222", "if a < @ 3 5 then 111 else 222", "match @ 3 5 with | 3 => a | _ => b", "match @ 3 5, a with | 3, 0 => a | _, _ => b", "a >>> @ 3 5", "a <<< @ b 3", "a <<< @ 3 b", "@ 3 5 <<< a", "@ 3 5 >>> 1", "a <<< @ 64 3", "@ (3 - 5) 1", "@ (3 - 5) 1 + a", "@ (3 - 5) a", "@ a (3 - 5)", "@ (a + 1) b", "@ a (b + 1)", "@ (a) b", "@ (@ a b) 3", "@ a (& b 3)",
      "@", "@ a", "@ 3", "(@)", "@ a b 3", "@ a b b", "@ a b (3)", "f @ a b", "f a @ a b", "f (@) a", "f a (@ b)", "@ -a b", "@ a -b", "@ ~~~a b", "@ a ~~~b", "@ a.sub b 3", "@ a b.sub 3", "@ a b.sub", "a.@ b", "UInt64.@ a b", "Nat.@ 3 5", "Max.@ a b", "@ @ a b", "@ a @ b 3", "@ & a b", "@ rd a", "@ bnew a", "@ [] a", "@ () a", "@ _ a", "@ a _", "@ a <| b", "@ <| a", "b |> @ a",
      "let @ := a; @ + 1", "let @ := a; @", "let @ := a; & @ b", "let @ := a; @ a b", "let @ := a; f @ b", "let @ := a; -@", "let (@, &) := (a, b); @ - &", "let (@, &) := (a, b); -@ - &", "match a with | @ => @ + 1", "match a with | @ => @ b 3", "match a, b with | @, & => @ - &", "let c := @ a b; let @ := c; @",
      "@ if a b", "@ UInt64 a", "@ a UInt64", "@ then a", "@ f b", "@ a f", "@ (f a b) 1", "@ rd (rd [] 0)", "Max a b", "max' a b", "maxi a b", "max2 a b", "@ a, b", "(@ a, b)", "@ a; b", "@ (a, b) (b, a)", "let c := (a, b); @ c c", "let c := bnew; @ c c", "@ a b\n    + 1", "@ a\n  b", "let c := @ a\n  b\n  c", "@ true false", "if @ a b then a else b", "@ 3 5 + @ 5 3", "@ 0 0", "- @ 3 5 + a", "~~~@ 3 5", "~~~@ 3 5 &&& a", "-(@ 3 5)", "@ 5 3 / 0", "f (@ 3 5 - 9) a", "[@ a b]", "@ a b : UInt64", "(@ a b : UInt64)"]]
MA = "def g (a b : UInt64) : UInt64 :=\n  match a with\n  | 0 => b\n  | _ =>\n"
FU = "def lp : Nat → UInt64 → UInt64\n  | 0, x =>\nIND@\n  | n + 1, x => lp n (-x + 1)\ndef g (a b : UInt64) : UInt64 := lp 3 (a - b)\n"
# receivers whose type is not `UInt64` or comes later (Lean picks the namespace from it), definitions with the operators' names
NS = ["def lp : Nat → UInt64 → UInt64\n  | 0, x => x.sub 1\n  | n + 1, x => lp n (x.mul 3)\ndef g (a b : UInt64) : UInt64 := lp 3 (a.sub b)\n",
  "def lp : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => lp (n.sub 1) (x.mul 3)\ndef g (a b : UInt64) : UInt64 := lp 3 (a.sub b)\n",
  "def lp : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => n.sub 1\ndef g (a b : UInt64) : UInt64 := lp 3 (a.sub b)\n",
  "def lp : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => lp n (UInt64.sub n x)\ndef g (a b : UInt64) : UInt64 := lp 3 (a.sub b)\n",
  "def q (o : Buf) (v : UInt64) : Buf := bpush o (v.sub 1)\ndef g (a b : UInt64) : UInt64 := bget (q bnew a) 0 + b\n", "def q (o : Buf) (v : UInt64) : UInt64 := o.sub v\ndef g (a b : UInt64) : UInt64 := a\n",
  "def k7 : UInt64 := 7\ndef g (a b : UInt64) : UInt64 := k7.sub a + b\n", "def k7 := 7\ndef g (a b : UInt64) : UInt64 := k7.sub a + b\n", "def sub (x y : UInt64) : UInt64 := x + y\ndef g (a b : UInt64) : UInt64 := a.sub b + sub a b\n",
  "def UInt64.sub2 (x y : UInt64) : UInt64 := x + y\ndef g (a b : UInt64) : UInt64 := a.sub2 b\n", "namespace UInt64\ndef sub (x y : UInt64) : UInt64 := x + y\nend UInt64\ndef g (a b : UInt64) : UInt64 := a.sub b\n",
  "namespace N1\ndef sub (x y : UInt64) : UInt64 := x + y\nend N1\ndef g (a b : UInt64) : UInt64 := a.sub b + N1.sub a b\n", "namespace N1.UInt64\ndef sub (x y : UInt64) : UInt64 := x + y\nend N1.UInt64\ndef g (a b : UInt64) : UInt64 := a.sub b\n",
  "namespace N1\ndef UInt64.sub (x y : UInt64) : UInt64 := x + y\ndef g (a b : UInt64) : UInt64 := UInt64.sub a b\nend N1\ndef g := N1.g\n", "namespace N1.UInt64\ndef sub (x y : UInt64) : UInt64 := x + y\nend N1.UInt64\nnamespace N1\ndef g (a b : UInt64) : UInt64 := UInt64.sub a b\nend N1\ndef g (a b : UInt64) : UInt64 := N1.g a b\n",
  "namespace N1.UInt64\ndef sub (x y : UInt64) : UInt64 := x + y\nend N1.UInt64\nopen N1\ndef g (a b : UInt64) : UInt64 := UInt64.sub a b\n", "def g (a.sub b : UInt64) : UInt64 := a\n", "def g.sub (a b : UInt64) : UInt64 := a\n",
  "def q (sub add : UInt64) : UInt64 := sub.sub add\ndef g (a b : UInt64) : UInt64 := q a b\n", "structure S where\n  sub : UInt64\ndef g (a b : UInt64) : UInt64 := a.sub b\n"]
# with the definition forms (FunSpec, the stage after this one)
NS += [t + "def g (a b : UInt64) : UInt64 := h a b\n" for t in ["def h : UInt64 → UInt64 → UInt64 := fun x y => " + e + "\n" for e in ["-x + y", "~~~x", "max x y", "UInt64.sub x y", "x - -y", "-5 + y", "-5", "max 3 5"]] + [
  "def h : UInt64 → UInt64 → UInt64 := fun x => fun y => -x * y\n", "def h (x : UInt64) : UInt64 → UInt64 := fun y => min x y\n", "def h : UInt64 → UInt64 → UInt64 | x, y => -max x y\n", "def h : UInt64 → UInt64 → UInt64\n  | 0, y => -y\n  | x, _ => ~~~x\n",
  "def h : UInt64 → UInt64 → UInt64\n  | 0, y => UInt64.sub 3 5\n  | x, _ => x\n", "def h : UInt64 → UInt64 → UInt64 | -1, y => y | x, y => x\n", "def h : UInt64 → UInt64 → UInt64 := fun max y => max + y\n", "def h : UInt64 → UInt64 → UInt64 := fun max y => -max + y\n",
  "def h : UInt64 → UInt64 → UInt64 := fun max min => max - min\n", "def h : UInt64 → UInt64 → UInt64 | max, min => max - min\n", "def h : UInt64 → UInt64 → UInt64 | max, min => -max\n", "def h : UInt64 → UInt64 → UInt64 := max\n", "def h : UInt64 → UInt64 → UInt64 := UInt64.add\n", "def h : UInt64 → UInt64 → UInt64 := -fun x y => x\n",
  "def h : UInt64 → UInt64 → UInt64 := fun x y ↦ -x - y\n", "def h : UInt64 → UInt64 → UInt64 := λ x y => max x y + 1\n"]]
for o in ["max"]:   # the names as variables and definitions, the fuel (a Nat), other types
    NS += [s.replace("@", o) for s in ["def @ (x y : UInt64) : UInt64 := x + y\ndef g (a b : UInt64) : UInt64 := @ a b\n", "def @ (x y : UInt64) : UInt64 := x + y\ndef g (a b : UInt64) : UInt64 := @ (a) (b)\n", "def @ : UInt64 := 7\ndef g (a b : UInt64) : UInt64 := a + b\n", "namespace N1\ndef @ (x y : UInt64) : UInt64 := x + y\ndef g (a b : UInt64) : UInt64 := @ a b\nend N1\ndef g (a b : UInt64) : UInt64 := N1.g a b\n",
      "namespace N1\ndef @ (x y : UInt64) : UInt64 := x + y\nend N1\ndef g (a b : UInt64) : UInt64 := @ a b\n", "namespace N1\ndef @ (x y : UInt64) : UInt64 := x + y\nend N1\ndef g (a b : UInt64) : UInt64 := N1.@ a b\n", "def cl (x min max : UInt64) : UInt64 := if x < min then min else if max < x then max else x\ndef g (a b : UInt64) : UInt64 := cl a 3 b\n",
      "def cl (min max : UInt64) : UInt64 := min - max\ndef g (a b : UInt64) : UInt64 := cl a b\n", "def cl (@ x y : UInt64) : UInt64 := @ - x + y\ndef g (a b : UInt64) : UInt64 := cl a b b\n", "def cl (x @ : UInt64) : UInt64 := x - @\ndef g (a b : UInt64) : UInt64 := cl a (@ a b)\n", "def cl (x @ : UInt64) : UInt64 := @ x 3\ndef g (a b : UInt64) : UInt64 := cl a b\n",
      "def lp : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => lp n (@ x 9)\ndef g (a b : UInt64) : UInt64 := lp 3 (a - b)\n", "def lp : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => lp (@ n 1) (x + 1)\ndef g (a b : UInt64) : UInt64 := a\n", "def lp : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => @ n x\ndef g (a b : UInt64) : UInt64 := lp 3 b\n",
      "def lp : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => lp n (x + 1)\ndef g (a b : UInt64) : UInt64 := lp (@ 3 5) b\n", "def lp : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => if @ n 1 == 1 then x else lp n (x + 1)\ndef g (a b : UInt64) : UInt64 := lp 5 b\n", "def k7 : UInt64 := 7\ndef g (a b : UInt64) : UInt64 := @ k7 a + b\n",
      "def q (o : Buf) (v : UInt64) : Buf := bpush o (@ v 5)\ndef g (a b : UInt64) : UInt64 := bget (q bnew a) 0 + b\n", "def q (o w : Buf) : UInt64 := bget (@ o w) 0\ndef g (a b : UInt64) : UInt64 := q (bpush bnew a) (bpush bnew b)\n", "def g (a b : UInt32) : UInt32 := @ a b\n", "structure @ where\n  s : UInt64\ndef g (a b : UInt64) : UInt64 := a\n", "open Max in\ndef g (a b : UInt64) : UInt64 := @ a b\n"]]
LAYOUT = NS + [MA + " " * k + e + "\n" for k in range(5) for e in ["a.sub b", "UInt64.sub a b", "a.sub\n b"]] + [MA + " " * k + e + "\n" for k in range(5) for e in ["-a", "~~~a", "- a", "(-a)", "a", "~~~a - b"]] + [FU.replace("IND", " " * k).replace("@", e) for k in range(4) for e in ["-x", "~~~x", "x"]] + [
  MA.replace("  | _", "| _") + "   -a\n", "def g (a b : UInt64) : UInt64 :=\n-a\n", "def g (a b : UInt64) : UInt64 :=\n~~~\na\n", "def g (a b : UInt64) : UInt64 := -\nf a b\n", "def g (a b : UInt64) : UInt64 := -f\na b\n",
  "def g (a b : UInt64) : UInt64 :=\n  let c :=\n  -a\n  c\n", "def g (a b : UInt64) : UInt64 :=\n  let c :=\n-a;\n  c\n", "def g (a b : UInt64) : UInt64 :=\n  let c := ~~~\n  a\n  c\n",
  "def g (a b : UInt64) : UInt64 :=\n  if a < b then\n-a\n  else\n~~~b\n", "section\ndef g (a b : UInt64) : UInt64 := -a\nend\n", "namespace N1\ndef g (a b : UInt64) : UInt64 := ~~~a\nend N1\ndef g := N1.g\n"]
G = lambda b: H + "def g (a b : UInt64) : UInt64 := " + b + "\n" + W
P = [(b, G(b), True) for b in MUST] + [(b, G(b), False) for b in OTHER] + [(t, H + t + W, False) for t in LAYOUT]

def run(name, P, alone):
    """compile and run the texts P = (name, text, must be accepted) and compare with Lean; `alone`: texts that Lean gets one by one"""
    sys.argv = ["feat_fuzz", sys.argv[1], "1", "0"]
    import feat_fuzz as F
    from multiprocessing import Pool
    V = [0, 1, 7, 254, 255]; INS = [[a, b] for a in V for b in V]   # `z`: 254, 255 are 2^64-2, 2^64-1
    with Pool(F.JOBS) as pool:
        nres = pool.map(F.nano, [(f"o{i}", t, INS) for i, (_, t, _) in enumerate(P)], 4)
        items = [(f"o{i}", t, "m", INS, any(v is not None for v in n.values())) for i, ((_, t, _), n) in enumerate(zip(P, nres))]
        lres = {}
        # accepted texts together (a file with an error: each again alone); rejected ones, statistic only, in small files
        # (a syntax error can hide the next text); a definition of `UInt64.sub` always alone, without a namespace around it
        ns = {f"o{i}" for i, (_, t, _) in enumerate(P) if t in alone}
        A = [x for x in items if x[4] and x[0] not in ns]; R = [x for x in items if not x[4] and x[0] not in ns]; S = [x for x in items if x[0] in ns]
        cut = lambda l, k: [(l[j][0], l[j:j + k]) for j in range(0, len(l), k)]
        one = pool.map_async(F.lean_one, [x[:4] for x in S], 1)
        for d in pool.imap_unordered(F.lean_batch, cut(A, 40) + cut(R, 8)): lres.update(d)
        lres.update({x[0]: r for x, r in zip(S, one.get())})
    acc = both = fails = 0; narrow = []
    for i, ((nm, t, must), n) in enumerate(zip(P, nres)):
        l = lres[f"o{i}"]; x = F.verdict(n, l)
        if x is None: acc += 1
        elif x != "skip": fails += 1; print(f"{x[0]}: {nm}: {x[1]}")
        elif l is None: both += 1
        else: narrow.append(nm)
        if must and x == "skip": fails += 1; print(f"REJECTED (a supported form{', by Lean too' if l is None else ''}): {nm}")
    print("narrow (Lean accepts, nano rejects): " + "; ".join(repr(s) for s in narrow))
    print(f"{name}: {len(P)} texts on {' '.join(t[0] for t in F.TARGETS)}: {acc} accepted with Lean's output, {len(narrow)} narrow, {both} rejected by both, {fails} FAIL")
    sys.exit(1 if fails or acc < sum(p[2] for p in P) else 0)

if __name__ == "__main__": run("op_probe", P, {H + t + W for t in NS})
