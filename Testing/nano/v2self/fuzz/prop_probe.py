#!/usr/bin/env python3
"""prop_probe.py DIR : the propositional spellings of an `if` condition, `=` `≠` `≤` `≥` `∧` `∨` `¬` (Nano/Lexer/PropSpec.lean, Testing/notes/FE_PROP.md),
nano vs REAL Lean.  MUST: accepted, with Lean's `#eval`.  OTHER: rejected, or accepted with Lean's `#eval`; the ones Lean accepts are counted as narrow.
The driver, the inputs (all pairs of 0, 1, 7, 2^64-2, 2^64-1) and DIR: op_probe.py.  Exit 1 on any finding.  UNPROVEN test glue."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from op_probe import H, W, G, run
C = "then 111 else 222"
# conditions nano must accept
OK = ["a = b", "a ≠ b", "a ≤ b", "a ≥ b", "¬ a < b", "¬ a = b", "¬a = b", "¬(a = b)", "¬ (a ≤ b)", "¬¬a = b", "¬ ¬ a < b", "¬ a ≠ b", "¬ a > b", "¬ a >= b", "(a = b)", "(¬ a = b)",
  "a < b ∧ b < 9", "a < b ∨ b < 9", "a = 7 ∧ b = 7", "a = 7 ∨ b = 7", "a = b ∧ b = 7 ∧ a ≠ 1", "a = b ∨ b = 7 ∨ a = 1", "a = 1 ∨ b = 7 ∧ a ≤ b", "a = 1 ∧ b = 7 ∨ a ≤ b", "¬ a = 1 ∧ b = 7", "¬ a = 1 ∨ b = 7",
  "¬ (a = 1 ∧ b = 7)", "¬ (a = 1 ∨ b = 7)", "(a = 1 ∨ b = 7) ∧ a ≤ b", "a ≤ b ∧ (a = 1 ∨ b = 7)", "(a = 1 ∧ b = 7) ∨ (a = 7 ∧ b = 1)", "¬ (¬ a = 1 ∧ ¬ b = 7)", "a = 1 ∧ (b = 7 ∧ a ≤ b)", "(a = 1 ∧ b = 7) ∧ a ≤ b",
  "((a ≤ b) ∧ (b ≥ 1)) ∨ (a = 7)", "a < b ∧ b > 1 ∨ a >= 7 ∧ b <= 7",
  # both spellings, where the connectives are of one kind
  "a = b && b = 7", "a = b || b = 7", "a == b ∧ b != 7", "a == b ∨ b != 7", "!(a = b)", "!a = b", "! a ≠ b", "¬ a == b", "¬ (a == b)", "¬ a != b", "¬ !a = b", "!¬ a = b", "(a = b) && b == 7", "!(a = b ∧ b = 7)", "¬ (a = b && b = 7)",
  "a <= b ∧ a ≥ 1", "¬ a = b && b = 7", "!a = b ∧ b = 7",
  # operands: precedence, numbers, calls, an `if` or a `let` inside
  "a + 1 = b", "a = b + 1", "a * 2 ≤ b - 1", "a &&& 1 = b &&& 1", "a ||| b ≠ a", "a >>> 1 = b", "a = b >>> 1", "f a b = f b a", "f a b ≤ 9 ∧ a = 0", "7 = a", "0 ≤ a", "a = 5 - 7", "5 - 7 = a", "-a = b", "a = -b", "~~~a = b", "a = ~~~b",
  "a ≤ -b ∧ -b ≠ 0", "max a b = b", "a = min a b", "UInt64.sub a b = 0", "(if a = b then a else 7) = b", "(if a = 1 ∧ b = 7 then a else b) = 1", "a = 18446744073709551615", "a = 0x7", "a = b % 7", "a / 7 = 0",
  "(if a = 1 ∨ b = 7 then 1 else 0) = 1 ∧ a ≠ b", "a = (b)", "(a) = (b)", "(a + b) = (b + a)",
  # no blanks
  "a=b", "a≠b", "a≤b", "a≥b", "a<b∧b<9", "a<b∨b<9", "¬a<b", "¬(a=b)∧b=7", "a=-b", "a=(b)", "a=1∧b=7∨a≤b", "(a=b)∧¬b=7", "5=a", "a+1=b"]
MUST = [f"if {c} {C}" for c in OK] + [
  "if a = 0 then 1 else if a = 1 ∧ b = 7 then 2 else if a ≤ b then 3 else 4", "if a = 1 ∧ b = 7 then 1 else if a == 7 && b == 1 then 2 else 3", "if a == 1 || b == 7 then 1 else if a = 7 ∨ b = 1 then 2 else 3",
  "(if a = 1 then 1 else 0) + (if b ≠ 1 then 2 else 0)", "if a = b then if b = 7 ∧ a ≥ 1 then 1 else 2 else 3", "let c := a + b; if c = 0 ∨ c = 8 then c else 9", "let k : UInt64 := 3; if a = k then 1 else 2", "let k := 3; if k = 3 then a else b",
  "match a with | 0 => if b = 7 then 1 else 2 | _ => if b ≤ 1 ∨ a = 7 then 3 else 4", "let c := if a = b then 1 else a; c + 1", "f (if a = b then a else 1) b", "if a = b then a else b",
  "if a = 1\n    ∧ b = 7 then 1 else 2", "if a = 1 ∧\n    b = 7 then 1 else 2", "if a\n    = b then 1 else 2", "if ¬\n    a = b then 1 else 2", "if a = 1 -- one\n    ∧ b = 7 then 1 else 2", "let c := a\n  if c = b then 1 else 2",
  "let c := a + b\n  if c = 0 ∨ c = 8\n    ∨ c = 9 then c else 9"]
# conditions refused in the old spelling too, texts that are no conditions, do not parse, or mix `&&` `||` with `∧` `∨` (PropSpec: refused also where Lean accepts them)
NO = ["((a = b))", "(let c := a + b; c) = 0", "a = b = 7", "a = b == 7", "a == b = 7", "a ≤ b = 7", "a = b ≠ 7", "a ≤ b ≤ 7", "a = b && b = 7 ∧ a = 1", "a = b || b = 7 ∨ a = 1", "a = b || b = 7 && a = 1 ∨ b = 1", "a = b ∧ b = 7 && a = 1 ∧ b = 1", "a = b || b = 7 ∧ a = 1 ∨ b = 1",
  "(a = b && b = 7 ∧ a = 1)", "¬ (a = b || b = 7 ∨ a = 1)", "a = b ∧ (b = 7 || b = 1 ∨ a = 1)", "a = b ∧ b = 7 && a = 1", "a = b ∨ b = 7 || a = 1", "a = b || b = 7 ∧ a = 1", "(a = b && b = 7) ∧ a = 1", "(a = b ∧ b = 7) && a = 1",
  "(if a == 1 && b == 7 then 1 else 0) = 1 ∧ a ≠ b", "a = b && (if a = 1 ∧ b = 7 ∧ a = 1 then 1 else 2) = 1 ∧ a = b",
  "a=~~~b", "a =~~~b", "a=~b", "a =~ b", "a =/= b", "a =? b", "a === b", "a = = b", "a =< b", "a => b", "a := b", "a ≠= b", "a ¬= b", "a !== b", "a ≤= b", "a <≤ b", "a ∧ b", "a ∨ b", "¬ a", "a", "a = b ∧ a", "a ∧ a = b", "(a ∧ b) = 7",
  "(a = b) = 7", "¬ (a = b) = 7", "(a = b) = (b = 7)", "(a = b) == (b = 7)", "a = (b = 7)", "a = ¬ b", "a = b ¬", "a = b ∧", "∧ a = b", "= a b", "a =", "= b", "a = b ∧ ∧ b = 7", "a = b ∧∧ b = 7", "a = b ¬ b = 7", "¬", "()", "a = ()", "¬ = a b",
  "a = b , b = 7", "h : a = b", "a = b ∧ₑ b = 7", "a =ₐ b", "a ≟ b", "a ⩽ b", "a ∈ b", "a ∣ b", "a ↔ b", "a = b ↔ b = 7", "a = b → b = 7", "a /\\ b", "a = 1 /\\ b = 7", "a = 1 \\/ b = 7", "Not (a = b)", "And (a = 1) (b = 7)", "Eq a b", "a = b |> f a",
  "f a <| b = 7", "f a $ b = 7", "a = f a <| b", "decide (a = b)", "True", "a = b ∧ True", "a = []", "[] = a", "a = bnew", "(a, b) = (b, a)", "1 <<< 3 = a", "a = 1 <<< 3", "7 = a >>> 1", "7 ≤ a >>> 1", "a >>> 1 ≤ 7 ∧ 7 ≤ b >>> 1"]
OTHER = [f"if {c} {C}" for c in NO] + [
  # the tokens anywhere else
  "a = b", "a == b", "(a = b)", "a ≤ b", "a ∧ b", "¬ a", "a + (b = 7)", "f (a = b) b", "f (a := 1) b", "f (x = 1) b", "let c = a; c", "let c = a + 1\n  c", "let c := a = b; c", "let c := a = b; if c then 1 else 2", "let c : Bool := a = b; if c then 1 else 2",
  "let c : Prop := a = b; if c then 1 else 2", "let c := a == b; if c then 1 else 2", "let (c, d) = (a, b); c", "let (c, d) := (a, b = 7); c", "match a = b with | _ => 1", "match a, b = 7 with | _, _ => 1", "match a with | = 1 => 1 | _ => 2",
  "match a with | 1 = 1 => 1 | _ => 2", "if a = b then b = 7 else a = 1", "if a = b then 1 else 2 = 2", "(if a = b then 1 else 2) = 2", "{ c = 1 }", "{ c := a }", "max (a = b) 1", "-(a = b)", "¬ if a = b then 1 else 2", "if if a = b then 1 else 2 then 1 else 2",
  "if a = b 1 else 2", "if a = b then 1", "if = then 1 else 2", "if a = b ∧ if a = 1 then 1 else 2 then 1 else 2", "fun c = c", "a =", "∨", "a ≤", "≠",
  # an operator at a line start (Lean's layout)
  "if a = 1\n∧ b = 7 then 1 else 2", "if a = 1 ∧\nb = 7 then 1 else 2", "let c := a\n  = b\n  c", "let c := a + b\n  ∧ c", "if a\n  = b then 1 else 2"]
TEXTS = ["def r : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => if x = 9 ∨ x ≥ 200 then x else r n (x + 1)\ndef g (a b : UInt64) : UInt64 := r 5 (a + b)\n",
  "def e : UInt64 → UInt64 → UInt64 := fun x y => if x = y ∨ x = 1 then 3 else 4\ndef g (a b : UInt64) : UInt64 := e a b\n",
  "def e (a b : UInt64) : UInt64 := if a == 1 && b == 7 then 1 else 2\ndef g (a b : UInt64) : UInt64 := if a = 1 ∧ b = 7 then e a b else 3\n",
  "def g (a b : UInt64) : UInt64 :=\n  if a = b then\n    1\n  else if a = 1\n      ∨ b = 7 then\n    2\n  else\n    3\n"]
NOT = ["def r : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => if n = 2 then x else r n (x + 1)\ndef g (a b : UInt64) : UInt64 := r 5 (a + b)\n",
  "def e : UInt64 → UInt64 → UInt64\n  | 0, y => if y = 7 then 1 else 2\n  | x, y => if x = y ∧ ¬ x = 1 then 3 else 4\ndef g (a b : UInt64) : UInt64 := e a b\n",
  "namespace N1\ndef e (a b : UInt64) : UInt64 := if a = 1 ∧ b = 7 then 1 else 2\nend N1\nsection\ndef g (a b : UInt64) : UInt64 := if a ≠ b then 1 else 2\nend\n",
  "def g (a b : UInt64) : UInt64 = a\n", "def g (a = b : UInt64) : UInt64 := a\n", "def g (a b : UInt64) : UInt64 ≤ a\n", "def e (a b : UInt64) : Bool := a = b\ndef g (a b : UInt64) : UInt64 := if e a b then 1 else 2\n",
  "def e (a b : UInt64) : Prop := a = b\ndef g (a b : UInt64) : UInt64 := if e a b then 1 else 2\n", "def g (a b : UInt64) : UInt64 := if x = [] then a else b\n", "def e (x y : List UInt8) : UInt64 := if x = y then 1 else 2\ndef g (a b : UInt64) : UInt64 := e [] []\n",
  "def e (x y : Buf) : UInt64 := if x = y then 1 else 2\ndef g (a b : UInt64) : UInt64 := e bnew bnew\n", "def e (x : List UInt8) : UInt64 := if x = [] then 1 else 2\ndef g (a b : UInt64) : UInt64 := e []\n", "¬ def g (a b : UInt64) : UInt64 := a\n",
  "def r : Nat → UInt64 → UInt64\n  | 0, x => x\n  | n + 1, x => if n = x then x else r n (x + 1)\ndef g (a b : UInt64) : UInt64 := r 5 (a + b)\n"]
P = [(b, G(b), True) for b in MUST] + [(b, G(b), False) for b in OTHER] + [(t, H + t + W, True) for t in TEXTS] + [(t, H + t + W, False) for t in NOT]

if __name__ == "__main__": run("prop_probe", P, {t for _, t, _ in P if "namespace" in t})
