/- Nano/Base/CmpTab: THE comparison table. One row per `.ite cmp` code; the functions below read their column here.
`Sem` reads `CmpOk` and `sem` (Nano/Main/SemCore.lean): they are part of the meaning of the source language.

Stage functions that are lookups into this table (names kept):
  `SemCore.ev` (`CmpOk`, `sem`), `ExprSpec.emit` and `MainTy.TyN.ite` (`CmpOk`), `EVX.cmpF` (`sem`), `EVX.cmpJ`
  (`br`, `swap`), `GenRef.ifHdM` (`br.f3`, `swap`), the Sem ↔ machine step `EVX.step_cmp` (`taken_iff`).
Rules of the table:
* operands are NEVER reordered: `a` is evaluated first and popped into x5, `b` into x6. A comparison that needs the
  other order of the machine test (`>`, `<=`) sets `swap` (the branch reads x6, x5); nothing upstream moves.
* a code is a SOURCE code (`src`, `CmpOk`: the parser builds it, `Sem` gives it a meaning, the emitter accepts it) or a
  machine-only code (code 3: the signed IF that Gen recognises by a pattern, Nano/Run/NdSem `IfHd`).
* an unknown code reads the row `bad` = unsigned `<` on the machine side; `Sem` rejects it.  Columns `tag`, `Br.arm`,
  `Br.x86` have no reader (Testing/notes/TABLES.md: how to add a comparison).  Imports only Lean core. -/

namespace CmpTab

/-- the conditional branches an IF head can use (J and RV64 have each; all are `SafeX` at offset +2) -/
inductive Br where
  | beq | bltu | bgeu | blt
  deriving DecidableEq, Repr

namespace Br

/-- the branch is taken, on its first and second register's values (`CallProbe.step`) -/
def holds : Br → UInt64 → UInt64 → Prop
  | .beq, p, q => p = q
  | .bltu, p, q => p.toNat < q.toNat
  | .bgeu, p, q => q.toNat ≤ p.toNat
  | .blt, p, q => (p + 9223372036854775808).toNat < (q + 9223372036854775808).toNat

instance (k : Br) (p q : UInt64) : Decidable (k.holds p q) := by cases k <;> unfold holds <;> infer_instance

/-- RV64 B-type funct3 (`C.g4`, `CallProbe.encG`) -/
def f3 : Br → UInt64
  | .beq => 0 | .bltu => 6 | .bgeu => 7 | .blt => 4

/-- AArch64: the condition of the `b.cond` after `subs` (`ArmEnc.compBr`: EQ, LO, HS, LT) -/
def arm : Br → Nat
  | .beq => 0 | .bltu => 3 | .bgeu => 2 | .blt => 11

/-- x86-64: the `jcc` condition of the J → x86 translator (Testing/x86 `e128`: je, jb, jae); `none`: the translator
has no signed branch yet -/
def x86 : Br → Option Nat
  | .beq => some 4 | .bltu => some 2 | .bgeu => some 3 | .blt => none

end Br

/-- one comparison, every stage's view of it -/
structure Row where
  /-- the AST code (`Nd.ite cmp`) -/
  code : Nat
  /-- the lexer's token tag (`ParSpec.pExpr`); 0: no token -/
  tag : Nat
  /-- a source code: parsed, meaningful in `Sem`, accepted by the emitter (`CmpOk`) -/
  src : Bool
  /-- the meaning on the (left, right) operand values: `SemCore.ev`'s test, the machine's `cmpF` -/
  sem : UInt64 → UInt64 → Bool
  /-- the IF head's branch to the THEN arm, and whether it reads (x6, x5) = (right, left) instead of (x5, x6) -/
  br : Br
  swap : Bool

/-- the row of an unknown code: the machine's unsigned `<` (theorems about source comparisons take `CmpOk`) -/
def bad : Row :=
  { code := 0, tag := 0, src := false, sem := fun x y => decide (x < y), br := .bltu, swap := false }

/-- **the table** (code order). Adding a comparison: a new row here, extend `CmpOk` (source code) and `row_cases`. -/
def row : Nat → Row
  | 0 => bad
  | 1 => { code := 1, tag := 23, src := true, sem := fun x y => decide (x = y), br := .beq, swap := false }
  | 2 => { code := 2, tag := 20, src := true, sem := fun x y => decide (x < y), br := .bltu, swap := false }
  | 3 => { code := 3, tag := 0, src := false,
           sem := fun x y => decide (x + 9223372036854775808 < y + 9223372036854775808), br := .blt, swap := false }
  | 4 => { code := 4, tag := 60, src := true, sem := fun x y => decide (y < x), br := .bltu, swap := true }
  | _ + 5 => bad

/-- on a literal code `simp` reads the row; a symbolic `row c` stays folded -/
theorem row_big (n : Nat) : row (n + 5) = bad := rfl
attribute [simp] row.eq_1 row.eq_2 row.eq_3 row.eq_4 row.eq_5 row_big

/-- the source codes; `rcases h with rfl | rfl` (or `cmp_cases h`) splits on them -/
@[simp] abbrev CmpOk (c : Nat) : Prop := c = 1 ∨ c = 2 ∨ c = 4

set_option hygiene false in
/-- `cmp_cases h` (h : CmpOk c): one goal per source row, `c` replaced by the code -/
macro "cmp_cases " h:term : tactic => `(tactic| obtain rfl | rfl | rfl := $h)

/-- every code reads one of the rows: a fact about all codes is one case per row plus `bad` -/
theorem row_cases (c : Nat) : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ row c = bad := by
  match c with
  | 0 => exact .inr (.inr (.inr (.inr rfl)))
  | 1 => exact .inl rfl
  | 2 => exact .inr (.inl rfl)
  | 3 => exact .inr (.inr (.inl rfl))
  | 4 => exact .inr (.inr (.inr (.inl rfl)))
  | n + 5 => exact .inr (.inr (.inr (.inr rfl)))

/-- the table is consistent: a source code is a row marked `src` that sits at its own code and has a token -/
theorem ok_iff (c : Nat) : CmpOk c ↔ (row c).src = true := by
  rcases row_cases c with rfl | rfl | rfl | rfl | h
  · simp
  · simp
  · simp
  · simp
  · rw [h]; simp only [CmpOk, bad, Bool.false_eq_true, iff_false]
    rintro (rfl | rfl | rfl) <;> simp [bad] at h
theorem row_code {c : Nat} (h : CmpOk c) : (row c).code = c ∧ (row c).tag ≠ 0 := by
  cmp_cases h <;> decide

/-- the meaning of code `c` on the (left, right) operand values -/
def sem (c : Nat) (x y : UInt64) : Bool := (row c).sem x y

@[simp] theorem sem_1 (x y : UInt64) : sem 1 x y = decide (x = y) := rfl
@[simp] theorem sem_2 (x y : UInt64) : sem 2 x y = decide (x < y) := rfl
@[simp] theorem sem_4 (x y : UInt64) : sem 4 x y = decide (y < x) := rfl
@[simp] theorem sem_3 (x y : UInt64) : sem 3 x y = decide (x + 9223372036854775808 < y + 9223372036854775808) := by
  unfold sem; rw [row.eq_4]

/-- code 3 (the signed `<`) is code 2 on the operands biased by 2^63 (Nano/Run/SignedCmp.lean) -/
theorem sem_signed (x y : UInt64) : sem 3 x y = sem 2 (x + 9223372036854775808) (y + 9223372036854775808) := by
  rw [sem_3, sem_2]

/-- the IF head's branch of code `c` is taken, on x5 = `p` (left operand) and x6 = `q` (right operand) -/
def taken (c : Nat) (p q : UInt64) : Prop :=
  (row c).br.holds (if (row c).swap then q else p) (if (row c).swap then p else q)

/-- **each row's branch computes its meaning** (checked row by row; the only Sem ↔ machine fact about a comparison) -/
theorem taken_iff (c : Nat) (p q : UInt64) : taken c p q ↔ sem c p q = true := by
  have hlt : ∀ (x y : UInt64), x.toNat < y.toNat ↔ decide (x < y) = true := fun x y => by
    rw [decide_eq_true_iff, UInt64.lt_iff_toNat_lt]
  rcases row_cases c with rfl | rfl | rfl | rfl | h
  · simp [taken, sem, Br.holds]
  · exact hlt p q
  · exact hlt _ _
  · exact hlt q p
  · unfold taken sem; rw [h]; exact hlt p q

end CmpTab
