/- Nano/Base/OpTab: THE binary-operator table. One row per `.bin op` / J `.alu op` code; the functions below read
their column here instead of keeping their own `if op = 1 … else` chain (Testing/notes/TABLES.md: how to add an operator).

Stage functions that are lookups into this table (names kept, so `simp [aluf]`-style proofs still unfold):
  `CallProbe.aluf` (`alu`), `CallProbe.binR` (`lean`), `NanoMain.binop` (`lean`, `OpOk`), `ExprSpec.binX` and
  `Bridge.Typed.binHead` (`lc`), `CallProbe.aluF` (`rv`), `SimW.ropOf` (`rop`), `ArmEnc.aluC` (`arm`), `JT.aluV`
  (`armV`), `CallProbe.binG`/`binL`/`bin6` (`guard`).
`Sem` reads `lean` and `OpOk` (`binop`, Nano/Main/SemCore.lean): they are part of the meaning of the source language.
The parser's `ParSpec.opInfo` is its own literal table, checked against `tag`/`prec` by `MainTyP.opInfo_tab`; C's Gen does
not read this table.  An unknown code reads the row `bad`.  Imports Nano.Base.V2.Gen (the v2 code generator) for `ROp`. -/
import Nano.Base.V2.Gen

namespace OpTab
open Nano.V2B

/-- one binary operator, every stage's view of it -/
structure Row where
  /-- the AST / J code (`Nd.bin op`, `J.alu op`) -/
  code : Nat
  /-- the lexer's token tag and the parser's precedence (`ParSpec.opInfo tag = some (code, prec)`) -/
  tag : Nat
  prec : Nat
  /-- Lean's value: the meaning (`NanoMain.binop`) and BIN's result (`CallProbe.binR`) -/
  lean : UInt64 → UInt64 → UInt64
  /-- the J `.alu` instruction's value = the RISC-V instruction's (`CallProbe.aluf`); differs from `lean` only where
  RISC-V differs from Lean (`divu` by 0 = all ones; BIN's zero guard repairs it, see `guard`) -/
  alu : UInt64 → UInt64 → UInt64
  /-- RV64 R-type (funct7, funct3) (`CallProbe.aluF`, C's g31) and nano-v2's name for it (`SimW.ropOf`) -/
  rv : UInt64 × UInt64
  rop : ROp
  /-- AArch64: the 3-register data-processing base word when ONE word computes `alu` (`ArmEnc.aluC`), and that word's
  value `armV a b z` (`JT.aluV`; `z` = x17, the addend of `madd`). `none`: the ARM blocks use a multi-word template -/
  arm : Option Nat
  armV : UInt64 → UInt64 → UInt64 → UInt64
  /-- the Lean constants `binX` emits: (function, heterogeneous instance, UInt64 instance) -/
  lc : String × String × String
  /-- BIN's template appends the zero guard after the instruction (`binG`, template length `binL` 8 instead of 5) -/
  guard : Bool
  /-- x86-64 (Kraken backend): encoding hook, not used yet -/
  x86 : Option Nat := none

/-- the row of an unknown code: no encoding, zero values (theorems about operators take `OpOk`) -/
def bad : Row :=
  { code := 0, tag := 0, prec := 0, lean := fun _ _ => 0, alu := fun _ _ => 0, rv := (0, 0), rop := .add,
    arm := none, armV := fun _ _ _ => 0, lc := ("", "", ""), guard := false }

/-- **the table** (code order). Adding an operator: Testing/notes/TABLES.md, checklist step 1 (lists every place in this file). -/
def row : Nat → Row
  | 0 => bad
  | 1 => { code := 1, tag := 10, prec := 65, lean := (· + ·), alu := (· + ·), rv := (0, 0), rop := .add,
           arm := some 0x8B000000, armV := fun a b _ => a + b,
           lc := ("HAdd.hAdd", "instHAdd", "instAddUInt64"), guard := false }
  | 2 => { code := 2, tag := 11, prec := 65, lean := (· - ·), alu := (· - ·), rv := (32, 0), rop := .sub,
           arm := some 0xCB000000, armV := fun a b _ => a - b,
           lc := ("HSub.hSub", "instHSub", "instSubUInt64"), guard := false }
  | 3 => { code := 3, tag := 12, prec := 70, lean := (· * ·), alu := (· * ·), rv := (1, 0), rop := .mul,
           arm := some 0x9B004400, armV := fun a b z => z + a * b,
           lc := ("HMul.hMul", "instHMul", "instMulUInt64"), guard := false }
  | 4 => { code := 4, tag := 26, prec := 60, lean := (· &&& ·), alu := (· &&& ·), rv := (0, 7), rop := .and,
           arm := some 0x8A000000, armV := fun a b _ => a &&& b,
           lc := ("HAnd.hAnd", "instHAndOfAndOp", "instAndOpUInt64"), guard := false }
  | 5 => { code := 5, tag := 27, prec := 55, lean := (· ||| ·), alu := (· ||| ·), rv := (0, 6), rop := .or,
           arm := some 0xAA000000, armV := fun a b _ => a ||| b,
           lc := ("HOr.hOr", "instHOrOfOrOp", "instOrOpUInt64"), guard := false }
  | 6 => { code := 6, tag := 28, prec := 75, lean := (· <<< ·), alu := (· <<< ·), rv := (0, 1), rop := .sll,
           arm := some 0x9AC02000, armV := fun a b _ => a <<< b,
           lc := ("HShiftLeft.hShiftLeft", "instHShiftLeftOfShiftLeft", "instShiftLeftUInt64"), guard := false }
  | 7 => { code := 7, tag := 29, prec := 75, lean := (· >>> ·), alu := (· >>> ·), rv := (0, 5), rop := .srl,
           arm := some 0x9AC02400, armV := fun a b _ => a >>> b,
           lc := ("HShiftRight.hShiftRight", "instHShiftRightOfShiftRight", "instShiftRightUInt64"), guard := false }
  | 8 => { code := 8, tag := 22, prec := 58, lean := (· ^^^ ·), alu := (· ^^^ ·), rv := (0, 4), rop := .xor,
           arm := some 0xCA000000, armV := fun a b _ => a ^^^ b,
           lc := ("HXor.hXor", "instHXorOfXorOp", "instXorOpUInt64"), guard := false }
  | 9 => { code := 9, tag := 24, prec := 70, lean := (· / ·), alu := fun a b => if b = 0 then 0 - 1 else a / b,
           rv := (1, 5), rop := .divu, arm := some 0x9AC00800, armV := fun a b _ => a / b,
           lc := ("HDiv.hDiv", "instHDiv", "instDivUInt64"), guard := true }
  | 10 => { code := 10, tag := 25, prec := 70, lean := (· % ·), alu := (· % ·), rv := (1, 7), rop := .remu,
            arm := none, armV := fun _ _ _ => 0,
            lc := ("HMod.hMod", "instHMod", "instModUInt64"), guard := false }
  | _ + 11 => bad

/-- on a literal code `simp` reads the row (`row 9` ↦ its fields); a symbolic `row op` stays folded -/
theorem row_big (n : Nat) : row (n + 11) = bad := rfl
attribute [simp] row.eq_1 row.eq_2 row.eq_3 row.eq_4 row.eq_5 row.eq_6 row.eq_7 row.eq_8 row.eq_9 row.eq_10 row.eq_11
  row_big

/-- the codes the table defines (contiguous from 1); `simp` unfolds it to the range -/
@[simp] abbrev OpOk (op : Nat) : Prop := 1 ≤ op ∧ op ≤ 10

/-- a defined code is one of the rows (`op_cases h` splits on it) -/
theorem ok_cases {op : Nat} (h : OpOk op) :
    op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 := by
  obtain ⟨h1, h2⟩ := h; omega

set_option hygiene false in
/-- `op_cases h` (h : OpOk op): one goal per row, `op` replaced by the code -/
macro "op_cases " h:term : tactic =>
  `(tactic| rcases OpTab.ok_cases $h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)

/-- the table is consistent: each row sits at its own code, a defined code has a token, an unknown one is `bad` -/
theorem row_code {op : Nat} (h : OpOk op) : (row op).code = op ∧ (row op).tag ≠ 0 := by
  op_cases h <;> decide
theorem row_bad {op : Nat} (h : ¬ OpOk op) : row op = bad := by
  match op, h with
  | 0, _ => rfl
  | n + 11, _ => rfl
  | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h => exact absurd ⟨by decide, by decide⟩ h

/-- every code reads a row of the table or `bad`: a fact about all codes is `op_cases` plus the `bad` row -/
theorem row_cases (op : Nat) : OpOk op ∨ row op = bad :=
  if h : OpOk op then .inl h else .inr (row_bad h)

/-- the guarded rows (op 9, `divu`: BIN appends the zero guard `CallProbe.guard_div`) -/
theorem guard_iff (op : Nat) : (row op).guard = true ↔ op = 9 := by
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | n + 11 => simp [row_big, bad]

theorem guard_ne {op : Nat} (h : op ≠ 9) : (row op).guard = false :=
  Bool.eq_false_iff.mpr fun e => h ((guard_iff op).mp e)

/-- BIN's value is Lean's except where the guard repairs it -/
theorem alu_lean {op : Nat} (h : OpOk op) (hg : (row op).guard = false) (a b : UInt64) :
    (row op).alu a b = (row op).lean a b := by
  op_cases h <;> first | rfl | exact absurd hg (by decide)

end OpTab
