import X86S.X86S
import X86S.Prelude
import X86S.Regs
import X86S.Rflags
import X86S.Operands

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ArchSem

noncomputable section
namespace X86S

open ArchSem

namespace Functions

open x86_barrier
open x86_access_type
open option
open exception
open XRM
open X87Class
open Widen32to64
open VexLaneBinImmOp
open Vendor
open SystemState
open StringOp
open SegAccess
open RotateDir
open RepPrefix
open Register
open RMForms
open RM
open ProcessorMode
open PackedWidenOp
open PackedUnaryOp
open PackedTernaryOp
open PackedShiftOp
open PackedNarrowOp
open PackedLaneImmOp
open PackedBinOp
open PTCKind
open PTAccess
open Narrow64to32
open MandatoryPrefix
open LoopVariant
open LegacyArea
open IOForm
open FPCompareResult
open FMAOrder
open ExceptionClass
open EvexVvvv
open EvexRounding
open EvexMasking
open EvexFpImm
open EvexExt
open EvexConversion
open EventKind
open CmpOp
open AesRound
open ALUOp

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def alu_compute (op : ALUOp) (a : (BitVec k_os)) (b : (BitVec k_os)) (os : Nat) : SailM ((BitVec os) × Bool) := do
  match op with
  | .ALU_ADD =>
    (do
      let result := (a + b)
      (update_flags_add result a b)
      (pure (result, true)))
  | .ALU_OR =>
    (do
      let result := (a ||| b)
      (update_flags_logic result)
      (pure (result, true)))
  | .ALU_ADC =>
    (do
      let result ← do (pure ((a + b) + (zero_extend (m := os) (← readReg CF))))
      (update_flags_adc result a b (← readReg CF))
      (pure (result, true)))
  | .ALU_SBB =>
    (do
      let result ← do (pure ((a - b) - (zero_extend (m := os) (← readReg CF))))
      (update_flags_sbb result a b (← readReg CF))
      (pure (result, true)))
  | .ALU_AND =>
    (do
      let result := (a &&& b)
      (update_flags_logic result)
      (pure (result, true)))
  | .ALU_SUB =>
    (do
      let result := (a - b)
      (update_flags_sub result a b)
      (pure (result, true)))
  | .ALU_XOR =>
    (do
      let result := (a ^^^ b)
      (update_flags_logic result)
      (pure (result, true)))
  | .ALU_CMP =>
    (do
      let result := (a - b)
      (update_flags_sub result a b)
      (pure (result, false)))

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_alu_rm_reg (op : ALUOp) (dest : RM) (reg : GPRRef) (os : Nat) : SailM Unit := do
  let a ← do
    if ((op == ALU_CMP) : Bool)
    then (read_rm_val (os := os) dest)
    else (read_rmw (os := os) dest)
  let b ← do (read_gpr_ref (os := os) reg)
  let (result, wb) ← do (alu_compute op a b os)
  if (wb : Bool)
  then (write_rm_val (os := os) dest result)
  else (pure ())

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_alu_reg_rm (op : ALUOp) (reg : GPRRef) (src : RM) (os : Nat) : SailM Unit := do
  let a ← do (read_gpr_ref (os := os) reg)
  let b ← do (read_rm_val (os := os) src)
  let (result, wb) ← do (alu_compute op a b os)
  if (wb : Bool)
  then (write_gpr_ref (os := (Sail.BitVec.length result)) reg result)
  else (pure ())

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_alu_acc_imm (op : ALUOp) (imm : (BitVec k_os)) (os : Nat) (x_3 : Prefixes) : SailM Unit := do
  let a ← do (read_gpr (os := os) RAX)
  let (result, wb) ← do (alu_compute op a imm os)
  if (wb : Bool)
  then (write_gpr (os := os) RAX result)
  else (pure ())

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_alu_rm_imm (op : ALUOp) (dest : RM) (imm : (BitVec k_os)) (os : Nat) : SailM Unit := do
  let a ← do
    if ((op == ALU_CMP) : Bool)
    then (read_rm_val (os := os) dest)
    else (read_rmw (os := os) dest)
  let (result, wb) ← do (alu_compute op a imm os)
  if (wb : Bool)
  then (write_rm_val (os := os) dest result)
  else (pure ())

/-- Type quantifiers: reg : Nat, 0 ≤ reg ∧ reg ≤ 7 -/
def group1_op (reg : Nat) : ALUOp :=
  match reg with
  | 0 => ALU_ADD
  | 1 => ALU_OR
  | 2 => ALU_ADC
  | 3 => ALU_SBB
  | 4 => ALU_AND
  | 5 => ALU_SUB
  | 6 => ALU_XOR
  | _ => ALU_CMP

