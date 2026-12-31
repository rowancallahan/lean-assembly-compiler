import X86S.X86S
import X86S.Prelude
import X86S.Extern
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

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [16, 32, 64] -/
def avx_fmaddsub (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) (c : (BitVec k_vl)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length c)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length r) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i eb)
      let ae := (velem_nat eb a i)
      let be := (velem_nat eb b i)
      let ce := (velem_nat eb c i)
      (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
          (← do
            if (((Int.tmod i 2) == 0) : Bool)
            then (fp_fmsub ae be ce)
            else (fp_fmadd ae be ce))))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [16, 32, 64] -/
def avx_fmsubadd (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) (c : (BitVec k_vl)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length c)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length r) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i eb)
      let ae := (velem_nat eb a i)
      let be := (velem_nat eb b i)
      let ce := (velem_nat eb c i)
      (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
          (← do
            if (((Int.tmod i 2) == 0) : Bool)
            then (fp_fmadd ae be ce)
            else (fp_fmsub ae be ce))))
  (pure loop_vars)

