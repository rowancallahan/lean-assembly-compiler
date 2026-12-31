import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.Regs
import X86S.Exceptions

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

def SIMD_FP_PRE : (BitVec 6) := 0b000111#6

def simd_fp_raise (f : (BitVec 6)) : SailM Unit := do
  if ((! (← readReg simd_fp_sae)) : Bool)
  then writeReg simd_fp_flags ((← readReg simd_fp_flags) ||| f)
  else (pure ())

def simd_fp_collect (_ : Unit) : SailM Unit := do
  (simd_fp_raise (← (__simd_fp_take_flags ())))

def simd_fp_discard (_ : Unit) : SailM Unit := do
  let _ ← do (__simd_fp_take_flags ())
  writeReg simd_fp_flags (zeros (n := 6))

def simd_fp_reset (_ : Unit) : SailM Unit := do
  writeReg simd_fp_flags (zeros (n := 6))
  writeReg simd_fp_sae false
  writeReg simd_fp_snapshot false

def simd_fp_begin (_ : Unit) : SailM Unit := do
  let _ ← do (__simd_fp_take_flags ())
  (simd_fp_reset ())
  if (((Sail.BitVec.extractLsb (← readReg MXCSR) 12 7) != 0b111111#6) : Bool)
  then
    (do
      writeReg simd_fp_snapshot true
      writeReg simd_fp_saved_zmm (← readReg ZMM)
      writeReg simd_fp_saved_gpr (← readReg GPR)
      writeReg simd_fp_saved_kreg (← readReg KREG)
      writeReg simd_fp_saved_x87_st (← readReg x87_ST)
      writeReg simd_fp_saved_x87_sw (← readReg x87_sw)
      writeReg simd_fp_saved_x87_tw (← readReg x87_tw))
  else (pure ())

def simd_fp_end (_ : Unit) : SailM Unit := do
  (simd_fp_collect ())
  let f ← do readReg simd_fp_flags
  let snapshot ← do readReg simd_fp_snapshot
  (simd_fp_reset ())
  if ((f != (zeros (n := 6))) : Bool)
  then
    (do
      let mxcsr ← do readReg MXCSR
      let unmasked := (f &&& (Complement.complement (Sail.BitVec.extractLsb mxcsr 12 7)))
      let report :=
        if (((f &&& (SIMD_FP_PRE &&& unmasked)) != (zeros (n := 6))) : Bool)
        then (f &&& SIMD_FP_PRE)
        else f
      writeReg MXCSR (mxcsr ||| (zero_extend (m := 32) report))
      if (((report &&& unmasked) != (zeros (n := 6))) : Bool)
      then
        (do
          if (snapshot : Bool)
          then
            (do
              writeReg ZMM (← readReg simd_fp_saved_zmm)
              writeReg GPR (← readReg simd_fp_saved_gpr)
              writeReg KREG (← readReg simd_fp_saved_kreg)
              writeReg x87_ST (← readReg simd_fp_saved_x87_st)
              writeReg x87_sw (← readReg simd_fp_saved_x87_sw)
              writeReg x87_tw (← readReg simd_fp_saved_x87_tw))
          else (pure ())
          if (((BitVec.access (← readReg CR4) 10) == 1#1) : Bool)
          then sailThrow ((Fault (EXN_XM, 0x00000000#32)))
          else (raise_UD ()))
      else (pure ()))
  else (pure ())

def simd_fp_abort (_ : Unit) : SailM Unit := do
  let _ ← do (__simd_fp_take_flags ())
  (simd_fp_reset ())

