import X86S.Prelude
import X86S.Extern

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

def __peek_x87_flags (_ : Unit) : SailM (BitVec 16) := do
  let p ← do readReg x87_fp_pending
  (pure (0b000000#6 +++ ((Sail.BitVec.extractLsb p 6 6) +++ (0b000#3 +++ (Sail.BitVec.extractLsb p 5
            0)))))

def __take_x87_flags (_ : Unit) : SailM (BitVec 16) := do
  let f ← do (__peek_x87_flags ())
  writeReg x87_fp_pending (zeros (n := 7))
  (pure f)

def x87_fp16 (x : fxr16) : SailM (BitVec 16) := do
  writeReg x87_fp_pending ((← readReg x87_fp_pending) ||| x.f)
  (pure x.r)

def x87_fp32 (x : fxr32) : SailM (BitVec 32) := do
  writeReg x87_fp_pending ((← readReg x87_fp_pending) ||| x.f)
  (pure x.r)

def x87_fp64 (x : fxr64) : SailM (BitVec 64) := do
  writeReg x87_fp_pending ((← readReg x87_fp_pending) ||| x.f)
  (pure x.r)

def __f80_from_f32 (a : (BitVec 32)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_from_f32 (← readReg x87_cw) a))

def __f80_from_f64 (a : (BitVec 64)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_from_f64 (← readReg x87_cw) a))

def __f80_from_int16 (a : (BitVec 16)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_from_int16 (← readReg x87_cw) a))

def __f80_from_int32 (a : (BitVec 32)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_from_int32 (← readReg x87_cw) a))

def __f80_from_int64 (a : (BitVec 64)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_from_int64 (← readReg x87_cw) a))

def __f80_from_bcd (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_from_bcd (← readReg x87_cw) a))

def __f80_to_f32 (a : (BitVec 80)) : SailM (BitVec 32) := do
  (x87_fp32 (__fpx_f80_to_f32 (← readReg x87_cw) a))

def __f80_to_f64 (a : (BitVec 80)) : SailM (BitVec 64) := do
  (x87_fp64 (__fpx_f80_to_f64 (← readReg x87_cw) a))

def __f80_to_int16 (a : (BitVec 80)) : SailM (BitVec 16) := do
  (x87_fp16 (__fpx_f80_to_int16 (← readReg x87_cw) a))

def __f80_to_int32 (a : (BitVec 80)) : SailM (BitVec 32) := do
  (x87_fp32 (__fpx_f80_to_int32 (← readReg x87_cw) a))

def __f80_to_int64 (a : (BitVec 80)) : SailM (BitVec 64) := do
  (x87_fp64 (__fpx_f80_to_int64 (← readReg x87_cw) a))

def __f80_to_int16_trunc (a : (BitVec 80)) : SailM (BitVec 16) := do
  (x87_fp16 (__fpx_f80_to_int16_trunc (← readReg x87_cw) a))

def __f80_to_int32_trunc (a : (BitVec 80)) : SailM (BitVec 32) := do
  (x87_fp32 (__fpx_f80_to_int32_trunc (← readReg x87_cw) a))

def __f80_to_int64_trunc (a : (BitVec 80)) : SailM (BitVec 64) := do
  (x87_fp64 (__fpx_f80_to_int64_trunc (← readReg x87_cw) a))

def __f80_to_bcd (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_to_bcd (← readReg x87_cw) a))

def __f80_zero (_ : Unit) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_zero (← readReg x87_cw)))

def __f80_one (_ : Unit) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_one (← readReg x87_cw)))

def __f80_log2_10 (_ : Unit) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_log2_10 (← readReg x87_cw)))

def __f80_log2_e (_ : Unit) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_log2_e (← readReg x87_cw)))

def __f80_pi (_ : Unit) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_pi (← readReg x87_cw)))

def __f80_log10_2 (_ : Unit) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_log10_2 (← readReg x87_cw)))

def __f80_ln_2 (_ : Unit) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_ln_2 (← readReg x87_cw)))

def __f80_extract_exponent (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_extract_exponent (← readReg x87_cw) a))

def __f80_extract_significand (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_extract_significand (← readReg x87_cw) a))

def __f80_yl2x (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_yl2x (← readReg x87_cw) a b))

def __f80_yl2xp1 (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_yl2xp1 (← readReg x87_cw) a b))

def __f80_sin (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_sin (← readReg x87_cw) a))

def __f80_cos (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_cos (← readReg x87_cw) a))

def __f80_sincos (a : (BitVec 80)) : SailM (BitVec 160) := do
  let x ← do (pure (__fpx_f80_sincos (← readReg x87_cw) a))
  writeReg x87_fp_pending ((← readReg x87_fp_pending) ||| x.f)
  (pure x.r)

def __f80_tan (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_tan (← readReg x87_cw) a))

def __f80_atan2 (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_atan2 (← readReg x87_cw) a b))

def __f80_2xm1 (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_2xm1 (← readReg x87_cw) a))

def __f80_scale (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_scale (← readReg x87_cw) a b))

def __f80_round (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_round (← readReg x87_cw) a))

def __f80_prem (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 86) := do
  let x ← do (pure (__fpx_f80_prem (← readReg x87_cw) a b))
  writeReg x87_fp_pending ((← readReg x87_fp_pending) ||| (x.f &&& 0b0010000#7))
  (pure ((Sail.BitVec.extractLsb x.f 1 0) +++ x.r))

def __f80_prem1 (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 86) := do
  let x ← do (pure (__fpx_f80_prem1 (← readReg x87_cw) a b))
  writeReg x87_fp_pending ((← readReg x87_fp_pending) ||| (x.f &&& 0b0010000#7))
  (pure ((Sail.BitVec.extractLsb x.f 1 0) +++ x.r))

