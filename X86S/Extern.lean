import X86S.Prelude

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

/- STUBS: decimal arithmetic, unknown functions -/
deriving instance Inhabited for fp80
deriving instance Inhabited for fpr16
deriving instance Inhabited for fpr32
deriving instance Inhabited for fpr64
deriving instance Inhabited for fprcmp
deriving instance Inhabited for fxr16
deriving instance Inhabited for fxr160
deriving instance Inhabited for fxr32
deriving instance Inhabited for fxr64
deriving instance Inhabited for fxr80
deriving instance Inhabited for fxr84
deriving instance Inhabited for fxrcmp
opaque __f80_abs : fp80 → fp80
opaque __f80_chs : fp80 → fp80
opaque __fpe_f16_add : (BitVec 32) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_compare : (BitVec 32) → (BitVec 16) → (BitVec 16) → fprcmp
opaque __fpe_f16_div : (BitVec 32) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_fmadd : (BitVec 32) → (BitVec 16) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_fmsub : (BitVec 32) → (BitVec 16) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_fnmadd : (BitVec 32) → (BitVec 16) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_fnmsub : (BitVec 32) → (BitVec 16) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_getexp : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_f16_getmant : (BitVec 32) → (BitVec 16) → (BitVec 8) → fpr16
opaque __fpe_f16_max : (BitVec 32) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_min : (BitVec 32) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_mul : (BitVec 32) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_rcp : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_f16_reduce : (BitVec 32) → (BitVec 16) → (BitVec 8) → fpr16
opaque __fpe_f16_rndscale : (BitVec 32) → (BitVec 16) → (BitVec 8) → fpr16
opaque __fpe_f16_rsqrt : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_f16_scalef : (BitVec 32) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_sqrt : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_f16_sub : (BitVec 32) → (BitVec 16) → (BitVec 16) → fpr16
opaque __fpe_f16_to_f32 : (BitVec 32) → (BitVec 16) → fpr32
opaque __fpe_f16_to_f64 : (BitVec 32) → (BitVec 16) → fpr64
opaque __fpe_f16_to_int16 : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_f16_to_int16_trunc : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_f16_to_int32 : (BitVec 32) → (BitVec 16) → fpr32
opaque __fpe_f16_to_int32_trunc : (BitVec 32) → (BitVec 16) → fpr32
opaque __fpe_f16_to_int64 : (BitVec 32) → (BitVec 16) → fpr64
opaque __fpe_f16_to_int64_trunc : (BitVec 32) → (BitVec 16) → fpr64
opaque __fpe_f16_to_uint16 : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_f16_to_uint16_trunc : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_f16_to_uint32 : (BitVec 32) → (BitVec 16) → fpr32
opaque __fpe_f16_to_uint32_trunc : (BitVec 32) → (BitVec 16) → fpr32
opaque __fpe_f16_to_uint64 : (BitVec 32) → (BitVec 16) → fpr64
opaque __fpe_f16_to_uint64_trunc : (BitVec 32) → (BitVec 16) → fpr64
opaque __fpe_f32_add : (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_compare : (BitVec 32) → (BitVec 32) → (BitVec 32) → fprcmp
opaque __fpe_f32_div : (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_exp2 : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_fixupimm : (BitVec 32) → (BitVec 32) → (BitVec 32) → (BitVec 32) → (BitVec 8) → fpr32
opaque __fpe_f32_fmadd : (BitVec 32) → (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_fmsub : (BitVec 32) → (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_fnmadd : (BitVec 32) → (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_fnmsub : (BitVec 32) → (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_getexp : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_getmant : (BitVec 32) → (BitVec 32) → (BitVec 8) → fpr32
opaque __fpe_f32_max : (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_min : (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_mul : (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_rcp : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_rcp14 : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_rcp28 : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_reduce : (BitVec 32) → (BitVec 32) → (BitVec 8) → fpr32
opaque __fpe_f32_rndscale : (BitVec 32) → (BitVec 32) → (BitVec 8) → fpr32
opaque __fpe_f32_round : (BitVec 32) → (BitVec 32) → (BitVec 8) → fpr32
opaque __fpe_f32_rsqrt : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_rsqrt14 : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_rsqrt28 : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_scalef : (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_sqrt : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_sub : (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_to_f16 : (BitVec 32) → (BitVec 32) → fpr16
opaque __fpe_f32_to_f64 : (BitVec 32) → (BitVec 32) → fpr64
opaque __fpe_f32_to_int32 : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_to_int32_trunc : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_to_int64 : (BitVec 32) → (BitVec 32) → fpr64
opaque __fpe_f32_to_int64_trunc : (BitVec 32) → (BitVec 32) → fpr64
opaque __fpe_f32_to_uint32 : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_to_uint32_trunc : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_f32_to_uint64 : (BitVec 32) → (BitVec 32) → fpr64
opaque __fpe_f32_to_uint64_trunc : (BitVec 32) → (BitVec 32) → fpr64
opaque __fpe_f64_add : (BitVec 32) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_compare : (BitVec 32) → (BitVec 64) → (BitVec 64) → fprcmp
opaque __fpe_f64_div : (BitVec 32) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_exp2 : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_fixupimm : (BitVec 32) → (BitVec 64) → (BitVec 64) → (BitVec 64) → (BitVec 8) → fpr64
opaque __fpe_f64_fmadd : (BitVec 32) → (BitVec 64) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_fmsub : (BitVec 32) → (BitVec 64) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_fnmadd : (BitVec 32) → (BitVec 64) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_fnmsub : (BitVec 32) → (BitVec 64) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_getexp : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_getmant : (BitVec 32) → (BitVec 64) → (BitVec 8) → fpr64
opaque __fpe_f64_max : (BitVec 32) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_min : (BitVec 32) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_mul : (BitVec 32) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_rcp14 : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_rcp28 : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_reduce : (BitVec 32) → (BitVec 64) → (BitVec 8) → fpr64
opaque __fpe_f64_rndscale : (BitVec 32) → (BitVec 64) → (BitVec 8) → fpr64
opaque __fpe_f64_round : (BitVec 32) → (BitVec 64) → (BitVec 8) → fpr64
opaque __fpe_f64_rsqrt14 : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_rsqrt28 : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_scalef : (BitVec 32) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_sqrt : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_sub : (BitVec 32) → (BitVec 64) → (BitVec 64) → fpr64
opaque __fpe_f64_to_f16 : (BitVec 32) → (BitVec 64) → fpr16
opaque __fpe_f64_to_f32 : (BitVec 32) → (BitVec 64) → fpr32
opaque __fpe_f64_to_int32 : (BitVec 32) → (BitVec 64) → fpr32
opaque __fpe_f64_to_int32_trunc : (BitVec 32) → (BitVec 64) → fpr32
opaque __fpe_f64_to_int64 : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_to_int64_trunc : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_to_uint32 : (BitVec 32) → (BitVec 64) → fpr32
opaque __fpe_f64_to_uint32_trunc : (BitVec 32) → (BitVec 64) → fpr32
opaque __fpe_f64_to_uint64 : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_f64_to_uint64_trunc : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_int16_to_f16 : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_int32_to_f16 : (BitVec 32) → (BitVec 32) → fpr16
opaque __fpe_int32_to_f32 : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_int32_to_f64 : (BitVec 32) → (BitVec 32) → fpr64
opaque __fpe_int64_to_f16 : (BitVec 32) → (BitVec 64) → fpr16
opaque __fpe_int64_to_f32 : (BitVec 32) → (BitVec 64) → fpr32
opaque __fpe_int64_to_f64 : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_uint16_to_f16 : (BitVec 32) → (BitVec 16) → fpr16
opaque __fpe_uint32_to_f16 : (BitVec 32) → (BitVec 32) → fpr16
opaque __fpe_uint32_to_f32 : (BitVec 32) → (BitVec 32) → fpr32
opaque __fpe_uint32_to_f64 : (BitVec 32) → (BitVec 32) → fpr64
opaque __fpe_uint64_to_f16 : (BitVec 32) → (BitVec 64) → fpr16
opaque __fpe_uint64_to_f32 : (BitVec 32) → (BitVec 64) → fpr32
opaque __fpe_uint64_to_f64 : (BitVec 32) → (BitVec 64) → fpr64
opaque __fpe_vdpbf16ps_elem : (BitVec 32) → (BitVec 32) → (BitVec 32) → (BitVec 32) → fpr32
opaque __fpx_f80_2xm1 : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_add : (BitVec 16) → fp80 → fp80 → fxr80
opaque __fpx_f80_atan2 : (BitVec 16) → fp80 → fp80 → fxr80
opaque __fpx_f80_compare : (BitVec 16) → fp80 → fp80 → fxrcmp
opaque __fpx_f80_cos : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_div : (BitVec 16) → fp80 → fp80 → fxr80
opaque __fpx_f80_extract_exponent : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_extract_significand : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_from_bcd : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_from_f32 : (BitVec 16) → (BitVec 32) → fxr80
opaque __fpx_f80_from_f64 : (BitVec 16) → (BitVec 64) → fxr80
opaque __fpx_f80_from_int16 : (BitVec 16) → (BitVec 16) → fxr80
opaque __fpx_f80_from_int32 : (BitVec 16) → (BitVec 32) → fxr80
opaque __fpx_f80_from_int64 : (BitVec 16) → (BitVec 64) → fxr80
opaque __fpx_f80_ln_2 : (BitVec 16) → fxr80
opaque __fpx_f80_log10_2 : (BitVec 16) → fxr80
opaque __fpx_f80_log2_10 : (BitVec 16) → fxr80
opaque __fpx_f80_log2_e : (BitVec 16) → fxr80
opaque __fpx_f80_mul : (BitVec 16) → fp80 → fp80 → fxr80
opaque __fpx_f80_one : (BitVec 16) → fxr80
opaque __fpx_f80_pi : (BitVec 16) → fxr80
opaque __fpx_f80_prem : (BitVec 16) → fp80 → fp80 → fxr84
opaque __fpx_f80_prem1 : (BitVec 16) → fp80 → fp80 → fxr84
opaque __fpx_f80_round : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_scale : (BitVec 16) → fp80 → fp80 → fxr80
opaque __fpx_f80_sin : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_sincos : (BitVec 16) → fp80 → fxr160
opaque __fpx_f80_sqrt : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_sub : (BitVec 16) → fp80 → fp80 → fxr80
opaque __fpx_f80_tan : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_to_bcd : (BitVec 16) → fp80 → fxr80
opaque __fpx_f80_to_f32 : (BitVec 16) → fp80 → fxr32
opaque __fpx_f80_to_f64 : (BitVec 16) → fp80 → fxr64
opaque __fpx_f80_to_int16 : (BitVec 16) → fp80 → fxr16
opaque __fpx_f80_to_int16_trunc : (BitVec 16) → fp80 → fxr16
opaque __fpx_f80_to_int32 : (BitVec 16) → fp80 → fxr32
opaque __fpx_f80_to_int32_trunc : (BitVec 16) → fp80 → fxr32
opaque __fpx_f80_to_int64 : (BitVec 16) → fp80 → fxr64
opaque __fpx_f80_to_int64_trunc : (BitVec 16) → fp80 → fxr64
opaque __fpx_f80_yl2x : (BitVec 16) → fp80 → fp80 → fxr80
opaque __fpx_f80_yl2xp1 : (BitVec 16) → fp80 → fp80 → fxr80
opaque __fpx_f80_zero : (BitVec 16) → fxr80

def __tlb_lookup (x_0 : (BitVec 64)) (x_1 : (BitVec 4)) : (Option (BitVec 64)) :=
  none

def __tlb_insert (x_0 : (BitVec 64)) (x_1 : (BitVec 64)) (x_2 : (BitVec 4)) : Unit :=
  ()

def __tlb_flush (_ : Unit) : Unit :=
  ()

def __rdtsc (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def __rdrand64 (_ : Unit) : SailM ((BitVec 64) × (BitVec 1)) := do
  (pure ((← (undefined_bitvector 64)), (← (undefined_bitvector 1))))

def __rdseed64 (_ : Unit) : SailM ((BitVec 64) × (BitVec 1)) := do
  (pure ((← (undefined_bitvector 64)), (← (undefined_bitvector 1))))

def __rdmsr (x_0 : (BitVec 32)) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def __wrmsr (x_0 : (BitVec 32)) (x_1 : (BitVec 64)) : Unit :=
  ()

def __read_cr8 (_ : Unit) : SailM (BitVec 4) := do
  (undefined_bitvector 4)

def __write_cr8 (x_0 : (BitVec 4)) : Unit :=
  ()

def __syscall (x_0 : (BitVec 64)) (x_1 : (BitVec 64)) : Unit :=
  ()

def __software_interrupt (x_0 : (BitVec 8)) : Unit :=
  ()

def __check_pending_irq (_ : Unit) : SailM Int := do
  let pending ← (( do (undefined_bool ()) ) : SailM Bool )
  let vec ← (( do (undefined_bitvector 8) ) : SailM byte )
  if (pending : Bool)
  then (pure (BitVec.toNatInt vec))
  else (pure (Neg.neg 1))

def __check_pending_smi (_ : Unit) : SailM Bool := do
  (undefined_bool ())

def __wait (_ : Unit) : Unit :=
  ()

def __port_in8 (x_0 : (BitVec 16)) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def __port_in16 (x_0 : (BitVec 16)) : SailM (BitVec 16) := do
  (undefined_bitvector 16)

def __port_in32 (x_0 : (BitVec 16)) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def __port_out8 (x_0 : (BitVec 16)) (x_1 : (BitVec 8)) : Unit :=
  ()

def __port_out16 (x_0 : (BitVec 16)) (x_1 : (BitVec 16)) : Unit :=
  ()

def __port_out32 (x_0 : (BitVec 16)) (x_1 : (BitVec 32)) : Unit :=
  ()

def undefined_FPCompareResult (_ : Unit) : SailM FPCompareResult := do
  (internal_pick [FP_GT, FP_LT, FP_EQ, FP_UNORDERED])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def FPCompareResult_of_num (arg_ : Nat) : FPCompareResult :=
  match arg_ with
  | 0 => FP_GT
  | 1 => FP_LT
  | 2 => FP_EQ
  | _ => FP_UNORDERED

def num_of_FPCompareResult (arg_ : FPCompareResult) : Int :=
  match arg_ with
  | .FP_GT => 0
  | .FP_LT => 1
  | .FP_EQ => 2
  | .FP_UNORDERED => 3

def undefined_fpr16 (_ : Unit) : SailM fpr16 := do
  (pure { r := ← (undefined_bitvector 16)
          f := ← (undefined_bitvector 6) })

def undefined_fpr32 (_ : Unit) : SailM fpr32 := do
  (pure { r := ← (undefined_bitvector 32)
          f := ← (undefined_bitvector 6) })

def undefined_fpr64 (_ : Unit) : SailM fpr64 := do
  (pure { r := ← (undefined_bitvector 64)
          f := ← (undefined_bitvector 6) })

def undefined_fprcmp (_ : Unit) : SailM fprcmp := do
  (pure { r := ← (undefined_FPCompareResult ())
          f := ← (undefined_bitvector 6) })

def fpr16_take (x : fpr16) : SailM (BitVec 16) := do
  writeReg simd_fp_pending ((← readReg simd_fp_pending) ||| x.f)
  (pure x.r)

def fpr32_take (x : fpr32) : SailM (BitVec 32) := do
  writeReg simd_fp_pending ((← readReg simd_fp_pending) ||| x.f)
  (pure x.r)

def fpr64_take (x : fpr64) : SailM (BitVec 64) := do
  writeReg simd_fp_pending ((← readReg simd_fp_pending) ||| x.f)
  (pure x.r)

def fprcmp_take (x : fprcmp) : SailM FPCompareResult := do
  writeReg simd_fp_pending ((← readReg simd_fp_pending) ||| x.f)
  (pure x.r)

def __simd_fp_take_flags (_ : Unit) : SailM (BitVec 6) := do
  let f ← do readReg simd_fp_pending
  writeReg simd_fp_pending (zeros (n := 6))
  (pure f)

def __take_fp_flags (_ : Unit) : SailM (BitVec 6) := do
  (__simd_fp_take_flags ())

def __put_fp_flags (f : (BitVec 6)) : SailM Unit := do
  writeReg simd_fp_pending ((← readReg simd_fp_pending) ||| f)

def __ldmxcsr (x : (BitVec 32)) : SailM Unit := do
  writeReg MXCSR x

def __stmxcsr (_ : Unit) : SailM (BitVec 32) := do
  readReg MXCSR

/-- Type quantifiers: k_ex1349526_ : Bool, k_n : Nat, List.elem k_n [16, 32, 64] -/
def fp_approx (x : (BitVec k_n)) (r : (BitVec k_n)) (rsqrt : Bool) : SailM (BitVec k_n) := do
  let (exp_max, mag_zero) : (Bool × Bool) :=
    match (Sail.BitVec.length x) with
    | 16 =>
      (((Sail.BitVec.extractLsb x 14 10) == 0b11111#5), ((Sail.BitVec.extractLsb x 14 0) == (zeros
          (n := ((14 -i 0) +i 1)))))
    | 32 =>
      (((Sail.BitVec.extractLsb x 30 23) == 0xFF#8), ((Sail.BitVec.extractLsb x 30 0) == (zeros
          (n := ((30 -i 0) +i 1)))))
    | _ =>
      (((Sail.BitVec.extractLsb x 62 52) == 0b11111111111#11), ((Sail.BitVec.extractLsb x 62 0) == (zeros
          (n := ((62 -i 0) +i 1)))))
  let fixed :=
    (exp_max || (mag_zero || (rsqrt && ((BitVec.access x ((Sail.BitVec.length x) -i 1)) == 1#1))))
  let approximate ← (( do (undefined_bool ()) ) : SailM Bool )
  if ((fixed || (! approximate)) : Bool)
  then (pure r)
  else (undefined_bitvector (Sail.BitVec.length x))

def __f32_add (x0 : (BitVec 32)) (x1 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_add (← readReg MXCSR) x0 x1))

def __f32_sub (x0 : (BitVec 32)) (x1 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_sub (← readReg MXCSR) x0 x1))

def __f32_mul (x0 : (BitVec 32)) (x1 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_mul (← readReg MXCSR) x0 x1))

def __f32_div (x0 : (BitVec 32)) (x1 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_div (← readReg MXCSR) x0 x1))

def __f32_sqrt (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_sqrt (← readReg MXCSR) x0))

def __f32_min (x0 : (BitVec 32)) (x1 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_min (← readReg MXCSR) x0 x1))

def __f32_max (x0 : (BitVec 32)) (x1 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_max (← readReg MXCSR) x0 x1))

def __f32_rsqrt (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fp_approx x0 (← (fpr32_take (__fpe_f32_rsqrt (← readReg MXCSR) x0))) true)

def __f32_rcp (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fp_approx x0 (← (fpr32_take (__fpe_f32_rcp (← readReg MXCSR) x0))) false)

def __f64_add (x0 : (BitVec 64)) (x1 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_add (← readReg MXCSR) x0 x1))

def __f64_sub (x0 : (BitVec 64)) (x1 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_sub (← readReg MXCSR) x0 x1))

def __f64_mul (x0 : (BitVec 64)) (x1 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_mul (← readReg MXCSR) x0 x1))

def __f64_div (x0 : (BitVec 64)) (x1 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_div (← readReg MXCSR) x0 x1))

def __f64_sqrt (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_sqrt (← readReg MXCSR) x0))

def __f64_min (x0 : (BitVec 64)) (x1 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_min (← readReg MXCSR) x0 x1))

def __f64_max (x0 : (BitVec 64)) (x1 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_max (← readReg MXCSR) x0 x1))

def __f32_compare (x0 : (BitVec 32)) (x1 : (BitVec 32)) : SailM FPCompareResult := do
  (pure (__fpe_f32_compare (← readReg MXCSR) x0 x1).r)

def __f64_compare (x0 : (BitVec 64)) (x1 : (BitVec 64)) : SailM FPCompareResult := do
  (pure (__fpe_f64_compare (← readReg MXCSR) x0 x1).r)

def __f16_compare (x0 : (BitVec 16)) (x1 : (BitVec 16)) : SailM FPCompareResult := do
  (pure (__fpe_f16_compare (← readReg MXCSR) x0 x1).r)

def __int32_to_f64 (x0 : (BitVec 32)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_int32_to_f64 (← readReg MXCSR) x0))

def __int64_to_f64 (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_int64_to_f64 (← readReg MXCSR) x0))

def __int32_to_f32 (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_int32_to_f32 (← readReg MXCSR) x0))

def __int64_to_f32 (x0 : (BitVec 64)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_int64_to_f32 (← readReg MXCSR) x0))

def __f64_to_int32 (x0 : (BitVec 64)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f64_to_int32 (← readReg MXCSR) x0))

def __f64_to_int64 (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_to_int64 (← readReg MXCSR) x0))

def __f32_to_int32 (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_to_int32 (← readReg MXCSR) x0))

def __f32_to_int64 (x0 : (BitVec 32)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f32_to_int64 (← readReg MXCSR) x0))

def __f64_to_int32_trunc (x0 : (BitVec 64)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f64_to_int32_trunc (← readReg MXCSR) x0))

def __f64_to_int64_trunc (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_to_int64_trunc (← readReg MXCSR) x0))

def __f32_to_int32_trunc (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_to_int32_trunc (← readReg MXCSR) x0))

def __f32_to_int64_trunc (x0 : (BitVec 32)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f32_to_int64_trunc (← readReg MXCSR) x0))

def __uint32_to_f32 (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_uint32_to_f32 (← readReg MXCSR) x0))

def __uint64_to_f32 (x0 : (BitVec 64)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_uint64_to_f32 (← readReg MXCSR) x0))

def __uint32_to_f64 (x0 : (BitVec 32)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_uint32_to_f64 (← readReg MXCSR) x0))

def __uint64_to_f64 (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_uint64_to_f64 (← readReg MXCSR) x0))

def __f32_to_uint32 (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_to_uint32 (← readReg MXCSR) x0))

def __f32_to_uint64 (x0 : (BitVec 32)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f32_to_uint64 (← readReg MXCSR) x0))

def __f64_to_uint32 (x0 : (BitVec 64)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f64_to_uint32 (← readReg MXCSR) x0))

def __f64_to_uint64 (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_to_uint64 (← readReg MXCSR) x0))

def __f32_to_uint32_trunc (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_to_uint32_trunc (← readReg MXCSR) x0))

def __f32_to_uint64_trunc (x0 : (BitVec 32)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f32_to_uint64_trunc (← readReg MXCSR) x0))

def __f64_to_uint32_trunc (x0 : (BitVec 64)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f64_to_uint32_trunc (← readReg MXCSR) x0))

def __f64_to_uint64_trunc (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_to_uint64_trunc (← readReg MXCSR) x0))

def __f64_to_f32 (x0 : (BitVec 64)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f64_to_f32 (← readReg MXCSR) x0))

def __f32_to_f64 (x0 : (BitVec 32)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f32_to_f64 (← readReg MXCSR) x0))

def __f32_round (x0 : (BitVec 32)) (x1 : (BitVec 8)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_round (← readReg MXCSR) x0 x1))

def __f64_round (x0 : (BitVec 64)) (x1 : (BitVec 8)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_round (← readReg MXCSR) x0 x1))

def __f32_fmadd (x0 : (BitVec 32)) (x1 : (BitVec 32)) (x2 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_fmadd (← readReg MXCSR) x0 x1 x2))

def __f32_fmsub (x0 : (BitVec 32)) (x1 : (BitVec 32)) (x2 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_fmsub (← readReg MXCSR) x0 x1 x2))

def __f32_fnmadd (x0 : (BitVec 32)) (x1 : (BitVec 32)) (x2 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_fnmadd (← readReg MXCSR) x0 x1 x2))

def __f32_fnmsub (x0 : (BitVec 32)) (x1 : (BitVec 32)) (x2 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_fnmsub (← readReg MXCSR) x0 x1 x2))

def __f64_fmadd (x0 : (BitVec 64)) (x1 : (BitVec 64)) (x2 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_fmadd (← readReg MXCSR) x0 x1 x2))

def __f64_fmsub (x0 : (BitVec 64)) (x1 : (BitVec 64)) (x2 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_fmsub (← readReg MXCSR) x0 x1 x2))

def __f64_fnmadd (x0 : (BitVec 64)) (x1 : (BitVec 64)) (x2 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_fnmadd (← readReg MXCSR) x0 x1 x2))

def __f64_fnmsub (x0 : (BitVec 64)) (x1 : (BitVec 64)) (x2 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_fnmsub (← readReg MXCSR) x0 x1 x2))

def __f32_scalef (x0 : (BitVec 32)) (x1 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_scalef (← readReg MXCSR) x0 x1))

def __f64_scalef (x0 : (BitVec 64)) (x1 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_scalef (← readReg MXCSR) x0 x1))

def __f32_getexp (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_getexp (← readReg MXCSR) x0))

def __f64_getexp (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_getexp (← readReg MXCSR) x0))

def __f32_rcp14 (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fp_approx x0 (← (fpr32_take (__fpe_f32_rcp14 (← readReg MXCSR) x0))) false)

def __f64_rcp14 (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fp_approx x0 (← (fpr64_take (__fpe_f64_rcp14 (← readReg MXCSR) x0))) false)

def __f32_rsqrt14 (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fp_approx x0 (← (fpr32_take (__fpe_f32_rsqrt14 (← readReg MXCSR) x0))) true)

def __f64_rsqrt14 (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fp_approx x0 (← (fpr64_take (__fpe_f64_rsqrt14 (← readReg MXCSR) x0))) true)

def __f32_rndscale (x0 : (BitVec 32)) (x1 : (BitVec 8)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_rndscale (← readReg MXCSR) x0 x1))

def __f64_rndscale (x0 : (BitVec 64)) (x1 : (BitVec 8)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_rndscale (← readReg MXCSR) x0 x1))

def __f32_getmant (x0 : (BitVec 32)) (x1 : (BitVec 8)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_getmant (← readReg MXCSR) x0 x1))

def __f64_getmant (x0 : (BitVec 64)) (x1 : (BitVec 8)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_getmant (← readReg MXCSR) x0 x1))

def __f32_reduce (x0 : (BitVec 32)) (x1 : (BitVec 8)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_reduce (← readReg MXCSR) x0 x1))

def __f64_reduce (x0 : (BitVec 64)) (x1 : (BitVec 8)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_reduce (← readReg MXCSR) x0 x1))

def __f32_fixupimm (x0 : (BitVec 32)) (x1 : (BitVec 32)) (x2 : (BitVec 32)) (x3 : (BitVec 8)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f32_fixupimm (← readReg MXCSR) x0 x1 x2 x3))

def __f64_fixupimm (x0 : (BitVec 64)) (x1 : (BitVec 64)) (x2 : (BitVec 64)) (x3 : (BitVec 8)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f64_fixupimm (← readReg MXCSR) x0 x1 x2 x3))

def __vdpbf16ps_elem (x0 : (BitVec 32)) (x1 : (BitVec 32)) (x2 : (BitVec 32)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_vdpbf16ps_elem (← readReg MXCSR) x0 x1 x2))

def __f16_add (x0 : (BitVec 16)) (x1 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_add (← readReg MXCSR) x0 x1))

def __f16_sub (x0 : (BitVec 16)) (x1 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_sub (← readReg MXCSR) x0 x1))

def __f16_mul (x0 : (BitVec 16)) (x1 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_mul (← readReg MXCSR) x0 x1))

def __f16_div (x0 : (BitVec 16)) (x1 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_div (← readReg MXCSR) x0 x1))

def __f16_sqrt (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_sqrt (← readReg MXCSR) x0))

def __f16_min (x0 : (BitVec 16)) (x1 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_min (← readReg MXCSR) x0 x1))

def __f16_max (x0 : (BitVec 16)) (x1 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_max (← readReg MXCSR) x0 x1))

def __f16_fmadd (x0 : (BitVec 16)) (x1 : (BitVec 16)) (x2 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_fmadd (← readReg MXCSR) x0 x1 x2))

def __f16_fmsub (x0 : (BitVec 16)) (x1 : (BitVec 16)) (x2 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_fmsub (← readReg MXCSR) x0 x1 x2))

def __f16_fnmadd (x0 : (BitVec 16)) (x1 : (BitVec 16)) (x2 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_fnmadd (← readReg MXCSR) x0 x1 x2))

def __f16_fnmsub (x0 : (BitVec 16)) (x1 : (BitVec 16)) (x2 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_fnmsub (← readReg MXCSR) x0 x1 x2))

def __f16_to_f32 (x0 : (BitVec 16)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f16_to_f32 (← readReg MXCSR) x0))

def __f32_to_f16 (x0 : (BitVec 32)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f32_to_f16 (← readReg MXCSR) x0))

def __f16_to_f64 (x0 : (BitVec 16)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f16_to_f64 (← readReg MXCSR) x0))

def __f64_to_f16 (x0 : (BitVec 64)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f64_to_f16 (← readReg MXCSR) x0))

def __f16_to_int32 (x0 : (BitVec 16)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f16_to_int32 (← readReg MXCSR) x0))

def __f16_to_int64 (x0 : (BitVec 16)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f16_to_int64 (← readReg MXCSR) x0))

def __f16_to_int32_trunc (x0 : (BitVec 16)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f16_to_int32_trunc (← readReg MXCSR) x0))

def __f16_to_int64_trunc (x0 : (BitVec 16)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f16_to_int64_trunc (← readReg MXCSR) x0))

def __int32_to_f16 (x0 : (BitVec 32)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_int32_to_f16 (← readReg MXCSR) x0))

def __int64_to_f16 (x0 : (BitVec 64)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_int64_to_f16 (← readReg MXCSR) x0))

def __f16_to_uint32 (x0 : (BitVec 16)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f16_to_uint32 (← readReg MXCSR) x0))

def __f16_to_uint64 (x0 : (BitVec 16)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f16_to_uint64 (← readReg MXCSR) x0))

def __f16_to_uint32_trunc (x0 : (BitVec 16)) : SailM (BitVec 32) := do
  (fpr32_take (__fpe_f16_to_uint32_trunc (← readReg MXCSR) x0))

def __f16_to_uint64_trunc (x0 : (BitVec 16)) : SailM (BitVec 64) := do
  (fpr64_take (__fpe_f16_to_uint64_trunc (← readReg MXCSR) x0))

def __uint32_to_f16 (x0 : (BitVec 32)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_uint32_to_f16 (← readReg MXCSR) x0))

def __uint64_to_f16 (x0 : (BitVec 64)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_uint64_to_f16 (← readReg MXCSR) x0))

def __f16_to_int16 (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_to_int16 (← readReg MXCSR) x0))

def __f16_to_int16_trunc (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_to_int16_trunc (← readReg MXCSR) x0))

def __int16_to_f16 (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_int16_to_f16 (← readReg MXCSR) x0))

def __f16_to_uint16 (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_to_uint16 (← readReg MXCSR) x0))

def __f16_to_uint16_trunc (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_to_uint16_trunc (← readReg MXCSR) x0))

def __uint16_to_f16 (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_uint16_to_f16 (← readReg MXCSR) x0))

def __f16_scalef (x0 : (BitVec 16)) (x1 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_scalef (← readReg MXCSR) x0 x1))

def __f16_getexp (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_getexp (← readReg MXCSR) x0))

def __f16_rcp (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fp_approx x0 (← (fpr16_take (__fpe_f16_rcp (← readReg MXCSR) x0))) false)

def __f16_rsqrt (x0 : (BitVec 16)) : SailM (BitVec 16) := do
  (fp_approx x0 (← (fpr16_take (__fpe_f16_rsqrt (← readReg MXCSR) x0))) true)

def __f16_rndscale (x0 : (BitVec 16)) (x1 : (BitVec 8)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_rndscale (← readReg MXCSR) x0 x1))

def __f16_getmant (x0 : (BitVec 16)) (x1 : (BitVec 8)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_getmant (← readReg MXCSR) x0 x1))

def __f16_reduce (x0 : (BitVec 16)) (x1 : (BitVec 8)) : SailM (BitVec 16) := do
  (fpr16_take (__fpe_f16_reduce (← readReg MXCSR) x0 x1))

def __f32_rcp28 (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fp_approx x0 (← (fpr32_take (__fpe_f32_rcp28 (← readReg MXCSR) x0))) false)

def __f64_rcp28 (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fp_approx x0 (← (fpr64_take (__fpe_f64_rcp28 (← readReg MXCSR) x0))) false)

def __f32_rsqrt28 (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fp_approx x0 (← (fpr32_take (__fpe_f32_rsqrt28 (← readReg MXCSR) x0))) true)

def __f64_rsqrt28 (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fp_approx x0 (← (fpr64_take (__fpe_f64_rsqrt28 (← readReg MXCSR) x0))) true)

def __f32_exp2 (x0 : (BitVec 32)) : SailM (BitVec 32) := do
  (fp_approx x0 (← (fpr32_take (__fpe_f32_exp2 (← readReg MXCSR) x0))) false)

def __f64_exp2 (x0 : (BitVec 64)) : SailM (BitVec 64) := do
  (fp_approx x0 (← (fpr64_take (__fpe_f64_exp2 (← readReg MXCSR) x0))) false)

def undefined_fxr16 (_ : Unit) : SailM fxr16 := do
  (pure { r := ← (undefined_bitvector 16)
          f := ← (undefined_bitvector 7) })

def undefined_fxr32 (_ : Unit) : SailM fxr32 := do
  (pure { r := ← (undefined_bitvector 32)
          f := ← (undefined_bitvector 7) })

def undefined_fxr64 (_ : Unit) : SailM fxr64 := do
  (pure { r := ← (undefined_bitvector 64)
          f := ← (undefined_bitvector 7) })

def undefined_fxr80 (_ : Unit) : SailM fxr80 := do
  (pure { r := ← (undefined_bitvector 80)
          f := ← (undefined_bitvector 7) })

def undefined_fxr84 (_ : Unit) : SailM fxr84 := do
  (pure { r := ← (undefined_bitvector 84)
          f := ← (undefined_bitvector 7) })

def undefined_fxr160 (_ : Unit) : SailM fxr160 := do
  (pure { r := ← (undefined_bitvector 160)
          f := ← (undefined_bitvector 7) })

def undefined_fxrcmp (_ : Unit) : SailM fxrcmp := do
  (pure { r := ← (undefined_FPCompareResult ())
          f := ← (undefined_bitvector 7) })

def x87_fp80 (x : fxr80) : SailM (BitVec 80) := do
  writeReg x87_fp_pending ((← readReg x87_fp_pending) ||| x.f)
  (pure x.r)

def __f80_sqrt (a : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_sqrt (← readReg x87_cw) a))

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64, 80] -/
def fp_sqrt (x : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (__f16_sqrt x)
  | 32 => (__f32_sqrt x)
  | 64 => (__f64_sqrt x)
  | _ => (__f80_sqrt x)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_getexp (x : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (__f16_getexp x)
  | 32 => (__f32_getexp x)
  | _ => (__f64_getexp x)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_rcp (x : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 64 => (unreachable ())
  | 16 => (__f16_rcp x)
  | _ => (__f32_rcp x)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_rsqrt (x : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 64 => (unreachable ())
  | 16 => (__f16_rsqrt x)
  | _ => (__f32_rsqrt x)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_rcp14 (x : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (unreachable ())
  | 32 => (__f32_rcp14 x)
  | _ => (__f64_rcp14 x)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_rsqrt14 (x : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (unreachable ())
  | 32 => (__f32_rsqrt14 x)
  | _ => (__f64_rsqrt14 x)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_rcp28 (x : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (unreachable ())
  | 32 => (__f32_rcp28 x)
  | _ => (__f64_rcp28 x)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_rsqrt28 (x : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (unreachable ())
  | 32 => (__f32_rsqrt28 x)
  | _ => (__f64_rsqrt28 x)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_exp2 (x : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (unreachable ())
  | 32 => (__f32_exp2 x)
  | _ => (__f64_exp2 x)

def __f80_add (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_add (← readReg x87_cw) a b))

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64, 80] -/
def fp_add (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length b) with
  | 8 => (unreachable ())
  | 16 => (__f16_add a b)
  | 32 => (__f32_add a b)
  | 64 => (__f64_add a b)
  | _ => (__f80_add a b)

def __f80_sub (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_sub (← readReg x87_cw) a b))

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64, 80] -/
def fp_sub (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length b) with
  | 8 => (unreachable ())
  | 16 => (__f16_sub a b)
  | 32 => (__f32_sub a b)
  | 64 => (__f64_sub a b)
  | _ => (__f80_sub a b)

def __f80_mul (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_mul (← readReg x87_cw) a b))

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64, 80] -/
def fp_mul (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length b) with
  | 8 => (unreachable ())
  | 16 => (__f16_mul a b)
  | 32 => (__f32_mul a b)
  | 64 => (__f64_mul a b)
  | _ => (__f80_mul a b)

def __f80_div (a : (BitVec 80)) (b : (BitVec 80)) : SailM (BitVec 80) := do
  (x87_fp80 (__fpx_f80_div (← readReg x87_cw) a b))

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64, 80] -/
def fp_div (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length b) with
  | 8 => (unreachable ())
  | 16 => (__f16_div a b)
  | 32 => (__f32_div a b)
  | 64 => (__f64_div a b)
  | _ => (__f80_div a b)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_min (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length b) with
  | 8 => (unreachable ())
  | 16 => (__f16_min a b)
  | 32 => (__f32_min a b)
  | _ => (__f64_min a b)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_max (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length b) with
  | 8 => (unreachable ())
  | 16 => (__f16_max a b)
  | 32 => (__f32_max a b)
  | _ => (__f64_max a b)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_scalef (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length b) with
  | 8 => (unreachable ())
  | 16 => (__f16_scalef a b)
  | 32 => (__f32_scalef a b)
  | _ => (__f64_scalef a b)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_round (x : (BitVec k_n)) (imm : (BitVec 8)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (unreachable ())
  | 32 => (__f32_round x imm)
  | _ => (__f64_round x imm)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_rndscale (x : (BitVec k_n)) (imm : (BitVec 8)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (__f16_rndscale x imm)
  | 32 => (__f32_rndscale x imm)
  | _ => (__f64_rndscale x imm)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_getmant (x : (BitVec k_n)) (imm : (BitVec 8)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (__f16_getmant x imm)
  | 32 => (__f32_getmant x imm)
  | _ => (__f64_getmant x imm)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_reduce (x : (BitVec k_n)) (imm : (BitVec 8)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length x) with
  | 8 => (unreachable ())
  | 16 => (__f16_reduce x imm)
  | 32 => (__f32_reduce x imm)
  | _ => (__f64_reduce x imm)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_fmadd (a : (BitVec k_n)) (b : (BitVec k_n)) (c : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length c) with
  | 8 => (unreachable ())
  | 16 => (__f16_fmadd a b c)
  | 32 => (__f32_fmadd a b c)
  | _ => (__f64_fmadd a b c)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_fmsub (a : (BitVec k_n)) (b : (BitVec k_n)) (c : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length c) with
  | 8 => (unreachable ())
  | 16 => (__f16_fmsub a b c)
  | 32 => (__f32_fmsub a b c)
  | _ => (__f64_fmsub a b c)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_fnmadd (a : (BitVec k_n)) (b : (BitVec k_n)) (c : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length c) with
  | 8 => (unreachable ())
  | 16 => (__f16_fnmadd a b c)
  | 32 => (__f32_fnmadd a b c)
  | _ => (__f64_fnmadd a b c)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_fnmsub (a : (BitVec k_n)) (b : (BitVec k_n)) (c : (BitVec k_n)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length c) with
  | 8 => (unreachable ())
  | 16 => (__f16_fnmsub a b c)
  | 32 => (__f32_fnmsub a b c)
  | _ => (__f64_fnmsub a b c)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def fp_fixupimm (a : (BitVec k_n)) (b : (BitVec k_n)) (c : (BitVec k_n)) (imm : (BitVec 8)) : SailM (BitVec k_n) := do
  match (Sail.BitVec.length c) with
  | 8 => (unreachable ())
  | 16 => (unreachable ())
  | 32 => (__f32_fixupimm a b c imm)
  | _ => (__f64_fixupimm a b c imm)

def __f80_compare (a : (BitVec 80)) (b : (BitVec 80)) : SailM FPCompareResult := do
  let x ← do (pure (__fpx_f80_compare (← readReg x87_cw) a b))
  writeReg x87_fp_pending ((← readReg x87_fp_pending) ||| x.f)
  (pure x.r)

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64, 80] -/
def fp_compare (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM FPCompareResult := do
  match (Sail.BitVec.length b) with
  | 8 => (unreachable ())
  | 16 => (__f16_compare a b)
  | 32 => (__f32_compare a b)
  | 64 => (__f64_compare a b)
  | _ => (__f80_compare a b)

