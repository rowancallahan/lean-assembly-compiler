import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.Regs
import X86S.Exceptions
import X86S.Operands
import X86S.InsnSimd
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.InsnFma
import X86S.InsnVex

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

/-- Type quantifiers: k_ex1350409_ : Bool -/
def vex_exec_fmaddsub_packed (is_addsub : Bool) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let vl := (vex_vl pfx)
  let eb := (vex_elem pfx)
  let d ← do (read_simd (vl := vl) dst)
  let v ← do (read_simd (vl := vl) pfx.vex_vvvv)
  let r ← do (decode_vex_src (vl := vl) src)
  match order with
  | .FMA_132 =>
    (write_vex_fp (vl := vl) dst
      (← do
        if (is_addsub : Bool)
        then (avx_fmaddsub eb d r v)
        else (avx_fmsubadd eb d r v)))
  | .FMA_213 =>
    (write_vex_fp (vl := vl) dst
      (← do
        if (is_addsub : Bool)
        then (avx_fmaddsub eb v d r)
        else (avx_fmsubadd eb v d r)))
  | .FMA_231 =>
    (write_vex_fp (vl := vl) dst
      (← do
        if (is_addsub : Bool)
        then (avx_fmaddsub eb v r d)
        else (avx_fmsubadd eb v r d)))

def vex_exec_fma_packed (op : PackedTernaryOp) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let vl := (vex_vl pfx)
  let eb := (vex_elem pfx)
  let d ← do (read_simd (vl := vl) dst)
  let v ← do (read_simd (vl := vl) pfx.vex_vvvv)
  let r ← do (decode_vex_src (vl := vl) src)
  match order with
  | .FMA_132 => (write_vex_fp (vl := vl) dst (← (packed_ternop op eb d r v)))
  | .FMA_213 => (write_vex_fp (vl := vl) dst (← (packed_ternop op eb v d r)))
  | .FMA_231 => (write_vex_fp (vl := vl) dst (← (packed_ternop op eb v r d)))

def vex_exec_fma_scalar (op : PackedTernaryOp) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let src2 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
  let src3 ← (( do
    (pure (zero_extend (m := 128) (← (decode_scalar_src (eb := (vex_elem pfx)) src)))) ) : SailM
    xmmword )
  (exec_vfma_scalar op order pfx.vex_w dst src2 src3)

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_vex_0f38_fma (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  let _ ← do (__take_fp_flags ())
  match op with
  | 150 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fmaddsub_packed true FMA_132 pfx))
  | 151 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fmaddsub_packed false FMA_132 pfx))
  | 152 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FMAdd FMA_132 pfx))
  | 153 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FMAdd FMA_132 pfx))
  | 154 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FMSub FMA_132 pfx))
  | 155 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FMSub FMA_132 pfx))
  | 156 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FNMAdd FMA_132 pfx))
  | 157 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FNMAdd FMA_132 pfx))
  | 158 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FNMSub FMA_132 pfx))
  | 159 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FNMSub FMA_132 pfx))
  | 166 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fmaddsub_packed true FMA_213 pfx))
  | 167 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fmaddsub_packed false FMA_213 pfx))
  | 168 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FMAdd FMA_213 pfx))
  | 169 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FMAdd FMA_213 pfx))
  | 170 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FMSub FMA_213 pfx))
  | 171 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FMSub FMA_213 pfx))
  | 172 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FNMAdd FMA_213 pfx))
  | 173 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FNMAdd FMA_213 pfx))
  | 174 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FNMSub FMA_213 pfx))
  | 175 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FNMSub FMA_213 pfx))
  | 182 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fmaddsub_packed true FMA_231 pfx))
  | 183 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fmaddsub_packed false FMA_231 pfx))
  | 184 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FMAdd FMA_231 pfx))
  | 185 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FMAdd FMA_231 pfx))
  | 186 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FMSub FMA_231 pfx))
  | 187 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FMSub FMA_231 pfx))
  | 188 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FNMAdd FMA_231 pfx))
  | 189 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FNMAdd FMA_231 pfx))
  | 190 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_packed PT_FNMSub FMA_231 pfx))
  | 191 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_fma_scalar PT_FNMSub FMA_231 pfx))
  | _ => (raise_UD ())

