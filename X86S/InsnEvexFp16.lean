import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.Regs
import X86S.Exceptions
import X86S.Operands
import X86S.InsnSimd
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.InsnSseFp
import X86S.InsnVex
import X86S.InsnEvex
import X86S.InsnEvexFma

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

/-- Type quantifiers: vl : Nat, eb : Nat, List.elem vl [32, 64, 128, 256, 512] ∧
  List.elem eb [16, 32, 64] ∧ eb ≤ vl -/
def evex_fp16_cvt_src {vl : _} (src : XRM) (pfx : Prefixes) (eb : Nat) : SailM (BitVec vl) := do
  let a ← do (evex_masked_src (vl := vl) src pfx eb)
  (pure (apply_writemask (← (evex_wmask pfx (Int.tdiv vl eb))) a (zeros (n := vl))))

/-- Type quantifiers: dst : Nat, 0 ≤ dst ∧ dst ≤ 31 -/
def evex_fp16_binop (op : PackedBinOp) (dst : Nat) (src : XRM) (mp : MandatoryPrefix) (pfx : Prefixes) : SailM Unit := do
  let sae_only := ((op == PB_FMin) || (op == PB_FMax))
  let (eff_ll, saved) ← do
    if (sae_only : Bool)
    then (pure ((evex_sae_ll pfx src), (← (evex_begin_sae pfx src))))
    else (evex_begin_rc_xrm pfx src)
  match mp with
  | .MP_NONE =>
    (do
      let vl ← do (ll_to_vl eff_ll)
      let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
      let b ← do (evex_masked_src (vl := vl) src pfx 16)
      (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl 16)))
        (← (evex_packed_binop op 16 a b pfx))))
  | .MP_F3 =>
    (do
      let a ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
      let lo ← (( do
        (packed_elem_op op (Sail.BitVec.extractLsb a 15 0)
          (← (evex_scalar_src (eb := 16) src pfx))) ) : SailM word )
      (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb a 127 16) +++ lo) pfx 16))
  | _ => (raise_UD ())

/-- Type quantifiers: n : Nat, List.elem n [4, 8, 16] -/
def avx_cvtph2dq (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 32)) := do
  let r : (BitVec (n * 32)) := (zeros (n := (n *i 32)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 32)
      (pure (Sail.BitVec.updateSubrange r (lo +i 31) lo (← (__f16_to_int32 (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [4, 8, 16] -/
def avx_cvttph2dq (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 32)) := do
  let r : (BitVec (n * 32)) := (zeros (n := (n *i 32)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 32)
      (pure (Sail.BitVec.updateSubrange r (lo +i 31) lo
          (← (__f16_to_int32_trunc (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [4, 8, 16] -/
def avx_cvtph2udq (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 32)) := do
  let r : (BitVec (n * 32)) := (zeros (n := (n *i 32)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 32)
      (pure (Sail.BitVec.updateSubrange r (lo +i 31) lo (← (__f16_to_uint32 (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [4, 8, 16] -/
def avx_cvttph2udq (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 32)) := do
  let r : (BitVec (n * 32)) := (zeros (n := (n *i 32)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 32)
      (pure (Sail.BitVec.updateSubrange r (lo +i 31) lo
          (← (__f16_to_uint32_trunc (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def avx_cvtph2qq (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 64)) := do
  let r : (BitVec (n * 64)) := (zeros (n := (n *i 64)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 64)
      (pure (Sail.BitVec.updateSubrange r (lo +i 63) lo (← (__f16_to_int64 (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def avx_cvttph2qq (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 64)) := do
  let r : (BitVec (n * 64)) := (zeros (n := (n *i 64)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 64)
      (pure (Sail.BitVec.updateSubrange r (lo +i 63) lo
          (← (__f16_to_int64_trunc (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def avx_cvtph2uqq (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 64)) := do
  let r : (BitVec (n * 64)) := (zeros (n := (n *i 64)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 64)
      (pure (Sail.BitVec.updateSubrange r (lo +i 63) lo (← (__f16_to_uint64 (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def avx_cvttph2uqq (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 64)) := do
  let r : (BitVec (n * 64)) := (zeros (n := (n *i 64)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 64)
      (pure (Sail.BitVec.updateSubrange r (lo +i 63) lo
          (← (__f16_to_uint64_trunc (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def avx_cvtph2pd (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 64)) := do
  let r : (BitVec (n * 64)) := (zeros (n := (n *i 64)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 64)
      (pure (Sail.BitVec.updateSubrange r (lo +i 63) lo (← (__f16_to_f64 (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [4, 8, 16] -/
def avx_cvtdq2ph (n : Nat) (src : (BitVec (n * 32))) : SailM (BitVec (n * 16)) := do
  let r : (BitVec (n * 16)) := (zeros (n := (n *i 16)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 16)
      (pure (Sail.BitVec.updateSubrange r (lo +i 15) lo (← (__int32_to_f16 (velem_nat 32 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [4, 8, 16] -/
def avx_cvtudq2ph (n : Nat) (src : (BitVec (n * 32))) : SailM (BitVec (n * 16)) := do
  let r : (BitVec (n * 16)) := (zeros (n := (n *i 16)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 16)
      (pure (Sail.BitVec.updateSubrange r (lo +i 15) lo (← (__uint32_to_f16 (velem_nat 32 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def avx_cvtqq2ph (n : Nat) (src : (BitVec (n * 64))) : SailM (BitVec (n * 16)) := do
  let r : (BitVec (n * 16)) := (zeros (n := (n *i 16)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 16)
      (pure (Sail.BitVec.updateSubrange r (lo +i 15) lo (← (__int64_to_f16 (velem_nat 64 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def avx_cvtuqq2ph (n : Nat) (src : (BitVec (n * 64))) : SailM (BitVec (n * 16)) := do
  let r : (BitVec (n * 16)) := (zeros (n := (n *i 16)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 16)
      (pure (Sail.BitVec.updateSubrange r (lo +i 15) lo (← (__uint64_to_f16 (velem_nat 64 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [4, 8, 16] -/
def avx_cvtph2ps (n : Nat) (src : (BitVec (n * 16))) : SailM (BitVec (n * 32)) := do
  let r : (BitVec (n * 32)) := (zeros (n := (n *i 32)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 32)
      (pure (Sail.BitVec.updateSubrange r (lo +i 31) lo (← (__f16_to_f32 (velem_nat 16 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [4, 8, 16] -/
def avx_cvtps2ph (n : Nat) (src : (BitVec (n * 32))) : SailM (BitVec (n * 16)) := do
  let r : (BitVec (n * 16)) := (zeros (n := (n *i 16)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 16)
      (pure (Sail.BitVec.updateSubrange r (lo +i 15) lo (← (__f32_to_f16 (velem_nat 32 src i)))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def avx_cvtpd2ph (n : Nat) (src : (BitVec (n * 64))) : SailM (BitVec (n * 16)) := do
  let r : (BitVec (n * 16)) := (zeros (n := (n *i 16)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 16)
      (pure (Sail.BitVec.updateSubrange r (lo +i 15) lo (← (__f64_to_f16 (velem_nat 64 src i)))))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [16, 32, 64] -/
def packed_fpclass (eb : Nat) (src : (BitVec k_vl)) (imm : (BitVec 8)) : SailM (BitVec 64) := do
  let daz ← do (pure (BitVec.access (← (__stmxcsr ())) 6))
  let r : qword := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars := (BitVec.update r i (fpclass_elem_daz (velem_nat eb src i) imm daz))
  (pure loop_vars)

def fp16_complex_begin (_ : Unit) : SailM (BitVec 32) := do
  let control ← do (__stmxcsr ())
  (__ldmxcsr (control ||| 0x00001F80#32))
  (pure control)

def fp16_complex_end (saved : (Option (BitVec 32))) (control : (BitVec 32)) (active : (BitVec 1)) : SailM Unit := do
  let flags ← do (evex_lane_flags active)
  match saved with
  | .some mxcsr => (__ldmxcsr mxcsr)
  | none => (__ldmxcsr (control ||| (zero_extend (m := 32) flags)))

/-- Type quantifiers: k_ex1350558_ : Bool -/
def cfmaddcph_pair (s1_re : (BitVec 16)) (s1_im : (BitVec 16)) (s2_re : (BitVec 16)) (s2_im : (BitVec 16)) (a_re : (BitVec 16)) (a_im : (BitVec 16)) (conj : Bool) : SailM ((BitVec 16) × (BitVec 16)) := do
  let tmp_re ← (( do (fp_fmadd s1_re s2_re a_re) ) : SailM word )
  let tmp_im ← (( do (fp_fmadd s1_im s2_re a_im) ) : SailM word )
  if (conj : Bool)
  then (pure ((← (fp_fmadd s1_im s2_im tmp_re)), (← (fp_fnmadd s1_re s2_im tmp_im))))
  else (pure ((← (fp_fnmadd s1_im s2_im tmp_re)), (← (fp_fmadd s1_re s2_im tmp_im))))

/-- Type quantifiers: k_ex1350559_ : Bool, k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def cfmaddcph (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (acc : (BitVec k_vl)) (conj : Bool) (active : (BitVec 64)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let flags : (BitVec 6) := (zeros (n := 6))
  let (flags, r) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) 32) -i 1)
    let mut loop_vars := (flags, r)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (flags, r) := loop_vars
      loop_vars ← do
        let lo := (i *i 32)
        let (re, im) ← do
          (cfmaddcph_pair (velem_nat 16 src1 (i *i 2)) (velem_nat 16 src1 ((i *i 2) +i 1))
            (velem_nat 16 src2 (i *i 2)) (velem_nat 16 src2 ((i *i 2) +i 1))
            (velem_nat 16 acc (i *i 2)) (velem_nat 16 acc ((i *i 2) +i 1)) conj)
        let r : (BitVec k_vl) := (Sail.BitVec.updateSubrange r (lo +i 15) lo re)
        let r : (BitVec k_vl) := (Sail.BitVec.updateSubrange r (lo +i 31) (lo +i 16) im)
        let flags ← (pure (flags ||| (← (evex_lane_flags (BitVec.access active i)))))
        (pure (flags, r))
    (pure loop_vars) ) : SailM ((BitVec 6) × (BitVec k_vl)) )
  (__put_fp_flags flags)
  (pure r)

/-- Type quantifiers: k_ex1350560_ : Bool -/
def cfmulcph_pair (s1_re : (BitVec 16)) (s1_im : (BitVec 16)) (s2_re : (BitVec 16)) (s2_im : (BitVec 16)) (conj : Bool) : SailM ((BitVec 16) × (BitVec 16)) := do
  let tmp_re ← (( do (fp_mul s1_re s2_re) ) : SailM word )
  let tmp_im ← (( do (fp_mul s1_im s2_re) ) : SailM word )
  if (conj : Bool)
  then (pure ((← (fp_fmadd s1_im s2_im tmp_re)), (← (fp_fnmadd s1_re s2_im tmp_im))))
  else (pure ((← (fp_fnmadd s1_im s2_im tmp_re)), (← (fp_fmadd s1_re s2_im tmp_im))))

/-- Type quantifiers: k_ex1350561_ : Bool, k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def cfmulcph (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (conj : Bool) (active : (BitVec 64)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let flags : (BitVec 6) := (zeros (n := 6))
  let (flags, r) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) 32) -i 1)
    let mut loop_vars := (flags, r)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (flags, r) := loop_vars
      loop_vars ← do
        let lo := (i *i 32)
        let (re, im) ← do
          (cfmulcph_pair (velem_nat 16 src1 (i *i 2)) (velem_nat 16 src1 ((i *i 2) +i 1))
            (velem_nat 16 src2 (i *i 2)) (velem_nat 16 src2 ((i *i 2) +i 1)) conj)
        let r : (BitVec k_vl) := (Sail.BitVec.updateSubrange r (lo +i 15) lo re)
        let r : (BitVec k_vl) := (Sail.BitVec.updateSubrange r (lo +i 31) (lo +i 16) im)
        let flags ← (pure (flags ||| (← (evex_lane_flags (BitVec.access active i)))))
        (pure (flags, r))
    (pure loop_vars) ) : SailM ((BitVec 6) × (BitVec k_vl)) )
  (__put_fp_flags flags)
  (pure r)

def evex_full_disp_n_fp16 (pfx : Prefixes) : SailM Nat := do
  if (pfx.evex_b : Bool)
  then (pure 2)
  else
    (do
      match pfx.evex_ll with
      | 0 => (pure 16)
      | 1 => (pure 32)
      | 2 => (pure 64)
      | _ => (raise_UD ()))

def evex_fp16_disp_n (mp : MandatoryPrefix) (pfx : Prefixes) : SailM Nat := do
  match mp with
  | .MP_F3 => (pure 2)
  | _ => (evex_full_disp_n_fp16 pfx)

def dispatch_evex_map5 (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  let op : Nat := (BitVec.toNatInt opcode)
  match op with
  | 81 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_fp16_disp_n mp pfx)))
      let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
      match mp with
      | .MP_NONE =>
        (do
          let vl ← do (ll_to_vl eff_ll)
          (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl 16)))
            (← (evex_packed_unop PU_FSqrt 16 (← (evex_masked_src (vl := vl) src pfx 16)) pfx))))
      | .MP_F3 =>
        (do
          let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
          let r ← (( do (fp_sqrt (← (evex_scalar_src (eb := 16) src pfx))) ) : SailM word )
          (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 16) +++ r) pfx 16))
      | _ => (raise_UD ()))
  | 88 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_fp16_disp_n mp pfx)))
      (evex_fp16_binop PB_FAdd dst src mp pfx))
  | 89 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_fp16_disp_n mp pfx)))
      (evex_fp16_binop PB_FMul dst src mp pfx))
  | 92 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_fp16_disp_n mp pfx)))
      (evex_fp16_binop PB_FSub dst src mp pfx))
  | 93 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_fp16_disp_n mp pfx)))
      (evex_fp16_binop PB_FMin dst src mp pfx))
  | 94 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_fp16_disp_n mp pfx)))
      (evex_fp16_binop PB_FDiv dst src mp pfx))
  | 95 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_fp16_disp_n mp pfx)))
      (evex_fp16_binop PB_FMax dst src mp pfx))
  | 90 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          let disp_n ← (( do
            if (pfx.evex_b : Bool)
            then (pure 2)
            else
              (do
                match pfx.evex_ll with
                | 0 => (pure 4)
                | 1 => (pure 8)
                | 2 => (pure 16)
                | _ => (raise_UD ())) ) : SailM Nat )
          let src ← do (modrm_xrm_evex modrm pfx disp_n)
          let saved ← do (evex_begin_sae pfx src)
          let n ← do (pure (Int.tdiv (← (ll_to_vl (evex_sae_ll pfx src))) 64))
          let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
          (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtph2pd n a))))
      | .MP_F3 =>
        (do
          let src ← do (modrm_xrm_evex modrm pfx 2)
          let saved ← do (evex_begin_sae pfx src)
          let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
          let r ← (( do (__f16_to_f64 (← (evex_scalar_src (eb := 16) src pfx))) ) : SailM qword
            )
          (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 64) +++ r) pfx 64))
      | .MP_66 =>
        (do
          let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
          let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
          let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 64))
          let a ← do (evex_fp16_cvt_src (vl := (n *i 64)) src pfx 64)
          (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtpd2ph n a))))
      | .MP_F2 =>
        (do
          let src ← do (modrm_xrm_evex modrm pfx 8)
          let (_, saved) ← do (evex_begin_rc_xrm pfx src)
          let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
          let r ← (( do (__f64_to_f16 (← (evex_scalar_src (eb := 64) src pfx))) ) : SailM word )
          (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 16) +++ r) pfx 16)))
  | 91 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
          let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
          if (pfx.vex_w : Bool)
          then
            (do
              let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 64))
              let a ← do (evex_fp16_cvt_src (vl := (n *i 64)) src pfx 64)
              (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtqq2ph n a))))
          else
            (do
              let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 32))
              let a ← do (evex_fp16_cvt_src (vl := (n *i 32)) src pfx 32)
              (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtdq2ph n a)))))
      | .MP_66 =>
        (do
          let disp_n ← (( do
            if (pfx.evex_b : Bool)
            then (pure 2)
            else
              (do
                match pfx.evex_ll with
                | 0 => (pure 8)
                | 1 => (pure 16)
                | 2 => (pure 32)
                | _ => (raise_UD ())) ) : SailM Nat )
          let src ← do (modrm_xrm_evex modrm pfx disp_n)
          let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
          let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 32))
          let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
          (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtph2dq n a))))
      | .MP_F3 =>
        (do
          let disp_n ← (( do
            if (pfx.evex_b : Bool)
            then (pure 2)
            else
              (do
                match pfx.evex_ll with
                | 0 => (pure 8)
                | 1 => (pure 16)
                | 2 => (pure 32)
                | _ => (raise_UD ())) ) : SailM Nat )
          let src ← do (modrm_xrm_evex modrm pfx disp_n)
          let saved ← do (evex_begin_sae pfx src)
          let n ← do (pure (Int.tdiv (← (ll_to_vl (evex_sae_ll pfx src))) 32))
          let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
          (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvttph2dq n a))))
      | _ => (raise_UD ()))
  | 16 =>
    (do
      if ((bne mp MP_F3) : Bool)
      then (raise_UD ())
      else (pure ())
      let (dst, src) ← do (fetch_modrm_evex pfx 2)
      (evex_mov_scalar dst src pfx 16))
  | 17 =>
    (do
      if ((bne mp MP_F3) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let src := (evex_reg_idx modrm pfx)
      let dest ← do (modrm_xrm_evex modrm pfx 2)
      match dest with
      | .XRM_mem m =>
        (do
          if (((BitVec.access (← (evex_kmask64 pfx)) 0) == 1#1) : Bool)
          then
            (write_memref_val (os := ((15 -i 0) +i 1)) m
              (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 15 0))
          else (pure ()))
      | .XRM_reg xi =>
        (do
          let dst_reg := xi
          let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
          let src2 ← (( do (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 15 0))
            ) : SailM word )
          (evex_write_scalar dst_reg ((Sail.BitVec.extractLsb src1 127 16) +++ src2) pfx 16)))
  | 42 =>
    (do
      if ((bne mp MP_F3) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do
        (modrm_rm_evex modrm pfx
          (← do
            if (((← (vex_gpr_size pfx)) == 64) : Bool)
            then (pure 8)
            else (pure 4)))
      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
      let is_reg : Bool :=
        match src with
        | .RM_reg _ => true
        | .RM_mem _ => false
      let (_, saved) ← do (evex_begin_rc pfx is_reg)
      if (((← (vex_gpr_size pfx)) == 64) : Bool)
      then
        (do
          let x ← (( do (read_rm_val (os := 64) src) ) : SailM qword )
          let r ← (( do (__int64_to_f16 x) ) : SailM word )
          (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 16) +++ r) pfx 16))
      else
        (do
          let x ← (( do (read_rm_val (os := 32) src) ) : SailM dword )
          let r ← (( do (__int32_to_f16 x) ) : SailM word )
          (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 16) +++ r) pfx 16)))
  | 44 =>
    (do
      if ((bne mp MP_F3) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst_gpr := (modrm_reg modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx 2)
      let saved ← do (evex_begin_sae pfx src)
      let x ← (( do (decode_scalar_src (eb := 16) src) ) : SailM word )
      if (((← (vex_gpr_size pfx)) == 64) : Bool)
      then
        (write_gpr_ref (os := 64) dst_gpr
          (← (evex_fp_result saved (← (__f16_to_int64_trunc x)))))
      else
        (write_gpr_ref (os := 32) dst_gpr
          (← (evex_fp_result saved (← (__f16_to_int32_trunc x))))))
  | 45 =>
    (do
      if ((bne mp MP_F3) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst_gpr := (modrm_reg modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx 2)
      let (_, saved) ← do (evex_begin_rc_xrm pfx src)
      let x ← (( do (decode_scalar_src (eb := 16) src) ) : SailM word )
      if (((← (vex_gpr_size pfx)) == 64) : Bool)
      then (write_gpr_ref (os := 64) dst_gpr (← (evex_fp_result saved (← (__f16_to_int64 x)))))
      else (write_gpr_ref (os := 32) dst_gpr (← (evex_fp_result saved (← (__f16_to_int32 x))))))
  | op =>
    (do
      if (((op == 46) || (op == 47)) : Bool)
      then
        (do
          if ((bne mp MP_NONE) : Bool)
          then (raise_UD ())
          else (pure ())
          let modrm ← do (fetch 1)
          let src_reg := (evex_reg_idx modrm pfx)
          let src ← do (modrm_xrm_evex modrm pfx 2)
          (simd_comi 16 src_reg src (op == 47) pfx.evex_b))
      else
        (do
          match op with
          | 110 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_rm_evex modrm pfx 2)
              let src ← (( do
                match src with
                | .RM_reg r =>
                  (pure (Sail.BitVec.extractLsb (← (read_gpr_ref (os := 64) r)) 15 0))
                | .RM_mem m => (read_memref_val (os := 16) m) ) : SailM word )
              (write_simd (vl := 128) dst (zero_extend (m := 128) src)))
          | 120 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              match mp with
              | .MP_NONE =>
                (do
                  let disp_n ← (( do
                    if (pfx.evex_b : Bool)
                    then (pure 2)
                    else
                      (do
                        match pfx.evex_ll with
                        | 0 => (pure 8)
                        | 1 => (pure 16)
                        | 2 => (pure 32)
                        | _ => (raise_UD ())) ) : SailM Nat )
                  let src ← do (modrm_xrm_evex modrm pfx disp_n)
                  let saved ← do (evex_begin_sae pfx src)
                  let n ← do (pure (Int.tdiv (← (ll_to_vl (evex_sae_ll pfx src))) 32))
                  let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
                  (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvttph2udq n a))))
              | .MP_66 =>
                (do
                  let disp_n ← (( do
                    if (pfx.evex_b : Bool)
                    then (pure 2)
                    else
                      (do
                        match pfx.evex_ll with
                        | 0 => (pure 4)
                        | 1 => (pure 8)
                        | 2 => (pure 16)
                        | _ => (raise_UD ())) ) : SailM Nat )
                  let src ← do (modrm_xrm_evex modrm pfx disp_n)
                  let saved ← do (evex_begin_sae pfx src)
                  let n ← do (pure (Int.tdiv (← (ll_to_vl (evex_sae_ll pfx src))) 64))
                  let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
                  (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvttph2uqq n a))))
              | .MP_F3 =>
                (do
                  let src ← do (modrm_xrm_evex modrm pfx 2)
                  let saved ← do (evex_begin_sae pfx src)
                  let dst_gpr := (modrm_reg modrm pfx)
                  let x ← (( do (decode_scalar_src (eb := 16) src) ) : SailM word )
                  if (((← (vex_gpr_size pfx)) == 64) : Bool)
                  then
                    (write_gpr_ref (os := 64) dst_gpr
                      (← (evex_fp_result saved (← (__f16_to_uint64_trunc x)))))
                  else
                    (write_gpr_ref (os := 32) dst_gpr
                      (← (evex_fp_result saved (← (__f16_to_uint32_trunc x))))))
              | _ => (raise_UD ()))
          | 121 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              match mp with
              | .MP_NONE =>
                (do
                  let disp_n ← (( do
                    if (pfx.evex_b : Bool)
                    then (pure 2)
                    else
                      (do
                        match pfx.evex_ll with
                        | 0 => (pure 8)
                        | 1 => (pure 16)
                        | 2 => (pure 32)
                        | _ => (raise_UD ())) ) : SailM Nat )
                  let src ← do (modrm_xrm_evex modrm pfx disp_n)
                  let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
                  let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 32))
                  let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
                  (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtph2udq n a))))
              | .MP_66 =>
                (do
                  let disp_n ← (( do
                    if (pfx.evex_b : Bool)
                    then (pure 2)
                    else
                      (do
                        match pfx.evex_ll with
                        | 0 => (pure 4)
                        | 1 => (pure 8)
                        | 2 => (pure 16)
                        | _ => (raise_UD ())) ) : SailM Nat )
                  let src ← do (modrm_xrm_evex modrm pfx disp_n)
                  let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
                  let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 64))
                  let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
                  (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtph2uqq n a))))
              | .MP_F3 =>
                (do
                  let src ← do (modrm_xrm_evex modrm pfx 2)
                  let dst_gpr := (modrm_reg modrm pfx)
                  let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                  let x ← (( do (decode_scalar_src (eb := 16) src) ) : SailM word )
                  if (((← (vex_gpr_size pfx)) == 64) : Bool)
                  then
                    (write_gpr_ref (os := 64) dst_gpr
                      (← (evex_fp_result saved (← (__f16_to_uint64 x)))))
                  else
                    (write_gpr_ref (os := 32) dst_gpr
                      (← (evex_fp_result saved (← (__f16_to_uint32 x))))))
              | _ => (raise_UD ()))
          | 122 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              match mp with
              | .MP_66 =>
                (do
                  let disp_n ← (( do
                    if (pfx.evex_b : Bool)
                    then (pure 2)
                    else
                      (do
                        match pfx.evex_ll with
                        | 0 => (pure 4)
                        | 1 => (pure 8)
                        | 2 => (pure 16)
                        | _ => (raise_UD ())) ) : SailM Nat )
                  let src ← do (modrm_xrm_evex modrm pfx disp_n)
                  let saved ← do (evex_begin_sae pfx src)
                  let n ← do (pure (Int.tdiv (← (ll_to_vl (evex_sae_ll pfx src))) 64))
                  let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
                  (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvttph2qq n a))))
              | .MP_F2 =>
                (do
                  let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                  let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
                  if (pfx.vex_w : Bool)
                  then
                    (do
                      let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 64))
                      let a ← do (evex_fp16_cvt_src (vl := (n *i 64)) src pfx 64)
                      (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtuqq2ph n a))))
                  else
                    (do
                      let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 32))
                      let a ← do (evex_fp16_cvt_src (vl := (n *i 32)) src pfx 32)
                      (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtudq2ph n a)))))
              | _ => (raise_UD ()))
          | 123 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              match mp with
              | .MP_66 =>
                (do
                  let disp_n ← (( do
                    if (pfx.evex_b : Bool)
                    then (pure 2)
                    else
                      (do
                        match pfx.evex_ll with
                        | 0 => (pure 4)
                        | 1 => (pure 8)
                        | 2 => (pure 16)
                        | _ => (raise_UD ())) ) : SailM Nat )
                  let src ← do (modrm_xrm_evex modrm pfx disp_n)
                  let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
                  let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 64))
                  let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
                  (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtph2qq n a))))
              | .MP_F3 =>
                (do
                  let src ← do
                    (modrm_rm_evex modrm pfx
                      (← do
                        if (((← (vex_gpr_size pfx)) == 64) : Bool)
                        then (pure 8)
                        else (pure 4)))
                  let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
                  let is_reg : Bool :=
                    match src with
                    | .RM_reg _ => true
                    | .RM_mem _ => false
                  let (_, saved) ← do (evex_begin_rc pfx is_reg)
                  if (((← (vex_gpr_size pfx)) == 64) : Bool)
                  then
                    (do
                      let x ← (( do (read_rm_val (os := 64) src) ) : SailM qword )
                      let r ← (( do (__uint64_to_f16 x) ) : SailM word )
                      (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 16) +++ r)
                        pfx 16))
                  else
                    (do
                      let x ← (( do (read_rm_val (os := 32) src) ) : SailM dword )
                      let r ← (( do (__uint32_to_f16 x) ) : SailM word )
                      (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 16) +++ r)
                        pfx 16)))
              | _ => (raise_UD ()))
          | 124 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n_fp16 pfx)))
              let op ← (( do
                match mp with
                | .MP_NONE => (pure PU_CvtTPH2UW)
                | .MP_66 => (pure PU_CvtTPH2W)
                | _ => (raise_UD ()) ) : SailM PackedUnaryOp )
              let saved ← do (evex_begin_sae pfx src)
              let vl ← do (ll_to_vl (evex_sae_ll pfx src))
              (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl 16)))
                (← (packed_unop op 16 (← (evex_fp16_cvt_src (vl := vl) src pfx 16))))))
          | 125 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n_fp16 pfx)))
              let op : PackedUnaryOp :=
                match mp with
                | .MP_NONE => PU_CvtPH2UW
                | .MP_66 => PU_CvtPH2W
                | .MP_F3 => PU_CvtW2PH
                | .MP_F2 => PU_CvtUW2PH
              let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
              let vl ← do (ll_to_vl eff_ll)
              (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl 16)))
                (← (packed_unop op 16 (← (evex_fp16_cvt_src (vl := vl) src pfx 16))))))
          | 126 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let dest ← do (modrm_rm_evex modrm pfx 2)
              let x ← (( do (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 15 0))
                ) : SailM word )
              match dest with
              | .RM_mem m => (write_memref_val (os := 16) m x)
              | .RM_reg _ =>
                (do
                  let dst_gpr := (modrm_rm_reg modrm pfx)
                  (write_gpr (os := 32) dst_gpr (zero_extend (m := 32) x))))
          | 29 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              match mp with
              | .MP_66 =>
                (do
                  let disp_n ← (( do
                    if (pfx.evex_b : Bool)
                    then (pure 4)
                    else
                      (do
                        match pfx.evex_ll with
                        | 0 => (pure 16)
                        | 1 => (pure 32)
                        | 2 => (pure 64)
                        | _ => (raise_UD ())) ) : SailM Nat )
                  let src ← do (modrm_xrm_evex modrm pfx disp_n)
                  let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
                  let n ← do (pure (Int.tdiv (← (ll_to_vl eff_ll)) 32))
                  let a ← do (evex_fp16_cvt_src (vl := (n *i 32)) src pfx 32)
                  (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtps2ph n a))))
              | .MP_NONE =>
                (do
                  let src ← do (modrm_xrm_evex modrm pfx 4)
                  let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                  let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
                  let r ← (( do (__f32_to_f16 (← (evex_scalar_src (eb := 32) src pfx))) ) :
                    SailM word )
                  (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 16) +++ r) pfx
                    16))
              | _ => (raise_UD ()))
          | _ => (raise_UD ())))

def evex_exec_fma16_lanes (even_op : PackedTernaryOp) (odd_op : PackedTernaryOp) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  let (dst, src) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n_fp16 pfx)))
  let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
  let vl ← do (ll_to_vl eff_ll)
  let d ← do (read_simd (vl := vl) dst)
  let v ← do (read_simd (vl := vl) pfx.evex_vvvvv)
  let r ← do (evex_masked_src (vl := vl) src pfx 16)
  let mask ← do (evex_wmask pfx (Int.tdiv vl 16))
  (evex_write_fp saved dst mask
    (← (evex_packed_fma 16 (← (evex_kmask64 pfx)) even_op odd_op order d v r)))

/-- Type quantifiers: k_ex1350562_ : Bool -/
def evex_exec_fmaddsub16_packed (is_addsub : Bool) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  if (is_addsub : Bool)
  then (evex_exec_fma16_lanes PT_FMSub PT_FMAdd order pfx)
  else (evex_exec_fma16_lanes PT_FMAdd PT_FMSub order pfx)

def evex_exec_fma16_packed (op : PackedTernaryOp) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  (evex_exec_fma16_lanes op op order pfx)

def evex_exec_fma16_scalar (op : PackedTernaryOp) (order : FMAOrder) (pfx : Prefixes) : SailM Unit := do
  let (dst, src) ← do (fetch_modrm_evex pfx 2)
  let (_, saved) ← do (evex_begin_rc_xrm pfx src)
  let v ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
  let d ← (( do (read_simd (vl := 128) dst) ) : SailM xmmword )
  let result ← (( do
    (evex_fma_elem op order (Sail.BitVec.extractLsb d 15 0) (Sail.BitVec.extractLsb v 15 0)
      (← (evex_scalar_src (eb := 16) src pfx))) ) : SailM word )
  (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb d 127 16) +++ result) pfx 16)

def dispatch_evex_map6 (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  let op : Nat := (BitVec.toNatInt opcode)
  match op with
  | 152 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FMAdd FMA_132 pfx))
  | 168 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FMAdd FMA_213 pfx))
  | 184 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FMAdd FMA_231 pfx))
  | 154 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FMSub FMA_132 pfx))
  | 170 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FMSub FMA_213 pfx))
  | 186 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FMSub FMA_231 pfx))
  | 156 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FNMAdd FMA_132 pfx))
  | 172 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FNMAdd FMA_213 pfx))
  | 188 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FNMAdd FMA_231 pfx))
  | 158 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FNMSub FMA_132 pfx))
  | 174 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FNMSub FMA_213 pfx))
  | 190 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_packed PT_FNMSub FMA_231 pfx))
  | 19 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      match mp with
      | .MP_66 =>
        (do
          let disp_n ← (( do
            if (pfx.evex_b : Bool)
            then (pure 2)
            else
              (do
                match pfx.evex_ll with
                | 0 => (pure 8)
                | 1 => (pure 16)
                | 2 => (pure 32)
                | _ => (raise_UD ())) ) : SailM Nat )
          let src ← do (modrm_xrm_evex modrm pfx disp_n)
          let saved ← do (evex_begin_sae pfx src)
          let n ← do (pure (Int.tdiv (← (ll_to_vl (evex_sae_ll pfx src))) 32))
          let a ← do (evex_fp16_cvt_src (vl := (n *i 16)) src pfx 16)
          (evex_write_fp saved dst (← (evex_wmask pfx n)) (← (avx_cvtph2ps n a))))
      | .MP_NONE =>
        (do
          let src ← do (modrm_xrm_evex modrm pfx 2)
          let saved ← do (evex_begin_sae pfx src)
          let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
          let r ← (( do (__f16_to_f32 (← (evex_scalar_src (eb := 16) src pfx))) ) : SailM dword
            )
          (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 32) +++ r) pfx 32))
      | _ => (raise_UD ()))
  | 44 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n_fp16 pfx)))
      let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
      let vl ← do (ll_to_vl eff_ll)
      (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl 16)))
        (← (evex_packed_binop PB_FPScalef 16 (← (read_simd (vl := vl) pfx.evex_vvvvv))
            (← (evex_masked_src (vl := vl) src pfx 16)) pfx))))
  | 45 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx 2)
      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
      let (_, saved) ← do (evex_begin_rc_xrm pfx src)
      let r ← (( do
        (fp_scalef (Sail.BitVec.extractLsb src1 15 0) (← (evex_scalar_src (eb := 16) src pfx))) )
        : SailM word )
      (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 16) +++ r) pfx 16))
  | 66 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n_fp16 pfx)))
      let saved ← do (evex_begin_sae pfx src)
      let vl ← do (ll_to_vl (evex_sae_ll pfx src))
      (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl 16)))
        (← (evex_packed_unop PU_FPGetexp 16 (← (evex_masked_src (vl := vl) src pfx 16)) pfx))))
  | 67 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx 2)
      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
      let saved ← do (evex_begin_sae pfx src)
      let r ← (( do (fp_getexp (← (evex_scalar_src (eb := 16) src pfx))) ) : SailM word )
      (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb src1 127 16) +++ r) pfx 16))
  | 76 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n_fp16 pfx)))
      let vl ← do (evex_vl pfx)
      (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 16)))
        (← (packed_unop PU_FRcp 16 (← (evex_masked_src (vl := vl) src pfx 16))))))
  | 77 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx 2)
      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
      let r ← (( do (fp_rcp (← (evex_scalar_src (eb := 16) src pfx))) ) : SailM word )
      (evex_write_scalar dst ((Sail.BitVec.extractLsb src1 127 16) +++ r) pfx 16))
  | 78 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n_fp16 pfx)))
      let vl ← do (evex_vl pfx)
      (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 16)))
        (← (packed_unop PU_FRsqrt 16 (← (evex_masked_src (vl := vl) src pfx 16))))))
  | 79 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx 2)
      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
      let r ← (( do (fp_rsqrt (← (evex_scalar_src (eb := 16) src pfx))) ) : SailM word )
      (evex_write_scalar dst ((Sail.BitVec.extractLsb src1 127 16) +++ r) pfx 16))
  | 150 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fmaddsub16_packed true FMA_132 pfx))
  | 151 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fmaddsub16_packed false FMA_132 pfx))
  | 153 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FMAdd FMA_132 pfx))
  | 155 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FMSub FMA_132 pfx))
  | 157 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FNMAdd FMA_132 pfx))
  | 159 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FNMSub FMA_132 pfx))
  | 166 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fmaddsub16_packed true FMA_213 pfx))
  | 167 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fmaddsub16_packed false FMA_213 pfx))
  | 169 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FMAdd FMA_213 pfx))
  | 171 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FMSub FMA_213 pfx))
  | 173 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FNMAdd FMA_213 pfx))
  | 175 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FNMSub FMA_213 pfx))
  | 182 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fmaddsub16_packed true FMA_231 pfx))
  | 183 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fmaddsub16_packed false FMA_231 pfx))
  | 185 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FMAdd FMA_231 pfx))
  | 187 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FMSub FMA_231 pfx))
  | 189 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FNMAdd FMA_231 pfx))
  | 191 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (evex_exec_fma16_scalar PT_FNMSub FMA_231 pfx))
  | op =>
    (do
      if (((op == 86) || (op == 214)) : Bool)
      then
        (do
          if ((pfx.vex_w || ((bne mp MP_F2) && (bne mp MP_F3))) : Bool)
          then (raise_UD ())
          else (pure ())
          let (dst, src) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
          let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
          let vl ← do (ll_to_vl eff_ll)
          let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
          let b ← do (evex_masked_src (vl := vl) src pfx 32)
          let conj := (mp == MP_F2)
          let active ← do (evex_kmask64 pfx)
          let control ← do (fp16_complex_begin ())
          let r ← do
            if ((op == 86) : Bool)
            then (cfmaddcph a b (← (read_simd (vl := vl) dst)) conj active)
            else (cfmulcph a b conj active)
          (fp16_complex_end saved control 1#1)
          (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32))) r))
      else
        (do
          if (((op == 87) || (op == 215)) : Bool)
          then
            (do
              if ((pfx.vex_w || ((bne mp MP_F2) && (bne mp MP_F3))) : Bool)
              then (raise_UD ())
              else (pure ())
              let (dst, src) ← do (fetch_modrm_evex pfx 4)
              let (_, saved) ← do (evex_begin_rc_xrm pfx src)
              let a ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
              let lo ← (( do
                let b ← (( do (evex_scalar_src (eb := 32) src pfx) ) : SailM dword )
                let conj := (mp == MP_F2)
                let control ← do (fp16_complex_begin ())
                let (re, im) ← (( do
                  if ((op == 87) : Bool)
                  then
                    (do
                      let acc ← (( do (read_simd (vl := 128) dst) ) : SailM xmmword )
                      (cfmaddcph_pair (Sail.BitVec.extractLsb a 15 0)
                        (Sail.BitVec.extractLsb a 31 16) (Sail.BitVec.extractLsb b 15 0)
                        (Sail.BitVec.extractLsb b 31 16) (Sail.BitVec.extractLsb acc 15 0)
                        (Sail.BitVec.extractLsb acc 31 16) conj))
                  else
                    (cfmulcph_pair (Sail.BitVec.extractLsb a 15 0) (Sail.BitVec.extractLsb a 31 16)
                      (Sail.BitVec.extractLsb b 15 0) (Sail.BitVec.extractLsb b 31 16) conj) ) :
                  SailM (word × word) )
                (fp16_complex_end saved control (BitVec.access (← (evex_kmask64 pfx)) 0))
                (pure (im +++ re)) ) : SailM dword )
              (evex_write_scalar dst ((Sail.BitVec.extractLsb a 127 32) +++ lo) pfx 32))
          else (raise_UD ())))

