import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.Regs
import X86S.Exceptions
import X86S.Operands
import X86S.Branchless
import X86S.InsnSimd
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.InsnSseFp
import X86S.InsnVex
import X86S.InsnEvex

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

def evex_fp_binop (op : PackedBinOp) (mp : MandatoryPrefix) (pfx : Prefixes) : SailM Unit := do
  let (dst, src) ← do (fetch_modrm_evex pfx (← (evex_fp_disp_n mp pfx)))
  let sae_only := ((op == PB_FMin) || (op == PB_FMax))
  let (eff_ll, saved) ← do
    if (sae_only : Bool)
    then (pure ((evex_sae_ll pfx src), (← (evex_begin_sae pfx src))))
    else (evex_begin_rc_xrm pfx src)
  let eb := (evex_elem pfx)
  if (((mp == MP_F3) || (mp == MP_F2)) : Bool)
  then
    (do
      let a ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
      let lo ← (( do
        (packed_elem_op op (Sail.BitVec.extractLsb a (eb -i 1) 0)
          (← (evex_scalar_src (eb := eb) src pfx))) ) : SailM (BitVec eb) )
      (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb a 127 eb) +++ lo) pfx eb))
  else
    (do
      let vl ← do (ll_to_vl eff_ll)
      let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
      let b ← do (evex_masked_src (vl := vl) src pfx eb)
      (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl eb)))
        (← (evex_packed_binop op eb a b pfx))))

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_movsldup {vl : _} (src : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      let s : xmmword := (velem_nat 128 src i)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        ((Sail.BitVec.extractLsb s 95 64) +++ ((Sail.BitVec.extractLsb s 95 64) +++ ((Sail.BitVec.extractLsb
                s 31 0) +++ (Sail.BitVec.extractLsb s 31 0)))))
  (pure loop_vars)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_movshdup {vl : _} (src : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      let s : xmmword := (velem_nat 128 src i)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        ((Sail.BitVec.extractLsb s 127 96) +++ ((Sail.BitVec.extractLsb s 127 96) +++ ((Sail.BitVec.extractLsb
                s 63 32) +++ (Sail.BitVec.extractLsb s 63 32)))))
  (pure loop_vars)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_movddup {vl : _} (src : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 64) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 64)
      (Sail.BitVec.updateSubrange r (lo +i 63) lo (velem_nat 64 src ((Int.tdiv i 2) *i 2)))
  (pure loop_vars)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_unpcklps {vl : _} (a : (BitVec vl)) (b : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      let la : xmmword := (velem_nat 128 a i)
      let lb : xmmword := (velem_nat 128 b i)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        ((Sail.BitVec.extractLsb lb 63 32) +++ ((Sail.BitVec.extractLsb la 63 32) +++ ((Sail.BitVec.extractLsb
                lb 31 0) +++ (Sail.BitVec.extractLsb la 31 0)))))
  (pure loop_vars)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_unpckhps {vl : _} (a : (BitVec vl)) (b : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      let la : xmmword := (velem_nat 128 a i)
      let lb : xmmword := (velem_nat 128 b i)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        ((Sail.BitVec.extractLsb lb 127 96) +++ ((Sail.BitVec.extractLsb la 127 96) +++ ((Sail.BitVec.extractLsb
                lb 95 64) +++ (Sail.BitVec.extractLsb la 95 64)))))
  (pure loop_vars)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_unpcklpd {vl : _} (a : (BitVec vl)) (b : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        ((velem_nat 64 b (i *i 2)) +++ (velem_nat 64 a (i *i 2))))
  (pure loop_vars)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_unpckhpd {vl : _} (a : (BitVec vl)) (b : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        ((velem_nat 64 b ((i *i 2) +i 1)) +++ (velem_nat 64 a ((i *i 2) +i 1))))
  (pure loop_vars)

/-- Type quantifiers: k_ex1350534_ : Bool, eb : Nat, List.elem eb [16, 32, 64] -/
def evex_compare (eb : Nat) (scalar : Bool) (pfx : Prefixes) (modrm : (BitVec 8)) (src : XRM) : SailM Unit := do
  let dst := (evex_kreg_dest modrm)
  let pred ← do (pure (Sail.BitVec.extractLsb (← (fetch 1)) 4 0))
  let k ← do (evex_kmask64 pfx)
  let sae := (pfx.evex_b && ((Sail.BitVec.extractLsb modrm 7 6) == 0b11#2))
  let _ ← do (__take_fp_flags ())
  let report : qword := (k &&& (sign_extend (m := 64) (Complement.complement (bool_to_bit sae))))
  let result : qword := (zeros (n := 64))
  let result ← (( do
    if (scalar : Bool)
    then
      (do
        let a ← do
          (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) pfx.evex_vvvvv)) (eb -i 1) 0))
        let b ← do (evex_masked_src (vl := eb) src pfx eb)
        (pure (BitVec.update result 0 (← (cmp_pred5 a b pred (BitVec.access report 0))))))
    else
      (do
        let vl ← do (ll_to_vl (evex_sae_ll pfx src))
        let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
        let b ← do (evex_masked_src (vl := vl) src pfx eb)
        let loop_i_lower := 0
        let loop_i_upper := ((Int.tdiv vl eb) -i 1)
        let mut loop_vars := result
        for i in [loop_i_lower:loop_i_upper:1]i do
          let result := loop_vars
          loop_vars ← do
            (pure (BitVec.update result i
                (← (cmp_pred5 (velem_nat eb a i) (velem_nat eb b i) pred (BitVec.access report i)))))
        (pure loop_vars)) ) : SailM (BitVec 64) )
  (write_kreg dst (← (sse_fp_result (result &&& k))))

def undefined_Widen32to64 (_ : Unit) : SailM Widen32to64 := do
  (internal_pick [W3264_F2F, W3264_F2I, W3264_FT2I, W3264_F2U, W3264_FT2U, W3264_I2F, W3264_U2F])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 6 -/
def Widen32to64_of_num (arg_ : Nat) : Widen32to64 :=
  match arg_ with
  | 0 => W3264_F2F
  | 1 => W3264_F2I
  | 2 => W3264_FT2I
  | 3 => W3264_F2U
  | 4 => W3264_FT2U
  | 5 => W3264_I2F
  | _ => W3264_U2F

def num_of_Widen32to64 (arg_ : Widen32to64) : Int :=
  match arg_ with
  | .W3264_F2F => 0
  | .W3264_F2I => 1
  | .W3264_FT2I => 2
  | .W3264_F2U => 3
  | .W3264_FT2U => 4
  | .W3264_I2F => 5
  | .W3264_U2F => 6

def widen32to64_elem (op : Widen32to64) (a : (BitVec 32)) : SailM (BitVec 64) := do
  match op with
  | .W3264_F2F => (__f32_to_f64 a)
  | .W3264_F2I => (__f32_to_int64 a)
  | .W3264_FT2I => (__f32_to_int64_trunc a)
  | .W3264_F2U => (__f32_to_uint64 a)
  | .W3264_FT2U => (__f32_to_uint64_trunc a)
  | .W3264_I2F => (__int32_to_f64 a)
  | .W3264_U2F => (__uint32_to_f64 a)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def packed_widen_32_64 (op : Widen32to64) (n : Nat) (src : (BitVec (n * 32))) (mask : (BitVec 64)) : SailM (BitVec (n * 64)) := do
  let r : (BitVec (n * 64)) := (zeros (n := (n *i 64)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 64)
      (pure (Sail.BitVec.updateSubrange r (lo +i 63) lo
          (← (widen32to64_elem op
              ((velem_nat 32 src i) &&& (sign_extend (m := 32) (BitVec.access mask i)))))))
  (pure loop_vars)

def undefined_Narrow64to32 (_ : Unit) : SailM Narrow64to32 := do
  (internal_pick [N6432_F2F, N6432_F2I, N6432_FT2I, N6432_F2U, N6432_FT2U, N6432_I2F, N6432_U2F])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 6 -/
def Narrow64to32_of_num (arg_ : Nat) : Narrow64to32 :=
  match arg_ with
  | 0 => N6432_F2F
  | 1 => N6432_F2I
  | 2 => N6432_FT2I
  | 3 => N6432_F2U
  | 4 => N6432_FT2U
  | 5 => N6432_I2F
  | _ => N6432_U2F

def num_of_Narrow64to32 (arg_ : Narrow64to32) : Int :=
  match arg_ with
  | .N6432_F2F => 0
  | .N6432_F2I => 1
  | .N6432_FT2I => 2
  | .N6432_F2U => 3
  | .N6432_FT2U => 4
  | .N6432_I2F => 5
  | .N6432_U2F => 6

def narrow64to32_elem (op : Narrow64to32) (a : (BitVec 64)) : SailM (BitVec 32) := do
  match op with
  | .N6432_F2F => (__f64_to_f32 a)
  | .N6432_F2I => (__f64_to_int32 a)
  | .N6432_FT2I => (__f64_to_int32_trunc a)
  | .N6432_F2U => (__f64_to_uint32 a)
  | .N6432_FT2U => (__f64_to_uint32_trunc a)
  | .N6432_I2F => (__int64_to_f32 a)
  | .N6432_U2F => (__uint64_to_f32 a)

/-- Type quantifiers: n : Nat, List.elem n [2, 4, 8] -/
def packed_narrow_64_32 (op : Narrow64to32) (n : Nat) (src : (BitVec (n * 64))) (mask : (BitVec 64)) : SailM (BitVec (n * 32)) := do
  let r : (BitVec (n * 32)) := (zeros (n := (n *i 32)))
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 32)
      (pure (Sail.BitVec.updateSubrange r (lo +i 31) lo
          (← (narrow64to32_elem op
              ((velem_nat 64 src i) &&& (sign_extend (m := 64) (BitVec.access mask i)))))))
  (pure loop_vars)

def evex_convert (op : EvexConversion) (modrm : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let dst := (evex_reg_idx modrm pfx)
  let disp_n ← (( do
    match op with
    | .CvtWiden _ => (evex_half_disp_n pfx)
    | _ => (evex_full_disp_n pfx) ) : SailM Nat )
  let src ← do (modrm_xrm_evex modrm pfx disp_n)
  let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
  let vl ← do (ll_to_vl eff_ll)
  match op with
  | .CvtSame uop =>
    (do
      let eb := (evex_elem pfx)
      let a ← do (evex_masked_src (vl := vl) src pfx eb)
      (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl eb)))
        (← (evex_packed_unop uop eb a pfx))))
  | .CvtWiden wop =>
    (do
      let a ← do (evex_masked_src (vl := (Int.tdiv vl 2)) src pfx 32)
      (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl 64)))
        (← (packed_widen_32_64 wop (Int.tdiv vl 64) a (← (evex_kmask64 pfx))))))
  | .CvtNarrow nop =>
    (do
      let a ← do (evex_masked_src (vl := vl) src pfx 64)
      (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl 64)))
        (← (packed_narrow_64_32 nop (Int.tdiv vl 64) a (← (evex_kmask64 pfx))))))

def shufps_lane (src1 : (BitVec 128)) (src2 : (BitVec 128)) (imm : (BitVec 8)) : (BitVec 128) :=
  ((velem_bits 32 src2 (Sail.BitVec.extractLsb imm 7 6)) +++ ((velem_bits 32 src2
        (Sail.BitVec.extractLsb imm 5 4)) +++ ((velem_bits 32 src1 (Sail.BitVec.extractLsb imm 3 2)) +++ (velem_bits
          32 src1 (Sail.BitVec.extractLsb imm 1 0)))))

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_shufps {vl : _} (src1 : (BitVec vl)) (src2 : (BitVec vl)) (imm : (BitVec 8)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (shufps_lane (velem_nat 128 src1 i) (velem_nat 128 src2 i) imm))
  (pure loop_vars)

def shufpd_lane (src1 : (BitVec 128)) (src2 : (BitVec 128)) (ctrl0 : (BitVec 1)) (ctrl1 : (BitVec 1)) : (BitVec 128) :=
  let lo : (BitVec 64) :=
    (blend (Sail.BitVec.extractLsb src1 63 0) (Sail.BitVec.extractLsb src1 127 64) ctrl0)
  let hi : (BitVec 64) :=
    (blend (Sail.BitVec.extractLsb src2 63 0) (Sail.BitVec.extractLsb src2 127 64) ctrl1)
  (hi +++ lo)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_shufpd {vl : _} (src1 : (BitVec vl)) (src2 : (BitVec vl)) (imm : (BitVec 8)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (shufpd_lane (velem_nat 128 src1 i) (velem_nat 128 src2 i) (BitVec.access imm (i *i 2))
          (BitVec.access imm ((i *i 2) +i 1))))
  (pure loop_vars)

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_evex_fp (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  match op with
  | 16 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src2 ← do (modrm_xrm_evex modrm pfx (← (evex_fp_disp_n mp pfx)))
      match mp with
      | .MP_NONE =>
        (do
          let vl ← do (evex_vl pfx)
          (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32)))
            (← (evex_masked_src (vl := vl) src2 pfx 32))))
      | .MP_66 =>
        (do
          let vl ← do (evex_vl pfx)
          (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 64)))
            (← (evex_masked_src (vl := vl) src2 pfx 64))))
      | .MP_F3 => (evex_mov_scalar dst src2 pfx 32)
      | .MP_F2 => (evex_mov_scalar dst src2 pfx 64))
  | 17 =>
    (do
      let modrm ← do (fetch 1)
      let src := (evex_reg_idx modrm pfx)
      let dest ← do (modrm_xrm_evex modrm pfx (← (evex_fp_disp_n mp pfx)))
      match mp with
      | .MP_NONE =>
        (do
          match dest with
          | .XRM_reg xi =>
            (do
              let dst := xi
              match pfx.evex_ll with
              | 0 => (evex_write dst (← (evex_wmask pfx 4)) (← (read_simd (vl := 128) src)))
              | 1 => (evex_write dst (← (evex_wmask pfx 8)) (← (read_simd (vl := 256) src)))
              | 2 =>
                (evex_write dst (← (evex_wmask pfx 16)) (GetElem?.getElem! (← readReg ZMM) src))
              | _ => (raise_UD ()))
          | .XRM_mem m =>
            (do
              let nbytes ← (( do
                match pfx.evex_ll with
                | 0 => (pure 16)
                | 1 => (pure 32)
                | 2 => (pure 64)
                | _ =>
                  (do
                    (raise_UD ())
                    (pure 16)) ) : SailM Int )
              (evex_masked_mem_store m (GetElem?.getElem! (← readReg ZMM) src) pfx.evex_aaa nbytes
                4)))
      | .MP_66 =>
        (do
          match dest with
          | .XRM_reg xi =>
            (do
              let dst := xi
              match pfx.evex_ll with
              | 0 => (evex_write dst (← (evex_wmask pfx 2)) (← (read_simd (vl := 128) src)))
              | 1 => (evex_write dst (← (evex_wmask pfx 4)) (← (read_simd (vl := 256) src)))
              | 2 =>
                (evex_write dst (← (evex_wmask pfx 8)) (GetElem?.getElem! (← readReg ZMM) src))
              | _ => (raise_UD ()))
          | .XRM_mem m =>
            (do
              let nbytes ← (( do
                match pfx.evex_ll with
                | 0 => (pure 16)
                | 1 => (pure 32)
                | 2 => (pure 64)
                | _ =>
                  (do
                    (raise_UD ())
                    (pure 16)) ) : SailM Int )
              (evex_masked_mem_store m (GetElem?.getElem! (← readReg ZMM) src) pfx.evex_aaa nbytes
                8)))
      | .MP_F3 =>
        (do
          match dest with
          | .XRM_mem m =>
            (do
              if (((BitVec.access (← (evex_kmask64 pfx)) 0) == 1#1) : Bool)
              then
                (write_memref_val (os := ((31 -i 0) +i 1)) m
                  (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 31 0))
              else (pure ()))
          | .XRM_reg xi =>
            (do
              let dst := xi
              let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
              let src2 ← (( do
                (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 31 0)) ) : SailM
                dword )
              (evex_write_scalar dst ((Sail.BitVec.extractLsb src1 127 32) +++ src2) pfx 32)))
      | .MP_F2 =>
        (do
          match dest with
          | .XRM_mem m =>
            (do
              if (((BitVec.access (← (evex_kmask64 pfx)) 0) == 1#1) : Bool)
              then
                (write_memref_val (os := ((63 -i 0) +i 1)) m
                  (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 63 0))
              else (pure ()))
          | .XRM_reg xi =>
            (do
              let dst := xi
              let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
              let src2 ← (( do
                (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 63 0)) ) : SailM
                qword )
              (evex_write_scalar dst ((Sail.BitVec.extractLsb src1 127 64) +++ src2) pfx 64))))
  | 18 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          if ((pfx.evex_ll != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let src ← do (modrm_xrm_evex modrm pfx 8)
          match src with
          | .XRM_reg xi =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
              let src2 ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              let result : xmmword :=
                ((Sail.BitVec.extractLsb src1 127 64) +++ (Sail.BitVec.extractLsb src2 127 64))
              (write_simd (vl := 128) dst result))
          | .XRM_mem m =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
              let m64val ← do (read_memref_val (os := 64) m)
              let result : xmmword := ((Sail.BitVec.extractLsb src1 127 64) +++ m64val)
              (write_simd (vl := 128) dst result)))
      | .MP_66 =>
        (do
          if ((pfx.evex_ll != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let src ← do (modrm_xrm_evex modrm pfx 8)
          let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
          let m64val ← (( do
            match src with
            | .XRM_mem m => (read_mem_ref (n := 64) m)
            | _ => (raise_UD ()) ) : SailM qword )
          let result : xmmword := ((Sail.BitVec.extractLsb src1 127 64) +++ m64val)
          (write_simd (vl := 128) dst result))
      | .MP_F3 =>
        (do
          let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
          let vl ← do (ll_to_vl pfx.evex_ll)
          let mask ← do (evex_wmask pfx (Int.tdiv vl 32))
          (evex_write dst mask (avx_movsldup (vl := vl) (← (evex_src (vl := vl) src)))))
      | .MP_F2 =>
        (do
          let src2 ← do
            (modrm_xrm_evex modrm pfx
              (← do
                if ((pfx.evex_ll == 0) : Bool)
                then (pure 8)
                else (evex_full_disp_n pfx)))
          match pfx.evex_ll with
          | 0 =>
            (do
              let src ← (( do
                match src2 with
                | .XRM_reg xi => (read_simd (vl := 128) xi)
                | .XRM_mem m =>
                  (do
                    let data ← do (read_memref_val (os := 64) m)
                    (pure (data +++ data))) ) : SailM xmmword )
              (evex_write dst (← (evex_wmask pfx 2)) (avx_movddup (vl := 128) src)))
          | 1 =>
            (do
              let mask ← do (evex_wmask pfx 4)
              (evex_write dst mask (avx_movddup (vl := 256) (← (evex_src (vl := 256) src2)))))
          | 2 =>
            (do
              let mask ← do (evex_wmask pfx 8)
              (evex_write dst mask (avx_movddup (vl := 512) (← (evex_src (vl := 512) src2)))))
          | _ => (raise_UD ())))
  | 19 =>
    (do
      let modrm ← do (fetch 1)
      if ((pfx.evex_ll != 0) : Bool)
      then (raise_UD ())
      else (pure ())
      let dest ← do (modrm_xrm_evex modrm pfx 8)
      let src ← (( do (read_simd (vl := 128) (evex_reg_idx modrm pfx)) ) : SailM xmmword )
      match dest with
      | .XRM_mem m => (write_mem_ref (n := ((63 -i 0) +i 1)) m (Sail.BitVec.extractLsb src 63 0))
      | _ => (raise_UD ()))
  | 20 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
      let vl ← do (ll_to_vl pfx.evex_ll)
      match mp with
      | .MP_NONE =>
        (do
          let mask ← do (evex_wmask pfx (Int.tdiv vl 32))
          (evex_write dst mask
            (avx_unpcklps (vl := vl) (← (read_simd (vl := vl) pfx.evex_vvvvv))
              (← (evex_bcast_src (vl := vl) src pfx 32)))))
      | .MP_66 =>
        (do
          let mask ← do (evex_wmask pfx (Int.tdiv vl 64))
          (evex_write dst mask
            (avx_unpcklpd (vl := vl) (← (read_simd (vl := vl) pfx.evex_vvvvv))
              (← (evex_bcast_src (vl := vl) src pfx 64)))))
      | _ => (raise_UD ()))
  | 21 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
      let vl ← do (ll_to_vl pfx.evex_ll)
      match mp with
      | .MP_NONE =>
        (do
          let mask ← do (evex_wmask pfx (Int.tdiv vl 32))
          (evex_write dst mask
            (avx_unpckhps (vl := vl) (← (read_simd (vl := vl) pfx.evex_vvvvv))
              (← (evex_bcast_src (vl := vl) src pfx 32)))))
      | .MP_66 =>
        (do
          let mask ← do (evex_wmask pfx (Int.tdiv vl 64))
          (evex_write dst mask
            (avx_unpckhpd (vl := vl) (← (read_simd (vl := vl) pfx.evex_vvvvv))
              (← (evex_bcast_src (vl := vl) src pfx 64)))))
      | _ => (raise_UD ()))
  | 22 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (evex_reg_idx modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          if ((pfx.evex_ll != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let src ← do (modrm_xrm_evex modrm pfx 8)
          match src with
          | .XRM_reg xi =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
              let src2 ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              let result : xmmword :=
                ((Sail.BitVec.extractLsb src2 63 0) +++ (Sail.BitVec.extractLsb src1 63 0))
              (write_simd (vl := 128) dst result))
          | .XRM_mem m =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
              let m64val ← do (read_memref_val (os := 64) m)
              let result : xmmword := (m64val +++ (Sail.BitVec.extractLsb src1 63 0))
              (write_simd (vl := 128) dst result)))
      | .MP_66 =>
        (do
          if ((pfx.evex_ll != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let src ← do (modrm_xrm_evex modrm pfx 8)
          let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
          let m64val ← (( do
            match src with
            | .XRM_mem m => (read_mem_ref (n := 64) m)
            | _ => (raise_UD ()) ) : SailM qword )
          let result : xmmword := (m64val +++ (Sail.BitVec.extractLsb src1 63 0))
          (write_simd (vl := 128) dst result))
      | .MP_F3 =>
        (do
          let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
          let vl ← do (ll_to_vl pfx.evex_ll)
          let mask ← do (evex_wmask pfx (Int.tdiv vl 32))
          (evex_write dst mask (avx_movshdup (vl := vl) (← (evex_src (vl := vl) src)))))
      | _ => (raise_UD ()))
  | 23 =>
    (do
      let modrm ← do (fetch 1)
      if ((pfx.evex_ll != 0) : Bool)
      then (raise_UD ())
      else (pure ())
      let dest ← do (modrm_xrm_evex modrm pfx 8)
      let src ← (( do (read_simd (vl := 128) (evex_reg_idx modrm pfx)) ) : SailM xmmword )
      match dest with
      | .XRM_mem m =>
        (write_mem_ref (n := ((127 -i 64) +i 1)) m (Sail.BitVec.extractLsb src 127 64))
      | _ => (raise_UD ()))
  | op =>
    (do
      if (((op == 40) || (op == 41)) : Bool)
      then (evex_move_packed pfx (evex_elem pfx) true (op == 41))
      else
        (do
          match op with
          | 42 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do
                (modrm_rm_evex modrm pfx
                  (← do
                    if (((← (vex_gpr_size pfx)) == 64) : Bool)
                    then (pure 8)
                    else (pure 4)))
              let is_mem : Bool :=
                match src with
                | .RM_mem _ => true
                | _ => false
              let (_, saved) ← do (evex_begin_rc pfx (! is_mem))
              let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
              let src_val ← (( do
                (pure (zero_extend (m := 64) (← (read_rm_val (os := os) src)))) ) : SailM qword )
              let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
              match mp with
              | .MP_F3 =>
                (do
                  let r ← (( do
                    if ((os == 64) : Bool)
                    then (__int64_to_f32 src_val)
                    else (__int32_to_f32 (Sail.BitVec.extractLsb src_val 31 0)) ) : SailM dword )
                  (write_simd (vl := 128) dst
                    (← (evex_fp_result saved ((Sail.BitVec.extractLsb src1 127 32) +++ r)))))
              | .MP_F2 =>
                (do
                  let r ← (( do
                    if ((os == 64) : Bool)
                    then (__int64_to_f64 src_val)
                    else (__int32_to_f64 (Sail.BitVec.extractLsb src_val 31 0)) ) : SailM qword )
                  (write_simd (vl := 128) dst
                    (← (evex_fp_result saved ((Sail.BitVec.extractLsb src1 127 64) +++ r)))))
              | _ => (raise_UD ()))
          | 43 =>
            (do
              let (src, dest) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
              match dest with
              | .XRM_reg _ => (raise_UD ())
              | .XRM_mem m =>
                (do
                  let vl ← do (evex_vl pfx)
                  (check_memref_alignment m (Int.tdiv vl 8))
                  (write_mem_ref (n := vl) m (← (read_simd (vl := vl) src)))))
          | 44 =>
            (do
              let modrm ← do (fetch 1)
              let dst_gpr := (modrm_reg modrm pfx)
              let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
              match mp with
              | .MP_F3 =>
                (do
                  let src ← do (modrm_xrm_evex modrm pfx 4)
                  let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                  let src_f32 ← (( do (decode_scalar_src (eb := 32) src) ) : SailM dword )
                  match os with
                  | 64 =>
                    (write_gpr_ref (os := 64) dst_gpr
                      (← (evex_fp_result saved (← (__f32_to_int64_trunc src_f32)))))
                  | _ =>
                    (write_gpr_ref (os := 32) dst_gpr
                      (← (evex_fp_result saved
                          (zero_extend (m := 32) (← (__f32_to_int32_trunc src_f32)))))))
              | .MP_F2 =>
                (do
                  let src ← do (modrm_xrm_evex modrm pfx 8)
                  let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                  let src_f64 ← (( do (decode_scalar_src (eb := 64) src) ) : SailM qword )
                  match os with
                  | 64 =>
                    (write_gpr_ref (os := 64) dst_gpr
                      (← (evex_fp_result saved (← (__f64_to_int64_trunc src_f64)))))
                  | _ =>
                    (write_gpr_ref (os := 32) dst_gpr
                      (← (evex_fp_result saved
                          (zero_extend (m := 32) (← (__f64_to_int32_trunc src_f64)))))))
              | _ => (raise_UD ()))
          | 45 =>
            (do
              let modrm ← do (fetch 1)
              let dst_gpr := (modrm_reg modrm pfx)
              let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
              match mp with
              | .MP_F3 =>
                (do
                  let src ← do (modrm_xrm_evex modrm pfx 4)
                  let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                  let src_f32 ← (( do (decode_scalar_src (eb := 32) src) ) : SailM dword )
                  match os with
                  | 64 =>
                    (write_gpr_ref (os := 64) dst_gpr
                      (← (evex_fp_result saved (← (__f32_to_int64 src_f32)))))
                  | _ =>
                    (write_gpr_ref (os := 32) dst_gpr
                      (← (evex_fp_result saved
                          (zero_extend (m := 32) (← (__f32_to_int32 src_f32)))))))
              | .MP_F2 =>
                (do
                  let src ← do (modrm_xrm_evex modrm pfx 8)
                  let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                  let src_f64 ← (( do (decode_scalar_src (eb := 64) src) ) : SailM qword )
                  match os with
                  | 64 =>
                    (write_gpr_ref (os := 64) dst_gpr
                      (← (evex_fp_result saved (← (__f64_to_int64 src_f64)))))
                  | _ =>
                    (write_gpr_ref (os := 32) dst_gpr
                      (← (evex_fp_result saved
                          (zero_extend (m := 32) (← (__f64_to_int32 src_f64)))))))
              | _ => (raise_UD ()))
          | op =>
            (do
              if (((op == 46) || (op == 47)) : Bool)
              then
                (do
                  let modrm ← do (fetch 1)
                  let dst := (evex_reg_idx modrm pfx)
                  let eb := (evex_elem pfx)
                  let src ← do (modrm_xrm_evex modrm pfx (Int.tdiv eb 8))
                  (simd_comi eb dst src (op == 47) pfx.evex_b))
              else
                (do
                  match op with
                  | 88 => (evex_fp_binop PB_FAdd mp pfx)
                  | 89 => (evex_fp_binop PB_FMul mp pfx)
                  | 90 =>
                    (do
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      match mp with
                      | .MP_NONE => (evex_convert (CvtWiden W3264_F2F) modrm pfx)
                      | .MP_66 => (evex_convert (CvtNarrow N6432_F2F) modrm pfx)
                      | .MP_F3 =>
                        (do
                          let src ← do (modrm_xrm_evex modrm pfx 4)
                          let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                          let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM
                            xmmword )
                          let lo ← (( do (__f32_to_f64 (← (evex_scalar_src (eb := 32) src pfx)))
                            ) : SailM qword )
                          (evex_write_scalar_fp saved dst
                            ((Sail.BitVec.extractLsb src1 127 64) +++ lo) pfx 64))
                      | .MP_F2 =>
                        (do
                          let src ← do (modrm_xrm_evex modrm pfx 8)
                          let (_, saved) ← do (evex_begin_rc_xrm pfx src)
                          let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM
                            xmmword )
                          let lo ← (( do (__f64_to_f32 (← (evex_scalar_src (eb := 64) src pfx)))
                            ) : SailM dword )
                          (evex_write_scalar_fp saved dst
                            ((Sail.BitVec.extractLsb src1 127 32) +++ lo) pfx 32)))
                  | 91 =>
                    (do
                      let modrm ← do (fetch 1)
                      match mp with
                      | .MP_NONE =>
                        (evex_convert
                          (if (pfx.rex_w : Bool)
                          then (CvtNarrow N6432_I2F)
                          else (CvtSame PU_CvtDQ2PS)) modrm pfx)
                      | .MP_66 => (evex_convert (CvtSame PU_CvtPS2DQ) modrm pfx)
                      | .MP_F3 => (evex_convert (CvtSame PU_CvtTPS2DQ) modrm pfx)
                      | _ => (raise_UD ()))
                  | 92 => (evex_fp_binop PB_FSub mp pfx)
                  | op =>
                    (do
                      if (((84 ≤b op) && (op ≤b 87)) : Bool)
                      then
                        (do
                          let bop : PackedBinOp :=
                            match op with
                            | 84 => PB_And
                            | 85 => PB_Andn
                            | 86 => PB_Or
                            | _ => PB_Xor
                          (evex_exec_binop bop (evex_elem pfx) pfx))
                      else
                        (do
                          match op with
                          | 120 =>
                            (do
                              let modrm ← do (fetch 1)
                              match mp with
                              | .MP_NONE =>
                                (evex_convert
                                  (if (pfx.rex_w : Bool)
                                  then (CvtNarrow N6432_FT2U)
                                  else (CvtSame PU_CvtTPS2UDQ)) modrm pfx)
                              | .MP_66 =>
                                (evex_convert
                                  (if (pfx.rex_w : Bool)
                                  then (CvtSame PU_CvtTPD2UQQ)
                                  else (CvtWiden W3264_FT2U)) modrm pfx)
                              | .MP_F3 =>
                                (do
                                  let rm2 ← do (modrm_xrm_evex modrm pfx 4)
                                  let (_, saved) ← do (evex_begin_rc_xrm pfx rm2)
                                  let dst_gpr := (modrm_reg modrm pfx)
                                  let src_f32 ← (( do (decode_scalar_src (eb := 32) rm2) ) : SailM
                                    dword )
                                  if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                  then
                                    (write_gpr_ref (os := 64) dst_gpr
                                      (← (evex_fp_result saved
                                          (← (__f32_to_uint64_trunc src_f32)))))
                                  else
                                    (write_gpr_ref (os := 32) dst_gpr
                                      (← (evex_fp_result saved
                                          (zero_extend (m := 32)
                                            (← (__f32_to_uint32_trunc src_f32)))))))
                              | .MP_F2 =>
                                (do
                                  let rm2 ← do (modrm_xrm_evex modrm pfx 8)
                                  let (_, saved) ← do (evex_begin_rc_xrm pfx rm2)
                                  let dst_gpr := (modrm_reg modrm pfx)
                                  let src_f64 ← (( do (decode_scalar_src (eb := 64) rm2) ) : SailM
                                    qword )
                                  if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                  then
                                    (write_gpr_ref (os := 64) dst_gpr
                                      (← (evex_fp_result saved
                                          (← (__f64_to_uint64_trunc src_f64)))))
                                  else
                                    (write_gpr_ref (os := 32) dst_gpr
                                      (← (evex_fp_result saved
                                          (zero_extend (m := 32)
                                            (← (__f64_to_uint32_trunc src_f64))))))))
                          | 121 =>
                            (do
                              let modrm ← do (fetch 1)
                              match mp with
                              | .MP_NONE =>
                                (evex_convert
                                  (if (pfx.rex_w : Bool)
                                  then (CvtNarrow N6432_F2U)
                                  else (CvtSame PU_CvtPS2UDQ)) modrm pfx)
                              | .MP_66 =>
                                (evex_convert
                                  (if (pfx.rex_w : Bool)
                                  then (CvtSame PU_CvtPD2UQQ)
                                  else (CvtWiden W3264_F2U)) modrm pfx)
                              | .MP_F3 =>
                                (do
                                  let rm2 ← do (modrm_xrm_evex modrm pfx 4)
                                  let (_, saved) ← do (evex_begin_rc_xrm pfx rm2)
                                  let dst_gpr := (modrm_reg modrm pfx)
                                  let src_f32 ← (( do (decode_scalar_src (eb := 32) rm2) ) : SailM
                                    dword )
                                  if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                  then
                                    (write_gpr_ref (os := 64) dst_gpr
                                      (← (evex_fp_result saved (← (__f32_to_uint64 src_f32)))))
                                  else
                                    (write_gpr_ref (os := 32) dst_gpr
                                      (← (evex_fp_result saved
                                          (zero_extend (m := 32) (← (__f32_to_uint32 src_f32)))))))
                              | .MP_F2 =>
                                (do
                                  let rm2 ← do (modrm_xrm_evex modrm pfx 8)
                                  let (_, saved) ← do (evex_begin_rc_xrm pfx rm2)
                                  let dst_gpr := (modrm_reg modrm pfx)
                                  let src_f64 ← (( do (decode_scalar_src (eb := 64) rm2) ) : SailM
                                    qword )
                                  if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                  then
                                    (write_gpr_ref (os := 64) dst_gpr
                                      (← (evex_fp_result saved (← (__f64_to_uint64 src_f64)))))
                                  else
                                    (write_gpr_ref (os := 32) dst_gpr
                                      (← (evex_fp_result saved
                                          (zero_extend (m := 32) (← (__f64_to_uint32 src_f64))))))))
                          | 122 =>
                            (do
                              let modrm ← do (fetch 1)
                              match mp with
                              | .MP_66 =>
                                (evex_convert
                                  (if (pfx.rex_w : Bool)
                                  then (CvtSame PU_CvtTPD2QQ)
                                  else (CvtWiden W3264_FT2I)) modrm pfx)
                              | .MP_F2 =>
                                (evex_convert
                                  (if (pfx.rex_w : Bool)
                                  then (CvtNarrow N6432_U2F)
                                  else (CvtSame PU_CvtUDQ2PS)) modrm pfx)
                              | .MP_F3 =>
                                (evex_convert
                                  (if (pfx.rex_w : Bool)
                                  then (CvtSame PU_CvtUQQ2PD)
                                  else (CvtWiden W3264_U2F)) modrm pfx)
                              | _ => (raise_UD ()))
                          | 123 =>
                            (do
                              let modrm ← do (fetch 1)
                              match mp with
                              | .MP_66 =>
                                (evex_convert
                                  (if (pfx.rex_w : Bool)
                                  then (CvtSame PU_CvtPD2QQ)
                                  else (CvtWiden W3264_F2I)) modrm pfx)
                              | .MP_F3 =>
                                (do
                                  let dst_xmm := (evex_reg_idx modrm pfx)
                                  let rm2 ← do
                                    (modrm_rm_evex modrm pfx
                                      (← do
                                        if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                        then (pure 8)
                                        else (pure 4)))
                                  let is_mem : Bool :=
                                    match rm2 with
                                    | .RM_mem _ => true
                                    | _ => false
                                  let (_, saved) ← do (evex_begin_rc pfx (! is_mem))
                                  let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) :
                                    SailM xmmword )
                                  let result_f32 ← (( do
                                    if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                    then (__uint64_to_f32 (← (read_rm_val (os := 64) rm2)))
                                    else (__uint32_to_f32 (← (read_rm_val (os := 32) rm2))) ) :
                                    SailM dword )
                                  let dst_val := src1
                                  let dst_val : (BitVec 128) :=
                                    (Sail.BitVec.updateSubrange dst_val 31 0 result_f32)
                                  (write_simd (vl := 128) dst_xmm
                                    (← (evex_fp_result saved dst_val))))
                              | .MP_F2 =>
                                (do
                                  let dst_xmm := (evex_reg_idx modrm pfx)
                                  let rm2 ← do
                                    (modrm_rm_evex modrm pfx
                                      (← do
                                        if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                        then (pure 8)
                                        else (pure 4)))
                                  let is_mem : Bool :=
                                    match rm2 with
                                    | .RM_mem _ => true
                                    | _ => false
                                  let (_, saved) ← do (evex_begin_rc pfx (! is_mem))
                                  let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) :
                                    SailM xmmword )
                                  let result_f64 ← (( do
                                    if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                    then (__uint64_to_f64 (← (read_rm_val (os := 64) rm2)))
                                    else (__uint32_to_f64 (← (read_rm_val (os := 32) rm2))) ) :
                                    SailM qword )
                                  let dst_val := src1
                                  let dst_val : (BitVec 128) :=
                                    (Sail.BitVec.updateSubrange dst_val 63 0 result_f64)
                                  (write_simd (vl := 128) dst_xmm
                                    (← (evex_fp_result saved dst_val))))
                              | _ => (raise_UD ()))
                          | 81 =>
                            (do
                              let (dst, src) ← do
                                (fetch_modrm_evex pfx (← (evex_fp_disp_n mp pfx)))
                              let (eff_ll, saved) ← do (evex_begin_rc_xrm pfx src)
                              let eb := (evex_elem pfx)
                              if (((mp == MP_F3) || (mp == MP_F2)) : Bool)
                              then
                                (do
                                  let a ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM
                                    xmmword )
                                  let lo ← (( do
                                    (fp_sqrt (← (evex_scalar_src (eb := eb) src pfx))) ) : SailM
                                    (BitVec eb) )
                                  (evex_write_scalar_fp saved dst
                                    ((Sail.BitVec.extractLsb a 127 eb) +++ lo) pfx eb))
                              else
                                (do
                                  let vl ← do (ll_to_vl eff_ll)
                                  let b ← do (evex_masked_src (vl := vl) src pfx eb)
                                  (evex_write_fp saved dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                                    (← (evex_packed_unop PU_FSqrt eb b pfx)))))
                          | 93 => (evex_fp_binop PB_FMin mp pfx)
                          | 94 => (evex_fp_binop PB_FDiv mp pfx)
                          | 95 => (evex_fp_binop PB_FMax mp pfx)
                          | 194 =>
                            (do
                              let modrm ← do (fetch 1)
                              let src ← do
                                (modrm_xrm_evex modrm pfx (← (evex_fp_disp_n mp pfx)))
                              (evex_compare (evex_elem pfx) ((mp == MP_F3) || (mp == MP_F2)) pfx
                                modrm src))
                          | 198 =>
                            (do
                              let modrm ← do (fetch 1)
                              let dst := (evex_reg_idx modrm pfx)
                              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                              let vl ← do (ll_to_vl pfx.evex_ll)
                              let imm ← do (fetch 1)
                              match mp with
                              | .MP_NONE =>
                                (do
                                  let mask ← do (evex_wmask pfx (Int.tdiv vl 32))
                                  (evex_write dst mask
                                    (avx_shufps (vl := vl)
                                      (← (read_simd (vl := vl) pfx.evex_vvvvv))
                                      (← (evex_bcast_src (vl := vl) src pfx 32)) imm)))
                              | .MP_66 =>
                                (do
                                  let mask ← do (evex_wmask pfx (Int.tdiv vl 64))
                                  (evex_write dst mask
                                    (avx_shufpd (vl := vl)
                                      (← (read_simd (vl := vl) pfx.evex_vvvvv))
                                      (← (evex_bcast_src (vl := vl) src pfx 64)) imm)))
                              | _ => (raise_UD ()))
                          | 230 =>
                            (do
                              let modrm ← do (fetch 1)
                              match mp with
                              | .MP_F3 =>
                                (evex_convert
                                  (if (pfx.rex_w : Bool)
                                  then (CvtSame PU_CvtQQ2PD)
                                  else (CvtWiden W3264_I2F)) modrm pfx)
                              | .MP_F2 => (evex_convert (CvtNarrow N6432_F2I) modrm pfx)
                              | .MP_66 => (evex_convert (CvtNarrow N6432_FT2I) modrm pfx)
                              | _ => (raise_UD ()))
                          | _ => (raise_UD ())))))))

