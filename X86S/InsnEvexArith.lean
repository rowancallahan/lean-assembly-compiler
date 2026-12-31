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
import X86S.InsnEvex
import X86S.InsnEvexInt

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
  List.elem eb [8, 16, 32, 64] -/
def avx_ptestm (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) (neg : (BitVec 1)) : (BitVec 64) := Id.run do
  let r : qword := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length b) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i eb)
      (BitVec.update r i ((is_nonzero ((velem_nat eb a i) &&& (velem_nat eb b i))) ^^^ neg))
  (pure loop_vars)

/-- Type quantifiers: vl : Nat, eb : Nat, List.elem vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def avx_vpmovm2 {vl : _} (eb : Nat) (k : (BitVec 64)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i eb)
      (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
        (sign_extend (m := (((((i *i eb) +i eb) -i 1) -i (i *i eb)) +i 1))
          (BitVec.join1 [(BitVec.access k i)])))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def avx_vpmov2m (eb : Nat) (src : (BitVec k_vl)) : (BitVec 64) := Id.run do
  let r : qword := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars := (BitVec.update r i (BitVec.access src (((i +i 1) *i eb) -i 1)))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧ List.elem eb [32, 64] -/
def avx_vpconflict (eb : Nat) (src : (BitVec k_vl)) : (BitVec k_vl) := Id.run do
  let result : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) eb) -i 1)
  let mut loop_vars := result
  for i in [loop_i_lower:loop_i_upper:1]i do
    let result := loop_vars
    loop_vars ← do
      let ilo := (i *i eb)
      let elem_i := (Sail.BitVec.extractLsb src ((ilo +i eb) -i 1) ilo)
      let mask : (BitVec eb) := (zeros (n := eb))
      let mask ← (( do
        let loop_j_lower := 0
        let loop_j_upper := ((Int.tdiv (Sail.BitVec.length src) eb) -i 1)
        let mut loop_vars_1 := mask
        for j in [loop_j_lower:loop_j_upper:1]i do
          let mask := loop_vars_1
          loop_vars_1 :=
            if ((j <b i) : Bool)
            then
              (let jlo := (j *i eb)
              (BitVec.update mask j
                (is_eq elem_i (Sail.BitVec.extractLsb src ((jlo +i eb) -i 1) jlo))))
            else mask
        (pure loop_vars_1) ) : Id (BitVec eb) )
      (pure (Sail.BitVec.updateSubrange result ((ilo +i eb) -i 1) ilo mask))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_vcvtne2ps2bf16 (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let n := (Int.tdiv (Sail.BitVec.length src2) 32)
  let r ← (( do
    let loop_i_lower := 0
    let loop_i_upper := (n -i 1)
    let mut loop_vars := r
    for i in [loop_i_lower:loop_i_upper:1]i do
      let r := loop_vars
      loop_vars :=
        (Sail.BitVec.updateSubrange r ((i *i 16) +i 15) (i *i 16)
          (convert_fp32_to_bf16 (velem_nat 32 src2 i)))
    (pure loop_vars) ) : Id (BitVec k_vl) )
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars_1 := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars_1
    loop_vars_1 :=
      let dlo := ((n *i 16) +i (i *i 16))
      (Sail.BitVec.updateSubrange r (dlo +i 15) dlo (convert_fp32_to_bf16 (velem_nat 32 src1 i)))
  (pure loop_vars_1)

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_vdpbf16ps (dst : (BitVec k_vl)) (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) 32) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 32)
      (pure (Sail.BitVec.updateSubrange r (lo +i 31) lo
          (← (__vdpbf16ps_elem (velem_nat 32 dst i) (velem_nat 32 src1 i) (velem_nat 32 src2 i)))))
  (pure loop_vars)

def avx_vpmultishiftqb_lane (ctrl : (BitVec 64)) (src : (BitVec 64)) : (BitVec 64) := Id.run do
  let r : qword := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 8)
      let shift : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb (velem_nat 8 ctrl i) 5 0))
      let byte_val : byte := (zeros (n := 8))
      let byte_val ← (( do
        let loop_b_lower := 0
        let loop_b_upper := 7
        let mut loop_vars_1 := byte_val
        for b in [loop_b_lower:loop_b_upper:1]i do
          let byte_val := loop_vars_1
          loop_vars_1 :=
            let bit_pos : Nat := (Int.tmod (shift +i b) 64)
            (BitVec.update byte_val b (BitVec.access src bit_pos))
        (pure loop_vars_1) ) : Id (BitVec 8) )
      (pure (Sail.BitVec.updateSubrange r (lo +i 7) lo byte_val))
  (pure loop_vars)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_vpmultishiftqb {vl : _} (ctrl : (BitVec vl)) (src : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 64) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 64)
      (Sail.BitVec.updateSubrange r (lo +i 63) lo
        (avx_vpmultishiftqb_lane (velem_nat 64 ctrl i) (velem_nat 64 src i)))
  (pure loop_vars)

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_evex_arith (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  match op with
  | op =>
    (do
      if (((op == 38) || (op == 39)) : Bool)
      then
        (do
          if (((bne mp MP_66) && (bne mp MP_F3)) : Bool)
          then (raise_UD ())
          else (pure ())
          let modrm ← do (fetch 1)
          let dst_k := (evex_kreg_dest modrm)
          let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
          let eb : Int :=
            if ((op == 38) : Bool)
            then (evex_elem_bw pfx)
            else (evex_elem pfx)
          let vl ← do (evex_vl pfx)
          let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
          let b ← do (evex_masked_src (vl := vl) src pfx eb)
          (write_kreg dst_k
            ((avx_ptestm eb a b (bool_to_bit (mp == MP_F3))) &&& (← (evex_kmask64 pfx)))))
      else
        (do
          match op with
          | 41 =>
            (do
              if ((mp == MP_F3) : Bool)
              then
                (do
                  let modrm ← do (fetch 1)
                  let dst_k : kreg_idx := (evex_kreg_dest modrm)
                  let xi ← do (xrm_reg (← (modrm_xrm_evex modrm pfx 1)))
                  let eb := (evex_elem_bw pfx)
                  let vl ← do (evex_vl pfx)
                  (write_kreg dst_k (avx_vpmov2m eb (← (read_simd (vl := vl) xi)))))
              else
                (do
                  if ((mp == MP_66) : Bool)
                  then (evex_exec_cmp_mask CMP_EQ 64 pfx)
                  else (raise_UD ())))
          | 55 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_cmp_mask CMP_GT 64 pfx))
          | 56 =>
            (do
              if ((mp == MP_66) : Bool)
              then (evex_exec_binop PB_MinS 8 pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then
                    (do
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let k_idx : kreg_idx := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                      let eb := (evex_elem pfx)
                      let vl ← do (evex_vl pfx)
                      (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                        (avx_vpmovm2 (vl := vl) eb (← (read_kreg k_idx)))))
                  else (raise_UD ())))
          | 57 =>
            (do
              if ((mp == MP_66) : Bool)
              then (evex_exec_binop PB_MinS (evex_elem pfx) pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then
                    (do
                      let modrm ← do (fetch 1)
                      let dst_k : kreg_idx := (evex_kreg_dest modrm)
                      let xi ← do (xrm_reg (← (modrm_xrm_evex modrm pfx 1)))
                      let eb := (evex_elem pfx)
                      let vl ← do (evex_vl pfx)
                      (write_kreg dst_k (avx_vpmov2m eb (← (read_simd (vl := vl) xi)))))
                  else (raise_UD ())))
          | 59 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MinU (evex_elem pfx) pfx))
          | 43 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let vl ← do (evex_vl pfx)
              let mask ← do (evex_wmask pfx (Int.tdiv vl 16))
              (evex_write dst mask
                (← (packed_pack PN_SatSU 32 16 (← (read_simd (vl := vl) pfx.evex_vvvvv))
                    (← (evex_bcast_src (vl := vl) src pfx 32))))))
          | 60 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MaxS 8 pfx))
          | 61 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MaxS (evex_elem pfx) pfx))
          | 62 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MaxU 16 pfx))
          | 63 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MaxU (evex_elem pfx) pfx))
          | 4 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Pmaddubsw 16 pfx))
          | 11 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MulHRS 16 pfx))
          | 40 =>
            (do
              if ((mp == MP_66) : Bool)
              then (evex_exec_binop PB_Pmuldq 64 pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then
                    (do
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let k_idx : kreg_idx := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                      let eb := (evex_elem_bw pfx)
                      let vl ← do (evex_vl pfx)
                      (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                        (avx_vpmovm2 (vl := vl) eb (← (read_kreg k_idx)))))
                  else (raise_UD ())))
          | 64 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MulLow (evex_elem pfx) pfx))
          | 28 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unop PU_Abs 8 pfx))
          | 29 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unop PU_Abs 16 pfx))
          | 30 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unop PU_Abs 32 pfx))
          | 31 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unop PU_Abs 64 pfx))
          | 16 =>
            (do
              if ((mp == MP_66) : Bool)
              then (evex_exec_binop PB_Srl 16 pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then
                    (do
                      let modrm ← do (fetch 1)
                      (evex_exec_narrow_store PN_SatU 16 8 modrm pfx))
                  else (raise_UD ())))
          | 17 =>
            (do
              if ((mp == MP_66) : Bool)
              then (evex_exec_binop PB_Sra 16 pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then
                    (do
                      let modrm ← do (fetch 1)
                      (evex_exec_narrow_store PN_SatU 32 8 modrm pfx))
                  else (raise_UD ())))
          | 18 =>
            (do
              if ((mp == MP_66) : Bool)
              then (evex_exec_binop PB_Sll 16 pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then
                    (do
                      let modrm ← do (fetch 1)
                      (evex_exec_narrow_store PN_SatU 64 8 modrm pfx))
                  else (raise_UD ())))
          | 19 =>
            (do
              if ((mp == MP_66) : Bool)
              then
                (do
                  if (pfx.rex_w : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let modrm ← do (fetch 1)
                  let dst := (evex_reg_idx modrm pfx)
                  let n : Nat :=
                    match pfx.evex_ll with
                    | 0 => 8
                    | 1 => 16
                    | _ => 32
                  let src ← do (modrm_xrm_evex modrm pfx n)
                  let vl ← do (ll_to_vl (evex_sae_ll pfx src))
                  let mask ← do (evex_wmask pfx (Int.tdiv vl 32))
                  let input ← do (evex_masked_src (vl := (Int.tdiv vl 2)) src pfx 16)
                  let (res, flags) ← do (avx_vcvtph2ps input (← (evex_kmask64 pfx)))
                  if ((! pfx.evex_b) : Bool)
                  then (report_simd_exceptions flags)
                  else (pure ())
                  (evex_write dst mask res))
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then
                    (do
                      let modrm ← do (fetch 1)
                      (evex_exec_narrow_store PN_SatU 32 16 modrm pfx))
                  else (raise_UD ())))
          | 20 =>
            (do
              if ((mp == MP_66) : Bool)
              then (evex_exec_binop PB_Ror (evex_elem pfx) pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then
                    (do
                      let modrm ← do (fetch 1)
                      (evex_exec_narrow_store PN_SatU 64 16 modrm pfx))
                  else (raise_UD ())))
          | 21 =>
            (do
              if ((mp == MP_66) : Bool)
              then (evex_exec_binop PB_Rol (evex_elem pfx) pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then
                    (do
                      let modrm ← do (fetch 1)
                      (evex_exec_narrow_store PN_SatU 64 32 modrm pfx))
                  else (raise_UD ())))
          | 32 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_SignExtend 8 16 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_SatS 16 8 modrm pfx)
                  else (raise_UD ())))
          | 33 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_SignExtend 8 32 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_SatS 32 8 modrm pfx)
                  else (raise_UD ())))
          | 34 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_SignExtend 8 64 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_SatS 64 8 modrm pfx)
                  else (raise_UD ())))
          | 35 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_SignExtend 16 32 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_SatS 32 16 modrm pfx)
                  else (raise_UD ())))
          | 36 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_SignExtend 16 64 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_SatS 64 16 modrm pfx)
                  else (raise_UD ())))
          | 37 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_SignExtend 32 64 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_SatS 64 32 modrm pfx)
                  else (raise_UD ())))
          | 48 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_ZeroExtend 8 16 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_Trunc 16 8 modrm pfx)
                  else (raise_UD ())))
          | 49 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_ZeroExtend 8 32 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_Trunc 32 8 modrm pfx)
                  else (raise_UD ())))
          | 50 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_ZeroExtend 8 64 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_Trunc 64 8 modrm pfx)
                  else (raise_UD ())))
          | 51 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_ZeroExtend 16 32 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_Trunc 32 16 modrm pfx)
                  else (raise_UD ())))
          | 52 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_ZeroExtend 16 64 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_Trunc 64 16 modrm pfx)
                  else (raise_UD ())))
          | 69 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Srl (evex_elem pfx) pfx))
          | 70 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Sra (evex_elem pfx) pfx))
          | 71 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Sll (evex_elem pfx) pfx))
          | 53 =>
            (do
              let modrm ← do (fetch 1)
              if ((mp == MP_66) : Bool)
              then (evex_exec_widen_load PW_ZeroExtend 32 64 modrm pfx)
              else
                (do
                  if ((mp == MP_F3) : Bool)
                  then (evex_exec_narrow_store PN_Trunc 64 32 modrm pfx)
                  else (raise_UD ())))
          | 112 =>
            (do
              if (((bne mp MP_66) || (! pfx.rex_w)) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let vl ← do (evex_vl pfx)
              let mask ← do (evex_wmask pfx (Int.tdiv vl 16))
              (evex_write dst mask
                (← (packed_ternop PT_FunnelShl 16 (← (read_simd (vl := vl) dst))
                    (← (read_simd (vl := vl) pfx.evex_vvvvv))
                    (← (evex_masked_src (vl := vl) src pfx 16))))))
          | 113 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_ternop_bcast PT_FunnelShl (evex_elem pfx) pfx))
          | 114 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              match mp with
              | .MP_66 =>
                (do
                  if ((! pfx.rex_w) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                  let vl ← do (evex_vl pfx)
                  let mask ← do (evex_wmask pfx (Int.tdiv vl 16))
                  (evex_write dst mask
                    (← (packed_ternop PT_FunnelShr 16 (← (read_simd (vl := vl) dst))
                        (← (read_simd (vl := vl) pfx.evex_vvvvv))
                        (← (evex_masked_src (vl := vl) src pfx 16))))))
              | .MP_F2 =>
                (do
                  if (pfx.rex_w : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                  let vl ← do (evex_vl pfx)
                  let mask ← do (evex_wmask pfx (Int.tdiv vl 16))
                  let s1 ← do (read_simd (vl := vl) pfx.evex_vvvvv)
                  let s2 ← do (evex_bcast_src (vl := vl) src pfx 32)
                  (evex_write dst mask (avx_vcvtne2ps2bf16 s1 s2)))
              | .MP_F3 =>
                (do
                  if (pfx.rex_w : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                  let vl ← do (evex_vl pfx)
                  let res ← do
                    (packed_narrow_unop PN_FP32toBF16 32 16
                      (← (evex_masked_src (vl := vl) src pfx 32)))
                  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32))) res))
              | _ => (raise_UD ()))
          | 115 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_ternop_bcast PT_FunnelShr (evex_elem pfx) pfx))
          | 131 =>
            (do
              if (((bne mp MP_66) || (! pfx.rex_w)) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let vl ← do (evex_vl pfx)
              let mask ← do (evex_wmask pfx (Int.tdiv vl 8))
              (evex_write dst mask
                (avx_vpmultishiftqb (vl := vl) (← (read_simd (vl := vl) pfx.evex_vvvvv))
                  (← (evex_bcast_src (vl := vl) src pfx 64)))))
          | 68 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unop PU_Lzcnt (evex_elem pfx) pfx))
          | 80 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_ternop_bcast PT_DPBusd 32 pfx))
          | 81 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_ternop_bcast PT_DPBusds 32 pfx))
          | 82 =>
            (do
              if ((mp == MP_66) : Bool)
              then (evex_exec_ternop_bcast PT_DPWssd 32 pfx)
              else
                (do
                  if (((mp == MP_F3) && (! pfx.rex_w)) : Bool)
                  then
                    (do
                      let (dst, src) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
                      let vl ← do (evex_vl pfx)
                      let c ← do (evex_masked_src (vl := vl) src pfx 32)
                      (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32)))
                        (← (avx_vdpbf16ps (← (read_simd (vl := vl) dst))
                            (← (read_simd (vl := vl) pfx.evex_vvvvv)) c))))
                  else (raise_UD ())))
          | 83 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_ternop_bcast PT_DPWssds 32 pfx))
          | 84 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unop PU_Popcnt (evex_elem_bw pfx) pfx))
          | 85 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unop PU_Popcnt (evex_elem pfx) pfx))
          | 196 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let eb := (evex_elem pfx)
              let vl ← do (evex_vl pfx)
              let mask ← do (evex_wmask pfx (Int.tdiv vl eb))
              let bcast_src ← do (evex_bcast_src (vl := vl) src pfx eb)
              (evex_write dst mask (avx_vpconflict eb bcast_src)))
          | 102 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let vl ← do (evex_vl pfx)
              let src1 ← do (read_simd (vl := vl) pfx.evex_vvvvv)
              let eb := (evex_elem_bw pfx)
              let src2 ← do (evex_masked_src (vl := vl) src pfx eb)
              (write_simd (vl := vl) dst
                (apply_writemask (← (evex_wmask pfx (Int.tdiv vl eb))) src2 src1)))
          | 104 =>
            (do
              if ((bne mp MP_F2) : Bool)
              then (raise_UD ())
              else (pure ())
              if (((pfx.evex_aaa != 0) || (pfx.evex_z == 1#1)) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let eb := (evex_elem pfx)
              let vl ← do (evex_vl pfx)
              let base : Nat := (2 *i (Int.tdiv (evex_kreg_dest modrm) 2))
              let (m1, m2) ← do
                (pure (vp2intersect eb (← (read_simd (vl := vl) pfx.evex_vvvvv))
                    (← (evex_bcast_src (vl := vl) src pfx eb))))
              (write_kreg base m1)
              (write_kreg (base +i 1) m2))
          | _ => (raise_UD ())))

