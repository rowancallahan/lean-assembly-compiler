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
import X86S.InsnSseInt
import X86S.InsnVex
import X86S.InsnVexImm
import X86S.InsnEvex
import X86S.InsnEvexFp
import X86S.InsnEvexFp16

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

/-- Type quantifiers: pred : Nat, k_n : Nat, 0 < k_n ∧ k_n ≤ 64, 0 ≤ pred ∧ pred ≤ 7 -/
def cmp_u_pred (a : (BitVec k_n)) (b : (BitVec k_n)) (pred : Nat) : (BitVec 1) :=
  let eq : (BitVec 1) := (is_eq a b)
  let lt : (BitVec 1) := (is_gt_u b a)
  match pred with
  | 0 => eq
  | 1 => lt
  | 2 => (eq ||| lt)
  | 3 => 0#1
  | 4 => (Complement.complement eq)
  | 5 => (Complement.complement lt)
  | 6 => ((Complement.complement eq) &&& (Complement.complement lt))
  | _ => 1#1

/-- Type quantifiers: pred : Nat, k_n : Nat, 0 < k_n ∧ k_n ≤ 64, 0 ≤ pred ∧ pred ≤ 7 -/
def cmp_s_pred (a : (BitVec k_n)) (b : (BitVec k_n)) (pred : Nat) : (BitVec 1) :=
  let eq : (BitVec 1) := (is_eq a b)
  let lt : (BitVec 1) := (is_gt b a)
  match pred with
  | 0 => eq
  | 1 => lt
  | 2 => (eq ||| lt)
  | 3 => 0#1
  | 4 => (Complement.complement eq)
  | 5 => (Complement.complement lt)
  | 6 => ((Complement.complement eq) &&& (Complement.complement lt))
  | _ => 1#1

/-- Type quantifiers: pred : Nat, k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64], 0 ≤ pred ∧ pred ≤ 7 -/
def avx_pcmp_u (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) (pred : Nat) : (BitVec 64) := Id.run do
  let r : qword := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length b) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars := (BitVec.update r i (cmp_u_pred (velem_nat eb a i) (velem_nat eb b i) pred))
  (pure loop_vars)

/-- Type quantifiers: pred : Nat, k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64], 0 ≤ pred ∧ pred ≤ 7 -/
def avx_pcmp_s (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) (pred : Nat) : (BitVec 64) := Id.run do
  let r : qword := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length b) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars := (BitVec.update r i (cmp_s_pred (velem_nat eb a i) (velem_nat eb b i) pred))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def vpternlog (a : (BitVec k_vl)) (b : (BitVec k_vl)) (c : (BitVec k_vl)) (imm : (BitVec 8)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length c)))
  let loop_i_lower := 0
  let loop_i_upper := ((Sail.BitVec.length r) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let idx : Nat :=
        (BitVec.toNatInt ((BitVec.access a i) +++ ((BitVec.access b i) +++ (BitVec.access c i))))
      (BitVec.update r i (BitVec.access imm idx))
  (pure loop_vars)

def avx_vpermq_imm_256 (src : (BitVec 256)) (imm : (BitVec 8)) : (BitVec 256) := Id.run do
  let r : ymmword := (zeros (n := 256))
  let loop_i_lower := 0
  let loop_i_upper := 3
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm ((i *i 2) +i 1) (i *i 2)))
      let dst_lo : Nat := (i *i 64)
      let src_lo : Nat := (sel *i 64)
      (Sail.BitVec.updateSubrange r (dst_lo +i 63) dst_lo
        (Sail.BitVec.extractLsb src (src_lo +i 63) src_lo))
  (pure loop_vars)

def avx_vpermq_imm_512 (src : (BitVec 512)) (imm : (BitVec 8)) : (BitVec 512) :=
  let lo_half : ymmword := (avx_vpermq_imm_256 (Sail.BitVec.extractLsb src 255 0) imm)
  let hi_half : ymmword := (avx_vpermq_imm_256 (Sail.BitVec.extractLsb src 511 256) imm)
  (hi_half +++ lo_half)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧ List.elem eb [32, 64] -/
def avx_valign (eb : Nat) (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (imm : (BitVec 8)) : (BitVec k_vl) :=
  let n_elems := (Int.tdiv (Sail.BitVec.length src2) eb)
  let shift := (Int.tmod (BitVec.toNatInt imm) n_elems)
  (Sail.BitVec.extractLsb (shiftr (src1 +++ src2) (shift *i eb)) ((Sail.BitVec.length src2) -i 1) 0)

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_palignr (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (imm : (BitVec 8)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_lane_lower := 0
  let loop_lane_upper := ((Int.tdiv (Sail.BitVec.length src2) 128) -i 1)
  let mut loop_vars := r
  for lane in [loop_lane_lower:loop_lane_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (lane *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (avx_palignr_128 (velem_nat 128 src1 lane) (velem_nat 128 src2 lane) imm))
  (pure loop_vars)

def avx_shuf_f32x4_256 (src1 : (BitVec 256)) (src2 : (BitVec 256)) (imm : (BitVec 8)) : (BitVec 256) :=
  let s0 : Nat := (BitVec.toNatInt (BitVec.access imm 0))
  let s1 : Nat := (BitVec.toNatInt (BitVec.access imm 1))
  let lane0 : xmmword := (velem_nat 128 src1 s0)
  let lane1 : xmmword := (velem_nat 128 src2 s1)
  (lane1 +++ lane0)

def avx_shuf_f32x4_512 (src1 : (BitVec 512)) (src2 : (BitVec 512)) (imm : (BitVec 8)) : (BitVec 512) :=
  let s0 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
  let s1 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 3 2))
  let s2 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 5 4))
  let s3 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 7 6))
  let lane0 := (velem_nat 128 src1 s0)
  let lane1 := (velem_nat 128 src1 s1)
  let lane2 := (velem_nat 128 src2 s2)
  let lane3 := (velem_nat 128 src2 s3)
  (lane3 +++ (lane2 +++ (lane1 +++ lane0)))

/-- Type quantifiers: elem : Nat, nbytes : Nat, aaa : Nat, 0 ≤ aaa ∧ aaa ≤ 7, List.elem nbytes
  [16, 32], List.elem elem [4, 8] -/
def evex_extract_store (m : MemRef) (data : (BitVec 512)) (aaa : Nat) (nbytes : Nat) (elem : Nat) : SailM Unit := do
  (check_crossing_pages (← (seg_linear_write m nbytes)) nbytes PT_Write)
  (evex_masked_mem_store m data aaa nbytes elem)

/-- Type quantifiers: i : Nat, 0 ≤ i ∧ i ≤ 15 -/
def xmm_byte (v : (BitVec 128)) (i : Nat) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v ((i *i 8) +i 7) (i *i 8))

def avx_vdbpsadbw_128 (src1 : (BitVec 128)) (src2 : (BitVec 128)) (imm : (BitVec 8)) : (BitVec 128) := Id.run do
  let tmp1 : xmmword := (zeros (n := 128))
  let tmp1 ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 3
    let mut loop_vars := tmp1
    for i in [loop_i_lower:loop_i_upper:1]i do
      let tmp1 := loop_vars
      loop_vars :=
        let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm ((2 *i i) +i 1) (2 *i i)))
        (Sail.BitVec.updateSubrange tmp1 (((i +i 1) *i 32) -i 1) (i *i 32)
          (Sail.BitVec.extractLsb src2 (((sel +i 1) *i 32) -i 1) (sel *i 32)))
    (pure loop_vars) ) : Id (BitVec 128) )
  let result : xmmword := (zeros (n := 128))
  let loop_blk_lower := 0
  let loop_blk_upper := 1
  let mut loop_vars_1 := result
  for blk in [loop_blk_lower:loop_blk_upper:1]i do
    let result := loop_vars_1
    loop_vars_1 ← do
      let bb : Nat := (blk *i 8)
      let loop_w_lower := 0
      let loop_w_upper := 3
      let mut loop_vars_2 := result
      for w in [loop_w_lower:loop_w_upper:1]i do
        let result := loop_vars_2
        loop_vars_2 ← do
          let s1_base : Nat := (bb +i ((Int.tdiv w 2) *i 4))
          let t1_base : Nat := (bb +i w)
          let sad : Int := 0
          let sad ← (( do
            let loop_k_lower := 0
            let loop_k_upper := 3
            let mut loop_vars_3 := sad
            for k in [loop_k_lower:loop_k_upper:1]i do
              let sad := loop_vars_3
              loop_vars_3 :=
                (sad +i (abs_diff (xmm_byte src1 (s1_base +i k)) (xmm_byte tmp1 (t1_base +i k))))
            (pure loop_vars_3) ) : Id Int )
          let wrd : word := (get_slice_int 16 sad 0)
          let dst_bit : Nat := (((blk *i 4) +i w) *i 16)
          (pure (Sail.BitVec.updateSubrange result (dst_bit +i 15) dst_bit wrd))
      (pure loop_vars_2)
  (pure loop_vars_1)

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_vdbpsadbw (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (imm : (BitVec 8)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_lane_lower := 0
  let loop_lane_upper := ((Int.tdiv (Sail.BitVec.length src2) 128) -i 1)
  let mut loop_vars := r
  for lane in [loop_lane_lower:loop_lane_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (lane *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (avx_vdbpsadbw_128 (velem_nat 128 src1 lane) (velem_nat 128 src2 lane) imm))
  (pure loop_vars)

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [32, 64] -/
def avx_range_key (v : (BitVec k_eb)) (by_magnitude : (BitVec 1)) : (BitVec k_eb) :=
  let sign := (BitVec.access v ((Sail.BitVec.length v) -i 1))
  let mask : (BitVec (k_eb - 1)) := (sign_extend (m := ((Sail.BitVec.length v) -i 1)) sign)
  (blend (v ^^^ (1#1 +++ mask))
    ((Sail.BitVec.extractLsb v ((Sail.BitVec.length v) -i 2) 0) +++ (Complement.complement sign))
    by_magnitude)

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [32, 64] -/
def avx_range_elem (a : (BitVec k_eb)) (b : (BitVec k_eb)) (imm : (BitVec 8)) : SailM (BitVec k_eb) := do
  let daz ← do (pure (BitVec.access (← (__stmxcsr ())) 6))
  let snan_a := (fpclass_elem a 0x80#8)
  let invalid := (snan_a ||| (fpclass_elem b 0x80#8))
  let qnan_a := (fpclass_elem a 0x01#8)
  let qnan_b := (fpclass_elem b 0x01#8)
  let den_a := (fpclass_elem a 0x20#8)
  let den_b := (fpclass_elem b 0x20#8)
  let denormal :=
    ((den_a ||| den_b) &&& (Complement.complement (daz ||| (invalid ||| (qnan_a ||| qnan_b)))))
  (__put_fp_flags (0b0000#4 +++ (denormal +++ invalid)))
  let src1 :=
    (blend a
      ((BitVec.access a ((Sail.BitVec.length b) -i 1)) +++ (zeros
          (n := ((Sail.BitVec.length b) -i 1)))) (daz &&& den_a))
  let src2 :=
    (blend b
      ((BitVec.access b ((Sail.BitVec.length src1) -i 1)) +++ (zeros
          (n := ((Sail.BitVec.length src1) -i 1)))) (daz &&& den_b))
  let gt :=
    (is_gt_u (avx_range_key src1 (BitVec.access imm 1)) (avx_range_key src2 (BitVec.access imm 1)))
  let select_b := ((Complement.complement qnan_b) &&& (qnan_a ||| ((BitVec.access imm 0) ^^^ gt)))
  let tmp := (blend src1 src2 select_b)
  let result : (BitVec k_eb) :=
    match (BitVec.toNatInt (Sail.BitVec.extractLsb imm 3 2)) with
    | 0 =>
      ((BitVec.access src1 ((Sail.BitVec.length tmp) -i 1)) +++ (Sail.BitVec.extractLsb tmp
          ((Sail.BitVec.length tmp) -i 2) 0))
    | 1 => tmp
    | 2 => (0#1 +++ (Sail.BitVec.extractLsb tmp ((Sail.BitVec.length tmp) -i 2) 0))
    | _ => (1#1 +++ (Sail.BitVec.extractLsb tmp ((Sail.BitVec.length tmp) -i 2) 0))
  let quiet : (BitVec k_eb) :=
    if (((Sail.BitVec.length tmp) == 32) : Bool)
    then 0x00400000#32
    else 0x0008000000000000#64
  (pure (blend result ((blend b a snan_a) ||| quiet) invalid))

def undefined_EvexFpImm (_ : Unit) : SailM EvexFpImm := do
  (internal_pick [E_RndScale, E_GetMant, E_Reduce, E_Fixup, E_Range])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 4 -/
def EvexFpImm_of_num (arg_ : Nat) : EvexFpImm :=
  match arg_ with
  | 0 => E_RndScale
  | 1 => E_GetMant
  | 2 => E_Reduce
  | 3 => E_Fixup
  | _ => E_Range

def num_of_EvexFpImm (arg_ : EvexFpImm) : Int :=
  match arg_ with
  | .E_RndScale => 0
  | .E_GetMant => 1
  | .E_Reduce => 2
  | .E_Fixup => 3
  | .E_Range => 4

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [16, 32, 64] -/
def evex_fp_imm_elem (op : EvexFpImm) (dst : (BitVec k_eb)) (a : (BitVec k_eb)) (b : (BitVec k_eb)) (imm : (BitVec 8)) : SailM (BitVec k_eb) := do
  match op with
  | .E_RndScale => (fp_rndscale b imm)
  | .E_GetMant => (fp_getmant b imm)
  | .E_Reduce => (fp_reduce b imm)
  | .E_Fixup => (fp_fixupimm dst a b imm)
  | .E_Range =>
    (do
      if (((Sail.BitVec.length dst) == 16) : Bool)
      then (unreachable ())
      else (avx_range_elem a b imm))

/-- Type quantifiers: k_ex1350571_ : Bool -/
def evex_exec_fp_imm (op : EvexFpImm) (scalar : Bool) (pfx : Prefixes) : SailM Unit := do
  let eb :=
    (if (((get_mandatory_prefix pfx) == MP_NONE) : Bool)
    then 16
    else (evex_elem pfx) : Int)
  let disp_n ← do
    if (scalar : Bool)
    then (pure (Int.tdiv eb 8))
    else
      (do
        if ((eb == 16) : Bool)
        then (evex_full_disp_n_fp16 pfx)
        else (evex_full_disp_n pfx))
  let (dst, src) ← do (fetch_modrm_evex pfx disp_n)
  let imm ← do (fetch 1)
  let saved ← do (evex_begin_sae pfx src)
  if (scalar : Bool)
  then
    (do
      let a ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
      let lo ← (( do
        (evex_fp_imm_elem op (Sail.BitVec.extractLsb (← (read_simd (vl := 128) dst)) (eb -i 1) 0)
          (Sail.BitVec.extractLsb a (eb -i 1) 0) (← (evex_scalar_src (eb := eb) src pfx)) imm) ) :
        SailM (BitVec eb) )
      (evex_write_scalar_fp saved dst ((Sail.BitVec.extractLsb a 127 eb) +++ lo) pfx eb))
  else
    (do
      let vl ← do (ll_to_vl (evex_sae_ll pfx src))
      let mask ← do (evex_wmask pfx (Int.tdiv vl eb))
      let old ← do (read_simd (vl := vl) dst)
      let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
      let b ← do (evex_masked_src (vl := vl) src pfx eb)
      let r : (BitVec vl) := (zeros (n := vl))
      let flags : (BitVec 6) := (zeros (n := 6))
      let (flags, r) ← (( do
        let loop_i_lower := 0
        let loop_i_upper := ((Int.tdiv vl eb) -i 1)
        let mut loop_vars := (flags, r)
        for i in [loop_i_lower:loop_i_upper:1]i do
          let (flags, r) := loop_vars
          loop_vars ← do
            let lo := (i *i eb)
            let r ←
              (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
                  (← (evex_fp_imm_elem op (velem_nat eb old i) (velem_nat eb a i)
                      (velem_nat eb b i) imm))))
            let flags ← (pure (flags ||| (← (evex_lane_flags (BitVec.access mask.bits i)))))
            (pure (flags, r))
        (pure loop_vars) ) : SailM ((BitVec 6) × (BitVec vl)) )
      (__put_fp_flags flags)
      (evex_write_fp saved dst mask r))

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_vpclmulqdq (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (imm8 : (BitVec 8)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_lane_lower := 0
  let loop_lane_upper := ((Int.tdiv (Sail.BitVec.length src2) 128) -i 1)
  let mut loop_vars := r
  for lane in [loop_lane_lower:loop_lane_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (lane *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (pclmulqdq_lane (velem_nat 128 src1 lane) (velem_nat 128 src2 lane) imm8))
  (pure loop_vars)

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_evex_imm (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  match op with
  | op =>
    (do
      if (((op == 0) || (op == 1)) : Bool)
      then
        (do
          if (((bne mp MP_66) || (! pfx.vex_w)) : Bool)
          then (raise_UD ())
          else (pure ())
          let modrm ← do (fetch 1)
          let dst := (evex_reg_idx modrm pfx)
          let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
          let imm ← do (fetch 1)
          match pfx.evex_ll with
          | 1 =>
            (evex_write dst (← (evex_wmask pfx 4))
              (avx_vpermq_imm_256 (← (evex_bcast_src (vl := 256) src pfx 64)) imm))
          | 2 =>
            (evex_write dst (← (evex_wmask pfx 8))
              (avx_vpermq_imm_512 (← (evex_bcast_src (vl := 512) src pfx 64)) imm))
          | _ => (raise_UD ()))
      else
        (do
          match op with
          | 3 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let imm ← do (fetch 1)
              let eb := (evex_elem pfx)
              let vl ← do (evex_vl pfx)
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                (avx_valign eb (← (read_simd (vl := vl) pfx.evex_vvvvv))
                  (← (evex_bcast_src (vl := vl) src pfx eb)) imm)))
          | 4 =>
            (do
              if (((bne mp MP_66) || pfx.vex_w) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let imm ← do (fetch 1)
              let vl ← do (evex_vl pfx)
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32)))
                (packed_lane_imm_op PLI_Pshufd (← (evex_bcast_src (vl := vl) src pfx 32)) imm)))
          | 5 =>
            (do
              if (((bne mp MP_66) || (! pfx.vex_w)) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let imm ← do (fetch 1)
              let vl ← do (evex_vl pfx)
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 64)))
                (avx_vpermilpd_imm (← (evex_bcast_src (vl := vl) src pfx 64)) imm)))
          | 15 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let imm ← do (fetch 1)
              let vl ← do (evex_vl pfx)
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 8)))
                (avx_palignr (← (read_simd (vl := vl) pfx.evex_vvvvv))
                  (← (evex_src (vl := vl) src)) imm)))
          | 20 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let dest ← do (modrm_rm_evex modrm pfx 1)
              let imm ← do (fetch 1)
              let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 3 0))
              let src_xmm ← (( do (read_simd (vl := 128) src) ) : SailM xmmword )
              let extracted_byte : byte := (velem_nat 8 src_xmm sel)
              match dest with
              | .RM_reg r => (write_gpr_ref (os := 32) r (zero_extend (m := 32) extracted_byte))
              | .RM_mem m => (write_memref_val (os := 8) m extracted_byte))
          | 21 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let dest ← do (modrm_rm_evex modrm pfx 2)
              let imm ← do (fetch 1)
              let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 2 0))
              let src_xmm ← (( do (read_simd (vl := 128) src) ) : SailM xmmword )
              let extracted_word : word := (velem_nat 16 src_xmm sel)
              match dest with
              | .RM_reg r => (write_gpr_ref (os := 32) r (zero_extend (m := 32) extracted_word))
              | .RM_mem m => (write_memref_val (os := 16) m extracted_word))
          | 22 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let src_xmm ← (( do (read_simd (vl := 128) src) ) : SailM xmmword )
              if (((← (vex_gpr_size pfx)) == 64) : Bool)
              then
                (do
                  let dest ← do (modrm_rm_evex modrm pfx 8)
                  let imm ← do (fetch 1)
                  let sel : Nat := (BitVec.toNatInt (BitVec.access imm 0))
                  let extracted : qword := (velem_nat 64 src_xmm sel)
                  match dest with
                  | .RM_reg r => (write_gpr_ref (os := 64) r extracted)
                  | .RM_mem m => (write_memref_val (os := 64) m extracted))
              else
                (do
                  let dest ← do (modrm_rm_evex modrm pfx 4)
                  let imm ← do (fetch 1)
                  let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
                  let extracted : dword := (velem_nat 32 src_xmm sel)
                  match dest with
                  | .RM_reg r => (write_gpr_ref (os := 32) r extracted)
                  | .RM_mem m => (write_memref_val (os := 32) m extracted)))
          | 23 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let dest ← do (modrm_rm_evex modrm pfx 4)
              let imm ← do (fetch 1)
              let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
              let src_xmm ← (( do (read_simd (vl := 128) src) ) : SailM xmmword )
              let extracted : dword := (velem_nat 32 src_xmm sel)
              match dest with
              | .RM_reg r => (write_gpr_ref (os := 32) r extracted)
              | .RM_mem m => (write_memref_val (os := 32) m extracted))
          | 24 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx 16)
              let imm ← do (fetch 1)
              let src2 ← (( do (vinsert_src (n := 128) src) ) : SailM xmmword )
              match pfx.evex_ll with
              | 1 =>
                (do
                  let result ← do (read_simd (vl := 256) pfx.evex_vvvvv)
                  let result : (BitVec 256) :=
                    if (((BitVec.access imm 0) == 0#1) : Bool)
                    then (Sail.BitVec.updateSubrange result 127 0 src2)
                    else (Sail.BitVec.updateSubrange result 255 128 src2)
                  if (pfx.vex_w : Bool)
                  then (evex_write dst (← (evex_wmask pfx 4)) result)
                  else (evex_write dst (← (evex_wmask pfx 8)) result))
              | 2 =>
                (do
                  let result ← do (pure (GetElem?.getElem! (← readReg ZMM) pfx.evex_vvvvv))
                  let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
                  let result : (BitVec 512) :=
                    match sel with
                    | 0 => (Sail.BitVec.updateSubrange result 127 0 src2)
                    | 1 => (Sail.BitVec.updateSubrange result 255 128 src2)
                    | 2 => (Sail.BitVec.updateSubrange result 383 256 src2)
                    | _ => (Sail.BitVec.updateSubrange result 511 384 src2)
                  if (pfx.vex_w : Bool)
                  then (evex_write dst (← (evex_wmask pfx 8)) result)
                  else (evex_write dst (← (evex_wmask pfx 16)) result))
              | _ => (raise_UD ()))
          | 25 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let dest ← do (modrm_xrm_evex modrm pfx 16)
              let imm ← do (fetch 1)
              match pfx.evex_ll with
              | 1 =>
                (do
                  let src_ymm ← do (read_simd (vl := 256) src)
                  let extracted : xmmword :=
                    (Sail.BitVec.extractLsb
                      (shiftr src_ymm
                        ((BitVec.toNatInt
                            ((zero_extend (m := 1) (BitVec.access imm 0)) : (BitVec 1))) *i 128))
                      127 0)
                  match dest with
                  | .XRM_reg xi =>
                    (do
                      if (pfx.vex_w : Bool)
                      then (evex_write xi (← (evex_wmask pfx 2)) extracted)
                      else (evex_write xi (← (evex_wmask pfx 4)) extracted))
                  | .XRM_mem m =>
                    (do
                      let elem : Int :=
                        if (pfx.vex_w : Bool)
                        then 8
                        else 4
                      (evex_extract_store m (zero_extend (m := 512) extracted) pfx.evex_aaa 16 elem)))
              | 2 =>
                (do
                  let src_zmm ← do (pure (GetElem?.getElem! (← readReg ZMM) src))
                  let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
                  let extracted : xmmword :=
                    match sel with
                    | 0 => (Sail.BitVec.extractLsb src_zmm 127 0)
                    | 1 => (Sail.BitVec.extractLsb src_zmm 255 128)
                    | 2 => (Sail.BitVec.extractLsb src_zmm 383 256)
                    | _ => (Sail.BitVec.extractLsb src_zmm 511 384)
                  match dest with
                  | .XRM_reg xi =>
                    (do
                      if (pfx.vex_w : Bool)
                      then (evex_write xi (← (evex_wmask pfx 2)) extracted)
                      else (evex_write xi (← (evex_wmask pfx 4)) extracted))
                  | .XRM_mem m =>
                    (do
                      let elem : Int :=
                        if (pfx.vex_w : Bool)
                        then 8
                        else 4
                      (evex_extract_store m (zero_extend (m := 512) extracted) pfx.evex_aaa 16 elem)))
              | _ => (raise_UD ()))
          | 26 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx 32)
              let imm ← do (fetch 1)
              let src2 ← (( do (vinsert_src (n := 256) src) ) : SailM ymmword )
              match pfx.evex_ll with
              | 2 =>
                (do
                  let result ← do (pure (GetElem?.getElem! (← readReg ZMM) pfx.evex_vvvvv))
                  let result : (BitVec 512) :=
                    if (((BitVec.access imm 0) == 0#1) : Bool)
                    then (Sail.BitVec.updateSubrange result 255 0 src2)
                    else (Sail.BitVec.updateSubrange result 511 256 src2)
                  if (pfx.vex_w : Bool)
                  then (evex_write dst (← (evex_wmask pfx 8)) result)
                  else (evex_write dst (← (evex_wmask pfx 16)) result))
              | _ => (raise_UD ()))
          | 27 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let dest ← do (modrm_xrm_evex modrm pfx 32)
              let imm ← do (fetch 1)
              match pfx.evex_ll with
              | 2 =>
                (do
                  let src_zmm ← do (pure (GetElem?.getElem! (← readReg ZMM) src))
                  let extracted : ymmword :=
                    (Sail.BitVec.extractLsb
                      (shiftr src_zmm
                        ((BitVec.toNatInt
                            ((zero_extend (m := 1) (BitVec.access imm 0)) : (BitVec 1))) *i 256))
                      255 0)
                  match dest with
                  | .XRM_reg xi =>
                    (do
                      if (pfx.vex_w : Bool)
                      then (evex_write xi (← (evex_wmask pfx 4)) extracted)
                      else (evex_write xi (← (evex_wmask pfx 8)) extracted))
                  | .XRM_mem m =>
                    (do
                      let elem : Int :=
                        if (pfx.vex_w : Bool)
                        then 8
                        else 4
                      (evex_extract_store m (zero_extend (m := 512) extracted) pfx.evex_aaa 32 elem)))
              | _ => (raise_UD ()))
          | 29 =>
            (do
              if (((bne mp MP_66) || pfx.rex_w) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src := (evex_reg_idx modrm pfx)
              let n : Nat :=
                match pfx.evex_ll with
                | 0 => 8
                | 1 => 16
                | _ => 32
              let dest ← do (modrm_xrm_evex modrm pfx n)
              let imm ← do (fetch 1)
              let rc ← (( do
                if (((BitVec.access imm 2) == 0#1) : Bool)
                then (pure (Sail.BitVec.extractLsb imm 1 0))
                else (pure (Sail.BitVec.extractLsb (← (__stmxcsr ())) 14 13)) ) : SailM (BitVec 2)
                )
              let vl ← do (ll_to_vl (evex_sae_ll pfx dest))
              (check_vcvtps2ph_store dest (Int.tdiv vl 16) pfx.evex_aaa)
              let (res, flags) ← do
                (avx_vcvtps2ph (← (read_simd (vl := vl) src)) rc (← (evex_kmask64 pfx)))
              if ((! pfx.evex_b) : Bool)
              then (report_simd_exceptions flags)
              else (pure ())
              (evex_write_rm dest pfx (← (evex_wmask pfx (Int.tdiv vl 32))) res))
          | op =>
            (do
              if (((op == 30) || ((op == 31) || ((op == 62) || (op == 63)))) : Bool)
              then
                (do
                  if ((bne mp MP_66) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let modrm ← do (fetch 1)
                  let dst_k := (evex_kreg_dest modrm)
                  let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                  let imm ← do (fetch 1)
                  let pred : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 2 0))
                  let eb : Int :=
                    if (((op == 62) || (op == 63)) : Bool)
                    then (evex_elem_bw pfx)
                    else (evex_elem pfx)
                  let vl ← do (evex_vl pfx)
                  let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
                  let b ← do (evex_masked_src (vl := vl) src pfx eb)
                  let k : qword :=
                    if (((op == 30) || (op == 62)) : Bool)
                    then (avx_pcmp_u eb a b pred)
                    else (avx_pcmp_s eb a b pred)
                  (write_kreg dst_k (k &&& (← (evex_kmask64 pfx)))))
              else
                (do
                  match op with
                  | 37 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let (dst, src) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
                      let imm ← do (fetch 1)
                      let vl ← do (evex_vl pfx)
                      let eb := (evex_elem pfx)
                      let a ← do (read_simd (vl := vl) dst)
                      let b ← do (read_simd (vl := vl) pfx.evex_vvvvv)
                      let c ← do (evex_masked_src (vl := vl) src pfx eb)
                      (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb))) (vpternlog a b c imm)))
                  | 32 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do (modrm_rm_evex modrm pfx 1)
                      let imm ← do (fetch 1)
                      let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
                      (write_simd (vl := 128) dst
                        (← (pinsrb_result src1 src
                            (BitVec.toNatInt (Sail.BitVec.extractLsb imm 3 0))))))
                  | 33 =>
                    (do
                      if (((bne mp MP_66) || pfx.vex_w) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do (modrm_xrm_evex modrm pfx 4)
                      let imm ← do (fetch 1)
                      let src_float ← (( do
                        match src with
                        | .XRM_reg xi =>
                          (do
                            let src_xmm ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
                            let count_s : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 7 6))
                            let slo : Nat := (count_s *i 32)
                            (pure (Sail.BitVec.extractLsb src_xmm (slo +i 31) slo)))
                        | .XRM_mem m => (read_memref_val (os := 32) m) ) : SailM dword )
                      let count_d : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 5 4))
                      let dlo : Nat := (count_d *i 32)
                      let result ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword
                        )
                      let result : xmmword :=
                        (Sail.BitVec.updateSubrange result (dlo +i 31) dlo src_float)
                      let result : xmmword :=
                        (Sail.BitVec.updateSubrange result 31 0
                          ((Sail.BitVec.extractLsb result 31 0) &&& (sign_extend
                              (m := ((31 -i 0) +i 1)) (Complement.complement (BitVec.access imm 0)))))
                      let result : xmmword :=
                        (Sail.BitVec.updateSubrange result 63 32
                          ((Sail.BitVec.extractLsb result 63 32) &&& (sign_extend
                              (m := ((63 -i 32) +i 1)) (Complement.complement (BitVec.access imm 1)))))
                      let result : xmmword :=
                        (Sail.BitVec.updateSubrange result 95 64
                          ((Sail.BitVec.extractLsb result 95 64) &&& (sign_extend
                              (m := ((95 -i 64) +i 1)) (Complement.complement (BitVec.access imm 2)))))
                      let result : xmmword :=
                        (Sail.BitVec.updateSubrange result 127 96
                          ((Sail.BitVec.extractLsb result 127 96) &&& (sign_extend
                              (m := ((127 -i 96) +i 1))
                              (Complement.complement (BitVec.access imm 3)))))
                      (write_simd (vl := 128) dst result))
                  | 34 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      if (((← (vex_gpr_size pfx)) == 64) : Bool)
                      then
                        (do
                          let src ← do (modrm_rm_evex modrm pfx 8)
                          let imm ← do (fetch 1)
                          let qword_val ← (( do (read_rm_val (os := 64) src) ) : SailM qword )
                          let sel : Nat := (BitVec.toNatInt (BitVec.access imm 0))
                          let result ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM
                            xmmword )
                          let lo : Nat := (sel *i 64)
                          let result : xmmword :=
                            (Sail.BitVec.updateSubrange result (lo +i 63) lo qword_val)
                          (write_simd (vl := 128) dst result))
                      else
                        (do
                          let src ← do (modrm_rm_evex modrm pfx 4)
                          let imm ← do (fetch 1)
                          let dword_val ← (( do (read_rm_val (os := 32) src) ) : SailM dword )
                          let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
                          let result ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM
                            xmmword )
                          let lo : Nat := (sel *i 32)
                          let result : xmmword :=
                            (Sail.BitVec.updateSubrange result (lo +i 31) lo dword_val)
                          (write_simd (vl := 128) dst result)))
                  | 56 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do (modrm_xrm_evex modrm pfx 16)
                      let imm ← do (fetch 1)
                      let src2 ← (( do (vinsert_src (n := 128) src) ) : SailM xmmword )
                      match pfx.evex_ll with
                      | 1 =>
                        (do
                          let result ← do (read_simd (vl := 256) pfx.evex_vvvvv)
                          let result : (BitVec 256) :=
                            if (((BitVec.access imm 0) == 0#1) : Bool)
                            then (Sail.BitVec.updateSubrange result 127 0 src2)
                            else (Sail.BitVec.updateSubrange result 255 128 src2)
                          if (pfx.vex_w : Bool)
                          then (evex_write dst (← (evex_wmask pfx 4)) result)
                          else (evex_write dst (← (evex_wmask pfx 8)) result))
                      | 2 =>
                        (do
                          let result ← do
                            (pure (GetElem?.getElem! (← readReg ZMM) pfx.evex_vvvvv))
                          let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
                          let result : (BitVec 512) :=
                            match sel with
                            | 0 => (Sail.BitVec.updateSubrange result 127 0 src2)
                            | 1 => (Sail.BitVec.updateSubrange result 255 128 src2)
                            | 2 => (Sail.BitVec.updateSubrange result 383 256 src2)
                            | _ => (Sail.BitVec.updateSubrange result 511 384 src2)
                          if (pfx.vex_w : Bool)
                          then (evex_write dst (← (evex_wmask pfx 8)) result)
                          else (evex_write dst (← (evex_wmask pfx 16)) result))
                      | _ => (raise_UD ()))
                  | 57 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let src := (evex_reg_idx modrm pfx)
                      let dest ← do (modrm_xrm_evex modrm pfx 16)
                      let imm ← do (fetch 1)
                      match pfx.evex_ll with
                      | 1 =>
                        (do
                          let src_ymm ← do (read_simd (vl := 256) src)
                          let extracted : xmmword :=
                            (Sail.BitVec.extractLsb
                              (shiftr src_ymm
                                ((BitVec.toNatInt
                                    ((zero_extend (m := 1) (BitVec.access imm 0)) : (BitVec 1))) *i 128))
                              127 0)
                          match dest with
                          | .XRM_reg xi =>
                            (do
                              if (pfx.vex_w : Bool)
                              then (evex_write xi (← (evex_wmask pfx 2)) extracted)
                              else (evex_write xi (← (evex_wmask pfx 4)) extracted))
                          | .XRM_mem m =>
                            (do
                              let elem : Int :=
                                if (pfx.vex_w : Bool)
                                then 8
                                else 4
                              (evex_extract_store m (zero_extend (m := 512) extracted) pfx.evex_aaa
                                16 elem)))
                      | 2 =>
                        (do
                          let src_zmm ← do (pure (GetElem?.getElem! (← readReg ZMM) src))
                          let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
                          let extracted : xmmword :=
                            match sel with
                            | 0 => (Sail.BitVec.extractLsb src_zmm 127 0)
                            | 1 => (Sail.BitVec.extractLsb src_zmm 255 128)
                            | 2 => (Sail.BitVec.extractLsb src_zmm 383 256)
                            | _ => (Sail.BitVec.extractLsb src_zmm 511 384)
                          match dest with
                          | .XRM_reg xi =>
                            (do
                              if (pfx.vex_w : Bool)
                              then (evex_write xi (← (evex_wmask pfx 2)) extracted)
                              else (evex_write xi (← (evex_wmask pfx 4)) extracted))
                          | .XRM_mem m =>
                            (do
                              let elem : Int :=
                                if (pfx.vex_w : Bool)
                                then 8
                                else 4
                              (evex_extract_store m (zero_extend (m := 512) extracted) pfx.evex_aaa
                                16 elem)))
                      | _ => (raise_UD ()))
                  | 58 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (evex_reg_idx modrm pfx)
                      let src ← do (modrm_xrm_evex modrm pfx 32)
                      let imm ← do (fetch 1)
                      let src2 ← (( do (vinsert_src (n := 256) src) ) : SailM ymmword )
                      match pfx.evex_ll with
                      | 2 =>
                        (do
                          let result ← do
                            (pure (GetElem?.getElem! (← readReg ZMM) pfx.evex_vvvvv))
                          let result : (BitVec 512) :=
                            if (((BitVec.access imm 0) == 0#1) : Bool)
                            then (Sail.BitVec.updateSubrange result 255 0 src2)
                            else (Sail.BitVec.updateSubrange result 511 256 src2)
                          if (pfx.vex_w : Bool)
                          then (evex_write dst (← (evex_wmask pfx 8)) result)
                          else (evex_write dst (← (evex_wmask pfx 16)) result))
                      | _ => (raise_UD ()))
                  | 59 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let src := (evex_reg_idx modrm pfx)
                      let dest ← do (modrm_xrm_evex modrm pfx 32)
                      let imm ← do (fetch 1)
                      match pfx.evex_ll with
                      | 2 =>
                        (do
                          let src_zmm ← do (pure (GetElem?.getElem! (← readReg ZMM) src))
                          let extracted : ymmword :=
                            (Sail.BitVec.extractLsb
                              (shiftr src_zmm
                                ((BitVec.toNatInt
                                    ((zero_extend (m := 1) (BitVec.access imm 0)) : (BitVec 1))) *i 256))
                              255 0)
                          match dest with
                          | .XRM_reg xi =>
                            (do
                              if (pfx.vex_w : Bool)
                              then (evex_write xi (← (evex_wmask pfx 4)) extracted)
                              else (evex_write xi (← (evex_wmask pfx 8)) extracted))
                          | .XRM_mem m =>
                            (do
                              let elem : Int :=
                                if (pfx.vex_w : Bool)
                                then 8
                                else 4
                              (evex_extract_store m (zero_extend (m := 512) extracted) pfx.evex_aaa
                                32 elem)))
                      | _ => (raise_UD ()))
                  | op =>
                    (do
                      if (((op == 8) || (op == 9)) : Bool)
                      then (evex_exec_fp_imm E_RndScale false pfx)
                      else
                        (do
                          if (((op == 10) || (op == 11)) : Bool)
                          then (evex_exec_fp_imm E_RndScale true pfx)
                          else
                            (do
                              match op with
                              | 35 =>
                                (do
                                  if ((bne mp MP_66) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let modrm ← do (fetch 1)
                                  let dst := (evex_reg_idx modrm pfx)
                                  let src ← do
                                    (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                  let imm ← do (fetch 1)
                                  match (pfx.vex_w, pfx.evex_ll) with
                                  | (true, 1) =>
                                    (evex_write dst (← (evex_wmask pfx 4))
                                      (avx_shuf_f32x4_256
                                        (← (read_simd (vl := 256) pfx.evex_vvvvv))
                                        (← (evex_bcast_src (vl := 256) src pfx 64)) imm))
                                  | (true, 2) =>
                                    (evex_write dst (← (evex_wmask pfx 8))
                                      (avx_shuf_f32x4_512
                                        (GetElem?.getElem! (← readReg ZMM) pfx.evex_vvvvv)
                                        (← (evex_bcast_src (vl := 512) src pfx 64)) imm))
                                  | (false, 1) =>
                                    (evex_write dst (← (evex_wmask pfx 8))
                                      (avx_shuf_f32x4_256
                                        (← (read_simd (vl := 256) pfx.evex_vvvvv))
                                        (← (evex_bcast_src (vl := 256) src pfx 32)) imm))
                                  | (false, 2) =>
                                    (evex_write dst (← (evex_wmask pfx 16))
                                      (avx_shuf_f32x4_512
                                        (GetElem?.getElem! (← readReg ZMM) pfx.evex_vvvvv)
                                        (← (evex_bcast_src (vl := 512) src pfx 32)) imm))
                                  | (_, _) => (raise_UD ()))
                              | 38 => (evex_exec_fp_imm E_GetMant false pfx)
                              | 39 => (evex_exec_fp_imm E_GetMant true pfx)
                              | 66 =>
                                (do
                                  if (((bne mp MP_66) || pfx.vex_w) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let modrm ← do (fetch 1)
                                  let dst := (evex_reg_idx modrm pfx)
                                  let src ← do
                                    (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                  let imm ← do (fetch 1)
                                  let vl ← do (evex_vl pfx)
                                  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 16)))
                                    (avx_vdbpsadbw (← (read_simd (vl := vl) pfx.evex_vvvvv))
                                      (← (evex_src (vl := vl) src)) imm)))
                              | 67 =>
                                (do
                                  if ((bne mp MP_66) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let modrm ← do (fetch 1)
                                  let dst := (evex_reg_idx modrm pfx)
                                  let src ← do
                                    (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                  let imm ← do (fetch 1)
                                  match (pfx.vex_w, pfx.evex_ll) with
                                  | (true, 1) =>
                                    (evex_write dst (← (evex_wmask pfx 4))
                                      (avx_shuf_f32x4_256
                                        (← (read_simd (vl := 256) pfx.evex_vvvvv))
                                        (← (evex_bcast_src (vl := 256) src pfx 64)) imm))
                                  | (true, 2) =>
                                    (evex_write dst (← (evex_wmask pfx 8))
                                      (avx_shuf_f32x4_512
                                        (GetElem?.getElem! (← readReg ZMM) pfx.evex_vvvvv)
                                        (← (evex_bcast_src (vl := 512) src pfx 64)) imm))
                                  | (false, 1) =>
                                    (evex_write dst (← (evex_wmask pfx 8))
                                      (avx_shuf_f32x4_256
                                        (← (read_simd (vl := 256) pfx.evex_vvvvv))
                                        (← (evex_bcast_src (vl := 256) src pfx 32)) imm))
                                  | (false, 2) =>
                                    (evex_write dst (← (evex_wmask pfx 16))
                                      (avx_shuf_f32x4_512
                                        (GetElem?.getElem! (← readReg ZMM) pfx.evex_vvvvv)
                                        (← (evex_bcast_src (vl := 512) src pfx 32)) imm))
                                  | (_, _) => (raise_UD ()))
                              | 68 =>
                                (do
                                  if ((bne mp MP_66) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let modrm ← do (fetch 1)
                                  let dst := (evex_reg_idx modrm pfx)
                                  let src ← do
                                    (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                  let imm ← do (fetch 1)
                                  let vl ← do (evex_vl pfx)
                                  (write_simd (vl := vl) dst
                                    (avx_vpclmulqdq (← (read_simd (vl := vl) pfx.evex_vvvvv))
                                      (← (evex_src (vl := vl) src)) imm)))
                              | 80 => (evex_exec_fp_imm E_Range false pfx)
                              | 81 => (evex_exec_fp_imm E_Range true pfx)
                              | 84 => (evex_exec_fp_imm E_Fixup false pfx)
                              | 85 => (evex_exec_fp_imm E_Fixup true pfx)
                              | 86 => (evex_exec_fp_imm E_Reduce false pfx)
                              | 87 => (evex_exec_fp_imm E_Reduce true pfx)
                              | 102 =>
                                (do
                                  match mp with
                                  | .MP_66 =>
                                    (do
                                      let modrm ← do (fetch 1)
                                      let dst_k : Nat := (evex_kreg_dest modrm)
                                      let src ← do
                                        (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                      let imm ← do (fetch 1)
                                      let eb := (evex_elem pfx)
                                      let vl ← do (evex_vl pfx)
                                      (write_kreg dst_k
                                        ((← (packed_fpclass eb
                                              (← (evex_masked_src (vl := vl) src pfx eb)) imm)) &&& (← (evex_kmask64
                                              pfx)))))
                                  | .MP_NONE =>
                                    (do
                                      if (pfx.vex_w : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      let modrm ← do (fetch 1)
                                      let dst_k : Nat := (evex_kreg_dest modrm)
                                      let src ← do
                                        (modrm_xrm_evex modrm pfx (← (evex_full_disp_n_fp16 pfx)))
                                      let imm ← do (fetch 1)
                                      let vl ← do (evex_vl pfx)
                                      (write_kreg dst_k
                                        ((← (packed_fpclass 16
                                              (← (evex_masked_src (vl := vl) src pfx 16)) imm)) &&& (← (evex_kmask64
                                              pfx)))))
                                  | _ => (raise_UD ()))
                              | 103 =>
                                (do
                                  match mp with
                                  | .MP_66 =>
                                    (do
                                      let modrm ← do (fetch 1)
                                      let dst_k : Nat := (evex_kreg_dest modrm)
                                      let src ← do
                                        (modrm_xrm_evex modrm pfx
                                          (if (pfx.vex_w : Bool)
                                          then 8
                                          else 4))
                                      let imm ← do (fetch 1)
                                      let result ← (( do
                                        (pure ((fpclass_elem_daz
                                              (← (evex_scalar_src (eb := (evex_elem pfx)) src pfx))
                                              imm (BitVec.access (← (__stmxcsr ())) 6)) &&& (BitVec.access
                                              (← (evex_kmask64 pfx)) 0))) ) : SailM (BitVec 1) )
                                      (write_kreg dst_k (zero_extend (m := 64) result)))
                                  | .MP_NONE =>
                                    (do
                                      if (pfx.vex_w : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      let modrm ← do (fetch 1)
                                      let dst_k : Nat := (evex_kreg_dest modrm)
                                      let src ← do (modrm_xrm_evex modrm pfx 2)
                                      let imm ← do (fetch 1)
                                      let result ← (( do
                                        (pure ((fpclass_elem
                                              (← (evex_scalar_src (eb := 16) src pfx)) imm) &&& (BitVec.access
                                              (← (evex_kmask64 pfx)) 0))) ) : SailM (BitVec 1) )
                                      (write_kreg dst_k (zero_extend (m := 64) result)))
                                  | _ => (raise_UD ()))
                              | 206 =>
                                (do
                                  if (((bne mp MP_66) || (! pfx.rex_w)) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let modrm ← do (fetch 1)
                                  let dst := (evex_reg_idx modrm pfx)
                                  let src ← do
                                    (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                  let imm ← do (fetch 1)
                                  let vl ← do (evex_vl pfx)
                                  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 8)))
                                    (avx_gf2p8affineqb (← (read_simd (vl := vl) pfx.evex_vvvvv))
                                      (← (evex_bcast_src (vl := vl) src pfx 64)) imm)))
                              | 207 =>
                                (do
                                  if (((bne mp MP_66) || (! pfx.rex_w)) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let modrm ← do (fetch 1)
                                  let dst := (evex_reg_idx modrm pfx)
                                  let src ← do
                                    (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                  let imm ← do (fetch 1)
                                  let vl ← do (evex_vl pfx)
                                  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 8)))
                                    (avx_gf2p8affineinvqb
                                      (← (read_simd (vl := vl) pfx.evex_vvvvv))
                                      (← (evex_bcast_src (vl := vl) src pfx 64)) imm)))
                              | op =>
                                (do
                                  if (((op == 112) || ((op == 113) || ((op == 114) || (op == 115)))) : Bool)
                                  then
                                    (do
                                      let is_word := ((op == 112) || (op == 114))
                                      if (((bne mp MP_66) || (is_word && (! pfx.rex_w))) : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      let (dst, src) ← do
                                        (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
                                      let imm ← do (fetch 1)
                                      let vl ← do (evex_vl pfx)
                                      let eb : Int :=
                                        if (is_word : Bool)
                                        then 16
                                        else (evex_elem pfx)
                                      let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
                                      let b ← do (evex_masked_src (vl := vl) src pfx eb)
                                      let mask ← do (evex_wmask pfx (Int.tdiv vl eb))
                                      if (((op == 112) || (op == 113)) : Bool)
                                      then
                                        (evex_write dst mask
                                          (packed_funnel_shl_imm eb a b (BitVec.toNatInt imm)))
                                      else
                                        (evex_write dst mask
                                          (packed_funnel_shr_imm eb a b (BitVec.toNatInt imm))))
                                  else
                                    (do
                                      match op with
                                      | 194 =>
                                        (do
                                          if (pfx.rex_w : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          if (((bne mp MP_NONE) && (bne mp MP_F3)) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          let modrm ← do (fetch 1)
                                          let disp_n ← do
                                            if ((mp == MP_F3) : Bool)
                                            then (pure 2)
                                            else (evex_full_disp_n_fp16 pfx)
                                          let src ← do (modrm_xrm_evex modrm pfx disp_n)
                                          (evex_compare 16 (mp == MP_F3) pfx modrm src))
                                      | _ => (raise_UD ()))))))))))

