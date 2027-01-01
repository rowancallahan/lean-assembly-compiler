import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.Mem
import X86S.Operands
import X86S.Branchless
import X86S.Crypto
import X86S.InsnSimd
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.InsnSseFp
import X86S.InsnSseInt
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

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256] ∧ List.elem eb [8, 32, 64] -/
def avx_blendv (eb : Nat) (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (mask : (BitVec k_vl)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i eb)
      (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
        (blend (velem_nat eb src1 i) (velem_nat eb src2 i) (BitVec.access mask ((lo +i eb) -i 1))))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256] ∧ List.elem eb [16, 32, 64] -/
def avx_blend_imm (eb : Nat) (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (imm : (BitVec 8)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i eb)
      sail_assert (i <b 8) "insn_vex_imm.sail:25.16-25.17"
      (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
          (blend (velem_nat eb src1 i) (velem_nat eb src2 i) (BitVec.access imm i))))
  (pure loop_vars)

/-- Type quantifiers: eb : Nat, List.elem eb [16, 32, 64] -/
def vex_exec_blend (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let vl := (vex_vl pfx)
  let imm ← do (fetch 1)
  (write_simd (vl := vl) dst
    (← (avx_blend_imm eb (← (read_simd (vl := vl) pfx.vex_vvvv))
        (← (decode_vex_src (vl := vl) src)) imm)))

def avx_palignr_128 (src1 : (BitVec 128)) (src2 : (BitVec 128)) (imm : (BitVec 8)) : (BitVec 128) :=
  let shift_bytes : Nat := (BitVec.toNatInt imm)
  (Sail.BitVec.extractLsb (shiftr (src1 +++ src2) (shift_bytes *i 8)) 127 0)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256] ∧ List.elem eb [32, 64] -/
def avx_round_packed (eb : Nat) (src : (BitVec k_vl)) (imm : (BitVec 8)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i eb)
      (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
          (← (fp_round (velem_nat eb src i) imm))))
  (pure loop_vars)

def avx_vpermq (src : (BitVec 256)) (imm : (BitVec 8)) : (BitVec 256) :=
  ((velem_bits 64 src (Sail.BitVec.extractLsb imm 7 6)) +++ ((velem_bits 64 src
        (Sail.BitVec.extractLsb imm 5 4)) +++ ((velem_bits 64 src (Sail.BitVec.extractLsb imm 3 2)) +++ (velem_bits
          64 src (Sail.BitVec.extractLsb imm 1 0)))))

/-- Type quantifiers: k_ex1350403_ : Bool -/
def avx_insertps (dst : (BitVec 128)) (src : (BitVec 128)) (imm8 : (BitVec 8)) (is_mem : Bool) : (BitVec 128) :=
  let src_float : dword :=
    if (is_mem : Bool)
    then (Sail.BitVec.extractLsb src 31 0)
    else
      (let src_sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm8 7 6))
      match src_sel with
      | 0 => (Sail.BitVec.extractLsb src 31 0)
      | 1 => (Sail.BitVec.extractLsb src 63 32)
      | 2 => (Sail.BitVec.extractLsb src 95 64)
      | _ => (Sail.BitVec.extractLsb src 127 96))
  let sel := (Sail.BitVec.extractLsb imm8 5 4)
  let m0 : dword :=
    (sign_extend (m := 32) (Complement.complement ((BitVec.access sel 1) ||| (BitVec.access sel 0))))
  let x1 : (BitVec 2) := (sel ^^^ 0b01#2)
  let m1 : dword :=
    (sign_extend (m := 32) (Complement.complement ((BitVec.access x1 1) ||| (BitVec.access x1 0))))
  let x2 : (BitVec 2) := (sel ^^^ 0b10#2)
  let m2 : dword :=
    (sign_extend (m := 32) (Complement.complement ((BitVec.access x2 1) ||| (BitVec.access x2 0))))
  let x3 : (BitVec 2) := (sel ^^^ 0b11#2)
  let m3 : dword :=
    (sign_extend (m := 32) (Complement.complement ((BitVec.access x3 1) ||| (BitVec.access x3 0))))
  let t0 : dword :=
    ((src_float &&& m0) ||| ((Sail.BitVec.extractLsb dst 31 0) &&& (Complement.complement m0)))
  let t1 : dword :=
    ((src_float &&& m1) ||| ((Sail.BitVec.extractLsb dst 63 32) &&& (Complement.complement m1)))
  let t2 : dword :=
    ((src_float &&& m2) ||| ((Sail.BitVec.extractLsb dst 95 64) &&& (Complement.complement m2)))
  let t3 : dword :=
    ((src_float &&& m3) ||| ((Sail.BitVec.extractLsb dst 127 96) &&& (Complement.complement m3)))
  let d0 : dword := (t0 &&& (sign_extend (m := 32) (Complement.complement (BitVec.access imm8 0))))
  let d1 : dword := (t1 &&& (sign_extend (m := 32) (Complement.complement (BitVec.access imm8 1))))
  let d2 : dword := (t2 &&& (sign_extend (m := 32) (Complement.complement (BitVec.access imm8 2))))
  let d3 : dword := (t3 &&& (sign_extend (m := 32) (Complement.complement (BitVec.access imm8 3))))
  (d3 +++ (d2 +++ (d1 +++ d0)))

def undefined_VexLaneBinImmOp (_ : Unit) : SailM VexLaneBinImmOp := do
  (internal_pick [VLBI_Palignr, VLBI_BlendW, VLBI_Pclmulqdq])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def VexLaneBinImmOp_of_num (arg_ : Nat) : VexLaneBinImmOp :=
  match arg_ with
  | 0 => VLBI_Palignr
  | 1 => VLBI_BlendW
  | _ => VLBI_Pclmulqdq

def num_of_VexLaneBinImmOp (arg_ : VexLaneBinImmOp) : Int :=
  match arg_ with
  | .VLBI_Palignr => 0
  | .VLBI_BlendW => 1
  | .VLBI_Pclmulqdq => 2

def vex_lane_bin_imm_elem (op : VexLaneBinImmOp) (a : (BitVec 128)) (b : (BitVec 128)) (imm : (BitVec 8)) : SailM (BitVec 128) := do
  match op with
  | .VLBI_Palignr => (pure (avx_palignr_128 a b imm))
  | .VLBI_BlendW => (avx_blend_imm 16 a b imm)
  | .VLBI_Pclmulqdq => (pure (pclmulqdq_lane a b imm))

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256] -/
def vex_lane_bin_imm_op (op : VexLaneBinImmOp) (a : (BitVec k_vl)) (b : (BitVec k_vl)) (imm : (BitVec 8)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length b)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length r) 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i 128)
      (pure (Sail.BitVec.updateSubrange r (lo +i 127) lo
          (← (vex_lane_bin_imm_elem op (velem_nat 128 a i) (velem_nat 128 b i) imm))))
  (pure loop_vars)

def vex_exec_lane_bin_imm (op : VexLaneBinImmOp) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let vl := (vex_vl pfx)
  let imm ← do (fetch 1)
  let result ← do
    (vex_lane_bin_imm_op op (← (read_simd (vl := vl) pfx.vex_vvvv))
      (← (decode_vex_src (vl := vl) src)) imm)
  (write_simd (vl := vl) dst result)

def vex_fetch_xrm_imm (pfx : Prefixes) : SailM (Nat × XRM × (BitVec 8)) := do
  let modrm ← do (fetch 1)
  (pure ((modrm_xreg modrm pfx), (← (modrm_xrm modrm pfx)), (← (fetch 1))))

def vperm2_select (a : (BitVec 256)) (b : (BitVec 256)) (sel : (BitVec 2)) (zero : (BitVec 1)) : (BitVec 128) :=
  let selected : xmmword :=
    match (BitVec.toNatInt sel) with
    | 0 => (Sail.BitVec.extractLsb a 127 0)
    | 1 => (Sail.BitVec.extractLsb a 255 128)
    | 2 => (Sail.BitVec.extractLsb b 127 0)
    | _ => (Sail.BitVec.extractLsb b 255 128)
  (selected &&& (sign_extend (m := 128) (Complement.complement zero)))

/-- Type quantifiers: aaa : Nat, nbytes : Int, 0 ≤ aaa ∧ aaa ≤ 7 -/
def check_vcvtps2ph_store (dst : XRM) (nbytes : Int) (aaa : Nat) : SailM Unit := do
  if (((← readReg vendor) == Vendor_AMD) : Bool)
  then
    (do
      match dst with
      | .XRM_reg _ => (pure ())
      | .XRM_mem m =>
        (do
          if ((aaa == 0) : Bool)
          then (check_crossing_pages (← (seg_linear_write m nbytes)) nbytes PT_Write)
          else (simd_check_masked_store m (← (read_kreg aaa)) nbytes 2)))
  else (pure ())

/-- Type quantifiers: n : Nat, List.elem n [128, 256] -/
def vinsert_src {n : _} (src : XRM) : SailM (BitVec n) := do
  match src with
  | .XRM_reg i => (read_simd (vl := n) i)
  | .XRM_mem m =>
    (do
      let addr ← do (seg_linear m (Int.tdiv n 8))
      (check_operand_ac addr
        (sign_extend (m := 4) (bool_to_bit ((← readReg vendor) == Vendor_AMD))))
      (read_mem_data (n := n) addr))

def dispatch_vex_0f3a (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  let mp := (get_mandatory_prefix pfx)
  if (((op != 240) && (bne mp MP_66)) : Bool)
  then (raise_UD ())
  else (pure ())
  match op with
  | op =>
    (do
      if (((op == 0) || (op == 1)) : Bool)
      then
        (do
          let (dst, src, imm) ← do (vex_fetch_xrm_imm pfx)
          (write_simd (vl := 256) dst (avx_vpermq (← (decode_vex_src (vl := 256) src)) imm)))
      else
        (do
          if (((op == 2) || (op == 12)) : Bool)
          then (vex_exec_blend 32 pfx)
          else
            (do
              match op with
              | 13 => (vex_exec_blend 64 pfx)
              | op =>
                (do
                  if (((op == 4) || (op == 5)) : Bool)
                  then
                    (do
                      if ((pfx.vex_vvvv != 0) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let (dst, src, imm) ← do (vex_fetch_xrm_imm pfx)
                      let vl := (vex_vl pfx)
                      let data ← do (decode_vex_src (vl := vl) src)
                      (write_simd (vl := vl) dst
                        (if ((op == 4) : Bool)
                        then (packed_lane_imm_op PLI_Pshufd data imm)
                        else (avx_vpermilpd_imm data imm))))
                  else
                    (do
                      if (((op == 6) || (op == 70)) : Bool)
                      then
                        (do
                          if ((! pfx.vex_l) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let (dst, src, imm) ← do (vex_fetch_xrm_imm pfx)
                          let src1 ← (( do (read_simd (vl := 256) pfx.vex_vvvv) ) : SailM ymmword
                            )
                          let src2 ← (( do (decode_vex_src (vl := 256) src) ) : SailM ymmword )
                          (write_simd (vl := 256) dst
                            ((vperm2_select src1 src2 (Sail.BitVec.extractLsb imm 5 4)
                                (BitVec.access imm 7)) +++ (vperm2_select src1 src2
                                (Sail.BitVec.extractLsb imm 1 0) (BitVec.access imm 3)))))
                      else
                        (do
                          if (((op == 8) || (op == 9)) : Bool)
                          then
                            (do
                              if ((pfx.vex_vvvv != 0) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let (dst, src2, imm) ← do (vex_fetch_xrm_imm pfx)
                              let _ ← do (__take_fp_flags ())
                              let vl := (vex_vl pfx)
                              (write_vex_fp (vl := vl) dst
                                (← (avx_round_packed
                                    (if ((op == 8) : Bool)
                                    then 32
                                    else 64) (← (decode_vex_src (vl := vl) src2)) imm))))
                          else
                            (do
                              if (((op == 10) || (op == 11)) : Bool)
                              then
                                (do
                                  let (dst, src, imm) ← do (vex_fetch_xrm_imm pfx)
                                  let base ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM
                                    xmmword )
                                  let _ ← do (__take_fp_flags ())
                                  if ((op == 10) : Bool)
                                  then
                                    (write_vex_fp (vl := 128) dst
                                      ((Sail.BitVec.extractLsb base 127 32) +++ (← (fp_round
                                            (← do
                                              (decode_scalar_src (eb := 32) src)) imm))))
                                  else
                                    (write_vex_fp (vl := 128) dst
                                      ((Sail.BitVec.extractLsb base 127 64) +++ (← (fp_round
                                            (← do
                                              (decode_scalar_src (eb := 64) src)) imm)))))
                              else
                                (do
                                  match op with
                                  | 14 => (vex_exec_lane_bin_imm VLBI_BlendW pfx)
                                  | 15 => (vex_exec_lane_bin_imm VLBI_Palignr pfx)
                                  | op =>
                                    (do
                                      if (((20 ≤b op) && (op ≤b 23)) : Bool)
                                      then
                                        (do
                                          if ((pfx.vex_l || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          let modrm ← do (fetch 1)
                                          let src := (modrm_xreg modrm pfx)
                                          let dest ← do (modrm_rm modrm pfx)
                                          let imm ← do (fetch 1)
                                          match op with
                                          | 20 =>
                                            (do
                                              let x ← (( do
                                                (pure (velem_bits 8
                                                    (GetElem?.getElem! (← readReg ZMM) src)
                                                    (Sail.BitVec.extractLsb imm 3 0))) ) : SailM
                                                byte )
                                              match dest with
                                              | .RM_reg r =>
                                                (write_gpr_ref (os := 32) r
                                                  (zero_extend (m := 32) x))
                                              | .RM_mem m => (write_memref_val (os := 8) m x))
                                          | 21 =>
                                            (do
                                              let w ← (( do
                                                (pure (velem_bits 16
                                                    (GetElem?.getElem! (← readReg ZMM) src)
                                                    (Sail.BitVec.extractLsb imm 2 0))) ) : SailM
                                                word )
                                              match dest with
                                              | .RM_reg r =>
                                                (write_gpr_ref (os := 32) r
                                                  (zero_extend (m := 32) w))
                                              | .RM_mem m => (write_memref_val (os := 16) m w))
                                          | 22 =>
                                            (do
                                              if ((pfx.vex_w && ((bne (← readReg cur_mode)
                                                       LongMode) && (← readReg cpu_vpextrd_w1_ud))) : Bool)
                                              then (raise_UD ())
                                              else (pure ())
                                              if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                              then
                                                (write_rm_val (os := 64) dest
                                                  (velem_bits 64
                                                    (GetElem?.getElem! (← readReg ZMM) src)
                                                    (BitVec.access imm 0)))
                                              else
                                                (write_rm_val (os := 32) dest
                                                  (velem_bits 32
                                                    (GetElem?.getElem! (← readReg ZMM) src)
                                                    (Sail.BitVec.extractLsb imm 1 0))))
                                          | _ =>
                                            (write_rm_val (os := 32) dest
                                              (velem_bits 32
                                                (GetElem?.getElem! (← readReg ZMM) src)
                                                (Sail.BitVec.extractLsb imm 1 0))))
                                      else
                                        (do
                                          if (((op == 24) || (op == 56)) : Bool)
                                          then
                                            (do
                                              if ((! pfx.vex_l) : Bool)
                                              then (raise_UD ())
                                              else (pure ())
                                              let (dst, src, imm) ← do (vex_fetch_xrm_imm pfx)
                                              let src1 ← (( do
                                                (read_simd (vl := 256) pfx.vex_vvvv) ) : SailM
                                                ymmword )
                                              let src2 ← (( do (vinsert_src (n := 128) src) ) :
                                                SailM xmmword )
                                              if (((BitVec.access imm 0) == 0#1) : Bool)
                                              then
                                                (write_simd (vl := 256) dst
                                                  ((Sail.BitVec.extractLsb src1 255 128) +++ src2))
                                              else
                                                (write_simd (vl := 256) dst
                                                  (src2 +++ (Sail.BitVec.extractLsb src1 127 0))))
                                          else
                                            (do
                                              if (((op == 25) || (op == 57)) : Bool)
                                              then
                                                (do
                                                  if (((! pfx.vex_l) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                                                  then (raise_UD ())
                                                  else (pure ())
                                                  let (src, dest, imm) ← do
                                                    (vex_fetch_xrm_imm pfx)
                                                  let x ← (( do (read_simd (vl := 256) src) ) :
                                                    SailM ymmword )
                                                  let extracted : xmmword :=
                                                    if (((BitVec.access imm 0) == 0#1) : Bool)
                                                    then (Sail.BitVec.extractLsb x 127 0)
                                                    else (Sail.BitVec.extractLsb x 255 128)
                                                  match dest with
                                                  | .XRM_reg xi =>
                                                    (write_simd (vl := 128) xi extracted)
                                                  | .XRM_mem m =>
                                                    (write_mem_ref (n := 128) m extracted))
                                              else
                                                (do
                                                  match op with
                                                  | 29 =>
                                                    (do
                                                      let (src, dest, imm) ← do
                                                        (vex_fetch_xrm_imm pfx)
                                                      let rc ← (( do
                                                        if (((BitVec.access imm 2) == 0#1) : Bool)
                                                        then (pure (Sail.BitVec.extractLsb imm 1 0))
                                                        else do
                                                          (pure (Sail.BitVec.extractLsb
                                                              (← readReg MXCSR) 14 13)) ) : SailM
                                                        (BitVec 2) )
                                                      let vl := (vex_vl pfx)
                                                      (check_vcvtps2ph_store dest (Int.tdiv vl 16) 0)
                                                      let (res, flags) ← do
                                                        (avx_vcvtps2ph
                                                          (← (read_simd (vl := vl) src)) rc
                                                          (ones (n := 64)))
                                                      (report_simd_exceptions flags)
                                                      match dest with
                                                      | .XRM_reg xi =>
                                                        (write_simd (vl := 128) xi
                                                          (zero_extend (m := 128) res))
                                                      | .XRM_mem m =>
                                                        (write_mem_ref (n := (Int.ediv vl 2)) m res))
                                                  | op =>
                                                    (do
                                                      if (((op == 32) || (op == 34)) : Bool)
                                                      then
                                                        (do
                                                          if (pfx.vex_l : Bool)
                                                          then (raise_UD ())
                                                          else (pure ())
                                                          let modrm ← do (fetch 1)
                                                          let dst := (modrm_xreg modrm pfx)
                                                          let src ← do (modrm_rm modrm pfx)
                                                          let src1 ← (( do
                                                            (read_simd (vl := 128) pfx.vex_vvvv) ) :
                                                            SailM xmmword )
                                                          let imm ← do (fetch 1)
                                                          if ((op == 32) : Bool)
                                                          then
                                                            (write_simd (vl := 128) dst
                                                              (← (pinsrb_result src1 src
                                                                  (BitVec.toNatInt
                                                                    (Sail.BitVec.extractLsb imm 3 0)))))
                                                          else
                                                            (do
                                                              if (((← (vex_gpr_size pfx)) == 64) : Bool)
                                                              then
                                                                (do
                                                                  let x ← (( do
                                                                    (read_rm_val (os := 64) src) ) :
                                                                    SailM qword )
                                                                  (write_simd (vl := 128) dst
                                                                    (match (BitVec.toNatInt
                                                                      (BitVec.access imm 0)) with
                                                                    | 0 =>
                                                                      ((Sail.BitVec.extractLsb src1
                                                                          127 64) +++ x)
                                                                    | _ =>
                                                                      (x +++ (Sail.BitVec.extractLsb
                                                                          src1 63 0)))))
                                                              else
                                                                (write_simd (vl := 128) dst
                                                                  (insert_dword src1
                                                                    (← (read_rm_val (os := 32) src))
                                                                    (BitVec.toNatInt
                                                                      (Sail.BitVec.extractLsb imm 1
                                                                        0))))))
                                                      else
                                                        (do
                                                          match op with
                                                          | 33 =>
                                                            (do
                                                              if (pfx.vex_l : Bool)
                                                              then (raise_UD ())
                                                              else (pure ())
                                                              let (dst, src2, imm) ← do
                                                                (vex_fetch_xrm_imm pfx)
                                                              let is_mem : Bool :=
                                                                match src2 with
                                                                | .XRM_reg _ => false
                                                                | .XRM_mem _ => true
                                                              let src ← (( do
                                                                match src2 with
                                                                | .XRM_reg xi =>
                                                                  (read_simd (vl := 128) xi)
                                                                | .XRM_mem m =>
                                                                  (pure (zero_extend (m := 128)
                                                                      (← (read_memref_val
                                                                          (os := 32) m)))) ) : SailM
                                                                xmmword )
                                                              (write_simd (vl := 128) dst
                                                                (avx_insertps
                                                                  (← (read_simd (vl := 128)
                                                                      pfx.vex_vvvv)) src imm is_mem)))
                                                          | op =>
                                                            (do
                                                              if (((48 ≤b op) && (op ≤b 51)) : Bool)
                                                              then
                                                                (do
                                                                  let modrm ← do (fetch 1)
                                                                  let k1 := (vex_kreg_reg modrm)
                                                                  let k2 : Nat :=
                                                                    (BitVec.toNatInt
                                                                      (Sail.BitVec.extractLsb modrm
                                                                        2 0))
                                                                  let shift ← (( do
                                                                    (pure (BitVec.toNatInt
                                                                        (← (fetch 1)))) ) : SailM
                                                                    Nat )
                                                                  let w_mask : qword :=
                                                                    (sign_extend (m := 64)
                                                                      (bool_to_bit pfx.vex_w))
                                                                  let mask : qword :=
                                                                    if (((op == 48) || (op == 50)) : Bool)
                                                                    then
                                                                      ((0x000000000000FF00#64 &&& w_mask) ||| 0x00000000000000FF#64)
                                                                    else
                                                                      ((0xFFFFFFFF00000000#64 &&& w_mask) ||| 0x00000000FFFFFFFF#64)
                                                                  let src ← (( do
                                                                    (pure ((← (read_kreg k2)) &&& mask))
                                                                    ) : SailM qword )
                                                                  if ((op ≤b 49) : Bool)
                                                                  then
                                                                    (write_kreg k1
                                                                      ((shiftr src shift) &&& mask))
                                                                  else
                                                                    (write_kreg k1
                                                                      ((shiftl src shift) &&& mask)))
                                                              else
                                                                (do
                                                                  if (((op == 64) || (op == 65)) : Bool)
                                                                  then
                                                                    (do
                                                                      if (((op == 65) && pfx.vex_l) : Bool)
                                                                      then (raise_UD ())
                                                                      else (pure ())
                                                                      let (dst, src, imm) ← do
                                                                        (vex_fetch_xrm_imm pfx)
                                                                      let _ ← do
                                                                        (__take_fp_flags ())
                                                                      if ((op == 64) : Bool)
                                                                      then
                                                                        (do
                                                                          let vl := (vex_vl pfx)
                                                                          let a ← do
                                                                            (read_simd (vl := vl)
                                                                              pfx.vex_vvvv)
                                                                          let b ← do
                                                                            (decode_vex_src
                                                                              (vl := vl) src)
                                                                          (write_vex_fp (vl := vl)
                                                                            dst (← (dpps a b imm))))
                                                                      else
                                                                        (do
                                                                          let a ← (( do
                                                                            (read_simd (vl := 128)
                                                                              pfx.vex_vvvv) ) :
                                                                            SailM xmmword )
                                                                          let b ← (( do
                                                                            (decode_vex_src
                                                                              (vl := 128) src) ) :
                                                                            SailM xmmword )
                                                                          (write_vex_fp (vl := 128)
                                                                            dst (← (dppd a b imm)))))
                                                                  else
                                                                    (do
                                                                      match op with
                                                                      | 66 =>
                                                                        (do
                                                                          let (dst, src, imm) ← do
                                                                            (vex_fetch_xrm_imm pfx)
                                                                          if (pfx.vex_l : Bool)
                                                                          then
                                                                            (do
                                                                              let src1 ← (( do
                                                                                (read_simd
                                                                                  (vl := 256)
                                                                                  pfx.vex_vvvv) ) :
                                                                                SailM ymmword )
                                                                              let src2 ← (( do
                                                                                (decode_vex_src
                                                                                  (vl := 256) src) )
                                                                                : SailM ymmword )
                                                                              let lo : xmmword :=
                                                                                (mpsadbw
                                                                                  (Sail.BitVec.extractLsb
                                                                                    src1 127 0)
                                                                                  (Sail.BitVec.extractLsb
                                                                                    src2 127 0)
                                                                                  (0b00000#5 +++ (Sail.BitVec.extractLsb
                                                                                      imm 2 0)))
                                                                              let hi : xmmword :=
                                                                                (mpsadbw
                                                                                  (Sail.BitVec.extractLsb
                                                                                    src1 255 128)
                                                                                  (Sail.BitVec.extractLsb
                                                                                    src2 255 128)
                                                                                  (0b00000#5 +++ (Sail.BitVec.extractLsb
                                                                                      imm 5 3)))
                                                                              (write_simd
                                                                                (vl := 256) dst
                                                                                (hi +++ lo)))
                                                                          else
                                                                            (write_simd (vl := 128)
                                                                              dst
                                                                              (mpsadbw
                                                                                (← (read_simd
                                                                                    (vl := 128)
                                                                                    pfx.vex_vvvv))
                                                                                (← (decode_vex_src
                                                                                    (vl := 128) src))
                                                                                imm)))
                                                                      | 68 =>
                                                                        (vex_exec_lane_bin_imm
                                                                          VLBI_Pclmulqdq pfx)
                                                                      | op =>
                                                                        (do
                                                                          if (((74 ≤b op) && (op ≤b 76)) : Bool)
                                                                          then
                                                                            (do
                                                                              if (pfx.vex_w : Bool)
                                                                              then (raise_UD ())
                                                                              else (pure ())
                                                                              let (dst, src2, imm) ← do
                                                                                (vex_fetch_xrm_imm
                                                                                  pfx)
                                                                              let eb : Int :=
                                                                                match op with
                                                                                | 74 => 32
                                                                                | 75 => 64
                                                                                | _ => 8
                                                                              let mask_idx ← (( do
                                                                                if (((← readReg cur_mode) == LongMode) : Bool)
                                                                                then do
                                                                                  (pure (BitVec.toNatInt
                                                                                      (Sail.BitVec.extractLsb
                                                                                        imm 7 4)))
                                                                                else do
                                                                                  (pure (BitVec.toNatInt
                                                                                      (Sail.BitVec.extractLsb
                                                                                        imm 6 4))) )
                                                                                : SailM simd_idx )
                                                                              let vl := (vex_vl pfx)
                                                                              (write_simd (vl := vl)
                                                                                dst
                                                                                (avx_blendv eb
                                                                                  (← (read_simd
                                                                                      (vl := vl)
                                                                                      pfx.vex_vvvv))
                                                                                  (← (decode_vex_src
                                                                                      (vl := vl)
                                                                                      src2))
                                                                                  (← (read_simd
                                                                                      (vl := vl)
                                                                                      mask_idx)))))
                                                                          else
                                                                            (do
                                                                              if (((96 ≤b op) && (op ≤b 99)) : Bool)
                                                                              then
                                                                                (do
                                                                                  if ((pfx.vex_l || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                                                                                  then (raise_UD ())
                                                                                  else (pure ())
                                                                                  let (dst, src2, imm) ← do
                                                                                    (vex_fetch_xrm_imm
                                                                                      pfx)
                                                                                  let a ← (( do
                                                                                    (read_simd
                                                                                      (vl := 128)
                                                                                      dst) ) : SailM
                                                                                    xmmword )
                                                                                  let b ← (( do
                                                                                    (decode_vex_src
                                                                                      (vl := 128)
                                                                                      src2) ) :
                                                                                    SailM xmmword )
                                                                                  let ub : Nat :=
                                                                                    if (((BitVec.access
                                                                                           imm 0) == 1#1) : Bool)
                                                                                    then 7
                                                                                    else 15
                                                                                  let la ← do
                                                                                    if ((op ≥b 98) : Bool)
                                                                                    then
                                                                                      (pcmp_implicit_len
                                                                                        a ub)
                                                                                    else
                                                                                      (pcmp_clamp_len
                                                                                        (← (pcmp_length_reg
                                                                                            pfx RAX))
                                                                                        (ub +i 1))
                                                                                  let lb ← do
                                                                                    if ((op ≥b 98) : Bool)
                                                                                    then
                                                                                      (pcmp_implicit_len
                                                                                        b ub)
                                                                                    else
                                                                                      (pcmp_clamp_len
                                                                                        (← (pcmp_length_reg
                                                                                            pfx RDX))
                                                                                        (ub +i 1))
                                                                                  let (int_res2, cf, zf, sf, of) :=
                                                                                    (pcmpxstrx_core
                                                                                      a la b lb imm)
                                                                                  if (((Int.tmod op
                                                                                         2) == 0) : Bool)
                                                                                  then
                                                                                    (write_simd
                                                                                      (vl := 128) 0
                                                                                      (pcmp_expand_mask
                                                                                        int_res2 ub
                                                                                        (BitVec.access
                                                                                          imm 6)))
                                                                                  else
                                                                                    (write_gpr
                                                                                      (os := 32) RCX
                                                                                      (to_bits
                                                                                        (l := 32)
                                                                                        (← (pcmp_bit_index
                                                                                            int_res2
                                                                                            ub
                                                                                            (BitVec.access
                                                                                              imm 6)))))
                                                                                  writeReg CF cf
                                                                                  writeReg ZF zf
                                                                                  writeReg SF sf
                                                                                  writeReg OF of
                                                                                  writeReg AF 0#1
                                                                                  writeReg PF 0#1)
                                                                              else
                                                                                (do
                                                                                  if (((op == 206) || (op == 207)) : Bool)
                                                                                  then
                                                                                    (do
                                                                                      let (dst, src, imm) ← do
                                                                                        (vex_fetch_xrm_imm
                                                                                          pfx)
                                                                                      let vl :=
                                                                                        (vex_vl pfx)
                                                                                      let a ← do
                                                                                        (read_simd
                                                                                          (vl := vl)
                                                                                          pfx.vex_vvvv)
                                                                                      let b ← do
                                                                                        (decode_vex_src
                                                                                          (vl := vl)
                                                                                          src)
                                                                                      if ((op == 206) : Bool)
                                                                                      then
                                                                                        (write_simd
                                                                                          (vl := vl)
                                                                                          dst
                                                                                          (avx_gf2p8affineqb
                                                                                            a b imm))
                                                                                      else
                                                                                        (write_simd
                                                                                          (vl := vl)
                                                                                          dst
                                                                                          (avx_gf2p8affineinvqb
                                                                                            a b imm)))
                                                                                  else
                                                                                    (do
                                                                                      match op with
                                                                                      | 223 =>
                                                                                        (do
                                                                                          if ((pfx.vex_l || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                                                                                          then
                                                                                            (raise_UD
                                                                                              ())
                                                                                          else do
                                                                                            (pure ())
                                                                                          let (dst, src, imm) ← do
                                                                                            (vex_fetch_xrm_imm
                                                                                              pfx)
                                                                                          (write_simd
                                                                                            (vl := 128)
                                                                                            dst
                                                                                            (aeskeygenassist
                                                                                              (← (decode_vex_src
                                                                                                  (vl := 128)
                                                                                                  src))
                                                                                              imm)))
                                                                                      | 240 =>
                                                                                        (do
                                                                                          if (((! (← readReg has_bmi2)) || ((bne
                                                                                                   mp
                                                                                                   MP_F2) || (pfx.vex_l || ((pfx.vex_vvvv != 0) : Bool)))) : Bool)
                                                                                          then
                                                                                            (raise_UD
                                                                                              ())
                                                                                          else do
                                                                                            (pure ())
                                                                                          let (dst, src2) ← do
                                                                                            (fetch_modrm
                                                                                              pfx)
                                                                                          let os ← (( do
                                                                                            (vex_gpr_size
                                                                                              pfx) )
                                                                                            : SailM
                                                                                            Int )
                                                                                          let imm ← do
                                                                                            (fetch 1)
                                                                                          let shift : Nat :=
                                                                                            (BitVec.toNatInt
                                                                                              (Sail.BitVec.extractLsb
                                                                                                imm
                                                                                                (if ((os == 64) : Bool)
                                                                                                then
                                                                                                  5
                                                                                                else
                                                                                                  4)
                                                                                                0))
                                                                                          sail_assert (shift <b os) "insn_vex_imm.sail:441.21-441.22"
                                                                                          (write_gpr_ref
                                                                                            (os := os)
                                                                                            dst
                                                                                            (rotr
                                                                                              (← (read_rm_val
                                                                                                  (os := os)
                                                                                                  src2))
                                                                                              shift)))
                                                                                      | _ =>
                                                                                        (raise_UD ()))))))))))))))))))))))

