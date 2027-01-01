import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.Operands
import X86S.Branchless
import X86S.Crypto
import X86S.InsnSimd
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.InsnSseFp
import X86S.InsnSseInt
import X86S.InsnSse4Helpers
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

/-- Type quantifiers: n : Nat, 0 < n ∧ n ≤ 128 -/
def vex_read_narrow_src {n : _} (xm : XRM) : SailM (BitVec n) := do
  match xm with
  | .XRM_reg xi => (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xi)) (n -i 1) 0))
  | .XRM_mem m => (read_mem_ref (n := n) m)

/-- Type quantifiers: src_eb : Nat, dst_eb : Nat, List.elem src_eb [8, 16, 32] ∧
  List.elem dst_eb [16, 32, 64] ∧ dst_eb > src_eb -/
def vex_exec_widen (op : PackedWidenOp) (src_eb : Nat) (dst_eb : Nat) (pfx : Prefixes) : SailM Unit := do
  if ((pfx.vex_vvvv != 0) : Bool)
  then (raise_UD ())
  else (pure ())
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let vl :=
    if (pfx.vex_l : Bool)
    then 256
    else 128
  let s ← do (vex_read_narrow_src (n := (Int.tdiv (vl *i src_eb) dst_eb)) src)
  (write_simd (vl := vl) dst (packed_widen_unop (vl := vl) op src_eb dst_eb s))

/-- Type quantifiers: eb : Nat, List.elem eb [8, 16, 32, 64] -/
def vex_exec_broadcast (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  if ((pfx.vex_vvvv != 0) : Bool)
  then (raise_UD ())
  else (pure ())
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let elem ← (( do (vex_read_narrow_src (n := eb) src) ) : SailM (BitVec eb) )
  let vl := (vex_vl pfx)
  (write_simd (vl := vl) dst (broadcast (vl := vl) elem))

/-- Type quantifiers: eb : Nat, List.elem eb [8, 16, 32, 64] -/
def vex_exec_unop (op : PackedUnaryOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  if ((pfx.vex_vvvv != 0) : Bool)
  then (raise_UD ())
  else (pure ())
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let vl := (vex_vl pfx)
  (write_simd (vl := vl) dst (← (packed_unop op eb (← (decode_vex_src (vl := vl) src)))))

/-- Type quantifiers: k_ex1350413_ : Bool, eb : Nat, List.elem eb [32, 64] -/
def vex_maskmov (pfx : Prefixes) (eb : Nat) (store : Bool) : SailM Unit := do
  let modrm ← do (fetch 1)
  let reg := (modrm_xreg modrm pfx)
  let m ← (( do
    match (← (modrm_xrm modrm pfx)) with
    | .XRM_mem m => (pure m)
    | .XRM_reg _ => (raise_UD ()) ) : SailM MemRef )
  let vl := (vex_vl pfx)
  let mask : qword := (zeros (n := 64))
  let mask ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv vl eb) -i 1)
    let mut loop_vars := mask
    for i in [loop_i_lower:loop_i_upper:1]i do
      let mask := loop_vars
      loop_vars ← do
        (pure (BitVec.update mask i
            (BitVec.access (GetElem?.getElem! (← readReg ZMM) pfx.vex_vvvv)
              (((i +i 1) *i eb) -i 1))))
    (pure loop_vars) ) : SailM (BitVec 64) )
  if (store : Bool)
  then
    (simd_masked_store m (GetElem?.getElem! (← readReg ZMM) reg) mask (Int.tdiv vl 8)
      (Int.tdiv eb 8))
  else (write_simd (vl := vl) reg (← (simd_masked_load (vl := vl) m mask eb)))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_vex_0f38_arith (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  match op with
  | 0 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_Pshufb 128 pfx))
  | 1 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_HorizAddW 128 pfx))
  | 2 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_HorizAddD 128 pfx))
  | 3 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_HorizSatAddW 128 pfx))
  | 4 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_Pmaddubsw 16 pfx))
  | 5 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_HorizSubW 128 pfx))
  | 6 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_HorizSubD 128 pfx))
  | 7 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_HorizSatSubW 128 pfx))
  | 8 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_PSign 8 pfx))
  | 9 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_PSign 16 pfx))
  | 10 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_PSign 32 pfx))
  | 11 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_binop PB_MulHRS 16 pfx))
  | 24 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_broadcast 32 pfx))
  | 25 =>
    (do
      if ((bne mp MP_66) : Bool)
      then (raise_UD ())
      else (pure ())
      if ((! pfx.vex_l) : Bool)
      then (raise_UD ())
      else (pure ())
      (vex_exec_broadcast 64 pfx))
  | op =>
    (do
      if (((op == 26) || (op == 90)) : Bool)
      then
        (do
          if (((bne mp MP_66) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
          then (raise_UD ())
          else (pure ())
          if ((! pfx.vex_l) : Bool)
          then (raise_UD ())
          else (pure ())
          let modrm ← do (fetch 1)
          let dst := (modrm_xreg modrm pfx)
          let src ← do (modrm_xrm modrm pfx)
          let x ← (( do
            match src with
            | .XRM_mem m => (read_mem_ref (n := 128) m)
            | .XRM_reg _ => (raise_UD ()) ) : SailM xmmword )
          (write_simd (vl := 256) dst (x +++ x)))
      else
        (do
          match op with
          | 120 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_broadcast 8 pfx))
          | 121 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_broadcast 16 pfx))
          | 88 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_broadcast 32 pfx))
          | 89 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_broadcast 64 pfx))
          | 19 =>
            (do
              if (((bne mp MP_66) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (modrm_xreg modrm pfx)
              let src2 ← do (modrm_xrm modrm pfx)
              let vl := (vex_vl pfx)
              let src ← do
                (pure (Sail.BitVec.extractLsb (← (decode_vex_half_src pfx src2))
                    ((Int.tdiv vl 2) -i 1) 0))
              let (res, flags) ← do (avx_vcvtph2ps src (ones (n := 64)))
              (report_simd_exceptions flags)
              (write_simd (vl := vl) dst res))
          | 28 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unop PU_Abs 8 pfx))
          | 29 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unop PU_Abs 16 pfx))
          | 30 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unop PU_Abs 32 pfx))
          | 242 =>
            (do
              if (((! (← readReg has_bmi1)) || ((bne mp MP_NONE) || pfx.vex_l)) : Bool)
              then (raise_UD ())
              else (pure ())
              let (dst, src2) ← do (fetch_modrm pfx)
              let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
              let src ← do (read_rm_val (os := os) src2)
              let vvvv : gpr_idx := (Int.tmod pfx.vex_vvvv 16)
              let vval ← do (read_gpr (os := os) vvvv)
              let result := ((Complement.complement vval) &&& src)
              (write_gpr_ref (os := (Sail.BitVec.length vval)) dst result)
              writeReg SF (BitVec.access result (os -i 1))
              writeReg ZF (is_zero result)
              writeReg OF 0#1
              writeReg CF 0#1
              writeReg AF (← (undefined_bitvector 1))
              writeReg PF (← (undefined_bitvector 1)))
          | 243 =>
            (do
              if (((! (← readReg has_bmi1)) || ((bne mp MP_NONE) || pfx.vex_l)) : Bool)
              then (raise_UD ())
              else (pure ())
              let (reg_field, src2) ← do (fetch_modrm_raw pfx)
              if (((reg_field == 0) || (reg_field >b 3)) : Bool)
              then (raise_UD ())
              else (pure ())
              let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
              let src ← do (read_rm_val (os := os) src2)
              let dst : gpr_idx := (Int.tmod pfx.vex_vvvv 16)
              let (result, cf) : ((BitVec os) × (BitVec 1)) :=
                match reg_field with
                | 1 => (((BitVec.subInt src 1) &&& src), (is_zero src))
                | 2 => (((BitVec.subInt src 1) ^^^ src), (is_zero src))
                | _ => (((BitVec.addInt (Complement.complement src) 1) &&& src), (is_nonzero src))
              (write_gpr (os := os) dst result)
              writeReg SF (BitVec.access result (os -i 1))
              writeReg ZF (if ((reg_field == 2) : Bool)
              then 0#1
              else (is_zero result))
              writeReg CF cf
              writeReg OF 0#1
              writeReg AF (← (undefined_bitvector 1))
              writeReg PF (← (undefined_bitvector 1)))
          | 219 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              if (pfx.vex_l : Bool)
              then (raise_UD ())
              else (pure ())
              if ((pfx.vex_vvvv != 0) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (modrm_xreg modrm pfx)
              let src2 ← do (modrm_xrm modrm pfx)
              let src ← (( do (decode_vex_src (vl := 128) src2) ) : SailM xmmword )
              (write_simd (vl := 128) dst (aesimc src)))
          | op =>
            (do
              if (((80 ≤b op) && (op ≤b 83)) : Bool)
              then
                (do
                  if (((bne mp MP_66) || pfx.vex_w) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let modrm ← do (fetch 1)
                  let dst := (modrm_xreg modrm pfx)
                  let src ← do (modrm_xrm modrm pfx)
                  let vl := (vex_vl pfx)
                  let pt : PackedTernaryOp :=
                    match op with
                    | 80 => PT_DPBusd
                    | 81 => PT_DPBusds
                    | 82 => PT_DPWssd
                    | _ => PT_DPWssds
                  (write_simd (vl := vl) dst
                    (← (packed_ternop pt 32 (← (read_simd (vl := vl) dst))
                        (← (read_simd (vl := vl) pfx.vex_vvvv))
                        (← (decode_vex_src (vl := vl) src))))))
              else
                (do
                  if (((220 ≤b op) && (op ≤b 223)) : Bool)
                  then
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let modrm ← do (fetch 1)
                      let dst := (modrm_xreg modrm pfx)
                      let src ← do (modrm_xrm modrm pfx)
                      let vl := (vex_vl pfx)
                      (write_simd (vl := vl) dst
                        (avx_aes_round (aes_round_of_opcode op)
                          (← (read_simd (vl := vl) pfx.vex_vvvv))
                          (← (decode_vex_src (vl := vl) src)))))
                  else
                    (do
                      match op with
                      | 245 =>
                        (do
                          if (((! (← readReg has_bmi2)) || pfx.vex_l) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let (dst, src2) ← do (fetch_modrm pfx)
                          let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
                          match mp with
                          | .MP_NONE =>
                            (do
                              let src1 ← do (read_rm_val (os := os) src2)
                              let vvvv : gpr_idx := (Int.tmod pfx.vex_vvvv 16)
                              let src2 ← do (read_gpr (os := os) vvvv)
                              let index : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb src2 7 0))
                              let clamped :=
                                (BitVec.toNatInt
                                  (min_u (to_bits (l := 9) index) (to_bits (l := 9) os)))
                              sail_assert (clamped ≤b os) "insn_vex_arith.sail:278.28-278.29"
                              let shift_amt := (os -i clamped)
                              let result := (shiftr (shiftl src1 shift_amt) shift_amt)
                              writeReg CF (is_ge_u (to_bits (l := 9) index) (to_bits (l := 9) os))
                              (write_gpr_ref (os := (Sail.BitVec.length src2)) dst result)
                              writeReg SF (BitVec.access result (os -i 1))
                              writeReg ZF (is_zero result)
                              writeReg OF 0#1
                              writeReg AF (← (undefined_bitvector 1))
                              writeReg PF (← (undefined_bitvector 1)))
                          | .MP_F2 =>
                            (do
                              let src ← (( do
                                (pure (zero_extend (m := 64)
                                    (← (read_gpr (os := os) (Int.tmod pfx.vex_vvvv 16))))) ) :
                                SailM qword )
                              let mask ← (( do
                                (pure (zero_extend (m := 64) (← (read_rm_val (os := os) src2)))) )
                                : SailM qword )
                              let temp : qword := (zeros (n := 64))
                              let k : Nat := 0
                              let (k, temp) ← (( do
                                let loop_i_lower := 0
                                let loop_i_upper := (os -i 1)
                                let mut loop_vars := (k, temp)
                                for i in [loop_i_lower:loop_i_upper:1]i do
                                  let (k, temp) := loop_vars
                                  loop_vars :=
                                    let temp : qword :=
                                      (BitVec.update temp i
                                        ((BitVec.access src k) &&& (BitVec.access mask i)))
                                    let k : Nat :=
                                      (Int.tmod (k +i (BitVec.toNatInt (BitVec.access mask i))) 64)
                                    (k, temp)
                                (pure loop_vars) ) : SailM (Nat × (BitVec 64)) )
                              (write_gpr_ref (os := (((os -i 1) -i 0) +i 1)) dst
                                (Sail.BitVec.extractLsb temp (os -i 1) 0)))
                          | .MP_F3 =>
                            (do
                              let src ← (( do
                                (pure (zero_extend (m := 64)
                                    (← (read_gpr (os := os) (Int.tmod pfx.vex_vvvv 16))))) ) :
                                SailM qword )
                              let mask ← (( do
                                (pure (zero_extend (m := 64) (← (read_rm_val (os := os) src2)))) )
                                : SailM qword )
                              let temp : qword := (zeros (n := 64))
                              let k : Nat := 0
                              let (k, temp) ← (( do
                                let loop_i_lower := 0
                                let loop_i_upper := (os -i 1)
                                let mut loop_vars_1 := (k, temp)
                                for i in [loop_i_lower:loop_i_upper:1]i do
                                  let (k, temp) := loop_vars_1
                                  loop_vars_1 :=
                                    let temp : qword :=
                                      (BitVec.update temp k
                                        ((BitVec.access src i) &&& (BitVec.access mask i)))
                                    let k : Nat :=
                                      (Int.tmod (k +i (BitVec.toNatInt (BitVec.access mask i))) 64)
                                    (k, temp)
                                (pure loop_vars_1) ) : SailM (Nat × (BitVec 64)) )
                              (write_gpr_ref (os := (((os -i 1) -i 0) +i 1)) dst
                                (Sail.BitVec.extractLsb temp (os -i 1) 0)))
                          | _ => (raise_UD ()))
                      | 246 =>
                        (do
                          if (((! (← readReg has_bmi2)) || pfx.vex_l) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          if ((bne mp MP_F2) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let (dst_hi, src) ← do (fetch_modrm pfx)
                          let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
                          let dst_lo : gpr_idx := (Int.tmod pfx.vex_vvvv 16)
                          let src1 ← do (read_gpr (os := os) RDX)
                          let src2 ← do (read_rm_val (os := os) src)
                          let product :=
                            (to_bits_truncate (l := (os *i 2))
                              ((BitVec.toNatInt src1) *i (BitVec.toNatInt src2)))
                          (write_gpr (os := ((((Sail.BitVec.length src2) -i 1) -i 0) +i 1)) dst_lo
                            (Sail.BitVec.extractLsb product (os -i 1) 0))
                          (write_gpr_ref
                            (os := (((((Sail.BitVec.length src2) *i 2) -i 1) -i (Sail.BitVec.length
                                  src2)) +i 1)) dst_hi
                            (Sail.BitVec.extractLsb product ((os *i 2) -i 1) os)))
                      | 247 =>
                        (do
                          if ((mp == MP_NONE) : Bool)
                          then
                            (do
                              if ((! (← readReg has_bmi1)) : Bool)
                              then (raise_UD ())
                              else (pure ()))
                          else
                            (do
                              if ((! (← readReg has_bmi2)) : Bool)
                              then (raise_UD ())
                              else (pure ()))
                          if (pfx.vex_l : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let (dst, src2) ← do (fetch_modrm pfx)
                          let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
                          match mp with
                          | .MP_NONE =>
                            (do
                              let src ← do (read_rm_val (os := os) src2)
                              let vvvv : gpr_idx := (Int.tmod pfx.vex_vvvv 16)
                              let ctrl ← do (read_gpr (os := os) vvvv)
                              let start : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb ctrl 7 0))
                              let len : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb ctrl 15 8))
                              let cs :=
                                (BitVec.toNatInt
                                  (min_u (to_bits (l := 9) start) (to_bits (l := 9) os)))
                              sail_assert (cs ≤b os) "insn_vex_arith.sail:352.23-352.24"
                              let cl :=
                                (BitVec.toNatInt
                                  (min_u (to_bits (l := 9) len) (to_bits (l := 9) os)))
                              sail_assert (cl ≤b os) "insn_vex_arith.sail:354.23-354.24"
                              let shifted := (shiftr src cs)
                              let shift_amt := (os -i cl)
                              let result := (shiftr (shiftl shifted shift_amt) shift_amt)
                              (write_gpr_ref (os := (Sail.BitVec.length src)) dst result)
                              writeReg ZF (is_zero result)
                              writeReg OF 0#1
                              writeReg CF 0#1
                              writeReg SF (← (undefined_bitvector 1))
                              writeReg AF (← (undefined_bitvector 1))
                              writeReg PF (← (undefined_bitvector 1)))
                          | .MP_F3 =>
                            (do
                              let src1 ← do (read_rm_val (os := os) src2)
                              let vvvv : gpr_idx := (Int.tmod pfx.vex_vvvv 16)
                              let count_val ← do (read_gpr (os := os) vvvv)
                              let count : Nat :=
                                if ((os == 64) : Bool)
                                then (BitVec.toNatInt (Sail.BitVec.extractLsb count_val 5 0))
                                else (BitVec.toNatInt (Sail.BitVec.extractLsb count_val 4 0))
                              (write_gpr_ref (os := (Sail.BitVec.length src1)) dst
                                (zopz0zKzKzK src1 count)))
                          | .MP_66 =>
                            (do
                              let src1 ← do (read_rm_val (os := os) src2)
                              let vvvv : gpr_idx := (Int.tmod pfx.vex_vvvv 16)
                              let count_val ← do (read_gpr (os := os) vvvv)
                              let count : Nat :=
                                if ((os == 64) : Bool)
                                then (BitVec.toNatInt (Sail.BitVec.extractLsb count_val 5 0))
                                else (BitVec.toNatInt (Sail.BitVec.extractLsb count_val 4 0))
                              (write_gpr_ref (os := (Sail.BitVec.length src1)) dst
                                (shiftl src1 count)))
                          | .MP_F2 =>
                            (do
                              let src1 ← do (read_rm_val (os := os) src2)
                              let vvvv : gpr_idx := (Int.tmod pfx.vex_vvvv 16)
                              let count_val ← do (read_gpr (os := os) vvvv)
                              let count : Nat :=
                                if ((os == 64) : Bool)
                                then (BitVec.toNatInt (Sail.BitVec.extractLsb count_val 5 0))
                                else (BitVec.toNatInt (Sail.BitVec.extractLsb count_val 4 0))
                              (write_gpr_ref (os := (Sail.BitVec.length src1)) dst
                                (shiftr src1 count))))
                      | 32 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_SignExtend 8 16 pfx))
                      | 33 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_SignExtend 8 32 pfx))
                      | 34 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_SignExtend 8 64 pfx))
                      | 35 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_SignExtend 16 32 pfx))
                      | 36 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_SignExtend 16 64 pfx))
                      | 37 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_SignExtend 32 64 pfx))
                      | 40 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_Pmuldq 64 pfx))
                      | 41 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_CmpEq 64 pfx))
                      | 42 =>
                        (do
                          if (((bne mp MP_66) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let modrm ← do (fetch 1)
                          let dst := (modrm_xreg modrm pfx)
                          let src ← do (modrm_xrm modrm pfx)
                          let vl := (vex_vl pfx)
                          match src with
                          | .XRM_mem m =>
                            (do
                              (check_memref_alignment m (Int.tdiv vl 8))
                              (write_simd (vl := vl) dst (← (read_mem_ref (n := vl) m))))
                          | .XRM_reg _ => (raise_UD ()))
                      | 43 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let modrm ← do (fetch 1)
                          let dst := (modrm_xreg modrm pfx)
                          let src ← do (modrm_xrm modrm pfx)
                          let vl := (vex_vl pfx)
                          (write_simd (vl := vl) dst
                            (← (packed_pack PN_SatSU 32 16
                                (← (read_simd (vl := vl) pfx.vex_vvvv))
                                (← (decode_vex_src (vl := vl) src))))))
                      | 48 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_ZeroExtend 8 16 pfx))
                      | 49 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_ZeroExtend 8 32 pfx))
                      | 50 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_ZeroExtend 8 64 pfx))
                      | 51 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_ZeroExtend 16 32 pfx))
                      | 52 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_ZeroExtend 16 64 pfx))
                      | 53 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_widen PW_ZeroExtend 32 64 pfx))
                      | 56 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_MinS 8 pfx))
                      | 57 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_MinS 32 pfx))
                      | 58 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_MinU 16 pfx))
                      | 59 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_MinU 32 pfx))
                      | 60 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_MaxS 8 pfx))
                      | 61 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_MaxS 32 pfx))
                      | 62 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_MaxU 16 pfx))
                      | 63 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_MaxU 32 pfx))
                      | 64 =>
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (vex_exec_binop PB_MulLow 32 pfx))
                      | 65 =>
                        (do
                          if (((bne mp MP_66) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          if (pfx.vex_l : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let modrm ← do (fetch 1)
                          let dst := (modrm_xreg modrm pfx)
                          let src2 ← do (modrm_xrm modrm pfx)
                          let src ← (( do (decode_vex_src (vl := 128) src2) ) : SailM xmmword )
                          (write_simd (vl := 128) dst (avx_phminposuw_128 src)))
                      | op =>
                        (do
                          if (((op == 14) || (op == 15)) : Bool)
                          then
                            (do
                              if (((bne mp MP_66) || (((pfx.vex_vvvv != 0) || pfx.vex_w) : Bool)) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let src1_idx := (modrm_xreg modrm pfx)
                              let src ← do (modrm_xrm modrm pfx)
                              let vl := (vex_vl pfx)
                              let src1 ← do (read_simd (vl := vl) src1_idx)
                              let src2 ← do (decode_vex_src (vl := vl) src)
                              let eb : Int :=
                                if ((op == 14) : Bool)
                                then 32
                                else 64
                              let tmp1 := (src1 &&& src2)
                              let tmp2 := ((Complement.complement src1) &&& src2)
                              writeReg ZF 1#1
                              writeReg CF 1#1
                              let loop_i_lower := 0
                              let loop_i_upper := ((Int.tdiv vl eb) -i 1)
                              let mut loop_vars_2 := ()
                              for i in [loop_i_lower:loop_i_upper:1]i do
                                let () := loop_vars_2
                                loop_vars_2 ← do
                                  writeReg ZF ((← readReg ZF) &&& (Complement.complement
                                      (BitVec.access tmp1 (((i +i 1) *i eb) -i 1))))
                                  writeReg CF ((← readReg CF) &&& (Complement.complement
                                      (BitVec.access tmp2 (((i +i 1) *i eb) -i 1))))
                              (pure loop_vars_2)
                              writeReg OF 0#1
                              writeReg AF 0#1
                              writeReg PF 0#1
                              writeReg SF 0#1)
                          else
                            (do
                              if (((op == 22) || (op == 54)) : Bool)
                              then
                                (do
                                  if (((bne mp MP_66) || pfx.vex_w) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  if ((! pfx.vex_l) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let modrm ← do (fetch 1)
                                  let dst := (modrm_xreg modrm pfx)
                                  let src2 ← do (modrm_xrm modrm pfx)
                                  let ctrl ← (( do (read_simd (vl := 256) pfx.vex_vvvv) ) : SailM
                                    ymmword )
                                  let src ← (( do (decode_vex_src (vl := 256) src2) ) : SailM
                                    ymmword )
                                  (write_simd (vl := 256) dst (packed_permute 32 src ctrl)))
                              else
                                (do
                                  if (((op ≥b 44) && (op ≤b 47)) : Bool)
                                  then
                                    (do
                                      if (((bne mp MP_66) || pfx.vex_w) : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      (vex_maskmov pfx
                                        (if (((op == 44) || (op == 46)) : Bool)
                                        then 32
                                        else 64) (op ≥b 46)))
                                  else
                                    (do
                                      match op with
                                      | 69 =>
                                        (do
                                          if ((bne mp MP_66) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          let eb := (vex_elem pfx)
                                          (vex_exec_binop PB_Srl eb pfx))
                                      | 70 =>
                                        (do
                                          if (((bne mp MP_66) || pfx.vex_w) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          (vex_exec_binop PB_Sra 32 pfx))
                                      | 71 =>
                                        (do
                                          if ((bne mp MP_66) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          let eb := (vex_elem pfx)
                                          (vex_exec_binop PB_Sll eb pfx))
                                      | 144 =>
                                        (do
                                          if ((bne mp MP_66) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          (vex_exec_gather 32 pfx))
                                      | 145 =>
                                        (do
                                          if ((bne mp MP_66) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          (vex_exec_gather 64 pfx))
                                      | 146 =>
                                        (do
                                          if ((bne mp MP_66) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          (vex_exec_gather 32 pfx))
                                      | 147 =>
                                        (do
                                          if ((bne mp MP_66) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          (vex_exec_gather 64 pfx))
                                      | op =>
                                        (do
                                          if (((op == 12) || (op == 13)) : Bool)
                                          then
                                            (do
                                              if ((bne mp MP_66) : Bool)
                                              then (raise_UD ())
                                              else (pure ())
                                              let modrm ← do (fetch 1)
                                              let dst := (modrm_xreg modrm pfx)
                                              let src2 ← do (modrm_xrm modrm pfx)
                                              let vl := (vex_vl pfx)
                                              let src ← do (read_simd (vl := vl) pfx.vex_vvvv)
                                              let ctrl ← do (decode_vex_src (vl := vl) src2)
                                              (write_simd (vl := vl) dst
                                                (if ((op == 12) : Bool)
                                                then (avx_vpermilps (vl := vl) src ctrl)
                                                else (avx_vpermilpd (vl := vl) src ctrl))))
                                          else
                                            (do
                                              match op with
                                              | 23 =>
                                                (do
                                                  if (((bne mp MP_66) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                                                  then (raise_UD ())
                                                  else (pure ())
                                                  let modrm ← do (fetch 1)
                                                  let src1_idx := (modrm_xreg modrm pfx)
                                                  let src ← do (modrm_xrm modrm pfx)
                                                  let vl := (vex_vl pfx)
                                                  let src1 ← do (read_simd (vl := vl) src1_idx)
                                                  let src2 ← do (decode_vex_src (vl := vl) src)
                                                  writeReg ZF (is_zero (src1 &&& src2))
                                                  writeReg CF (is_zero
                                                    ((Complement.complement src1) &&& src2))
                                                  writeReg OF 0#1
                                                  writeReg AF 0#1
                                                  writeReg PF 0#1
                                                  writeReg SF 0#1)
                                              | 55 =>
                                                (do
                                                  if ((bne mp MP_66) : Bool)
                                                  then (raise_UD ())
                                                  else (pure ())
                                                  (vex_exec_binop PB_CmpGt 64 pfx))
                                              | op =>
                                                (do
                                                  if (((op == 140) || (op == 142)) : Bool)
                                                  then
                                                    (do
                                                      if ((bne mp MP_66) : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      (vex_maskmov pfx (vex_elem pfx) (op == 142)))
                                                  else
                                                    (do
                                                      match op with
                                                      | 207 =>
                                                        (do
                                                          let mp := (get_mandatory_prefix pfx)
                                                          if ((bne mp MP_66) : Bool)
                                                          then (raise_UD ())
                                                          else (pure ())
                                                          let modrm ← do (fetch 1)
                                                          let dst := (modrm_xreg modrm pfx)
                                                          let src ← do (modrm_xrm modrm pfx)
                                                          let vl := (vex_vl pfx)
                                                          (write_simd (vl := vl) dst
                                                            (avx_gf2p8mulb
                                                              (← (read_simd (vl := vl)
                                                                  pfx.vex_vvvv))
                                                              (← (decode_vex_src (vl := vl) src)))))
                                                      | _ => (raise_UD ()))))))))))))))

