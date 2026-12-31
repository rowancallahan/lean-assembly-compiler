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
import X86S.InsnSimd
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.InsnSseFp
import X86S.InsnSseInt
import X86S.InsnXsave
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

/-- Type quantifiers: k_ex1350407_ : Bool -/
def kreg_width_mask (mp : MandatoryPrefix) (w : Bool) : (BitVec 64) :=
  match (mp, w) with
  | (.MP_NONE, false) => 0x000000000000FFFF#64
  | (.MP_66, false) => 0x00000000000000FF#64
  | (.MP_NONE, true) => 0xFFFFFFFFFFFFFFFF#64
  | (.MP_66, true) => 0x00000000FFFFFFFF#64
  | (_, _) => 0x000000000000FFFF#64

def kmov_gpr_qword (pfx : Prefixes) : SailM Bool := do
  (pure (pfx.vex_w && (((← readReg cur_mode) == LongMode) || ((← readReg vendor) == Vendor_AMD))))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_vex_0f_int (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  match op with
  | op =>
    (do
      if ((((65 ≤b op) && (op ≤b 66)) || (((68 ≤b op) && (op ≤b 71)) || (op == 74))) : Bool)
      then
        (do
          let modrm ← do (fetch 1)
          let unary : Bool := (op == 68)
          let k1 := (vex_kreg_reg modrm)
          let k2 ← (( do
            if (unary : Bool)
            then (pure (zeros (n := 64)))
            else (read_kreg (vex_kreg_vvvv pfx)) ) : SailM qword )
          let k3 ← (( do (read_kreg (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))) ) :
            SailM qword )
          let mask : qword := (kreg_width_mask mp pfx.vex_w)
          let result : qword :=
            match op with
            | 65 => (k2 &&& k3)
            | 66 => ((Complement.complement k2) &&& k3)
            | 68 => ((Complement.complement k3) &&& mask)
            | 69 => (k2 ||| k3)
            | 70 => (Complement.complement (k2 ^^^ k3))
            | 71 => (k2 ^^^ k3)
            | _ => (k2 + k3)
          (write_kreg k1 (result &&& mask)))
      else
        (do
          match op with
          | 75 =>
            (do
              let modrm ← do (fetch 1)
              let k1 := (vex_kreg_reg modrm)
              let k2 := (vex_kreg_vvvv pfx)
              let k3 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
              if (((mp == MP_66) && (! pfx.vex_w)) : Bool)
              then
                (do
                  let result ← (( do
                    (pure ((Sail.BitVec.extractLsb (← (read_kreg k2)) 7 0) +++ (Sail.BitVec.extractLsb
                          (← (read_kreg k3)) 7 0))) ) : SailM (BitVec 16) )
                  (write_kreg k1 (zero_extend (m := 64) result)))
              else
                (do
                  if (((mp == MP_NONE) && (! pfx.vex_w)) : Bool)
                  then
                    (do
                      let result ← (( do
                        (pure ((Sail.BitVec.extractLsb (← (read_kreg k2)) 15 0) +++ (Sail.BitVec.extractLsb
                              (← (read_kreg k3)) 15 0))) ) : SailM (BitVec 32) )
                      (write_kreg k1 (zero_extend (m := 64) result)))
                  else
                    (do
                      if (((mp == MP_NONE) && pfx.vex_w) : Bool)
                      then
                        (do
                          let result ← (( do
                            (pure ((Sail.BitVec.extractLsb (← (read_kreg k2)) 31 0) +++ (Sail.BitVec.extractLsb
                                  (← (read_kreg k3)) 31 0))) ) : SailM qword )
                          (write_kreg k1 result))
                      else (raise_UD ()))))
          | 96 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unpack 8 0 pfx))
          | 97 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unpack 16 0 pfx))
          | 98 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unpack 32 0 pfx))
          | 99 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_pack PN_SatS 16 8 pfx))
          | 100 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_binop PB_CmpGt 8 pfx))
          | 101 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_binop PB_CmpGt 16 pfx))
          | 102 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_binop PB_CmpGt 32 pfx))
          | 103 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_pack PN_SatSU 16 8 pfx))
          | 104 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unpack 8 64 pfx))
          | 105 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unpack 16 64 pfx))
          | 106 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unpack 32 64 pfx))
          | 107 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_pack PN_SatS 32 16 pfx))
          | 108 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unpack 64 0 pfx))
          | 109 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (vex_exec_unpack 64 64 pfx))
          | 110 =>
            (do
              if (((bne mp MP_66) || pfx.vex_l) : Bool)
              then (raise_UD ())
              else (pure ())
              if ((pfx.vex_vvvv != 0) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (modrm_xreg modrm pfx)
              let src ← do (modrm_rm modrm pfx)
              if (((← (vex_gpr_size pfx)) == 64) : Bool)
              then
                (do
                  let x ← (( do (read_rm_val (os := 64) src) ) : SailM qword )
                  (write_simd (vl := 128) dst (zero_extend (m := 128) x)))
              else
                (do
                  let x ← (( do (read_rm_val (os := 32) src) ) : SailM dword )
                  (write_simd (vl := 128) dst (zero_extend (m := 128) x))))
          | 111 =>
            (do
              if ((pfx.vex_vvvv != 0) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (modrm_xreg modrm pfx)
              let src ← do (modrm_xrm modrm pfx)
              let vl := (vex_vl pfx)
              match mp with
              | .MP_66 =>
                (do
                  match src with
                  | .XRM_reg xi => (write_simd (vl := vl) dst (← (read_simd (vl := vl) xi)))
                  | .XRM_mem m =>
                    (do
                      let align : Int :=
                        if (pfx.vex_l : Bool)
                        then 32
                        else 16
                      let a ← do (seg_linear m align)
                      if (((Int.tmod (BitVec.toNatInt a) align) != 0) : Bool)
                      then (raise_GP0 ())
                      else (pure ())
                      (write_simd (vl := vl) dst (← (read_mem_data (n := vl) a)))))
              | .MP_F3 => (write_simd (vl := vl) dst (← (decode_vex_src (vl := vl) src)))
              | _ => (raise_UD ()))
          | 112 =>
            (do
              if ((pfx.vex_vvvv != 0) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (modrm_xreg modrm pfx)
              let src ← do (modrm_xrm modrm pfx)
              let vl := (vex_vl pfx)
              let imm ← do (fetch 1)
              let s ← do (decode_vex_src (vl := vl) src)
              match mp with
              | .MP_66 => (write_simd (vl := vl) dst (packed_lane_imm_op PLI_Pshufd s imm))
              | .MP_F3 => (write_simd (vl := vl) dst (packed_lane_imm_op PLI_Pshufhw s imm))
              | .MP_F2 => (write_simd (vl := vl) dst (packed_lane_imm_op PLI_Pshuflw s imm))
              | _ => (raise_UD ()))
          | op =>
            (do
              if (((113 ≤b op) && (op ≤b 115)) : Bool)
              then
                (do
                  if ((bne mp MP_66) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let modrm ← do (fetch 1)
                  let reg_field : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                  let xi ← do (xrm_reg (← (modrm_xrm modrm pfx)))
                  let dst := pfx.vex_vvvv
                  let c ← (( do (pure (BitVec.toNatInt (← (fetch 1)))) ) : SailM Nat )
                  let vl := (vex_vl pfx)
                  let a ← do (read_simd (vl := vl) xi)
                  match op with
                  | 113 =>
                    (do
                      match reg_field with
                      | 2 => (write_simd (vl := vl) dst (packed_uniform_shift PS_Srl 16 a c))
                      | 4 => (write_simd (vl := vl) dst (packed_uniform_shift PS_Sra 16 a c))
                      | 6 => (write_simd (vl := vl) dst (packed_uniform_shift PS_Sll 16 a c))
                      | _ => (raise_UD ()))
                  | 114 =>
                    (do
                      match reg_field with
                      | 2 => (write_simd (vl := vl) dst (packed_uniform_shift PS_Srl 32 a c))
                      | 4 => (write_simd (vl := vl) dst (packed_uniform_shift PS_Sra 32 a c))
                      | 6 => (write_simd (vl := vl) dst (packed_uniform_shift PS_Sll 32 a c))
                      | _ => (raise_UD ()))
                  | _ =>
                    (do
                      match reg_field with
                      | 2 => (write_simd (vl := vl) dst (packed_uniform_shift PS_Srl 64 a c))
                      | 6 => (write_simd (vl := vl) dst (packed_uniform_shift PS_Sll 64 a c))
                      | 3 =>
                        (write_simd (vl := vl) dst (packed_uniform_shift PS_Srl 128 a (c *i 8)))
                      | 7 =>
                        (write_simd (vl := vl) dst (packed_uniform_shift PS_Sll 128 a (c *i 8)))
                      | _ => (raise_UD ())))
              else
                (do
                  match op with
                  | 116 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (vex_exec_binop PB_CmpEq 8 pfx))
                  | 117 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (vex_exec_binop PB_CmpEq 16 pfx))
                  | 118 =>
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      (vex_exec_binop PB_CmpEq 32 pfx))
                  | 119 =>
                    (do
                      if ((pfx.vex_vvvv != 0) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let loop_i_lower := 0
                      let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
                      let mut loop_vars := ()
                      for i in [loop_i_lower:loop_i_upper:1]i do
                        let () := loop_vars
                        loop_vars ← do
                          if (pfx.vex_l : Bool)
                          then writeReg ZMM (vectorUpdate (← readReg ZMM) i (zeros (n := 512)))
                          else
                            writeReg ZMM (vectorUpdate (← readReg ZMM) i
                              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) i)
                                511 128 (zeros (n := 384))))
                      (pure loop_vars))
                  | op =>
                    (do
                      if (((op == 124) || ((op == 125) || (op == 208))) : Bool)
                      then
                        (do
                          let binop ← do (sse3_fp_op op mp)
                          let modrm ← do (fetch 1)
                          let dst := (modrm_xreg modrm pfx)
                          let src ← do (modrm_xrm modrm pfx)
                          let vl := (vex_vl pfx)
                          let _ ← do (__take_fp_flags ())
                          (write_vex_fp (vl := vl) dst
                            (← (packed_binop binop 128 (← (read_simd (vl := vl) pfx.vex_vvvv))
                                (← (decode_vex_src (vl := vl) src))))))
                      else
                        (do
                          match op with
                          | 126 =>
                            (do
                              if (((pfx.vex_vvvv != 0) || pfx.vex_l) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let src2 ← do (modrm_rm modrm pfx)
                              match mp with
                              | .MP_66 =>
                                (do
                                  let src ← (( do (read_simd (vl := 128) (modrm_xreg modrm pfx)) )
                                    : SailM xmmword )
                                  let os ← (( do (vex_gpr_size pfx) ) : SailM Int )
                                  (write_rm_val (os := (((os -i 1) -i 0) +i 1)) src2
                                    (Sail.BitVec.extractLsb src (os -i 1) 0)))
                              | .MP_F3 =>
                                (do
                                  let dst := (modrm_xreg modrm pfx)
                                  match src2 with
                                  | .RM_reg _ =>
                                    (do
                                      let xi :=
                                        (BitVec.toNatInt
                                          (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0)))
                                      (write_simd (vl := 128) dst
                                        (zero_extend (m := 128)
                                          (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xi))
                                            63 0))))
                                  | .RM_mem m =>
                                    (do
                                      let data ← (( do (read_memref_val (os := 64) m) ) : SailM
                                        qword )
                                      (write_simd (vl := 128) dst (zero_extend (m := 128) data))))
                              | _ => (raise_UD ()))
                          | 127 =>
                            (do
                              if ((pfx.vex_vvvv != 0) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let src := (modrm_xreg modrm pfx)
                              let dest ← do (modrm_xrm modrm pfx)
                              let vl := (vex_vl pfx)
                              match dest with
                              | .XRM_reg xi =>
                                (write_simd (vl := vl) xi (← (read_simd (vl := vl) src)))
                              | .XRM_mem m =>
                                (do
                                  if ((mp == MP_66) : Bool)
                                  then
                                    (do
                                      let align : Int :=
                                        if (pfx.vex_l : Bool)
                                        then 32
                                        else 16
                                      if (((Int.tmod (BitVec.toNatInt (← (seg_linear m align)))
                                             align) != 0) : Bool)
                                      then (raise_GP0 ())
                                      else (pure ()))
                                  else (pure ())
                                  (write_mem_ref (n := vl) m (← (read_simd (vl := vl) src)))))
                          | 144 =>
                            (do
                              let modrm ← do (fetch 1)
                              let k1 := (vex_kreg_reg modrm)
                              let src ← do (modrm_rm modrm pfx)
                              let mask : qword := (kreg_width_mask mp pfx.vex_w)
                              match src with
                              | .RM_reg r =>
                                (do
                                  let k_src : Nat := (Int.tmod r.gpr_idx 8)
                                  (write_kreg k1 ((← (read_kreg k_src)) &&& mask)))
                              | .RM_mem m =>
                                (do
                                  match (mp, pfx.vex_w) with
                                  | (.MP_NONE, true) =>
                                    (write_kreg k1 (← (read_memref_val (os := 64) m)))
                                  | (_, true) =>
                                    (write_kreg k1
                                      (zero_extend (m := 64) (← (read_mem_ref (n := 32) m))))
                                  | (.MP_66, false) =>
                                    (write_kreg k1
                                      (zero_extend (m := 64) (← (read_mem_ref (n := 8) m))))
                                  | (_, false) =>
                                    (write_kreg k1
                                      (zero_extend (m := 64) (← (read_mem_ref (n := 16) m))))))
                          | 145 =>
                            (do
                              let modrm ← do (fetch 1)
                              let k1 := (vex_kreg_reg modrm)
                              let src ← do (modrm_rm modrm pfx)
                              match src with
                              | .RM_mem m =>
                                (do
                                  match (mp, pfx.vex_w) with
                                  | (.MP_NONE, true) =>
                                    (write_memref_val (os := 64) m (← (read_kreg k1)))
                                  | (_, true) =>
                                    (write_memref_val (os := ((31 -i 0) +i 1)) m
                                      (Sail.BitVec.extractLsb (← (read_kreg k1)) 31 0))
                                  | (.MP_66, false) =>
                                    (write_memref_val (os := ((7 -i 0) +i 1)) m
                                      (Sail.BitVec.extractLsb (← (read_kreg k1)) 7 0))
                                  | (_, false) =>
                                    (write_memref_val (os := ((15 -i 0) +i 1)) m
                                      (Sail.BitVec.extractLsb (← (read_kreg k1)) 15 0)))
                              | _ => (raise_UD ()))
                          | 146 =>
                            (do
                              let modrm ← do (fetch 1)
                              let k1 := (vex_kreg_reg modrm)
                              let src ← do (modrm_rm modrm pfx)
                              match src with
                              | .RM_reg r =>
                                (do
                                  if ((mp == MP_F2) : Bool)
                                  then
                                    (do
                                      if ((← (kmov_gpr_qword pfx)) : Bool)
                                      then (write_kreg k1 (← (read_gpr_ref (os := 64) r)))
                                      else
                                        (write_kreg k1
                                          (zero_extend (m := 64) (← (read_gpr_ref (os := 32) r)))))
                                  else
                                    (do
                                      if ((mp == MP_66) : Bool)
                                      then
                                        (write_kreg k1
                                          (zero_extend (m := 64)
                                            (Sail.BitVec.extractLsb
                                              (← (read_gpr_ref (os := 32) r)) 7 0)))
                                      else
                                        (write_kreg k1
                                          (zero_extend (m := 64)
                                            (Sail.BitVec.extractLsb
                                              (← (read_gpr_ref (os := 32) r)) 15 0)))))
                              | _ => (raise_UD ()))
                          | 147 =>
                            (do
                              let modrm ← do (fetch 1)
                              let dst_gpr := (modrm_reg modrm pfx)
                              let k1 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                              if ((mp == MP_F2) : Bool)
                              then
                                (do
                                  if ((← (kmov_gpr_qword pfx)) : Bool)
                                  then (write_gpr_ref (os := 64) dst_gpr (← (read_kreg k1)))
                                  else
                                    (write_gpr_ref (os := ((31 -i 0) +i 1)) dst_gpr
                                      (Sail.BitVec.extractLsb (← (read_kreg k1)) 31 0)))
                              else
                                (do
                                  if ((mp == MP_66) : Bool)
                                  then
                                    (write_gpr_ref (os := 32) dst_gpr
                                      (zero_extend (m := 32)
                                        (Sail.BitVec.extractLsb (← (read_kreg k1)) 7 0)))
                                  else
                                    (write_gpr_ref (os := 32) dst_gpr
                                      (zero_extend (m := 32)
                                        (Sail.BitVec.extractLsb (← (read_kreg k1)) 15 0)))))
                          | 152 =>
                            (do
                              let modrm ← do (fetch 1)
                              let k1 := (vex_kreg_reg modrm)
                              let k2 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                              let mask : qword := (kreg_width_mask mp pfx.vex_w)
                              let v1 ← (( do (pure ((← (read_kreg k1)) &&& mask)) ) : SailM
                                qword )
                              let v2 ← (( do (pure ((← (read_kreg k2)) &&& mask)) ) : SailM
                                qword )
                              let result : qword := (v1 ||| v2)
                              writeReg ZF (is_zero result)
                              writeReg CF (is_zero (result ^^^ mask))
                              writeReg SF 0#1
                              writeReg OF 0#1
                              writeReg PF 0#1
                              writeReg AF 0#1)
                          | 153 =>
                            (do
                              let modrm ← do (fetch 1)
                              let k1 := (vex_kreg_reg modrm)
                              let k2 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                              let mask : qword := (kreg_width_mask mp pfx.vex_w)
                              let v1 ← (( do (pure ((← (read_kreg k1)) &&& mask)) ) : SailM
                                qword )
                              let v2 ← (( do (pure ((← (read_kreg k2)) &&& mask)) ) : SailM
                                qword )
                              writeReg ZF (is_zero (v1 &&& v2))
                              writeReg CF (is_zero ((Complement.complement v1) &&& (v2 &&& mask)))
                              writeReg SF 0#1
                              writeReg OF 0#1
                              writeReg PF 0#1
                              writeReg AF 0#1)
                          | 196 =>
                            (do
                              if (((bne mp MP_66) || pfx.vex_l) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let dst := (modrm_xreg modrm pfx)
                              let src ← do (modrm_rm modrm pfx)
                              let imm ← do (fetch 1)
                              let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM
                                xmmword )
                              let x ← (( do
                                match src with
                                | .RM_reg r =>
                                  (pure (Sail.BitVec.extractLsb (← (read_gpr_ref (os := 32) r)) 15
                                      0))
                                | .RM_mem m => (read_memref_val (os := 16) m) ) : SailM word )
                              let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 2 0))
                              let result : xmmword := src1
                              let result : xmmword :=
                                (Sail.BitVec.updateSubrange result ((16 *i sel) +i 15) (16 *i sel) x)
                              (write_simd (vl := 128) dst result))
                          | 197 =>
                            (do
                              if (((bne mp MP_66) || pfx.vex_l) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let dst_gpr := (modrm_reg modrm pfx)
                              let xi ← do (xrm_reg (← (modrm_xrm modrm pfx)))
                              let src ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
                              let imm ← do (fetch 1)
                              let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 2 0))
                              let result : word :=
                                (Sail.BitVec.extractLsb src ((16 *i sel) +i 15) (16 *i sel))
                              (write_gpr_ref (os := 32) dst_gpr (zero_extend (m := 32) result)))
                          | 209 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_shift PS_Srl 16 pfx))
                          | 210 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_shift PS_Srl 32 pfx))
                          | 211 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_shift PS_Srl 64 pfx))
                          | 212 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Add 64 pfx))
                          | 213 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_MulLow 16 pfx))
                          | 214 =>
                            (do
                              if (((bne mp MP_66) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              if (pfx.vex_l : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let src_xmm := (modrm_xreg modrm pfx)
                              let dest ← do (modrm_xrm modrm pfx)
                              let x ← (( do
                                (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src_xmm))
                                    63 0)) ) : SailM qword )
                              match dest with
                              | .XRM_reg xi =>
                                (write_simd (vl := 128) xi (zero_extend (m := 128) x))
                              | .XRM_mem m => (write_mem_ref (n := 64) m x))
                          | 215 =>
                            (do
                              if (((bne mp MP_66) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let reg := (modrm_reg modrm pfx)
                              let xi ← do (xrm_reg (← (modrm_xrm modrm pfx)))
                              let nb : Int :=
                                if (pfx.vex_l : Bool)
                                then 32
                                else 16
                              let src ← (( do (read_simd (vl := 256) xi) ) : SailM ymmword )
                              let mask : (BitVec 32) := (zeros (n := 32))
                              let mask ← (( do
                                let loop_i_lower := 0
                                let loop_i_upper := (nb -i 1)
                                let mut loop_vars_1 := mask
                                for i in [loop_i_lower:loop_i_upper:1]i do
                                  let mask := loop_vars_1
                                  loop_vars_1 :=
                                    (BitVec.update mask i (BitVec.access src ((i *i 8) +i 7)))
                                (pure loop_vars_1) ) : SailM (BitVec 32) )
                              (write_gpr_ref (os := 32) reg (zero_extend (m := 32) mask)))
                          | 216 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_SatSubU 8 pfx))
                          | 217 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_SatSubU 16 pfx))
                          | 218 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_MinU 8 pfx))
                          | 219 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_And 32 pfx))
                          | 220 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_SatAddU 8 pfx))
                          | 221 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_SatAddU 16 pfx))
                          | 222 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_MaxU 8 pfx))
                          | 223 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Andn 32 pfx))
                          | 224 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Avg 8 pfx))
                          | 225 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_shift PS_Sra 16 pfx))
                          | 226 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_shift PS_Sra 32 pfx))
                          | 227 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Avg 16 pfx))
                          | 228 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_MulHighU 16 pfx))
                          | 229 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_MulHighS 16 pfx))
                          | 230 =>
                            (do
                              if ((pfx.vex_vvvv != 0) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let dst := (modrm_xreg modrm pfx)
                              let src2 ← do (modrm_xrm modrm pfx)
                              let vl := (vex_vl pfx)
                              let n : Int :=
                                if (pfx.vex_l : Bool)
                                then 4
                                else 2
                              let _ ← do (__take_fp_flags ())
                              match mp with
                              | .MP_F3 =>
                                (do
                                  let src ← (( do (decode_vex_half_src pfx src2) ) : SailM xmmword
                                    )
                                  let r : ymmword := (zeros (n := 256))
                                  let r ← (( do
                                    let loop_i_lower := 0
                                    let loop_i_upper := (n -i 1)
                                    let mut loop_vars_2 := r
                                    for i in [loop_i_lower:loop_i_upper:1]i do
                                      let r := loop_vars_2
                                      loop_vars_2 ← do
                                        (pure (Sail.BitVec.updateSubrange r ((i *i 64) +i 63)
                                            (i *i 64)
                                            (← (__int32_to_f64
                                                (Sail.BitVec.extractLsb src ((i *i 32) +i 31)
                                                  (i *i 32))))))
                                    (pure loop_vars_2) ) : SailM (BitVec 256) )
                                  (write_vex_fp (vl := vl) dst
                                    (Sail.BitVec.extractLsb r (vl -i 1) 0)))
                              | .MP_F2 =>
                                (do
                                  let src ← (( do
                                    (pure (zero_extend (m := 256)
                                        (← (decode_vex_src (vl := vl) src2)))) ) : SailM ymmword )
                                  let r : xmmword := (zeros (n := 128))
                                  let r ← (( do
                                    let loop_i_lower := 0
                                    let loop_i_upper := (n -i 1)
                                    let mut loop_vars_3 := r
                                    for i in [loop_i_lower:loop_i_upper:1]i do
                                      let r := loop_vars_3
                                      loop_vars_3 ← do
                                        (pure (Sail.BitVec.updateSubrange r ((i *i 32) +i 31)
                                            (i *i 32)
                                            (← (__f64_to_int32
                                                (Sail.BitVec.extractLsb src ((i *i 64) +i 63)
                                                  (i *i 64))))))
                                    (pure loop_vars_3) ) : SailM (BitVec 128) )
                                  (write_vex_fp (vl := 128) dst r))
                              | .MP_66 =>
                                (do
                                  let src ← (( do
                                    (pure (zero_extend (m := 256)
                                        (← (decode_vex_src (vl := vl) src2)))) ) : SailM ymmword )
                                  let r : xmmword := (zeros (n := 128))
                                  let r ← (( do
                                    let loop_i_lower := 0
                                    let loop_i_upper := (n -i 1)
                                    let mut loop_vars_4 := r
                                    for i in [loop_i_lower:loop_i_upper:1]i do
                                      let r := loop_vars_4
                                      loop_vars_4 ← do
                                        (pure (Sail.BitVec.updateSubrange r ((i *i 32) +i 31)
                                            (i *i 32)
                                            (← (__f64_to_int32_trunc
                                                (Sail.BitVec.extractLsb src ((i *i 64) +i 63)
                                                  (i *i 64))))))
                                    (pure loop_vars_4) ) : SailM (BitVec 128) )
                                  (write_vex_fp (vl := 128) dst r))
                              | _ => (raise_UD ()))
                          | 231 =>
                            (do
                              if (((bne mp MP_66) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let src := (modrm_xreg modrm pfx)
                              let dest ← do (modrm_xrm modrm pfx)
                              match dest with
                              | .XRM_mem m =>
                                (do
                                  if (pfx.vex_l : Bool)
                                  then
                                    (do
                                      let a ← do (seg_linear_write m 32)
                                      if (((Int.tmod (BitVec.toNatInt a) 32) != 0) : Bool)
                                      then (raise_GP0 ())
                                      else (pure ())
                                      let x ← (( do (read_simd (vl := 256) src) ) : SailM ymmword
                                        )
                                      (write_mem_linear (n := 128) a
                                        (Sail.BitVec.extractLsb x 127 0))
                                      (write_mem_linear (n := 128) (BitVec.addInt a 16)
                                        (Sail.BitVec.extractLsb x 255 128)))
                                  else
                                    (do
                                      let a ← do (seg_linear_write m 16)
                                      if (((Int.tmod (BitVec.toNatInt a) 16) != 0) : Bool)
                                      then (raise_GP0 ())
                                      else (pure ())
                                      (write_mem_linear (n := 128) a
                                        (← (read_simd (vl := 128) src)))))
                              | .XRM_reg _ => (raise_UD ()))
                          | 232 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_SatSubS 8 pfx))
                          | 233 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_SatSubS 16 pfx))
                          | 234 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_MinS 16 pfx))
                          | 235 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Or 32 pfx))
                          | 236 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_SatAddS 8 pfx))
                          | 237 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_SatAddS 16 pfx))
                          | 238 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_MaxS 16 pfx))
                          | 239 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Xor 32 pfx))
                          | 240 =>
                            (do
                              if (((bne mp MP_F2) || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let dst := (modrm_xreg modrm pfx)
                              let vl := (vex_vl pfx)
                              let src ← do (modrm_xrm modrm pfx)
                              match src with
                              | .XRM_mem m =>
                                (write_simd (vl := vl) dst (← (read_mem_ref (n := vl) m)))
                              | .XRM_reg _ => (raise_UD ()))
                          | 241 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_shift PS_Sll 16 pfx))
                          | 242 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_shift PS_Sll 32 pfx))
                          | 243 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_shift PS_Sll 64 pfx))
                          | 244 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Pmuludq 64 pfx))
                          | 245 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Pmaddwd 32 pfx))
                          | 246 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Psadbw 64 pfx))
                          | 247 =>
                            (do
                              if (((bne mp MP_66) || (((pfx.vex_vvvv != 0) || pfx.vex_l) : Bool)) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let src := (modrm_xreg modrm pfx)
                              let dest ← do (modrm_xrm modrm pfx)
                              match dest with
                              | .XRM_reg xi =>
                                (maskmov_store (← (read_simd (vl := 128) src))
                                  (← (read_simd (vl := 128) xi)) pfx)
                              | .XRM_mem _ => (raise_UD ()))
                          | 248 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Sub 8 pfx))
                          | 249 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Sub 16 pfx))
                          | 250 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Sub 32 pfx))
                          | 251 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Sub 64 pfx))
                          | 252 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Add 8 pfx))
                          | 253 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Add 16 pfx))
                          | 254 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (vex_exec_binop PB_Add 32 pfx))
                          | _ => (raise_UD ())))))))

