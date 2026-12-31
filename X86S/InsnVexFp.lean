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

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_vex_0f_fp (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  match op with
  | 16 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          if ((pfx.vex_vvvv != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let vl := (vex_vl pfx)
          (write_simd (vl := vl) dst (← (decode_vex_src (vl := vl) src))))
      | .MP_66 =>
        (do
          if ((pfx.vex_vvvv != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let vl := (vex_vl pfx)
          (write_simd (vl := vl) dst (← (decode_vex_src (vl := vl) src))))
      | .MP_F3 =>
        (do
          match src with
          | .XRM_reg xi =>
            (do
              let src2 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let src3 ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              (write_simd (vl := 128) dst
                ((Sail.BitVec.extractLsb src2 127 32) +++ (Sail.BitVec.extractLsb src3 31 0))))
          | .XRM_mem m =>
            (do
              if ((pfx.vex_vvvv != 0) : Bool)
              then (raise_UD ())
              else (pure ())
              let data ← (( do (read_memref_val (os := 32) m) ) : SailM dword )
              (write_simd (vl := 128) dst ((zeros (n := 96)) +++ data))))
      | .MP_F2 =>
        (do
          match src with
          | .XRM_reg xi =>
            (do
              let src2 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let src3 ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              (write_simd (vl := 128) dst
                ((Sail.BitVec.extractLsb src2 127 64) +++ (Sail.BitVec.extractLsb src3 63 0))))
          | .XRM_mem m =>
            (do
              if ((pfx.vex_vvvv != 0) : Bool)
              then (raise_UD ())
              else (pure ())
              let data ← (( do (read_memref_val (os := 64) m) ) : SailM qword )
              (write_simd (vl := 128) dst ((zeros (n := 64)) +++ data)))))
  | 17 =>
    (do
      let modrm ← do (fetch 1)
      let src := (modrm_xreg modrm pfx)
      let dest ← do (modrm_xrm modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          if ((pfx.vex_vvvv != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let vl := (vex_vl pfx)
          match dest with
          | .XRM_reg xi => (write_simd (vl := vl) xi (← (read_simd (vl := vl) src)))
          | .XRM_mem m => (write_mem_ref (n := vl) m (← (read_simd (vl := vl) src))))
      | .MP_66 =>
        (do
          if ((pfx.vex_vvvv != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let vl := (vex_vl pfx)
          match dest with
          | .XRM_reg xi => (write_simd (vl := vl) xi (← (read_simd (vl := vl) src)))
          | .XRM_mem m => (write_mem_ref (n := vl) m (← (read_simd (vl := vl) src))))
      | .MP_F3 =>
        (do
          match dest with
          | .XRM_reg xi =>
            (do
              let src2 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let src3 ← (( do (read_simd (vl := 128) src) ) : SailM xmmword )
              (write_simd (vl := 128) xi
                ((Sail.BitVec.extractLsb src2 127 32) +++ (Sail.BitVec.extractLsb src3 31 0))))
          | .XRM_mem m =>
            (do
              if ((pfx.vex_vvvv != 0) : Bool)
              then (raise_UD ())
              else (pure ())
              (write_memref_val (os := ((31 -i 0) +i 1)) m
                (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 31 0))))
      | .MP_F2 =>
        (do
          match dest with
          | .XRM_reg xi =>
            (do
              let src2 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let src3 ← (( do (read_simd (vl := 128) src) ) : SailM xmmword )
              (write_simd (vl := 128) xi
                ((Sail.BitVec.extractLsb src2 127 64) +++ (Sail.BitVec.extractLsb src3 63 0))))
          | .XRM_mem m =>
            (do
              if ((pfx.vex_vvvv != 0) : Bool)
              then (raise_UD ())
              else (pure ())
              (write_memref_val (os := ((63 -i 0) +i 1)) m
                (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 63 0)))))
  | 18 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (modrm_xreg modrm pfx)
      let src2 ← do (modrm_xrm modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          match src2 with
          | .XRM_reg xi =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let src2 ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              (write_simd (vl := 128) dst
                ((Sail.BitVec.extractLsb src1 127 64) +++ (Sail.BitVec.extractLsb src2 127 64))))
          | .XRM_mem m =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let data ← (( do (read_memref_val (os := 64) m) ) : SailM qword )
              (write_simd (vl := 128) dst ((Sail.BitVec.extractLsb src1 127 64) +++ data))))
      | .MP_66 =>
        (do
          match src2 with
          | .XRM_mem m =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let data ← (( do (read_memref_val (os := 64) m) ) : SailM qword )
              (write_simd (vl := 128) dst ((Sail.BitVec.extractLsb src1 127 64) +++ data)))
          | _ => (raise_UD ()))
      | .MP_F3 =>
        (do
          if ((pfx.vex_vvvv != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let vl := (vex_vl pfx)
          let src ← do (decode_vex_src (vl := vl) src2)
          let r : ymmword := (zeros (n := 256))
          let r ← (( do
            let loop_i_lower := 0
            let loop_i_upper := ((Int.tdiv vl 64) -i 1)
            let mut loop_vars := r
            for i in [loop_i_lower:loop_i_upper:1]i do
              let r := loop_vars
              loop_vars :=
                let lo := (i *i 64)
                let even := (velem_nat 32 src (i *i 2))
                let r : ymmword := (Sail.BitVec.updateSubrange r (lo +i 63) (lo +i 32) even)
                (Sail.BitVec.updateSubrange r (lo +i 31) lo even)
            (pure loop_vars) ) : SailM (BitVec 256) )
          (write_simd (vl := vl) dst (Sail.BitVec.extractLsb r (vl -i 1) 0)))
      | .MP_F2 =>
        (do
          if ((pfx.vex_vvvv != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          if (pfx.vex_l : Bool)
          then
            (do
              let src ← do (decode_vex_src (vl := 256) src2)
              let lo := (Sail.BitVec.extractLsb src 63 0)
              let hi := (Sail.BitVec.extractLsb src 191 128)
              (write_simd (vl := 256) dst (hi +++ (hi +++ (lo +++ lo)))))
          else
            (do
              let lo ← (( do (decode_scalar_src (eb := 64) src2) ) : SailM qword )
              (write_simd (vl := 128) dst (lo +++ lo)))))
  | 19 =>
    (do
      if ((pfx.vex_l || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let src := (modrm_xreg modrm pfx)
      let dest ← do (modrm_rm modrm pfx)
      (write_mem_rm (n := 64) dest (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 63 0)))
  | 20 =>
    (do
      match mp with
      | .MP_NONE => (vex_exec_unpack 32 0 pfx)
      | .MP_66 => (vex_exec_unpack 64 0 pfx)
      | _ => (raise_UD ()))
  | 21 =>
    (do
      match mp with
      | .MP_NONE => (vex_exec_unpack 32 64 pfx)
      | .MP_66 => (vex_exec_unpack 64 64 pfx)
      | _ => (raise_UD ()))
  | 22 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (modrm_xreg modrm pfx)
      let src2 ← do (modrm_xrm modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          match src2 with
          | .XRM_reg xi =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let src2 ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              (write_simd (vl := 128) dst
                ((Sail.BitVec.extractLsb src2 63 0) +++ (Sail.BitVec.extractLsb src1 63 0))))
          | .XRM_mem m =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let data ← (( do (read_memref_val (os := 64) m) ) : SailM qword )
              (write_simd (vl := 128) dst (data +++ (Sail.BitVec.extractLsb src1 63 0)))))
      | .MP_66 =>
        (do
          match src2 with
          | .XRM_mem m =>
            (do
              let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
              let data ← (( do (read_memref_val (os := 64) m) ) : SailM qword )
              (write_simd (vl := 128) dst (data +++ (Sail.BitVec.extractLsb src1 63 0))))
          | _ => (raise_UD ()))
      | .MP_F2 => (raise_UD ())
      | .MP_F3 =>
        (do
          if ((pfx.vex_vvvv != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          let vl := (vex_vl pfx)
          let src ← do (decode_vex_src (vl := vl) src2)
          let r : ymmword := (zeros (n := 256))
          let r ← (( do
            let loop_i_lower := 0
            let loop_i_upper := ((Int.tdiv vl 64) -i 1)
            let mut loop_vars_1 := r
            for i in [loop_i_lower:loop_i_upper:1]i do
              let r := loop_vars_1
              loop_vars_1 :=
                let lo := (i *i 64)
                let odd := (velem_nat 32 src ((i *i 2) +i 1))
                let r : ymmword := (Sail.BitVec.updateSubrange r (lo +i 63) (lo +i 32) odd)
                (Sail.BitVec.updateSubrange r (lo +i 31) lo odd)
            (pure loop_vars_1) ) : SailM (BitVec 256) )
          (write_simd (vl := vl) dst (Sail.BitVec.extractLsb r (vl -i 1) 0))))
  | 23 =>
    (do
      if ((pfx.vex_l || ((pfx.vex_vvvv != 0) : Bool)) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let src := (modrm_xreg modrm pfx)
      let dest ← do (modrm_rm modrm pfx)
      (write_mem_rm (n := 64) dest (Sail.BitVec.extractLsb (← (read_simd (vl := 128) src)) 127 64)))
  | 40 =>
    (do
      if ((pfx.vex_vvvv != 0) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let dst := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      let vl := (vex_vl pfx)
      match src with
      | .XRM_reg xi => (write_simd (vl := vl) dst (← (read_simd (vl := vl) xi)))
      | .XRM_mem m =>
        (do
          let align : Int :=
            if (pfx.vex_l : Bool)
            then 32
            else 16
          if (((Int.tmod (BitVec.toNatInt (← (seg_linear m 0))) align) != 0) : Bool)
          then (raise_GP0 ())
          else (pure ())
          (write_simd (vl := vl) dst (← (read_mem_ref (n := vl) m)))))
  | 41 =>
    (do
      if ((pfx.vex_vvvv != 0) : Bool)
      then (raise_UD ())
      else (pure ())
      let modrm ← do (fetch 1)
      let src := (modrm_xreg modrm pfx)
      let dest ← do (modrm_xrm modrm pfx)
      let vl := (vex_vl pfx)
      match dest with
      | .XRM_reg xi => (write_simd (vl := vl) xi (← (read_simd (vl := vl) src)))
      | .XRM_mem m =>
        (do
          let align : Int :=
            if (pfx.vex_l : Bool)
            then 32
            else 16
          if (((Int.tmod (BitVec.toNatInt (← (seg_linear m 0))) align) != 0) : Bool)
          then (raise_GP0 ())
          else (pure ())
          (write_mem_ref (n := vl) m (← (read_simd (vl := vl) src)))))
  | 42 =>
    (do
      let modrm ← do (fetch 1)
      let dst := (modrm_xreg modrm pfx)
      let src ← do (modrm_rm modrm pfx)
      let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword )
      let _ ← do (__take_fp_flags ())
      match mp with
      | .MP_F3 =>
        (do
          if (((← (vex_gpr_size pfx)) == 64) : Bool)
          then
            (do
              let x ← (( do (read_rm_val (os := 64) src) ) : SailM qword )
              (write_vex_fp (vl := 128) dst
                ((Sail.BitVec.extractLsb src1 127 32) +++ (← (__int64_to_f32 x)))))
          else
            (do
              let x ← (( do (read_rm_val (os := 32) src) ) : SailM dword )
              (write_vex_fp (vl := 128) dst
                ((Sail.BitVec.extractLsb src1 127 32) +++ (← (__int32_to_f32 x))))))
      | .MP_F2 =>
        (do
          if (((← (vex_gpr_size pfx)) == 64) : Bool)
          then
            (do
              let x ← (( do (read_rm_val (os := 64) src) ) : SailM qword )
              (write_vex_fp (vl := 128) dst
                ((Sail.BitVec.extractLsb src1 127 64) +++ (← (__int64_to_f64 x)))))
          else
            (do
              let x ← (( do (read_rm_val (os := 32) src) ) : SailM dword )
              (write_vex_fp (vl := 128) dst
                ((Sail.BitVec.extractLsb src1 127 64) +++ (← (__int32_to_f64 x))))))
      | _ => (raise_UD ()))
  | 43 =>
    (do
      if ((pfx.vex_vvvv != 0) : Bool)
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
              if (((Int.tmod (BitVec.toNatInt (← (seg_linear m 0))) 32) != 0) : Bool)
              then (raise_GP0 ())
              else (pure ())
              (write_mem_ref (n := 256) m (← (read_simd (vl := 256) src))))
          else
            (do
              if (((Int.tmod (BitVec.toNatInt (← (seg_linear m 0))) 16) != 0) : Bool)
              then (raise_GP0 ())
              else (pure ())
              (write_mem_ref (n := 128) m (← (read_simd (vl := 128) src)))))
      | .XRM_reg _ => (raise_UD ()))
  | 44 =>
    (do
      let modrm ← do (fetch 1)
      let src2 ← do (modrm_xrm modrm pfx)
      let dst_gpr := (modrm_reg modrm pfx)
      let _ ← do (__take_fp_flags ())
      match mp with
      | .MP_F3 =>
        (do
          let src ← (( do (decode_scalar_src (eb := 32) src2) ) : SailM dword )
          if (((← (vex_gpr_size pfx)) == 64) : Bool)
          then
            (write_gpr_ref (os := 64) dst_gpr (← (sse_fp_result (← (__f32_to_int64_trunc src)))))
          else
            (write_gpr_ref (os := 32) dst_gpr (← (sse_fp_result (← (__f32_to_int32_trunc src))))))
      | .MP_F2 =>
        (do
          let src ← (( do (decode_scalar_src (eb := 64) src2) ) : SailM qword )
          if (((← (vex_gpr_size pfx)) == 64) : Bool)
          then
            (write_gpr_ref (os := 64) dst_gpr (← (sse_fp_result (← (__f64_to_int64_trunc src)))))
          else
            (write_gpr_ref (os := 32) dst_gpr (← (sse_fp_result (← (__f64_to_int32_trunc src))))))
      | _ => (raise_UD ()))
  | 45 =>
    (do
      let modrm ← do (fetch 1)
      let reg := (modrm_reg modrm pfx)
      let src2 ← do (modrm_xrm modrm pfx)
      let _ ← do (__take_fp_flags ())
      match mp with
      | .MP_F3 =>
        (do
          let src ← (( do (decode_scalar_src (eb := 32) src2) ) : SailM dword )
          if (((← (vex_gpr_size pfx)) == 64) : Bool)
          then (write_gpr_ref (os := 64) reg (← (sse_fp_result (← (__f32_to_int64 src)))))
          else (write_gpr_ref (os := 32) reg (← (sse_fp_result (← (__f32_to_int32 src))))))
      | .MP_F2 =>
        (do
          let src ← (( do (decode_scalar_src (eb := 64) src2) ) : SailM qword )
          if (((← (vex_gpr_size pfx)) == 64) : Bool)
          then (write_gpr_ref (os := 64) reg (← (sse_fp_result (← (__f64_to_int64 src)))))
          else (write_gpr_ref (os := 32) reg (← (sse_fp_result (← (__f64_to_int32 src))))))
      | _ => (raise_UD ()))
  | op =>
    (do
      if (((op == 46) || (op == 47)) : Bool)
      then
        (do
          if ((pfx.vex_vvvv != 0) : Bool)
          then (raise_UD ())
          else (pure ())
          if (((bne mp MP_NONE) && (bne mp MP_66)) : Bool)
          then (raise_UD ())
          else (pure ())
          let modrm ← do (fetch 1)
          let xreg := (modrm_xreg modrm pfx)
          let src2 ← do (modrm_xrm modrm pfx)
          let eb : Int :=
            if ((mp == MP_NONE) : Bool)
            then 32
            else 64
          (simd_comi eb xreg src2 (op == 47) false))
      else
        (do
          match op with
          | 80 =>
            (do
              let modrm ← do (fetch 1)
              let reg := (modrm_reg modrm pfx)
              let xi ← do (xrm_reg (← (modrm_xrm modrm pfx)))
              if ((pfx.vex_vvvv != 0) : Bool)
              then (raise_UD ())
              else (pure ())
              match mp with
              | .MP_NONE =>
                (do
                  if (pfx.vex_l : Bool)
                  then
                    (do
                      let src ← (( do (read_simd (vl := 256) xi) ) : SailM ymmword )
                      let mask : byte :=
                        ((BitVec.access src 255) +++ ((BitVec.access src 223) +++ ((BitVec.access
                                src 191) +++ ((BitVec.access src 159) +++ ((BitVec.access src 127) +++ ((BitVec.access
                                      src 95) +++ ((BitVec.access src 63) +++ (BitVec.access src 31))))))))
                      (write_gpr_ref (os := 32) reg (zero_extend (m := 32) mask)))
                  else
                    (do
                      let src ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
                      let mask : (BitVec 4) :=
                        ((BitVec.access src 127) +++ ((BitVec.access src 95) +++ ((BitVec.access src
                                63) +++ (BitVec.access src 31))))
                      (write_gpr_ref (os := 32) reg (zero_extend (m := 32) mask))))
              | .MP_66 =>
                (do
                  if (pfx.vex_l : Bool)
                  then
                    (do
                      let src ← (( do (read_simd (vl := 256) xi) ) : SailM ymmword )
                      let mask : (BitVec 4) :=
                        ((BitVec.access src 255) +++ ((BitVec.access src 191) +++ ((BitVec.access
                                src 127) +++ (BitVec.access src 63))))
                      (write_gpr_ref (os := 32) reg (zero_extend (m := 32) mask)))
                  else
                    (do
                      let src ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
                      let mask : (BitVec 2) := ((BitVec.access src 127) +++ (BitVec.access src 63))
                      (write_gpr_ref (os := 32) reg (zero_extend (m := 32) mask))))
              | _ => (raise_UD ()))
          | op =>
            (do
              if (((81 ≤b op) && (op ≤b 95)) : Bool)
              then
                (do
                  let modrm ← do (fetch 1)
                  let dst := (modrm_xreg modrm pfx)
                  let src ← do (modrm_xrm modrm pfx)
                  let col : Nat := (op -i 80)
                  let vl := (vex_vl pfx)
                  let src1 ← (( do (read_simd (vl := 256) pfx.vex_vvvv) ) : SailM ymmword )
                  let src2 ← (( do
                    if (((col == 10) && (mp == MP_NONE)) : Bool)
                    then (pure (zero_extend (m := 256) (← (decode_vex_half_src pfx src))))
                    else
                      (do
                        if (((mp == MP_F3) && (col != 11)) : Bool)
                        then do
                          (pure (zero_extend (m := 256) (← (decode_scalar_src (eb := 32) src))))
                        else
                          (do
                            if ((mp == MP_F2) : Bool)
                            then do
                              (pure (zero_extend (m := 256) (← (decode_scalar_src (eb := 64) src))))
                            else do
                              (pure (zero_extend (m := 256) (← (decode_vex_src (vl := vl) src))))))
                    ) : SailM ymmword )
                  let _ ← do (__take_fp_flags ())
                  match col with
                  | 1 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (do
                          if ((pfx.vex_vvvv != 0) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (write_vex_fp (vl := vl) dst
                            (← (packed_unop PU_FSqrt 32 (Sail.BitVec.extractLsb src2 (vl -i 1) 0)))))
                      | .MP_66 =>
                        (do
                          if ((pfx.vex_vvvv != 0) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (write_vex_fp (vl := vl) dst
                            (← (packed_unop PU_FSqrt 64 (Sail.BitVec.extractLsb src2 (vl -i 1) 0)))))
                      | .MP_F3 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (fp_sqrt
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | .MP_F2 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 64) +++ (← (fp_sqrt
                                (Sail.BitVec.extractLsb src2 63 0))))))
                  | 2 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (do
                          if ((pfx.vex_vvvv != 0) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (write_simd (vl := vl) dst
                            (← (packed_unop PU_FRsqrt 32 (Sail.BitVec.extractLsb src2 (vl -i 1) 0)))))
                      | .MP_F3 =>
                        (write_simd (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (fp_rsqrt
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | _ => (raise_UD ()))
                  | 3 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (do
                          if ((pfx.vex_vvvv != 0) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (write_simd (vl := vl) dst
                            (← (packed_unop PU_FRcp 32 (Sail.BitVec.extractLsb src2 (vl -i 1) 0)))))
                      | .MP_F3 =>
                        (write_simd (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (fp_rcp
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | _ => (raise_UD ()))
                  | 4 =>
                    (write_simd (vl := vl) dst
                      ((Sail.BitVec.extractLsb src1 (vl -i 1) 0) &&& (Sail.BitVec.extractLsb src2
                          (vl -i 1) 0)))
                  | 5 =>
                    (write_simd (vl := vl) dst
                      ((Complement.complement (Sail.BitVec.extractLsb src1 (vl -i 1) 0)) &&& (Sail.BitVec.extractLsb
                          src2 (vl -i 1) 0)))
                  | 6 =>
                    (write_simd (vl := vl) dst
                      ((Sail.BitVec.extractLsb src1 (vl -i 1) 0) ||| (Sail.BitVec.extractLsb src2
                          (vl -i 1) 0)))
                  | 7 =>
                    (write_simd (vl := vl) dst
                      ((Sail.BitVec.extractLsb src1 (vl -i 1) 0) ^^^ (Sail.BitVec.extractLsb src2
                          (vl -i 1) 0)))
                  | 8 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FAdd 32 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_66 =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FAdd 64 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_F3 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (fp_add
                                (Sail.BitVec.extractLsb src1 31 0)
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | .MP_F2 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 64) +++ (← (fp_add
                                (Sail.BitVec.extractLsb src1 63 0)
                                (Sail.BitVec.extractLsb src2 63 0))))))
                  | 9 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FMul 32 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_66 =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FMul 64 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_F3 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (fp_mul
                                (Sail.BitVec.extractLsb src1 31 0)
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | .MP_F2 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 64) +++ (← (fp_mul
                                (Sail.BitVec.extractLsb src1 63 0)
                                (Sail.BitVec.extractLsb src2 63 0))))))
                  | 10 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (do
                          if ((pfx.vex_vvvv != 0) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let r : ymmword := (zeros (n := 256))
                          let n : Int :=
                            if (pfx.vex_l : Bool)
                            then 4
                            else 2
                          let r ← (( do
                            let loop_i_lower := 0
                            let loop_i_upper := (n -i 1)
                            let mut loop_vars_2 := r
                            for i in [loop_i_lower:loop_i_upper:1]i do
                              let r := loop_vars_2
                              loop_vars_2 ← do
                                (pure (Sail.BitVec.updateSubrange r ((i *i 64) +i 63) (i *i 64)
                                    (← (__f32_to_f64
                                        (Sail.BitVec.extractLsb src2 ((i *i 32) +i 31) (i *i 32))))))
                            (pure loop_vars_2) ) : SailM (BitVec 256) )
                          (write_vex_fp (vl := vl) dst (Sail.BitVec.extractLsb r (vl -i 1) 0)))
                      | .MP_66 =>
                        (do
                          if ((pfx.vex_vvvv != 0) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let n : Int :=
                            if (pfx.vex_l : Bool)
                            then 4
                            else 2
                          let r : xmmword := (zeros (n := 128))
                          let r ← (( do
                            let loop_i_lower := 0
                            let loop_i_upper := (n -i 1)
                            let mut loop_vars_3 := r
                            for i in [loop_i_lower:loop_i_upper:1]i do
                              let r := loop_vars_3
                              loop_vars_3 ← do
                                (pure (Sail.BitVec.updateSubrange r ((i *i 32) +i 31) (i *i 32)
                                    (← (__f64_to_f32
                                        (Sail.BitVec.extractLsb src2 ((i *i 64) +i 63) (i *i 64))))))
                            (pure loop_vars_3) ) : SailM (BitVec 128) )
                          (write_vex_fp (vl := 128) dst r))
                      | .MP_F3 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 64) +++ (← (__f32_to_f64
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | .MP_F2 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (__f64_to_f32
                                (Sail.BitVec.extractLsb src2 63 0))))))
                  | 11 =>
                    (do
                      if ((pfx.vex_vvvv != 0) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      match mp with
                      | .MP_NONE =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_unop PU_CvtDQ2PS 32 (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_66 =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_unop PU_CvtPS2DQ 32 (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_F3 =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_unop PU_CvtTPS2DQ 32
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | _ => (raise_UD ()))
                  | 12 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FSub 32 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_66 =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FSub 64 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_F3 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (fp_sub
                                (Sail.BitVec.extractLsb src1 31 0)
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | .MP_F2 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 64) +++ (← (fp_sub
                                (Sail.BitVec.extractLsb src1 63 0)
                                (Sail.BitVec.extractLsb src2 63 0))))))
                  | 13 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FMin 32 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_66 =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FMin 64 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_F3 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (fp_min
                                (Sail.BitVec.extractLsb src1 31 0)
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | .MP_F2 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 64) +++ (← (fp_min
                                (Sail.BitVec.extractLsb src1 63 0)
                                (Sail.BitVec.extractLsb src2 63 0))))))
                  | 14 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FDiv 32 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_66 =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FDiv 64 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_F3 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (fp_div
                                (Sail.BitVec.extractLsb src1 31 0)
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | .MP_F2 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 64) +++ (← (fp_div
                                (Sail.BitVec.extractLsb src1 63 0)
                                (Sail.BitVec.extractLsb src2 63 0))))))
                  | 15 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FMax 32 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_66 =>
                        (write_vex_fp (vl := vl) dst
                          (← (packed_binop PB_FMax 64 (Sail.BitVec.extractLsb src1 (vl -i 1) 0)
                              (Sail.BitVec.extractLsb src2 (vl -i 1) 0))))
                      | .MP_F3 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 32) +++ (← (fp_max
                                (Sail.BitVec.extractLsb src1 31 0)
                                (Sail.BitVec.extractLsb src2 31 0)))))
                      | .MP_F2 =>
                        (write_vex_fp (vl := 128) dst
                          ((Sail.BitVec.extractLsb src1 127 64) +++ (← (fp_max
                                (Sail.BitVec.extractLsb src1 63 0)
                                (Sail.BitVec.extractLsb src2 63 0))))))
                  | _ => (raise_UD ()))
              else
                (do
                  match op with
                  | 194 =>
                    (do
                      let modrm ← do (fetch 1)
                      let dst := (modrm_xreg modrm pfx)
                      let src ← do (modrm_xrm modrm pfx)
                      let imm ← do (fetch 1)
                      let pred : (BitVec 5) := (Sail.BitVec.extractLsb imm 4 0)
                      let _ ← do (__take_fp_flags ())
                      match mp with
                      | .MP_NONE =>
                        (do
                          let vl := (vex_vl pfx)
                          (write_vex_fp (vl := vl) dst
                            (← (packed_cmp_pred 32 (← (read_simd (vl := vl) pfx.vex_vvvv))
                                (← (decode_vex_src (vl := vl) src)) pred))))
                      | .MP_66 =>
                        (do
                          let vl := (vex_vl pfx)
                          (write_vex_fp (vl := vl) dst
                            (← (packed_cmp_pred 64 (← (read_simd (vl := vl) pfx.vex_vvvv))
                                (← (decode_vex_src (vl := vl) src)) pred))))
                      | .MP_F3 =>
                        (do
                          let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword
                            )
                          let src2 ← (( do (decode_scalar_src (eb := 32) src) ) : SailM dword )
                          (write_vex_fp (vl := 128) dst
                            ((Sail.BitVec.extractLsb src1 127 32) +++ (← (cmp_pred
                                  (Sail.BitVec.extractLsb src1 31 0) src2 pred)))))
                      | .MP_F2 =>
                        (do
                          let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM xmmword
                            )
                          let src2 ← (( do (decode_scalar_src (eb := 64) src) ) : SailM qword )
                          (write_vex_fp (vl := 128) dst
                            ((Sail.BitVec.extractLsb src1 127 64) +++ (← (cmp_pred
                                  (Sail.BitVec.extractLsb src1 63 0) src2 pred))))))
                  | 198 =>
                    (do
                      let modrm ← do (fetch 1)
                      let dst := (modrm_xreg modrm pfx)
                      let src ← do (modrm_xrm modrm pfx)
                      let imm ← do (fetch 1)
                      match mp with
                      | .MP_NONE =>
                        (do
                          let s0 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 1 0))
                          let s1 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 3 2))
                          let s2 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 5 4))
                          let s3 : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 7 6))
                          if (pfx.vex_l : Bool)
                          then
                            (do
                              let src1 ← (( do (read_simd (vl := 256) pfx.vex_vvvv) ) : SailM
                                ymmword )
                              let src2 ← (( do (decode_vex_src (vl := 256) src) ) : SailM ymmword
                                )
                              let r0 : dword := (velem_nat 32 src1 s0)
                              let r1 : dword := (velem_nat 32 src1 s1)
                              let r2 : dword := (velem_nat 32 src2 s2)
                              let r3 : dword := (velem_nat 32 src2 s3)
                              let r4 : dword := (velem_nat 32 src1 (s0 +i 4))
                              let r5 : dword := (velem_nat 32 src1 (s1 +i 4))
                              let r6 : dword := (velem_nat 32 src2 (s2 +i 4))
                              let r7 : dword := (velem_nat 32 src2 (s3 +i 4))
                              (write_simd (vl := 256) dst
                                (r7 +++ (r6 +++ (r5 +++ (r4 +++ (r3 +++ (r2 +++ (r1 +++ r0)))))))))
                          else
                            (do
                              let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM
                                xmmword )
                              let src2 ← (( do (decode_vex_src (vl := 128) src) ) : SailM xmmword
                                )
                              let r0 : dword := (velem_nat 32 src1 s0)
                              let r1 : dword := (velem_nat 32 src1 s1)
                              let r2 : dword := (velem_nat 32 src2 s2)
                              let r3 : dword := (velem_nat 32 src2 s3)
                              (write_simd (vl := 128) dst (r3 +++ (r2 +++ (r1 +++ r0))))))
                      | .MP_66 =>
                        (do
                          if (pfx.vex_l : Bool)
                          then
                            (do
                              let src1 ← (( do (read_simd (vl := 256) pfx.vex_vvvv) ) : SailM
                                ymmword )
                              let src2 ← (( do (decode_vex_src (vl := 256) src) ) : SailM ymmword
                                )
                              let r0 : qword :=
                                (blend (Sail.BitVec.extractLsb src1 63 0)
                                  (Sail.BitVec.extractLsb src1 127 64) (BitVec.access imm 0))
                              let r1 : qword :=
                                (blend (Sail.BitVec.extractLsb src2 63 0)
                                  (Sail.BitVec.extractLsb src2 127 64) (BitVec.access imm 1))
                              let r2 : qword :=
                                (blend (Sail.BitVec.extractLsb src1 191 128)
                                  (Sail.BitVec.extractLsb src1 255 192) (BitVec.access imm 2))
                              let r3 : qword :=
                                (blend (Sail.BitVec.extractLsb src2 191 128)
                                  (Sail.BitVec.extractLsb src2 255 192) (BitVec.access imm 3))
                              (write_simd (vl := 256) dst (r3 +++ (r2 +++ (r1 +++ r0)))))
                          else
                            (do
                              let src1 ← (( do (read_simd (vl := 128) pfx.vex_vvvv) ) : SailM
                                xmmword )
                              let src2 ← (( do (decode_vex_src (vl := 128) src) ) : SailM xmmword
                                )
                              let r0 : qword :=
                                (blend (Sail.BitVec.extractLsb src1 63 0)
                                  (Sail.BitVec.extractLsb src1 127 64) (BitVec.access imm 0))
                              let r1 : qword :=
                                (blend (Sail.BitVec.extractLsb src2 63 0)
                                  (Sail.BitVec.extractLsb src2 127 64) (BitVec.access imm 1))
                              (write_simd (vl := 128) dst (r1 +++ r0))))
                      | _ => (raise_UD ()))
                  | _ => (raise_UD ())))))

