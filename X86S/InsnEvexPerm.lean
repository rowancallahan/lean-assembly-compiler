import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Regs
import X86S.Exceptions
import X86S.Operands
import X86S.InsnSimd
import X86S.InsnPrefixes
import X86S.InsnModrm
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

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_vpshufbitqmb (ctrl : (BitVec k_vl)) (src : (BitVec k_vl)) : (BitVec 64) := Id.run do
  let r : qword := (zeros (n := 64))
  let loop_lane_lower := 0
  let loop_lane_upper := ((Int.tdiv (Sail.BitVec.length src) 64) -i 1)
  let mut loop_vars := r
  for lane in [loop_lane_lower:loop_lane_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let s := (velem_nat 64 src lane)
      let loop_i_lower := 0
      let loop_i_upper := 7
      let mut loop_vars_1 := r
      for i in [loop_i_lower:loop_i_upper:1]i do
        let r := loop_vars_1
        loop_vars_1 :=
          let bit_idx : Nat :=
            (BitVec.toNatInt (Sail.BitVec.extractLsb (velem_nat 8 ctrl ((lane *i 8) +i i)) 5 0))
          (BitVec.update r ((lane *i 8) +i i) (BitVec.access s bit_idx))
      (pure loop_vars_1)
  (pure loop_vars)

/-- Type quantifiers: size : Nat, eb : Nat, List.elem size [8, 16, 32, 64, 128, 256] ∧
  List.elem eb [8, 16, 32, 64] ∧ eb ≤ size -/
def evex_broadcast_input {size : _} (src : XRM) (pfx : Prefixes) (eb : Nat) : SailM (BitVec size) := do
  match src with
  | .XRM_reg xi =>
    (do
      if ((size >b 64) : Bool)
      then (raise_UD ())
      else (pure (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xi) (size -i 1) 0)))
  | .XRM_mem m =>
    (do
      if ((pfx.evex_aaa == 0) : Bool)
      then (read_mem_ref (n := size) m)
      else
        (do
          let k ← do (read_kreg pfx.evex_aaa)
          let mask : qword := (zeros (n := 64))
          let mask ← (( do
            let loop_i_lower := 0
            let loop_i_upper ← do (pure ((Int.tdiv (← (evex_vl pfx)) size) -i 1))
            let mut loop_vars := mask
            for i in [loop_i_lower:loop_i_upper:1]i do
              let mask := loop_vars
              loop_vars := (mask ||| (shiftr k (i *i (Int.tdiv size eb))))
            (pure loop_vars) ) : SailM (BitVec 64) )
          (simd_masked_load (vl := size) m mask eb)))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_evex_perm (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  match op with
  | op =>
    (do
      if (((op == 24) || ((op == 25) || ((op == 88) || (op == 89)))) : Bool)
      then
        (do
          if ((bne mp MP_66) : Bool)
          then (raise_UD ())
          else (pure ())
          let modrm ← do (fetch 1)
          let dst := (evex_reg_idx modrm pfx)
          let vl ← do (evex_vl pfx)
          let x2 : Bool := (((op == 25) || (op == 89)) && (! pfx.rex_w))
          if (x2 : Bool)
          then
            (do
              if (((op == 25) && (vl == 128)) : Bool)
              then (raise_UD ())
              else (pure ())
              let src ← do (modrm_xrm_evex modrm pfx 8)
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32)))
                (broadcast (vl := vl) (← (evex_broadcast_input (size := 64) src pfx 32)))))
          else
            (do
              let eb := (evex_elem pfx)
              let src ← do (modrm_xrm_evex modrm pfx (Int.tdiv eb 8))
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                (broadcast (vl := vl) (← (evex_broadcast_input (size := eb) src pfx eb))))))
      else
        (do
          match op with
          | 123 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let elem ← (( do
                (pure (Sail.BitVec.extractLsb (← (read_gpr (os := 32) (modrm_rm_reg modrm pfx)))
                    15 0)) ) : SailM word )
              let vl ← do (evex_vl pfx)
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 16))) (broadcast (vl := vl) elem)))
          | 124 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let vl ← do (evex_vl pfx)
              if (((← (vex_gpr_size pfx)) == 64) : Bool)
              then
                (do
                  let src ← do (modrm_rm_evex modrm pfx 8)
                  let elem ← (( do (read_rm_val (os := 64) src) ) : SailM qword )
                  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 64)))
                    (broadcast (vl := vl) elem)))
              else
                (do
                  let src ← do (modrm_rm_evex modrm pfx 4)
                  let elem ← (( do (read_rm_val (os := 32) src) ) : SailM dword )
                  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32)))
                    (broadcast (vl := vl) elem))))
          | op =>
            (do
              if (((op == 120) || (op == 121)) : Bool)
              then
                (do
                  if ((bne mp MP_66) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let modrm ← do (fetch 1)
                  let dst := (evex_reg_idx modrm pfx)
                  let src ← do
                    (modrm_xrm_evex modrm pfx
                      (if ((op == 120) : Bool)
                      then 1
                      else 2))
                  let eb : Int :=
                    if ((op == 120) : Bool)
                    then 8
                    else 16
                  let vl ← do (evex_vl pfx)
                  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                    (broadcast (vl := vl) (← (evex_broadcast_input (size := eb) src pfx eb)))))
              else
                (do
                  if (((op == 26) || (op == 90)) : Bool)
                  then
                    (do
                      if ((bne mp MP_66) : Bool)
                      then (raise_UD ())
                      else (pure ())
                      let (dst, src) ← do (fetch_modrm_evex pfx 16)
                      let eb := (evex_elem pfx)
                      let src ← (( do (evex_broadcast_input (size := 128) src pfx eb) ) : SailM
                        xmmword )
                      match pfx.evex_ll with
                      | 1 => (evex_write dst (← (evex_wmask pfx (Int.tdiv 256 eb))) (src +++ src))
                      | 2 =>
                        (evex_write dst (← (evex_wmask pfx (Int.tdiv 512 eb)))
                          (src +++ (src +++ (src +++ src))))
                      | _ => (raise_UD ()))
                  else
                    (do
                      if (((op == 27) || (op == 91)) : Bool)
                      then
                        (do
                          if ((bne mp MP_66) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let (dst, src) ← do (fetch_modrm_evex pfx 32)
                          let eb := (evex_elem pfx)
                          let src ← (( do (evex_broadcast_input (size := 256) src pfx eb) ) :
                            SailM ymmword )
                          (evex_write dst (← (evex_wmask pfx (Int.tdiv 512 eb))) (src +++ src)))
                      else
                        (do
                          match op with
                          | 58 =>
                            (do
                              if ((mp == MP_66) : Bool)
                              then (evex_exec_binop PB_MinU 16 pfx)
                              else
                                (do
                                  if ((mp == MP_F3) : Bool)
                                  then
                                    (do
                                      if (pfx.rex_w : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      let modrm ← do (fetch 1)
                                      let dst := (evex_reg_idx modrm pfx)
                                      let vl ← do (evex_vl pfx)
                                      (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32)))
                                        (broadcast (vl := vl)
                                          (← do
                                            (pure (zero_extend (m := 32)
                                                (Sail.BitVec.extractLsb
                                                  (← (read_kreg
                                                      (BitVec.toNatInt
                                                        (Sail.BitVec.extractLsb modrm 2 0)))) 15 0)))))))
                                  else (raise_UD ())))
                          | 122 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let dst := (evex_reg_idx modrm pfx)
                              let elem ← (( do
                                (pure (Sail.BitVec.extractLsb
                                    (← (read_gpr (os := 32) (modrm_rm_reg modrm pfx))) 7 0)) ) :
                                SailM byte )
                              let vl ← do (evex_vl pfx)
                              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 8)))
                                (broadcast (vl := vl) elem)))
                          | 12 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let dst := (evex_reg_idx modrm pfx)
                              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                              let src1_idx := pfx.evex_vvvvv
                              let vl ← do (evex_vl pfx)
                              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32)))
                                (avx_vpermilps (vl := vl) (← (read_simd (vl := vl) src1_idx))
                                  (← (evex_bcast_src (vl := vl) src pfx 32)))))
                          | 13 =>
                            (do
                              if ((bne mp MP_66) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              let modrm ← do (fetch 1)
                              let dst := (evex_reg_idx modrm pfx)
                              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                              let src1_idx := pfx.evex_vvvvv
                              let vl ← do (evex_vl pfx)
                              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 64)))
                                (avx_vpermilpd (vl := vl) (← (read_simd (vl := vl) src1_idx))
                                  (← (evex_bcast_src (vl := vl) src pfx 64)))))
                          | op =>
                            (do
                              if (((op == 22) || (op == 54)) : Bool)
                              then
                                (do
                                  if ((bne mp MP_66) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let modrm ← do (fetch 1)
                                  let dst := (evex_reg_idx modrm pfx)
                                  let src ← do
                                    (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                  if ((pfx.evex_ll == 0) : Bool)
                                  then (raise_UD ())
                                  else (pure ())
                                  let eb := (evex_elem pfx)
                                  let vl ← do (evex_vl pfx)
                                  (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                                    (packed_permute eb (← (evex_bcast_src (vl := vl) src pfx eb))
                                      (← (read_simd (vl := vl) pfx.evex_vvvvv)))))
                              else
                                (do
                                  match op with
                                  | 0 =>
                                    (do
                                      if ((bne mp MP_66) : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      let (dst, src) ← do
                                        (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
                                      let vl ← do (evex_vl pfx)
                                      let ctrl ← do (evex_src (vl := vl) src)
                                      let data ← do (read_simd (vl := vl) pfx.evex_vvvvv)
                                      (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 8)))
                                        (← (packed_binop PB_Pshufb 128 data ctrl))))
                                  | 117 =>
                                    (do
                                      if ((bne mp MP_66) : Bool)
                                      then (raise_UD ())
                                      else (pure ())
                                      let modrm ← do (fetch 1)
                                      let dst := (evex_reg_idx modrm pfx)
                                      let src ← do
                                        (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                      let eb := (evex_elem_bw pfx)
                                      let vl ← do (evex_vl pfx)
                                      let idx ← do (read_simd (vl := vl) dst)
                                      (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                                        (packed_permute2 eb
                                          (← (read_simd (vl := vl) pfx.evex_vvvvv))
                                          (← (evex_src (vl := vl) src)) idx)))
                                  | op =>
                                    (do
                                      if (((op == 118) || (op == 119)) : Bool)
                                      then
                                        (do
                                          if ((bne mp MP_66) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          let modrm ← do (fetch 1)
                                          let dst := (evex_reg_idx modrm pfx)
                                          let src ← do
                                            (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
                                          let eb := (evex_elem pfx)
                                          let vl ← do (evex_vl pfx)
                                          let idx ← do (read_simd (vl := vl) dst)
                                          (evex_write dst (← (evex_wmask pfx (Int.tdiv vl eb)))
                                            (packed_permute2 eb
                                              (← (read_simd (vl := vl) pfx.evex_vvvvv))
                                              (← (evex_bcast_src (vl := vl) src pfx eb)) idx)))
                                      else
                                        (do
                                          if (((op == 126) || (op == 127)) : Bool)
                                          then
                                            (do
                                              if ((bne mp MP_66) : Bool)
                                              then (raise_UD ())
                                              else (pure ())
                                              let modrm ← do (fetch 1)
                                              let dst := (evex_reg_idx modrm pfx)
                                              let src ← do
                                                (modrm_xrm_evex modrm pfx
                                                  (← (evex_full_disp_n pfx)))
                                              let eb := (evex_elem pfx)
                                              let vl ← do (evex_vl pfx)
                                              (evex_write dst
                                                (← (evex_wmask pfx (Int.tdiv vl eb)))
                                                (packed_permute2 eb (← (read_simd (vl := vl) dst))
                                                  (← (evex_bcast_src (vl := vl) src pfx eb))
                                                  (← (read_simd (vl := vl) pfx.evex_vvvvv)))))
                                          else
                                            (do
                                              match op with
                                              | 125 =>
                                                (do
                                                  if ((bne mp MP_66) : Bool)
                                                  then (raise_UD ())
                                                  else (pure ())
                                                  let modrm ← do (fetch 1)
                                                  let dst := (evex_reg_idx modrm pfx)
                                                  let src ← do
                                                    (modrm_xrm_evex modrm pfx
                                                      (← (evex_full_disp_n pfx)))
                                                  let eb := (evex_elem_bw pfx)
                                                  let vl ← do (evex_vl pfx)
                                                  (evex_write dst
                                                    (← (evex_wmask pfx (Int.tdiv vl eb)))
                                                    (packed_permute2 eb
                                                      (← (read_simd (vl := vl) dst))
                                                      (← (evex_src (vl := vl) src))
                                                      (← (read_simd (vl := vl) pfx.evex_vvvvv)))))
                                              | op =>
                                                (do
                                                  if (((op == 98) || ((op == 136) || (op == 137))) : Bool)
                                                  then
                                                    (do
                                                      if ((bne mp MP_66) : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      let eb : Int :=
                                                        if ((op == 98) : Bool)
                                                        then (evex_elem_bw pfx)
                                                        else (evex_elem pfx)
                                                      let (dst, src) ← do
                                                        (fetch_modrm_evex pfx (Int.tdiv eb 8))
                                                      let vl ← do (evex_vl pfx)
                                                      let data ← (( do
                                                        match src with
                                                        | .XRM_mem m =>
                                                          (do
                                                            if ((pfx.evex_aaa != 0) : Bool)
                                                            then
                                                              (do
                                                                let packed ← do
                                                                  (evex_compress_wmask pfx
                                                                    (Int.tdiv vl eb))
                                                                (simd_masked_load (vl := vl) m
                                                                  (zero_extend (m := 64) packed.bits)
                                                                  eb))
                                                            else (evex_src (vl := vl) src))
                                                        | _ => (evex_src (vl := vl) src) ) : SailM
                                                        (BitVec vl) )
                                                      (evex_write dst
                                                        (← (evex_wmask pfx (Int.tdiv vl eb)))
                                                        (← (packed_expand eb data
                                                            (← (evex_kmask64 pfx))))))
                                                  else
                                                    (do
                                                      match op with
                                                      | 99 =>
                                                        (do
                                                          if ((bne mp MP_66) : Bool)
                                                          then (raise_UD ())
                                                          else (pure ())
                                                          let modrm ← do (fetch 1)
                                                          let src := (evex_reg_idx modrm pfx)
                                                          let eb := (evex_elem_bw pfx)
                                                          let dest ← do
                                                            (modrm_xrm_evex modrm pfx
                                                              (Int.tdiv eb 8))
                                                          let vl ← do (evex_vl pfx)
                                                          let k ← do (evex_kmask64 pfx)
                                                          match dest with
                                                          | .XRM_reg xi =>
                                                            (evex_write xi
                                                              (← (evex_compress_wmask pfx
                                                                  (Int.tdiv vl eb)))
                                                              (← (packed_compress eb
                                                                  (← (read_simd (vl := vl) src)) k)))
                                                          | .XRM_mem m =>
                                                            (packed_compress_mem eb m
                                                              (← (read_simd (vl := vl) src)) k))
                                                      | 141 =>
                                                        (do
                                                          if ((bne mp MP_66) : Bool)
                                                          then (raise_UD ())
                                                          else (pure ())
                                                          let modrm ← do (fetch 1)
                                                          let dst := (evex_reg_idx modrm pfx)
                                                          let src ← do
                                                            (modrm_xrm_evex modrm pfx
                                                              (← (evex_full_disp_n pfx)))
                                                          let eb := (evex_elem_bw pfx)
                                                          let vl ← do (evex_vl pfx)
                                                          (evex_write dst
                                                            (← (evex_wmask pfx (Int.tdiv vl eb)))
                                                            (packed_permute eb
                                                              (← (evex_src (vl := vl) src))
                                                              (← (read_simd (vl := vl)
                                                                  pfx.evex_vvvvv)))))
                                                      | 42 =>
                                                        (do
                                                          if ((mp == MP_66) : Bool)
                                                          then
                                                            (do
                                                              let modrm ← do (fetch 1)
                                                              let dst := (evex_reg_idx modrm pfx)
                                                              let src ← do
                                                                (modrm_xrm_evex modrm pfx
                                                                  (← (evex_full_disp_n pfx)))
                                                              match src with
                                                              | .XRM_reg _ => (raise_UD ())
                                                              | .XRM_mem m =>
                                                                (do
                                                                  let eb := (evex_elem pfx)
                                                                  let vl ← do (evex_vl pfx)
                                                                  (check_memref_alignment m
                                                                    (Int.tdiv vl 8))
                                                                  (evex_write dst
                                                                    (← (evex_wmask pfx
                                                                        (Int.tdiv vl eb)))
                                                                    (← (evex_src (vl := vl) src)))))
                                                          else
                                                            (do
                                                              if ((mp == MP_F3) : Bool)
                                                              then
                                                                (do
                                                                  if ((! pfx.rex_w) : Bool)
                                                                  then (raise_UD ())
                                                                  else (pure ())
                                                                  let modrm ← do (fetch 1)
                                                                  let dst :=
                                                                    (evex_reg_idx modrm pfx)
                                                                  let vl ← do (evex_vl pfx)
                                                                  (evex_write dst
                                                                    (← (evex_wmask pfx
                                                                        (Int.tdiv vl 64)))
                                                                    (broadcast (vl := vl)
                                                                      (← do
                                                                        (pure (zero_extend (m := 64)
                                                                            (Sail.BitVec.extractLsb
                                                                              (← (read_kreg
                                                                                  (BitVec.toNatInt
                                                                                    (Sail.BitVec.extractLsb
                                                                                      modrm 2 0))))
                                                                              7 0)))))))
                                                              else (raise_UD ())))
                                                      | 143 =>
                                                        (do
                                                          if (((bne mp MP_66) || pfx.rex_w) : Bool)
                                                          then (raise_UD ())
                                                          else (pure ())
                                                          let modrm ← do (fetch 1)
                                                          let dst_k : Nat := (evex_kreg_dest modrm)
                                                          let src ← do
                                                            (modrm_xrm_evex modrm pfx
                                                              (← (evex_full_disp_n pfx)))
                                                          let vl ← do (evex_vl pfx)
                                                          let ctrl ← do
                                                            (evex_masked_src (vl := vl) src pfx 8)
                                                          (write_kreg dst_k
                                                            ((avx_vpshufbitqmb ctrl
                                                                (← (read_simd (vl := vl)
                                                                    pfx.evex_vvvvv))) &&& (← (evex_kmask64
                                                                  pfx)))))
                                                      | op =>
                                                        (do
                                                          if (((op == 138) || (op == 139)) : Bool)
                                                          then
                                                            (do
                                                              if ((bne mp MP_66) : Bool)
                                                              then (raise_UD ())
                                                              else (pure ())
                                                              let modrm ← do (fetch 1)
                                                              let src := (evex_reg_idx modrm pfx)
                                                              let dest ← do
                                                                (modrm_xrm_evex modrm pfx
                                                                  (if (pfx.rex_w : Bool)
                                                                  then 8
                                                                  else 4))
                                                              let eb := (evex_elem pfx)
                                                              let vl ← do (evex_vl pfx)
                                                              let k ← do (evex_kmask64 pfx)
                                                              match dest with
                                                              | .XRM_reg xi =>
                                                                (evex_write xi
                                                                  (← (evex_compress_wmask pfx
                                                                      (Int.tdiv vl eb)))
                                                                  (← (packed_compress eb
                                                                      (← (read_simd (vl := vl) src))
                                                                      k)))
                                                              | .XRM_mem m =>
                                                                (packed_compress_mem eb m
                                                                  (← (read_simd (vl := vl) src)) k))
                                                          else
                                                            (do
                                                              if (((op == 100) || (op == 101)) : Bool)
                                                              then
                                                                (do
                                                                  if ((bne mp MP_66) : Bool)
                                                                  then (raise_UD ())
                                                                  else (pure ())
                                                                  let modrm ← do (fetch 1)
                                                                  let dst :=
                                                                    (evex_reg_idx modrm pfx)
                                                                  let src ← do
                                                                    (modrm_xrm_evex modrm pfx
                                                                      (← (evex_full_disp_n pfx)))
                                                                  let eb := (evex_elem pfx)
                                                                  let vl ← do (evex_vl pfx)
                                                                  let src1 ← do
                                                                    (read_simd (vl := vl)
                                                                      pfx.evex_vvvvv)
                                                                  let src2 ← do
                                                                    (evex_masked_src (vl := vl) src
                                                                      pfx eb)
                                                                  (write_simd (vl := vl) dst
                                                                    (apply_writemask
                                                                      (← (evex_wmask pfx
                                                                          (Int.tdiv vl eb))) src2
                                                                      src1)))
                                                              else (raise_UD ()))))))))))))))))

