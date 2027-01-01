import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Regs
import X86S.Exceptions
import X86S.Operands
import X86S.Branchless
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

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def avx_pcmpeq_mask (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) : (BitVec 64) := Id.run do
  let r : qword := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length b) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars := (BitVec.update r i (is_eq (velem_nat eb a i) (velem_nat eb b i)))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def avx_pcmpgt_mask (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) : (BitVec 64) := Id.run do
  let r : qword := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length b) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars := (BitVec.update r i (is_gt (velem_nat eb a i) (velem_nat eb b i)))
  (pure loop_vars)

def undefined_CmpOp (_ : Unit) : SailM CmpOp := do
  (internal_pick [CMP_EQ, CMP_GT])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 1 -/
def CmpOp_of_num (arg_ : Nat) : CmpOp :=
  match arg_ with
  | 0 => CMP_EQ
  | _ => CMP_GT

def num_of_CmpOp (arg_ : CmpOp) : Int :=
  match arg_ with
  | .CMP_EQ => 0
  | .CMP_GT => 1

/-- Type quantifiers: eb : Nat, List.elem eb [8, 16, 32, 64] -/
def evex_exec_cmp_mask (cmp : CmpOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst_k : Nat := (evex_kreg_dest modrm)
  let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
  let vl ← do (evex_vl pfx)
  let a ← do (read_simd (vl := vl) pfx.evex_vvvvv)
  let b ← do (evex_masked_src (vl := vl) src pfx eb)
  let k : qword :=
    if ((cmp == CMP_EQ) : Bool)
    then (avx_pcmpeq_mask eb a b)
    else (avx_pcmpgt_mask eb a b)
  (write_kreg dst_k (k &&& (← (evex_kmask64 pfx))))

/-- Type quantifiers: count : Nat, 0 ≤ count ∧ count ≤ 255 -/
def avx_pslldq_lane (a : (BitVec 128)) (count : Nat) : (BitVec 128) :=
  (shiftl a (count *i 8))

/-- Type quantifiers: count : Nat, vl : Nat, List.elem vl [128, 256, 512], 0 ≤ count ∧
  count ≤ 255 -/
def avx_pslldq {vl : _} (a : (BitVec vl)) (count : Nat) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo (avx_pslldq_lane (velem_nat 128 a i) count))
  (pure loop_vars)

/-- Type quantifiers: count : Nat, 0 ≤ count ∧ count ≤ 255 -/
def avx_psrldq_lane (a : (BitVec 128)) (count : Nat) : (BitVec 128) :=
  (shiftr a (count *i 8))

/-- Type quantifiers: count : Nat, vl : Nat, List.elem vl [128, 256, 512], 0 ≤ count ∧
  count ≤ 255 -/
def avx_psrldq {vl : _} (a : (BitVec vl)) (count : Nat) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo (avx_psrldq_lane (velem_nat 128 a i) count))
  (pure loop_vars)

def undefined_RotateDir (_ : Unit) : SailM RotateDir := do
  (internal_pick [ROT_Left, ROT_Right])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 1 -/
def RotateDir_of_num (arg_ : Nat) : RotateDir :=
  match arg_ with
  | 0 => ROT_Left
  | _ => ROT_Right

def num_of_RotateDir (arg_ : RotateDir) : Int :=
  match arg_ with
  | .ROT_Left => 0
  | .ROT_Right => 1

/-- Type quantifiers: count : Nat, k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [32, 64], 0 ≤ count ∧ count ≤ 255 -/
def packed_rotate (dir : RotateDir) (eb : Nat) (src : (BitVec k_vl)) (count : Nat) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src)))
  let c_bv : (BitVec 8) := (to_bits (l := 8) count)
  let mask : (BitVec 8) := (to_bits_truncate (l := 8) (eb -i 1))
  let c : (BitVec 8) := (c_bv &&& mask)
  let rc : (BitVec 8) := (((to_bits_truncate (l := 8) eb) - c) &&& mask)
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i eb)
      let elem := (velem_nat eb src i)
      (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
        (match dir with
        | .ROT_Left => ((shift_bits_left elem c) ||| (shift_bits_right elem rc))
        | .ROT_Right => ((shift_bits_right elem c) ||| (shift_bits_left elem rc))))
  (pure loop_vars)

/-- Type quantifiers: eb : Nat, List.elem eb [16, 32, 64] -/
def evex_exec_shift_xmm (op : PackedShiftOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (evex_reg_idx modrm pfx)
  let src ← do (modrm_xrm_evex modrm pfx 16)
  let count_xmm ← (( do (evex_src (vl := 128) src) ) : SailM xmmword )
  let count := (BitVec.toNatInt (Sail.BitVec.extractLsb count_xmm 63 0))
  let vl ← do (evex_vl pfx)
  let nm : Nat := (Int.tdiv vl eb)
  sail_assert ((nm == 2) || ((nm == 4) || ((nm == 8) || ((nm == 16) || (nm == 32))))) "insn_evex_int.sail:113.91-113.92"
  (evex_write dst (← (evex_wmask pfx nm))
    (packed_uniform_shift op eb (← (read_simd (vl := vl) pfx.evex_vvvvv)) count))

/-- Type quantifiers: half : Nat, eb : Nat, List.elem eb [8, 16], List.elem half [0, 64] -/
def evex_exec_unpack (eb : Nat) (half : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (evex_reg_idx modrm pfx)
  let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
  let vl ← do (evex_vl pfx)
  let nm : Nat := (Int.tdiv vl eb)
  sail_assert ((nm == 8) || ((nm == 16) || ((nm == 32) || (nm == 64)))) "insn_evex_int.sail:124.82-124.83"
  (evex_write dst (← (evex_wmask pfx nm))
    (packed_unpack eb half (← (read_simd (vl := vl) pfx.evex_vvvvv))
      (← (evex_src (vl := vl) src))))

/-- Type quantifiers: half : Nat, eb : Nat, List.elem eb [32, 64], List.elem half [0, 64] -/
def evex_exec_unpack_bcast (eb : Nat) (half : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (evex_reg_idx modrm pfx)
  let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
  let vl ← do (evex_vl pfx)
  let nm : Nat := (Int.tdiv vl eb)
  sail_assert ((nm == 2) || ((nm == 4) || ((nm == 8) || (nm == 16)))) "insn_evex_int.sail:134.80-134.81"
  (evex_write dst (← (evex_wmask pfx nm))
    (packed_unpack eb half (← (read_simd (vl := vl) pfx.evex_vvvvv))
      (← (evex_bcast_src (vl := vl) src pfx eb))))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_evex_int (op : Nat) (pfx : Prefixes) : SailM Unit := do
  let mp := (get_mandatory_prefix pfx)
  match op with
  | op =>
    (do
      if (((op == 111) || (op == 127)) : Bool)
      then
        (do
          let eb : Int :=
            if ((mp == MP_F2) : Bool)
            then (evex_elem_bw pfx)
            else (evex_elem pfx)
          (evex_move_packed pfx eb (mp == MP_66) (op == 127)))
      else
        (do
          match op with
          | 219 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_And (evex_elem pfx) pfx))
          | 235 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Or (evex_elem pfx) pfx))
          | 239 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Xor (evex_elem pfx) pfx))
          | 254 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Add 32 pfx))
          | 250 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Sub 32 pfx))
          | 212 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Add 64 pfx))
          | 251 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Sub 64 pfx))
          | 110 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let q ← do (pure ((← (vex_gpr_size pfx)) == 64))
              let src ← do
                (modrm_rm_evex modrm pfx
                  (if (q : Bool)
                  then 8
                  else 4))
              match (src, q) with
              | (.RM_reg r, true) =>
                (evex_write dst (← (evex_wmask pfx 8))
                  (← do
                    (pure (zero_extend (m := 512) (← (read_gpr_ref (os := 64) r))))))
              | (.RM_mem m, true) =>
                (evex_write dst (← (evex_wmask pfx 8))
                  (← do
                    (pure (zero_extend (m := 512) (← (read_memref_val (os := 64) m))))))
              | (.RM_reg r, false) =>
                (evex_write dst (← (evex_wmask pfx 16))
                  (← do
                    (pure (zero_extend (m := 512) (← (read_gpr_ref (os := 32) r))))))
              | (.RM_mem m, false) =>
                (evex_write dst (← (evex_wmask pfx 16))
                  (← do
                    (pure (zero_extend (m := 512) (← (read_memref_val (os := 32) m)))))))
          | 116 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_cmp_mask CMP_EQ 8 pfx))
          | 118 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_cmp_mask CMP_EQ 32 pfx))
          | 126 =>
            (do
              if ((mp == MP_F3) : Bool)
              then
                (do
                  if (((! pfx.rex_w) || (((pfx.evex_aaa != 0) || ((pfx.evex_vvvvv != 0) : Bool)) : Bool)) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let modrm ← do (fetch 1)
                  let dst := (evex_reg_idx modrm pfx)
                  let q ← (( do
                    match (← (modrm_xrm_evex modrm pfx 8)) with
                    | .XRM_reg xi =>
                      (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xi)) 63 0))
                    | .XRM_mem m => (read_memref_val (os := 64) m) ) : SailM qword )
                  writeReg ZMM (vectorUpdate (← readReg ZMM) dst (zero_extend (m := 512) q)))
              else
                (do
                  if ((bne mp MP_66) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  let modrm ← do (fetch 1)
                  let src := (evex_reg_idx modrm pfx)
                  let q ← do (pure ((← (vex_gpr_size pfx)) == 64))
                  let dest ← do
                    (modrm_rm_evex modrm pfx
                      (if (q : Bool)
                      then 8
                      else 4))
                  let src_xmm ← (( do (read_simd (vl := 128) src) ) : SailM xmmword )
                  match (dest, q) with
                  | (.RM_reg r, true) =>
                    (write_gpr_ref (os := ((63 -i 0) +i 1)) r (Sail.BitVec.extractLsb src_xmm 63 0))
                  | (.RM_mem m, true) =>
                    (write_memref_val (os := ((63 -i 0) +i 1)) m
                      (Sail.BitVec.extractLsb src_xmm 63 0))
                  | (.RM_reg r, false) =>
                    (write_gpr_ref (os := ((31 -i 0) +i 1)) r (Sail.BitVec.extractLsb src_xmm 31 0))
                  | (.RM_mem m, false) =>
                    (write_memref_val (os := ((31 -i 0) +i 1)) m
                      (Sail.BitVec.extractLsb src_xmm 31 0))))
          | 218 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MinU 8 pfx))
          | 231 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let (src, dest) ← do (fetch_modrm_evex pfx (← (evex_full_disp_n pfx)))
              let vl ← do (evex_vl pfx)
              match dest with
              | .XRM_mem m =>
                (do
                  (check_memref_alignment m (Int.tdiv vl 8))
                  (write_mem_ref (n := vl) m (← (read_simd (vl := vl) src))))
              | _ => (raise_UD ()))
          | 248 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Sub 8 pfx))
          | 252 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Add 8 pfx))
          | 223 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Andn (evex_elem pfx) pfx))
          | 253 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Add 16 pfx))
          | 249 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Sub 16 pfx))
          | 236 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_SatAddS 8 pfx))
          | 237 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_SatAddS 16 pfx))
          | 232 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_SatSubS 8 pfx))
          | 233 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_SatSubS 16 pfx))
          | 220 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_SatAddU 8 pfx))
          | 221 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_SatAddU 16 pfx))
          | 216 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_SatSubU 8 pfx))
          | 217 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_SatSubU 16 pfx))
          | 213 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MulLow 16 pfx))
          | 228 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MulHighU 16 pfx))
          | 229 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MulHighS 16 pfx))
          | 222 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MaxU 8 pfx))
          | 234 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MinS 16 pfx))
          | 238 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_MaxS 16 pfx))
          | 224 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Avg 8 pfx))
          | 227 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Avg 16 pfx))
          | 244 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Pmuludq 64 pfx))
          | 245 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Pmaddwd 32 pfx))
          | 246 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_binop PB_Psadbw 64 pfx))
          | 100 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_cmp_mask CMP_GT 8 pfx))
          | 101 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_cmp_mask CMP_GT 16 pfx))
          | 102 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_cmp_mask CMP_GT 32 pfx))
          | 117 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_cmp_mask CMP_EQ 16 pfx))
          | 96 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unpack 8 0 pfx))
          | 97 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unpack 16 0 pfx))
          | 98 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unpack_bcast 32 0 pfx))
          | 104 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unpack 8 64 pfx))
          | 105 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unpack 16 64 pfx))
          | 106 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unpack_bcast 32 64 pfx))
          | 108 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unpack_bcast 64 0 pfx))
          | 109 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_unpack_bcast 64 64 pfx))
          | 99 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let vl ← do (evex_vl pfx)
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 8)))
                (← (packed_pack PN_SatS 16 8 (← (read_simd (vl := vl) pfx.evex_vvvvv))
                    (← (evex_src (vl := vl) src))))))
          | 103 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let vl ← do (evex_vl pfx)
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 8)))
                (← (packed_pack PN_SatSU 16 8 (← (read_simd (vl := vl) pfx.evex_vvvvv))
                    (← (evex_src (vl := vl) src))))))
          | 107 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let vl ← do (evex_vl pfx)
              (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 16)))
                (← (packed_pack PN_SatS 32 16 (← (read_simd (vl := vl) pfx.evex_vvvvv))
                    (← (evex_bcast_src (vl := vl) src pfx 32))))))
          | 112 =>
            (do
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let imm ← do (fetch 1)
              let vl ← do (evex_vl pfx)
              match mp with
              | .MP_66 =>
                (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 32)))
                  (packed_lane_imm_op PLI_Pshufd (← (evex_bcast_src (vl := vl) src pfx 32)) imm))
              | .MP_F3 =>
                (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 16)))
                  (packed_lane_imm_op PLI_Pshufhw (← (evex_src (vl := vl) src)) imm))
              | .MP_F2 =>
                (evex_write dst (← (evex_wmask pfx (Int.tdiv vl 16)))
                  (packed_lane_imm_op PLI_Pshuflw (← (evex_src (vl := vl) src)) imm))
              | _ => (raise_UD ()))
          | 113 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let digit : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
              let src ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let dst := pfx.evex_vvvvv
              let imm ← do (fetch 1)
              let count : Nat := (BitVec.toNatInt imm)
              let vl ← do (evex_vl pfx)
              let nm : Nat := (Int.tdiv vl 16)
              sail_assert ((nm == 8) || ((nm == 16) || (nm == 32))) "insn_evex_int.sail:362.73-362.74"
              let shift_op ← (( do
                match digit with
                | 2 => (pure PS_Srl)
                | 4 => (pure PS_Sra)
                | 6 => (pure PS_Sll)
                | _ =>
                  (do
                    (raise_UD ())
                    (pure PS_Srl)) ) : SailM PackedShiftOp )
              (evex_write dst (← (evex_wmask pfx nm))
                (packed_uniform_shift shift_op 16 (← (evex_masked_src (vl := vl) src pfx 16))
                  count)))
          | 114 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let digit : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
              let rm ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let dst := pfx.evex_vvvvv
              let imm ← do (fetch 1)
              let count : Nat := (BitVec.toNatInt imm)
              let eb := (evex_elem pfx)
              let vl ← do (evex_vl pfx)
              let nm : Nat := (Int.tdiv vl eb)
              sail_assert ((nm == 2) || ((nm == 4) || ((nm == 8) || (nm == 16)))) "insn_evex_int.sail:384.82-384.83"
              let src ← do (evex_masked_src (vl := vl) rm pfx eb)
              match digit with
              | 0 =>
                (evex_write dst (← (evex_wmask pfx nm)) (packed_rotate ROT_Right eb src count))
              | 1 =>
                (evex_write dst (← (evex_wmask pfx nm)) (packed_rotate ROT_Left eb src count))
              | 2 =>
                (evex_write dst (← (evex_wmask pfx nm)) (packed_uniform_shift PS_Srl eb src count))
              | 4 =>
                (evex_write dst (← (evex_wmask pfx nm)) (packed_uniform_shift PS_Sra eb src count))
              | 6 =>
                (evex_write dst (← (evex_wmask pfx nm)) (packed_uniform_shift PS_Sll eb src count))
              | _ => (raise_UD ()))
          | 115 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let digit : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
              let rm ← do (modrm_xrm_evex modrm pfx (← (evex_full_disp_n pfx)))
              let dst := pfx.evex_vvvvv
              let imm ← do (fetch 1)
              let count : Nat := (BitVec.toNatInt imm)
              let vl ← do (evex_vl pfx)
              let nm : Nat := (Int.tdiv vl 64)
              sail_assert ((nm == 2) || ((nm == 4) || (nm == 8))) "insn_evex_int.sail:409.70-409.71"
              let src ← do (evex_masked_src (vl := vl) rm pfx 64)
              match digit with
              | 2 =>
                (evex_write dst (← (evex_wmask pfx nm)) (packed_uniform_shift PS_Srl 64 src count))
              | 3 => (evex_write dst (← (evex_wmask pfx nm)) (avx_psrldq (vl := vl) src count))
              | 6 =>
                (evex_write dst (← (evex_wmask pfx nm)) (packed_uniform_shift PS_Sll 64 src count))
              | 7 => (evex_write dst (← (evex_wmask pfx nm)) (avx_pslldq (vl := vl) src count))
              | _ => (raise_UD ()))
          | 196 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let dst := (evex_reg_idx modrm pfx)
              let src ← do (modrm_rm_evex modrm pfx 2)
              let imm ← do (fetch 1)
              let src1 ← (( do (read_simd (vl := 128) pfx.evex_vvvvv) ) : SailM xmmword )
              let word_val ← (( do
                match src with
                | .RM_reg r =>
                  (pure (Sail.BitVec.extractLsb (← (read_gpr_ref (os := 32) r)) 15 0))
                | .RM_mem m => (read_memref_val (os := 16) m) ) : SailM (BitVec 16) )
              let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 2 0))
              let result := src1
              let lo : Nat := (sel *i 16)
              let result : (BitVec 128) :=
                (Sail.BitVec.updateSubrange result (lo +i 15) lo word_val)
              (evex_write dst (← (evex_wmask pfx 8)) result))
          | 197 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let xi ← do (xrm_reg (← (modrm_xrm_evex modrm pfx 1)))
              let src_xmm ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              let dst_gpr := (modrm_reg modrm pfx)
              let imm ← do (fetch 1)
              let word_val : (BitVec 16) := (velem_bits 16 src_xmm (Sail.BitVec.extractLsb imm 2 0))
              (write_gpr_ref (os := 32) dst_gpr (zero_extend (m := 32) word_val)))
          | 214 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              let modrm ← do (fetch 1)
              let src_xmm ← (( do (read_simd (vl := 128) (evex_reg_idx modrm pfx)) ) : SailM
                xmmword )
              let dest ← do (modrm_xrm_evex modrm pfx 8)
              let qval : qword := (Sail.BitVec.extractLsb src_xmm 63 0)
              match dest with
              | .XRM_reg xi =>
                (evex_write xi (← (evex_wmask pfx 2)) ((zero_extend (m := 128) qval) : xmmword))
              | .XRM_mem m => (write_memref_val (os := 64) m qval))
          | 209 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_shift_xmm PS_Srl 16 pfx))
          | 210 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_shift_xmm PS_Srl 32 pfx))
          | 211 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_shift_xmm PS_Srl 64 pfx))
          | 225 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_shift_xmm PS_Sra 16 pfx))
          | 226 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_shift_xmm PS_Sra (evex_elem pfx) pfx))
          | 241 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_shift_xmm PS_Sll 16 pfx))
          | 242 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_shift_xmm PS_Sll 32 pfx))
          | 243 =>
            (do
              if ((bne mp MP_66) : Bool)
              then (raise_UD ())
              else (pure ())
              (evex_exec_shift_xmm PS_Sll 64 pfx))
          | _ => (raise_UD ())))

