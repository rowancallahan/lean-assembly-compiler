import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.Regs
import X86S.Rflags
import X86S.Mem
import X86S.Operands
import X86S.Branchless
import X86S.Crypto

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

/-- Type quantifiers: vl : Nat, k_eb : Nat, List.elem vl [16, 32, 64, 128, 256, 512] ∧
  List.elem k_eb [8, 16, 32, 64] ∧ k_eb ≤ vl -/
def broadcast {vl : _} (v : (BitVec k_eb)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl (Sail.BitVec.length v)) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i (Sail.BitVec.length v))
      (Sail.BitVec.updateSubrange r ((lo +i (Sail.BitVec.length v)) -i 1) lo v)
  (pure loop_vars)

def undefined_PackedUnaryOp (_ : Unit) : SailM PackedUnaryOp := do
  (internal_pick
    [PU_Abs, PU_Popcnt, PU_Lzcnt, PU_FSqrt, PU_FRsqrt, PU_FRcp, PU_CvtDQ2PS, PU_CvtPS2DQ, PU_CvtTPS2DQ, PU_CvtPS2UDQ, PU_CvtTPS2UDQ, PU_CvtUDQ2PS, PU_CvtPD2QQ, PU_CvtTPD2QQ, PU_CvtPD2UQQ, PU_CvtTPD2UQQ, PU_CvtQQ2PD, PU_CvtUQQ2PD, PU_CvtPH2W, PU_CvtPH2UW, PU_CvtTPH2W, PU_CvtTPH2UW, PU_CvtW2PH, PU_CvtUW2PH, PU_FPGetexp, PU_FPRcp14, PU_FPRsqrt14, PU_FPRcp28, PU_FPRsqrt28, PU_FPExp2])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 29 -/
def PackedUnaryOp_of_num (arg_ : Nat) : PackedUnaryOp :=
  match arg_ with
  | 0 => PU_Abs
  | 1 => PU_Popcnt
  | 2 => PU_Lzcnt
  | 3 => PU_FSqrt
  | 4 => PU_FRsqrt
  | 5 => PU_FRcp
  | 6 => PU_CvtDQ2PS
  | 7 => PU_CvtPS2DQ
  | 8 => PU_CvtTPS2DQ
  | 9 => PU_CvtPS2UDQ
  | 10 => PU_CvtTPS2UDQ
  | 11 => PU_CvtUDQ2PS
  | 12 => PU_CvtPD2QQ
  | 13 => PU_CvtTPD2QQ
  | 14 => PU_CvtPD2UQQ
  | 15 => PU_CvtTPD2UQQ
  | 16 => PU_CvtQQ2PD
  | 17 => PU_CvtUQQ2PD
  | 18 => PU_CvtPH2W
  | 19 => PU_CvtPH2UW
  | 20 => PU_CvtTPH2W
  | 21 => PU_CvtTPH2UW
  | 22 => PU_CvtW2PH
  | 23 => PU_CvtUW2PH
  | 24 => PU_FPGetexp
  | 25 => PU_FPRcp14
  | 26 => PU_FPRsqrt14
  | 27 => PU_FPRcp28
  | 28 => PU_FPRsqrt28
  | _ => PU_FPExp2

def num_of_PackedUnaryOp (arg_ : PackedUnaryOp) : Int :=
  match arg_ with
  | .PU_Abs => 0
  | .PU_Popcnt => 1
  | .PU_Lzcnt => 2
  | .PU_FSqrt => 3
  | .PU_FRsqrt => 4
  | .PU_FRcp => 5
  | .PU_CvtDQ2PS => 6
  | .PU_CvtPS2DQ => 7
  | .PU_CvtTPS2DQ => 8
  | .PU_CvtPS2UDQ => 9
  | .PU_CvtTPS2UDQ => 10
  | .PU_CvtUDQ2PS => 11
  | .PU_CvtPD2QQ => 12
  | .PU_CvtTPD2QQ => 13
  | .PU_CvtPD2UQQ => 14
  | .PU_CvtTPD2UQQ => 15
  | .PU_CvtQQ2PD => 16
  | .PU_CvtUQQ2PD => 17
  | .PU_CvtPH2W => 18
  | .PU_CvtPH2UW => 19
  | .PU_CvtTPH2W => 20
  | .PU_CvtTPH2UW => 21
  | .PU_CvtW2PH => 22
  | .PU_CvtUW2PH => 23
  | .PU_FPGetexp => 24
  | .PU_FPRcp14 => 25
  | .PU_FPRsqrt14 => 26
  | .PU_FPRcp28 => 27
  | .PU_FPRsqrt28 => 28
  | .PU_FPExp2 => 29

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [8, 16, 32, 64] -/
def packed_unary_elem (op : PackedUnaryOp) (a : (BitVec k_eb)) : SailM (BitVec k_eb) := do
  match op with
  | .PU_Abs => (pure (abs a))
  | .PU_Popcnt => (pure (to_bits (l := (Sail.BitVec.length a)) (← (popcount a))))
  | .PU_Lzcnt => (pure (to_bits (l := (Sail.BitVec.length a)) (← (clz a))))
  | .PU_FSqrt => (fp_sqrt a)
  | .PU_FRsqrt => (fp_rsqrt a)
  | .PU_FRcp => (fp_rcp a)
  | .PU_CvtDQ2PS =>
    (do
      sail_assert ((Sail.BitVec.length a) == 32) "insn_simd.sail:48.37-48.38"
      (__int32_to_f32 a))
  | .PU_CvtPS2DQ =>
    (do
      sail_assert ((Sail.BitVec.length a) == 32) "insn_simd.sail:49.37-49.38"
      (__f32_to_int32 a))
  | .PU_CvtTPS2DQ =>
    (do
      sail_assert ((Sail.BitVec.length a) == 32) "insn_simd.sail:50.37-50.38"
      (__f32_to_int32_trunc a))
  | .PU_CvtPS2UDQ =>
    (do
      sail_assert ((Sail.BitVec.length a) == 32) "insn_simd.sail:51.37-51.38"
      (__f32_to_uint32 a))
  | .PU_CvtTPS2UDQ =>
    (do
      sail_assert ((Sail.BitVec.length a) == 32) "insn_simd.sail:52.37-52.38"
      (__f32_to_uint32_trunc a))
  | .PU_CvtUDQ2PS =>
    (do
      sail_assert ((Sail.BitVec.length a) == 32) "insn_simd.sail:53.37-53.38"
      (__uint32_to_f32 a))
  | .PU_CvtPD2QQ =>
    (do
      sail_assert ((Sail.BitVec.length a) == 64) "insn_simd.sail:54.37-54.38"
      (__f64_to_int64 a))
  | .PU_CvtTPD2QQ =>
    (do
      sail_assert ((Sail.BitVec.length a) == 64) "insn_simd.sail:55.37-55.38"
      (__f64_to_int64_trunc a))
  | .PU_CvtPD2UQQ =>
    (do
      sail_assert ((Sail.BitVec.length a) == 64) "insn_simd.sail:56.37-56.38"
      (__f64_to_uint64 a))
  | .PU_CvtTPD2UQQ =>
    (do
      sail_assert ((Sail.BitVec.length a) == 64) "insn_simd.sail:57.37-57.38"
      (__f64_to_uint64_trunc a))
  | .PU_CvtQQ2PD =>
    (do
      sail_assert ((Sail.BitVec.length a) == 64) "insn_simd.sail:58.37-58.38"
      (__int64_to_f64 a))
  | .PU_CvtUQQ2PD =>
    (do
      sail_assert ((Sail.BitVec.length a) == 64) "insn_simd.sail:59.37-59.38"
      (__uint64_to_f64 a))
  | .PU_CvtPH2W =>
    (do
      sail_assert ((Sail.BitVec.length a) == 16) "insn_simd.sail:60.36-60.37"
      (__f16_to_int16 a))
  | .PU_CvtPH2UW =>
    (do
      sail_assert ((Sail.BitVec.length a) == 16) "insn_simd.sail:61.36-61.37"
      (__f16_to_uint16 a))
  | .PU_CvtTPH2W =>
    (do
      sail_assert ((Sail.BitVec.length a) == 16) "insn_simd.sail:62.36-62.37"
      (__f16_to_int16_trunc a))
  | .PU_CvtTPH2UW =>
    (do
      sail_assert ((Sail.BitVec.length a) == 16) "insn_simd.sail:63.36-63.37"
      (__f16_to_uint16_trunc a))
  | .PU_CvtW2PH =>
    (do
      sail_assert ((Sail.BitVec.length a) == 16) "insn_simd.sail:64.36-64.37"
      (__int16_to_f16 a))
  | .PU_CvtUW2PH =>
    (do
      sail_assert ((Sail.BitVec.length a) == 16) "insn_simd.sail:65.36-65.37"
      (__uint16_to_f16 a))
  | .PU_FPGetexp => (fp_getexp a)
  | .PU_FPRcp14 => (fp_rcp14 a)
  | .PU_FPRsqrt14 => (fp_rsqrt14 a)
  | .PU_FPRcp28 => (fp_rcp28 a)
  | .PU_FPRsqrt28 => (fp_rsqrt28 a)
  | .PU_FPExp2 => (fp_exp2 a)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [64, 128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def packed_unop (op : PackedUnaryOp) (eb : Nat) (a : (BitVec k_vl)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length a)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length r) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i eb)
      (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
          (← (packed_unary_elem op (velem_nat eb a i)))))
  (pure loop_vars)

def undefined_PackedBinOp (_ : Unit) : SailM PackedBinOp := do
  (internal_pick
    [PB_Add, PB_Sub, PB_SatAddS, PB_SatSubS, PB_SatAddU, PB_SatSubU, PB_MinU, PB_MaxU, PB_MinS, PB_MaxS, PB_Avg, PB_Srl, PB_Sra, PB_Sll, PB_MulLow, PB_MulHighS, PB_MulHighU, PB_MulHRS, PB_Ror, PB_Rol, PB_CmpEq, PB_CmpGt, PB_PSign, PB_FAdd, PB_FSub, PB_FMul, PB_FDiv, PB_FMin, PB_FMax, PB_FPScalef, PB_Psadbw, PB_Pmaddubsw, PB_Pmaddwd, PB_Pmuludq, PB_Pmuldq, PB_Pshufb, PB_HorizAddW, PB_HorizAddD, PB_HorizSatAddW, PB_HorizSubW, PB_HorizSubD, PB_HorizSatSubW, PB_HorizFAddS, PB_HorizFAddD, PB_HorizFSubS, PB_HorizFSubD, PB_FAddSubS, PB_FAddSubD, PB_And, PB_Or, PB_Xor, PB_Andn])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 51 -/
def PackedBinOp_of_num (arg_ : Nat) : PackedBinOp :=
  match arg_ with
  | 0 => PB_Add
  | 1 => PB_Sub
  | 2 => PB_SatAddS
  | 3 => PB_SatSubS
  | 4 => PB_SatAddU
  | 5 => PB_SatSubU
  | 6 => PB_MinU
  | 7 => PB_MaxU
  | 8 => PB_MinS
  | 9 => PB_MaxS
  | 10 => PB_Avg
  | 11 => PB_Srl
  | 12 => PB_Sra
  | 13 => PB_Sll
  | 14 => PB_MulLow
  | 15 => PB_MulHighS
  | 16 => PB_MulHighU
  | 17 => PB_MulHRS
  | 18 => PB_Ror
  | 19 => PB_Rol
  | 20 => PB_CmpEq
  | 21 => PB_CmpGt
  | 22 => PB_PSign
  | 23 => PB_FAdd
  | 24 => PB_FSub
  | 25 => PB_FMul
  | 26 => PB_FDiv
  | 27 => PB_FMin
  | 28 => PB_FMax
  | 29 => PB_FPScalef
  | 30 => PB_Psadbw
  | 31 => PB_Pmaddubsw
  | 32 => PB_Pmaddwd
  | 33 => PB_Pmuludq
  | 34 => PB_Pmuldq
  | 35 => PB_Pshufb
  | 36 => PB_HorizAddW
  | 37 => PB_HorizAddD
  | 38 => PB_HorizSatAddW
  | 39 => PB_HorizSubW
  | 40 => PB_HorizSubD
  | 41 => PB_HorizSatSubW
  | 42 => PB_HorizFAddS
  | 43 => PB_HorizFAddD
  | 44 => PB_HorizFSubS
  | 45 => PB_HorizFSubD
  | 46 => PB_FAddSubS
  | 47 => PB_FAddSubD
  | 48 => PB_And
  | 49 => PB_Or
  | 50 => PB_Xor
  | _ => PB_Andn

def num_of_PackedBinOp (arg_ : PackedBinOp) : Int :=
  match arg_ with
  | .PB_Add => 0
  | .PB_Sub => 1
  | .PB_SatAddS => 2
  | .PB_SatSubS => 3
  | .PB_SatAddU => 4
  | .PB_SatSubU => 5
  | .PB_MinU => 6
  | .PB_MaxU => 7
  | .PB_MinS => 8
  | .PB_MaxS => 9
  | .PB_Avg => 10
  | .PB_Srl => 11
  | .PB_Sra => 12
  | .PB_Sll => 13
  | .PB_MulLow => 14
  | .PB_MulHighS => 15
  | .PB_MulHighU => 16
  | .PB_MulHRS => 17
  | .PB_Ror => 18
  | .PB_Rol => 19
  | .PB_CmpEq => 20
  | .PB_CmpGt => 21
  | .PB_PSign => 22
  | .PB_FAdd => 23
  | .PB_FSub => 24
  | .PB_FMul => 25
  | .PB_FDiv => 26
  | .PB_FMin => 27
  | .PB_FMax => 28
  | .PB_FPScalef => 29
  | .PB_Psadbw => 30
  | .PB_Pmaddubsw => 31
  | .PB_Pmaddwd => 32
  | .PB_Pmuludq => 33
  | .PB_Pmuldq => 34
  | .PB_Pshufb => 35
  | .PB_HorizAddW => 36
  | .PB_HorizAddD => 37
  | .PB_HorizSatAddW => 38
  | .PB_HorizSubW => 39
  | .PB_HorizSubD => 40
  | .PB_HorizSatSubW => 41
  | .PB_HorizFAddS => 42
  | .PB_HorizFAddD => 43
  | .PB_HorizFSubS => 44
  | .PB_HorizFSubD => 45
  | .PB_FAddSubS => 46
  | .PB_FAddSubD => 47
  | .PB_And => 48
  | .PB_Or => 49
  | .PB_Xor => 50
  | .PB_Andn => 51

def pmaddwd_pair (a : (BitVec 16)) (b : (BitVec 16)) (c : (BitVec 16)) (d : (BitVec 16)) : (BitVec 32) :=
  (to_bits_truncate (l := 32)
    (((BitVec.toInt a) *i (BitVec.toInt b)) +i ((BitVec.toInt c) *i (BitVec.toInt d))))

/-- Type quantifiers: k_eb : Nat, k_eb ≥ 0 -/
def horiz_in_base (a : (BitVec k_eb)) : SailM (BitVec k_eb) := do
  sail_assert false "packed_elem_op_base: horizontal op"
  throw Error.Exit

/-- Type quantifiers: eb : Nat, k_n : Nat, List.elem k_n [8, 16, 32, 64, 128], List.elem eb
  [8, 16, 32, 64, 128] -/
def packed_shift_count (eb : Nat) (raw : (BitVec k_n)) : Nat :=
  let limit := (to_bits (l := 8) eb)
  let diff : (BitVec (k_n + 1)) :=
    ((zero_extend (m := ((Sail.BitVec.length raw) +i 1)) raw) - (zero_extend
        (m := ((Sail.BitVec.length raw) +i 1)) limit))
  (BitVec.toNatInt
    (blend limit (Sail.BitVec.extractLsb raw 7 0) (BitVec.access diff (Sail.BitVec.length raw))))

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [8, 16, 32, 64, 128] -/
def packed_elem_op_base (op : PackedBinOp) (a : (BitVec k_eb)) (b : (BitVec k_eb)) : SailM (BitVec k_eb) := do
  match op with
  | .PB_Add => (pure (a + b))
  | .PB_Sub => (pure (a - b))
  | .PB_SatAddS =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:139.35-139.36"
      (pure (sat_add_s a b)))
  | .PB_SatSubS =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:140.35-140.36"
      (pure (sat_sub_s a b)))
  | .PB_SatAddU =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:141.35-141.36"
      (pure (sat_add_u a b)))
  | .PB_SatSubU =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:142.35-142.36"
      (pure (sat_sub_u a b)))
  | .PB_MinU =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:143.35-143.36"
      (pure (min_u a b)))
  | .PB_MaxU =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:144.35-144.36"
      (pure (max_u a b)))
  | .PB_MinS =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:145.35-145.36"
      (pure (min_s a b)))
  | .PB_MaxS =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:146.35-146.36"
      (pure (max_s a b)))
  | .PB_Avg =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:147.35-147.36"
      (pure (avg a b)))
  | .PB_Srl => (pure (shiftr a (packed_shift_count (Sail.BitVec.length b) b)))
  | .PB_Sra => (pure (zopz0zKzKzK a (packed_shift_count (Sail.BitVec.length b) b)))
  | .PB_Sll => (pure (shiftl a (packed_shift_count (Sail.BitVec.length b) b)))
  | .PB_MulLow =>
    (pure (to_bits_truncate (l := (Sail.BitVec.length b)) ((BitVec.toInt a) *i (BitVec.toInt b))))
  | .PB_MulHighS =>
    (pure (get_slice_int (Sail.BitVec.length b) ((BitVec.toInt a) *i (BitVec.toInt b))
        (Sail.BitVec.length b)))
  | .PB_MulHighU =>
    (pure (get_slice_int (Sail.BitVec.length b) ((BitVec.toNatInt a) *i (BitVec.toNatInt b))
        (Sail.BitVec.length b)))
  | .PB_MulHRS =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:154.35-154.36"
      (pure (mulhrs a b)))
  | .PB_Ror =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:155.35-155.36"
      (pure (rotr a (Int.tmod (BitVec.toNatInt b) (Sail.BitVec.length b)))))
  | .PB_Rol =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:156.35-156.36"
      (pure (rotl a (Int.tmod (BitVec.toNatInt b) (Sail.BitVec.length b)))))
  | .PB_CmpEq =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:157.35-157.36"
      (pure (cmp_eq a b)))
  | .PB_CmpGt =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:158.35-158.36"
      (pure (cmp_gt a b)))
  | .PB_PSign =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:159.35-159.36"
      (pure (psign a b)))
  | .PB_FAdd =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:160.35-160.36"
      (fp_add a b))
  | .PB_FSub =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:161.35-161.36"
      (fp_sub a b))
  | .PB_FMul =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:162.35-162.36"
      (fp_mul a b))
  | .PB_FDiv =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:163.35-163.36"
      (fp_div a b))
  | .PB_FMin =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:164.35-164.36"
      (fp_min a b))
  | .PB_FMax =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:165.35-165.36"
      (fp_max a b))
  | .PB_FPScalef =>
    (do
      sail_assert ((Sail.BitVec.length b) ≤b 64) "insn_simd.sail:166.35-166.36"
      (fp_scalef a b))
  | .PB_And => (pure (a &&& b))
  | .PB_Or => (pure (a ||| b))
  | .PB_Xor => (pure (a ^^^ b))
  | .PB_Andn => (pure ((Complement.complement a) &&& b))
  | .PB_Pmaddubsw =>
    (do
      sail_assert ((Sail.BitVec.length b) == 16) "insn_simd.sail:173.39-173.40"
      (pure (pmaddubsw_pair (Sail.BitVec.extractLsb a 7 0) (Sail.BitVec.extractLsb b 7 0)
          (Sail.BitVec.extractLsb a 15 8) (Sail.BitVec.extractLsb b 15 8))))
  | .PB_Pmaddwd =>
    (do
      sail_assert ((Sail.BitVec.length b) == 32) "insn_simd.sail:174.39-174.40"
      (pure (pmaddwd_pair (Sail.BitVec.extractLsb a 15 0) (Sail.BitVec.extractLsb b 15 0)
          (Sail.BitVec.extractLsb a 31 16) (Sail.BitVec.extractLsb b 31 16))))
  | .PB_Pmuludq =>
    (do
      sail_assert ((Sail.BitVec.length b) == 64) "insn_simd.sail:175.39-175.40"
      (pure (to_bits (l := 64)
          ((BitVec.toNatInt (Sail.BitVec.extractLsb a 31 0)) *i (BitVec.toNatInt
              (Sail.BitVec.extractLsb b 31 0))))))
  | .PB_Pmuldq =>
    (do
      sail_assert ((Sail.BitVec.length b) == 64) "insn_simd.sail:176.39-176.40"
      (pure (to_bits_truncate (l := (Sail.BitVec.length b))
          ((BitVec.toInt (Sail.BitVec.extractLsb a 31 0)) *i (BitVec.toInt
              (Sail.BitVec.extractLsb b 31 0))))))
  | .PB_Psadbw =>
    (do
      sail_assert ((Sail.BitVec.length b) == 64) "insn_simd.sail:177.39-177.40"
      (pure (psadbw a b)))
  | .PB_Pshufb =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:178.40-178.41"
      (pure (pshufb a b)))
  | .PB_FAddSubS =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:180.40-180.41"
      (pure ((← (fp_add (Sail.BitVec.extractLsb a 127 96) (Sail.BitVec.extractLsb b 127 96))) +++ ((← (fp_sub
                (Sail.BitVec.extractLsb a 95 64) (Sail.BitVec.extractLsb b 95 64))) +++ ((← (fp_add
                  (Sail.BitVec.extractLsb a 63 32) (Sail.BitVec.extractLsb b 63 32))) +++ (← (fp_sub
                  (Sail.BitVec.extractLsb a 31 0) (Sail.BitVec.extractLsb b 31 0))))))))
  | .PB_FAddSubD =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:183.40-183.41"
      (pure ((← (fp_add (Sail.BitVec.extractLsb a 127 64) (Sail.BitVec.extractLsb b 127 64))) +++ (← (fp_sub
              (Sail.BitVec.extractLsb a 63 0) (Sail.BitVec.extractLsb b 63 0))))))
  | .PB_HorizAddW => (horiz_in_base a)
  | .PB_HorizAddD => (horiz_in_base a)
  | .PB_HorizSatAddW => (horiz_in_base a)
  | .PB_HorizSubW => (horiz_in_base a)
  | .PB_HorizSubD => (horiz_in_base a)
  | .PB_HorizSatSubW => (horiz_in_base a)
  | .PB_HorizFAddS => (horiz_in_base a)
  | .PB_HorizFAddD => (horiz_in_base a)
  | .PB_HorizFSubS => (horiz_in_base a)
  | .PB_HorizFSubD => (horiz_in_base a)

/-- Type quantifiers: ew : Nat, List.elem ew [16, 32, 64] -/
def packed_horiz (op : PackedBinOp) (ew : Nat) (src : (BitVec 128)) : SailM (BitVec 64) := do
  let r : (BitVec 64) := (zeros (n := 64))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv 64 ew) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let s := ((i *i 2) *i ew)
      let d := (i *i ew)
      (pure (Sail.BitVec.updateSubrange r ((d +i ew) -i 1) d
          (← (packed_elem_op_base op (Sail.BitVec.extractLsb src ((s +i ew) -i 1) s)
              (Sail.BitVec.extractLsb src ((s +i (2 *i ew)) -i 1) (s +i ew))))))
  (pure loop_vars)

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [8, 16, 32, 64, 128] -/
def packed_elem_op (op : PackedBinOp) (a : (BitVec k_eb)) (b : (BitVec k_eb)) : SailM (BitVec k_eb) := do
  match op with
  | .PB_HorizAddW =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:201.40-201.41"
      (pure ((← (packed_horiz PB_Add 16 b)) +++ (← (packed_horiz PB_Add 16 a)))))
  | .PB_HorizAddD =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:202.40-202.41"
      (pure ((← (packed_horiz PB_Add 32 b)) +++ (← (packed_horiz PB_Add 32 a)))))
  | .PB_HorizSatAddW =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:203.40-203.41"
      (pure ((← (packed_horiz PB_SatAddS 16 b)) +++ (← (packed_horiz PB_SatAddS 16 a)))))
  | .PB_HorizSubW =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:204.40-204.41"
      (pure ((← (packed_horiz PB_Sub 16 b)) +++ (← (packed_horiz PB_Sub 16 a)))))
  | .PB_HorizSubD =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:205.40-205.41"
      (pure ((← (packed_horiz PB_Sub 32 b)) +++ (← (packed_horiz PB_Sub 32 a)))))
  | .PB_HorizSatSubW =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:206.40-206.41"
      (pure ((← (packed_horiz PB_SatSubS 16 b)) +++ (← (packed_horiz PB_SatSubS 16 a)))))
  | .PB_HorizFAddS =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:207.40-207.41"
      (pure ((← (packed_horiz PB_FAdd 32 b)) +++ (← (packed_horiz PB_FAdd 32 a)))))
  | .PB_HorizFAddD =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:208.40-208.41"
      (pure ((← (packed_horiz PB_FAdd 64 b)) +++ (← (packed_horiz PB_FAdd 64 a)))))
  | .PB_HorizFSubS =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:209.40-209.41"
      (pure ((← (packed_horiz PB_FSub 32 b)) +++ (← (packed_horiz PB_FSub 32 a)))))
  | .PB_HorizFSubD =>
    (do
      sail_assert ((Sail.BitVec.length b) == 128) "insn_simd.sail:210.40-210.41"
      (pure ((← (packed_horiz PB_FSub 64 b)) +++ (← (packed_horiz PB_FSub 64 a)))))
  | _ => (packed_elem_op_base op a b)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [64, 128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64, 128] -/
def packed_binop (op : PackedBinOp) (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length b)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length r) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i eb)
      (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
          (← (packed_elem_op op (velem_nat eb a i) (velem_nat eb b i)))))
  (pure loop_vars)

def undefined_PackedLaneImmOp (_ : Unit) : SailM PackedLaneImmOp := do
  (internal_pick [PLI_Pshufd, PLI_Pshufhw, PLI_Pshuflw])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def PackedLaneImmOp_of_num (arg_ : Nat) : PackedLaneImmOp :=
  match arg_ with
  | 0 => PLI_Pshufd
  | 1 => PLI_Pshufhw
  | _ => PLI_Pshuflw

def num_of_PackedLaneImmOp (arg_ : PackedLaneImmOp) : Int :=
  match arg_ with
  | .PLI_Pshufd => 0
  | .PLI_Pshufhw => 1
  | .PLI_Pshuflw => 2

def packed_lane_imm_elem (op : PackedLaneImmOp) (src : (BitVec 128)) (imm : (BitVec 8)) : (BitVec 128) := Id.run do
  match op with
  | .PLI_Pshufd =>
    (do
      let r : (BitVec 128) := (zeros (n := 128))
      let loop_i_lower := 0
      let loop_i_upper := 3
      let mut loop_vars := r
      for i in [loop_i_lower:loop_i_upper:1]i do
        let r := loop_vars
        loop_vars :=
          let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm ((i *i 2) +i 1) (i *i 2)))
          let lo := (i *i 32)
          (Sail.BitVec.updateSubrange r (lo +i 31) lo (velem_nat 32 src sel))
      (pure loop_vars))
  | .PLI_Pshufhw =>
    (do
      let r : (BitVec 128) := (zeros (n := 128))
      let r : (BitVec 128) := (Sail.BitVec.updateSubrange r 63 0 (Sail.BitVec.extractLsb src 63 0))
      let loop_i_lower := 0
      let loop_i_upper := 3
      let mut loop_vars_1 := r
      for i in [loop_i_lower:loop_i_upper:1]i do
        let r := loop_vars_1
        loop_vars_1 :=
          let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm ((i *i 2) +i 1) (i *i 2)))
          let lo := ((i *i 16) +i 64)
          (Sail.BitVec.updateSubrange r (lo +i 15) lo (velem_nat 16 src (sel +i 4)))
      (pure loop_vars_1))
  | .PLI_Pshuflw =>
    (do
      let r : (BitVec 128) := (zeros (n := 128))
      let r : (BitVec 128) :=
        (Sail.BitVec.updateSubrange r 127 64 (Sail.BitVec.extractLsb src 127 64))
      let loop_i_lower := 0
      let loop_i_upper := 3
      let mut loop_vars_2 := r
      for i in [loop_i_lower:loop_i_upper:1]i do
        let r := loop_vars_2
        loop_vars_2 :=
          let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm ((i *i 2) +i 1) (i *i 2)))
          let lo := (i *i 16)
          (Sail.BitVec.updateSubrange r (lo +i 15) lo (velem_nat 16 src sel))
      (pure loop_vars_2))

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def packed_lane_imm_op (op : PackedLaneImmOp) (src : (BitVec k_vl)) (imm : (BitVec 8)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (packed_lane_imm_elem op (velem_nat 128 src i) imm))
  (pure loop_vars)

def undefined_PackedShiftOp (_ : Unit) : SailM PackedShiftOp := do
  (internal_pick [PS_Srl, PS_Sra, PS_Sll])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def PackedShiftOp_of_num (arg_ : Nat) : PackedShiftOp :=
  match arg_ with
  | 0 => PS_Srl
  | 1 => PS_Sra
  | _ => PS_Sll

def num_of_PackedShiftOp (arg_ : PackedShiftOp) : Int :=
  match arg_ with
  | .PS_Srl => 0
  | .PS_Sra => 1
  | .PS_Sll => 2

/-- Type quantifiers: count : Nat, k_vl : Nat, eb : Nat, List.elem k_vl [64, 128, 256, 512] ∧
  List.elem eb [16, 32, 64, 128], 0 ≤ count ∧ count ≤ (2 ^ 64 - 1) -/
def packed_uniform_shift (op : PackedShiftOp) (eb : Nat) (src : (BitVec k_vl)) (count : Nat) : (BitVec k_vl) := Id.run do
  let c := (packed_shift_count eb (to_bits (l := 64) count))
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i eb)
      let e := (velem_nat eb src i)
      (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
        (match op with
        | .PS_Srl => (shiftr e c)
        | .PS_Sra => (zopz0zKzKzK e c)
        | .PS_Sll => (shiftl e c)))
  (pure loop_vars)

/-- Type quantifiers: half : Nat, k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64], List.elem half [0, 64] -/
def packed_unpack (eb : Nat) (half : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length b)))
  let elems_per_half := (Int.tdiv 64 eb)
  let loop_j_lower := 0
  let loop_j_upper := ((Int.tdiv (Sail.BitVec.length r) 128) -i 1)
  let mut loop_vars := r
  for j in [loop_j_lower:loop_j_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lbase := (j *i 128)
      let loop_i_lower := 0
      let loop_i_upper := (elems_per_half -i 1)
      let mut loop_vars_1 := r
      for i in [loop_i_lower:loop_i_upper:1]i do
        let r := loop_vars_1
        loop_vars_1 :=
          let src_lo := ((lbase +i half) +i (i *i eb))
          let dst_lo := (lbase +i ((i *i 2) *i eb))
          let r : (BitVec k_vl) :=
            (Sail.BitVec.updateSubrange r ((dst_lo +i eb) -i 1) dst_lo
              (Sail.BitVec.extractLsb a ((src_lo +i eb) -i 1) src_lo))
          (Sail.BitVec.updateSubrange r ((dst_lo +i (2 *i eb)) -i 1) (dst_lo +i eb)
            (Sail.BitVec.extractLsb b ((src_lo +i eb) -i 1) src_lo))
      (pure loop_vars_1)
  (pure loop_vars)

def convert_fp32_to_bf16 (x : (BitVec 32)) : (BitVec 16) :=
  let exp : byte := (Sail.BitVec.extractLsb x 30 23)
  let mant : (BitVec 23) := (Sail.BitVec.extractLsb x 22 0)
  let exp_zero : (BitVec 1) := (is_zero exp)
  let exp_all : (BitVec 1) := (is_zero (Complement.complement exp))
  let mant_nz : (BitVec 1) := (is_nonzero mant)
  let r_zero : word := ((BitVec.access x 31) +++ (zeros (n := 15)))
  let r_nan : word := ((Sail.BitVec.extractLsb x 31 16) ||| 0x0040#16)
  let r_inf : word := (Sail.BitVec.extractLsb x 31 16)
  let r_normal : word :=
    (Sail.BitVec.extractLsb ((x + 0x00007FFF#32) + (zero_extend (m := 32) (BitVec.access x 16))) 31
      16)
  let r1 : word := (blend r_normal r_zero exp_zero)
  let r2 : word := (blend r1 r_inf (exp_all &&& (Complement.complement mant_nz)))
  (blend r2 r_nan (exp_all &&& mant_nz))

def undefined_PackedNarrowOp (_ : Unit) : SailM PackedNarrowOp := do
  (internal_pick [PN_Trunc, PN_SatU, PN_SatS, PN_SatSU, PN_FP32toBF16])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 4 -/
def PackedNarrowOp_of_num (arg_ : Nat) : PackedNarrowOp :=
  match arg_ with
  | 0 => PN_Trunc
  | 1 => PN_SatU
  | 2 => PN_SatS
  | 3 => PN_SatSU
  | _ => PN_FP32toBF16

def num_of_PackedNarrowOp (arg_ : PackedNarrowOp) : Int :=
  match arg_ with
  | .PN_Trunc => 0
  | .PN_SatU => 1
  | .PN_SatS => 2
  | .PN_SatSU => 3
  | .PN_FP32toBF16 => 4

/-- Type quantifiers: k_src : Nat, dst : Nat, List.elem k_src [16, 32, 64] ∧
  List.elem dst [8, 16, 32] ∧ k_src > dst -/
def packed_narrow_elem (op : PackedNarrowOp) (dst : Nat) (a : (BitVec k_src)) : SailM (BitVec dst) := do
  match op with
  | .PN_Trunc => (pure (Sail.BitVec.extractLsb a (dst -i 1) 0))
  | .PN_SatU => (pure (sat_u (dst := dst) a))
  | .PN_SatS => (pure (sat_s (dst := dst) a))
  | .PN_SatSU => (pure (sat_su (dst := dst) a))
  | .PN_FP32toBF16 =>
    (do
      sail_assert (((Sail.BitVec.length a) == 32) && (dst == 16)) "insn_simd.sail:351.51-351.52"
      (pure (convert_fp32_to_bf16 a)))

/-- Type quantifiers: k_vl : Nat, src_eb : Nat, dst_eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem src_eb [16, 32, 64] ∧ List.elem dst_eb [8, 16, 32] ∧ src_eb > dst_eb -/
def packed_narrow_unop (op : PackedNarrowOp) (src_eb : Nat) (dst_eb : Nat) (a : (BitVec k_vl)) : SailM (BitVec ((k_vl * dst_eb) / src_eb)) := do
  let r : (BitVec ((k_vl * dst_eb) / src_eb)) :=
    (zeros (n := (Int.ediv ((Sail.BitVec.length a) *i dst_eb) src_eb)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length a) src_eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let slo := (i *i src_eb)
      let dlo := (i *i dst_eb)
      (pure (Sail.BitVec.updateSubrange r ((dlo +i dst_eb) -i 1) dlo
          (← (packed_narrow_elem op dst_eb (Sail.BitVec.extractLsb a ((slo +i src_eb) -i 1) slo)))))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, src : Nat, dst : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem src [16, 32] ∧ List.elem dst [8, 16] ∧ src = (dst * 2) -/
def packed_pack (op : PackedNarrowOp) (src : Nat) (dst : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length b)))
  let elems := (Int.tdiv 128 src)
  let loop_j_lower := 0
  let loop_j_upper := ((Int.tdiv (Sail.BitVec.length r) 128) -i 1)
  let mut loop_vars := r
  for j in [loop_j_lower:loop_j_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lbase := (j *i 128)
      let loop_i_lower := 0
      let loop_i_upper := (elems -i 1)
      let mut loop_vars_1 := r
      for i in [loop_i_lower:loop_i_upper:1]i do
        let r := loop_vars_1
        loop_vars_1 ← do
          let slo := (lbase +i (i *i src))
          let a_lo := (lbase +i (i *i dst))
          let b_lo := ((lbase +i 64) +i (i *i dst))
          let r ←
            (pure (Sail.BitVec.updateSubrange r ((a_lo +i dst) -i 1) a_lo
                (← (packed_narrow_elem op dst (Sail.BitVec.extractLsb a ((slo +i src) -i 1) slo)))))
          (pure (Sail.BitVec.updateSubrange r ((b_lo +i dst) -i 1) b_lo
              (← (packed_narrow_elem op dst (Sail.BitVec.extractLsb b ((slo +i src) -i 1) slo)))))
      (pure loop_vars_1)
  (pure loop_vars)

def undefined_PackedWidenOp (_ : Unit) : SailM PackedWidenOp := do
  (internal_pick [PW_SignExtend, PW_ZeroExtend])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 1 -/
def PackedWidenOp_of_num (arg_ : Nat) : PackedWidenOp :=
  match arg_ with
  | 0 => PW_SignExtend
  | _ => PW_ZeroExtend

def num_of_PackedWidenOp (arg_ : PackedWidenOp) : Int :=
  match arg_ with
  | .PW_SignExtend => 0
  | .PW_ZeroExtend => 1

/-- Type quantifiers: vl : Nat, k_n : Nat, src_eb : Nat, dst_eb : Nat, List.elem vl [128, 256, 512]
  ∧
  List.elem src_eb [8, 16, 32] ∧
  List.elem dst_eb [16, 32, 64] ∧ dst_eb > src_eb ∧ k_n > 0 ∧ (k_n * dst_eb) = (vl * src_eb) -/
def packed_widen_unop {vl : _} (op : PackedWidenOp) (src_eb : Nat) (dst_eb : Nat) (a : (BitVec k_n)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl dst_eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let slo := (i *i src_eb)
      let dlo := (i *i dst_eb)
      let elem := (Sail.BitVec.extractLsb a ((slo +i src_eb) -i 1) slo)
      (Sail.BitVec.updateSubrange r ((dlo +i dst_eb) -i 1) dlo
        (match op with
        | .PW_SignExtend => (sign_extend (m := dst_eb) elem)
        | .PW_ZeroExtend => (zero_extend (m := dst_eb) elem)))
  (pure loop_vars)

def undefined_PackedTernaryOp (_ : Unit) : SailM PackedTernaryOp := do
  (internal_pick
    [PT_FMAdd, PT_FMSub, PT_FNMAdd, PT_FNMSub, PT_FunnelShl, PT_FunnelShr, PT_DPBusd, PT_DPBusds, PT_DPWssd, PT_DPWssds])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 9 -/
def PackedTernaryOp_of_num (arg_ : Nat) : PackedTernaryOp :=
  match arg_ with
  | 0 => PT_FMAdd
  | 1 => PT_FMSub
  | 2 => PT_FNMAdd
  | 3 => PT_FNMSub
  | 4 => PT_FunnelShl
  | 5 => PT_FunnelShr
  | 6 => PT_DPBusd
  | 7 => PT_DPBusds
  | 8 => PT_DPWssd
  | _ => PT_DPWssds

def num_of_PackedTernaryOp (arg_ : PackedTernaryOp) : Int :=
  match arg_ with
  | .PT_FMAdd => 0
  | .PT_FMSub => 1
  | .PT_FNMAdd => 2
  | .PT_FNMSub => 3
  | .PT_FunnelShl => 4
  | .PT_FunnelShr => 5
  | .PT_DPBusd => 6
  | .PT_DPBusds => 7
  | .PT_DPWssd => 8
  | .PT_DPWssds => 9

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [8, 16, 32, 64] -/
def packed_ternary_elem (op : PackedTernaryOp) (a : (BitVec k_eb)) (b : (BitVec k_eb)) (c : (BitVec k_eb)) : SailM (BitVec k_eb) := do
  match op with
  | .PT_FMAdd => (fp_fmadd a b c)
  | .PT_FMSub => (fp_fmsub a b c)
  | .PT_FNMAdd => (fp_fnmadd a b c)
  | .PT_FNMSub => (fp_fnmsub a b c)
  | .PT_FunnelShl =>
    (pure (velem_nat (Sail.BitVec.length c)
        (shiftl (a +++ b) (Int.tmod (BitVec.toNatInt c) (Sail.BitVec.length c))) 1))
  | .PT_FunnelShr =>
    (pure (velem_nat (Sail.BitVec.length c)
        (shiftr (b +++ a) (Int.tmod (BitVec.toNatInt c) (Sail.BitVec.length c))) 0))
  | .PT_DPBusd =>
    (do
      sail_assert ((Sail.BitVec.length c) == 32) "insn_simd.sail:429.20-429.21"
      (pure (to_bits_truncate (l := 32)
          (((((BitVec.toInt a) +i ((BitVec.toNatInt (Sail.BitVec.extractLsb b 7 0)) *i (BitVec.toInt
                      (Sail.BitVec.extractLsb c 7 0)))) +i ((BitVec.toNatInt
                    (Sail.BitVec.extractLsb b 15 8)) *i (BitVec.toInt
                    (Sail.BitVec.extractLsb c 15 8)))) +i ((BitVec.toNatInt
                  (Sail.BitVec.extractLsb b 23 16)) *i (BitVec.toInt
                  (Sail.BitVec.extractLsb c 23 16)))) +i ((BitVec.toNatInt
                (Sail.BitVec.extractLsb b 31 24)) *i (BitVec.toInt (Sail.BitVec.extractLsb c 31 24)))))))
  | .PT_DPBusds =>
    (do
      sail_assert ((Sail.BitVec.length c) == 32) "insn_simd.sail:437.20-437.21"
      (pure (sat_s (dst := (Sail.BitVec.length c))
          (to_bits_truncate (l := 33)
            (((((BitVec.toInt a) +i ((BitVec.toNatInt (Sail.BitVec.extractLsb b 7 0)) *i (BitVec.toInt
                        (Sail.BitVec.extractLsb c 7 0)))) +i ((BitVec.toNatInt
                      (Sail.BitVec.extractLsb b 15 8)) *i (BitVec.toInt
                      (Sail.BitVec.extractLsb c 15 8)))) +i ((BitVec.toNatInt
                    (Sail.BitVec.extractLsb b 23 16)) *i (BitVec.toInt
                    (Sail.BitVec.extractLsb c 23 16)))) +i ((BitVec.toNatInt
                  (Sail.BitVec.extractLsb b 31 24)) *i (BitVec.toInt
                  (Sail.BitVec.extractLsb c 31 24))))))))
  | .PT_DPWssd =>
    (do
      sail_assert ((Sail.BitVec.length c) == 32) "insn_simd.sail:445.20-445.21"
      (pure (to_bits_truncate (l := 32)
          (((BitVec.toInt a) +i ((BitVec.toInt (Sail.BitVec.extractLsb b 15 0)) *i (BitVec.toInt
                  (Sail.BitVec.extractLsb c 15 0)))) +i ((BitVec.toInt
                (Sail.BitVec.extractLsb b 31 16)) *i (BitVec.toInt (Sail.BitVec.extractLsb c 31 16)))))))
  | .PT_DPWssds =>
    (do
      sail_assert ((Sail.BitVec.length c) == 32) "insn_simd.sail:451.20-451.21"
      (pure (sat_s (dst := (Sail.BitVec.length c))
          (to_bits_truncate (l := 33)
            (((BitVec.toInt a) +i ((BitVec.toInt (Sail.BitVec.extractLsb b 15 0)) *i (BitVec.toInt
                    (Sail.BitVec.extractLsb c 15 0)))) +i ((BitVec.toInt
                  (Sail.BitVec.extractLsb b 31 16)) *i (BitVec.toInt
                  (Sail.BitVec.extractLsb c 31 16))))))))

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def packed_ternop (op : PackedTernaryOp) (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) (c : (BitVec k_vl)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length c)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length r) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i eb)
      (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
          (← (packed_ternary_elem op (velem_nat eb a i) (velem_nat eb b i) (velem_nat eb c i)))))
  (pure loop_vars)

/-- Type quantifiers: k_n : Nat, List.elem k_n [64, 128, 256] -/
def avx_vcvtph2ps (src : (BitVec k_n)) (mask : (BitVec 64)) : SailM ((BitVec (k_n * 2)) × (BitVec 6)) := do
  let r : (BitVec (k_n * 2)) := (zeros (n := ((Sail.BitVec.length src) *i 2)))
  let flags : (BitVec 6) := (zeros (n := 6))
  let (flags, r) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) 16) -i 1)
    let mut loop_vars := (flags, r)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (flags, r) := loop_vars
      loop_vars ← do
        let lo := (i *i 32)
        let (value, status) ← do (fp16_to_fp32 (velem_nat 16 src i))
        let r : (BitVec (k_n * 2)) :=
          (Sail.BitVec.updateSubrange r (lo +i 31) lo
            (value &&& (sign_extend (m := 32) (BitVec.access mask i))))
        let flags : (BitVec 6) :=
          (flags ||| (status &&& (sign_extend (m := 6) (BitVec.access mask i))))
        (pure (flags, r))
    (pure loop_vars) ) : SailM ((BitVec 6) × (BitVec (k_n * 2))) )
  (pure (r, flags))

/-- Type quantifiers: k_n : Nat, List.elem k_n [128, 256, 512] -/
def avx_vcvtps2ph (src : (BitVec k_n)) (rc : (BitVec 2)) (mask : (BitVec 64)) : SailM ((BitVec (k_n / 2)) × (BitVec 6)) := do
  let r : (BitVec (k_n / 2)) := (zeros (n := (Int.ediv (Sail.BitVec.length src) 2)))
  let flags : (BitVec 6) := (zeros (n := 6))
  let mxcsr ← do (__stmxcsr ())
  let intel ← do (pure (bool_to_bit ((← readReg vendor) == Vendor_Intel)))
  let (flags, r) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src) 32) -i 1)
    let mut loop_vars := (flags, r)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (flags, r) := loop_vars
      loop_vars ← do
        let lo := (i *i 16)
        let (value, status) ← do
          (fp32_to_fp16 (velem_nat 32 src i) rc (BitVec.access mxcsr 6)
            (Sail.BitVec.extractLsb mxcsr 11 10) intel)
        let r : (BitVec (k_n / 2)) :=
          (Sail.BitVec.updateSubrange r (lo +i 15) lo
            (value &&& (sign_extend (m := 16) (BitVec.access mask i))))
        let flags : (BitVec 6) :=
          (flags ||| (status &&& (sign_extend (m := 6) (BitVec.access mask i))))
        (pure (flags, r))
    (pure loop_vars) ) : SailM ((BitVec 6) × (BitVec (k_n / 2))) )
  (pure (r, flags))

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_gf2p8mulb (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) 8) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 8)
      (Sail.BitVec.updateSubrange r (lo +i 7) lo
        (gf2p8_mul (velem_nat 8 src1 i) (velem_nat 8 src2 i)))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_gf2p8affineqb (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (imm8 : (BitVec 8)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) 8) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 8)
      (Sail.BitVec.updateSubrange r (lo +i 7) lo
        (gf2p8_affine (velem_nat 8 src1 i) (velem_nat 64 src2 (Int.tdiv i 8)) imm8))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_gf2p8affineinvqb (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (imm8 : (BitVec 8)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) 8) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 8)
      (Sail.BitVec.updateSubrange r (lo +i 7) lo
        (gf2p8_affine (gf2p8_inv (velem_nat 8 src1 i)) (velem_nat 64 src2 (Int.tdiv i 8)) imm8))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧ List.elem eb [32, 64] -/
def vp2intersect (eb : Nat) (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) : ((BitVec 64) × (BitVec 64)) := Id.run do
  let m1 : qword := (zeros (n := 64))
  let m2 : qword := (zeros (n := 64))
  let (m1, m2) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) eb) -i 1)
    let mut loop_vars := (m1, m2)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (m1, m2) := loop_vars
      loop_vars ← do
        let (m1, m2) ← (( do
          let loop_j_lower := 0
          let loop_j_upper := ((Int.tdiv (Sail.BitVec.length src2) eb) -i 1)
          let mut loop_vars_1 := (m1, m2)
          for j in [loop_j_lower:loop_j_upper:1]i do
            let (m1, m2) := loop_vars_1
            loop_vars_1 :=
              let hit := (is_eq (velem_nat eb src1 i) (velem_nat eb src2 j))
              let m1 : qword := (BitVec.update m1 i ((BitVec.access m1 i) ||| hit))
              let m2 : qword := (BitVec.update m2 j ((BitVec.access m2 j) ||| hit))
              (m1, m2)
          (pure loop_vars_1) ) : Id ((BitVec 64) × (BitVec 64)) )
        (pure (m1, m2))
    (pure loop_vars) ) : Id ((BitVec 64) × (BitVec 64)) )
  (pure (m1, m2))

def undefined_AesRound (_ : Unit) : SailM AesRound := do
  (internal_pick [AES_Enc, AES_EncLast, AES_Dec, AES_DecLast])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def AesRound_of_num (arg_ : Nat) : AesRound :=
  match arg_ with
  | 0 => AES_Enc
  | 1 => AES_EncLast
  | 2 => AES_Dec
  | _ => AES_DecLast

def num_of_AesRound (arg_ : AesRound) : Int :=
  match arg_ with
  | .AES_Enc => 0
  | .AES_EncLast => 1
  | .AES_Dec => 2
  | .AES_DecLast => 3

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def aes_round_of_opcode (op : Nat) : AesRound :=
  match op with
  | 220 => AES_Enc
  | 221 => AES_EncLast
  | 222 => AES_Dec
  | _ => AES_DecLast

def aes_round (op : AesRound) (state : (BitVec 128)) (key : (BitVec 128)) : (BitVec 128) :=
  match op with
  | .AES_Enc => (aesenc state key)
  | .AES_EncLast => (aesenclast state key)
  | .AES_Dec => (aesdec state key)
  | .AES_DecLast => (aesdeclast state key)

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_aes_round (op : AesRound) (state : (BitVec k_vl)) (key : (BitVec k_vl)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length state)))
  let loop_lane_lower := 0
  let loop_lane_upper := ((Int.tdiv (Sail.BitVec.length state) 128) -i 1)
  let mut loop_vars := r
  for lane in [loop_lane_lower:loop_lane_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (lane *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (aes_round op (velem_nat 128 state lane) (velem_nat 128 key lane)))
  (pure loop_vars)

def avx_vpermilps_128 (src : (BitVec 128)) (ctrl : (BitVec 128)) : (BitVec 128) := Id.run do
  let r : xmmword := (zeros (n := 128))
  let loop_i_lower := 0
  let loop_i_upper := 3
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 32)
      (Sail.BitVec.updateSubrange r (lo +i 31) lo
        (velem_bits 32 src (Sail.BitVec.extractLsb (velem_nat 32 ctrl i) 1 0)))
  (pure loop_vars)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_vpermilps {vl : _} (src : (BitVec vl)) (ctrl : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (avx_vpermilps_128 (velem_nat 128 src i) (velem_nat 128 ctrl i)))
  (pure loop_vars)

def avx_vpermilpd_128 (src : (BitVec 128)) (ctrl : (BitVec 128)) : (BitVec 128) :=
  let lo : (BitVec 64) :=
    (blend (Sail.BitVec.extractLsb src 63 0) (Sail.BitVec.extractLsb src 127 64)
      (BitVec.access ctrl 1))
  let hi : (BitVec 64) :=
    (blend (Sail.BitVec.extractLsb src 63 0) (Sail.BitVec.extractLsb src 127 64)
      (BitVec.access ctrl 65))
  (hi +++ lo)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256, 512] -/
def avx_vpermilpd {vl : _} (src : (BitVec vl)) (ctrl : (BitVec vl)) : (BitVec vl) := Id.run do
  let r : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl 128) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (avx_vpermilpd_128 (velem_nat 128 src i) (velem_nat 128 ctrl i)))
  (pure loop_vars)

def avx_vpermilpd_imm_128 (src : (BitVec 128)) (imm : (BitVec 8)) : (BitVec 128) :=
  ((velem_bits 64 src (BitVec.access imm 1)) +++ (velem_bits 64 src (BitVec.access imm 0)))

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256, 512] -/
def avx_vpermilpd_imm (src : (BitVec k_vl)) (imm : (BitVec 8)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src)))
  let loop_lane_lower := 0
  let loop_lane_upper := ((Int.tdiv (Sail.BitVec.length src) 128) -i 1)
  let mut loop_vars := r
  for lane in [loop_lane_lower:loop_lane_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (lane *i 128)
      (Sail.BitVec.updateSubrange r (lo +i 127) lo
        (avx_vpermilpd_imm_128 (velem_nat 128 src lane) (shiftr imm (lane *i 2))))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def packed_permute (eb : Nat) (src : (BitVec k_vl)) (idx : (BitVec k_vl)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src)))
  let n := (Int.tdiv (Sail.BitVec.length src) eb)
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let j := (Int.tmod (BitVec.toNatInt (velem_nat eb idx i)) n)
      let lo := (i *i eb)
      (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo (velem_nat eb src j))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def packed_permute2 (eb : Nat) (t1 : (BitVec k_vl)) (t2 : (BitVec k_vl)) (idx : (BitVec k_vl)) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length t2)))
  let n := (Int.tdiv (Sail.BitVec.length t2) eb)
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let j := (Int.tmod (BitVec.toNatInt (velem_nat eb idx i)) (2 *i n))
      let k := (Int.tmod j n)
      let sel : (BitVec 1) := (bool_to_bit (j ≥b n))
      let lo := (i *i eb)
      (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
        (blend (velem_nat eb t1 k) (velem_nat eb t2 k) sel))
  (pure loop_vars)

/-- Type quantifiers: elem_bytes : Int, nbytes : Int -/
def simd_check_masked_addresses (m : MemRef) (mask : (BitVec 64)) (nbytes : Int) (elem_bytes : Int) : SailM Unit := do
  if ((((← readReg vendor) == Vendor_Intel) && ((← readReg cur_mode) == LongMode)) : Bool)
  then
    (do
      let off : Int := 0
      let k : qword := mask
      let (k, off) ← (( do
        let mut loop_vars := (k, off)
        while (λ (k, off) => ((off <b nbytes) && (k != (zeros (n := 64))))) loop_vars do
          let (k, off) := loop_vars
          loop_vars ← do
            if (((BitVec.access k 0) == 1#1) : Bool)
            then
              (do
                let _ ← do (seg_linear_at m off elem_bytes Seg_Address)
                (pure ()))
            else (pure ())
            let off : Int := (off +i elem_bytes)
            let k : qword := (shiftr k 1)
            (pure (k, off))
        (pure loop_vars) ) : SailM ((BitVec 64) × Int) )
      (pure ()))
  else (pure ())

/-- Type quantifiers: vl : Nat, eb : Nat, List.elem vl [8, 16, 32, 64, 128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] ∧ eb ≤ vl -/
def simd_masked_load {vl : _} (m : MemRef) (mask : (BitVec 64)) (eb : Nat) : SailM (BitVec vl) := do
  (simd_check_masked_addresses m mask (Int.tdiv vl 8) (Int.tdiv eb 8))
  let result : (BitVec vl) := (zeros (n := vl))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv vl eb) -i 1)
  let mut loop_vars := result
  for i in [loop_i_lower:loop_i_upper:1]i do
    let result := loop_vars
    loop_vars ← do
      if (((BitVec.access mask i) == 1#1) : Bool)
      then
        (do
          let lo := (i *i eb)
          let addr ← do (seg_linear_at m (Int.tdiv lo 8) (Int.tdiv eb 8) Seg_Read)
          (pure (Sail.BitVec.updateSubrange result ((lo +i eb) -i 1) lo
              (← (read_mem_data (n := eb) addr)))))
      else (pure result)
  (pure loop_vars)

/-- Type quantifiers: k_ex1350250_ : Bool, elem_bytes : Int, nbytes : Int -/
def simd_masked_store_run (m : MemRef) (data : (BitVec 512)) (mask : (BitVec 64)) (nbytes : Int) (elem_bytes : Int) (check_only : Bool) : SailM Unit := do
  sail_assert ((elem_bytes >b 0) && ((0 ≤b nbytes) && (nbytes ≤b 64))) "insn_simd.sail:732.52-732.53"
  let active :=
    (mask &&& (BitVec.subInt (shiftl 0x0000000000000001#64 (Int.tdiv nbytes elem_bytes)) 1))
  (simd_check_masked_addresses m active nbytes elem_bytes)
  let intel ← do (pure ((← readReg vendor) == Vendor_Intel))
  let write_pass :=
    if (intel : Bool)
    then 2
    else 1
  let end_pass :=
    if (check_only : Bool)
    then (write_pass -i 1)
    else write_pass
  let loop_pass_lower := 0
  let loop_pass_upper := end_pass
  let mut loop_vars := ()
  for pass in [loop_pass_lower:loop_pass_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let off : Int := 0
      let k ← (( do
        if ((intel && (pass == 0)) : Bool)
        then (pure (active &&& (BitVec.addInt (Complement.complement active) 1)))
        else
          (do
            if ((intel && (pass == 1)) : Bool)
            then (pure (shiftr 0x8000000000000000#64 (← (clz active))))
            else (pure active)) ) : SailM qword )
      let (k, off) ← (( do
        let mut loop_vars_1 := (k, off)
        while (λ (k, off) => (off <b nbytes)) loop_vars_1 do
          let (k, off) := loop_vars_1
          loop_vars_1 ← do
            if (((BitVec.access k 0) == 1#1) : Bool)
            then
              (do
                let addr ← do (seg_linear_at m off elem_bytes Seg_Write)
                if ((pass == write_pass) : Bool)
                then
                  (write_mem_linear (n := (8 *i elem_bytes)) addr
                    (get_slice_int (8 *i elem_bytes) (BitVec.toNatInt data) (off *i 8)))
                else
                  (do
                    if (intel : Bool)
                    then
                      (do
                        let probe := (BitVec.addInt addr (pass *i (elem_bytes -i 1)))
                        let _ ← do (translate_addr probe PT_Write)
                        (pure ()))
                    else (check_crossing_pages addr elem_bytes PT_Write)))
            else (pure ())
            let off : Int := (off +i elem_bytes)
            let k : qword := (shiftr k 1)
            (pure (k, off))
        (pure loop_vars_1) ) : SailM ((BitVec 64) × Int) )
      (pure ())
  (pure loop_vars)

/-- Type quantifiers: elem_bytes : Int, nbytes : Int -/
def simd_check_masked_store (m : MemRef) (mask : (BitVec 64)) (nbytes : Int) (elem_bytes : Int) : SailM Unit := do
  (simd_masked_store_run m (zeros (n := 512)) mask nbytes elem_bytes true)

/-- Type quantifiers: elem_bytes : Int, nbytes : Int -/
def simd_masked_store (m : MemRef) (data : (BitVec 512)) (mask : (BitVec 64)) (nbytes : Int) (elem_bytes : Int) : SailM Unit := do
  (simd_masked_store_run m data mask nbytes elem_bytes false)

/-- Type quantifiers: upto : Int, k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def popcount_mask (v : (BitVec k_n)) (upto : Int) : SailM Int := do
  sail_assert (upto ≥b 0) "insn_simd.sail:777.18-777.19"
  let w : qword := (zero_extend (m := 64) v)
  (popcount (w &&& (BitVec.subInt (shiftl 0x0000000000000001#64 upto) 1)))

/-- Type quantifiers: cnt : Nat, k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [16, 32, 64], 0 ≤ cnt -/
def packed_funnel_shl_imm (eb : Nat) (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (cnt : Nat) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i eb)
      let a := (velem_nat eb src1 i)
      let b := (velem_nat eb src2 i)
      (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
        (velem_nat eb (shiftl (a +++ b) (Int.tmod cnt eb)) 1))
  (pure loop_vars)

/-- Type quantifiers: cnt : Nat, k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [16, 32, 64], 0 ≤ cnt -/
def packed_funnel_shr_imm (eb : Nat) (src1 : (BitVec k_vl)) (src2 : (BitVec k_vl)) (cnt : Nat) : (BitVec k_vl) := Id.run do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src2)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length src2) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i eb)
      let a := (velem_nat eb src1 i)
      let b := (velem_nat eb src2 i)
      (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
        (velem_nat eb (shiftr (b +++ a) (Int.tmod cnt eb)) 0))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def packed_expand (eb : Nat) (src : (BitVec k_vl)) (mask : (BitVec 64)) : SailM (BitVec k_vl) := do
  let result : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src)))
  let n := (Int.tdiv (Sail.BitVec.length src) eb)
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := result
  for i in [loop_i_lower:loop_i_upper:1]i do
    let result := loop_vars
    loop_vars ← do
      let j ← do (popcount_mask mask i)
      sail_assert (j ≥b 0) "insn_simd.sail:818.17-818.18"
      let lo := (i *i eb)
      let src_elem : (BitVec eb) := (get_slice_int eb (BitVec.toNatInt src) (j *i eb))
      let lane_mask : (BitVec eb) := (sign_extend (m := eb) (Sail.BitVec.extractLsb mask i i))
      (pure (Sail.BitVec.updateSubrange result ((lo +i eb) -i 1) lo (src_elem &&& lane_mask)))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def packed_compress (eb : Nat) (src : (BitVec k_vl)) (mask : (BitVec 64)) : SailM (BitVec k_vl) := do
  let result : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length src)))
  let n := (Int.tdiv (Sail.BitVec.length src) eb)
  let loop_i_lower := 0
  let loop_i_upper := (n -i 1)
  let mut loop_vars := result
  for i in [loop_i_lower:loop_i_upper:1]i do
    let result := loop_vars
    loop_vars ← do
      let j ← do (popcount_mask mask i)
      sail_assert (j ≥b 0) "insn_simd.sail:836.17-836.18"
      let src_elem : (BitVec eb) := (get_slice_int eb (BitVec.toNatInt src) (i *i eb))
      let lane_mask : (BitVec eb) := (sign_extend (m := eb) (Sail.BitVec.extractLsb mask i i))
      (pure (result ||| (shiftl
            (zero_extend (m := (Sail.BitVec.length src)) (src_elem &&& lane_mask)) (j *i eb))))
  (pure loop_vars)

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256, 512] ∧
  List.elem eb [8, 16, 32, 64] -/
def packed_compress_mem (eb : Nat) (m : MemRef) (src : (BitVec k_vl)) (mask : (BitVec 64)) : SailM Unit := do
  let result ← do (packed_compress eb src mask)
  let nbytes ← do
    (pure ((← (popcount_mask mask (Int.tdiv (Sail.BitVec.length src) eb))) *i (Int.tdiv eb 8)))
  (simd_masked_store m (zero_extend (m := 512) result) (ones (n := 64)) nbytes (Int.tdiv eb 8))

def set_eflags_fp_result (result : FPCompareResult) : SailM Unit := do
  match result with
  | .FP_UNORDERED =>
    (do
      writeReg ZF 1#1
      writeReg PF 1#1
      writeReg CF 1#1)
  | .FP_GT =>
    (do
      writeReg ZF 0#1
      writeReg PF 0#1
      writeReg CF 0#1)
  | .FP_LT =>
    (do
      writeReg ZF 0#1
      writeReg PF 0#1
      writeReg CF 1#1)
  | .FP_EQ =>
    (do
      writeReg ZF 1#1
      writeReg PF 0#1
      writeReg CF 0#1)
  writeReg OF 0#1
  writeReg SF 0#1
  writeReg AF 0#1

/-- Type quantifiers: k_n : Nat, List.elem k_n [16, 32, 64, 80] -/
def set_eflags_fp_compare (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM Unit := do
  (set_eflags_fp_result (← (fp_compare a b)))

