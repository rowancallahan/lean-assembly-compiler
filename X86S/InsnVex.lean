import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Regs
import X86S.Operands
import X86S.InsnSimd
import X86S.InsnModrm
import X86S.InsnSseFp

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

/-- Type quantifiers: dst : Nat, vl : Nat, List.elem vl [128, 256, 512], 0 ≤ dst ∧ dst ≤ 31 -/
def write_vex_fp {vl : _} (dst : Nat) (result : (BitVec vl)) : SailM Unit := do
  (write_simd (vl := vl) dst (← (sse_fp_result result)))

def undefined_FMAOrder (_ : Unit) : SailM FMAOrder := do
  (internal_pick [FMA_132, FMA_213, FMA_231])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def FMAOrder_of_num (arg_ : Nat) : FMAOrder :=
  match arg_ with
  | 0 => FMA_132
  | 1 => FMA_213
  | _ => FMA_231

def num_of_FMAOrder (arg_ : FMAOrder) : Int :=
  match arg_ with
  | .FMA_132 => 0
  | .FMA_213 => 1
  | .FMA_231 => 2

/-- Type quantifiers: dst : Nat, k_ex1350396_ : Bool, 0 ≤ dst ∧ dst ≤ 31 -/
def exec_vfma_scalar (op : PackedTernaryOp) (order : FMAOrder) (is64 : Bool) (dst : Nat) (src2 : (BitVec 128)) (src3 : (BitVec 128)) : SailM Unit := do
  let d ← (( do (read_simd (vl := 128) dst) ) : SailM xmmword )
  let (a, b, c) : (xmmword × xmmword × xmmword) :=
    match order with
    | .FMA_132 => (d, src3, src2)
    | .FMA_213 => (src2, d, src3)
    | .FMA_231 => (src2, src3, d)
  let eb :=
    if (is64 : Bool)
    then 64
    else 32
  (write_vex_fp (vl := 128) dst
    ((Sail.BitVec.extractLsb d 127 eb) +++ (← (packed_ternary_elem op
          (Sail.BitVec.extractLsb a (eb -i 1) 0) (Sail.BitVec.extractLsb b (eb -i 1) 0)
          (Sail.BitVec.extractLsb c (eb -i 1) 0)))))

def decode_vex2 (byte1 : (BitVec 8)) : (Prefixes × Nat) :=
  let pfx :=
    { (default_prefixes ()) with vex_present := true, rex_r := (Complement.complement
        (BitVec.access byte1 7)), vex_vvvv := (15 -i (BitVec.toNatInt
          (Sail.BitVec.extractLsb byte1 6 3))), vex_l := ((BitVec.access byte1 2) == 1#1), has_opsize := ((Sail.BitVec.extractLsb
          byte1 1 0) == 0b01#2), has_rep := ((Sail.BitVec.extractLsb byte1 1 0) == 0b10#2), has_repne := ((Sail.BitVec.extractLsb
          byte1 1 0) == 0b11#2), has_rex := true }
  (pfx, 1)

def decode_vex3 (byte1 : (BitVec 8)) (byte2 : (BitVec 8)) : SailM (Prefixes × Nat) := do
  let mmmmm : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb byte1 4 0))
  let pfx ← do
    (pure { (default_prefixes ()) with vex_present := true, rex_r := (Complement.complement
          (BitVec.access byte1 7)), rex_x := (Complement.complement (BitVec.access byte1 6)), rex_b := ← if ((bne
             (← readReg cur_mode) LongMode) : Bool)
        then (pure 0#1)
        else (pure (Complement.complement (BitVec.access byte1 5))), vex_w := ((BitVec.access byte2
            7) == 1#1), rex_w := ((BitVec.access byte2 7) == 1#1), vex_vvvv := (15 -i (BitVec.toNatInt
            (Sail.BitVec.extractLsb byte2 6 3))), vex_l := ((BitVec.access byte2 2) == 1#1), has_opsize := ((Sail.BitVec.extractLsb
            byte2 1 0) == 0b01#2), has_rep := ((Sail.BitVec.extractLsb byte2 1 0) == 0b10#2), has_repne := ((Sail.BitVec.extractLsb
            byte2 1 0) == 0b11#2), has_rex := true })
  (pure (pfx, mmmmm))

def vex_vl (pfx : Prefixes) : Int :=
  if (pfx.vex_l : Bool)
  then 256
  else 128

def vex_elem (pfx : Prefixes) : Int :=
  if (pfx.vex_w : Bool)
  then 64
  else 32

def vex_gpr_size (pfx : Prefixes) : SailM Int := do
  if ((pfx.vex_w && ((← readReg cur_mode) == LongMode)) : Bool)
  then (pure 64)
  else (pure 32)

/-- Type quantifiers: vl : Nat, List.elem vl [128, 256] -/
def decode_vex_src {vl : _} (xm : XRM) : SailM (BitVec vl) := do
  match xm with
  | .XRM_reg xi => (read_simd (vl := vl) xi)
  | .XRM_mem m => (read_mem_ref (n := vl) m)

def decode_vex_half_src (pfx : Prefixes) (src : XRM) : SailM (BitVec 128) := do
  if (pfx.vex_l : Bool)
  then (decode_vex_src (vl := 128) src)
  else (pure (zero_extend (m := 128) (← (decode_xmm_partial_src (n := 64) src))))

/-- Type quantifiers: half : Nat, eb : Nat, List.elem eb [8, 16, 32, 64], List.elem half [0, 64] -/
def vex_exec_unpack (eb : Nat) (half : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let vl := (vex_vl pfx)
  (write_simd (vl := vl) dst
    (packed_unpack eb half (← (read_simd (vl := vl) pfx.vex_vvvv))
      (← (decode_vex_src (vl := vl) src))))

/-- Type quantifiers: src_eb : Nat, dst_eb : Nat, List.elem src_eb [16, 32] ∧
  List.elem dst_eb [8, 16] ∧ src_eb = (dst_eb * 2) -/
def vex_exec_pack (op : PackedNarrowOp) (src_eb : Nat) (dst_eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let vl := (vex_vl pfx)
  (write_simd (vl := vl) dst
    (← (packed_pack op src_eb dst_eb (← (read_simd (vl := vl) pfx.vex_vvvv))
        (← (decode_vex_src (vl := vl) src)))))

/-- Type quantifiers: eb : Nat, List.elem eb [16, 32, 64] -/
def vex_exec_shift (op : PackedShiftOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let c ← do
    (pure (BitVec.toNatInt (Sail.BitVec.extractLsb (← (decode_vex_src (vl := 128) src)) 63 0)))
  let vl := (vex_vl pfx)
  (write_simd (vl := vl) dst
    (packed_uniform_shift op eb (← (read_simd (vl := vl) pfx.vex_vvvv)) c))

/-- Type quantifiers: eb : Nat, List.elem eb [8, 16, 32, 64, 128] -/
def vex_exec_binop (op : PackedBinOp) (eb : Nat) (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  let dst := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let vl := (vex_vl pfx)
  (write_simd (vl := vl) dst
    (← (packed_binop op eb (← (read_simd (vl := vl) pfx.vex_vvvv))
        (← (decode_vex_src (vl := vl) src)))))

def vex_kreg_reg (modrm : (BitVec 8)) : Nat :=
  (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))

def vex_kreg_vvvv (pfx : Prefixes) : Nat :=
  (Int.tmod pfx.vex_vvvv 8)

