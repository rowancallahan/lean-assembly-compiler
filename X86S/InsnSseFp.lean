import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.Regs
import X86S.Exceptions
import X86S.Operands
import X86S.Branchless
import X86S.InsnSimd
import X86S.InsnPrefixes
import X86S.InsnModrm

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

def report_simd_exceptions (flags : (BitVec 6)) : SailM Unit := do
  let mxcsr ← do (__stmxcsr ())
  let enabled := (Complement.complement (Sail.BitVec.extractLsb mxcsr 12 7))
  let compute :=
    (is_zero ((Sail.BitVec.extractLsb flags 2 0) &&& (Sail.BitVec.extractLsb enabled 2 0)))
  let status : (BitVec 6) :=
    (((Sail.BitVec.extractLsb flags 5 3) &&& (sign_extend (m := ((5 -i 3) +i 1)) compute)) +++ (Sail.BitVec.extractLsb
        flags 2 0))
  (__ldmxcsr (mxcsr ||| (zero_extend (m := 32) status)))
  if (((status &&& enabled) != (zeros (n := 6))) : Bool)
  then
    (do
      if (((BitVec.access (← readReg CR4) 10) == 0#1) : Bool)
      then (raise_UD ())
      else (pure ())
      sailThrow ((Fault (EXN_XM, 0x00000000#32))))
  else (pure ())

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def sse_fp_result (result : (BitVec k_n)) : SailM (BitVec k_n) := do
  (report_simd_exceptions (← (__take_fp_flags ())))
  (pure result)

/-- Type quantifiers: xreg : Nat, 0 ≤ xreg ∧ xreg ≤ 31 -/
def sse_exec_fp_binop (op : PackedBinOp) (xreg : Nat) (src_xmm : (BitVec 128)) (mp : MandatoryPrefix) : SailM Unit := do
  let _ ← do (__take_fp_flags ())
  match mp with
  | .MP_NONE =>
    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
        (← (sse_fp_result (← (packed_binop op 32 (← (read_simd (vl := 128) xreg)) src_xmm))))))
  | .MP_66 =>
    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
        (← (sse_fp_result (← (packed_binop op 64 (← (read_simd (vl := 128) xreg)) src_xmm))))))
  | .MP_F3 =>
    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 31 0
        (← (sse_fp_result
            (← (packed_elem_op op
                (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xreg) 31 0)
                (Sail.BitVec.extractLsb src_xmm 31 0)))))))
  | .MP_F2 =>
    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 63 0
        (← (sse_fp_result
            (← (packed_elem_op op
                (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xreg) 63 0)
                (Sail.BitVec.extractLsb src_xmm 63 0)))))))

/-- Type quantifiers: xreg : Nat, 0 ≤ xreg ∧ xreg ≤ 31 -/
def sse_exec_fp_unop (op : PackedUnaryOp) (xreg : Nat) (src_xmm : (BitVec 128)) (mp : MandatoryPrefix) : SailM Unit := do
  let _ ← do (__take_fp_flags ())
  match mp with
  | .MP_NONE =>
    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
        (← (sse_fp_result (← (packed_unop op 32 src_xmm))))))
  | .MP_66 =>
    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
        (← (sse_fp_result (← (packed_unop op 64 src_xmm))))))
  | .MP_F3 =>
    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 31 0
        (← (sse_fp_result (← (packed_unary_elem op (Sail.BitVec.extractLsb src_xmm 31 0)))))))
  | .MP_F2 =>
    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 63 0
        (← (sse_fp_result (← (packed_unary_elem op (Sail.BitVec.extractLsb src_xmm 63 0)))))))

/-- Type quantifiers: k_e : Nat, k_f : Nat, k_e > 0 ∧ k_f > 0 ∧ k_e ≤ 64 ∧ k_f ≤ 64 -/
def fpclass (sign : (BitVec 1)) (exp : (BitVec k_e)) (frac : (BitVec k_f)) (imm : (BitVec 8)) (daz : (BitVec 1)) : (BitVec 1) :=
  let exp_all : (BitVec 1) := (is_zero (Complement.complement exp))
  let exp_zero : (BitVec 1) := (is_zero exp)
  let frac_nz : (BitVec 1) := ((is_nonzero frac) &&& (Complement.complement (exp_zero &&& daz)))
  let frac_zero : (BitVec 1) := (Complement.complement frac_nz)
  let is_qnan : (BitVec 1) :=
    (exp_all &&& (frac_nz &&& (BitVec.access frac ((Sail.BitVec.length frac) -i 1))))
  let is_snan : (BitVec 1) :=
    (exp_all &&& (frac_nz &&& (Complement.complement
          (BitVec.access frac ((Sail.BitVec.length frac) -i 1)))))
  (((BitVec.access imm 0) &&& is_qnan) ||| (((BitVec.access imm 1) &&& ((Complement.complement sign) &&& (exp_zero &&& frac_zero))) ||| (((BitVec.access
            imm 2) &&& (sign &&& (exp_zero &&& frac_zero))) ||| (((BitVec.access imm 3) &&& ((Complement.complement
                sign) &&& (exp_all &&& frac_zero))) ||| (((BitVec.access imm 4) &&& (sign &&& (exp_all &&& frac_zero))) ||| (((BitVec.access
                  imm 5) &&& (exp_zero &&& frac_nz)) ||| (((BitVec.access imm 6) &&& (sign &&& ((Complement.complement
                        exp_all) &&& (Complement.complement (exp_zero &&& frac_zero))))) ||| ((BitVec.access
                    imm 7) &&& is_snan))))))))

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [16, 32, 64] -/
def fpclass_elem_daz (v : (BitVec k_eb)) (imm : (BitVec 8)) (daz : (BitVec 1)) : (BitVec 1) :=
  match (Sail.BitVec.length v) with
  | 16 =>
    (fpclass (BitVec.access v 15) (Sail.BitVec.extractLsb v 14 10) (Sail.BitVec.extractLsb v 9 0)
      imm 0#1)
  | 32 =>
    (fpclass (BitVec.access v 31) (Sail.BitVec.extractLsb v 30 23) (Sail.BitVec.extractLsb v 22 0)
      imm daz)
  | _ =>
    (fpclass (BitVec.access v 63) (Sail.BitVec.extractLsb v 62 52) (Sail.BitVec.extractLsb v 51 0)
      imm daz)

/-- Type quantifiers: k_eb : Nat, List.elem k_eb [16, 32, 64] -/
def fpclass_elem (v : (BitVec k_eb)) (imm : (BitVec 8)) : (BitVec 1) :=
  (fpclass_elem_daz v imm 0#1)

/-- Type quantifiers: k_n : Nat, List.elem k_n [16, 32, 64] -/
def simd_compare (a : (BitVec k_n)) (b : (BitVec k_n)) (signaling : (BitVec 1)) (report : (BitVec 1)) : SailM FPCompareResult := do
  let result ← do (fp_compare a b)
  let mxcsr ← do (__stmxcsr ())
  let snan := ((fpclass_elem a 0x80#8) ||| (fpclass_elem b 0x80#8))
  let unordered := (snan ||| ((fpclass_elem a 0x01#8) ||| (fpclass_elem b 0x01#8)))
  let denormal := ((fpclass_elem a 0x20#8) ||| (fpclass_elem b 0x20#8))
  let daz :=
    if (((Sail.BitVec.length b) == 16) : Bool)
    then 0#1
    else (BitVec.access mxcsr 6)
  let ie := (report &&& (unordered &&& (signaling ||| snan)))
  let de :=
    (report &&& ((Complement.complement unordered) &&& ((Complement.complement daz) &&& denormal)))
  (__put_fp_flags (0b0000#4 +++ (de +++ ie)))
  (pure result)

/-- Type quantifiers: k_ex1350317_ : Bool, k_ex1350316_ : Bool, xreg : Nat, eb : Nat, List.elem eb
  [16, 32, 64], 0 ≤ xreg ∧ xreg ≤ 31 -/
def simd_comi (eb : Nat) (xreg : Nat) (src : XRM) (signaling : Bool) (sae : Bool) : SailM Unit := do
  let a ← do (pure (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xreg)) (eb -i 1) 0))
  let b ← do (decode_scalar_src (eb := eb) src)
  let _ ← do (__take_fp_flags ())
  let result ← do
    (simd_compare a b (bool_to_bit signaling) (Complement.complement (bool_to_bit sae)))
  (report_simd_exceptions (← (__take_fp_flags ())))
  (set_eflags_fp_result result)

def eval_fp_predicate (r : FPCompareResult) (pred : (BitVec 4)) : (BitVec 1) :=
  let unord : (BitVec 1) :=
    match r with
    | .FP_UNORDERED => 1#1
    | _ => 0#1
  let eq : (BitVec 1) :=
    match r with
    | .FP_EQ => 1#1
    | _ => 0#1
  let lt : (BitVec 1) :=
    match r with
    | .FP_LT => 1#1
    | _ => 0#1
  let gt : (BitVec 1) :=
    match r with
    | .FP_GT => 1#1
    | _ => 0#1
  let le : (BitVec 1) := (lt ||| eq)
  match pred with
  | 0x0 => eq
  | 0x1 => lt
  | 0x2 => le
  | 0x3 => unord
  | 0x4 => (Complement.complement eq)
  | 0x5 => (Complement.complement lt)
  | 0x6 => (Complement.complement le)
  | 0x7 => (Complement.complement unord)
  | 0x8 => (eq ||| unord)
  | 0x9 => (lt ||| unord)
  | 0xA => (le ||| unord)
  | 0xB => 0#1
  | 0xC => ((Complement.complement eq) &&& (Complement.complement unord))
  | 0xD => ((Complement.complement lt) &&& (Complement.complement unord))
  | 0xE => gt
  | _ => 1#1

/-- Type quantifiers: k_n : Nat, List.elem k_n [16, 32, 64] -/
def cmp_pred5 (a : (BitVec k_n)) (b : (BitVec k_n)) (pred : (BitVec 5)) (report : (BitVec 1)) : SailM (BitVec 1) := do
  let signaling := ((BitVec.access pred 0) ^^^ ((BitVec.access pred 1) ^^^ (BitVec.access pred 4)))
  (pure (eval_fp_predicate (← (simd_compare a b signaling report))
      (Sail.BitVec.extractLsb pred 3 0)))

/-- Type quantifiers: k_n : Nat, List.elem k_n [32, 64] -/
def cmp_pred (a : (BitVec k_n)) (b : (BitVec k_n)) (pred : (BitVec 5)) : SailM (BitVec k_n) := do
  (pure (sign_extend (m := (Sail.BitVec.length b)) (← (cmp_pred5 a b pred 1#1))))

/-- Type quantifiers: k_vl : Nat, eb : Nat, List.elem k_vl [128, 256] ∧ List.elem eb [32, 64] -/
def packed_cmp_pred (eb : Nat) (a : (BitVec k_vl)) (b : (BitVec k_vl)) (pred : (BitVec 5)) : SailM (BitVec k_vl) := do
  let r : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length b)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length r) eb) -i 1)
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      let lo := (i *i eb)
      (pure (Sail.BitVec.updateSubrange r ((lo +i eb) -i 1) lo
          (← (cmp_pred (velem_nat eb a i) (velem_nat eb b i) pred))))
  (pure loop_vars)

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def sse3_fp_op (op : Nat) (mp : MandatoryPrefix) : SailM PackedBinOp := do
  match (op, mp) with
  | (124, .MP_F2) => (pure PB_HorizFAddS)
  | (124, .MP_66) => (pure PB_HorizFAddD)
  | (125, .MP_F2) => (pure PB_HorizFSubS)
  | (125, .MP_66) => (pure PB_HorizFSubD)
  | (208, .MP_F2) => (pure PB_FAddSubS)
  | (208, .MP_66) => (pure PB_FAddSubD)
  | _ => (raise_UD ())

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_2byte_sse_fp (op : Nat) (pfx : Prefixes) : SailM Unit := do
  match op with
  | 16 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      match mp with
      | .MP_NONE =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (decode_xmm_src_u src))))
      | .MP_66 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (← (decode_xmm_src_u src))))
      | .MP_F3 =>
        (do
          match src with
          | .XRM_reg xi =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 31 0
                (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xi) 31 0)))
          | .XRM_mem m =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                (zero_extend (m := 128) (← (read_memref_val (os := 32) m))))))
      | .MP_F2 =>
        (do
          match src with
          | .XRM_reg xi =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 63 0
                (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xi) 63 0)))
          | .XRM_mem m =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                (zero_extend (m := 128) (← (read_memref_val (os := 64) m)))))))
  | 17 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let dest ← do (modrm_xrm modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          match dest with
          | .XRM_reg xi =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xi
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xi) 127 0
                (← (read_simd (vl := 128) xreg))))
          | .XRM_mem m => (write_mem_ref (n := 128) m (← (read_simd (vl := 128) xreg))))
      | .MP_66 =>
        (do
          match dest with
          | .XRM_reg xi =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xi
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xi) 127 0
                (← (read_simd (vl := 128) xreg))))
          | .XRM_mem m => (write_mem_ref (n := 128) m (← (read_simd (vl := 128) xreg))))
      | .MP_F3 =>
        (do
          match dest with
          | .XRM_reg xi =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xi
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xi) 31 0
                (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xreg) 31 0)))
          | .XRM_mem m =>
            (write_memref_val (os := ((31 -i 0) +i 1)) m
              (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xreg) 31 0)))
      | .MP_F2 =>
        (do
          match dest with
          | .XRM_reg xi =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xi
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xi) 63 0
                (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xreg) 63 0)))
          | .XRM_mem m =>
            (write_memref_val (os := ((63 -i 0) +i 1)) m
              (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) xreg) 63 0))))
  | 18 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          match src with
          | .XRM_reg xi =>
            (do
              let src ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                  ((Sail.BitVec.extractLsb (← (read_simd (vl := 128) xreg)) 127 64) +++ (Sail.BitVec.extractLsb
                      src 127 64)))))
          | .XRM_mem m =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 63 0
                (← (read_memref_val (os := 64) m)))))
      | .MP_66 =>
        (do
          match src with
          | .XRM_reg _ => (raise_UD ())
          | .XRM_mem m =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 63 0
                (← (read_memref_val (os := 64) m)))))
      | .MP_F3 =>
        (do
          let d ← (( do (decode_xmm_src src) ) : SailM xmmword )
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
              ((Sail.BitVec.extractLsb d 95 64) +++ ((Sail.BitVec.extractLsb d 95 64) +++ ((Sail.BitVec.extractLsb
                      d 31 0) +++ (Sail.BitVec.extractLsb d 31 0)))))))
      | .MP_F2 =>
        (do
          let lo ← (( do (decode_scalar_src (eb := 64) src) ) : SailM qword )
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 (lo +++ lo)))))
  | 19 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let dest ← do (modrm_rm modrm pfx)
      (write_mem_rm (n := 64) dest (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xreg)) 63 0)))
  | 20 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
      match mp with
      | .MP_NONE =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_unpack 32 0 (← (read_simd (vl := 128) xreg)) src_xmm)))
      | .MP_66 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_unpack 64 0 (← (read_simd (vl := 128) xreg)) src_xmm)))
      | _ => (raise_UD ()))
  | 21 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
      match mp with
      | .MP_NONE =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_unpack 32 64 (← (read_simd (vl := 128) xreg)) src_xmm)))
      | .MP_66 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
            (packed_unpack 64 64 (← (read_simd (vl := 128) xreg)) src_xmm)))
      | _ => (raise_UD ()))
  | 22 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_xrm modrm pfx)
      match mp with
      | .MP_NONE =>
        (do
          match src with
          | .XRM_reg xi =>
            (do
              let src ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                  ((Sail.BitVec.extractLsb src 63 0) +++ (Sail.BitVec.extractLsb
                      (← (read_simd (vl := 128) xreg)) 63 0)))))
          | .XRM_mem m =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 64
                (← (read_memref_val (os := 64) m)))))
      | .MP_66 =>
        (do
          match src with
          | .XRM_reg _ => (raise_UD ())
          | .XRM_mem m =>
            writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 64
                (← (read_memref_val (os := 64) m)))))
      | .MP_F3 =>
        (do
          let d ← (( do (decode_xmm_src src) ) : SailM xmmword )
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
              ((Sail.BitVec.extractLsb d 127 96) +++ ((Sail.BitVec.extractLsb d 127 96) +++ ((Sail.BitVec.extractLsb
                      d 63 32) +++ (Sail.BitVec.extractLsb d 63 32)))))))
      | _ => (raise_UD ()))
  | 23 =>
    (do
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let dest ← do (modrm_rm modrm pfx)
      (write_mem_rm (n := 64) dest
        (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xreg)) 127 64)))
  | 40 =>
    (do
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
          (← (decode_xmm_src_aligned (← (modrm_xrm modrm pfx)))))))
  | 41 =>
    (do
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let dest ← do (modrm_xrm modrm pfx)
      match dest with
      | .XRM_reg xi =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xi
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xi) 127 0
            (← (read_simd (vl := 128) xreg))))
      | .XRM_mem m =>
        (do
          (check_memref_alignment m 16)
          (write_mem_ref (n := 128) m (← (read_simd (vl := 128) xreg)))))
  | 42 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let xreg := (modrm_xreg modrm pfx)
      let src ← do (modrm_rm modrm pfx)
      let rex_w := pfx.rex_w
      let _ ← do (__take_fp_flags ())
      match mp with
      | .MP_F3 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 31 0
            (← (sse_fp_result
                (← do
                  if (rex_w : Bool)
                  then (__int64_to_f32 (← (read_rm_val (os := 64) src)))
                  else (__int32_to_f32 (← (read_rm_val (os := 32) src))))))))
      | .MP_F2 =>
        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 63 0
            (← (sse_fp_result
                (← do
                  if (rex_w : Bool)
                  then (__int64_to_f64 (← (read_rm_val (os := 64) src)))
                  else (__int32_to_f64 (← (read_rm_val (os := 32) src))))))))
      | .MP_NONE =>
        (do
          let mm_src ← (( do
            match src with
            | .RM_reg _ =>
              (do
                (mmx_touch ())
                (pure (Sail.BitVec.extractLsb
                    (GetElem?.getElem! (← readReg x87_ST)
                      (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))) 63 0)))
            | .RM_mem m => (read_memref_val (os := 64) m) ) : SailM qword )
          let lo ← do (__int32_to_f32 (Sail.BitVec.extractLsb mm_src 31 0))
          let hi ← do (__int32_to_f32 (Sail.BitVec.extractLsb mm_src 63 32))
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 63 0
              (← (sse_fp_result (hi +++ lo))))))
      | .MP_66 =>
        (do
          let mm_src ← (( do
            match src with
            | .RM_reg _ =>
              (do
                (mmx_touch ())
                (pure (Sail.BitVec.extractLsb
                    (GetElem?.getElem! (← readReg x87_ST)
                      (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))) 63 0)))
            | .RM_mem m => (read_memref_val (os := 64) m) ) : SailM qword )
          let lo ← (( do (__int32_to_f64 (Sail.BitVec.extractLsb mm_src 31 0)) ) : SailM qword )
          let hi ← (( do (__int32_to_f64 (Sail.BitVec.extractLsb mm_src 63 32)) ) : SailM qword )
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
              (← (sse_fp_result (hi +++ lo)))))))
  | 44 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let src ← do (modrm_xrm modrm pfx)
      let _ ← do (__take_fp_flags ())
      match mp with
      | .MP_F3 =>
        (do
          let reg := (modrm_reg modrm pfx)
          let os ← do (opsize pfx)
          let src_val ← (( do (decode_scalar_src (eb := 32) src) ) : SailM dword )
          match os with
          | 64 =>
            (write_gpr_ref (os := 64) reg (← (sse_fp_result (← (__f32_to_int64_trunc src_val)))))
          | _ =>
            (write_gpr_ref (os := 32) reg (← (sse_fp_result (← (__f32_to_int32_trunc src_val))))))
      | .MP_F2 =>
        (do
          let reg := (modrm_reg modrm pfx)
          let os ← do (opsize pfx)
          let src_val ← (( do (decode_scalar_src (eb := 64) src) ) : SailM qword )
          match os with
          | 64 =>
            (write_gpr_ref (os := 64) reg (← (sse_fp_result (← (__f64_to_int64_trunc src_val)))))
          | _ =>
            (write_gpr_ref (os := 32) reg (← (sse_fp_result (← (__f64_to_int32_trunc src_val))))))
      | .MP_NONE =>
        (do
          let src_val ← (( do (decode_scalar_src (eb := 64) src) ) : SailM qword )
          (mmx_touch ())
          let mm_dst : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
          writeReg x87_ST (vectorUpdate (← readReg x87_ST) mm_dst
            (← (sse_fp_result
                ((ones (n := 16)) +++ ((← (__f32_to_int32_trunc
                        (Sail.BitVec.extractLsb src_val 63 32))) +++ (← (__f32_to_int32_trunc
                        (Sail.BitVec.extractLsb src_val 31 0)))))))))
      | .MP_66 =>
        (do
          let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
          (mmx_touch ())
          let mm_dst : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
          writeReg x87_ST (vectorUpdate (← readReg x87_ST) mm_dst
            (← (sse_fp_result
                ((ones (n := 16)) +++ ((← (__f64_to_int32_trunc
                        (Sail.BitVec.extractLsb src_xmm 127 64))) +++ (← (__f64_to_int32_trunc
                        (Sail.BitVec.extractLsb src_xmm 63 0))))))))))
  | 45 =>
    (do
      let mp := (get_mandatory_prefix pfx)
      let modrm ← do (fetch 1)
      let src ← do (modrm_xrm modrm pfx)
      let _ ← do (__take_fp_flags ())
      match mp with
      | .MP_F3 =>
        (do
          let reg := (modrm_reg modrm pfx)
          let os ← do (opsize pfx)
          let src_val ← (( do (decode_scalar_src (eb := 32) src) ) : SailM dword )
          match os with
          | 64 =>
            (write_gpr_ref (os := 64) reg (← (sse_fp_result (← (__f32_to_int64 src_val)))))
          | _ => (write_gpr_ref (os := 32) reg (← (sse_fp_result (← (__f32_to_int32 src_val))))))
      | .MP_F2 =>
        (do
          let reg := (modrm_reg modrm pfx)
          let os ← do (opsize pfx)
          let src_val ← (( do (decode_scalar_src (eb := 64) src) ) : SailM qword )
          match os with
          | 64 =>
            (write_gpr_ref (os := 64) reg (← (sse_fp_result (← (__f64_to_int64 src_val)))))
          | _ => (write_gpr_ref (os := 32) reg (← (sse_fp_result (← (__f64_to_int32 src_val))))))
      | .MP_NONE =>
        (do
          let src_val ← (( do (decode_scalar_src (eb := 64) src) ) : SailM qword )
          (mmx_touch ())
          let mm_dst : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
          writeReg x87_ST (vectorUpdate (← readReg x87_ST) mm_dst
            (← (sse_fp_result
                ((ones (n := 16)) +++ ((← (__f32_to_int32 (Sail.BitVec.extractLsb src_val 63 32))) +++ (← (__f32_to_int32
                        (Sail.BitVec.extractLsb src_val 31 0)))))))))
      | .MP_66 =>
        (do
          let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
          (mmx_touch ())
          let mm_dst : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
          writeReg x87_ST (vectorUpdate (← readReg x87_ST) mm_dst
            (← (sse_fp_result
                ((ones (n := 16)) +++ ((← (__f64_to_int32 (Sail.BitVec.extractLsb src_xmm 127 64))) +++ (← (__f64_to_int32
                        (Sail.BitVec.extractLsb src_xmm 63 0))))))))))
  | op =>
    (do
      if (((op == 46) || (op == 47)) : Bool)
      then
        (do
          let mp := (get_mandatory_prefix pfx)
          let modrm ← do (fetch 1)
          let xreg := (modrm_xreg modrm pfx)
          let src ← do (modrm_xrm modrm pfx)
          let eb : Int :=
            if ((mp == MP_NONE) : Bool)
            then 32
            else 64
          (simd_comi eb xreg src (op == 47) false))
      else
        (do
          match op with
          | 80 =>
            (do
              let mp := (get_mandatory_prefix pfx)
              let modrm ← do (fetch 1)
              let reg := (modrm_reg modrm pfx)
              let xi ← do (xrm_reg (← (modrm_xrm modrm pfx)))
              let src_xmm ← (( do (read_simd (vl := 128) xi) ) : SailM xmmword )
              match mp with
              | .MP_NONE =>
                (do
                  let mask : (BitVec 4) :=
                    ((BitVec.access src_xmm 127) +++ ((BitVec.access src_xmm 95) +++ ((BitVec.access
                            src_xmm 63) +++ (BitVec.access src_xmm 31))))
                  (write_gpr_ref (os := 32) reg (zero_extend (m := 32) mask)))
              | .MP_66 =>
                (do
                  let mask : (BitVec 2) :=
                    ((BitVec.access src_xmm 127) +++ (BitVec.access src_xmm 63))
                  (write_gpr_ref (os := 32) reg (zero_extend (m := 32) mask)))
              | _ => (raise_UD ()))
          | op =>
            (do
              if (((81 ≤b op) && (op ≤b 95)) : Bool)
              then
                (do
                  let mp := (get_mandatory_prefix pfx)
                  let modrm ← do (fetch 1)
                  let xreg := (modrm_xreg modrm pfx)
                  let src ← do (modrm_xrm modrm pfx)
                  let arith_op : Nat := (op -i 80)
                  let src_xmm ← (( do
                    if (((arith_op == 10) && (mp == MP_NONE)) : Bool)
                    then do
                      (pure (zero_extend (m := 128) (← (decode_xmm_partial_src (n := 64) src))))
                    else
                      (do
                        if (((arith_op == 11) && (mp == MP_F3)) : Bool)
                        then (decode_xmm_src src)
                        else (decode_sse_fp_src src mp)) ) : SailM xmmword )
                  match arith_op with
                  | 1 => (sse_exec_fp_unop PU_FSqrt xreg src_xmm mp)
                  | 4 =>
                    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                        ((← (read_simd (vl := 128) xreg)) &&& src_xmm)))
                  | 5 =>
                    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                        ((Complement.complement (← (read_simd (vl := 128) xreg))) &&& src_xmm)))
                  | 6 =>
                    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                        ((← (read_simd (vl := 128) xreg)) ||| src_xmm)))
                  | 7 =>
                    writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                      (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                        ((← (read_simd (vl := 128) xreg)) ^^^ src_xmm)))
                  | 8 => (sse_exec_fp_binop PB_FAdd xreg src_xmm mp)
                  | 9 => (sse_exec_fp_binop PB_FMul xreg src_xmm mp)
                  | 10 =>
                    (do
                      let _ ← do (__take_fp_flags ())
                      match mp with
                      | .MP_NONE =>
                        (do
                          let r ← (( do
                            (pure ((← (__f32_to_f64 (Sail.BitVec.extractLsb src_xmm 63 32))) +++ (← (__f32_to_f64
                                    (Sail.BitVec.extractLsb src_xmm 31 0))))) ) : SailM xmmword )
                          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg)
                              127 0 (← (sse_fp_result r)))))
                      | .MP_66 =>
                        (do
                          let r ← (( do
                            (pure ((zeros (n := 64)) +++ ((← (__f64_to_f32
                                      (Sail.BitVec.extractLsb src_xmm 127 64))) +++ (← (__f64_to_f32
                                      (Sail.BitVec.extractLsb src_xmm 63 0)))))) ) : SailM xmmword )
                          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg)
                              127 0 (← (sse_fp_result r)))))
                      | .MP_F3 =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 63
                            0
                            (← (sse_fp_result
                                (← (__f32_to_f64 (Sail.BitVec.extractLsb src_xmm 31 0)))))))
                      | .MP_F2 =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 31
                            0
                            (← (sse_fp_result
                                (← (__f64_to_f32 (Sail.BitVec.extractLsb src_xmm 63 0))))))))
                  | 11 =>
                    (do
                      let _ ← do (__take_fp_flags ())
                      match mp with
                      | .MP_NONE =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (← (sse_fp_result (← (packed_unop PU_CvtDQ2PS 32 src_xmm))))))
                      | .MP_66 =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (← (sse_fp_result (← (packed_unop PU_CvtPS2DQ 32 src_xmm))))))
                      | .MP_F3 =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (← (sse_fp_result (← (packed_unop PU_CvtTPS2DQ 32 src_xmm))))))
                      | _ => (raise_UD ()))
                  | 12 => (sse_exec_fp_binop PB_FSub xreg src_xmm mp)
                  | 13 => (sse_exec_fp_binop PB_FMin xreg src_xmm mp)
                  | 14 => (sse_exec_fp_binop PB_FDiv xreg src_xmm mp)
                  | 15 => (sse_exec_fp_binop PB_FMax xreg src_xmm mp)
                  | 2 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (← (packed_unop PU_FRsqrt 32 src_xmm))))
                      | .MP_F3 =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 31
                            0 (← (fp_rsqrt (Sail.BitVec.extractLsb src_xmm 31 0)))))
                      | _ => (raise_UD ()))
                  | 3 =>
                    (do
                      match mp with
                      | .MP_NONE =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127
                            0 (← (packed_unop PU_FRcp 32 src_xmm))))
                      | .MP_F3 =>
                        writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                          (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 31
                            0 (← (fp_rcp (Sail.BitVec.extractLsb src_xmm 31 0)))))
                      | _ => (raise_UD ()))
                  | _ => (raise_UD ()))
              else
                (do
                  match op with
                  | 198 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      let modrm ← do (fetch 1)
                      let xreg := (modrm_xreg modrm pfx)
                      let src ← do (modrm_xrm modrm pfx)
                      let imm ← do (fetch 1)
                      let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
                      match mp with
                      | .MP_NONE =>
                        (do
                          let d ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
                          let d0 : dword := (velem_bits 32 d (Sail.BitVec.extractLsb imm 1 0))
                          let d1 : dword := (velem_bits 32 d (Sail.BitVec.extractLsb imm 3 2))
                          let d2 : dword := (velem_bits 32 src_xmm (Sail.BitVec.extractLsb imm 5 4))
                          let d3 : dword := (velem_bits 32 src_xmm (Sail.BitVec.extractLsb imm 7 6))
                          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg)
                              127 0 (d3 +++ (d2 +++ (d1 +++ d0))))))
                      | .MP_66 =>
                        (do
                          let d ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
                          let low : qword :=
                            (blend (Sail.BitVec.extractLsb d 63 0) (Sail.BitVec.extractLsb d 127 64)
                              (BitVec.access imm 0))
                          let high : qword :=
                            (blend (Sail.BitVec.extractLsb src_xmm 63 0)
                              (Sail.BitVec.extractLsb src_xmm 127 64) (BitVec.access imm 1))
                          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg)
                              127 0 (high +++ low))))
                      | _ => (raise_UD ()))
                  | 214 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      match mp with
                      | .MP_66 =>
                        (do
                          let modrm ← do (fetch 1)
                          let xreg := (modrm_xreg modrm pfx)
                          let dest ← do (modrm_xrm modrm pfx)
                          let data ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
                          match dest with
                          | .XRM_reg xi =>
                            writeReg ZMM (vectorUpdate (← readReg ZMM) xi
                              (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xi)
                                127 0 (zero_extend (m := 128) (Sail.BitVec.extractLsb data 63 0))))
                          | .XRM_mem m =>
                            (write_memref_val (os := ((63 -i 0) +i 1)) m
                              (Sail.BitVec.extractLsb data 63 0)))
                      | .MP_F2 =>
                        (do
                          let modrm ← do (fetch 1)
                          let xi ← do (xrm_reg (← (modrm_xrm modrm pfx)))
                          let mm_dst : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
                          (mmx_touch ())
                          writeReg x87_ST (vectorUpdate (← readReg x87_ST) mm_dst
                            ((ones (n := 16)) +++ (Sail.BitVec.extractLsb
                                (← (read_simd (vl := 128) xi)) 63 0))))
                      | .MP_F3 =>
                        (do
                          let modrm ← do (fetch 1)
                          let _ ← do (modrm_rm modrm pfx)
                          let dst_xmm := (modrm_xreg modrm pfx)
                          let mm_src : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
                          (mmx_touch ())
                          writeReg ZMM (vectorUpdate (← readReg ZMM) dst_xmm
                            (Sail.BitVec.updateSubrange
                              (GetElem?.getElem! (← readReg ZMM) dst_xmm) 127 0
                              (zero_extend (m := 128)
                                (Sail.BitVec.extractLsb
                                  (GetElem?.getElem! (← readReg x87_ST) mm_src) 63 0)))))
                      | _ => (raise_UD ()))
                  | 230 =>
                    (do
                      let mp := (get_mandatory_prefix pfx)
                      let modrm ← do (fetch 1)
                      let xreg := (modrm_xreg modrm pfx)
                      let src ← do (modrm_xrm modrm pfx)
                      let _ ← do (__take_fp_flags ())
                      match mp with
                      | .MP_F3 =>
                        (do
                          let lo64 ← (( do (decode_xmm_partial_src (n := 64) src) ) : SailM qword
                            )
                          let r ← (( do
                            (pure ((← (__int32_to_f64 (Sail.BitVec.extractLsb lo64 63 32))) +++ (← (__int32_to_f64
                                    (Sail.BitVec.extractLsb lo64 31 0))))) ) : SailM xmmword )
                          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg)
                              127 0 (← (sse_fp_result r)))))
                      | .MP_F2 =>
                        (do
                          let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
                          let r ← (( do
                            (pure ((zeros (n := 64)) +++ ((← (__f64_to_int32
                                      (Sail.BitVec.extractLsb src_xmm 127 64))) +++ (← (__f64_to_int32
                                      (Sail.BitVec.extractLsb src_xmm 63 0)))))) ) : SailM xmmword )
                          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg)
                              127 0 (← (sse_fp_result r)))))
                      | .MP_66 =>
                        (do
                          let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
                          let lo ← (( do
                            (__f64_to_int32_trunc (Sail.BitVec.extractLsb src_xmm 63 0)) ) : SailM
                            dword )
                          let hi ← (( do
                            (__f64_to_int32_trunc (Sail.BitVec.extractLsb src_xmm 127 64)) ) : SailM
                            dword )
                          let r : xmmword := ((zeros (n := 64)) +++ (hi +++ lo))
                          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg)
                              127 0 (← (sse_fp_result r)))))
                      | _ => (raise_UD ()))
                  | 43 =>
                    (do
                      let modrm ← do (fetch 1)
                      let xreg := (modrm_xreg modrm pfx)
                      let dest ← do (modrm_rm modrm pfx)
                      match (get_mandatory_prefix pfx) with
                      | .MP_F3 =>
                        (write_mem_rm (n := ((31 -i 0) +i 1)) dest
                          (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xreg)) 31 0))
                      | .MP_F2 =>
                        (write_mem_rm (n := ((63 -i 0) +i 1)) dest
                          (Sail.BitVec.extractLsb (← (read_simd (vl := 128) xreg)) 63 0))
                      | _ =>
                        (do
                          (check_rm_alignment dest 16)
                          (write_mem_rm (n := 128) dest (← (read_simd (vl := 128) xreg)))))
                  | op =>
                    (do
                      if (((op == 124) || ((op == 125) || (op == 208))) : Bool)
                      then
                        (do
                          let binop ← do (sse3_fp_op op (get_mandatory_prefix pfx))
                          let modrm ← do (fetch 1)
                          let xreg := (modrm_xreg modrm pfx)
                          let src ← (( do (decode_xmm_src (← (modrm_xrm modrm pfx))) ) : SailM
                            xmmword )
                          let _ ← do (__take_fp_flags ())
                          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg)
                              127 0
                              (← (sse_fp_result
                                  (← (packed_binop binop 128 (← (read_simd (vl := 128) xreg))
                                      src)))))))
                      else
                        (do
                          match op with
                          | 194 =>
                            (do
                              let mp := (get_mandatory_prefix pfx)
                              let modrm ← do (fetch 1)
                              let xreg := (modrm_xreg modrm pfx)
                              let src ← do (modrm_xrm modrm pfx)
                              let imm ← do (fetch 1)
                              let src_xmm ← (( do (decode_sse_fp_src src mp) ) : SailM xmmword )
                              let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
                              let pred : (BitVec 5) :=
                                (zero_extend (m := 5) (Sail.BitVec.extractLsb imm 2 0))
                              let _ ← do (__take_fp_flags ())
                              match mp with
                              | .MP_NONE =>
                                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                                  (Sail.BitVec.updateSubrange
                                    (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                                    (← (sse_fp_result (← (packed_cmp_pred 32 a src_xmm pred))))))
                              | .MP_66 =>
                                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                                  (Sail.BitVec.updateSubrange
                                    (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                                    (← (sse_fp_result (← (packed_cmp_pred 64 a src_xmm pred))))))
                              | .MP_F3 =>
                                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                                  (Sail.BitVec.updateSubrange
                                    (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                                    (← (sse_fp_result
                                        ((Sail.BitVec.extractLsb a 127 32) +++ (← (cmp_pred
                                              (Sail.BitVec.extractLsb a 31 0)
                                              (Sail.BitVec.extractLsb src_xmm 31 0) pred)))))))
                              | .MP_F2 =>
                                writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
                                  (Sail.BitVec.updateSubrange
                                    (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
                                    (← (sse_fp_result
                                        ((Sail.BitVec.extractLsb a 127 64) +++ (← (cmp_pred
                                              (Sail.BitVec.extractLsb a 63 0)
                                              (Sail.BitVec.extractLsb src_xmm 63 0) pred))))))))
                          | _ => (raise_UD ())))))))

/-- Type quantifiers: dst : Nat, 0 ≤ dst ∧ dst ≤ 31 -/
def exec_insertps (dst : Nat) (src : (BitVec 128)) (imm8 : (BitVec 8)) : SailM Unit := do
  let a ← (( do (read_simd (vl := 128) dst) ) : SailM xmmword )
  let b : xmmword := src
  let src_sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm8 7 6))
  let src_float : dword := (Sail.BitVec.extractLsb b ((src_sel *i 32) +i 31) (src_sel *i 32))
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
    ((src_float &&& m0) ||| ((Sail.BitVec.extractLsb a 31 0) &&& (Complement.complement m0)))
  let t1 : dword :=
    ((src_float &&& m1) ||| ((Sail.BitVec.extractLsb a 63 32) &&& (Complement.complement m1)))
  let t2 : dword :=
    ((src_float &&& m2) ||| ((Sail.BitVec.extractLsb a 95 64) &&& (Complement.complement m2)))
  let t3 : dword :=
    ((src_float &&& m3) ||| ((Sail.BitVec.extractLsb a 127 96) &&& (Complement.complement m3)))
  writeReg ZMM (vectorUpdate (← readReg ZMM) dst
    (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) dst) 127 0
      ((t3 &&& (sign_extend (m := 32) (Complement.complement (BitVec.access imm8 3)))) +++ ((t2 &&& (sign_extend
              (m := 32) (Complement.complement (BitVec.access imm8 2)))) +++ ((t1 &&& (sign_extend
                (m := 32) (Complement.complement (BitVec.access imm8 1)))) +++ (t0 &&& (sign_extend
                (m := 32) (Complement.complement (BitVec.access imm8 0)))))))))

def dispatch_3byte_38_sse_fp (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  let mp := (get_mandatory_prefix pfx)
  if ((bne mp MP_66) : Bool)
  then (raise_UD ())
  else (pure ())
  let modrm ← do (fetch 1)
  let xreg := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let src_xmm ← (( do (decode_xmm_src src) ) : SailM xmmword )
  match op with
  | 20 =>
    (do
      let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
      let m ← (( do (read_simd (vl := 128) 0) ) : SailM xmmword )
      let r : xmmword := (zeros (n := 128))
      let r ← (( do
        let loop_i_lower := 0
        let loop_i_upper := 3
        let mut loop_vars := r
        for i in [loop_i_lower:loop_i_upper:1]i do
          let r := loop_vars
          loop_vars :=
            let lo := (i *i 32)
            (Sail.BitVec.updateSubrange r (lo +i 31) lo
              (blend (velem_nat 32 a i) (velem_nat 32 src_xmm i) (BitVec.access m (lo +i 31))))
        (pure loop_vars) ) : SailM (BitVec 128) )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 r)))
  | 21 =>
    (do
      let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
      let m ← (( do (read_simd (vl := 128) 0) ) : SailM xmmword )
      let r : xmmword := (zeros (n := 128))
      let r ← (( do
        let loop_i_lower := 0
        let loop_i_upper := 1
        let mut loop_vars_1 := r
        for i in [loop_i_lower:loop_i_upper:1]i do
          let r := loop_vars_1
          loop_vars_1 :=
            let lo := (i *i 64)
            (Sail.BitVec.updateSubrange r (lo +i 63) lo
              (blend (velem_nat 64 a i) (velem_nat 64 src_xmm i) (BitVec.access m (lo +i 63))))
        (pure loop_vars_1) ) : SailM (BitVec 128) )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 r)))
  | _ => (raise_UD ())

/-- Type quantifiers: k_n : Nat, List.elem k_n [32, 64] -/
def dot_product_term (a : (BitVec k_n)) (b : (BitVec k_n)) (enabled : (BitVec 1)) : SailM (BitVec k_n) := do
  let mask : (BitVec k_n) := (sign_extend (m := (Sail.BitVec.length b)) enabled)
  (fp_mul (a &&& mask) (b &&& mask))

/-- Type quantifiers: k_vl : Nat, List.elem k_vl [128, 256] -/
def dpps (a : (BitVec k_vl)) (b : (BitVec k_vl)) (imm : (BitVec 8)) : SailM (BitVec k_vl) := do
  let products : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length b)))
  let products ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length products) 32) -i 1)
    let mut loop_vars := products
    for i in [loop_i_lower:loop_i_upper:1]i do
      let products := loop_vars
      loop_vars ← do
        let lo := (32 *i i)
        (pure (Sail.BitVec.updateSubrange products (lo +i 31) lo
            (← (dot_product_term (velem_nat 32 a i) (velem_nat 32 b i)
                (BitVec.access imm (4 +i (Int.tmod i 4)))))))
    (pure loop_vars) ) : SailM (BitVec k_vl) )
  (report_simd_exceptions (← (__take_fp_flags ())))
  let pairs : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length products)))
  let pairs ← (( do
    let loop_i_lower := 0
    let loop_i_upper := ((Int.tdiv (Sail.BitVec.length products) 64) -i 1)
    let mut loop_vars_1 := pairs
    for i in [loop_i_lower:loop_i_upper:1]i do
      let pairs := loop_vars_1
      loop_vars_1 ← do
        let lo := (64 *i i)
        let x := (velem_nat 32 products (2 *i i))
        let y := (velem_nat 32 products ((2 *i i) +i 1))
        let sum ← do (fp_add x y)
        let rev ← do
          if (((← readReg vendor) == Vendor_Intel) : Bool)
          then (fp_add y x)
          else (pure sum)
        (pure (Sail.BitVec.updateSubrange pairs (lo +i 63) lo (sum +++ rev)))
    (pure loop_vars_1) ) : SailM (BitVec k_vl) )
  (report_simd_exceptions (← (__take_fp_flags ())))
  let m0 : dword := (sign_extend (m := 32) (BitVec.access imm 0))
  let m1 : dword := (sign_extend (m := 32) (BitVec.access imm 1))
  let m2 : dword := (sign_extend (m := 32) (BitVec.access imm 2))
  let m3 : dword := (sign_extend (m := 32) (BitVec.access imm 3))
  let mask : xmmword := (m3 +++ (m2 +++ (m1 +++ m0)))
  let result : (BitVec k_vl) := (zeros (n := (Sail.BitVec.length products)))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv (Sail.BitVec.length result) 128) -i 1)
  let mut loop_vars_2 := result
  for i in [loop_i_lower:loop_i_upper:1]i do
    let result := loop_vars_2
    loop_vars_2 ← do
      let lo := (128 *i i)
      let p := (velem_nat 128 pairs i)
      let sum ← do (fp_add (Sail.BitVec.extractLsb p 63 32) (Sail.BitVec.extractLsb p 127 96))
      let lane ← (( do
        if (((← readReg vendor) == Vendor_Intel) : Bool)
        then do
          (pure ((← (fp_add (Sail.BitVec.extractLsb p 127 96) (Sail.BitVec.extractLsb p 63 32))) +++ ((← (fp_add
                    (Sail.BitVec.extractLsb p 95 64) (Sail.BitVec.extractLsb p 31 0))) +++ (sum +++ (← (fp_add
                      (Sail.BitVec.extractLsb p 31 0) (Sail.BitVec.extractLsb p 95 64)))))))
        else (pure (sum +++ (sum +++ (sum +++ sum)))) ) : SailM xmmword )
      (pure (Sail.BitVec.updateSubrange result (lo +i 127) lo (lane &&& mask)))
  (pure loop_vars_2)

def dppd (a : (BitVec 128)) (b : (BitVec 128)) (imm : (BitVec 8)) : SailM (BitVec 128) := do
  let x ← (( do
    (dot_product_term (Sail.BitVec.extractLsb a 63 0) (Sail.BitVec.extractLsb b 63 0)
      (BitVec.access imm 4)) ) : SailM qword )
  let y ← (( do
    (dot_product_term (Sail.BitVec.extractLsb a 127 64) (Sail.BitVec.extractLsb b 127 64)
      (BitVec.access imm 5)) ) : SailM qword )
  (report_simd_exceptions (← (__take_fp_flags ())))
  let sum ← do (fp_add x y)
  let high ← do
    if (((← readReg vendor) == Vendor_Intel) : Bool)
    then (fp_add y x)
    else (pure sum)
  (pure ((high &&& (sign_extend (m := 64) (BitVec.access imm 1))) +++ (sum &&& (sign_extend
          (m := 64) (BitVec.access imm 0)))))

def dispatch_3byte_3a_sse_fp (opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let op : Nat := (BitVec.toNatInt opcode)
  let mp := (get_mandatory_prefix pfx)
  if ((bne mp MP_66) : Bool)
  then (raise_UD ())
  else (pure ())
  let modrm ← do (fetch 1)
  let xreg := (modrm_xreg modrm pfx)
  let src ← do (modrm_xrm modrm pfx)
  let imm ← do (fetch 1)
  match op with
  | 8 =>
    (do
      let _ ← do (__take_fp_flags ())
      let src_xmm ← do (decode_xmm_src src)
      let r : xmmword := (zeros (n := 128))
      let r ← (( do
        let loop_i_lower := 0
        let loop_i_upper := 3
        let mut loop_vars := r
        for i in [loop_i_lower:loop_i_upper:1]i do
          let r := loop_vars
          loop_vars ← do
            let lo := (i *i 32)
            (pure (Sail.BitVec.updateSubrange r (lo +i 31) lo
                (← (fp_round (velem_nat 32 src_xmm i) imm))))
        (pure loop_vars) ) : SailM (BitVec 128) )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
          (← (sse_fp_result r)))))
  | 9 =>
    (do
      let _ ← do (__take_fp_flags ())
      let src_xmm ← do (decode_xmm_src src)
      let r : xmmword := (zeros (n := 128))
      let r ← (( do
        let loop_i_lower := 0
        let loop_i_upper := 1
        let mut loop_vars_1 := r
        for i in [loop_i_lower:loop_i_upper:1]i do
          let r := loop_vars_1
          loop_vars_1 ← do
            let lo := (i *i 64)
            (pure (Sail.BitVec.updateSubrange r (lo +i 63) lo
                (← (fp_round (velem_nat 64 src_xmm i) imm))))
        (pure loop_vars_1) ) : SailM (BitVec 128) )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
          (← (sse_fp_result r)))))
  | 10 =>
    (do
      let _ ← do (__take_fp_flags ())
      let src32 ← (( do (decode_scalar_src (eb := 32) src) ) : SailM dword )
      let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
      let lo ← (( do (fp_round src32 imm) ) : SailM dword )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
          (← (sse_fp_result ((Sail.BitVec.extractLsb a 127 32) +++ lo))))))
  | 11 =>
    (do
      let _ ← do (__take_fp_flags ())
      let src64 ← (( do (decode_scalar_src (eb := 64) src) ) : SailM qword )
      let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
      let lo ← (( do (fp_round src64 imm) ) : SailM qword )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
          (← (sse_fp_result ((Sail.BitVec.extractLsb a 127 64) +++ lo))))))
  | 12 =>
    (do
      let src_xmm ← do (decode_xmm_src src)
      let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
      let r : xmmword := (zeros (n := 128))
      let r ← (( do
        let loop_i_lower := 0
        let loop_i_upper := 3
        let mut loop_vars_2 := r
        for i in [loop_i_lower:loop_i_upper:1]i do
          let r := loop_vars_2
          loop_vars_2 :=
            let lo := (i *i 32)
            (Sail.BitVec.updateSubrange r (lo +i 31) lo
              (blend (velem_nat 32 a i) (velem_nat 32 src_xmm i) (BitVec.access imm i)))
        (pure loop_vars_2) ) : SailM (BitVec 128) )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 r)))
  | 13 =>
    (do
      let src_xmm ← do (decode_xmm_src src)
      let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
      let r : xmmword := (zeros (n := 128))
      let r ← (( do
        let loop_i_lower := 0
        let loop_i_upper := 1
        let mut loop_vars_3 := r
        for i in [loop_i_lower:loop_i_upper:1]i do
          let r := loop_vars_3
          loop_vars_3 :=
            let lo := (i *i 64)
            (Sail.BitVec.updateSubrange r (lo +i 63) lo
              (blend (velem_nat 64 a i) (velem_nat 64 src_xmm i) (BitVec.access imm i)))
        (pure loop_vars_3) ) : SailM (BitVec 128) )
      writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0 r)))
  | 21 =>
    (do
      let sel : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb imm 2 0))
      let w ← (( do (pure (velem_nat 16 (GetElem?.getElem! (← readReg ZMM) xreg) sel)) ) : SailM
        word )
      match src with
      | .XRM_reg _ => (write_gpr (os := 32) (modrm_rm_reg modrm pfx) (zero_extend (m := 32) w))
      | .XRM_mem m => (write_memref_val (os := 16) m w))
  | 23 =>
    (do
      let data ← do
        (pure (velem_bits 32 (GetElem?.getElem! (← readReg ZMM) xreg)
            (Sail.BitVec.extractLsb imm 1 0)))
      match src with
      | .XRM_reg _ => (write_gpr (os := 32) (modrm_rm_reg modrm pfx) data)
      | .XRM_mem m => (write_memref_val (os := 32) m data))
  | 33 =>
    (do
      match src with
      | .XRM_reg xi => (exec_insertps xreg (← (read_simd (vl := 128) xi)) imm)
      | .XRM_mem m =>
        (do
          let src_val ← (( do (pure (zero_extend (m := 128) (← (read_memref_val (os := 32) m))))
            ) : SailM xmmword )
          (exec_insertps xreg src_val (imm &&& 0x3F#8))))
  | op =>
    (do
      if (((op == 64) || (op == 65)) : Bool)
      then
        (do
          let a ← (( do (read_simd (vl := 128) xreg) ) : SailM xmmword )
          let b ← (( do (decode_xmm_src src) ) : SailM xmmword )
          let _ ← do (__take_fp_flags ())
          writeReg ZMM (vectorUpdate (← readReg ZMM) xreg
            (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) xreg) 127 0
              (← (sse_fp_result
                  (← do
                    if ((op == 64) : Bool)
                    then (dpps a b imm)
                    else (dppd a b imm)))))))
      else (raise_UD ()))

