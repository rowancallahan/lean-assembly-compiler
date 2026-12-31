import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Regs
import X86S.Exceptions
import X86S.Mem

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

def default_prefixes (_ : Unit) : Prefixes :=
  { has_lock := false
    has_repne := false
    has_rep := false
    seg_override := none
    has_opsize := false
    has_adsize := 0#1
    rex_w := false
    rex_r := 0#1
    rex_x := 0#1
    rex_b := 0#1
    has_rex := false
    vex_present := false
    vex_l := false
    vex_vvvv := 0
    vex_w := false
    evex_present := false
    evex_ll := 0
    evex_vvvvv := 0
    evex_aaa := 0
    evex_z := 0#1
    evex_b := false
    evex_rr := 0#1 }

def xrm_reg (xm : XRM) : SailM Nat := do
  match xm with
  | .XRM_reg xi => (pure xi)
  | .XRM_mem _ =>
    (do
      (raise_UD ())
      (pure 0))

def undefined_ALUOp (_ : Unit) : SailM ALUOp := do
  (internal_pick [ALU_ADD, ALU_OR, ALU_ADC, ALU_SBB, ALU_AND, ALU_SUB, ALU_XOR, ALU_CMP])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 7 -/
def ALUOp_of_num (arg_ : Nat) : ALUOp :=
  match arg_ with
  | 0 => ALU_ADD
  | 1 => ALU_OR
  | 2 => ALU_ADC
  | 3 => ALU_SBB
  | 4 => ALU_AND
  | 5 => ALU_SUB
  | 6 => ALU_XOR
  | _ => ALU_CMP

def num_of_ALUOp (arg_ : ALUOp) : Int :=
  match arg_ with
  | .ALU_ADD => 0
  | .ALU_OR => 1
  | .ALU_ADC => 2
  | .ALU_SBB => 3
  | .ALU_AND => 4
  | .ALU_SUB => 5
  | .ALU_XOR => 6
  | .ALU_CMP => 7

def undefined_MandatoryPrefix (_ : Unit) : SailM MandatoryPrefix := do
  (internal_pick [MP_NONE, MP_66, MP_F2, MP_F3])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def MandatoryPrefix_of_num (arg_ : Nat) : MandatoryPrefix :=
  match arg_ with
  | 0 => MP_NONE
  | 1 => MP_66
  | 2 => MP_F2
  | _ => MP_F3

def num_of_MandatoryPrefix (arg_ : MandatoryPrefix) : Int :=
  match arg_ with
  | .MP_NONE => 0
  | .MP_66 => 1
  | .MP_F2 => 2
  | .MP_F3 => 3

/-- Type quantifiers: n : Nat, n > 0 -/
def fetch (n : Nat) : SailM (BitVec (8 * n)) := do
  if (((((BitVec.toNatInt (← readReg decode_pos)) -i (BitVec.toNatInt (← readReg insn_start))) +i n) >b 15) : Bool)
  then sailThrow ((Fault (EXN_GP, 0x00000000#32)))
  else (pure ())
  if ((bne (← readReg cur_mode) LongMode) : Bool)
  then (check_seg_limit CS (← readReg decode_pos) n)
  else (pure ())
  let linear ← (( do (pure ((← readReg decode_pos) + (← (get_seg_base CS)))) ) : SailM qword )
  if ((((← readReg cur_mode) == LongMode) && (! (← (is_canonical_linear linear)))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let addr ← do
    if (((← readReg cur_mode) == LongMode) : Bool)
    then (pure linear)
    else (pure (zero_extend (m := 64) (Sail.BitVec.extractLsb linear 31 0)))
  let result ← (( do (read_mem_linear (n := (8 *i n)) addr PT_Execute) ) : SailM (BitVec (8 * n))
    )
  writeReg decode_pos (BitVec.addInt (← readReg decode_pos) n)
  (pure result)

def peek_modrm (_ : Unit) : SailM (BitVec 8) := do
  let modrm ← (( do (fetch 1) ) : SailM byte )
  writeReg decode_pos (BitVec.subInt (← readReg decode_pos) 1)
  (pure modrm)

def peek_sib (_ : Unit) : SailM (BitVec 8) := do
  let _ ← (( do (fetch 1) ) : SailM byte )
  let sib ← (( do (fetch 1) ) : SailM byte )
  writeReg decode_pos (BitVec.subInt (← readReg decode_pos) 2)
  (pure sib)

def opsize (pfx : Prefixes) : SailM Int := do
  if (pfx.rex_w : Bool)
  then (pure 64)
  else
    (do
      if (((← readReg cur_mode) == LongMode) : Bool)
      then
        (if (pfx.has_opsize : Bool)
        then (pure 16)
        else (pure 32))
      else
        (do
          if (((← (get_cs_db ())) == 1#1) : Bool)
          then
            (if (pfx.has_opsize : Bool)
            then (pure 16)
            else (pure 32))
          else
            (if (pfx.has_opsize : Bool)
            then (pure 32)
            else (pure 16))))

def opsize_default64 (pfx : Prefixes) : SailM Int := do
  if (pfx.rex_w : Bool)
  then (pure 64)
  else
    (do
      if (((← readReg cur_mode) == LongMode) : Bool)
      then
        (if (pfx.has_opsize : Bool)
        then (pure 16)
        else (pure 64))
      else
        (do
          if (((← (get_cs_db ())) == 1#1) : Bool)
          then
            (if (pfx.has_opsize : Bool)
            then (pure 16)
            else (pure 32))
          else
            (if (pfx.has_opsize : Bool)
            then (pure 32)
            else (pure 16))))

def opsize_forced64 (pfx : Prefixes) : SailM Int := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then
    (do
      if ((pfx.has_opsize && ((! pfx.rex_w) && ((← readReg vendor) == Vendor_AMD))) : Bool)
      then (pure 16)
      else (pure 64))
  else
    (do
      if (((← (get_cs_db ())) == 1#1) : Bool)
      then
        (if (pfx.has_opsize : Bool)
        then (pure 16)
        else (pure 32))
      else
        (if (pfx.has_opsize : Bool)
        then (pure 32)
        else (pure 16)))

def opsize_rel (pfx : Prefixes) : SailM Int := do
  if (((← (opsize_forced64 pfx)) == 16) : Bool)
  then (pure 16)
  else (pure 32)

def valid_near_target (target : (BitVec 64)) : SailM Bool := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then (is_canonical_linear target)
  else do
    (pure ((BitVec.toNatInt target) ≤b (BitVec.toNatInt
          (GetElem?.getElem! (← readReg SegCache) CS).seg_limit)))

def branch_near (target : (BitVec 64)) : SailM Unit := do
  if ((! (← (valid_near_target target))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  writeReg next_rip (some target)

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def relative_target (os : Nat) (disp : (BitVec 64)) : SailM (BitVec 64) := do
  (pure (zero_extend (m := 64)
      (Sail.BitVec.extractLsb ((← readReg decode_pos) + disp) (os -i 1) 0)))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def call_near (os : Nat) (target : (BitVec 64)) : SailM Unit := do
  if ((((← readReg vendor) == Vendor_AMD) && (! (← (valid_near_target target)))) : Bool)
  then
    (do
      let sas ← do (stack_addr_size ())
      let sp ← (( do
        (pure (zero_extend (m := 64)
            (BitVec.subInt (← (read_gpr (os := sas) RSP)) (Int.tdiv os 8)))) ) : SailM qword )
      (check_crossing_pages (← (stack_linear sp (Int.tdiv os 8))) (Int.tdiv os 8) PT_Write)
      (raise_GP0 ()))
  else (pure ())
  let return_addr ← do readReg decode_pos
  (push (n := (((os -i 1) -i 0) +i 1)) (Sail.BitVec.extractLsb return_addr (os -i 1) 0))
  (branch_near target)

def modrm_reg (modrm : (BitVec 8)) (pfx : Prefixes) : GPRRef :=
  { gpr_idx := (BitVec.toNatInt (pfx.rex_r +++ (Sail.BitVec.extractLsb modrm 5 3)))
    has_rex := pfx.has_rex }

def modrm_rm_reg (modrm : (BitVec 8)) (pfx : Prefixes) : Nat :=
  (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0)))

/-- Type quantifiers: n : Nat, n > 0 -/
def read_rmw_mem {n : _} (m : MemRef) : SailM (BitVec n) := do
  (read_mem_linear (n := n) (← (seg_linear_write m (Int.tdiv n 8))) PT_Write)

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def read_rmw {os : _} (rm : RM) : SailM (BitVec os) := do
  match rm with
  | .RM_reg r => (read_gpr_ref (os := os) r)
  | .RM_mem m => (read_rmw_mem (n := os) m)

/-- Type quantifiers: n : Nat, n > 0 -/
def read_mem_rm {n : _} (rm : RM) : SailM (BitVec n) := do
  match rm with
  | .RM_reg _ => (raise_UD ())
  | .RM_mem m => (read_mem_ref (n := n) m)

/-- Type quantifiers: n : Nat, n > 0 -/
def write_mem_rm {n : _} (rm : RM) (v : (BitVec n)) : SailM Unit := do
  match rm with
  | .RM_reg _ => (raise_UD ())
  | .RM_mem m => (write_mem_ref (n := n) m v)

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def read_reg_rm {os : _} (rm : RM) : SailM (BitVec os) := do
  match rm with
  | .RM_reg r => (read_gpr_ref (os := os) r)
  | .RM_mem _ => (raise_UD ())

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def write_reg_rm {os : _} (rm : RM) (v : (BitVec os)) : SailM Unit := do
  match rm with
  | .RM_reg r => (write_gpr_ref (os := os) r v)
  | .RM_mem _ => (raise_UD ())

/-- Type quantifiers: align : Nat, List.elem align [16, 32, 64] -/
def check_memref_alignment (m : MemRef) (align : Nat) : SailM Unit := do
  if (((Int.tmod (BitVec.toNatInt (← (seg_linear m 0))) align) != 0) : Bool)
  then (raise_GP0 ())
  else (pure ())

/-- Type quantifiers: align : Nat, List.elem align [16, 32, 64] -/
def check_rm_alignment (rm : RM) (align : Nat) : SailM Unit := do
  match rm with
  | .RM_mem m => (check_memref_alignment m align)
  | .RM_reg _ => (pure ())

def get_address_size (pfx : Prefixes) : SailM Int := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then
    (if ((pfx.has_adsize == 1#1) : Bool)
    then (pure 32)
    else (pure 64))
  else
    (do
      if (((← (get_cs_db ())) == 1#1) : Bool)
      then
        (if ((pfx.has_adsize == 1#1) : Bool)
        then (pure 16)
        else (pure 32))
      else
        (if ((pfx.has_adsize == 1#1) : Bool)
        then (pure 32)
        else (pure 16)))

/-- Type quantifiers: i : Nat, k_vl : Nat, eb : Nat, k_vl > 0 ∧ eb > 0 ∧ k_vl ≥ eb, 0 ≤ i -/
def velem_nat (eb : Nat) (v : (BitVec k_vl)) (i : Nat) : (BitVec eb) :=
  (Sail.BitVec.extractLsb (shiftr v (i *i eb)) (eb -i 1) 0)

/-- Type quantifiers: k_vl : Nat, eb : Nat, k_ib : Nat, k_vl > 0 ∧
  eb > 0 ∧ k_vl ≥ eb ∧ k_ib > 0 -/
def velem_bits (eb : Nat) (v : (BitVec k_vl)) (i : (BitVec k_ib)) : (BitVec eb) :=
  (Sail.BitVec.extractLsb (shiftr v ((BitVec.toNatInt i) *i eb)) (eb -i 1) 0)

def modrm_xreg (modrm : (BitVec 8)) (pfx : Prefixes) : Nat :=
  (BitVec.toNatInt (pfx.rex_r +++ (Sail.BitVec.extractLsb modrm 5 3)))

