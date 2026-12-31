import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.X87FpExceptions
import X86S.Mem
import X86S.Operands
import X86S.Branchless
import X86S.InsnSimd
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

def x87_finish_cc (opcode : (BitVec 8)) (modrm : (BitVec 8)) : SailM Unit := do
  let reg := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let mem := ((Sail.BitVec.extractLsb modrm 7 6) != 0b11#2)
  let keeps_c1 : Bool :=
    match (BitVec.toNatInt opcode) with
    | 217 =>
      (if (mem : Bool)
      then (reg ≥b 4)
      else ((reg == 2) || ((modrm == 0xE5#8) || ((modrm == 0xF5#8) || (modrm == 0xF8#8)))))
    | 218 => ((! mem) && (reg ≤b 3))
    | 219 => ((! mem) && (reg ≤b 6))
    | 221 => (mem && (reg ≥b 4))
    | 223 => ((! mem) && ((modrm == 0xE0#8) || ((reg == 5) || (reg == 6))))
    | _ => false
  if ((! ((← readReg x87_stack_faulted) || keeps_c1)) : Bool)
  then writeReg x87_sw (BitVec.update (← readReg x87_sw) 9 0#1)
  else (pure ())

/-- Type quantifiers: k_ex1350290_ : Bool -/
def x87_compare_status (quiet : Bool) (unordered : (BitVec 1)) : SailM Unit := do
  let invalid := (unordered &&& (Complement.complement (bool_to_bit quiet)))
  let flags ← do
    (pure ((Sail.BitVec.extractLsb (← (__take_x87_flags ())) 1 0) ||| (0#1 +++ invalid)))
  if ((! (← readReg x87_stack_faulted)) : Bool)
  then
    (do
      writeReg x87_sw (Sail.BitVec.updateSubrange (← readReg x87_sw) 1 0
        ((Sail.BitVec.extractLsb (← readReg x87_sw) 1 0) ||| flags))
      if (((flags &&& (Complement.complement (Sail.BitVec.extractLsb (← readReg x87_cw) 1 0))) != 0b00#2) : Bool)
      then
        (do
          (x87_update_es ())
          sailThrow ((X87Unmasked ())))
      else (pure ()))
  else (pure ())

/-- Type quantifiers: k_ex1350291_ : Bool -/
def x87_set_sw_cc (cmp : FPCompareResult) (quiet : Bool) : SailM Unit := do
  let sw ← (( do readReg x87_sw ) : SailM word )
  let sw : word := (BitVec.update sw 9 0#1)
  let sw : word := (BitVec.update sw 9 0#1)
  let sw : (BitVec 16) :=
    match cmp with
    | .FP_GT =>
      (let sw : word := (BitVec.update sw 14 0#1)
      let sw : word := (BitVec.update sw 10 0#1)
      (BitVec.update sw 8 0#1))
    | .FP_LT =>
      (let sw : word := (BitVec.update sw 14 0#1)
      let sw : word := (BitVec.update sw 10 0#1)
      (BitVec.update sw 8 1#1))
    | .FP_EQ =>
      (let sw : word := (BitVec.update sw 14 1#1)
      let sw : word := (BitVec.update sw 10 0#1)
      (BitVec.update sw 8 0#1))
    | .FP_UNORDERED =>
      (let sw : word := (BitVec.update sw 14 1#1)
      let sw : word := (BitVec.update sw 10 1#1)
      (BitVec.update sw 8 1#1))
  writeReg x87_sw sw
  (x87_compare_status quiet (BitVec.access sw 10))

def x87_stack_fault (c1 : (BitVec 1)) : SailM Unit := do
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 0 1#1)
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 6 1#1)
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 9 c1)
  writeReg x87_stack_faulted true
  if (((BitVec.access (← readReg x87_cw) 0) == 0#1) : Bool)
  then
    (do
      (x87_update_es ())
      sailThrow ((X87Unmasked ())))
  else (pure ())

/-- Type quantifiers: k_ex1350293_ : Bool, i : Int -/
def x87_source (i : Int) (compare_sw : Bool) : SailM (BitVec 80) := do
  if ((← (x87_is_empty i)) : Bool)
  then
    (do
      if (compare_sw : Bool)
      then writeReg x87_sw ((← readReg x87_sw) ||| 0x4500#16)
      else (pure ())
      (x87_stack_fault 0#1)
      (pure x87_indefinite))
  else (x87_read_st i)

/-- Type quantifiers: i : Int -/
def x87_operand (i : Int) : SailM (BitVec 80) := do
  (x87_source i false)

/-- Type quantifiers: i : Int -/
def x87_compare_operand (i : Int) : SailM (BitVec 80) := do
  (x87_source i true)

def x87_check_result (inhibit : (BitVec 5)) : SailM Unit := do
  let enabled ← do
    (pure (inhibit &&& (Complement.complement (Sail.BitVec.extractLsb (← readReg x87_cw) 4 0))))
  if (((! (← readReg x87_stack_faulted)) && (enabled != 0b00000#5)) : Bool)
  then
    (do
      let flags ← do (pure (Sail.BitVec.extractLsb (← (__peek_x87_flags ())) 4 0))
      if (((flags &&& enabled) != 0b00000#5) : Bool)
      then
        (do
          writeReg x87_sw (Sail.BitVec.updateSubrange (← readReg x87_sw) 4 0
            ((Sail.BitVec.extractLsb (← readReg x87_sw) 4 0) ||| flags))
          writeReg x87_sw (BitVec.update (← readReg x87_sw) 9 0#1)
          (x87_update_es ())
          sailThrow ((X87Unmasked ())))
      else (pure ()))
  else (pure ())

/-- Type quantifiers: k_n : Nat, List.elem k_n [16, 32, 64, 80] -/
def x87_store_result (result : (BitVec k_n)) : SailM (BitVec k_n) := do
  (x87_check_result 0b11111#5)
  (pure result)

def x87_read80 (m : MemRef) (pfx : Prefixes) : SailM (BitVec 80) := do
  let lo ← (( do (read_mem_ref (n := 64) m) ) : SailM qword )
  let hi ← (( do (read_mem_ref (n := 16) (next_mem_field m (← (get_address_size pfx)) 8)) ) :
    SailM word )
  (pure (hi +++ lo))

def x87_store80 (m : MemRef) (pfx : Prefixes) (x : (BitVec 80)) : SailM Unit := do
  (write_mem_ref (n := ((63 -i 0) +i 1)) m (Sail.BitVec.extractLsb x 63 0))
  (write_mem_ref (n := ((79 -i 64) +i 1)) (next_mem_field m (← (get_address_size pfx)) 8)
    (Sail.BitVec.extractLsb x 79 64))

def x87_check_push (_ : Unit) : SailM Unit := do
  if ((! ((← readReg x87_stack_faulted) || (← (x87_is_empty 7)))) : Bool)
  then (x87_stack_fault 1#1)
  else (pure ())

def x87_load (v : (BitVec 80)) : SailM Unit := do
  (x87_check_push ())
  (x87_check_result 0b00001#5)
  (x87_push
    (← do
      if ((← readReg x87_stack_faulted) : Bool)
      then (pure x87_indefinite)
      else (pure v)))

/-- Type quantifiers: k_ex1350297_ : Bool, sti : Int -/
def x87_compare_eflags (sti : Int) (quiet : Bool) : SailM Unit := do
  if (((← (x87_is_empty 0)) || (← (x87_is_empty sti))) : Bool)
  then
    (do
      writeReg ZF 1#1
      writeReg PF 1#1
      writeReg CF 1#1
      writeReg OF 0#1
      writeReg SF 0#1
      writeReg AF 0#1
      (x87_stack_fault 0#1))
  else
    (do
      (set_eflags_fp_compare (← (x87_read_st 0)) (← (x87_read_st sti)))
      (x87_compare_status quiet (← readReg PF)))

/-- Type quantifiers: i : Int -/
def x87_write_result (i : Int) (r : (BitVec 80)) : SailM Unit := do
  (x87_check_result 0b00111#5)
  (x87_write_st i
    (← do
      if ((← readReg x87_stack_faulted) : Bool)
      then (pure x87_indefinite)
      else (pure r)))

/-- Type quantifiers: sti : Int -/
def x87_fcmov (sti : Int) (cond : (BitVec 1)) : SailM Unit := do
  if (((← (x87_is_empty 0)) || (← (x87_is_empty sti))) : Bool)
  then
    (do
      (x87_stack_fault 0#1)
      (x87_write_st 0 x87_indefinite))
  else
    (do
      let tw ← do readReg x87_tw
      (x87_write_st 0 (blend (← (x87_read_st 0)) (← (x87_read_st sti)) cond))
      writeReg x87_tw (blend tw (← readReg x87_tw) cond))

def x87_nan_result (v : (BitVec 80)) : (BitVec 1) :=
  ((is_zero (Complement.complement (Sail.BitVec.extractLsb v 78 64))) &&& (is_nonzero
      (Sail.BitVec.extractLsb v 62 0)))

/-- Type quantifiers: k_ex1350300_ : Bool -/
def x87_trig_source (pushes : Bool) : SailM (Option (BitVec 80)) := do
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 10 0#1)
  let x ← do (x87_operand 0)
  if (pushes : Bool)
  then (x87_check_push ())
  else (pure ())
  let exp := (BitVec.toNatInt (Sail.BitVec.extractLsb x 78 64))
  if ((← readReg x87_stack_faulted) : Bool)
  then (pure (some x87_indefinite))
  else
    (do
      if (((exp ≥b 16446) && ((exp <b 32767) && ((BitVec.access x 63) == 1#1))) : Bool)
      then
        (do
          writeReg x87_sw (BitVec.update (← readReg x87_sw) 10 1#1)
          (pure none))
      else (pure (some x)))

/-- Type quantifiers: k_ex1350301_ : Bool -/
def x87_partial_remainder (nearest : Bool) : SailM Unit := do
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 10 0#1)
  let st0 ← do (x87_operand 0)
  let st1 ← do (x87_operand 1)
  let r ← (( do
    if (nearest : Bool)
    then (__f80_prem1 st0 st1)
    else (__f80_prem st0 st1) ) : SailM (BitVec 86) )
  let flags := (Sail.BitVec.extractLsb r 85 84)
  writeReg x87_sw (Sail.BitVec.updateSubrange (← readReg x87_sw) 1 0
    ((Sail.BitVec.extractLsb (← readReg x87_sw) 1 0) ||| flags))
  if (((flags &&& (Complement.complement (Sail.BitVec.extractLsb (← readReg x87_cw) 1 0))) != 0b00#2) : Bool)
  then
    (do
      writeReg x87_sw (BitVec.update (← readReg x87_sw) 9 0#1)
      (x87_update_es ())
      sailThrow ((X87Unmasked ())))
  else (pure ())
  (x87_write_result 0 (Sail.BitVec.extractLsb r 79 0))
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 10 (BitVec.access r 83))
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 9 (BitVec.access r 80))
  let nan := (x87_nan_result (Sail.BitVec.extractLsb r 79 0))
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 8
    (blend (BitVec.access r 82) (BitVec.access (← readReg x87_sw) 8) nan))
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 14
    (blend (BitVec.access r 81) (BitVec.access (← readReg x87_sw) 14) nan))

/-- Type quantifiers: reg : Nat, 0 ≤ reg ∧ reg ≤ 7 -/
def x87_mem_op (reg : Nat) (value : (BitVec 80)) : SailM Unit := do
  let flags ← do (__take_x87_flags ())
  let src : fp80 := value
  let src : fp80 :=
    (BitVec.update src 62
      ((BitVec.access value 62) &&& (Complement.complement (BitVec.access flags 0))))
  let compare_sw := ((reg == 2) || (reg == 3))
  let st0 ← do (x87_source 0 compare_sw)
  let unsupported :=
    ((is_nonzero (Sail.BitVec.extractLsb st0 78 64)) &&& (Complement.complement
        (BitVec.access st0 63)))
  let div_zero := ((bool_to_bit (reg == 7)) &&& (is_zero (Sail.BitVec.extractLsb st0 78 0)))
  let de :=
    ((BitVec.access flags 1) &&& (Complement.complement
        ((x87_nan_result st0) ||| (unsupported ||| div_zero))))
  writeReg x87_sw (BitVec.update (← readReg x87_sw) 1
    ((BitVec.access (← readReg x87_sw) 1) ||| de))
  if (compare_sw : Bool)
  then (x87_set_sw_cc (← (fp_compare st0 src)) false)
  else (pure ())
  if (((de == 1#1) && ((BitVec.access (← readReg x87_cw) 1) == 0#1)) : Bool)
  then
    (do
      writeReg x87_sw (BitVec.update (← readReg x87_sw) 9 0#1)
      (x87_update_es ())
      sailThrow ((X87Unmasked ())))
  else (pure ())
  match reg with
  | 0 => (x87_write_result 0 (← (fp_add st0 src)))
  | 1 => (x87_write_result 0 (← (fp_mul st0 src)))
  | 2 => (pure ())
  | 3 =>
    (do
      let _ ← do (x87_pop ())
      (pure ()))
  | 4 => (x87_write_result 0 (← (fp_sub st0 src)))
  | 5 => (x87_write_result 0 (← (fp_sub src st0)))
  | 6 => (x87_write_result 0 (← (fp_div st0 src)))
  | _ => (x87_write_result 0 (← (fp_div src st0)))

def dispatch_x87_d8 (modrm : (BitVec 8)) (src : RM) (x_2 : Prefixes) : SailM Unit := do
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let sti : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  match src with
  | .RM_mem m => (x87_mem_op reg (← (__f80_from_f32 (← (read_memref_val (os := 32) m)))))
  | .RM_reg _ =>
    (do
      match reg with
      | 0 => (x87_write_result 0 (← (fp_add (← (x87_operand 0)) (← (x87_operand sti)))))
      | 1 => (x87_write_result 0 (← (fp_mul (← (x87_operand 0)) (← (x87_operand sti)))))
      | 2 =>
        (x87_set_sw_cc
          (← (fp_compare (← (x87_compare_operand 0)) (← (x87_compare_operand sti)))) false)
      | 3 =>
        (do
          (x87_set_sw_cc
            (← (fp_compare (← (x87_compare_operand 0)) (← (x87_compare_operand sti)))) false)
          let _ ← do (x87_pop ())
          (pure ()))
      | 4 => (x87_write_result 0 (← (fp_sub (← (x87_operand 0)) (← (x87_operand sti)))))
      | 5 => (x87_write_result 0 (← (fp_sub (← (x87_operand sti)) (← (x87_operand 0)))))
      | 6 => (x87_write_result 0 (← (fp_div (← (x87_operand 0)) (← (x87_operand sti)))))
      | _ => (x87_write_result 0 (← (fp_div (← (x87_operand sti)) (← (x87_operand 0))))))

/-- Type quantifiers: width : Int, pos : Int, asz : Nat, List.elem asz [16, 32, 64] -/
def x87_field_addr (m : MemRef) (asz : Nat) (pos : Int) (width : Int) (access : SegAccess) : SailM (BitVec 64) := do
  (seg_linear_at (next_mem_field m asz pos) 0 width access)

/-- Type quantifiers: k_ex1350309_ : Bool, k_ex1350308_ : Bool, stride : Nat, asz : Nat, List.elem
  asz [16, 32, 64], List.elem stride [2, 4] -/
def x87_check_image (m : MemRef) (asz : Nat) (stride : Nat) (regs : Bool) (store : Bool) : SailM Unit := do
  let size :=
    ((stride *i 7) +i (if (regs : Bool)
      then 80
      else 0))
  let seg :=
    if (store : Bool)
    then Seg_Write
    else Seg_Read
  let pt :=
    if (store : Bool)
    then PT_Write
    else PT_Read
  (check_crossing_pages (← (x87_field_addr m asz 0 stride seg)) stride pt)
  let _ ← do (translate_addr (← (x87_field_addr m asz (size -i 1) 1 seg)) pt)
  (pure ())

/-- Type quantifiers: k_ex1350310_ : Bool -/
def x87_save_image (m : MemRef) (pfx : Prefixes) (regs : Bool) : SailM Unit := do
  let asz ← do (get_address_size pfx)
  let stride ← (( do
    if (((← (opsize pfx)) == 16) : Bool)
    then (pure 2)
    else (pure 4) ) : SailM Int )
  (x87_check_image m asz stride regs true)
  if ((stride == 2) : Bool)
  then
    (do
      let env ← do (x87_save_env16 ())
      let loop_i_lower := 0
      let loop_i_upper := 6
      let mut loop_vars_1 := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars_1
        loop_vars_1 ← do
          (write_mem_linear (n := ((((16 *i i) +i 15) -i (16 *i i)) +i 1))
            (← (x87_field_addr m asz (2 *i i) 2 Seg_Write))
            (Sail.BitVec.extractLsb env ((16 *i i) +i 15) (16 *i i)))
      (pure loop_vars_1))
  else
    (do
      let env ← do (x87_save_env ())
      let loop_i_lower := 0
      let loop_i_upper := 6
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          (write_mem_linear (n := ((((32 *i i) +i 31) -i (32 *i i)) +i 1))
            (← (x87_field_addr m asz (4 *i i) 4 Seg_Write))
            (Sail.BitVec.extractLsb env ((32 *i i) +i 31) (32 *i i)))
      (pure loop_vars))
  if (regs : Bool)
  then
    (do
      let loop_i_lower := 0
      let loop_i_upper := 7
      let mut loop_vars_2 := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars_2
        loop_vars_2 ← do
          let pos := ((stride *i 7) +i (10 *i i))
          let x ← do (x87_read_st i)
          (write_mem_linear (n := ((63 -i 0) +i 1)) (← (x87_field_addr m asz pos 8 Seg_Write))
            (Sail.BitVec.extractLsb x 63 0))
          (write_mem_linear (n := ((79 -i 64) +i 1))
            (← (x87_field_addr m asz (pos +i 8) 2 Seg_Write)) (Sail.BitVec.extractLsb x 79 64))
      (pure loop_vars_2))
  else (pure ())

/-- Type quantifiers: k_ex1350311_ : Bool -/
def x87_load_image (m : MemRef) (pfx : Prefixes) (regs : Bool) : SailM Unit := do
  let asz ← do (get_address_size pfx)
  let stride ← (( do
    if (((← (opsize pfx)) == 16) : Bool)
    then (pure 2)
    else (pure 4) ) : SailM Int )
  (x87_check_image m asz stride regs false)
  let env : (BitVec 224) := (zeros (n := 224))
  let env ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 6
    let mut loop_vars := env
    for i in [loop_i_lower:loop_i_upper:1]i do
      let env := loop_vars
      loop_vars ← do
        let addr ← do (x87_field_addr m asz (stride *i i) stride Seg_Read)
        let field ← (( do
          if ((stride == 2) : Bool)
          then do
            (pure (zero_extend (m := 32)
                (← do
                  (read_mem_data (n := 16) addr))))
          else (read_mem_data (n := 32) addr) ) : SailM dword )
        if ((i == 1) : Bool)
        then (x87_set_sw (Sail.BitVec.extractLsb field 15 0))
        else (pure ())
        if ((i == 2) : Bool)
        then writeReg x87_tw (Sail.BitVec.extractLsb field 15 0)
        else (pure ())
        if ((stride == 2) : Bool)
        then do
          (pure (Sail.BitVec.updateSubrange env ((16 *i i) +i 15) (16 *i i)
              (Sail.BitVec.extractLsb field 15 0)))
        else (pure (Sail.BitVec.updateSubrange env ((32 *i i) +i 31) (32 *i i) field))
    (pure loop_vars) ) : SailM (BitVec 224) )
  if ((stride == 2) : Bool)
  then (x87_load_pointers16 (Sail.BitVec.extractLsb env 111 0))
  else (x87_load_pointers env)
  if (regs : Bool)
  then
    (do
      let loop_i_lower := 0
      let loop_i_upper := 7
      let mut loop_vars_1 := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars_1
        loop_vars_1 ← do
          let pos := ((stride *i 7) +i (10 *i i))
          let lo ← (( do (read_mem_data (n := 64) (← (x87_field_addr m asz pos 8 Seg_Read))) ) :
            SailM qword )
          let hi ← (( do
            (read_mem_data (n := 16) (← (x87_field_addr m asz (pos +i 8) 2 Seg_Read))) ) : SailM
            word )
          writeReg x87_ST (vectorUpdate (← readReg x87_ST) (← (x87_physical i)) (hi +++ lo))
      (pure loop_vars_1))
  else (pure ())
  (x87_set_cw (Sail.BitVec.extractLsb env 15 0))

def dispatch_x87_d9 (modrm : (BitVec 8)) (operand : RM) (pfx : Prefixes) : SailM Unit := do
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let sti : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  match operand with
  | .RM_mem m =>
    (do
      match reg with
      | 0 => (x87_load (← (__f80_from_f32 (← (read_memref_val (os := 32) m)))))
      | 1 => (raise_UD ())
      | 2 =>
        (write_memref_val (os := 32) m
          (← (x87_store_result (← (__f80_to_f32 (← (x87_operand 0)))))))
      | 3 =>
        (do
          (write_memref_val (os := 32) m
            (← (x87_store_result (← (__f80_to_f32 (← (x87_operand 0)))))))
          let _ ← do (x87_pop ())
          (pure ()))
      | 4 => (x87_load_image m pfx false)
      | 5 => (x87_set_cw (← (read_memref_val (os := 16) m)))
      | 6 =>
        (do
          (x87_save_image m pfx false)
          writeReg x87_cw ((← readReg x87_cw) ||| 0x003F#16)
          (x87_update_es ()))
      | _ => (write_memref_val (os := 16) m (← readReg x87_cw)))
  | .RM_reg _ =>
    (do
      let modrm_val : Nat := (BitVec.toNatInt modrm)
      match reg with
      | 0 => (x87_load (← (x87_operand sti)))
      | 1 =>
        (do
          let v0 ← (( do (x87_operand 0) ) : SailM fp80 )
          let vi ← (( do (x87_operand sti) ) : SailM fp80 )
          (x87_write_st 0 vi)
          (x87_write_st sti v0))
      | 2 =>
        (do
          if ((sti == 0) : Bool)
          then (pure ())
          else (raise_UD ()))
      | 3 =>
        (do
          let tag ← (( do
            (pure (Sail.BitVec.extractLsb
                (shiftr (← readReg x87_tw) (2 *i (← (x87_physical 0)))) 1 0)) ) : SailM
            (BitVec 2) )
          if ((tag != 0b11#2) : Bool)
          then (x87_write_st sti (← (x87_read_st 0)))
          else (pure ())
          let _ ← do (x87_pop ())
          (pure ()))
      | _ =>
        (do
          match modrm_val with
          | 224 => (x87_write_result 0 (__f80_chs (← (x87_operand 0))))
          | 225 => (x87_write_result 0 (__f80_abs (← (x87_operand 0))))
          | 228 =>
            (x87_set_sw_cc (← (fp_compare (← (x87_compare_operand 0)) (← (__f80_zero ()))))
              false)
          | 229 =>
            (do
              let val80 ← (( do (x87_read_st 0) ) : SailM fp80 )
              let empty ← do (pure (bool_to_bit (← (x87_is_empty 0))))
              let exp_zero := (is_zero (Sail.BitVec.extractLsb val80 78 64))
              let exp_full := (is_zero (Complement.complement (Sail.BitVec.extractLsb val80 78 64)))
              let j := (BitVec.access val80 63)
              let fraction := (is_nonzero (Sail.BitVec.extractLsb val80 62 0))
              let denormal := (exp_zero &&& (j ||| fraction))
              let normal_or_inf :=
                ((Complement.complement exp_zero) &&& (j &&& (Complement.complement
                      (exp_full &&& fraction))))
              writeReg x87_sw (BitVec.update (← readReg x87_sw) 14 (empty ||| exp_zero))
              writeReg x87_sw (BitVec.update (← readReg x87_sw) 10
                ((Complement.complement empty) &&& (denormal ||| normal_or_inf)))
              writeReg x87_sw (BitVec.update (← readReg x87_sw) 9 (BitVec.access val80 79))
              writeReg x87_sw (BitVec.update (← readReg x87_sw) 8 (empty ||| (exp_full &&& j))))
          | 232 => (x87_load (← (__f80_one ())))
          | 233 => (x87_load (← (__f80_log2_10 ())))
          | 234 => (x87_load (← (__f80_log2_e ())))
          | 235 => (x87_load (← (__f80_pi ())))
          | 236 => (x87_load (← (__f80_log10_2 ())))
          | 237 => (x87_load (← (__f80_ln_2 ())))
          | 238 => (x87_load (← (__f80_zero ())))
          | 240 => (x87_write_result 0 (← (__f80_2xm1 (← (x87_operand 0)))))
          | 241 =>
            (do
              let result ← do (__f80_yl2x (← (x87_operand 1)) (← (x87_operand 0)))
              (x87_write_result 1 result)
              let _ ← do (x87_pop ())
              (pure ()))
          | 242 =>
            (do
              match (← (x87_trig_source true)) with
              | .some x =>
                (do
                  let result ← do (__f80_tan x)
                  (x87_write_result 0 result)
                  (x87_push
                    (← do
                      if ((← readReg x87_stack_faulted) : Bool)
                      then (pure x87_indefinite)
                      else (pure (blend (← (__f80_one ())) result (x87_nan_result result))))))
              | none => (pure ()))
          | 243 =>
            (do
              let result ← do (__f80_atan2 (← (x87_operand 1)) (← (x87_operand 0)))
              (x87_write_result 1 result)
              let _ ← do (x87_pop ())
              (pure ()))
          | 244 =>
            (do
              let val80 ← do (x87_operand 0)
              (x87_check_push ())
              (x87_write_result 0 (← (__f80_extract_exponent val80)))
              (x87_push
                (← do
                  if ((← readReg x87_stack_faulted) : Bool)
                  then (pure x87_indefinite)
                  else (__f80_extract_significand val80))))
          | 245 => (x87_partial_remainder true)
          | 246 => (x87_dec_top ())
          | 247 => (x87_inc_top ())
          | 248 => (x87_partial_remainder false)
          | 249 =>
            (do
              let result ← do (__f80_yl2xp1 (← (x87_operand 1)) (← (x87_operand 0)))
              (x87_write_result 1 result)
              let _ ← do (x87_pop ())
              (pure ()))
          | 250 => (x87_write_result 0 (← (fp_sqrt (← (x87_operand 0)))))
          | 251 =>
            (do
              match (← (x87_trig_source true)) with
              | .some src =>
                (do
                  let result ← do (__f80_sincos src)
                  (x87_write_result 0 (Sail.BitVec.extractLsb result 159 80))
                  (x87_push
                    (← do
                      if ((← readReg x87_stack_faulted) : Bool)
                      then (pure x87_indefinite)
                      else (pure (Sail.BitVec.extractLsb result 79 0)))))
              | none => (pure ()))
          | 252 => (x87_write_result 0 (← (__f80_round (← (x87_operand 0)))))
          | 253 =>
            (x87_write_result 0 (← (__f80_scale (← (x87_operand 0)) (← (x87_operand 1)))))
          | 254 =>
            (do
              match (← (x87_trig_source false)) with
              | .some x => (x87_write_result 0 (← (__f80_sin x)))
              | none => (pure ()))
          | 255 =>
            (do
              match (← (x87_trig_source false)) with
              | .some x => (x87_write_result 0 (← (__f80_cos x)))
              | none => (pure ()))
          | _ => (raise_UD ())))

def dispatch_x87_da (modrm : (BitVec 8)) (src : RM) (x_2 : Prefixes) : SailM Unit := do
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let sti : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  match src with
  | .RM_mem m => (x87_mem_op reg (← (__f80_from_int32 (← (read_memref_val (os := 32) m)))))
  | .RM_reg _ =>
    (do
      match reg with
      | 0 => (x87_fcmov sti (← readReg CF))
      | 1 => (x87_fcmov sti (← readReg ZF))
      | 2 => (x87_fcmov sti ((← readReg CF) ||| (← readReg ZF)))
      | 3 => (x87_fcmov sti (← readReg PF))
      | 5 =>
        (do
          if ((sti == 1) : Bool)
          then
            (do
              (x87_set_sw_cc
                (← (fp_compare (← (x87_compare_operand 0)) (← (x87_compare_operand 1)))) true)
              let _ ← do (x87_pop ())
              let _ ← do (x87_pop ())
              (pure ()))
          else (raise_UD ()))
      | _ => (raise_UD ()))

def dispatch_x87_db (modrm : (BitVec 8)) (operand : RM) (pfx : Prefixes) : SailM Unit := do
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let sti : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  match operand with
  | .RM_mem m =>
    (do
      match reg with
      | 0 => (x87_load (← (__f80_from_int32 (← (read_memref_val (os := 32) m)))))
      | 1 =>
        (do
          (write_memref_val (os := 32) m
            (← (x87_store_result (← (__f80_to_int32_trunc (← (x87_operand 0)))))))
          let _ ← do (x87_pop ())
          (pure ()))
      | 2 =>
        (write_memref_val (os := 32) m
          (← (x87_store_result (← (__f80_to_int32 (← (x87_operand 0)))))))
      | 3 =>
        (do
          (write_memref_val (os := 32) m
            (← (x87_store_result (← (__f80_to_int32 (← (x87_operand 0)))))))
          let _ ← do (x87_pop ())
          (pure ()))
      | 4 => (raise_UD ())
      | 5 => (x87_load (← (x87_read80 m pfx)))
      | 6 => (raise_UD ())
      | _ =>
        (do
          (x87_store80 m pfx (← (x87_operand 0)))
          let _ ← do (x87_pop ())
          (pure ())))
  | .RM_reg _ =>
    (do
      let modrm_val : Nat := (BitVec.toNatInt modrm)
      match reg with
      | 0 => (x87_fcmov sti (Complement.complement (← readReg CF)))
      | 1 => (x87_fcmov sti (Complement.complement (← readReg ZF)))
      | 2 =>
        (x87_fcmov sti
          ((Complement.complement (← readReg CF)) &&& (Complement.complement (← readReg ZF))))
      | 3 => (x87_fcmov sti (Complement.complement (← readReg PF)))
      | 4 =>
        (do
          if (((modrm_val == 224) || ((modrm_val == 225) || (modrm_val == 228))) : Bool)
          then (pure ())
          else
            (do
              if ((modrm_val == 226) : Bool)
              then
                (do
                  let sw ← (( do readReg x87_sw ) : SailM word )
                  let sw : word := (Sail.BitVec.updateSubrange sw 7 0 0x00#8)
                  let sw : word := (BitVec.update sw 15 0#1)
                  writeReg x87_sw sw)
              else
                (do
                  if ((modrm_val == 227) : Bool)
                  then (x87_init_env ())
                  else (raise_UD ()))))
      | 5 => (x87_compare_eflags sti true)
      | 6 => (x87_compare_eflags sti false)
      | _ => (raise_UD ()))

def dispatch_x87_dc (modrm : (BitVec 8)) (src : RM) (x_2 : Prefixes) : SailM Unit := do
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let sti : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  match src with
  | .RM_mem m => (x87_mem_op reg (← (__f80_from_f64 (← (read_memref_val (os := 64) m)))))
  | .RM_reg _ =>
    (do
      match reg with
      | 0 => (x87_write_result sti (← (fp_add (← (x87_operand sti)) (← (x87_operand 0)))))
      | 1 => (x87_write_result sti (← (fp_mul (← (x87_operand sti)) (← (x87_operand 0)))))
      | 2 => (raise_UD ())
      | 3 => (raise_UD ())
      | 4 => (x87_write_result sti (← (fp_sub (← (x87_operand 0)) (← (x87_operand sti)))))
      | 5 => (x87_write_result sti (← (fp_sub (← (x87_operand sti)) (← (x87_operand 0)))))
      | 6 => (x87_write_result sti (← (fp_div (← (x87_operand 0)) (← (x87_operand sti)))))
      | _ => (x87_write_result sti (← (fp_div (← (x87_operand sti)) (← (x87_operand 0))))))

def dispatch_x87_dd (modrm : (BitVec 8)) (operand : RM) (pfx : Prefixes) : SailM Unit := do
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let sti : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  match operand with
  | .RM_mem m =>
    (do
      match reg with
      | 0 => (x87_load (← (__f80_from_f64 (← (read_memref_val (os := 64) m)))))
      | 1 =>
        (do
          (write_memref_val (os := 64) m
            (← (x87_store_result (← (__f80_to_int64_trunc (← (x87_operand 0)))))))
          let _ ← do (x87_pop ())
          (pure ()))
      | 2 =>
        (write_memref_val (os := 64) m
          (← (x87_store_result (← (__f80_to_f64 (← (x87_operand 0)))))))
      | 3 =>
        (do
          (write_memref_val (os := 64) m
            (← (x87_store_result (← (__f80_to_f64 (← (x87_operand 0)))))))
          let _ ← do (x87_pop ())
          (pure ()))
      | 4 => (x87_load_image m pfx true)
      | 5 => (raise_UD ())
      | 6 =>
        (do
          (x87_save_image m pfx true)
          (x87_init_env ()))
      | _ => (write_memref_val (os := 16) m (← readReg x87_sw)))
  | .RM_reg _ =>
    (do
      match reg with
      | 0 => (x87_free sti)
      | 1 => (raise_UD ())
      | 2 => (x87_write_st sti (← (x87_operand 0)))
      | 3 =>
        (do
          (x87_write_st sti (← (x87_operand 0)))
          let _ ← do (x87_pop ())
          (pure ()))
      | 4 =>
        (x87_set_sw_cc
          (← (fp_compare (← (x87_compare_operand 0)) (← (x87_compare_operand sti)))) true)
      | 5 =>
        (do
          (x87_set_sw_cc
            (← (fp_compare (← (x87_compare_operand 0)) (← (x87_compare_operand sti)))) true)
          let _ ← do (x87_pop ())
          (pure ()))
      | 6 => (raise_UD ())
      | _ => (raise_UD ()))

def dispatch_x87_de (modrm : (BitVec 8)) (src : RM) (x_2 : Prefixes) : SailM Unit := do
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let sti : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  match src with
  | .RM_mem m => (x87_mem_op reg (← (__f80_from_int16 (← (read_memref_val (os := 16) m)))))
  | .RM_reg _ =>
    (do
      let modrm_val : Nat := (BitVec.toNatInt modrm)
      match reg with
      | 0 =>
        (do
          let result ← do (fp_add (← (x87_operand sti)) (← (x87_operand 0)))
          (x87_write_result sti result)
          let _ ← do (x87_pop ())
          (pure ()))
      | 1 =>
        (do
          let result ← do (fp_mul (← (x87_operand sti)) (← (x87_operand 0)))
          (x87_write_result sti result)
          let _ ← do (x87_pop ())
          (pure ()))
      | 2 => (raise_UD ())
      | 3 =>
        (do
          if ((modrm_val == 217) : Bool)
          then
            (do
              (x87_set_sw_cc
                (← (fp_compare (← (x87_compare_operand 0)) (← (x87_compare_operand 1)))) false)
              let _ ← do (x87_pop ())
              let _ ← do (x87_pop ())
              (pure ()))
          else (raise_UD ()))
      | 4 =>
        (do
          let result ← do (fp_sub (← (x87_operand 0)) (← (x87_operand sti)))
          (x87_write_result sti result)
          let _ ← do (x87_pop ())
          (pure ()))
      | 5 =>
        (do
          let result ← do (fp_sub (← (x87_operand sti)) (← (x87_operand 0)))
          (x87_write_result sti result)
          let _ ← do (x87_pop ())
          (pure ()))
      | 6 =>
        (do
          let result ← do (fp_div (← (x87_operand 0)) (← (x87_operand sti)))
          (x87_write_result sti result)
          let _ ← do (x87_pop ())
          (pure ()))
      | _ =>
        (do
          let result ← do (fp_div (← (x87_operand sti)) (← (x87_operand 0)))
          (x87_write_result sti result)
          let _ ← do (x87_pop ())
          (pure ())))

def dispatch_x87_df (modrm : (BitVec 8)) (operand : RM) (pfx : Prefixes) : SailM Unit := do
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let sti : Int := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 2 0))
  match operand with
  | .RM_mem m =>
    (do
      match reg with
      | 0 => (x87_load (← (__f80_from_int16 (← (read_memref_val (os := 16) m)))))
      | 1 =>
        (do
          (write_memref_val (os := 16) m
            (← (x87_store_result (← (__f80_to_int16_trunc (← (x87_operand 0)))))))
          let _ ← do (x87_pop ())
          (pure ()))
      | 2 =>
        (write_memref_val (os := 16) m
          (← (x87_store_result (← (__f80_to_int16 (← (x87_operand 0)))))))
      | 3 =>
        (do
          (write_memref_val (os := 16) m
            (← (x87_store_result (← (__f80_to_int16 (← (x87_operand 0)))))))
          let _ ← do (x87_pop ())
          (pure ()))
      | 4 => (x87_load (← (__f80_from_bcd (← (x87_read80 m pfx)))))
      | 5 => (x87_load (← (__f80_from_int64 (← (read_memref_val (os := 64) m)))))
      | 6 =>
        (do
          let src ← do (x87_operand 0)
          let x ← do
            if ((← readReg x87_stack_faulted) : Bool)
            then (pure x87_indefinite)
            else (__f80_to_bcd src)
          (x87_store80 m pfx (← (x87_store_result x)))
          let _ ← do (x87_pop ())
          (pure ()))
      | _ =>
        (do
          (write_memref_val (os := 64) m
            (← (x87_store_result (← (__f80_to_int64 (← (x87_operand 0)))))))
          let _ ← do (x87_pop ())
          (pure ())))
  | .RM_reg _ =>
    (do
      let modrm_val : Nat := (BitVec.toNatInt modrm)
      match reg with
      | 0 =>
        (do
          (x87_free sti)
          let _ ← do (x87_pop ())
          (pure ()))
      | 4 =>
        (do
          if ((modrm_val == 224) : Bool)
          then (write_gpr (os := 16) RAX (← readReg x87_sw))
          else (raise_UD ()))
      | 5 =>
        (do
          (x87_compare_eflags sti true)
          let _ ← do (x87_pop ())
          (pure ()))
      | 6 =>
        (do
          (x87_compare_eflags sti false)
          let _ ← do (x87_pop ())
          (pure ()))
      | _ => (raise_UD ()))

def undefined_X87Class (_ : Unit) : SailM X87Class := do
  (internal_pick [X87_Operation, X87_Control, X87_NoWait])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def X87Class_of_num (arg_ : Nat) : X87Class :=
  match arg_ with
  | 0 => X87_Operation
  | 1 => X87_Control
  | _ => X87_NoWait

def num_of_X87Class (arg_ : X87Class) : Int :=
  match arg_ with
  | .X87_Operation => 0
  | .X87_Control => 1
  | .X87_NoWait => 2

def x87_class (opcode : (BitVec 8)) (modrm : (BitVec 8)) : X87Class :=
  let mem := ((Sail.BitVec.extractLsb modrm 7 6) != 0b11#2)
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  match opcode with
  | 0xD9 =>
    (if ((mem && (reg ≥b 6)) : Bool)
    then X87_NoWait
    else
      (if ((mem && (reg ≥b 4)) : Bool)
      then X87_Control
      else X87_Operation))
  | 0xDD =>
    (if ((mem && (reg ≥b 6)) : Bool)
    then X87_NoWait
    else
      (if ((mem && (reg == 4)) : Bool)
      then X87_Control
      else X87_Operation))
  | 0xDB =>
    (if (((zopz0zKzJ_u modrm 0xE0#8) && (zopz0zIzJ_u modrm 0xE4#8)) : Bool)
    then X87_NoWait
    else X87_Operation)
  | 0xDF =>
    (if ((modrm == 0xE0#8) : Bool)
    then X87_NoWait
    else X87_Operation)
  | _ => X87_Operation

def x87_stack_control (opcode : (BitVec 8)) (modrm : (BitVec 8)) : SailM Bool := do
  if (((← readReg vendor) == Vendor_AMD) : Bool)
  then (pure false)
  else
    (match (BitVec.toNatInt opcode) with
    | 217 => (pure ((modrm == 0xD0#8) || ((modrm == 0xF6#8) || (modrm == 0xF7#8))))
    | 221 => (pure ((Sail.BitVec.extractLsb modrm 7 3) == 0b11000#5))
    | 223 => (pure ((Sail.BitVec.extractLsb modrm 7 3) == 0b11000#5))
    | _ => (pure false))

/-- Type quantifiers: k_ex1350312_ : Bool -/
def x87_record_last (opcode : (BitVec 8)) (modrm : (BitVec 8)) (operand : RM) (unmasked : Bool) : SailM Unit := do
  let amd ← do (pure ((← readReg vendor) == Vendor_AMD))
  let selectors ← do (pure (amd || (bne (← readReg cur_mode) LongMode)))
  writeReg x87_fip (← readReg insn_start)
  writeReg x87_fcs (← do
    if (selectors : Bool)
    then (pure (GetElem?.getElem! (← readReg SegReg) CS))
    else (undefined_bitvector 16))
  if ((amd || unmasked) : Bool)
  then writeReg x87_fop ((Sail.BitVec.extractLsb opcode 2 0) +++ modrm)
  else (pure ())
  match operand with
  | .RM_mem m =>
    (do
      if (((! (← readReg has_fdp_excptn_only)) || unmasked) : Bool)
      then
        (do
          writeReg x87_fdp (← (fixup_addr m.addr))
          writeReg x87_fds (← do
            if (selectors : Bool)
            then (pure (GetElem?.getElem! (← readReg SegReg) m.seg))
            else (undefined_bitvector 16)))
      else
        (do
          if ((← (x87_real_env ())) : Bool)
          then writeReg x87_fds (GetElem?.getElem! (← readReg SegReg) m.seg)
          else (pure ())))
  | .RM_reg _ =>
    (do
      if ((! amd) : Bool)
      then
        (do
          writeReg x87_fdp (← (undefined_bitvector 64))
          writeReg x87_fds (← (undefined_bitvector 16)))
      else (pure ()))

def x87_forget_last (_ : Unit) : SailM Unit := do
  writeReg x87_fip (← (undefined_bitvector 64))
  writeReg x87_fcs (← (undefined_bitvector 16))
  writeReg x87_fop (← (undefined_bitvector 11))
  writeReg x87_fdp (← (undefined_bitvector 64))
  writeReg x87_fds (← (undefined_bitvector 16))

def x87_undefined (opcode : (BitVec 8)) (modrm : (BitVec 8)) : SailM Bool := do
  let reg : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  let m : Nat := (BitVec.toNatInt modrm)
  if (((Sail.BitVec.extractLsb modrm 7 6) != 0b11#2) : Bool)
  then do
    (pure (((opcode == 0xD9#8) && (reg == 1)) || (((opcode == 0xDB#8) && ((reg == 4) || (reg == 6))) || (((opcode == 0xDD#8) && (reg == 5)) || ((! (← readReg has_sse3)) && ((reg == 1) && ((opcode == 0xDB#8) || ((opcode == 0xDD#8) || (opcode == 0xDF#8)))))))))
  else
    (match opcode with
    | 0xD9 =>
      (pure (((209 ≤b m) && (m ≤b 215)) || ((m == 226) || ((m == 227) || ((m == 230) || ((m == 231) || (m == 239)))))))
    | 0xDA => (pure ((reg ≥b 4) && (m != 233)))
    | 0xDB => (pure (((229 ≤b m) && (m ≤b 231)) || (reg == 7)))
    | 0xDD => (pure (reg ≥b 6))
    | 0xDE => (pure ((reg == 3) && (m != 217)))
    | 0xDF => (pure (((reg == 4) && (m != 224)) || (reg == 7)))
    | _ => (pure false))

def x87_check_store_address (opcode : (BitVec 8)) (modrm : (BitVec 8)) (operand : RM) (pfx : Prefixes) : SailM Unit := do
  match operand with
  | .RM_reg _ => (pure ())
  | .RM_mem m =>
    (do
      let reg := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
      let size : Int :=
        match opcode with
        | 0xD9 =>
          (if (((reg == 2) || (reg == 3)) : Bool)
          then 4
          else 0)
        | 0xDD =>
          (if (((1 ≤b reg) && (reg ≤b 3)) : Bool)
          then 8
          else 0)
        | 0xDB =>
          (if (((1 ≤b reg) && (reg ≤b 3)) : Bool)
          then 4
          else
            (if ((reg == 7) : Bool)
            then 10
            else 0))
        | 0xDF =>
          (if (((1 ≤b reg) && (reg ≤b 3)) : Bool)
          then 2
          else
            (if ((reg == 7) : Bool)
            then 8
            else
              (if ((reg == 6) : Bool)
              then 10
              else 0)))
        | _ => 0
      if ((size == 10) : Bool)
      then
        (do
          let hi ← do (pure (next_mem_field m (← (get_address_size pfx)) 8))
          (check_crossing_pages (← (seg_linear_write m 8)) 8 PT_Write)
          (check_crossing_pages (← (seg_linear_write hi 2)) 2 PT_Write))
      else
        (do
          if ((size != 0) : Bool)
          then (check_crossing_pages (← (seg_linear_write m size)) size PT_Write)
          else (pure ())))

def dispatch_x87 (encoded_opcode : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let encoded_modrm ← do (fetch 1)
  let (opcode, modrm) : (byte × byte) :=
    match (encoded_opcode, (Sail.BitVec.extractLsb encoded_modrm 7 3)) with
    | (0xDC, 0b11010) => (0xD8#8, encoded_modrm)
    | (0xDC, 0b11011) => (0xD8#8, encoded_modrm)
    | (0xDD, 0b11001) => (0xD9#8, encoded_modrm)
    | (0xDE, 0b11010) => (0xD8#8, (encoded_modrm ||| 0x08#8))
    | (0xDF, 0b11010) => (0xDD#8, (encoded_modrm ||| 0x08#8))
    | (0xDF, 0b11001) => (0xD9#8, encoded_modrm)
    | (0xDF, 0b11011) => (0xDD#8, encoded_modrm)
    | _ => (encoded_opcode, encoded_modrm)
  let operand ← (( do
    match (← (modrm_rm modrm pfx)) with
    | .RM_mem m =>
      (do
        let first ← do (pure { m with addr := ← (fixup_addr m.addr) })
        writeReg rip_rel_pending false
        (pure (RM_mem first)))
    | reg => (pure reg) ) : SailM RM )
  let op : Nat := (BitVec.toNatInt opcode)
  (check_cr0_x87 ())
  if ((← (x87_undefined opcode modrm)) : Bool)
  then (raise_UD ())
  else (pure ())
  let kind := (x87_class encoded_opcode encoded_modrm)
  if ((bne kind X87_NoWait) : Bool)
  then (check_pending_x87 ())
  else (pure ())
  if (((← readReg vendor) == Vendor_AMD) : Bool)
  then (x87_check_store_address opcode modrm operand pfx)
  else (pure ())
  let _ ← do (__take_x87_flags ())
  let saved_sw ← do readReg x87_sw
  writeReg x87_stack_faulted false
  let completed ← (( do
    sailTryCatch ((do
        match op with
        | 216 => (dispatch_x87_d8 modrm operand pfx)
        | 217 => (dispatch_x87_d9 modrm operand pfx)
        | 218 => (dispatch_x87_da modrm operand pfx)
        | 219 => (dispatch_x87_db modrm operand pfx)
        | 220 => (dispatch_x87_dc modrm operand pfx)
        | 221 => (dispatch_x87_dd modrm operand pfx)
        | 222 => (dispatch_x87_de modrm operand pfx)
        | 223 => (dispatch_x87_df modrm operand pfx)
        | _ => (raise_UD ())
        (pure true))) (fun the_exception => 
      match the_exception with
        | .X87Unmasked () => (pure false)
        | e =>
          (do
            if ((kind == X87_Operation) : Bool)
            then writeReg x87_sw saved_sw
            else (pure ())
            sailThrow (e))) ) : SailM Bool )
  if (completed : Bool)
  then (x87_finish_cc opcode modrm)
  else (pure ())
  let flags ← do (__take_x87_flags ())
  let unmasked_flags ← do
    (pure (is_nonzero
        ((Sail.BitVec.extractLsb flags 5 0) &&& (Complement.complement
            (Sail.BitVec.extractLsb (← readReg x87_cw) 5 0)))))
  if ((completed && (! (← readReg x87_stack_faulted))) : Bool)
  then
    (do
      let summary : word := ((sign_extend (m := 16) unmasked_flags) &&& 0x8080#16)
      writeReg x87_sw ((← readReg x87_sw) ||| (flags ||| summary)))
  else (pure ())
  if ((← (x87_stack_control encoded_opcode encoded_modrm)) : Bool)
  then (x87_forget_last ())
  else
    (do
      if ((kind == X87_Operation) : Bool)
      then
        (do
          let unmasked ← do
            (pure ((! completed) || ((! (← readReg x87_stack_faulted)) && (unmasked_flags == 1#1))))
          (x87_record_last encoded_opcode encoded_modrm operand unmasked))
      else (pure ()))
  writeReg x87_mmx_last false

