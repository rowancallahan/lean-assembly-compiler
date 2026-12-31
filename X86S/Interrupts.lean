import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.VmxTypes
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.Paging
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

def undefined_IDTGate (_ : Unit) : SailM IDTGate := do
  (pure { gate_offset := ← (undefined_bitvector 64)
          gate_sel := ← (undefined_bitvector 16)
          gate_ist := ← (undefined_range 0 7)
          gate_type := ← (undefined_bitvector 4)
          gate_dpl := ← (undefined_range 0 3)
          gate_present := ← (undefined_bool ())
          gate_s := ← (undefined_bitvector 1) })

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def classify_exception (vec : Nat) : ExceptionClass :=
  if (((vec == 0) || ((vec == 10) || ((vec == 11) || ((vec == 12) || (vec == 13))))) : Bool)
  then EC_Contributory
  else
    (if ((vec == 14) : Bool)
    then EC_PageFault
    else EC_Benign)

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def is_fault_class (vec : Nat) : Bool :=
  ((vec == 0) || ((vec == 5) || ((vec == 6) || ((vec == 7) || ((vec == 10) || ((vec == 11) || ((vec == 12) || ((vec == 13) || ((vec == 14) || ((vec == 16) || ((vec == 17) || ((vec == 19) || ((vec == 20) || (vec == 21))))))))))))))

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def read_idt_gate (vec : Nat) : SailM IDTGate := do
  let vec_offset : qword := (to_bits (l := 64) (vec *i 16))
  let base ← (( do (pure ((← readReg IDTR_base) + vec_offset)) ) : SailM qword )
  let lo ← (( do (read_mem_implicit (n := 64) base) ) : SailM qword )
  let hi ← (( do (read_mem_implicit (n := 64) (BitVec.addInt base 8)) ) : SailM qword )
  let offset_lo : word := (Sail.BitVec.extractLsb lo 15 0)
  let offset_mid : word := (Sail.BitVec.extractLsb lo 63 48)
  let offset_hi : dword := (Sail.BitVec.extractLsb hi 31 0)
  let offset : qword :=
    ((zero_extend (m := (64 -i (16 +i 16))) offset_hi) +++ (offset_mid +++ offset_lo))
  let sel : word := (Sail.BitVec.extractLsb lo 31 16)
  let ist : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb lo 34 32))
  let gtype : (BitVec 4) := (Sail.BitVec.extractLsb lo 43 40)
  let dpl : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb lo 46 45))
  let present : Bool := ((BitVec.access lo 47) == 1#1)
  (pure { gate_offset := offset
          gate_sel := sel
          gate_ist := ist
          gate_type := gtype
          gate_dpl := dpl
          gate_present := present
          gate_s := (BitVec.access lo 44) })

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def has_error_code (vec : Nat) : Bool :=
  ((vec == EXN_DF) || ((vec == EXN_TS) || ((vec == EXN_NP) || ((vec == EXN_SS) || ((vec == EXN_GP) || ((vec == EXN_PF) || (vec == EXN_AC)))))))

/-- Type quantifiers: n : Nat, 8 ≤ n ∧ n ≤ 64 -/
def push_to_stack {n : _} (sp : (BitVec 64)) (value : (BitVec n)) : SailM (BitVec 64) := do
  let new_sp := (BitVec.subInt sp (Int.tdiv n 8))
  (write_mem_linear (n := n) new_sp value)
  (pure new_sp)

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def read_idt_gate_32 (vec : Nat) : SailM IDTGate := do
  let vec_offset : qword := (to_bits (l := 64) (vec *i 8))
  let base ← (( do (pure ((← readReg IDTR_base) + vec_offset)) ) : SailM qword )
  let lo ← (( do (read_mem_implicit (n := 32) base) ) : SailM dword )
  let hi ← (( do (read_mem_implicit (n := 32) (BitVec.addInt base 4)) ) : SailM dword )
  let offset : dword := ((Sail.BitVec.extractLsb hi 31 16) +++ (Sail.BitVec.extractLsb lo 15 0))
  let sel : word := (Sail.BitVec.extractLsb lo 31 16)
  let gtype : (BitVec 4) := (Sail.BitVec.extractLsb hi 11 8)
  let dpl : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb hi 14 13))
  let present : Bool := ((BitVec.access hi 15) == 1#1)
  (pure { gate_offset := (zero_extend (m := 64) offset)
          gate_sel := sel
          gate_ist := 0
          gate_type := gtype
          gate_dpl := dpl
          gate_present := present
          gate_s := (BitVec.access hi 12) })

/-- Type quantifiers: level : Nat, 0 ≤ level ∧ level ≤ 3 -/
def check_legacy_idt_gate (gate : IDTGate) (kind : EventKind) (level : Nat) (idt_err : (BitVec 32)) (ext : (BitVec 32)) : SailM Unit := do
  if (((gate.gate_s == 1#1) || ((gate.gate_type != 0x5#4) && ((gate.gate_type != 0x6#4) && ((gate.gate_type != 0x7#4) && ((gate.gate_type != 0xE#4) && (gate.gate_type != 0xF#4)))))) : Bool)
  then (raise_GP idt_err)
  else (pure ())
  if (((kind == EV_SoftwareInt) && ((gate.gate_dpl <b level) : Bool)) : Bool)
  then (raise_GP idt_err)
  else (pure ())
  if ((! gate.gate_present) : Bool)
  then sailThrow ((Fault (EXN_NP, idt_err)))
  else (pure ())
  if ((gate.gate_type == 0x5#4) : Bool)
  then
    (do
      (check_task_gate_target gate.gate_sel ext)
      (raise_GP idt_err))
  else (pure ())

def read_tss_esp0_32 (_ : Unit) : SailM ((BitVec 32) × (BitVec 16)) := do
  let esp0 ← (( do (read_mem_implicit (n := 32) (BitVec.addInt (← readReg TR_base) 4)) ) : SailM
    dword )
  let ss0 ← (( do (read_mem_implicit (n := 16) (BitVec.addInt (← readReg TR_base) 8)) ) : SailM
    word )
  (pure (esp0, ss0))

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def deliver_exception_vm86 (vec : Nat) (err_code : (BitVec 32)) (kind : EventKind) : SailM Unit := do
  let old_ip ← (( do
    match (← readReg sw_return_rip) with
    | .some ip => (pure ip)
    | none => readReg RIP ) : SailM qword )
  writeReg sw_return_rip none
  let ext : dword :=
    if ((kind == EV_SoftwareInt) : Bool)
    then 0x00000000#32
    else 0x00000001#32
  let idt_err : dword := ((to_bits (l := 32) ((vec *i 8) +i 2)) ||| ext)
  if ((((vec *i 8) +i 7) >b (BitVec.toNatInt (← readReg IDTR_limit))) : Bool)
  then (raise_GP idt_err)
  else (pure ())
  let gate ← do (read_idt_gate_32 vec)
  (check_legacy_idt_gate gate kind 3 idt_err ext)
  let cs_err := ((selector_error_code gate.gate_sel) ||| ext)
  if (((Sail.BitVec.extractLsb gate.gate_sel 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then (raise_GP ext)
  else (pure ())
  if ((! (← (descriptor_in_bounds gate.gate_sel))) : Bool)
  then (raise_GP cs_err)
  else (pure ())
  let code_desc ← do (read_descriptor gate.gate_sel)
  let invalid_handler :=
    (((BitVec.access code_desc.seg_type 2) == 1#1) || ((code_desc.seg_dpl != 0) : Bool))
  if (((code_desc.seg_s == 0#1) || (((BitVec.access code_desc.seg_type 3) == 0#1) || (invalid_handler && (((← readReg vendor) == Vendor_AMD) || (code_desc.seg_present == 1#1))))) : Bool)
  then (raise_GP cs_err)
  else (pure ())
  if ((code_desc.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_NP, cs_err)))
  else (pure ())
  let is_32bit := ((BitVec.access gate.gate_type 3) == 1#1)
  let target :=
    if (is_32bit : Bool)
    then gate.gate_offset
    else (zero_extend (m := 64) (Sail.BitVec.extractLsb gate.gate_offset 15 0))
  if (((BitVec.toNatInt target) >b (BitVec.toNatInt code_desc.seg_limit)) : Bool)
  then (raise_GP ext)
  else (pure ())
  if (((BitVec.toNatInt (← readReg TR_limit)) <b 9) : Bool)
  then sailThrow ((Fault (EXN_TS, ((selector_error_code (← readReg TR)) ||| ext))))
  else (pure ())
  let (esp0, ss0) ← do (read_tss_esp0_32 ())
  let ss_err := ((selector_error_code ss0) ||| ext)
  if (((Sail.BitVec.extractLsb ss0 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then sailThrow ((Fault (EXN_TS, ext)))
  else (pure ())
  let stack_desc ← (( do
    sailTryCatch ((read_descriptor ss0)) (fun the_exception => 
      match the_exception with
        | .Fault (v, e) =>
          (do
            if ((v == EXN_GP) : Bool)
            then sailThrow ((Fault (EXN_TS, (e ||| ext))))
            else sailThrow ((Fault (v, e)))
            throw Error.Exit)
        | e => sailThrow (e)) ) : SailM SegDescCache )
  if ((((Sail.BitVec.extractLsb ss0 1 0) != 0b00#2) || (((stack_desc.seg_dpl != 0) || ((stack_desc.seg_s == 0#1) || (((BitVec.access
                 stack_desc.seg_type 3) == 1#1) || ((BitVec.access stack_desc.seg_type 1) == 0#1)))) : Bool)) : Bool)
  then sailThrow ((Fault (EXN_TS, ss_err)))
  else (pure ())
  if ((stack_desc.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_SS, ss_err)))
  else (pure ())
  let with_error := ((kind == EV_Exception) && (has_error_code vec))
  let frame_bytes :=
    ((if (is_32bit : Bool)
      then 4
      else 2) *i (if (with_error : Bool)
      then 10
      else 9))
  let sas : Int :=
    if ((stack_desc.seg_db == 1#1) : Bool)
    then 32
    else 16
  let sp := (Sail.BitVec.extractLsb esp0 (sas -i 1) 0)
  let bottom := (BitVec.subInt sp frame_bytes)
  let top : Nat := ((BitVec.toNatInt (BitVec.subInt sp 1)) +i 1)
  let outside_limit : Bool :=
    if (((BitVec.access stack_desc.seg_type 2) == 1#1) : Bool)
    then ((top -i frame_bytes) ≤b (BitVec.toNatInt stack_desc.seg_limit))
    else ((top -i 1) >b (BitVec.toNatInt stack_desc.seg_limit))
  if (((top <b frame_bytes) || outside_limit) : Bool)
  then sailThrow ((Fault (EXN_SS, ss_err)))
  else (pure ())
  let flags ← do (read_rflags ())
  let old_sp ← (( do (read_gpr (os := 32) RSP) ) : SailM dword )
  let addr : qword := (BitVec.addInt stack_desc.seg_base top)
  let accessed_code := code_desc
  let accessed_stack := stack_desc
  writeReg cur_cpl 0
  let (accessed_code, accessed_stack) ← (( do
    sailTryCatch ((do
        let accessed_code ← (access_segment_descriptor gate.gate_sel code_desc)
        let accessed_stack ← (access_segment_descriptor ss0 stack_desc)
        let addr ← (( do
          let loop_j_lower := 0
          let loop_j_upper := 4
          let mut loop_vars := addr
          for j in [loop_j_lower:loop_j_upper:1]i do
            let addr := loop_vars
            loop_vars ← do
              let i : segreg_idx :=
                match j with
                | 0 => GS
                | 1 => FS
                | 2 => DS
                | 3 => ES
                | _ => SS
              if (is_32bit : Bool)
              then
                (do
                  (push_to_stack (n := 32) addr (zero_extend (m := 32) (← (read_segreg i)))))
              else
                (do
                  (push_to_stack (n := 16) addr (← (read_segreg i))))
          (pure loop_vars) ) : SailM (BitVec 64) )
        if (is_32bit : Bool)
        then
          (do
            let addr ← (push_to_stack (n := 32) addr old_sp)
            let addr ←
              (push_to_stack (n := ((31 -i 0) +i 1)) addr (Sail.BitVec.extractLsb flags 31 0))
            let addr ←
              (push_to_stack (n := 32) addr (zero_extend (m := 32) (← (read_segreg CS))))
            let addr ←
              (push_to_stack (n := ((31 -i 0) +i 1)) addr (Sail.BitVec.extractLsb old_ip 31 0))
            if (with_error : Bool)
            then
              (do
                let addr ← (push_to_stack (n := 32) addr err_code)
                (pure ()))
            else (pure ()))
        else
          (do
            let addr ←
              (push_to_stack (n := ((15 -i 0) +i 1)) addr (Sail.BitVec.extractLsb old_sp 15 0))
            let addr ←
              (push_to_stack (n := ((15 -i 0) +i 1)) addr (Sail.BitVec.extractLsb flags 15 0))
            let addr ← (push_to_stack (n := 16) addr (← (read_segreg CS)))
            let addr ←
              (push_to_stack (n := ((15 -i 0) +i 1)) addr (Sail.BitVec.extractLsb old_ip 15 0))
            if (with_error : Bool)
            then
              (do
                let addr ←
                  (push_to_stack (n := ((15 -i 0) +i 1)) addr (Sail.BitVec.extractLsb err_code 15 0))
                (pure ()))
            else (pure ()))
        (pure (accessed_code, accessed_stack)))) (fun the_exception => 
      match the_exception with
        | .Fault (v, e) =>
          (do
            writeReg cur_cpl 3
            sailThrow ((Fault (v, e))))
        | e => sailThrow (e)) ) : SailM (SegDescCache × SegDescCache) )
  writeReg sw_return_rip none
  writeReg cur_mode ProtectedMode
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS accessed_code)
  writeReg SegCache (vectorUpdate (← readReg SegCache) SS accessed_stack)
  (write_segreg CS (gate.gate_sel &&& 0xFFFC#16))
  (write_segreg SS ss0)
  (write_gpr (os := (((sas -i 1) -i 0) +i 1)) RSP bottom)
  let loop_j_lower := 0
  let loop_j_upper := 3
  let mut loop_vars_1 := ()
  for j in [loop_j_lower:loop_j_upper:1]i do
    let () := loop_vars_1
    loop_vars_1 ← do
      let i : segreg_idx :=
        match j with
        | 0 => ES
        | 1 => DS
        | 2 => FS
        | _ => GS
      (write_segreg i 0x0000#16)
      writeReg SegCache (vectorUpdate (← readReg SegCache) i
        { (default_seg_desc_cache ()) with seg_present := 0#1, seg_limit := (zeros (n := 32)) })
  (pure loop_vars_1)
  writeReg RIP target
  if (((gate.gate_type == 0xE#4) || (gate.gate_type == 0x6#4)) : Bool)
  then writeReg IF_flag 0#1
  else (pure ())
  writeReg TF 0#1
  writeReg NT 0#1
  writeReg RF 0#1

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def deliver_exception_inner_32 (vec : Nat) (err_code : (BitVec 32)) (kind : EventKind) : SailM Unit := do
  let old_eip ← (( do
    match (← readReg sw_return_rip) with
    | .some addr => (pure (Sail.BitVec.extractLsb addr 31 0))
    | none => (pure (Sail.BitVec.extractLsb (← readReg RIP) 31 0)) ) : SailM dword )
  writeReg sw_return_rip none
  let old_cs ← do (read_segreg CS)
  let old_eflags ← do (pure (Sail.BitVec.extractLsb (← (read_rflags ())) 31 0))
  let old_esp ← (( do (read_gpr (os := 32) RSP) ) : SailM dword )
  let old_ss ← do (read_segreg SS)
  let old_cpl ← do readReg cur_cpl
  let ext : dword :=
    if ((kind == EV_SoftwareInt) : Bool)
    then 0x00000000#32
    else 0x00000001#32
  let idt_err : dword := ((to_bits (l := 32) ((vec *i 8) +i 2)) ||| ext)
  if ((((vec *i 8) +i 7) >b (BitVec.toNatInt (← readReg IDTR_limit))) : Bool)
  then sailThrow ((Fault (EXN_GP, idt_err)))
  else (pure ())
  let gate ← do (read_idt_gate_32 vec)
  (check_legacy_idt_gate gate kind old_cpl idt_err ext)
  let cs_err := ((selector_error_code gate.gate_sel) ||| ext)
  if (((Sail.BitVec.extractLsb gate.gate_sel 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then (raise_GP ext)
  else (pure ())
  if ((! (← (descriptor_in_bounds gate.gate_sel))) : Bool)
  then (raise_GP cs_err)
  else (pure ())
  let target ← do (read_descriptor gate.gate_sel)
  if (((target.seg_s == 0#1) || (((BitVec.access target.seg_type 3) == 0#1) || ((target.seg_dpl >b old_cpl) : Bool))) : Bool)
  then (raise_GP cs_err)
  else (pure ())
  if ((target.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_NP, cs_err)))
  else (pure ())
  let width : Int :=
    if (((BitVec.access gate.gate_type 3) == 1#1) : Bool)
    then 32
    else 16
  let offset : qword :=
    (zero_extend (m := 64) (Sail.BitVec.extractLsb gate.gate_offset (width -i 1) 0))
  let inward : Bool :=
    (((BitVec.access target.seg_type 2) == 0#1) && ((target.seg_dpl <b old_cpl) : Bool))
  let level : cpl_t :=
    if (inward : Bool)
    then target.seg_dpl
    else old_cpl
  let stack_desc ← do (pure (GetElem?.getElem! (← readReg SegCache) SS))
  let stack_sel := old_ss
  let stack_sp : qword := (zero_extend (m := 64) old_esp)
  let (stack_desc, stack_sel, stack_sp) ← (( do
    if (inward : Bool)
    then
      (do
        let (new_sp, new_ss) ← do (read_privilege_stack level)
        let stack_desc ← (validate_privilege_stack new_ss level)
        let stack_sel : (BitVec 16) := new_ss
        let stack_sp : qword := new_sp
        (pure (stack_desc, stack_sel, stack_sp)))
    else (pure (stack_desc, stack_sel, stack_sp)) ) : SailM
    (SegDescCache × (BitVec 16) × (BitVec 64)) )
  let frame : (Vector dword 6) :=
    #v[0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32]
  let first : Int :=
    if (((kind == EV_Exception) && (has_error_code vec)) : Bool)
    then 1
    else 0
  let frame : (Vector dword 6) := (vectorUpdate frame 0 err_code)
  let frame : (Vector dword 6) := (vectorUpdate frame first old_eip)
  let frame : (Vector dword 6) := (vectorUpdate frame (first +i 1) (zero_extend (m := 32) old_cs))
  let frame : (Vector dword 6) := (vectorUpdate frame (first +i 2) old_eflags)
  let frame : (Vector (BitVec 32) 6) :=
    if (inward : Bool)
    then
      (let frame : (Vector dword 6) := (vectorUpdate frame (first +i 3) old_esp)
      (vectorUpdate frame (first +i 4) (zero_extend (m := 32) old_ss)))
    else frame
  let count : Nat :=
    (first +i (if (inward : Bool)
      then 5
      else 3))
  let new_sp ← do
    (write_legacy_frame stack_desc stack_sp frame count 0 width level
      (if (inward : Bool)
      then (selector_error_code stack_sel)
      else 0x00000000#32))
  if (((BitVec.toNatInt offset) >b (BitVec.toNatInt target.seg_limit)) : Bool)
  then (raise_GP ext)
  else (pure ())
  let accessed_target ← do (access_segment_descriptor gate.gate_sel target)
  if (inward : Bool)
  then
    (do
      let accessed_stack ← do (access_segment_descriptor stack_sel stack_desc)
      (write_segreg SS stack_sel)
      writeReg SegCache (vectorUpdate (← readReg SegCache) SS accessed_stack))
  else (pure ())
  let sas ← do (stack_addr_size ())
  (write_gpr (os := (((sas -i 1) -i 0) +i 1)) RSP (Sail.BitVec.extractLsb new_sp (sas -i 1) 0))
  writeReg cur_cpl level
  (write_segreg CS
    ((gate.gate_sel &&& 0xFFFC#16) ||| (zero_extend (m := 16) (to_bits (l := 2) level))))
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS accessed_target)
  writeReg RIP offset
  if (((gate.gate_type == 0xE#4) || (gate.gate_type == 0x6#4)) : Bool)
  then writeReg IF_flag 0#1
  else (pure ())
  writeReg TF 0#1
  writeReg NT 0#1
  writeReg RF 0#1

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def deliver_exception_real (vec : Nat) : SailM Unit := do
  let old_ip ← (( do
    match (← readReg sw_return_rip) with
    | .some addr => (pure (Sail.BitVec.extractLsb addr 15 0))
    | none => (pure (Sail.BitVec.extractLsb (← readReg RIP) 15 0)) ) : SailM word )
  writeReg sw_return_rip none
  let old_cs ← (( do (read_segreg CS) ) : SailM word )
  let old_flags ← (( do (pure (Sail.BitVec.extractLsb (← (read_rflags ())) 15 0)) ) : SailM word
    )
  if ((((vec *i 4) +i 3) >b (BitVec.toNatInt (← readReg IDTR_limit))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let ivt_addr ← (( do (pure ((← readReg IDTR_base) + (to_bits (l := 64) (vec *i 4)))) ) : SailM
    qword )
  let new_ip ← (( do (phys_read (n := 16) ivt_addr) ) : SailM word )
  let new_cs ← (( do (phys_read (n := 16) (BitVec.addInt ivt_addr 2)) ) : SailM word )
  (push (n := 16) old_flags)
  (push (n := 16) old_cs)
  (push (n := 16) old_ip)
  (load_segment_register CS new_cs)
  writeReg RIP (zero_extend (m := 64) new_ip)
  writeReg IF_flag 0#1
  writeReg TF 0#1
  writeReg AC_flag 0#1
  writeReg RF 0#1

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def deliver_exception_ia32e (vec : Nat) (err_code : (BitVec 32)) (kind : EventKind) : SailM Unit := do
  let old_rip ← (( do
    match (← readReg sw_return_rip) with
    | .some addr => (pure addr)
    | none => readReg RIP ) : SailM qword )
  writeReg sw_return_rip none
  let old_cs ← (( do (read_segreg CS) ) : SailM word )
  let old_rflags ← (( do (read_rflags ()) ) : SailM qword )
  let old_rsp ← (( do (read_gpr (os := 64) RSP) ) : SailM qword )
  let old_ss ← (( do (read_segreg SS) ) : SailM word )
  let old_cpl ← (( do readReg cur_cpl ) : SailM cpl_t )
  let ext : dword :=
    if ((kind == EV_SoftwareInt) : Bool)
    then 0x00000000#32
    else 0x00000001#32
  let idt_err : dword := ((to_bits (l := 32) ((vec *i 8) +i 2)) ||| ext)
  if ((((vec *i 16) +i 15) >b (BitVec.toNatInt (← readReg IDTR_limit))) : Bool)
  then (raise_GP idt_err)
  else (pure ())
  let gate ← do (read_idt_gate vec)
  if (((gate.gate_s == 1#1) || ((gate.gate_type != 0xE#4) && (gate.gate_type != 0xF#4))) : Bool)
  then (raise_GP idt_err)
  else (pure ())
  if (((kind == EV_SoftwareInt) && ((gate.gate_dpl <b old_cpl) : Bool)) : Bool)
  then (raise_GP idt_err)
  else (pure ())
  if ((! gate.gate_present) : Bool)
  then sailThrow ((Fault (EXN_NP, idt_err)))
  else (pure ())
  let cs_err := ((selector_error_code gate.gate_sel) ||| ext)
  if (((Sail.BitVec.extractLsb gate.gate_sel 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then (raise_GP ext)
  else (pure ())
  if ((! (← (descriptor_in_bounds gate.gate_sel))) : Bool)
  then (raise_GP cs_err)
  else (pure ())
  let target ← do (read_descriptor gate.gate_sel)
  if (((target.seg_s == 0#1) || (((BitVec.access target.seg_type 3) == 0#1) || ((target.seg_l == 0#1) || ((target.seg_db == 1#1) || ((target.seg_dpl >b old_cpl) : Bool))))) : Bool)
  then (raise_GP cs_err)
  else (pure ())
  if ((target.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_NP, cs_err)))
  else (pure ())
  let inward := (((BitVec.access target.seg_type 2) == 0#1) && ((target.seg_dpl <b old_cpl) : Bool))
  let level : cpl_t :=
    if (inward : Bool)
    then target.seg_dpl
    else old_cpl
  let new_rsp : qword := old_rsp
  let new_rsp ← (( do
    if ((inward || ((gate.gate_ist != 0) : Bool)) : Bool)
    then
      (do
        let offset :=
          if ((gate.gate_ist == 0) : Bool)
          then (4 +i (8 *i level))
          else (28 +i (8 *i gate.gate_ist))
        if (((offset +i 7) >b (BitVec.toNatInt (← readReg TR_limit))) : Bool)
        then sailThrow ((Fault (EXN_TS, ((selector_error_code (← readReg TR)) ||| ext))))
        else (pure ())
        (read_mem_implicit (n := 64) ((← readReg TR_base) + (to_bits (l := 64) offset))))
    else (pure new_rsp) ) : SailM (BitVec 64) )
  if ((! (← (is_canonical_linear new_rsp))) : Bool)
  then sailThrow ((Fault (EXN_SS, ext)))
  else (pure ())
  if ((! (← (is_canonical_linear gate.gate_offset))) : Bool)
  then (raise_GP ext)
  else (pure ())
  let frame_bottom : qword :=
    (BitVec.subInt (new_rsp &&& 0xFFFFFFFFFFFFFFF0#64)
      (if (((kind == EV_Exception) && (has_error_code vec)) : Bool)
      then 48
      else 40))
  if ((! (← (is_canonical_linear frame_bottom))) : Bool)
  then sailThrow ((Fault (EXN_SS, ext)))
  else (pure ())
  let code ← do (access_segment_descriptor gate.gate_sel target)
  writeReg cur_cpl level
  let new_rsp : qword := (new_rsp &&& 0xFFFFFFFFFFFFFFF0#64)
  let new_rsp ← (push_to_stack (n := 64) new_rsp (zero_extend (m := 64) old_ss))
  let new_rsp ← (push_to_stack (n := 64) new_rsp old_rsp)
  let new_rsp ← (push_to_stack (n := 64) new_rsp old_rflags)
  let new_rsp ← (push_to_stack (n := 64) new_rsp (zero_extend (m := 64) old_cs))
  let new_rsp ← (push_to_stack (n := 64) new_rsp old_rip)
  let new_rsp ← (( do
    if (((kind == EV_Exception) && (has_error_code vec)) : Bool)
    then
      (do
        (push_to_stack (n := 64) new_rsp (zero_extend (m := 64) err_code)))
    else (pure new_rsp) ) : SailM (BitVec 64) )
  (write_gpr (os := 64) RSP new_rsp)
  if (inward : Bool)
  then
    (do
      (write_segreg SS (to_bits (l := 16) level))
      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
        { (default_seg_desc_cache ()) with seg_dpl := level }))
  else (pure ())
  (write_segreg CS ((gate.gate_sel &&& 0xFFFC#16) ||| (to_bits (l := 16) level)))
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS code)
  writeReg cur_mode LongMode
  writeReg RIP gate.gate_offset
  if ((gate.gate_type == 0xE#4) : Bool)
  then writeReg IF_flag 0#1
  else (pure ())
  writeReg TF 0#1
  writeReg NT 0#1
  writeReg RF 0#1

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def deliver_exception_inner (vec : Nat) (err_code : (BitVec 32)) (kind : EventKind) : SailM Unit := do
  if (((← readReg cur_mode) == RealMode) : Bool)
  then (deliver_exception_real vec)
  else
    (do
      if (((← readReg cur_mode) == Virtual8086Mode) : Bool)
      then (deliver_exception_vm86 vec err_code kind)
      else
        (do
          if (((BitVec.access (← readReg EFER) 10) != 1#1) : Bool)
          then (deliver_exception_inner_32 vec err_code kind)
          else (deliver_exception_ia32e vec err_code kind)))

/-- Type quantifiers: vec : Nat, fuel : Nat, 0 ≤ fuel, 0 ≤ vec ∧ vec ≤ 255 -/
def deliver_exception_fuel (fuel : Nat) (vec : Nat) (err_code : (BitVec 32)) (kind : EventKind) : SailM Unit := do
  writeReg event_delivered true
  writeReg ss_shadow 0
  writeReg sti_shadow 0
  if (((kind == EV_Exception) && (is_fault_class vec)) : Bool)
  then writeReg RF 1#1
  else (pure ())
  let typ ← (( do
    match (← readReg next_event_type) with
    | .some t => (pure t)
    | none =>
      (if ((kind == EV_ExternalInt) : Bool)
      then (pure 0b000#3)
      else
        (if ((kind == EV_SoftwareInt) : Bool)
        then (pure 0b100#3)
        else (pure 0b011#3))) ) : SailM (BitVec 3) )
  let injected ← do readReg next_event_injected
  writeReg next_event_type none
  writeReg next_event_injected false
  let has_ec ← (( do
    (pure ((typ == 0b011#3) && ((has_error_code vec) && ((BitVec.access (← readReg CR0) 0) == 1#1))))
    ) : SailM Bool )
  if (((← readReg in_vmx_non_root) && ((vec ≤b 31) && ((! injected) && ((typ == 0b011#3) || ((typ == 0b101#3) || (typ == 0b110#3)))))) : Bool)
  then
    (do
      let bit ← (( do (pure ((BitVec.access (← readReg vmcs).exception_bitmap vec) == 1#1)) ) :
        SailM Bool )
      let exits ← (( do
        if ((vec == EXN_PF) : Bool)
        then
          (pure (bit == ((err_code &&& (← readReg vmcs).page_fault_error_mask) == (← readReg vmcs).page_fault_error_match)))
        else (pure bit) ) : SailM Bool )
      if (exits : Bool)
      then
        (do
          writeReg sw_return_rip none
          let qual ← (( do
            if ((vec == EXN_PF) : Bool)
            then
              (do
                let addr ← do readReg CR2
                writeReg CR2 (← readReg pf_prev_cr2)
                (pure addr))
            else
              (do
                if (((vec == EXN_DB) && (typ == 0b011#3)) : Bool)
                then
                  (do
                    writeReg DR6 (← readReg db_prev_dr6)
                    writeReg DR7 (← readReg db_prev_dr7)
                    readReg db_exit_qual)
                else (pure (zeros (n := 64)))) ) : SailM qword )
          writeReg vmcs { (← readReg vmcs) with exit_interruption_info := (0x80000000#32 ||| ((shiftl
                  (zero_extend (m := 32) typ) 8) ||| ((to_bits (l := 32) vec) ||| (if (has_ec : Bool)
                  then 0x00000800#32
                  else 0x00000000#32)))) }
          if (has_ec : Bool)
          then writeReg vmcs { (← readReg vmcs) with exit_interruption_errcode := err_code }
          else (pure ())
          writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← if ((typ == 0b011#3) : Bool)
            then (pure (zeros (n := ((31 -i 0) +i 1))))
            else
              (pure (Sail.BitVec.extractLsb ((← readReg decode_pos) - (← readReg insn_start)) 31
                  0)) }
          sailThrow ((VMExit (VMEXIT_EXCEPTION_NMI, qual))))
      else (pure ()))
  else (pure ())
  let second_class :=
    if ((kind == EV_Exception) : Bool)
    then (classify_exception vec)
    else EC_Benign
  let escalated ← (( do
    if (((← readReg exception_depth) ≥b 2) : Bool)
    then
      (do
        match second_class with
        | .EC_Benign => (pure ())
        | _ =>
          (do
            writeReg exception_depth 0
            if ((← readReg in_vmx_non_root) : Bool)
            then
              (do
                writeReg vectoring_info (zeros (n := 32))
                sailThrow ((VMExit (VMEXIT_TRIPLE_FAULT, 0x0000000000000000#64))))
            else sailThrow ((Fault (EXN_MC, 0x00000000#32))))
        (pure false))
    else
      (do
        if (((← readReg exception_depth) == 1) : Bool)
        then
          (do
            let escalate ← (( do
              match (← readReg delivering_exc_class) with
              | .EC_Contributory => (pure (second_class == EC_Contributory))
              | .EC_PageFault =>
                (pure ((second_class == EC_Contributory) || (second_class == EC_PageFault)))
              | .EC_Benign => (pure false) ) : SailM Bool )
            if (escalate : Bool)
            then
              (do
                writeReg exception_depth 2
                if ((fuel >b 0) : Bool)
                then (deliver_exception_fuel (fuel -i 1) EXN_DF 0x00000000#32 EV_Exception)
                else assert false "deliver_exception: nesting too deep"
                (pure true))
            else
              (do
                writeReg delivering_exc_class second_class
                (pure false)))
        else (pure false)) ) : SailM Bool )
  if ((! escalated) : Bool)
  then
    (do
      if (((← readReg exception_depth) == 0) : Bool)
      then
        (do
          writeReg exception_depth 1
          writeReg delivering_exc_class second_class)
      else (pure ())
      writeReg vectoring_info (0x80000000#32 ||| ((shiftl (zero_extend (m := 32) typ) 8) ||| ((to_bits
              (l := 32) vec) ||| (if (has_ec : Bool)
            then 0x00000800#32
            else 0x00000000#32))))
      writeReg vectoring_err err_code
      writeReg vectoring_len (← do
        if (injected : Bool)
        then (pure (← readReg vmcs).entry_instr_length)
        else
          (pure (Sail.BitVec.extractLsb ((← readReg decode_pos) - (← readReg insn_start)) 31 0)))
      let saved_cpl ← do readReg cur_cpl
      let icebp ← do
        (pure (((← readReg vendor) == Vendor_Intel) && ((kind == EV_Exception) && (vec == EXN_DB))))
      let retry_ip ← do
        if (icebp : Bool)
        then readReg sw_return_rip
        else (pure none)
      let delivered ← (( do
        sailTryCatch ((do
            (deliver_exception_inner vec err_code kind)
            writeReg vectoring_info (zeros (n := 32))
            (pure true))) (fun the_exception => 
          match the_exception with
            | .Fault (vec2, err2) =>
              (do
                writeReg cur_cpl saved_cpl
                writeReg sw_return_rip retry_ip
                if ((fuel >b 0) : Bool)
                then (deliver_exception_fuel (fuel -i 1) vec2 err2 EV_Exception)
                else assert false "deliver_exception: nesting too deep"
                (pure false))
            | e => sailThrow (e)) ) : SailM Bool )
      if (delivered : Bool)
      then writeReg exception_depth 0
      else (pure ()))
  else (pure ())
termination_by (let (fuel, _, _, _) := (fuel, vec, err_code, kind)
fuel).toNat

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def deliver_exception (vec : Nat) (err_code : (BitVec 32)) (kind : EventKind) : SailM Unit := do
  (deliver_exception_fuel 64 vec err_code kind)

