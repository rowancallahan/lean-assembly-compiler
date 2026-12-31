import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Regs
import X86S.Exceptions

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

/-- Type quantifiers: n : Nat, n > 0 -/
def read_mem_data {n : _} (addr : (BitVec 64)) : SailM (BitVec n) := do
  (read_mem_linear (n := n) addr PT_Read)

/-- Type quantifiers: nbytes : Int -/
def note_io_access (port : (BitVec 16)) (nbytes : Int) : SailM Unit := do
  if (((BitVec.access (← readReg CR4) 3) == 1#1) : Bool)
  then
    (do
      let loop_n_lower := 0
      let loop_n_upper := 3
      let mut loop_vars := ()
      for n in [loop_n_lower:loop_n_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          let rw ← (( do
            (pure (Sail.BitVec.extractLsb (← readReg DR7) (17 +i (4 *i n)) (16 +i (4 *i n)))) ) :
            SailM (BitVec 2) )
          let len_field ← (( do
            (pure (Sail.BitVec.extractLsb (← readReg DR7) (19 +i (4 *i n)) (18 +i (4 *i n)))) ) :
            SailM (BitVec 2) )
          let len : Nat :=
            match len_field with
            | 0b00 => 1
            | 0b01 => 2
            | 0b10 => 8
            | _ => 4
          let dr ← (( do
            match n with
            | 0 => readReg DR0
            | 1 => readReg DR1
            | 2 => readReg DR2
            | _ => readReg DR3 ) : SailM qword )
          let base : Int :=
            (BitVec.toNatInt (dr &&& (Complement.complement (to_bits (l := 64) (len -i 1)))))
          let p : Int := (BitVec.toNatInt port)
          if (((rw == 0b10#2) && ((p <b (base +i len)) && (base <b (p +i nbytes)))) : Bool)
          then (note_breakpoint_match n (len_field == 0b10#2))
          else (pure ())
      (pure loop_vars))
  else (pure ())

/-- Type quantifiers: n : Nat, n > 0 -/
def read_mem_implicit {n : _} (addr : (BitVec 64)) : SailM (BitVec n) := do
  (read_mem_linear (n := n) addr PT_Implicit)

def stack_addr_size (_ : Unit) : SailM Int := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then (pure 64)
  else
    (do
      if (((GetElem?.getElem! (← readReg SegCache) SS).seg_db == 1#1) : Bool)
      then (pure 32)
      else (pure 16))

/-- Type quantifiers: access_size : Int, seg : Nat, 0 ≤ seg ∧ seg ≤ 5 -/
def check_seg_limit (seg : Nat) (offset : (BitVec 64)) (access_size : Int) : SailM Unit := do
  (check_seg_access seg offset access_size Seg_Address)

/-- Type quantifiers: size : Int -/
def stack_linear (offset : (BitVec 64)) (size : Int) : SailM (BitVec 64) := do
  let linear ← do (pure ((← (get_seg_base SS)) + offset))
  if (((← readReg cur_mode) == LongMode) : Bool)
  then
    (do
      (check_canonical_range SS linear size)
      (pure linear))
  else
    (do
      (check_seg_limit SS offset size)
      (pure (zero_extend (m := 64) (Sail.BitVec.extractLsb linear 31 0))))

/-- Type quantifiers: size : Int, n : Nat, 8 ≤ n ∧ n ≤ 512 -/
def push_slot {n : _} (size : Int) (v : (BitVec n)) : SailM Unit := do
  let sas ← do (stack_addr_size ())
  let new_sp ← do (pure (BitVec.subInt (← (read_gpr (os := sas) RSP)) size))
  (write_mem_linear (n := n) (← (stack_linear (zero_extend (m := 64) new_sp) (Int.tdiv n 8))) v)
  (write_gpr (os := sas) RSP new_sp)

/-- Type quantifiers: n : Nat, 8 ≤ n ∧ n ≤ 512 -/
def push {n : _} (v : (BitVec n)) : SailM Unit := do
  (push_slot (n := n) (Int.tdiv n 8) v)

/-- Type quantifiers: size : Int, n : Nat, 8 ≤ n ∧ n ≤ 512 -/
def pop_slot {n : _} (size : Int) : SailM (BitVec n) := do
  let sas ← do (stack_addr_size ())
  let sp ← do (read_gpr (os := sas) RSP)
  let x ← (( do
    (read_mem_data (n := n) (← (stack_linear (zero_extend (m := 64) sp) (Int.tdiv n 8)))) ) :
    SailM (BitVec n) )
  (write_gpr (os := (Sail.BitVec.length sp)) RSP (BitVec.addInt sp size))
  (pure x)

/-- Type quantifiers: n : Nat, 8 ≤ n ∧ n ≤ 512 -/
def pop {n : _} : SailM (BitVec n) := do
  (pop_slot (n := n) (Int.tdiv n 8))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def pop_selector (os : Nat) : SailM (BitVec 16) := do
  if (((← readReg vendor) == Vendor_Intel) : Bool)
  then (pop_slot (n := 16) (Int.tdiv os 8))
  else (pure (Sail.BitVec.extractLsb (← (pop (n := os))) 15 0))

/-- Type quantifiers: idx : Nat, os : Nat, List.elem os [16, 32, 64], 0 ≤ idx ∧ idx ≤ 5 -/
def push_segreg (os : Nat) (idx : Nat) : SailM Unit := do
  let sel ← do (read_segreg idx)
  match os with
  | 16 => (push (n := 16) sel)
  | 32 =>
    (do
      if (((← readReg vendor) == Vendor_Intel) : Bool)
      then (push_slot (n := 16) 4 sel)
      else (push (n := 32) (zero_extend (m := 32) sel)))
  | _ => (push (n := 64) (zero_extend (m := 64) sel))

def descriptor_address (sel : (BitVec 16)) : SailM (BitVec 64) := do
  (pure ((← do
        if (((BitVec.access sel 2) == 1#1) : Bool)
        then readReg LDTR_base
        else readReg GDTR_base) + (zero_extend (m := 64) (sel &&& 0xFFF8#16))))

/-- Type quantifiers: size : Nat, List.elem size [8, 16] -/
def descriptor_bytes_in_bounds (sel : (BitVec 16)) (size : Nat) : SailM Bool := do
  let limit ← (( do
    if (((BitVec.access sel 2) == 1#1) : Bool)
    then readReg LDTR_limit
    else (pure (zero_extend (m := 32) (← readReg GDTR_limit))) ) : SailM dword )
  (pure ((((BitVec.access sel 2) == 0#1) || (← readReg LDTR_valid)) && (((((BitVec.toNatInt
              (sel &&& 0xFFF8#16)) +i size) -i 1) ≤b (BitVec.toNatInt limit)) : Bool)))

def descriptor_in_bounds (sel : (BitVec 16)) : SailM Bool := do
  (descriptor_bytes_in_bounds sel 8)

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 5 -/
def load_vm86_segment (idx : Nat) (selector : (BitVec 16)) : SailM Unit := do
  (write_segreg idx selector)
  writeReg SegCache (vectorUpdate (← readReg SegCache) idx
    { (default_seg_desc_cache ()) with seg_base := (shiftl (zero_extend (m := 64) selector) 4), seg_dpl := 3 })

def read_descriptor_entry (addr : (BitVec 64)) : SailM (BitVec 64) := do
  (note_data_access addr 8 false)
  (read_mem_implicit (n := 64) addr)

def write_descriptor_access (addr : (BitVec 64)) (set_bits : (BitVec 8)) : SailM Unit := do
  let paddr ← do (translate_addr (BitVec.addInt addr 5) PT_ImplicitWrite)
  if (((← readReg vendor) == Vendor_AMD) : Bool)
  then (note_data_access (BitVec.addInt addr 5) 1 true)
  else (note_data_access addr 8 true)
  (phys_set_bits_locked acc_implicit paddr set_bits)

def access_segment_descriptor (selector : (BitVec 16)) (desc : SegDescCache) : SailM SegDescCache := do
  if ((((Sail.BitVec.extractLsb selector 15 2) != (zeros (n := ((15 -i 2) +i 1)))) && ((desc.seg_s == 1#1) && ((BitVec.access
             desc.seg_type 0) == 0#1))) : Bool)
  then
    (do
      (write_descriptor_access (← (descriptor_address selector)) 0x01#8)
      (pure { desc with seg_type := (desc.seg_type ||| 0x1#4) }))
  else (pure desc)

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 5 -/
def null_segment (idx : Nat) : SailM Unit := do
  let old ← do (pure (GetElem?.getElem! (← readReg SegCache) idx))
  writeReg SegCache (vectorUpdate (← readReg SegCache) idx
    { old with seg_present := 0#1, seg_base := ← if ((← readReg cpu_null_selector_keeps_base) : Bool)
      then (pure old.seg_base)
      else (pure (zeros (n := 64))) })

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 5 -/
def load_segment_register (idx : Nat) (selector : (BitVec 16)) : SailM Unit := do
  match (← readReg cur_mode) with
  | .Virtual8086Mode => (load_vm86_segment idx selector)
  | .RealMode =>
    (do
      (write_segreg idx selector)
      writeReg SegCache (vectorUpdate (← readReg SegCache) idx
        { (GetElem?.getElem! (← readReg SegCache) idx) with seg_base := (shiftl
            (zero_extend (m := 64) selector) 4) }))
  | _ =>
    (do
      if (((idx != CS) && ((Sail.BitVec.extractLsb selector 15 2) == (zeros (n := ((15 -i 2) +i 1))))) : Bool)
      then
        (do
          (write_segreg idx selector)
          (null_segment idx))
      else
        (do
          if ((((BitVec.access selector 2) == 1#1) && (! (← readReg LDTR_valid))) : Bool)
          then sailThrow ((Fault (EXN_GP, (zero_extend (m := 32) (selector &&& 0xFFFC#16)))))
          else (pure ())
          let desc_addr ← do (descriptor_address selector)
          let desc_lo ← (( do (read_mem_implicit (n := 32) desc_addr) ) : SailM dword )
          let desc_hi ← (( do (read_mem_implicit (n := 32) (BitVec.addInt desc_addr 4)) ) : SailM
            dword )
          let desc ← do
            (access_segment_descriptor selector (parse_seg_descriptor desc_lo desc_hi))
          (write_segreg idx selector)
          writeReg SegCache (vectorUpdate (← readReg SegCache) idx desc)))

def selector_error_code (selector : (BitVec 16)) : (BitVec 32) :=
  (zero_extend (m := 32) (selector &&& 0xFFFC#16))

def undefined_SegAccess (_ : Unit) : SailM SegAccess := do
  (internal_pick [Seg_Address, Seg_Read, Seg_Write])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def SegAccess_of_num (arg_ : Nat) : SegAccess :=
  match arg_ with
  | 0 => Seg_Address
  | 1 => Seg_Read
  | _ => Seg_Write

def num_of_SegAccess (arg_ : SegAccess) : Int :=
  match arg_ with
  | .Seg_Address => 0
  | .Seg_Read => 1
  | .Seg_Write => 2

/-- Type quantifiers: bytes : Int, asz : Nat, List.elem asz [16, 32, 64] -/
def next_mem_field (m : MemRef) (asz : Nat) (bytes : Int) : MemRef :=
  let next : qword := (BitVec.addInt m.addr bytes)
  { m with addr := (zero_extend (m := 64) (Sail.BitVec.extractLsb next (asz -i 1) 0)) }

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def far_pointer_offset_size (os : Nat) : SailM Int := do
  if (((os == 64) && ((← readReg vendor) == Vendor_AMD)) : Bool)
  then (pure 32)
  else (pure os)

/-- Type quantifiers: asz : Nat, os : Nat, List.elem os [16, 32, 64], List.elem asz [16, 32, 64] -/
def read_far_pointer (os : Nat) (asz : Nat) (m : MemRef) : SailM ((BitVec 64) × (BitVec 16)) := do
  let first ← do (pure { m with addr := ← (fixup_addr m.addr) })
  writeReg rip_rel_pending false
  let offset ← (( do (read_mem_ref (n := os) first) ) : SailM (BitVec os) )
  let selector ← (( do (read_mem_ref (n := 16) (next_mem_field first asz (Int.tdiv os 8))) ) :
    SailM word )
  (pure ((zero_extend (m := 64) offset), selector))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def pop_far_pointer (os : Nat) : SailM ((BitVec 64) × (BitVec 16)) := do
  let sas ← do (stack_addr_size ())
  let sp ← do (read_gpr (os := sas) RSP)
  let selector_sp : qword := (zero_extend (m := 64) (BitVec.addInt sp (Int.tdiv os 8)))
  let selector ← (( do
    if (((← readReg vendor) == Vendor_Intel) : Bool)
    then (read_mem_data (n := 16) (← (stack_linear selector_sp 2)))
    else
      (do
        let slot ← (( do
          (read_mem_data (n := os) (← (stack_linear selector_sp (Int.tdiv os 8)))) ) : SailM
          (BitVec os) )
        (pure (Sail.BitVec.extractLsb slot 15 0))) ) : SailM word )
  let offset ← (( do
    (read_mem_data (n := os) (← (stack_linear (zero_extend (m := 64) sp) (Int.tdiv os 8)))) ) :
    SailM (BitVec os) )
  (write_gpr (os := (Sail.BitVec.length sp)) RSP (BitVec.addInt sp (Int.tdiv os 4)))
  (pure ((zero_extend (m := 64) offset), selector))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def pop_iret_frame (os : Nat) : SailM ((BitVec 64) × (BitVec 16) × (BitVec 64)) := do
  let sas ← do (stack_addr_size ())
  let flags_sp ← (( do
    (pure (zero_extend (m := 64) (BitVec.addInt (← (read_gpr (os := sas) RSP)) (Int.tdiv os 4))))
    ) : SailM qword )
  let flags ← (( do (read_mem_data (n := os) (← (stack_linear flags_sp (Int.tdiv os 8)))) ) :
    SailM (BitVec os) )
  let (ip, cs) ← do (pop_far_pointer os)
  (write_gpr (os := sas) RSP (BitVec.addInt (← (read_gpr (os := sas) RSP)) (Int.tdiv os 8)))
  (pure (ip, cs, (zero_extend (m := 64) flags)))

def read_descriptor (selector : (BitVec 16)) : SailM SegDescCache := do
  if ((! (← (descriptor_in_bounds selector))) : Bool)
  then sailThrow ((Fault (EXN_GP, (selector_error_code selector))))
  else (pure ())
  let raw ← do (read_descriptor_entry (← (descriptor_address selector)))
  (pure (parse_seg_descriptor (Sail.BitVec.extractLsb raw 31 0) (Sail.BitVec.extractLsb raw 63 32)))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 5 -/
def load_null_segment (idx : Nat) (selector : (BitVec 16)) : SailM Unit := do
  let old_base ← do (pure (GetElem?.getElem! (← readReg SegCache) idx).seg_base)
  (write_segreg idx selector)
  writeReg SegCache (vectorUpdate (← readReg SegCache) idx
    { (default_seg_desc_cache ()) with seg_present := 0#1, seg_limit := (zeros (n := 32)), seg_base := ← if ((← readReg cpu_null_selector_keeps_base) : Bool)
      then (pure old_base)
      else (pure (zeros (n := 64))) })

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 5 -/
def load_data_segment_register (idx : Nat) (selector : (BitVec 16)) : SailM Unit := do
  if ((((← readReg cur_mode) == RealMode) || ((← readReg cur_mode) == Virtual8086Mode)) : Bool)
  then (load_segment_register idx selector)
  else
    (do
      let rpl : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb selector 1 0))
      let null_selector : Bool :=
        ((Sail.BitVec.extractLsb selector 15 2) == (zeros (n := ((15 -i 2) +i 1))))
      if ((idx == SS) : Bool)
      then
        (do
          if (null_selector : Bool)
          then
            (do
              if ((((← readReg cur_mode) == LongMode) && (← do
                     (pure (((← readReg cur_cpl) <b 3) && (((← readReg vendor) == Vendor_AMD) || (← do
                             (pure (rpl == (← readReg cur_cpl))))))))) : Bool)
              then (load_null_segment idx selector)
              else (raise_GP0 ()))
          else
            (do
              let desc ← do (read_descriptor selector)
              let writable_data : Bool :=
                ((desc.seg_s == 1#1) && (((BitVec.access desc.seg_type 3) == 0#1) && ((BitVec.access
                        desc.seg_type 1) == 1#1)))
              if (((rpl != (← readReg cur_cpl)) || ((! writable_data) || (← do
                       (pure (desc.seg_dpl != (← readReg cur_cpl)))))) : Bool)
              then sailThrow ((Fault (EXN_GP, (selector_error_code selector))))
              else (pure ())
              if ((desc.seg_present == 0#1) : Bool)
              then sailThrow ((Fault (EXN_SS, (selector_error_code selector))))
              else (pure ())
              (load_segment_register idx selector)))
      else
        (do
          if (null_selector : Bool)
          then (load_null_segment idx selector)
          else
            (do
              let desc ← do (read_descriptor selector)
              let data : Bool := ((BitVec.access desc.seg_type 3) == 0#1)
              let readable_code : Bool :=
                (((BitVec.access desc.seg_type 3) == 1#1) && ((BitVec.access desc.seg_type 1) == 1#1))
              let conforming_code : Bool :=
                (((BitVec.access desc.seg_type 3) == 1#1) && ((BitVec.access desc.seg_type 2) == 1#1))
              if (((desc.seg_s == 0#1) || (! (data || readable_code))) : Bool)
              then sailThrow ((Fault (EXN_GP, (selector_error_code selector))))
              else (pure ())
              if (((! conforming_code) && (← do
                     (pure ((rpl >b desc.seg_dpl) || (← do
                           (pure ((← readReg cur_cpl) >b desc.seg_dpl))))))) : Bool)
              then sailThrow ((Fault (EXN_GP, (selector_error_code selector))))
              else (pure ())
              if ((desc.seg_present == 0#1) : Bool)
              then sailThrow ((Fault (EXN_NP, (selector_error_code selector))))
              else (pure ())
              (load_segment_register idx selector))))

def read_far_descriptor (sel : (BitVec 16)) : SailM (SegDescCache × (BitVec 64)) := do
  if (((Sail.BitVec.extractLsb sel 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let addr ← do (descriptor_address sel)
  if (((! (← (descriptor_in_bounds sel))) || (((BitVec.access (← readReg EFER) 10) == 1#1) && ((! (← (is_canonical_linear
                 addr))) || (! (← (is_canonical_linear (BitVec.addInt addr 7))))))) : Bool)
  then (raise_GP (selector_error_code sel))
  else (pure ())
  let raw ← do (read_descriptor_entry addr)
  (pure ((parse_seg_descriptor (Sail.BitVec.extractLsb raw 31 0) (Sail.BitVec.extractLsb raw 63 32)), raw))

def check_incoming_tss (sel : (BitVec 16)) (desc : SegDescCache) (ext : (BitVec 32)) : SailM Unit := do
  let err := ((selector_error_code sel) ||| ext)
  if ((((BitVec.access sel 2) == 1#1) || ((desc.seg_s == 1#1) || ((desc.seg_type != 0x1#4) && (desc.seg_type != 0x9#4)))) : Bool)
  then (raise_GP err)
  else (pure ())
  if ((desc.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_NP, err)))
  else (pure ())
  if ((((desc.seg_type == 0x1#4) && (((BitVec.toNatInt desc.seg_limit) <b 43) : Bool)) || ((desc.seg_type == 0x9#4) && (((BitVec.toNatInt
             desc.seg_limit) <b 103) : Bool))) : Bool)
  then sailThrow ((Fault (EXN_TS, err)))
  else (pure ())

def check_task_gate_target (sel : (BitVec 16)) (ext : (BitVec 32)) : SailM Unit := do
  if ((((Sail.BitVec.extractLsb sel 15 2) == (zeros (n := ((15 -i 2) +i 1)))) || (((BitVec.access
             sel 2) == 1#1) || (! (← (descriptor_in_bounds sel))))) : Bool)
  then (raise_GP ((selector_error_code sel) ||| ext))
  else (pure ())
  (check_incoming_tss sel (← (read_descriptor sel)) ext)

def validate_far_jmp_cs (selector : (BitVec 16)) (desc : SegDescCache) (raw : (BitVec 64)) : SailM Unit := do
  if ((desc.seg_s == 0#1) : Bool)
  then
    (do
      let err := (selector_error_code selector)
      if ((((BitVec.access (← readReg EFER) 10) == 1#1) || (← do
             (pure ((desc.seg_dpl <b (← readReg cur_cpl)) || ((desc.seg_dpl <b (BitVec.toNatInt
                     (Sail.BitVec.extractLsb selector 1 0))) : Bool))))) : Bool)
      then (raise_GP err)
      else (pure ())
      if ((desc.seg_type == 0x5#4) : Bool)
      then
        (do
          if ((desc.seg_present == 0#1) : Bool)
          then sailThrow ((Fault (EXN_NP, err)))
          else (pure ())
          (check_task_gate_target (Sail.BitVec.extractLsb raw 31 16) 0x00000000#32))
      else (check_incoming_tss selector desc 0x00000000#32)
      (raise_GP err))
  else (pure ())
  if ((((BitVec.access desc.seg_type 3) == 0#1) || (((BitVec.access (← readReg EFER) 10) == 1#1) && ((desc.seg_l == 1#1) && (desc.seg_db == 1#1)))) : Bool)
  then sailThrow ((Fault (EXN_GP, (selector_error_code selector))))
  else (pure ())
  let rpl : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb selector 1 0))
  let conforming : Bool := ((BitVec.access desc.seg_type 2) == 1#1)
  if (conforming : Bool)
  then
    (do
      if ((desc.seg_dpl >b (← readReg cur_cpl)) : Bool)
      then sailThrow ((Fault (EXN_GP, (selector_error_code selector))))
      else (pure ()))
  else
    (do
      if ((desc.seg_dpl != (← readReg cur_cpl)) : Bool)
      then sailThrow ((Fault (EXN_GP, (selector_error_code selector))))
      else (pure ())
      if ((rpl >b (← readReg cur_cpl)) : Bool)
      then sailThrow ((Fault (EXN_GP, (selector_error_code selector))))
      else (pure ()))
  if ((desc.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_NP, (selector_error_code selector))))
  else (pure ())

def finish_far_transfer (desc : SegDescCache) (selector : (BitVec 16)) (offset : (BitVec 64)) : SailM Unit := do
  let long_target ← do (pure ((BitVec.access (← readReg EFER) 10) &&& desc.seg_l))
  let target : qword := (offset &&& ((sign_extend (m := 64) long_target) ||| 0x00000000FFFFFFFF#64))
  if (((! (← (is_canonical_linear target))) || ((long_target == 0#1) && (((BitVec.toNatInt target) >b (BitVec.toNatInt
             desc.seg_limit)) : Bool))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let desc ← do (access_segment_descriptor selector desc)
  let adj_sel ← (( do
    (pure ((selector &&& 0xFFFC#16) ||| (zero_extend (m := 16)
          (to_bits (l := 2) (← readReg cur_cpl))))) ) : SailM word )
  (write_segreg CS adj_sel)
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS desc)
  if (((BitVec.access (← readReg EFER) 10) == 1#1) : Bool)
  then
    (set_mode
      (if ((desc.seg_l == 1#1) : Bool)
      then LongMode
      else CompatibilityMode))
  else (pure ())
  writeReg next_rip (some target)

/-- Type quantifiers: k_ex1350203_ : Bool -/
def read_call_gate (sel : (BitVec 16)) (desc : SegDescCache) (gate : (BitVec 64)) (call : Bool) : SailM ((BitVec 16) × SegDescCache × (BitVec 64)) := do
  let err := (selector_error_code sel)
  let ia32e ← do (pure ((BitVec.access (← readReg EFER) 10) == 1#1))
  let lo := ((Sail.BitVec.extractLsb gate 63 48) +++ (Sail.BitVec.extractLsb gate 15 0))
  let dest : qword :=
    if ((desc.seg_type == 0x4#4) : Bool)
    then (zero_extend (m := 64) (Sail.BitVec.extractLsb gate 15 0))
    else (zero_extend (m := 64) lo)
  let dest ← (( do
    if (ia32e : Bool)
    then
      (do
        let addr ← do (pure (BitVec.addInt (← (descriptor_address sel)) 8))
        if (((desc.seg_type != 0xC#4) || ((! (← (descriptor_bytes_in_bounds sel 16))) || ((! (← (is_canonical_linear
                       addr))) || (! (← (is_canonical_linear (BitVec.addInt addr 7))))))) : Bool)
        then (raise_GP err)
        else (pure ())
        let upper ← do (read_descriptor_entry addr)
        if (((Sail.BitVec.extractLsb upper 44 40) != (zeros (n := ((44 -i 40) +i 1)))) : Bool)
        then (raise_GP err)
        else (pure ())
        (pure ((Sail.BitVec.extractLsb upper 31 0) +++ lo)))
    else (pure dest) ) : SailM (BitVec 64) )
  if (((desc.seg_dpl <b (← readReg cur_cpl)) || (((BitVec.toNatInt
           (Sail.BitVec.extractLsb sel 1 0)) >b desc.seg_dpl) : Bool)) : Bool)
  then (raise_GP err)
  else (pure ())
  if ((desc.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_NP, err)))
  else (pure ())
  let cs := (Sail.BitVec.extractLsb gate 31 16)
  let (target, _) ← do (read_far_descriptor cs)
  let target_err := (selector_error_code cs)
  if (((target.seg_s == 0#1) || (((BitVec.access target.seg_type 3) == 0#1) || (← do
           (pure ((target.seg_dpl >b (← readReg cur_cpl)) || (((! call) && (((BitVec.access
                         target.seg_type 2) == 0#1) && (← do
                       (pure (target.seg_dpl != (← readReg cur_cpl)))))) || (ia32e && ((target.seg_l == 0#1) || (target.seg_db == 1#1))))))))) : Bool)
  then (raise_GP target_err)
  else (pure ())
  if ((target.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_NP, target_err)))
  else (pure ())
  (pure (cs, target, dest))

def is_call_gate (desc : SegDescCache) : Bool :=
  ((desc.seg_s == 0#1) && ((desc.seg_type == 0x4#4) || (desc.seg_type == 0xC#4)))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def exec_far_jmp (selector : (BitVec 16)) (offset : (BitVec 64)) (os : Nat) : SailM Unit := do
  let m ← do readReg cur_mode
  if (((m == RealMode) || (m == Virtual8086Mode)) : Bool)
  then
    (do
      if (((BitVec.toNatInt offset) >b (BitVec.toNatInt
             (GetElem?.getElem! (← readReg SegCache) CS).seg_limit)) : Bool)
      then (raise_GP0 ())
      else (pure ())
      (load_segment_register CS selector)
      writeReg next_rip (some
        (match os with
        | 16 => (zero_extend (m := 64) (Sail.BitVec.extractLsb offset 15 0))
        | _ => (zero_extend (m := 64) (Sail.BitVec.extractLsb offset 31 0)))))
  else
    (do
      let (desc, raw) ← do (read_far_descriptor selector)
      if ((is_call_gate desc) : Bool)
      then
        (do
          let (cs, target, dest) ← do (read_call_gate selector desc raw false)
          (finish_far_transfer target cs dest))
      else
        (do
          (validate_far_jmp_cs selector desc raw)
          (finish_far_transfer desc selector offset)))

/-- Type quantifiers: level : Nat, 0 ≤ level ∧ level ≤ 3 -/
def read_privilege_stack (level : Nat) : SailM ((BitVec 64) × (BitVec 16)) := do
  let is32 ← (( do (pure ((BitVec.access (← readReg TR_type) 3) == 1#1)) ) : SailM Bool )
  let off : qword :=
    (to_bits (l := 64)
      (if (is32 : Bool)
      then ((level *i 8) +i 4)
      else ((level *i 4) +i 2)))
  let last : Int :=
    if (is32 : Bool)
    then 5
    else 3
  if ((((BitVec.toNatInt off) +i last) >b (BitVec.toNatInt (← readReg TR_limit))) : Bool)
  then sailThrow ((Fault (EXN_TS, (selector_error_code (← readReg TR)))))
  else (pure ())
  if (is32 : Bool)
  then
    (do
      let sp ← (( do (read_mem_implicit (n := 32) ((← readReg TR_base) + off)) ) : SailM dword )
      let ss ← (( do (read_mem_implicit (n := 16) (BitVec.addInt ((← readReg TR_base) + off) 4))
        ) : SailM word )
      (pure ((zero_extend (m := 64) sp), ss)))
  else
    (do
      let sp ← (( do (read_mem_implicit (n := 16) ((← readReg TR_base) + off)) ) : SailM word )
      let ss ← (( do (read_mem_implicit (n := 16) (BitVec.addInt ((← readReg TR_base) + off) 2))
        ) : SailM word )
      (pure ((zero_extend (m := 64) sp), ss)))

/-- Type quantifiers: level : Nat, 0 ≤ level ∧ level ≤ 3 -/
def validate_privilege_stack (sel : (BitVec 16)) (level : Nat) : SailM SegDescCache := do
  let err := (selector_error_code sel)
  if (((Sail.BitVec.extractLsb sel 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then sailThrow ((Fault (EXN_TS, err)))
  else (pure ())
  let desc ← (( do
    sailTryCatch ((read_descriptor sel)) (fun the_exception => 
      match the_exception with
        | .Fault (v, e) =>
          (do
            if ((v == EXN_GP) : Bool)
            then sailThrow ((Fault (EXN_TS, err)))
            else sailThrow ((Fault (v, e)))
            throw Error.Exit)
        | e => sailThrow (e)) ) : SailM SegDescCache )
  if ((((BitVec.toNatInt (Sail.BitVec.extractLsb sel 1 0)) != level) || (((desc.seg_dpl != level) || ((desc.seg_s == 0#1) || (((BitVec.access
                 desc.seg_type 3) == 1#1) || ((BitVec.access desc.seg_type 1) == 0#1)))) : Bool)) : Bool)
  then sailThrow ((Fault (EXN_TS, err)))
  else (pure ())
  if ((desc.seg_present == 0#1) : Bool)
  then sailThrow ((Fault (EXN_SS, err)))
  else (pure ())
  (pure desc)

/-- Type quantifiers: old_sas : Nat, old_cpl : Nat, level : Nat, width : Nat, params : Nat, count :
  Nat, 2 ≤ count ∧ count ≤ 6, 0 ≤ params ∧ params ≤ 31, List.elem width [16, 32], 0 ≤
  level ∧ level ≤ 3, 0 ≤ old_cpl ∧ old_cpl ≤ 3, List.elem old_sas [16, 32, 64] -/
def write_legacy_frame_at (addr : (BitVec 64)) (frame : (Vector (BitVec 32) 6)) (count : Nat) (params : Nat) (width : Nat) (level : Nat) (old_cpl : Nat) (old_sas : Nat) (caller_sp : (BitVec 64)) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper := (count -i 3)
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let slot := ((count -i 1) -i i)
      let dest := (addr + (to_bits (l := 64) ((slot +i params) *i (Int.tdiv width 8))))
      (write_mem_linear (n := width) dest
        (Sail.BitVec.extractLsb (GetElem?.getElem! frame slot) (width -i 1) 0))
  (pure loop_vars)
  let loop_i_lower := 0
  let loop_i_upper := (params -i 1)
  let mut loop_vars_1 := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars_1
    loop_vars_1 ← do
      let slot := ((params -i 1) -i i)
      let offset := (caller_sp + (to_bits (l := 64) (slot *i (Int.tdiv width 8))))
      writeReg cur_cpl (← do
        if (((← readReg vendor) == Vendor_Intel) : Bool)
        then (pure old_cpl)
        else (pure level))
      let src ← do
        (stack_linear (zero_extend (m := 64) (Sail.BitVec.extractLsb offset (old_sas -i 1) 0))
          (Int.tdiv width 8))
      let param ← do (read_mem_data (n := width) src)
      writeReg cur_cpl level
      (write_mem_linear (n := width)
        (addr + (to_bits (l := 64) ((slot +i 2) *i (Int.tdiv width 8)))) param)
  (pure loop_vars_1)
  (write_mem_linear (n := width) (addr + (to_bits (l := 64) (Int.tdiv width 8)))
    (Sail.BitVec.extractLsb (GetElem?.getElem! frame 1) (width -i 1) 0))
  (write_mem_linear (n := width) addr
    (Sail.BitVec.extractLsb (GetElem?.getElem! frame 0) (width -i 1) 0))

/-- Type quantifiers: level : Nat, width : Nat, params : Nat, count : Nat, 2 ≤ count ∧
  count ≤ 6, 0 ≤ params ∧ params ≤ 31, List.elem width [16, 32], 0 ≤ level ∧ level ≤ 3 -/
def write_legacy_frame (desc : SegDescCache) (sp : (BitVec 64)) (frame : (Vector (BitVec 32) 6)) (count : Nat) (params : Nat) (width : Nat) (level : Nat) (err : (BitVec 32)) : SailM (BitVec 64) := do
  let sas : Int :=
    if ((desc.seg_db == 1#1) : Bool)
    then 32
    else 16
  let offset := (Sail.BitVec.extractLsb sp (sas -i 1) 0)
  let top : Nat := ((BitVec.toNatInt (BitVec.subInt offset 1)) +i 1)
  let size := ((count +i params) *i (Int.tdiv width 8))
  let bottom := (top -i size)
  let expand_down : Bool := ((BitVec.access desc.seg_type 2) == 1#1)
  if (((bottom <b 0) || ((expand_down && ((bottom ≤b (BitVec.toNatInt desc.seg_limit)) : Bool)) || ((! expand_down) && (((top -i 1) >b (BitVec.toNatInt
               desc.seg_limit)) : Bool)))) : Bool)
  then sailThrow ((Fault (EXN_SS, err)))
  else (pure ())
  let addr := (desc.seg_base + (to_bits (l := 64) bottom))
  let old_cpl ← do readReg cur_cpl
  let old_sas ← do (stack_addr_size ())
  let caller_sp ← (( do (read_gpr (os := 64) RSP) ) : SailM qword )
  writeReg cur_cpl level
  sailTryCatch ((do
      (write_legacy_frame_at addr frame count params width level old_cpl old_sas caller_sp))) (fun the_exception => 
    match the_exception with
      | e =>
        (do
          writeReg cur_cpl old_cpl
          sailThrow (e)))
  writeReg cur_cpl old_cpl
  (pure (to_bits (l := 64) bottom))

def exec_legacy_call_gate (target_sel : (BitVec 16)) (target : SegDescCache) (offset : (BitVec 64)) (gate : (BitVec 64)) : SailM Unit := do
  let width : Int :=
    if (((Sail.BitVec.extractLsb gate 43 40) == 0x4#4) : Bool)
    then 16
    else 32
  let inward ← (( do
    (pure (((BitVec.access target.seg_type 2) == 0#1) && (← do
          (pure (target.seg_dpl <b (← readReg cur_cpl)))))) ) : SailM Bool )
  let level ← (( do
    if (inward : Bool)
    then (pure target.seg_dpl)
    else readReg cur_cpl ) : SailM cpl_t )
  let old_sp ← (( do
    (pure (zero_extend (m := 64) (← (read_gpr (os := (← (stack_addr_size ()))) RSP)))) ) : SailM
    qword )
  let stack_desc ← do (pure (GetElem?.getElem! (← readReg SegCache) SS))
  let stack_sel ← do (read_segreg SS)
  let stack_sp := old_sp
  let params : Nat :=
    if (inward : Bool)
    then (BitVec.toNatInt (Sail.BitVec.extractLsb gate 36 32))
    else 0
  let frame : (Vector dword 6) :=
    #v[0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32]
  let frame ← (pure (vectorUpdate frame 0 (Sail.BitVec.extractLsb (← readReg decode_pos) 31 0)))
  let frame ← (pure (vectorUpdate frame 1 (zero_extend (m := 32) (← (read_segreg CS)))))
  let (frame, stack_desc, stack_sel, stack_sp) ← (( do
    if (inward : Bool)
    then
      (do
        let (new_sp, new_ss) ← do (read_privilege_stack level)
        let stack_desc ← (validate_privilege_stack new_ss level)
        let stack_sel : (BitVec 16) := new_ss
        let stack_sp : (BitVec 64) := new_sp
        let frame ← (pure (vectorUpdate frame 2 (← (read_gpr (os := 32) RSP))))
        let frame ← (pure (vectorUpdate frame 3 (zero_extend (m := 32) (← (read_segreg SS)))))
        (pure (frame, stack_desc, stack_sel, stack_sp)))
    else (pure (frame, stack_desc, stack_sel, stack_sp)) ) : SailM
    ((Vector (BitVec 32) 6) × SegDescCache × (BitVec 16) × (BitVec 64)) )
  let count : Int :=
    if (inward : Bool)
    then 4
    else 2
  let new_sp ← do
    (write_legacy_frame stack_desc stack_sp frame count params width level
      (if (inward : Bool)
      then (selector_error_code stack_sel)
      else 0x00000000#32))
  if (((BitVec.toNatInt offset) >b (BitVec.toNatInt target.seg_limit)) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let accessed_target ← do (access_segment_descriptor target_sel target)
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
  (finish_far_transfer accessed_target target_sel offset)

def exec_ia32e_call_gate (cs : (BitVec 16)) (target : SegDescCache) (dest : (BitVec 64)) : SailM Unit := do
  let old_cpl ← do readReg cur_cpl
  let old_rsp ← (( do (read_gpr (os := 64) RSP) ) : SailM qword )
  let inward := (((BitVec.access target.seg_type 2) == 0#1) && ((target.seg_dpl <b old_cpl) : Bool))
  let level :=
    if (inward : Bool)
    then target.seg_dpl
    else old_cpl
  let top := old_rsp
  let top ← (( do
    if (inward : Bool)
    then
      (do
        let off := (4 +i (8 *i level))
        if (((off +i 7) >b (BitVec.toNatInt (← readReg TR_limit))) : Bool)
        then sailThrow ((Fault (EXN_TS, (selector_error_code (← readReg TR)))))
        else (pure ())
        (read_mem_implicit (n := 64) ((← readReg TR_base) + (to_bits (l := 64) off))))
    else (pure top) ) : SailM (BitVec 64) )
  let size : Int :=
    if (inward : Bool)
    then 32
    else 16
  let sp := (BitVec.subInt top size)
  (check_canonical_range SS sp size)
  writeReg cur_cpl level
  sailTryCatch ((do
      if (inward : Bool)
      then
        (do
          (write_mem_linear (n := 64) (BitVec.subInt top 8)
            (zero_extend (m := 64) (← (read_segreg SS))))
          (write_mem_linear (n := 64) (BitVec.subInt top 16) old_rsp))
      else (pure ())
      (write_mem_linear (n := 64) (BitVec.addInt sp 8)
        (zero_extend (m := 64) (← (read_segreg CS))))
      (write_mem_linear (n := 64) sp (← readReg decode_pos))
      (finish_far_transfer target cs dest))) (fun the_exception => 
    match the_exception with
      | e =>
        (do
          writeReg cur_cpl old_cpl
          sailThrow (e)))
  if (inward : Bool)
  then
    (do
      (write_segreg SS (to_bits (l := 16) level))
      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
        { (default_seg_desc_cache ()) with seg_dpl := level }))
  else (pure ())
  (write_gpr (os := 64) RSP sp)

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def push_far_return (os : Nat) : SailM Unit := do
  (push (n := os) (zero_extend (m := os) (← (read_segreg CS))))
  (push (n := os) (Sail.BitVec.extractLsb (← readReg decode_pos) (os -i 1) 0))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def exec_far_call (selector : (BitVec 16)) (offset : (BitVec 64)) (os : Nat) : SailM Unit := do
  let m ← do readReg cur_mode
  if (((m == RealMode) || (m == Virtual8086Mode)) : Bool)
  then
    (do
      (push_far_return os)
      (exec_far_jmp selector offset os))
  else
    (do
      let (desc, raw) ← do (read_far_descriptor selector)
      if ((is_call_gate desc) : Bool)
      then
        (do
          let (cs, target, dest) ← do (read_call_gate selector desc raw true)
          if (((BitVec.access (← readReg EFER) 10) == 1#1) : Bool)
          then (exec_ia32e_call_gate cs target dest)
          else (exec_legacy_call_gate cs target dest raw))
      else
        (do
          (validate_far_jmp_cs selector desc raw)
          (push_far_return os)
          (finish_far_transfer desc selector offset)))

