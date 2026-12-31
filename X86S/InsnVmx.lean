import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Extern
import X86S.VmxTypes
import X86S.Regs
import X86S.Exceptions
import X86S.Paging
import X86S.VmxVmcs
import X86S.Operands
import X86S.Branchless
import X86S.InsnModrm
import X86S.Vmx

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

def vmx_check_mode (reason : (BitVec 32)) : SailM Unit := do
  if ((reason == VMEXIT_VMXON) : Bool)
  then
    (do
      if (((! (← readReg has_vmx)) || ((BitVec.access (← readReg CR4) 13) == 0#1)) : Bool)
      then (raise_UD ())
      else (pure ()))
  else
    (do
      if ((! ((← readReg in_vmx_root) || (← readReg in_vmx_non_root))) : Bool)
      then (raise_UD ())
      else (pure ()))
  if ((((BitVec.access (← readReg CR0) 0) == 0#1) || (((← readReg cur_mode) == Virtual8086Mode) || ((← readReg cur_mode) == CompatibilityMode))) : Bool)
  then (raise_UD ())
  else (pure ())

def vmx_check_preconditions (reason : (BitVec 32)) : SailM Unit := do
  (vmx_check_mode reason)
  (vmx_exit_vmx_insn reason)
  if (((← readReg cur_cpl) != 0) : Bool)
  then (raise_GP0 ())
  else (pure ())

def vmx_intercept_operand (reason : (BitVec 32)) (modrm : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  if ((← readReg in_vmx_non_root) : Bool)
  then
    (do
      (vmx_check_mode reason)
      (vmx_exit_descriptor reason modrm pfx))
  else (pure ())

def exec_vmxon (m : MemRef) : SailM Unit := do
  (vmx_check_preconditions VMEXIT_VMXON)
  if ((← readReg in_vmx_root) : Bool)
  then
    (do
      (vmx_fail VMXERR_VMXON_IN_ROOT))
  else
    (do
      if (((BitVec.access (← readReg ia32_feature_control) 0) == 0#1) : Bool)
      then (raise_GP0 ())
      else (pure ())
      if (((BitVec.access (← readReg ia32_feature_control) 2) == 0#1) : Bool)
      then (raise_GP0 ())
      else (pure ())
      if ((! ((vmx_valid_cr0 (← readReg CR0) false) && (← (vmx_valid_cr4 (← readReg CR4))))) : Bool)
      then (raise_GP0 ())
      else (pure ())
      let vmxon_pa ← (( do (read_mem_ref (n := 64) m) ) : SailM qword )
      if ((! (vmx_valid_region vmxon_pa)) : Bool)
      then
        (do
          (vmx_fail_invalid ()))
      else
        (do
          let rev_id ← (( do (phys_read (n := 32) vmxon_pa) ) : SailM dword )
          if ((rev_id != VMCS_REVISION_ID) : Bool)
          then
            (do
              (vmx_fail_invalid ()))
          else
            (do
              writeReg in_vmx_root true
              writeReg in_vmx_non_root false
              writeReg vmxon_region_pa vmxon_pa
              writeReg vmcs_ptr none
              (vmcs_slots_drop ())
              (vmx_succeed ()))))

def exec_vmxoff (_ : Unit) : SailM Unit := do
  (vmx_check_preconditions VMEXIT_VMXOFF)
  writeReg in_vmx_root false
  writeReg in_vmx_non_root false
  writeReg vmcs_ptr none
  (vmcs_slots_drop ())
  (vmx_succeed ())

def exec_vmptrld (m : MemRef) : SailM Unit := do
  (vmx_check_preconditions VMEXIT_VMPTRLD)
  let new_vmcs_pa ← (( do (read_mem_ref (n := 64) m) ) : SailM qword )
  if ((! (vmx_valid_region new_vmcs_pa)) : Bool)
  then
    (do
      (vmx_fail VMXERR_VMPTRLD_INVALID_ADDR))
  else
    (do
      if ((new_vmcs_pa == (← readReg vmxon_region_pa)) : Bool)
      then
        (do
          (vmx_fail VMXERR_VMPTRLD_VMXON_PTR))
      else
        (do
          let rev_id ← (( do (phys_read (n := 32) new_vmcs_pa) ) : SailM dword )
          if ((rev_id != VMCS_REVISION_ID) : Bool)
          then
            (do
              (vmx_fail VMXERR_VMPTRLD_WRONG_REV))
          else
            (do
              let already_current ← (( do
                match (← readReg vmcs_ptr) with
                | .some pa => (pure (pa == new_vmcs_pa))
                | none => (pure false) ) : SailM Bool )
              if ((! already_current) : Bool)
              then
                (do
                  match (← readReg vmcs_ptr) with
                  | .some old_pa => (vmcs_slot_put old_pa (← readReg vmcs))
                  | none => (pure ())
                  writeReg vmcs_ptr (some new_vmcs_pa)
                  match (← (vmcs_slot_find new_vmcs_pa)) with
                  | .some i =>
                    (do
                      writeReg vmcs (GetElem?.getElem! (← readReg vmcs_slot_data) i)
                      writeReg vmcs_slot_pa (vectorUpdate (← readReg vmcs_slot_pa) i none))
                  | none => (vmcs_deserialize new_vmcs_pa))
              else (pure ())
              (vmx_succeed ()))))

def exec_vmclear (m : MemRef) : SailM Unit := do
  (vmx_check_preconditions VMEXIT_VMCLEAR)
  let clear_pa ← (( do (read_mem_ref (n := 64) m) ) : SailM qword )
  if ((! (vmx_valid_region clear_pa)) : Bool)
  then
    (do
      (vmx_fail VMXERR_VMCLEAR_INVALID_ADDR))
  else
    (do
      if ((clear_pa == (← readReg vmxon_region_pa)) : Bool)
      then
        (do
          (vmx_fail VMXERR_VMCLEAR_VMXON_PTR))
      else
        (do
          let is_current ← (( do
            match (← readReg vmcs_ptr) with
            | .some pa => (pure (pa == clear_pa))
            | none => (pure false) ) : SailM Bool )
          if (is_current : Bool)
          then
            (do
              writeReg vmcs { (← readReg vmcs) with launch_state := 0x00000000#32 }
              (vmcs_serialize clear_pa (← readReg vmcs))
              writeReg vmcs_ptr none)
          else
            (do
              match (← (vmcs_slot_find clear_pa)) with
              | .some i =>
                (do
                  writeReg vmcs_slot_data (vectorUpdate (← readReg vmcs_slot_data) i
                    { (GetElem?.getElem! (← readReg vmcs_slot_data) i) with launch_state := 0x00000000#32 })
                  (vmcs_serialize clear_pa (GetElem?.getElem! (← readReg vmcs_slot_data) i))
                  writeReg vmcs_slot_pa (vectorUpdate (← readReg vmcs_slot_pa) i none))
              | none =>
                (vmcs_put 32 clear_pa (BitVec.addInt (BitVec.addInt clear_pa 8) 656) 0x00000000#32))
          (vmx_succeed ())))

def exec_vmptrst (m : MemRef) : SailM Unit := do
  (vmx_check_preconditions VMEXIT_VMPTRST)
  let result ← (( do
    match (← readReg vmcs_ptr) with
    | .some pa => (pure pa)
    | none => (pure 0xFFFFFFFFFFFFFFFF#64) ) : SailM qword )
  (write_mem_ref (n := 64) m result)
  (vmx_succeed ())

/-- Type quantifiers: reg : Nat, 0 ≤ reg ∧ reg ≤ 15 -/
def vmx_field (reg : Nat) : SailM ((BitVec 32) × (BitVec 1)) := do
  let index ← (( do
    if (((← readReg cur_mode) == LongMode) : Bool)
    then (read_gpr (os := 64) reg)
    else (pure (zero_extend (m := 64) (← (read_gpr (os := 32) reg)))) ) : SailM qword )
  let high :=
    ((BitVec.access index 0) &&& (bool_to_bit ((Sail.BitVec.extractLsb index 14 13) == 0b01#2)))
  let field :=
    ((Sail.BitVec.extractLsb index 31 0) ||| ((or_reduce (Sail.BitVec.extractLsb index 63 32)) +++ (zeros
          (n := 31))))
  (pure ((field ^^^ (zero_extend (m := 32) high)), high))

/-- Type quantifiers: reg : Nat, 0 ≤ reg ∧ reg ≤ 15 -/
def exec_vmread (dest : RM) (reg : Nat) : SailM Unit := SailME.run do
  (vmx_check_preconditions VMEXIT_VMREAD)
  match (← readReg vmcs_ptr) with
  | none =>
    SailME.throw (← do
        (vmx_fail_invalid ()))
  | .some _ => (pure ())
  let (encoding, high) ← do (vmx_field reg)
  match (← (vmcs_read_field encoding)) with
  | .some value =>
    (do
      let result := (blend value (zero_extend (m := 64) (Sail.BitVec.extractLsb value 63 32)) high)
      let os ← (( do
        if (((← readReg cur_mode) == LongMode) : Bool)
        then (pure 64)
        else (pure 32) ) : SailME Unit Int )
      (write_rm_val (os := (((os -i 1) -i 0) +i 1)) dest (Sail.BitVec.extractLsb result (os -i 1) 0))
      (vmx_succeed ()))
  | none => (vmx_fail VMXERR_VMRW_UNSUPPORTED_FIELD)

/-- Type quantifiers: reg : Nat, 0 ≤ reg ∧ reg ≤ 15 -/
def exec_vmwrite (src : RM) (reg : Nat) : SailM Unit := SailME.run do
  (vmx_check_preconditions VMEXIT_VMWRITE)
  match (← readReg vmcs_ptr) with
  | none =>
    SailME.throw (← do
        (vmx_fail_invalid ()))
  | .some _ => (pure ())
  let os ← (( do
    if (((← readReg cur_mode) == LongMode) : Bool)
    then (pure 64)
    else (pure 32) ) : SailME Unit Int )
  let value ← (( do (pure (zero_extend (m := 64) (← (read_rm_val (os := os) src)))) ) : SailME
    Unit qword )
  let (encoding, high) ← do (vmx_field reg)
  match (← (vmcs_read_field encoding)) with
  | .some old =>
    (do
      let result :=
        (blend value ((Sail.BitVec.extractLsb value 31 0) +++ (Sail.BitVec.extractLsb old 31 0))
          high)
      if ((← (vmcs_write_field encoding result)) : Bool)
      then (vmx_succeed ())
      else (vmx_fail_valid VMXERR_VMWRITE_READONLY))
  | none => (vmx_fail_valid VMXERR_VMRW_UNSUPPORTED_FIELD)

def exec_vmlaunch (_ : Unit) : SailM Unit := SailME.run do
  (vmx_check_preconditions VMEXIT_VMLAUNCH)
  match (← readReg vmcs_ptr) with
  | none =>
    SailME.throw (← do
        (vmx_fail_invalid ()))
  | .some _ => (pure ())
  (vm_entry true)

def exec_vmresume (_ : Unit) : SailM Unit := SailME.run do
  (vmx_check_preconditions VMEXIT_VMRESUME)
  match (← readReg vmcs_ptr) with
  | none =>
    SailME.throw (← do
        (vmx_fail_invalid ()))
  | .some _ => (pure ())
  (vm_entry false)

def exec_vmcall (_ : Unit) : SailM Unit := do
  (vmx_exit_vmx_insn VMEXIT_VMCALL)
  (vmx_check_mode VMEXIT_VMCALL)
  if (((← readReg cur_cpl) != 0) : Bool)
  then (raise_GP0 ())
  else (pure ())
  (vmx_fail VMXERR_VMCALL_IN_ROOT)

def exec_invept (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  if (((Sail.BitVec.extractLsb modrm 7 6) == 0b11#2) : Bool)
  then (raise_UD ())
  else (pure ())
  (vmx_intercept_operand VMEXIT_INVEPT modrm pfx)
  let reg := (modrm_reg modrm pfx)
  let src ← do (modrm_rm modrm pfx)
  (vmx_check_preconditions VMEXIT_INVEPT)
  let kind ← (( do
    if (((← readReg cur_mode) == LongMode) : Bool)
    then (read_gpr_ref (os := 64) reg)
    else (pure (zero_extend (m := 64) (← (read_gpr_ref (os := 32) reg)))) ) : SailM qword )
  if (((kind != 0x0000000000000001#64) && (kind != 0x0000000000000002#64)) : Bool)
  then
    (do
      (vmx_fail VMXERR_INVALID_INVEPT))
  else
    (do
      let desc ← (( do (read_mem_rm (n := 128) src) ) : SailM xmmword )
      if (((kind == 0x0000000000000001#64) && (! (vmx_valid_eptp (Sail.BitVec.extractLsb desc 63 0)))) : Bool)
      then
        (do
          (vmx_fail VMXERR_INVALID_INVEPT))
      else
        (do
          if ((kind == 0x0000000000000001#64) : Bool)
          then
            (do
              let ep4ta : qword := ((Sail.BitVec.extractLsb desc 63 0) &&& 0x000FFFFFFFFFF000#64)
              (ptc_invalidate { (ptc_sel_ept ()) with sel_ep4ta := (some ep4ta) })
              (ptc_invalidate
                { (ptc_sel_all ()) with sel_combined := (some true), sel_ep4ta := (some ep4ta) }))
          else
            (do
              (ptc_invalidate (ptc_sel_ept ()))
              (ptc_invalidate { (ptc_sel_all ()) with sel_combined := (some true) }))
          let _ : Unit := (__tlb_flush ())
          (vmx_succeed ())))

def exec_invvpid (pfx : Prefixes) : SailM Unit := do
  let modrm ← do (fetch 1)
  if (((Sail.BitVec.extractLsb modrm 7 6) == 0b11#2) : Bool)
  then (raise_UD ())
  else (pure ())
  (vmx_intercept_operand VMEXIT_INVVPID modrm pfx)
  let reg := (modrm_reg modrm pfx)
  let src ← do (modrm_rm modrm pfx)
  (vmx_check_preconditions VMEXIT_INVVPID)
  let kind ← (( do
    if (((← readReg cur_mode) == LongMode) : Bool)
    then (read_gpr_ref (os := 64) reg)
    else (pure (zero_extend (m := 64) (← (read_gpr_ref (os := 32) reg)))) ) : SailM qword )
  if (((BitVec.toNatInt kind) >b 3) : Bool)
  then
    (do
      (vmx_fail VMXERR_INVALID_INVEPT))
  else
    (do
      let desc ← (( do (read_mem_rm (n := 128) src) ) : SailM xmmword )
      if ((((Sail.BitVec.extractLsb desc 63 16) != (zeros (n := ((63 -i 16) +i 1)))) || (((kind != 0x0000000000000002#64) && ((Sail.BitVec.extractLsb
                   desc 15 0) == 0x0000#16)) || ((kind == 0x0000000000000000#64) && (! (← (is_canonical_linear
                     (Sail.BitVec.extractLsb desc 127 64))))))) : Bool)
      then
        (do
          (vmx_fail VMXERR_INVALID_INVEPT))
      else
        (do
          let vpid : (BitVec 16) := (Sail.BitVec.extractLsb desc 15 0)
          match (Sail.BitVec.extractLsb kind 1 0) with
          | 0b00 =>
            (ptc_invalidate
              { (ptc_sel_all ()) with sel_vpid := (some vpid), sel_addr := (some
                  (Sail.BitVec.extractLsb desc 127 64)) })
          | 0b01 => (ptc_invalidate { (ptc_sel_all ()) with sel_vpid := (some vpid) })
          | 0b10 => (ptc_invalidate { (ptc_sel_all ()) with sel_not_vpid0 := true })
          | _ =>
            (ptc_invalidate { (ptc_sel_all ()) with sel_vpid := (some vpid), sel_globals := false })
          let _ : Unit := (__tlb_flush ())
          (vmx_succeed ())))

def exec_vmfunc (_ : Unit) : SailM Unit := do
  let enabled ← (( do
    (pure (((BitVec.access (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
            (← readReg vmcs).secondary_proc_controls 13) == 1#1))) ) : SailM Bool )
  if (((! (← readReg in_vmx_non_root)) || ((! enabled) || (← do
           (pure ((BitVec.toNatInt (← (read_gpr (os := 32) RAX))) >b 63))))) : Bool)
  then (raise_UD ())
  else (pure ())
  if ((((← (read_gpr (os := 32) RAX)) != 0x00000000#32) || (((BitVec.access
             (← readReg vmcs).vm_function_controls 0) == 0#1) || (← do
           (pure ((BitVec.toNatInt (← (read_gpr (os := 32) RCX))) ≥b 512))))) : Bool)
  then (vmx_exit_vmx_insn VMEXIT_VMFUNC)
  else (pure ())
  let eptp ← (( do
    (mem_read_event (n := 64) acc_implicit
      ((← readReg vmcs).eptp_list_address + (shiftl
          (zero_extend (m := 64) (← (read_gpr (os := 32) RCX))) 3))) ) : SailM qword )
  if ((! (vmx_valid_eptp eptp)) : Bool)
  then (vmx_exit_vmx_insn VMEXIT_VMFUNC)
  else (pure ())
  writeReg vmcs { (← readReg vmcs) with ept_pointer := eptp }
  (pure (__tlb_flush ()))

