import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.VmxTypes
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.SimdFpExceptions
import X86S.Interrupts
import X86S.Smm
import X86S.Vmx
import X86S.InsnBaseline
import X86S.InsnDispatch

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

def raise_debug_exception (status : (BitVec 64)) (open_bps : (BitVec 4)) : SailM Unit := do
  let reported ← (( do
    (pure (status ||| (zero_extend (m := 64)
          ((← do
              (undefined_bitvector 4)) &&& open_bps)))) ) : SailM qword )
  writeReg db_prev_dr6 (← readReg DR6)
  writeReg db_prev_dr7 (← readReg DR7)
  writeReg db_exit_qual reported
  writeReg DR6 (((← (dr6_after_db false)) &&& 0xFFFFFFFFFFFFFFF0#64) ||| reported)
  if ((← readReg system_mode) : Bool)
  then
    sailTryCatch ((deliver_exception EXN_DB 0x00000000#32 EV_Exception)) (fun the_exception => 
      match the_exception with
        | .Fault (vec2, err2) =>
          (do
            writeReg fault_pending true
            writeReg fault_vector vec2
            writeReg fault_error_code err2)
        | .VMExit (reason, qual) => (complete_vm_exit reason qual)
        | e => sailThrow (e))
  else
    (do
      writeReg fault_pending true
      writeReg fault_vector EXN_DB
      writeReg fault_error_code 0x00000000#32)

/-- Type quantifiers: k_ex1350628_ : Bool -/
def insn_breakpoint_matches (lin : (BitVec 64)) (enabled : Bool) : SailM (BitVec 4) := do
  let hits : (BitVec 4) := 0x0#4
  let loop_n_lower := 0
  let loop_n_upper := 3
  let mut loop_vars := hits
  for n in [loop_n_lower:loop_n_upper:1]i do
    let hits := loop_vars
    loop_vars ← do
      let on ← (( do
        (pure (((BitVec.access (← readReg DR7) (2 *i n)) == 1#1) || ((BitVec.access
                (← readReg DR7) ((2 *i n) +i 1)) == 1#1))) ) : SailM Bool )
      let rw_len ← (( do
        (pure (Sail.BitVec.extractLsb (← readReg DR7) (19 +i (4 *i n)) (16 +i (4 *i n)))) ) :
        SailM (BitVec 4) )
      let dr ← (( do
        match n with
        | 0 => readReg DR0
        | 1 => readReg DR1
        | 2 => readReg DR2
        | _ => readReg DR3 ) : SailM qword )
      if (((on == enabled) && ((rw_len == 0x0#4) && (dr == lin))) : Bool)
      then (pure (BitVec.update hits n 1#1))
      else (pure hits)
  (pure loop_vars)

/-- Type quantifiers: vec : Nat, 0 ≤ vec ∧ vec ≤ 255 -/
def deliver_external_int (vec : Nat) : SailM Unit := do
  sailTryCatch ((deliver_exception vec 0x00000000#32 EV_ExternalInt)) (fun the_exception => 
    match the_exception with
      | .Fault (vec2, err2) =>
        (do
          writeReg fault_pending true
          writeReg fault_vector vec2
          writeReg fault_error_code err2)
      | .VMExit (reason, qual) => (complete_vm_exit reason qual)
      | e => sailThrow (e))

def step_execute (saved_rsp : (BitVec 64)) (saved_rflags : (BitVec 64)) : SailM Nat := do
  sailTryCatch ((do
      if ((((← readReg cur_mode) == Virtual8086Mode) && (((BitVec.access (← readReg CR4) 0) == 1#1) && (((← readReg VIF) == 1#1) && ((← readReg VIP) == 1#1)))) : Bool)
      then (raise_GP0 ())
      else (pure ())
      (simd_fp_begin ())
      (decode_execute ())
      (simd_fp_end ())
      (pure 0))) (fun the_exception => 
    match the_exception with
      | .Fault (vec, err) =>
        (do
          (simd_fp_abort ())
          writeReg locked_insn false
          writeReg GPR (vectorUpdate (← readReg GPR) RSP saved_rsp)
          if ((! (← readReg rep_keep_flags)) : Bool)
          then
            (do
              (write_rflags saved_rflags)
              writeReg VIF (BitVec.access saved_rflags 19)
              writeReg VIP (BitVec.access saved_rflags 20))
          else (pure ())
          if ((← readReg system_mode) : Bool)
          then
            (do
              sailTryCatch ((do
                  (deliver_exception vec err EV_Exception))) (fun the_exception => 
                match the_exception with
                  | .Fault (vec2, err2) =>
                    (do
                      writeReg fault_pending true
                      writeReg fault_vector vec2
                      writeReg fault_error_code err2)
                  | .VMExit (reason, qual) => (complete_vm_exit reason qual)
                  | e => sailThrow (e))
              (pure 2))
          else
            (do
              match (← readReg sw_return_rip) with
              | .some _ => writeReg sw_return_rip none
              | none =>
                (do
                  if ((is_fault_class vec) : Bool)
                  then writeReg RF 1#1
                  else (pure ()))
              writeReg fault_pending true
              writeReg fault_vector vec
              writeReg fault_error_code err
              (pure 1)))
      | .VMExit (reason, qual) =>
        (do
          (simd_fp_abort ())
          writeReg locked_insn false
          (complete_vm_exit reason qual)
          (pure 2))
      | .X87Freeze () =>
        (do
          (simd_fp_abort ())
          writeReg locked_insn false
          writeReg system_state SysHalted
          (pure 0))
      | e => sailThrow (e))

def ptc_speculate_one (_ : Unit) : SailM Unit := do
  let cr2 ← do readReg CR2
  let prev_cr2 ← do readReg pf_prev_cr2
  let gpa ← do (pure (← readReg vmcs).guest_physical_address)
  let len ← do (pure (← readReg vmcs).exit_instr_length)
  writeReg ptc_speculating true
  let linear ← (( do (undefined_bitvector 64) ) : SailM qword )
  sailTryCatch ((do
      let _ ← do (translate_addr linear PT_Implicit)
      (pure ()))) (fun the_exception => 
    match the_exception with
      | _ => (pure ()))
  if ((← readReg ept_active) : Bool)
  then
    (do
      let gpa2 ← (( do (undefined_bitvector 64) ) : SailM qword )
      sailTryCatch ((do
          let _ ← do (ept_translate gpa2 PT_Read)
          (pure ()))) (fun the_exception => 
        match the_exception with
          | _ => (pure ())))
  else (pure ())
  writeReg ptc_speculating false
  writeReg CR2 cr2
  writeReg pf_prev_cr2 prev_cr2
  writeReg vmcs { (← readReg vmcs) with guest_physical_address := gpa }
  writeReg vmcs { (← readReg vmcs) with exit_instr_length := len }

def ptc_speculate (_ : Unit) : SailM Unit := do
  let speculate ← (( do (undefined_bool ()) ) : SailM Bool )
  if (((← readReg system_mode) && (((BitVec.access (← readReg CR0) 31) == 1#1) && speculate)) : Bool)
  then
    (do
      let n ← (( do (undefined_bitvector 16) ) : SailM (BitVec 16) )
      let loop_i_lower := 1
      let loop_i_upper := (BitVec.toNatInt n)
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do (ptc_speculate_one ())
      (pure loop_vars))
  else (pure ())

/-- Type quantifiers: k_ex1350630_ : Bool -/
def vmx_trap_exit (reason : (BitVec 32)) (tf_at_start : Bool) : SailM Unit := do
  let bs ← (( do
    if ((((← readReg ss_shadow) != 2) && (tf_at_start && (! (← readReg event_delivered)))) : Bool)
    then (pure 0x0000000000004000#64)
    else (pure (zeros (n := 64))) ) : SailM qword )
  let dbp ← (( do
    if (((← readReg ss_shadow) != 2) : Bool)
    then readReg pending_dbp
    else (pure 0x0#4) ) : SailM (BitVec 4) )
  let enabled_bp : qword :=
    if ((dbp != 0x0#4) : Bool)
    then 0x0000000000001000#64
    else (zeros (n := 64))
  writeReg vmcs { (← readReg vmcs) with guest_pending_dbg_exc := (bs ||| (enabled_bp ||| (zero_extend
          (m := 64) dbp))) }
  writeReg vmcs { (← readReg vmcs) with exit_instr_length := 0x00000000#32 }
  writeReg ss_shadow (← do
    match (← readReg ss_shadow) with
    | 2 => (pure 1)
    | _ => (pure 0))
  writeReg sti_shadow (← do
    match (← readReg sti_shadow) with
    | 2 => (pure 1)
    | _ => (pure 0))
  (complete_vm_exit reason (zeros (n := 64)))

/-- Type quantifiers: k_ex1350631_ : Bool -/
def vmx_mtf_after_event (armed : Bool) : SailM Unit := do
  if (((armed || (← readReg vmx_mtf_pending)) && ((← readReg in_vmx_non_root) && ((! (← readReg fault_pending)) && (((← readReg system_state) == SysRunning) || ((← readReg system_state) == SysHalted))))) : Bool)
  then
    (do
      writeReg vmx_mtf_pending false
      writeReg vmcs { (← readReg vmcs) with guest_pending_dbg_exc := (zeros (n := 64)) }
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := 0x00000000#32 }
      (complete_vm_exit VMEXIT_MONITOR_TRAP (zeros (n := 64))))
  else (pure ())

def step (_ : Unit) : SailM Unit := SailME.run do
  if (((← readReg system_state) == SysWaitForSIPI) : Bool)
  then (pure ())
  else
    (do
      (ptc_speculate ())
      writeReg fault_pending false
      writeReg event_delivered false
      writeReg vectoring_info (zeros (n := 32))
      writeReg locked_insn false
      writeReg rep_trap_rf false
      writeReg vmx_tpr_below_pending false
      writeReg rep_keep_flags false
      if (((← readReg ss_shadow) != 1) : Bool)
      then
        (do
          writeReg pending_dbp 0x0#4
          writeReg open_dbp 0x0#4)
      else (pure ())
      if (((← readReg system_mode) && ((! (← readReg in_smm)) && (← (__check_pending_smi ())))) : Bool)
      then
        (do
          (deliver_smi ()))
      else
        (do
          let mtf_armed ← (( do
            (pure ((← readReg in_vmx_non_root) && ((BitVec.access
                    (← readReg vmcs).primary_proc_controls 27) == 1#1))) ) : SailME Unit Bool )
          let nmi ← do (pure ((← readReg nmi_pending) && (! (← readReg nmi_blocked))))
          if (((← readReg system_mode) && ((nmi || ((← readReg IF_flag) == 1#1)) && (← do
                   (pure (((← readReg ss_shadow) == 0) && (← do
                         (pure ((← readReg sti_shadow) == 0)))))))) : Bool)
          then
            (do
              if (((← readReg in_vmx_non_root) && ((! nmi) && ((BitVec.access
                         (← readReg vmcs).primary_proc_controls 2) == 1#1))) : Bool)
              then
                SailME.throw (← do
                    writeReg vmcs { (← readReg vmcs) with exit_instr_length := 0x00000000#32 }
                    (complete_vm_exit VMEXIT_INTERRUPT_WINDOW (zeros (n := 64))))
              else
                (do
                  let irq_vec ← do
                    if (nmi : Bool)
                    then
                      (do
                        writeReg nmi_pending false
                        writeReg nmi_blocked true
                        (pure EXN_NMI))
                    else (__check_pending_irq ())
                  if (((0 ≤b irq_vec) && (irq_vec ≤b 255)) : Bool)
                  then
                    SailME.throw (← do
                        let vec : exception_vector := irq_vec
                        if (((← readReg in_vmx_non_root) && (nmi && ((BitVec.access
                                   (← readReg vmcs).pin_based_controls 3) == 1#1))) : Bool)
                        then
                          (do
                            writeReg vmcs { (← readReg vmcs) with exit_instr_length := (zeros
                                (n := 32)) }
                            writeReg vmcs { (← readReg vmcs) with exit_interruption_info := 0x80000202#32 }
                            (complete_vm_exit VMEXIT_EXCEPTION_NMI 0x0000000000000202#64))
                        else
                          (do
                            if (((← readReg in_vmx_non_root) && ((! nmi) && ((BitVec.access
                                       (← readReg vmcs).pin_based_controls 0) == 1#1))) : Bool)
                            then
                              (do
                                writeReg vmcs { (← readReg vmcs) with exit_instr_length := 0x00000000#32 }
                                writeReg vmcs { (← readReg vmcs) with exit_interruption_info := (0x80000000#32 ||| (to_bits
                                      (l := 32) vec)) }
                                (complete_vm_exit VMEXIT_EXTERNAL_INT (zeros (n := 64))))
                            else
                              (do
                                if (nmi : Bool)
                                then writeReg next_event_type (some 0b010#3)
                                else (pure ())
                                (deliver_external_int vec)
                                (vmx_mtf_after_event mtf_armed))))
                  else (pure ())))
          else (pure ())
          if ((((← readReg RF) == 0#1) && (← do
                 (pure (((← readReg ss_shadow) != 1) || ((← readReg vendor) == Vendor_AMD))))) : Bool)
          then
            (do
              let lin ← do (pure ((← readReg RIP) + (← (get_seg_base CS))))
              let hits ← do (insn_breakpoint_matches lin true)
              if ((hits != 0x0#4) : Bool)
              then
                SailME.throw (← do
                    (raise_debug_exception (zero_extend (m := 64) hits)
                      (← (insn_breakpoint_matches lin false)))
                    (vmx_mtf_after_event mtf_armed))
              else (pure ()))
          else (pure ())
          writeReg RF 0#1
          writeReg decode_pos (← readReg RIP)
          writeReg insn_start (← readReg RIP)
          writeReg rip_rel_pending false
          writeReg next_rip none
          let saved_rsp ← do (pure (GetElem?.getElem! (← readReg GPR) RSP))
          let saved_rflags ← do (read_rflags ())
          let tf_at_start ← (( do (pure ((← readReg TF) == 1#1)) ) : SailME Unit Bool )
          let step_res ← do (step_execute saved_rsp saved_rflags)
          if ((step_res == 2) : Bool)
          then
            (do
              (vmx_mtf_after_event mtf_armed))
          else
            (do
              let faulted : Bool := (step_res == 1)
              writeReg locked_insn false
              if (((! faulted) && ((← readReg system_state) == SysRunning)) : Bool)
              then
                writeReg RIP (← do
                  match (← readReg next_rip) with
                  | .some t => (pure t)
                  | none => readReg decode_pos)
              else (pure ())
              if (((← readReg vmx_tpr_below_pending) && ((! faulted) && ((← readReg system_state) == SysRunning))) : Bool)
              then
                (do
                  writeReg vmx_tpr_below_pending false
                  (vmx_trap_exit VMEXIT_TPR_BELOW tf_at_start))
              else
                (do
                  if (((! faulted) && ((← readReg in_vmx_non_root) && (((← readReg system_state) == SysRunning) || ((← readReg system_state) == SysHalted)))) : Bool)
                  then
                    (do
                      if ((← readReg vmx_mtf_pending) : Bool)
                      then
                        SailME.throw (← do
                            writeReg vmx_mtf_pending false
                            writeReg vmcs { (← readReg vmcs) with exit_instr_length := 0x00000000#32 }
                            (complete_vm_exit VMEXIT_MONITOR_TRAP (zeros (n := 64))))
                      else
                        (do
                          if (mtf_armed : Bool)
                          then
                            SailME.throw (← do
                                if ((← readReg rep_trap_rf) : Bool)
                                then writeReg RF (← (undefined_bitvector 1))
                                else (pure ())
                                (vmx_trap_exit VMEXIT_MONITOR_TRAP tf_at_start))
                          else (pure ())))
                  else (pure ())
                  if (((! faulted) && (((← readReg system_state) == SysRunning) && (← do
                           (pure ((← readReg ss_shadow) != 2))))) : Bool)
                  then
                    (do
                      let bs ← (( do
                        if ((tf_at_start && (! (← readReg event_delivered))) : Bool)
                        then (pure 0x0000000000004000#64)
                        else (pure (zeros (n := 64))) ) : SailME Unit qword )
                      let status ← (( do
                        (pure (bs ||| (zero_extend (m := 64) (← readReg pending_dbp)))) ) : SailME
                        Unit qword )
                      let open_bps ← (( do
                        (pure ((← do
                              if ((bs != (zeros (n := 64))) : Bool)
                              then (pure 0xF#4)
                              else readReg open_dbp) &&& (Complement.complement
                              (← readReg pending_dbp)))) ) : SailME Unit (BitVec 4) )
                      if ((status != (zeros (n := 64))) : Bool)
                      then
                        (do
                          if ((← readReg rep_trap_rf) : Bool)
                          then writeReg RF (bool_to_bit ((← readReg vendor) == Vendor_Intel))
                          else (pure ())
                          (raise_debug_exception status open_bps))
                      else (pure ()))
                  else (pure ())
                  writeReg ss_shadow (← do
                    match (← readReg ss_shadow) with
                    | 2 => (pure 1)
                    | _ => (pure 0))
                  writeReg sti_shadow (← do
                    match (← readReg sti_shadow) with
                    | 2 => (pure 1)
                    | _ => (pure 0))))))

/-- Type quantifiers: max_steps : Int -/
def run (max_steps : Int) : SailM Unit := do
  let remaining : Int := max_steps
  let remaining ← (( do
    let mut loop_vars := remaining
    while (← (λ remaining => do
        (pure ((remaining >b 0) && ((! (← readReg fault_pending)) && ((← readReg system_state) == SysRunning)))))
        loop_vars)
      do
      let remaining := loop_vars
      loop_vars ← do
        (step ())
        (pure (remaining -i 1))
    (pure loop_vars) ) : SailM Int )
  (pure ())

def sail_main (_ : Unit) : Unit :=
  ()

