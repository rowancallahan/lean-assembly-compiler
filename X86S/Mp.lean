import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.VmxTypes
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.Interrupts
import X86S.Vmx
import X86S.InsnBaseline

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

def init_processor_state (_ : Unit) : SailM Unit := do
  let (signature, _, _, _) ← do (cpuid 0x00000001#32 0x00000000#32)
  (set_mode RealMode)
  writeReg cur_cpl 0
  let loop_i_lower := 0
  let loop_i_upper := 15
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do writeReg GPR (vectorUpdate (← readReg GPR) i (zeros (n := 64)))
  (pure loop_vars)
  writeReg GPR (vectorUpdate (← readReg GPR) RDX (zero_extend (m := 64) signature))
  (write_rflags 0x0000000000000002#64)
  writeReg RF 0#1
  writeReg VIF 0#1
  writeReg VIP 0#1
  writeReg RIP 0x000000000000FFF0#64
  writeReg CR0 (((← readReg CR0) &&& 0x0000000060000000#64) ||| 0x0000000000000010#64)
  writeReg CR2 (zeros (n := 64))
  writeReg CR3 (zeros (n := 64))
  writeReg CR4 (zeros (n := 64))
  writeReg CR8 (zeros (n := 4))
  writeReg EFER (zeros (n := 64))
  let loop_seg_lower := 0
  let loop_seg_upper := 5
  let mut loop_vars_1 := ()
  for seg in [loop_seg_lower:loop_seg_upper:1]i do
    let () := loop_vars_1
    loop_vars_1 ← do
      (write_segreg seg 0x0000#16)
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg (default_seg_desc_cache ()))
  (pure loop_vars_1)
  (write_segreg CS 0xF000#16)
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_base := 0x00000000FFFF0000#64 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_type := 0xB#4 })
  writeReg GDTR_base (zeros (n := 64))
  writeReg GDTR_limit 0xFFFF#16
  writeReg IDTR_base (zeros (n := 64))
  writeReg IDTR_limit 0xFFFF#16
  writeReg LDTR 0x0000#16
  writeReg LDTR_base (zeros (n := 64))
  writeReg LDTR_limit 0x0000FFFF#32
  writeReg LDTR_valid false
  writeReg TR 0x0000#16
  writeReg TR_base (zeros (n := 64))
  writeReg TR_limit 0x0000FFFF#32
  writeReg TR_type 0xB#4
  writeReg DR0 (zeros (n := 64))
  writeReg DR1 (zeros (n := 64))
  writeReg DR2 (zeros (n := 64))
  writeReg DR3 (zeros (n := 64))
  writeReg DR6 0x00000000FFFF0FF0#64
  writeReg DR7 0x0000000000000400#64
  writeReg fault_pending false
  writeReg event_delivered false
  writeReg locked_insn false
  writeReg sw_return_rip none
  writeReg next_rip none
  writeReg ss_shadow 0
  writeReg sti_shadow 0
  writeReg pending_dbp 0x0#4
  writeReg open_dbp 0x0#4
  writeReg rep_trap_rf false
  writeReg exception_depth 0
  writeReg umonitor_armed false
  writeReg ept_active false
  let _ : Unit := (__tlb_flush ())
  writeReg system_state (← do
    if (((BitVec.access (← (__rdmsr 0x0000001B#32)) 8) == 1#1) : Bool)
    then (pure SysRunning)
    else (pure SysWaitForSIPI))

def x86_init_signal (_ : Unit) : SailM Bool := do
  if (((← readReg in_smm) || (← readReg in_vmx_root)) : Bool)
  then (pure false)
  else
    (do
      if ((← readReg in_vmx_non_root) : Bool)
      then
        (do
          writeReg vmcs { (← readReg vmcs) with exit_instr_length := (zeros (n := 32)) }
          (complete_vm_exit VMEXIT_INIT_SIGNAL (zeros (n := 64)))
          (pure true))
      else
        (do
          (init_processor_state ())
          (pure true)))

def x86_startup_ipi (vector : (BitVec 8)) : SailM Bool := do
  if ((bne (← readReg system_state) SysWaitForSIPI) : Bool)
  then (pure false)
  else
    (do
      if ((← readReg in_vmx_non_root) : Bool)
      then
        (do
          writeReg vmcs { (← readReg vmcs) with exit_instr_length := (zeros (n := 32)) }
          (complete_vm_exit VMEXIT_SIPI (zero_extend (m := 64) vector))
          (pure true))
      else
        (do
          (write_segreg CS (vector +++ 0x00#8))
          writeReg SegCache (vectorUpdate (← readReg SegCache) CS
            { (GetElem?.getElem! (← readReg SegCache) CS) with seg_base := (zero_extend (m := 64)
                (vector +++ 0x000#12)) })
          writeReg RIP (zeros (n := 64))
          writeReg system_state SysRunning
          (pure true)))

