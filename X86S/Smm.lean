import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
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

def smram_state_addr (offset : (BitVec 16)) : SailM (BitVec 64) := do
  (pure (((0x00000000#32 +++ (← readReg smbase)) + 0x0000000000008000#64) + (zero_extend (m := 64)
        offset)))

def smram_save64 (offset : (BitVec 16)) (v : (BitVec 64)) : SailM Unit := do
  (phys_write (n := 64) (← (smram_state_addr offset)) v)

def smram_save32 (offset : (BitVec 16)) (v : (BitVec 32)) : SailM Unit := do
  (phys_write (n := 32) (← (smram_state_addr offset)) v)

def smram_save16 (offset : (BitVec 16)) (v : (BitVec 16)) : SailM Unit := do
  (phys_write (n := 16) (← (smram_state_addr offset)) v)

def smram_load64 (offset : (BitVec 16)) : SailM (BitVec 64) := do
  (phys_read (n := 64) (← (smram_state_addr offset)))

def smram_load32 (offset : (BitVec 16)) : SailM (BitVec 32) := do
  (phys_read (n := 32) (← (smram_state_addr offset)))

def smram_load16 (offset : (BitVec 16)) : SailM (BitVec 16) := do
  (phys_read (n := 16) (← (smram_state_addr offset)))

def undefined_SmmDescriptorState (_ : Unit) : SailM SmmDescriptorState := do
  (pure { segments := ← (undefined_vector 6 (← (undefined_SegDescCache ())))
          cpl := ← (undefined_range 0 3)
          gdt_limit := ← (undefined_bitvector 16)
          idt_limit := ← (undefined_bitvector 16)
          ldt_limit := ← (undefined_bitvector 32)
          ldt_valid := ← (undefined_bool ())
          tss_base := ← (undefined_bitvector 64)
          tss_limit := ← (undefined_bitvector 32)
          tss_type := ← (undefined_bitvector 4) })

def deliver_smi (_ : Unit) : SailM Unit := do
  (smram_save64 0x7F5C#16 (← (read_gpr (os := 64) RAX)))
  (smram_save64 0x7F64#16 (← (read_gpr (os := 64) RCX)))
  (smram_save64 0x7F6C#16 (← (read_gpr (os := 64) RDX)))
  (smram_save64 0x7F74#16 (← (read_gpr (os := 64) RBX)))
  (smram_save64 0x7F7C#16 (← (read_gpr (os := 64) RSP)))
  (smram_save64 0x7F84#16 (← (read_gpr (os := 64) RBP)))
  (smram_save64 0x7F8C#16 (← (read_gpr (os := 64) RSI)))
  (smram_save64 0x7F94#16 (← (read_gpr (os := 64) RDI)))
  (smram_save64 0x7F54#16 (← (read_gpr (os := 64) R8)))
  (smram_save64 0x7F4C#16 (← (read_gpr (os := 64) R9)))
  (smram_save64 0x7F44#16 (← (read_gpr (os := 64) R10)))
  (smram_save64 0x7F3C#16 (← (read_gpr (os := 64) R11)))
  (smram_save64 0x7F34#16 (← (read_gpr (os := 64) R12)))
  (smram_save64 0x7F2C#16 (← (read_gpr (os := 64) R13)))
  (smram_save64 0x7F24#16 (← (read_gpr (os := 64) R14)))
  (smram_save64 0x7F1C#16 (← (read_gpr (os := 64) R15)))
  (smram_save64 0x7FD8#16 (← readReg RIP))
  (smram_save64 0x7FE8#16 (← (read_rflags ())))
  (smram_save64 0x7FF8#16 (← readReg CR0))
  (smram_save64 0x7FF0#16 (← readReg CR3))
  (smram_save64 0x7FE0#16 (← readReg EFER))
  (smram_save64 0x7E40#16 (← readReg CR4))
  (smram_save64 0x7FD0#16 (← readReg DR6))
  (smram_save64 0x7FC8#16 (← readReg DR7))
  (smram_save32 0x7FA8#16 (zero_extend (m := 32) (← (read_segreg ES))))
  (smram_save32 0x7FAC#16 (zero_extend (m := 32) (← (read_segreg CS))))
  (smram_save32 0x7FB0#16 (zero_extend (m := 32) (← (read_segreg SS))))
  (smram_save32 0x7FB4#16 (zero_extend (m := 32) (← (read_segreg DS))))
  (smram_save32 0x7FB8#16 (zero_extend (m := 32) (← (read_segreg FS))))
  (smram_save32 0x7FBC#16 (zero_extend (m := 32) (← (read_segreg GS))))
  (smram_save32 0x7FC0#16 (zero_extend (m := 32) (← readReg LDTR)))
  (smram_save32 0x7FC4#16 (zero_extend (m := 32) (← readReg TR)))
  writeReg smm_descriptors { segments := ← readReg SegCache
                             cpl := ← readReg cur_cpl
                             gdt_limit := ← readReg GDTR_limit
                             idt_limit := ← readReg IDTR_limit
                             ldt_limit := ← readReg LDTR_limit
                             ldt_valid := ← readReg LDTR_valid
                             tss_base := ← readReg TR_base
                             tss_limit := ← readReg TR_limit
                             tss_type := ← readReg TR_type }
  (smram_save32 0x7E8C#16 (Sail.BitVec.extractLsb (← readReg GDTR_base) 31 0))
  (smram_save32 0x7DD0#16 (Sail.BitVec.extractLsb (← readReg GDTR_base) 63 32))
  (smram_save32 0x7E94#16 (Sail.BitVec.extractLsb (← readReg IDTR_base) 31 0))
  (smram_save32 0x7DD8#16 (Sail.BitVec.extractLsb (← readReg IDTR_base) 63 32))
  (smram_save32 0x7E9C#16 (Sail.BitVec.extractLsb (← readReg LDTR_base) 31 0))
  (smram_save32 0x7DD4#16 (Sail.BitVec.extractLsb (← readReg LDTR_base) 63 32))
  (smram_save32 0x7EF8#16 (← readReg smbase))
  (smram_save32 0x7EFC#16 0x00030064#32)
  (smram_save16 0x7F02#16
    (← do
      if (((← readReg system_state) == SysHalted) : Bool)
      then (pure 0x0001#16)
      else (pure 0x0000#16)))
  (smram_save16 0x7F00#16 0x0000#16)
  if (((← readReg vendor) == Vendor_Intel) : Bool)
  then
    (do
      let loop_i_lower := 0
      let loop_i_upper := 15
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          writeReg GPR (vectorUpdate (← readReg GPR) i (← (undefined_bitvector 64)))
      (pure loop_vars)
      writeReg DR6 (← (dr6_with_reserved_bits (← (undefined_bitvector 64)))))
  else (pure ())
  let _ : Unit := (__tlb_flush ())
  writeReg CR0 ((← readReg CR0) &&& (Complement.complement (0x000000008000000D#64 : qword)))
  writeReg CR4 0x0000000000000000#64
  writeReg pae_pdptes none
  (write_rflags 0x0000000000000002#64)
  writeReg RF 0#1
  writeReg VIF 0#1
  writeReg VIP 0#1
  writeReg EFER 0x0000000000000000#64
  writeReg RIP 0x0000000000008000#64
  (write_segreg CS (Sail.BitVec.extractLsb (← readReg smbase) 19 4))
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_base := ← (pure (0x00000000#32 +++ (← readReg smbase))) })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_limit := 0xFFFFFFFF#32 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_type := 0x3#4 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_dpl := 0 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_s := 1#1 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_present := 1#1 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_db := 0#1 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_l := 0#1 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_g := 0#1 })
  let loop_seg_lower := 0
  let loop_seg_upper := 5
  let mut loop_vars_1 := ()
  for seg in [loop_seg_lower:loop_seg_upper:1]i do
    let () := loop_vars_1
    loop_vars_1 ← do
      if ((seg != CS) : Bool)
      then
        (do
          (write_segreg seg 0x0000#16)
          writeReg SegCache (vectorUpdate (← readReg SegCache) seg
            { (GetElem?.getElem! (← readReg SegCache) seg) with seg_base := 0x0000000000000000#64 })
          writeReg SegCache (vectorUpdate (← readReg SegCache) seg
            { (GetElem?.getElem! (← readReg SegCache) seg) with seg_limit := 0xFFFFFFFF#32 })
          writeReg SegCache (vectorUpdate (← readReg SegCache) seg
            { (GetElem?.getElem! (← readReg SegCache) seg) with seg_type := 0x3#4 })
          writeReg SegCache (vectorUpdate (← readReg SegCache) seg
            { (GetElem?.getElem! (← readReg SegCache) seg) with seg_dpl := 0 })
          writeReg SegCache (vectorUpdate (← readReg SegCache) seg
            { (GetElem?.getElem! (← readReg SegCache) seg) with seg_s := 1#1 })
          writeReg SegCache (vectorUpdate (← readReg SegCache) seg
            { (GetElem?.getElem! (← readReg SegCache) seg) with seg_present := 1#1 })
          writeReg SegCache (vectorUpdate (← readReg SegCache) seg
            { (GetElem?.getElem! (← readReg SegCache) seg) with seg_db := 0#1 })
          writeReg SegCache (vectorUpdate (← readReg SegCache) seg
            { (GetElem?.getElem! (← readReg SegCache) seg) with seg_l := 0#1 })
          writeReg SegCache (vectorUpdate (← readReg SegCache) seg
            { (GetElem?.getElem! (← readReg SegCache) seg) with seg_g := 0#1 }))
      else (pure ())
  (pure loop_vars_1)
  writeReg DR7 0x0000000000000400#64
  writeReg smm_saved_nmi_blocked (← readReg nmi_blocked)
  writeReg nmi_blocked true
  writeReg in_smm true
  writeReg cur_mode RealMode
  writeReg cur_cpl 0
  writeReg system_state SysRunning

def exec_rsm (_ : Unit) : SailM Unit := do
  if ((! (← readReg in_smm)) : Bool)
  then (raise_UD ())
  else (pure ())
  let new_smbase ← (( do (smram_load32 0x7EF8#16) ) : SailM dword )
  writeReg CR0 (← (smram_load64 0x7FF8#16))
  writeReg CR3 (← (smram_load64 0x7FF0#16))
  writeReg EFER (← (smram_load64 0x7FE0#16))
  writeReg CR4 (← (smram_load64 0x7E40#16))
  writeReg pae_pdptes (← do
    if ((((← readReg vendor) == Vendor_Intel) && (((BitVec.access (← readReg CR0) 31) == 1#1) && (((BitVec.access
                 (← readReg CR4) 5) == 1#1) && ((BitVec.access (← readReg EFER) 10) == 0#1)))) : Bool)
    then (pure (some (← (read_pae_pdptes (← readReg CR3)))))
    else (pure none))
  let _ : Unit := (__tlb_flush ())
  let restored_flags ← do (smram_load64 0x7FE8#16)
  (write_rflags restored_flags)
  writeReg RF (BitVec.access restored_flags 16)
  writeReg VIF (BitVec.access restored_flags 19)
  writeReg VIP (BitVec.access restored_flags 20)
  writeReg RIP (← (smram_load64 0x7FD8#16))
  writeReg DR6 (← (smram_load64 0x7FD0#16))
  writeReg DR7 (← (smram_load64 0x7FC8#16))
  (write_gpr (os := 64) RAX (← (smram_load64 0x7F5C#16)))
  (write_gpr (os := 64) RCX (← (smram_load64 0x7F64#16)))
  (write_gpr (os := 64) RDX (← (smram_load64 0x7F6C#16)))
  (write_gpr (os := 64) RBX (← (smram_load64 0x7F74#16)))
  (write_gpr (os := 64) RSP (← (smram_load64 0x7F7C#16)))
  (write_gpr (os := 64) RBP (← (smram_load64 0x7F84#16)))
  (write_gpr (os := 64) RSI (← (smram_load64 0x7F8C#16)))
  (write_gpr (os := 64) RDI (← (smram_load64 0x7F94#16)))
  (write_gpr (os := 64) R8 (← (smram_load64 0x7F54#16)))
  (write_gpr (os := 64) R9 (← (smram_load64 0x7F4C#16)))
  (write_gpr (os := 64) R10 (← (smram_load64 0x7F44#16)))
  (write_gpr (os := 64) R11 (← (smram_load64 0x7F3C#16)))
  (write_gpr (os := 64) R12 (← (smram_load64 0x7F34#16)))
  (write_gpr (os := 64) R13 (← (smram_load64 0x7F2C#16)))
  (write_gpr (os := 64) R14 (← (smram_load64 0x7F24#16)))
  (write_gpr (os := 64) R15 (← (smram_load64 0x7F1C#16)))
  (write_segreg ES (← (smram_load16 0x7FA8#16)))
  (write_segreg CS (← (smram_load16 0x7FAC#16)))
  (write_segreg SS (← (smram_load16 0x7FB0#16)))
  (write_segreg DS (← (smram_load16 0x7FB4#16)))
  (write_segreg FS (← (smram_load16 0x7FB8#16)))
  (write_segreg GS (← (smram_load16 0x7FBC#16)))
  writeReg SegCache (← readReg smm_descriptors).segments
  writeReg cur_cpl (← readReg smm_descriptors).cpl
  writeReg LDTR (← (smram_load16 0x7FC0#16))
  writeReg LDTR_base ((← (smram_load32 0x7DD4#16)) +++ (← (smram_load32 0x7E9C#16)))
  writeReg LDTR_limit (← readReg smm_descriptors).ldt_limit
  writeReg LDTR_valid (← readReg smm_descriptors).ldt_valid
  writeReg TR (← (smram_load16 0x7FC4#16))
  writeReg TR_base (← readReg smm_descriptors).tss_base
  writeReg TR_limit (← readReg smm_descriptors).tss_limit
  writeReg TR_type (← readReg smm_descriptors).tss_type
  writeReg GDTR_limit (← readReg smm_descriptors).gdt_limit
  writeReg IDTR_limit (← readReg smm_descriptors).idt_limit
  writeReg GDTR_base ((shiftl (zero_extend (m := 64) (← (smram_load32 0x7DD0#16))) 32) ||| (zero_extend
      (m := 64) (← (smram_load32 0x7E8C#16))))
  writeReg IDTR_base ((shiftl (zero_extend (m := 64) (← (smram_load32 0x7DD8#16))) 32) ||| (zero_extend
      (m := 64) (← (smram_load32 0x7E94#16))))
  if (((BitVec.access (← readReg EFER) 10) == 1#1) : Bool)
  then
    (do
      if (((GetElem?.getElem! (← readReg SegCache) CS).seg_l == 1#1) : Bool)
      then writeReg cur_mode LongMode
      else writeReg cur_mode CompatibilityMode)
  else
    (do
      if (((BitVec.access (← readReg CR0) 0) == 1#1) : Bool)
      then
        writeReg cur_mode (if (((BitVec.access restored_flags 17) == 1#1) : Bool)
        then Virtual8086Mode
        else ProtectedMode)
      else writeReg cur_mode RealMode)
  if (((← readReg cur_mode) == Virtual8086Mode) : Bool)
  then
    (do
      writeReg cur_cpl 3
      let loop_seg_lower := 0
      let loop_seg_upper := 5
      let mut loop_vars := ()
      for seg in [loop_seg_lower:loop_seg_upper:1]i do
        let () := loop_vars
        loop_vars ← do (load_vm86_segment seg (← (read_segreg seg)))
      (pure loop_vars))
  else
    (do
      if (((← readReg cur_mode) == RealMode) : Bool)
      then writeReg cur_cpl 0
      else (pure ()))
  if (((BitVec.access (← (smram_load16 0x7F02#16)) 0) == 1#1) : Bool)
  then writeReg system_state SysHalted
  else (pure ())
  writeReg smbase new_smbase
  writeReg nmi_blocked (← readReg smm_saved_nmi_blocked)
  writeReg in_smm false
  writeReg next_rip (some (← readReg RIP))

