import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.VmxTypes
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.Paging
import X86S.Interrupts
import X86S.Vm86
import X86S.Operands
import X86S.Branchless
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

def vmx_succeed (_ : Unit) : SailM Unit := do
  writeReg CF 0#1
  writeReg PF 0#1
  writeReg AF 0#1
  writeReg ZF 0#1
  writeReg SF 0#1
  writeReg OF 0#1

def vmx_fail_valid (error_number : (BitVec 32)) : SailM Unit := do
  writeReg CF 0#1
  writeReg PF 0#1
  writeReg AF 0#1
  writeReg ZF 1#1
  writeReg SF 0#1
  writeReg OF 0#1
  writeReg vmcs { (← readReg vmcs) with vm_instruction_error := error_number }

def vmx_fail_invalid (_ : Unit) : SailM Unit := do
  writeReg CF 1#1
  writeReg PF 0#1
  writeReg AF 0#1
  writeReg ZF 0#1
  writeReg SF 0#1
  writeReg OF 0#1

def vmx_valid_region (pa : (BitVec 64)) : Bool :=
  (((Sail.BitVec.extractLsb pa 11 0) == 0x000#12) && ((Sail.BitVec.extractLsb pa 63 39) == (zeros
        (n := ((63 -i 39) +i 1)))))

def vmx_fail (error_number : (BitVec 32)) : SailM Unit := do
  match (← readReg vmcs_ptr) with
  | none => (vmx_fail_invalid ())
  | .some _ => (vmx_fail_valid error_number)

def vmx_tpr_shadow (_ : Unit) : SailM Bool := do
  (pure ((← readReg in_vmx_non_root) && ((BitVec.access (← readReg vmcs).primary_proc_controls
          21) == 1#1)))

def read_vtpr (_ : Unit) : SailM (BitVec 32) := do
  (mem_read_event (n := 32) acc_implicit
    ((← readReg vmcs).virtual_apic_page_addr + 0x0000000000000080#64))

def vmx_valid_eptp (eptp : (BitVec 64)) : Bool :=
  ((((Sail.BitVec.extractLsb eptp 11 0) == 0x018#12) || ((Sail.BitVec.extractLsb eptp 11 0) == 0x01E#12)) && ((Sail.BitVec.extractLsb
        eptp 63 39) == (zeros (n := ((63 -i 39) +i 1)))))

def VMX_PIN_ALLOWED1 : dword := 0x0000001F#32

def VMX_PRIMARY_ALLOWED1 : dword := 0xDFB9FBFE#32

def VMX_SECONDARY_ALLOWED1 : dword := 0x001030EA#32

def VMX_BASIC : qword := 0x0098040000000001#64

def VMX_PINBASED_CTLS : qword := (VMX_PIN_ALLOWED1 +++ 0x00000016#32)

def VMX_PROCBASED_CTLS : qword := (VMX_PRIMARY_ALLOWED1 +++ 0x0401E172#32)

def VMX_EXIT_CTLS : qword := 0x003FEFFF0003EDFF#64

def VMX_ENTRY_CTLS : qword := 0x0000D3FF000011FF#64

def VMX_TRUE_PINBASED_CTLS : qword := (VMX_PIN_ALLOWED1 +++ 0x00000016#32)

def VMX_TRUE_PROCBASED_CTLS : qword := (VMX_PRIMARY_ALLOWED1 +++ 0x04006172#32)

def VMX_TRUE_EXIT_CTLS : qword := 0x003FEFFF0003EDFB#64

def VMX_TRUE_ENTRY_CTLS : qword := 0x0000D3FF000011FB#64

def VMX_PROCBASED_CTLS2 : qword := (VMX_SECONDARY_ALLOWED1 +++ 0x00000000#32)

def VMX_CR0_FIXED0 : qword := 0x0000000080000021#64

def VMX_CR0_FIXED1 : qword := 0x00000000FFFFFFFF#64

def VMX_CR4_FIXED0 : qword := 0x0000000000002000#64

/-- Type quantifiers: k_ex1350268_ : Bool -/
def vmx_valid_cr0 (value : (BitVec 64)) (unrestricted : Bool) : Bool :=
  let required := VMX_CR0_FIXED0
  let required : (BitVec 64) := (BitVec.update required 0 (bool_to_bit (! unrestricted)))
  let required : (BitVec 64) := (BitVec.update required 31 (BitVec.access required 0))
  (((value &&& required) == required) && ((value &&& VMX_CR0_FIXED1) == value))

def vmx_valid_cr4 (value : (BitVec 64)) : SailM Bool := do
  (pure (((value &&& VMX_CR4_FIXED0) == VMX_CR4_FIXED0) && ((value &&& (← (cr4_supported_mask ()))) == value)))

def vmx_ctls_ok (value : (BitVec 32)) (cap : (BitVec 64)) : Bool :=
  (((value &&& (Sail.BitVec.extractLsb cap 31 0)) == (Sail.BitVec.extractLsb cap 31 0)) && ((value &&& (Complement.complement
          (Sail.BitVec.extractLsb cap 63 32))) == (zeros (n := 32))))

def vmx_phys_ok (pa : (BitVec 64)) : Bool :=
  (phys_addr_ok pa)

def vmx_valid_msr_list (addr : (BitVec 64)) (count : (BitVec 32)) : Bool :=
  let last : qword := (BitVec.subInt (addr + (shiftl (zero_extend (m := 64) count) 4)) 1)
  ((count == (zeros (n := 32))) || (((Sail.BitVec.extractLsb addr 3 0) == 0x0#4) && ((Sail.BitVec.extractLsb
          (addr ||| last) 63 39) == (zeros (n := ((63 -i 39) +i 1))))))

def vmx_injection_ok (_ : Unit) : SailM Bool := do
  let info ← do (pure (← readReg vmcs).entry_interruption_info)
  let vec : (BitVec 8) := (Sail.BitVec.extractLsb info 7 0)
  let typ : (BitVec 3) := (Sail.BitVec.extractLsb info 10 8)
  let unrestricted ← (( do
    (pure (((BitVec.access (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
            (← readReg vmcs).secondary_proc_controls 7) == 1#1))) ) : SailM Bool )
  let wants_ec ← (( do
    (pure (((! unrestricted) || ((BitVec.access (← readReg vmcs).guest_cr0 0) == 1#1)) && ((typ == 0b011#3) && ((vec == 0x08#8) || ((vec == 0x0A#8) || ((vec == 0x0B#8) || ((vec == 0x0C#8) || ((vec == 0x0D#8) || ((vec == 0x0E#8) || (vec == 0x11#8))))))))))
    ) : SailM Bool )
  let len ← do (pure (BitVec.toNatInt (← readReg vmcs).entry_instr_length))
  (pure (((typ != 0b111#3) || (vec == 0x00#8)) && ((typ != 0b001#3) && (((typ != 0b010#3) || (vec == 0x02#8)) && (((typ != 0b011#3) || (((BitVec.toNatInt
                  vec) ≤b 31) : Bool)) && ((((BitVec.access info 11) == 1#1) == wants_ec) && ((((BitVec.access
                      info 11) == 0#1) || ((Sail.BitVec.extractLsb
                      (← readReg vmcs).entry_exception_errcode 31 16) == (zeros
                      (n := ((31 -i 16) +i 1))))) && (((Sail.BitVec.extractLsb info 30 12) == (zeros
                      (n := ((30 -i 12) +i 1)))) && ((! ((typ == 0b100#3) || ((typ == 0b101#3) || (typ == 0b110#3)))) || ((1 ≤b len) && (len ≤b 15)))))))))))

def vmx_pat_ok (pat : (BitVec 64)) : Bool := Id.run do
  let ok : Bool := true
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := ok
  for i in [loop_i_lower:loop_i_upper:1]i do
    let ok := loop_vars
    loop_vars :=
      let t : (BitVec 8) := (Sail.BitVec.extractLsb pat ((8 *i i) +i 7) (8 *i i))
      if ((! ((t == 0x00#8) || ((t == 0x01#8) || ((t == 0x04#8) || ((t == 0x05#8) || ((t == 0x06#8) || (t == 0x07#8))))))) : Bool)
      then false
      else ok
  (pure loop_vars)

def check_vmentry_controls (_ : Unit) : SailM Bool := SailME.run do
  let pin ← do (pure (← readReg vmcs).pin_based_controls)
  let proc1 ← do (pure (← readReg vmcs).primary_proc_controls)
  let exit_ctl ← do (pure (← readReg vmcs).exit_controls)
  let entry_ctl ← do (pure (← readReg vmcs).entry_controls)
  let sec ← (( do
    if (((BitVec.access proc1 31) == 1#1) : Bool)
    then (pure (← readReg vmcs).secondary_proc_controls)
    else (pure (zeros (n := 32))) ) : SailME Bool dword )
  if ((! (vmx_ctls_ok pin VMX_TRUE_PINBASED_CTLS)) : Bool)
  then (pure false)
  else
    (do
      if ((! (vmx_ctls_ok proc1 VMX_TRUE_PROCBASED_CTLS)) : Bool)
      then (pure false)
      else
        (do
          if ((! (vmx_ctls_ok sec VMX_PROCBASED_CTLS2)) : Bool)
          then (pure false)
          else
            (do
              if ((! (vmx_ctls_ok exit_ctl VMX_TRUE_EXIT_CTLS)) : Bool)
              then (pure false)
              else
                (do
                  if ((! (vmx_ctls_ok entry_ctl VMX_TRUE_ENTRY_CTLS)) : Bool)
                  then (pure false)
                  else
                    (do
                      if (((BitVec.toNatInt (← readReg vmcs).cr3_target_count) >b 4) : Bool)
                      then (pure false)
                      else
                        (do
                          if (((BitVec.access proc1 25) == 1#1) : Bool)
                          then
                            (do
                              if ((! (vmx_valid_region (← readReg vmcs).io_bitmap_a)) : Bool)
                              then SailME.throw (false : Bool)
                              else
                                (do
                                  if ((! (vmx_valid_region (← readReg vmcs).io_bitmap_b)) : Bool)
                                  then SailME.throw (false : Bool)
                                  else (pure ())))
                          else (pure ())
                          if ((((BitVec.access proc1 28) == 1#1) && (! (vmx_valid_region
                                   (← readReg vmcs).msr_bitmap))) : Bool)
                          then (pure false)
                          else
                            (do
                              if (((BitVec.access proc1 21) == 1#1) : Bool)
                              then
                                (do
                                  if ((! (vmx_valid_region (← readReg vmcs).virtual_apic_page_addr)) : Bool)
                                  then SailME.throw (false : Bool)
                                  else
                                    (do
                                      if (((Sail.BitVec.extractLsb (← readReg vmcs).tpr_threshold
                                             31 4) != (zeros (n := ((31 -i 4) +i 1)))) : Bool)
                                      then SailME.throw (false : Bool)
                                      else
                                        (do
                                          let vtpr ← do (read_vtpr ())
                                          if (((BitVec.toNatInt
                                                 (Sail.BitVec.extractLsb
                                                   (← readReg vmcs).tpr_threshold 3 0)) >b (BitVec.toNatInt
                                                 (Sail.BitVec.extractLsb vtpr 7 4))) : Bool)
                                          then SailME.throw (false : Bool)
                                          else (pure ()))))
                              else (pure ())
                              if ((((BitVec.access sec 1) == 1#1) && (! (vmx_valid_eptp
                                       (← readReg vmcs).ept_pointer))) : Bool)
                              then (pure false)
                              else
                                (do
                                  if ((((BitVec.access sec 5) == 1#1) && ((← readReg vmcs).vpid == 0x0000#16)) : Bool)
                                  then (pure false)
                                  else
                                    (do
                                      if ((((BitVec.access sec 7) == 1#1) && ((BitVec.access sec 1) == 0#1)) : Bool)
                                      then (pure false)
                                      else
                                        (do
                                          if (((BitVec.access sec 13) == 1#1) : Bool)
                                          then
                                            (do
                                              if (((Sail.BitVec.extractLsb
                                                     (← readReg vmcs).vm_function_controls 63 1) != (zeros
                                                     (n := ((63 -i 1) +i 1)))) : Bool)
                                              then SailME.throw (false : Bool)
                                              else
                                                (do
                                                  if ((((BitVec.access
                                                           (← readReg vmcs).vm_function_controls 0) == 1#1) && (((BitVec.access
                                                             sec 1) == 0#1) || (! (vmx_valid_region
                                                             (← readReg vmcs).eptp_list_address)))) : Bool)
                                                  then SailME.throw (false : Bool)
                                                  else (pure ())))
                                          else (pure ())
                                          if ((! (vmx_valid_msr_list
                                                 (← readReg vmcs).exit_msr_store_addr
                                                 (← readReg vmcs).exit_msr_store_count)) : Bool)
                                          then (pure false)
                                          else
                                            (do
                                              if ((! (vmx_valid_msr_list
                                                     (← readReg vmcs).exit_msr_load_addr
                                                     (← readReg vmcs).exit_msr_load_count)) : Bool)
                                              then (pure false)
                                              else
                                                (do
                                                  if ((! (vmx_valid_msr_list
                                                         (← readReg vmcs).entry_msr_load_addr
                                                         (← readReg vmcs).entry_msr_load_count)) : Bool)
                                                  then (pure false)
                                                  else
                                                    (do
                                                      if ((((BitVec.access
                                                               (← readReg vmcs).entry_interruption_info
                                                               31) == 1#1) && (! (← (vmx_injection_ok
                                                                 ())))) : Bool)
                                                      then (pure false)
                                                      else (pure true))))))))))))))

def valid_vm86_segment (selector : (BitVec 16)) (base : (BitVec 64)) (limit : (BitVec 32)) (access : (BitVec 32)) : Bool :=
  ((base == (shiftl (zero_extend (m := 64) selector) 4)) && ((limit == 0x0000FFFF#32) && (access == 0x000000F3#32)))

def vmx_seg_common_ok (limit : (BitVec 32)) (access : (BitVec 32)) : Bool :=
  (((BitVec.access access 7) == 1#1) && (((Sail.BitVec.extractLsb access 11 8) == 0x0#4) && (((Sail.BitVec.extractLsb
            access 31 17) == (zeros (n := ((31 -i 17) +i 1)))) && ((((Sail.BitVec.extractLsb limit
                11 0) == 0xFFF#12) || ((BitVec.access access 15) == 0#1)) && (((Sail.BitVec.extractLsb
                limit 31 20) == 0x000#12) || ((BitVec.access access 15) == 1#1))))))

/-- Type quantifiers: k_ex1350269_ : Bool -/
def vmx_data_seg_ok (sel : (BitVec 16)) (limit : (BitVec 32)) (access : (BitVec 32)) (unrestricted : Bool) : Bool :=
  (((BitVec.access access 16) == 1#1) || (((BitVec.access access 0) == 1#1) && ((((BitVec.access
              access 3) == 0#1) || ((BitVec.access access 1) == 1#1)) && (((BitVec.access access 4) == 1#1) && ((unrestricted || (((Sail.BitVec.extractLsb
                    access 3 2) == 0b11#2) || (((BitVec.toNatInt (Sail.BitVec.extractLsb access 6 5)) ≥b (BitVec.toNatInt
                    (Sail.BitVec.extractLsb sel 1 0))) : Bool))) && (vmx_seg_common_ok limit access))))))

/-- Type quantifiers: k_ex1350272_ : Bool, k_ex1350271_ : Bool, k_ex1350270_ : Bool -/
def check_vmentry_guest_segments (ia32e : Bool) (unrestricted : Bool) (vm86 : Bool) : SailM Bool := SailME.run do
  let cs_ar ← do (pure (← readReg vmcs).guest_cs_access)
  let ss_ar ← do (pure (← readReg vmcs).guest_ss_access)
  let tr_ar ← do (pure (← readReg vmcs).guest_tr_access)
  let ldtr_ar ← do (pure (← readReg vmcs).guest_ldtr_access)
  let ldtr_usable : Bool := ((BitVec.access ldtr_ar 16) == 0#1)
  if (((BitVec.access (← readReg vmcs).guest_tr_selector 2) == 1#1) : Bool)
  then (pure false)
  else
    (do
      if ((ldtr_usable && ((BitVec.access (← readReg vmcs).guest_ldtr_selector 2) == 1#1)) : Bool)
      then (pure false)
      else
        (do
          if (((! vm86) && ((! unrestricted) && ((Sail.BitVec.extractLsb
                     (← readReg vmcs).guest_ss_selector 1 0) != (Sail.BitVec.extractLsb
                     (← readReg vmcs).guest_cs_selector 1 0)))) : Bool)
          then (pure false)
          else
            (do
              if ((! (← (is_canonical_linear (← readReg vmcs).guest_tr_base))) : Bool)
              then (pure false)
              else
                (do
                  if ((! (← (is_canonical_linear (← readReg vmcs).guest_fs_base))) : Bool)
                  then (pure false)
                  else
                    (do
                      if ((! (← (is_canonical_linear (← readReg vmcs).guest_gs_base))) : Bool)
                      then (pure false)
                      else
                        (do
                          if ((ldtr_usable && (! (← (is_canonical_linear
                                     (← readReg vmcs).guest_ldtr_base)))) : Bool)
                          then (pure false)
                          else
                            (do
                              if (((Sail.BitVec.extractLsb (← readReg vmcs).guest_cs_base 63 32) != (zeros
                                     (n := ((63 -i 32) +i 1)))) : Bool)
                              then (pure false)
                              else
                                (do
                                  if ((((BitVec.access ss_ar 16) == 0#1) && ((Sail.BitVec.extractLsb
                                           (← readReg vmcs).guest_ss_base 63 32) != (zeros
                                           (n := ((63 -i 32) +i 1))))) : Bool)
                                  then (pure false)
                                  else
                                    (do
                                      if ((((BitVec.access (← readReg vmcs).guest_ds_access 16) == 0#1) && ((Sail.BitVec.extractLsb
                                               (← readReg vmcs).guest_ds_base 63 32) != (zeros
                                               (n := ((63 -i 32) +i 1))))) : Bool)
                                      then (pure false)
                                      else
                                        (do
                                          if ((((BitVec.access (← readReg vmcs).guest_es_access 16) == 0#1) && ((Sail.BitVec.extractLsb
                                                   (← readReg vmcs).guest_es_base 63 32) != (zeros
                                                   (n := ((63 -i 32) +i 1))))) : Bool)
                                          then (pure false)
                                          else
                                            (do
                                              if (vm86 : Bool)
                                              then
                                                (do
                                                  if ((! (valid_vm86_segment
                                                         (← readReg vmcs).guest_cs_selector
                                                         (← readReg vmcs).guest_cs_base
                                                         (← readReg vmcs).guest_cs_limit cs_ar)) : Bool)
                                                  then SailME.throw (false : Bool)
                                                  else
                                                    (do
                                                      if ((! (valid_vm86_segment
                                                             (← readReg vmcs).guest_ss_selector
                                                             (← readReg vmcs).guest_ss_base
                                                             (← readReg vmcs).guest_ss_limit ss_ar)) : Bool)
                                                      then SailME.throw (false : Bool)
                                                      else
                                                        (do
                                                          if ((! (valid_vm86_segment
                                                                 (← readReg vmcs).guest_ds_selector
                                                                 (← readReg vmcs).guest_ds_base
                                                                 (← readReg vmcs).guest_ds_limit
                                                                 (← readReg vmcs).guest_ds_access)) : Bool)
                                                          then SailME.throw (false : Bool)
                                                          else
                                                            (do
                                                              if ((! (valid_vm86_segment
                                                                     (← readReg vmcs).guest_es_selector
                                                                     (← readReg vmcs).guest_es_base
                                                                     (← readReg vmcs).guest_es_limit
                                                                     (← readReg vmcs).guest_es_access)) : Bool)
                                                              then SailME.throw (false : Bool)
                                                              else
                                                                (do
                                                                  if ((! (valid_vm86_segment
                                                                         (← readReg vmcs).guest_fs_selector
                                                                         (← readReg vmcs).guest_fs_base
                                                                         (← readReg vmcs).guest_fs_limit
                                                                         (← readReg vmcs).guest_fs_access)) : Bool)
                                                                  then SailME.throw (false : Bool)
                                                                  else
                                                                    (do
                                                                      if ((! (valid_vm86_segment
                                                                             (← readReg vmcs).guest_gs_selector
                                                                             (← readReg vmcs).guest_gs_base
                                                                             (← readReg vmcs).guest_gs_limit
                                                                             (← readReg vmcs).guest_gs_access)) : Bool)
                                                                      then
                                                                        SailME.throw (false : Bool)
                                                                      else (pure ())))))))
                                              else
                                                (do
                                                  let cs_type := (Sail.BitVec.extractLsb cs_ar 3 0)
                                                  let ss_dpl :=
                                                    (BitVec.toNatInt
                                                      (Sail.BitVec.extractLsb ss_ar 6 5))
                                                  let cs_dpl :=
                                                    (BitVec.toNatInt
                                                      (Sail.BitVec.extractLsb cs_ar 6 5))
                                                  if ((! ((cs_type == 0x9#4) || ((cs_type == 0xB#4) || ((cs_type == 0xD#4) || ((cs_type == 0xF#4) || (unrestricted && (cs_type == 0x3#4))))))) : Bool)
                                                  then SailME.throw (false : Bool)
                                                  else
                                                    (do
                                                      if ((((BitVec.access cs_ar 4) == 0#1) || ((BitVec.access
                                                               cs_ar 16) == 1#1)) : Bool)
                                                      then SailME.throw (false : Bool)
                                                      else
                                                        (do
                                                          if ((! (vmx_seg_common_ok
                                                                 (← readReg vmcs).guest_cs_limit
                                                                 cs_ar)) : Bool)
                                                          then SailME.throw (false : Bool)
                                                          else
                                                            (do
                                                              if (((cs_type == 0x3#4) && (cs_dpl != 0)) : Bool)
                                                              then SailME.throw (false : Bool)
                                                              else
                                                                (do
                                                                  if ((((cs_type == 0x9#4) || (cs_type == 0xB#4)) && (cs_dpl != ss_dpl)) : Bool)
                                                                  then SailME.throw (false : Bool)
                                                                  else
                                                                    (do
                                                                      if ((((cs_type == 0xD#4) || (cs_type == 0xF#4)) && (cs_dpl >b ss_dpl)) : Bool)
                                                                      then
                                                                        SailME.throw (false : Bool)
                                                                      else
                                                                        (do
                                                                          if ((ia32e && (((BitVec.access
                                                                                     cs_ar 13) == 1#1) && ((BitVec.access
                                                                                     cs_ar 14) == 1#1))) : Bool)
                                                                          then
                                                                            SailME.throw (false : Bool)
                                                                          else
                                                                            (do
                                                                              if (((BitVec.access
                                                                                     ss_ar 16) == 0#1) : Bool)
                                                                              then
                                                                                (do
                                                                                  if (((! (((Sail.BitVec.extractLsb
                                                                                               ss_ar
                                                                                               3 0) == 0x3#4) || ((Sail.BitVec.extractLsb
                                                                                               ss_ar
                                                                                               3 0) == 0x7#4))) || ((BitVec.access
                                                                                           ss_ar 4) == 0#1)) : Bool)
                                                                                  then
                                                                                    SailME.throw (false : Bool)
                                                                                  else
                                                                                    (do
                                                                                      if ((! (vmx_seg_common_ok
                                                                                             (← readReg vmcs).guest_ss_limit
                                                                                             ss_ar)) : Bool)
                                                                                      then
                                                                                        SailME.throw (false : Bool)
                                                                                      else (pure ())))
                                                                              else (pure ())
                                                                              if (((! unrestricted) && (← do
                                                                                     (pure (ss_dpl != (BitVec.toNatInt
                                                                                           (Sail.BitVec.extractLsb
                                                                                             (← readReg vmcs).guest_ss_selector
                                                                                             1 0)))))) : Bool)
                                                                              then
                                                                                SailME.throw (false : Bool)
                                                                              else
                                                                                (do
                                                                                  if ((((cs_type == 0x3#4) || ((BitVec.access
                                                                                             (← readReg vmcs).guest_cr0
                                                                                             0) == 0#1)) && (ss_dpl != 0)) : Bool)
                                                                                  then
                                                                                    SailME.throw (false : Bool)
                                                                                  else
                                                                                    (do
                                                                                      if ((! (vmx_data_seg_ok
                                                                                             (← readReg vmcs).guest_ds_selector
                                                                                             (← readReg vmcs).guest_ds_limit
                                                                                             (← readReg vmcs).guest_ds_access
                                                                                             unrestricted)) : Bool)
                                                                                      then
                                                                                        SailME.throw (false : Bool)
                                                                                      else
                                                                                        (do
                                                                                          if ((! (vmx_data_seg_ok
                                                                                                 (← readReg vmcs).guest_es_selector
                                                                                                 (← readReg vmcs).guest_es_limit
                                                                                                 (← readReg vmcs).guest_es_access
                                                                                                 unrestricted)) : Bool)
                                                                                          then
                                                                                            SailME.throw (false : Bool)
                                                                                          else
                                                                                            (do
                                                                                              if ((! (vmx_data_seg_ok
                                                                                                     (← readReg vmcs).guest_fs_selector
                                                                                                     (← readReg vmcs).guest_fs_limit
                                                                                                     (← readReg vmcs).guest_fs_access
                                                                                                     unrestricted)) : Bool)
                                                                                              then
                                                                                                SailME.throw (false : Bool)
                                                                                              else
                                                                                                (do
                                                                                                  if ((! (vmx_data_seg_ok
                                                                                                         (← readReg vmcs).guest_gs_selector
                                                                                                         (← readReg vmcs).guest_gs_limit
                                                                                                         (← readReg vmcs).guest_gs_access
                                                                                                         unrestricted)) : Bool)
                                                                                                  then
                                                                                                    SailME.throw (false : Bool)
                                                                                                  else
                                                                                                    (pure ()))))))))))))))
                                              let tr_type := (Sail.BitVec.extractLsb tr_ar 3 0)
                                              if ((! ((tr_type == 0xB#4) || ((! ia32e) && (tr_type == 0x3#4)))) : Bool)
                                              then (pure false)
                                              else
                                                (do
                                                  if ((((BitVec.access tr_ar 4) == 1#1) || ((BitVec.access
                                                           tr_ar 16) == 1#1)) : Bool)
                                                  then (pure false)
                                                  else
                                                    (do
                                                      if ((! (vmx_seg_common_ok
                                                             (← readReg vmcs).guest_tr_limit tr_ar)) : Bool)
                                                      then (pure false)
                                                      else
                                                        (do
                                                          if (ldtr_usable : Bool)
                                                          then
                                                            (do
                                                              if ((((Sail.BitVec.extractLsb ldtr_ar
                                                                       3 0) != 0x2#4) || ((BitVec.access
                                                                       ldtr_ar 4) == 1#1)) : Bool)
                                                              then SailME.throw (false : Bool)
                                                              else
                                                                (do
                                                                  if ((! (vmx_seg_common_ok
                                                                         (← readReg vmcs).guest_ldtr_limit
                                                                         ldtr_ar)) : Bool)
                                                                  then SailME.throw (false : Bool)
                                                                  else (pure ())))
                                                          else (pure ())
                                                          if ((! (← (is_canonical_linear
                                                                   (← readReg vmcs).guest_gdtr_base))) : Bool)
                                                          then (pure false)
                                                          else
                                                            (do
                                                              if ((! (← (is_canonical_linear
                                                                       (← readReg vmcs).guest_idtr_base))) : Bool)
                                                              then (pure false)
                                                              else
                                                                (do
                                                                  if (((Sail.BitVec.extractLsb
                                                                         (← readReg vmcs).guest_gdtr_limit
                                                                         31 16) != (zeros
                                                                         (n := ((31 -i 16) +i 1)))) : Bool)
                                                                  then (pure false)
                                                                  else
                                                                    (do
                                                                      if (((Sail.BitVec.extractLsb
                                                                             (← readReg vmcs).guest_idtr_limit
                                                                             31 16) != (zeros
                                                                             (n := ((31 -i 16) +i 1)))) : Bool)
                                                                      then (pure false)
                                                                      else (pure true))))))))))))))))))

def check_vmentry_guest_state (_ : Unit) : SailM Bool := SailME.run do
  let entry_ctl ← do (pure (← readReg vmcs).entry_controls)
  let ia32e : Bool := ((BitVec.access entry_ctl 9) == 1#1)
  let load_debug : Bool := ((BitVec.access entry_ctl 2) == 1#1)
  let unrestricted ← (( do
    (pure (((BitVec.access (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
            (← readReg vmcs).secondary_proc_controls 7) == 1#1))) ) : SailME Bool Bool )
  let cr0 ← do (pure (← readReg vmcs).guest_cr0)
  let cr4 ← do (pure (← readReg vmcs).guest_cr4)
  let rflags ← do (pure (← readReg vmcs).guest_rflags)
  let vm86 : Bool := ((BitVec.access rflags 17) == 1#1)
  if ((! ((vmx_valid_cr0 cr0 unrestricted) && (← (vmx_valid_cr4 cr4)))) : Bool)
  then (pure false)
  else
    (do
      if ((((BitVec.access cr0 31) == 1#1) && ((BitVec.access cr0 0) == 0#1)) : Bool)
      then (pure false)
      else
        (do
          if (load_debug : Bool)
          then
            (do
              if ((((← readReg vmcs).guest_debugctl &&& 0xFFFFFFFFFFFF003C#64) != (zeros (n := 64))) : Bool)
              then SailME.throw (false : Bool)
              else
                (do
                  if (((Sail.BitVec.extractLsb (← readReg vmcs).guest_dr7 63 32) != (zeros
                         (n := ((63 -i 32) +i 1)))) : Bool)
                  then SailME.throw (false : Bool)
                  else (pure ())))
          else (pure ())
          if ((ia32e && (((BitVec.access cr0 31) == 0#1) || ((BitVec.access cr4 5) == 0#1))) : Bool)
          then (pure false)
          else
            (do
              if (((! ia32e) && ((BitVec.access cr4 17) == 1#1)) : Bool)
              then (pure false)
              else
                (do
                  if ((! (vmx_phys_ok (← readReg vmcs).guest_cr3)) : Bool)
                  then (pure false)
                  else
                    (do
                      if ((! (← (is_canonical_linear (← readReg vmcs).guest_sysenter_esp))) : Bool)
                      then (pure false)
                      else
                        (do
                          if ((! (← (is_canonical_linear (← readReg vmcs).guest_sysenter_eip))) : Bool)
                          then (pure false)
                          else
                            (do
                              if ((((BitVec.access entry_ctl 14) == 1#1) && (! (vmx_pat_ok
                                       (← readReg vmcs).guest_pat))) : Bool)
                              then (pure false)
                              else
                                (do
                                  if (((BitVec.access entry_ctl 15) == 1#1) : Bool)
                                  then
                                    (do
                                      let efer ← do (pure (← readReg vmcs).guest_efer)
                                      if (((efer &&& 0xFFFFFFFFFFFFF2FE#64) != (zeros (n := 64))) : Bool)
                                      then SailME.throw (false : Bool)
                                      else
                                        (do
                                          if ((neq_bool ((BitVec.access efer 10) == 1#1) ia32e) : Bool)
                                          then SailME.throw (false : Bool)
                                          else
                                            (do
                                              if ((((BitVec.access cr0 31) == 1#1) && ((BitVec.access
                                                       efer 8) != (BitVec.access efer 10))) : Bool)
                                              then SailME.throw (false : Bool)
                                              else (pure ()))))
                                  else (pure ())
                                  if ((! (← (check_vmentry_guest_segments ia32e unrestricted vm86))) : Bool)
                                  then (pure false)
                                  else
                                    (do
                                      let cs_l ← (( do
                                        (pure ((BitVec.access (← readReg vmcs).guest_cs_access 13) == 1#1))
                                        ) : SailME Bool Bool )
                                      if ((ia32e && cs_l) : Bool)
                                      then
                                        (do
                                          if ((! (← (is_canonical_linear
                                                   (← readReg vmcs).guest_rip))) : Bool)
                                          then SailME.throw (false : Bool)
                                          else (pure ()))
                                      else
                                        (do
                                          if (((Sail.BitVec.extractLsb (← readReg vmcs).guest_rip
                                                 63 32) != (zeros (n := ((63 -i 32) +i 1)))) : Bool)
                                          then SailME.throw (false : Bool)
                                          else (pure ()))
                                      if (((rflags &&& 0xFFFFFFFFFFC0802A#64) != 0x0000000000000002#64) : Bool)
                                      then (pure false)
                                      else
                                        (do
                                          if ((vm86 && (ia32e || ((BitVec.access cr0 0) == 0#1))) : Bool)
                                          then (pure false)
                                          else
                                            (do
                                              let info ← do
                                                (pure (← readReg vmcs).entry_interruption_info)
                                              let injecting : Bool :=
                                                ((BitVec.access info 31) == 1#1)
                                              let inj_type : (BitVec 3) :=
                                                (Sail.BitVec.extractLsb info 10 8)
                                              let inj_vec : (BitVec 8) :=
                                                (Sail.BitVec.extractLsb info 7 0)
                                              let inj_extint : Bool :=
                                                (injecting && (inj_type == 0b000#3))
                                              let inj_nmi : Bool :=
                                                (injecting && (inj_type == 0b010#3))
                                              if ((inj_extint && ((BitVec.access rflags 9) == 0#1)) : Bool)
                                              then (pure false)
                                              else
                                                (do
                                                  let activity ← do
                                                    (pure (← readReg vmcs).guest_activity_state)
                                                  if ((! ((activity == 0x00000000#32) || ((activity == 0x00000001#32) || (activity == 0x00000003#32)))) : Bool)
                                                  then (pure false)
                                                  else
                                                    (do
                                                      if ((activity == 0x00000001#32) : Bool)
                                                      then
                                                        (do
                                                          if (((Sail.BitVec.extractLsb
                                                                 (← readReg vmcs).guest_ss_access
                                                                 6 5) != 0b00#2) : Bool)
                                                          then SailME.throw (false : Bool)
                                                          else
                                                            (do
                                                              if ((injecting && (! ((inj_type == 0b000#3) || ((inj_type == 0b010#3) || ((inj_type == 0b011#3) && ((inj_vec == 0x01#8) || (inj_vec == 0x12#8))))))) : Bool)
                                                              then SailME.throw (false : Bool)
                                                              else (pure ())))
                                                      else (pure ())
                                                      if (((activity == 0x00000003#32) && injecting) : Bool)
                                                      then (pure false)
                                                      else
                                                        (do
                                                          let intr ← do
                                                            (pure (← readReg vmcs).guest_interruptibility)
                                                          let sti_blk : Bool :=
                                                            ((BitVec.access intr 0) == 1#1)
                                                          let movss_blk : Bool :=
                                                            ((BitVec.access intr 1) == 1#1)
                                                          if (((Sail.BitVec.extractLsb intr 31 4) != (zeros
                                                                 (n := ((31 -i 4) +i 1)))) : Bool)
                                                          then (pure false)
                                                          else
                                                            (do
                                                              if ((sti_blk && movss_blk) : Bool)
                                                              then (pure false)
                                                              else
                                                                (do
                                                                  if ((sti_blk && ((BitVec.access
                                                                           rflags 9) == 0#1)) : Bool)
                                                                  then (pure false)
                                                                  else
                                                                    (do
                                                                      if (((sti_blk || movss_blk) && (activity != 0x00000000#32)) : Bool)
                                                                      then (pure false)
                                                                      else
                                                                        (do
                                                                          if ((inj_extint && (sti_blk || movss_blk)) : Bool)
                                                                          then (pure false)
                                                                          else
                                                                            (do
                                                                              if ((inj_nmi && (movss_blk || ((BitVec.access
                                                                                         intr 3) == 1#1))) : Bool)
                                                                              then (pure false)
                                                                              else
                                                                                (do
                                                                                  if ((inj_nmi && (sti_blk && (← do
                                                                                           (undefined_bool
                                                                                             ())))) : Bool)
                                                                                  then (pure false)
                                                                                  else
                                                                                    (do
                                                                                      if (((BitVec.access
                                                                                             intr 2) == 1#1) : Bool)
                                                                                      then
                                                                                        (pure false)
                                                                                      else
                                                                                        (do
                                                                                          let pend ← do
                                                                                            (pure (← readReg vmcs).guest_pending_dbg_exc)
                                                                                          if (((pend &&& 0xFFFFFFFFFFFFAFF0#64) != (zeros
                                                                                                 (n := 64))) : Bool)
                                                                                          then
                                                                                            (pure false)
                                                                                          else
                                                                                            (do
                                                                                              if ((sti_blk || (movss_blk || (activity == 0x00000001#32))) : Bool)
                                                                                              then
                                                                                                (do
                                                                                                  let debugctl ← (( do
                                                                                                    if (load_debug : Bool)
                                                                                                    then
                                                                                                      (pure (← readReg vmcs).guest_debugctl)
                                                                                                    else
                                                                                                      readReg IA32_DEBUGCTL
                                                                                                    )
                                                                                                    :
                                                                                                    SailME
                                                                                                    Bool
                                                                                                    qword
                                                                                                    )
                                                                                                  let single_step : Bool :=
                                                                                                    (((BitVec.access
                                                                                                          rflags
                                                                                                          8) == 1#1) && ((BitVec.access
                                                                                                          debugctl
                                                                                                          1) == 0#1))
                                                                                                  if ((neq_bool
                                                                                                       ((BitVec.access
                                                                                                           pend
                                                                                                           14) == 1#1)
                                                                                                       single_step) : Bool)
                                                                                                  then
                                                                                                    SailME.throw (false : Bool)
                                                                                                  else
                                                                                                    (pure ()))
                                                                                              else
                                                                                                (pure ())
                                                                                              (pure true))))))))))))))))))))))))

def check_vmentry_link_pointer (_ : Unit) : SailM Bool := do
  let link ← do (pure (← readReg vmcs).guest_vmcs_link_pointer)
  (pure ((link == (ones (n := 64))) || ((vmx_valid_region link) && ((← (host_phys_read (n := 32)
              link)) == VMCS_REVISION_ID))))

def check_vmentry_host_state (_ : Unit) : SailM Bool := SailME.run do
  let host64 ← (( do (pure ((BitVec.access (← readReg vmcs).exit_controls 9) == 1#1)) ) : SailME
    Bool Bool )
  if ((! ((vmx_valid_cr0 (← readReg vmcs).host_cr0 false) && (← (vmx_valid_cr4
             (← readReg vmcs).host_cr4)))) : Bool)
  then (pure false)
  else
    (do
      if ((! (vmx_phys_ok (← readReg vmcs).host_cr3)) : Bool)
      then (pure false)
      else
        (do
          if ((! (← (is_canonical_linear (← readReg vmcs).host_sysenter_esp))) : Bool)
          then (pure false)
          else
            (do
              if ((! (← (is_canonical_linear (← readReg vmcs).host_sysenter_eip))) : Bool)
              then (pure false)
              else
                (do
                  if ((((BitVec.access (← readReg vmcs).exit_controls 19) == 1#1) && (! (vmx_pat_ok
                           (← readReg vmcs).host_pat))) : Bool)
                  then (pure false)
                  else
                    (do
                      if (((BitVec.access (← readReg vmcs).exit_controls 21) == 1#1) : Bool)
                      then
                        (do
                          if ((((← readReg vmcs).host_efer &&& 0xFFFFFFFFFFFFF2FE#64) != (zeros
                                 (n := 64))) : Bool)
                          then SailME.throw (false : Bool)
                          else
                            (do
                              if ((neq_bool ((BitVec.access (← readReg vmcs).host_efer 10) == 1#1)
                                   host64) : Bool)
                              then SailME.throw (false : Bool)
                              else
                                (do
                                  if ((neq_bool
                                       ((BitVec.access (← readReg vmcs).host_efer 8) == 1#1)
                                       host64) : Bool)
                                  then SailME.throw (false : Bool)
                                  else (pure ()))))
                      else (pure ())
                      if (((Sail.BitVec.extractLsb (← readReg vmcs).host_es_selector 2 0) != 0b000#3) : Bool)
                      then (pure false)
                      else
                        (do
                          if (((Sail.BitVec.extractLsb (← readReg vmcs).host_cs_selector 2 0) != 0b000#3) : Bool)
                          then (pure false)
                          else
                            (do
                              if (((Sail.BitVec.extractLsb (← readReg vmcs).host_ss_selector 2 0) != 0b000#3) : Bool)
                              then (pure false)
                              else
                                (do
                                  if (((Sail.BitVec.extractLsb (← readReg vmcs).host_ds_selector 2
                                         0) != 0b000#3) : Bool)
                                  then (pure false)
                                  else
                                    (do
                                      if (((Sail.BitVec.extractLsb
                                             (← readReg vmcs).host_fs_selector 2 0) != 0b000#3) : Bool)
                                      then (pure false)
                                      else
                                        (do
                                          if (((Sail.BitVec.extractLsb
                                                 (← readReg vmcs).host_gs_selector 2 0) != 0b000#3) : Bool)
                                          then (pure false)
                                          else
                                            (do
                                              if (((Sail.BitVec.extractLsb
                                                     (← readReg vmcs).host_tr_selector 2 0) != 0b000#3) : Bool)
                                              then (pure false)
                                              else
                                                (do
                                                  if (((← readReg vmcs).host_cs_selector == 0x0000#16) : Bool)
                                                  then (pure false)
                                                  else
                                                    (do
                                                      if (((← readReg vmcs).host_tr_selector == 0x0000#16) : Bool)
                                                      then (pure false)
                                                      else
                                                        (do
                                                          if (((! host64) && ((← readReg vmcs).host_ss_selector == 0x0000#16)) : Bool)
                                                          then (pure false)
                                                          else
                                                            (do
                                                              if ((! (← (is_canonical_linear
                                                                       (← readReg vmcs).host_fs_base))) : Bool)
                                                              then (pure false)
                                                              else
                                                                (do
                                                                  if ((! (← (is_canonical_linear
                                                                           (← readReg vmcs).host_gs_base))) : Bool)
                                                                  then (pure false)
                                                                  else
                                                                    (do
                                                                      if ((! (← (is_canonical_linear
                                                                               (← readReg vmcs).host_gdtr_base))) : Bool)
                                                                      then (pure false)
                                                                      else
                                                                        (do
                                                                          if ((! (← (is_canonical_linear
                                                                                   (← readReg vmcs).host_idtr_base))) : Bool)
                                                                          then (pure false)
                                                                          else
                                                                            (do
                                                                              if ((! (← (is_canonical_linear
                                                                                       (← readReg vmcs).host_tr_base))) : Bool)
                                                                              then (pure false)
                                                                              else
                                                                                (do
                                                                                  if ((neq_bool
                                                                                       host64
                                                                                       ((BitVec.access
                                                                                           (← readReg EFER)
                                                                                           10) == 1#1)) : Bool)
                                                                                  then (pure false)
                                                                                  else
                                                                                    (do
                                                                                      if (host64 : Bool)
                                                                                      then
                                                                                        (do
                                                                                          if (((BitVec.access
                                                                                                 (← readReg vmcs).host_cr4
                                                                                                 5) == 0#1) : Bool)
                                                                                          then
                                                                                            SailME.throw (false : Bool)
                                                                                          else
                                                                                            (do
                                                                                              if ((! (← (is_canonical_linear
                                                                                                       (← readReg vmcs).host_rip))) : Bool)
                                                                                              then
                                                                                                SailME.throw (false : Bool)
                                                                                              else
                                                                                                (pure ())))
                                                                                      else
                                                                                        (do
                                                                                          if (((BitVec.access
                                                                                                 (← readReg vmcs).entry_controls
                                                                                                 9) == 1#1) : Bool)
                                                                                          then
                                                                                            SailME.throw (false : Bool)
                                                                                          else
                                                                                            (do
                                                                                              if (((BitVec.access
                                                                                                     (← readReg vmcs).host_cr4
                                                                                                     17) == 1#1) : Bool)
                                                                                              then
                                                                                                SailME.throw (false : Bool)
                                                                                              else
                                                                                                (do
                                                                                                  if (((Sail.BitVec.extractLsb
                                                                                                         (← readReg vmcs).host_rip
                                                                                                         63
                                                                                                         32) != (zeros
                                                                                                         (n := ((63 -i 32) +i 1)))) : Bool)
                                                                                                  then
                                                                                                    SailME.throw (false : Bool)
                                                                                                  else
                                                                                                    (pure ()))))
                                                                                      (pure true))))))))))))))))))))))

def vm_exit_msr_load (_ : Unit) : SailM Unit := do
  let msr_off : qword := (zeros (n := 64))
  let msr_rem ← (( do (pure (← readReg vmcs).exit_msr_load_count) ) : SailM dword )
  let (msr_off, msr_rem) ← (( do
    let mut loop_vars := (msr_off, msr_rem)
    while (λ (msr_off, msr_rem) => ((BitVec.toNatInt msr_rem) >b 0)) loop_vars do
      let (msr_off, msr_rem) := loop_vars
      loop_vars ← do
        let entry_addr ← (( do (pure ((← readReg vmcs).exit_msr_load_addr + msr_off)) ) : SailM
          qword )
        let msr_idx ← (( do (host_phys_read (n := 32) entry_addr) ) : SailM dword )
        let msr_val ← (( do (host_phys_read (n := 64) (BitVec.addInt entry_addr 8)) ) : SailM
          qword )
        match msr_idx with
        | 0xC0000080 =>
          (do
            if ((← (efer_write_ok msr_val)) : Bool)
            then (efer_write msr_val)
            else (pure ()))
        | 0xC0000100 =>
          writeReg SegCache (vectorUpdate (← readReg SegCache) FS
            { (GetElem?.getElem! (← readReg SegCache) FS) with seg_base := msr_val })
        | 0xC0000101 =>
          writeReg SegCache (vectorUpdate (← readReg SegCache) GS
            { (GetElem?.getElem! (← readReg SegCache) GS) with seg_base := msr_val })
        | 0xC0000102 => writeReg KERNEL_GS_BASE msr_val
        | _ => (msr_write msr_idx msr_val)
        let msr_off : qword := (BitVec.addInt msr_off 16)
        let msr_rem : dword := (BitVec.subInt msr_rem 1)
        (pure (msr_off, msr_rem))
    (pure loop_vars) ) : SailM ((BitVec 64) × (BitVec 32)) )
  (pure ())

def vmx_host_fs_gs_base (selector : (BitVec 16)) (base : (BitVec 64)) : SailM (BitVec 64) := do
  let load ← do
    (pure ((BitVec.access (← readReg vmcs).exit_controls 9) ||| (is_nonzero selector)))
  let raw ← do (pure (blend (← (undefined_bitvector 64)) base load))
  (pure (blend (sign_extend (m := 64) (Sail.BitVec.extractLsb raw 47 0))
      (sign_extend (m := 64) (Sail.BitVec.extractLsb raw 56 0)) (bool_to_bit (← readReg has_la57))))

def vm_exit_load_host (reason : (BitVec 32)) (qual : (BitVec 64)) : SailM Unit := do
  writeReg vmx_mtf_pending false
  writeReg vmcs { (← readReg vmcs) with exit_reason := reason }
  writeReg vmcs { (← readReg vmcs) with exit_qualification := qual }
  let host64 ← (( do (pure ((BitVec.access (← readReg vmcs).exit_controls 9) == 1#1)) ) : SailM
    Bool )
  let cr0_loaded : qword := 0x000000008005002F#64
  writeReg CR0 (((← readReg CR0) &&& (Complement.complement cr0_loaded)) ||| ((← readReg vmcs).host_cr0 &&& cr0_loaded))
  writeReg CR3 (← readReg vmcs).host_cr3
  (ptc_vmx_transition ())
  let _ : Unit := (__tlb_flush ())
  writeReg CR4 ((← readReg vmcs).host_cr4 ||| VMX_CR4_FIXED0)
  writeReg DR7 0x0000000000000400#64
  writeReg IA32_DEBUGCTL (zeros (n := 64))
  writeReg IA32_SYSENTER_CS (zero_extend (m := 64) (← readReg vmcs).host_sysenter_cs)
  writeReg IA32_SYSENTER_ESP (← readReg vmcs).host_sysenter_esp
  writeReg IA32_SYSENTER_EIP (← readReg vmcs).host_sysenter_eip
  if (((BitVec.access (← readReg vmcs).exit_controls 19) == 1#1) : Bool)
  then writeReg IA32_PAT (← readReg vmcs).host_pat
  else (pure ())
  if (((BitVec.access (← readReg vmcs).exit_controls 21) == 1#1) : Bool)
  then writeReg EFER (← readReg vmcs).host_efer
  else
    (do
      writeReg EFER (BitVec.update (← readReg EFER) 10
        (BitVec.access (← readReg vmcs).exit_controls 9))
      writeReg EFER (BitVec.update (← readReg EFER) 8
        (BitVec.access (← readReg vmcs).exit_controls 9)))
  (write_gpr (os := 64) RSP (← readReg vmcs).host_rsp)
  writeReg RIP (← readReg vmcs).host_rip
  (write_segreg ES (← readReg vmcs).host_es_selector)
  (write_segreg CS (← readReg vmcs).host_cs_selector)
  (write_segreg SS (← readReg vmcs).host_ss_selector)
  (write_segreg DS (← readReg vmcs).host_ds_selector)
  (write_segreg FS (← readReg vmcs).host_fs_selector)
  (write_segreg GS (← readReg vmcs).host_gs_selector)
  let loop_seg_lower := 0
  let loop_seg_upper := 5
  let mut loop_vars := ()
  for seg in [loop_seg_lower:loop_seg_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let usable ← do (pure (is_nonzero (← (read_segreg seg))))
      let access ← do (pure (blend (← (undefined_bitvector 16)) 0xC093#16 usable))
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg
        { (GetElem?.getElem! (← readReg SegCache) seg) with seg_base := ← (pure (blend
              (← (undefined_bitvector 64)) 0x0000000000000000#64 usable)) })
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg
        { (GetElem?.getElem! (← readReg SegCache) seg) with seg_limit := ← (pure (blend
              (← (undefined_bitvector 32)) 0xFFFFFFFF#32 usable)) })
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg
        { (GetElem?.getElem! (← readReg SegCache) seg) with seg_type := (Sail.BitVec.extractLsb
            access 3 0) })
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg
        { (GetElem?.getElem! (← readReg SegCache) seg) with seg_s := (BitVec.access access 4) })
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg
        { (GetElem?.getElem! (← readReg SegCache) seg) with seg_dpl := (BitVec.toNatInt
            (Sail.BitVec.extractLsb access 6 5)) })
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg
        { (GetElem?.getElem! (← readReg SegCache) seg) with seg_present := usable })
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg
        { (GetElem?.getElem! (← readReg SegCache) seg) with seg_db := (BitVec.access access 14) })
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg
        { (GetElem?.getElem! (← readReg SegCache) seg) with seg_g := (BitVec.access access 15) })
      writeReg SegCache (vectorUpdate (← readReg SegCache) seg
        { (GetElem?.getElem! (← readReg SegCache) seg) with seg_l := (BitVec.access access 13) })
  (pure loop_vars)
  writeReg SegCache (vectorUpdate (← readReg SegCache) FS
    { (GetElem?.getElem! (← readReg SegCache) FS) with seg_base := ← (vmx_host_fs_gs_base
        (← readReg vmcs).host_fs_selector (← readReg vmcs).host_fs_base) })
  writeReg SegCache (vectorUpdate (← readReg SegCache) GS
    { (GetElem?.getElem! (← readReg SegCache) GS) with seg_base := ← (vmx_host_fs_gs_base
        (← readReg vmcs).host_gs_selector (← readReg vmcs).host_gs_base) })
  writeReg SegCache (vectorUpdate (← readReg SegCache) SS
    { (GetElem?.getElem! (← readReg SegCache) SS) with seg_dpl := 0 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) SS
    { (GetElem?.getElem! (← readReg SegCache) SS) with seg_db := 1#1 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_type := 0xB#4 })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_l := ← (pure (BitVec.access
          (← readReg vmcs).exit_controls 9)) })
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS
    { (GetElem?.getElem! (← readReg SegCache) CS) with seg_db := ← (pure (Complement.complement
          (BitVec.access (← readReg vmcs).exit_controls 9))) })
  writeReg TR (← readReg vmcs).host_tr_selector
  writeReg TR_base (← readReg vmcs).host_tr_base
  writeReg TR_limit 0x00000067#32
  writeReg TR_type 0xB#4
  writeReg LDTR 0x0000#16
  writeReg LDTR_valid false
  writeReg LDTR_base (← (undefined_bitvector 64))
  writeReg LDTR_limit (← (undefined_bitvector 32))
  writeReg GDTR_base (← readReg vmcs).host_gdtr_base
  writeReg GDTR_limit 0xFFFF#16
  writeReg IDTR_base (← readReg vmcs).host_idtr_base
  writeReg IDTR_limit 0xFFFF#16
  (set_mode
    (if (host64 : Bool)
    then LongMode
    else ProtectedMode))
  writeReg sti_shadow 0
  writeReg ss_shadow 0
  writeReg cur_cpl 0
  writeReg system_state SysRunning
  if (((BitVec.toNatInt (← readReg vmcs).exit_msr_load_count) >b 0) : Bool)
  then (vm_exit_msr_load ())
  else (pure ())
  writeReg in_vmx_non_root false
  writeReg ept_active false
  writeReg pae_pdptes (← do
    if ((pae_paging (← readReg CR0) (← readReg CR4) (BitVec.access (← readReg EFER) 10)) : Bool)
    then (pure (some (← (read_pae_pdptes (← readReg CR3)))))
    else (pure none))
  writeReg exception_depth 0
  (write_rflags 0x0000000000000002#64)
  writeReg RF 0#1
  writeReg VIF 0#1
  writeReg VIP 0#1
  writeReg next_rip (some (← readReg RIP))

/-- Type quantifiers: k_ex1350273_ : Bool -/
def vm_entry (is_launch : Bool) : SailM Unit := SailME.run do
  if (((← readReg ss_shadow) == 1) : Bool)
  then
    (do
      (vmx_fail_valid VMXERR_VMENTRY_MOV_SS))
  else
    (do
      if (is_launch : Bool)
      then
        (do
          if (((← readReg vmcs).launch_state != 0x00000000#32) : Bool)
          then
            SailME.throw (← do
                (vmx_fail VMXERR_VMLAUNCH_NONCLEAR))
          else (pure ()))
      else
        (do
          if (((← readReg vmcs).launch_state != 0x00000001#32) : Bool)
          then
            SailME.throw (← do
                (vmx_fail VMXERR_VMRESUME_NONLAUNCHED))
          else (pure ()))
      if ((! (← (check_vmentry_controls ()))) : Bool)
      then
        (do
          (vmx_fail VMXERR_VMENTRY_INVALID_CTRL))
      else
        (do
          if ((! (← (check_vmentry_host_state ()))) : Bool)
          then
            (do
              (vmx_fail VMXERR_VMENTRY_INVALID_HOST))
          else
            (do
              if ((! (← (check_vmentry_guest_state ()))) : Bool)
              then
                (do
                  (vm_exit_load_host (0x80000000#32 ||| VMEXIT_ENTRY_FAIL_GUEST) (zeros (n := 64))))
              else
                (do
                  if ((! (← (check_vmentry_link_pointer ()))) : Bool)
                  then
                    (do
                      (vm_exit_load_host (0x80000000#32 ||| VMEXIT_ENTRY_FAIL_GUEST)
                        0x0000000000000004#64))
                  else
                    (do
                      if ((pae_paging (← readReg vmcs).guest_cr0 (← readReg vmcs).guest_cr4
                           (BitVec.access (← readReg vmcs).entry_controls 9)) : Bool)
                      then
                        (do
                          let ept ← (( do
                            (pure (((BitVec.access (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
                                    (← readReg vmcs).secondary_proc_controls 1) == 1#1))) ) :
                            SailME Unit Bool )
                          let pdptes ← do
                            if (ept : Bool)
                            then (pure (pae_pdptes_of_vector (← readReg vmcs).guest_pdpte))
                            else (read_pae_pdptes (← readReg vmcs).guest_cr3)
                          if ((! (pae_pdptes_ok pdptes)) : Bool)
                          then
                            SailME.throw (← do
                                (vm_exit_load_host (0x80000000#32 ||| VMEXIT_ENTRY_FAIL_GUEST)
                                  0x0000000000000002#64))
                          else writeReg pae_pdptes (some pdptes))
                      else writeReg pae_pdptes none
                      writeReg CR0 (← readReg vmcs).guest_cr0
                      writeReg CR3 (← readReg vmcs).guest_cr3
                      (ptc_vmx_transition ())
                      let _ : Unit := (__tlb_flush ())
                      writeReg CR4 (← readReg vmcs).guest_cr4
                      if (((BitVec.access (← readReg vmcs).entry_controls 2) == 1#1) : Bool)
                      then
                        (do
                          writeReg DR7 (← readReg vmcs).guest_dr7
                          writeReg IA32_DEBUGCTL (← readReg vmcs).guest_debugctl)
                      else (pure ())
                      writeReg IA32_SYSENTER_CS (zero_extend (m := 64)
                        (← readReg vmcs).guest_sysenter_cs)
                      writeReg IA32_SYSENTER_ESP (← readReg vmcs).guest_sysenter_esp
                      writeReg IA32_SYSENTER_EIP (← readReg vmcs).guest_sysenter_eip
                      if (((BitVec.access (← readReg vmcs).entry_controls 14) == 1#1) : Bool)
                      then writeReg IA32_PAT (← readReg vmcs).guest_pat
                      else (pure ())
                      if (((BitVec.access (← readReg vmcs).entry_controls 15) == 1#1) : Bool)
                      then writeReg EFER (← readReg vmcs).guest_efer
                      else
                        (do
                          writeReg EFER (BitVec.update (← readReg EFER) 10
                            (BitVec.access (← readReg vmcs).entry_controls 9))
                          if (((BitVec.access (← readReg vmcs).guest_cr0 31) == 1#1) : Bool)
                          then
                            writeReg EFER (BitVec.update (← readReg EFER) 8
                              (BitVec.access (← readReg vmcs).entry_controls 9))
                          else (pure ()))
                      writeReg RIP (← readReg vmcs).guest_rip
                      (write_gpr (os := 64) RSP (← readReg vmcs).guest_rsp)
                      (write_rflags (← readReg vmcs).guest_rflags)
                      writeReg RF (BitVec.access (← readReg vmcs).guest_rflags 16)
                      writeReg VIF (BitVec.access (← readReg vmcs).guest_rflags 19)
                      writeReg VIP (BitVec.access (← readReg vmcs).guest_rflags 20)
                      (write_segreg ES (← readReg vmcs).guest_es_selector)
                      writeReg SegCache (vectorUpdate (← readReg SegCache) ES
                        { (GetElem?.getElem! (← readReg SegCache) ES) with seg_base := ← (pure (← readReg vmcs).guest_es_base) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) ES
                        { (GetElem?.getElem! (← readReg SegCache) ES) with seg_limit := ← (pure (← readReg vmcs).guest_es_limit) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) ES
                        { (GetElem?.getElem! (← readReg SegCache) ES) with seg_type := ← (pure (Sail.BitVec.extractLsb
                              (← readReg vmcs).guest_es_access 3 0)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) ES
                        { (GetElem?.getElem! (← readReg SegCache) ES) with seg_s := ← (pure (BitVec.access
                              (← readReg vmcs).guest_es_access 4)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) ES
                        { (GetElem?.getElem! (← readReg SegCache) ES) with seg_dpl := ← (pure (BitVec.toNatInt
                              (Sail.BitVec.extractLsb (← readReg vmcs).guest_es_access 6 5))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) ES
                        { (GetElem?.getElem! (← readReg SegCache) ES) with seg_present := ← (pure ((BitVec.access
                                (← readReg vmcs).guest_es_access 7) &&& (Complement.complement
                                (BitVec.access (← readReg vmcs).guest_es_access 16)))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) ES
                        { (GetElem?.getElem! (← readReg SegCache) ES) with seg_db := ← (pure (BitVec.access
                              (← readReg vmcs).guest_es_access 14)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) ES
                        { (GetElem?.getElem! (← readReg SegCache) ES) with seg_g := ← (pure (BitVec.access
                              (← readReg vmcs).guest_es_access 15)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) ES
                        { (GetElem?.getElem! (← readReg SegCache) ES) with seg_l := ← (pure (BitVec.access
                              (← readReg vmcs).guest_es_access 13)) })
                      (write_segreg CS (← readReg vmcs).guest_cs_selector)
                      writeReg SegCache (vectorUpdate (← readReg SegCache) CS
                        { (GetElem?.getElem! (← readReg SegCache) CS) with seg_base := ← (pure (← readReg vmcs).guest_cs_base) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) CS
                        { (GetElem?.getElem! (← readReg SegCache) CS) with seg_limit := ← (pure (← readReg vmcs).guest_cs_limit) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) CS
                        { (GetElem?.getElem! (← readReg SegCache) CS) with seg_type := ← (pure (Sail.BitVec.extractLsb
                              (← readReg vmcs).guest_cs_access 3 0)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) CS
                        { (GetElem?.getElem! (← readReg SegCache) CS) with seg_s := ← (pure (BitVec.access
                              (← readReg vmcs).guest_cs_access 4)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) CS
                        { (GetElem?.getElem! (← readReg SegCache) CS) with seg_dpl := ← (pure (BitVec.toNatInt
                              (Sail.BitVec.extractLsb (← readReg vmcs).guest_cs_access 6 5))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) CS
                        { (GetElem?.getElem! (← readReg SegCache) CS) with seg_present := ← (pure (BitVec.access
                              (← readReg vmcs).guest_cs_access 7)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) CS
                        { (GetElem?.getElem! (← readReg SegCache) CS) with seg_db := ← (pure (BitVec.access
                              (← readReg vmcs).guest_cs_access 14)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) CS
                        { (GetElem?.getElem! (← readReg SegCache) CS) with seg_g := ← (pure (BitVec.access
                              (← readReg vmcs).guest_cs_access 15)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) CS
                        { (GetElem?.getElem! (← readReg SegCache) CS) with seg_l := ← (pure (BitVec.access
                              (← readReg vmcs).guest_cs_access 13)) })
                      (write_segreg SS (← readReg vmcs).guest_ss_selector)
                      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
                        { (GetElem?.getElem! (← readReg SegCache) SS) with seg_base := ← (pure (← readReg vmcs).guest_ss_base) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
                        { (GetElem?.getElem! (← readReg SegCache) SS) with seg_limit := ← (pure (← readReg vmcs).guest_ss_limit) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
                        { (GetElem?.getElem! (← readReg SegCache) SS) with seg_type := ← (pure (Sail.BitVec.extractLsb
                              (← readReg vmcs).guest_ss_access 3 0)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
                        { (GetElem?.getElem! (← readReg SegCache) SS) with seg_s := ← (pure (BitVec.access
                              (← readReg vmcs).guest_ss_access 4)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
                        { (GetElem?.getElem! (← readReg SegCache) SS) with seg_dpl := ← (pure (BitVec.toNatInt
                              (Sail.BitVec.extractLsb (← readReg vmcs).guest_ss_access 6 5))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
                        { (GetElem?.getElem! (← readReg SegCache) SS) with seg_present := ← (pure ((BitVec.access
                                (← readReg vmcs).guest_ss_access 7) &&& (Complement.complement
                                (BitVec.access (← readReg vmcs).guest_ss_access 16)))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
                        { (GetElem?.getElem! (← readReg SegCache) SS) with seg_db := ← (pure (BitVec.access
                              (← readReg vmcs).guest_ss_access 14)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
                        { (GetElem?.getElem! (← readReg SegCache) SS) with seg_g := ← (pure (BitVec.access
                              (← readReg vmcs).guest_ss_access 15)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) SS
                        { (GetElem?.getElem! (← readReg SegCache) SS) with seg_l := ← (pure (BitVec.access
                              (← readReg vmcs).guest_ss_access 13)) })
                      (write_segreg DS (← readReg vmcs).guest_ds_selector)
                      writeReg SegCache (vectorUpdate (← readReg SegCache) DS
                        { (GetElem?.getElem! (← readReg SegCache) DS) with seg_base := ← (pure (← readReg vmcs).guest_ds_base) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) DS
                        { (GetElem?.getElem! (← readReg SegCache) DS) with seg_limit := ← (pure (← readReg vmcs).guest_ds_limit) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) DS
                        { (GetElem?.getElem! (← readReg SegCache) DS) with seg_type := ← (pure (Sail.BitVec.extractLsb
                              (← readReg vmcs).guest_ds_access 3 0)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) DS
                        { (GetElem?.getElem! (← readReg SegCache) DS) with seg_s := ← (pure (BitVec.access
                              (← readReg vmcs).guest_ds_access 4)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) DS
                        { (GetElem?.getElem! (← readReg SegCache) DS) with seg_dpl := ← (pure (BitVec.toNatInt
                              (Sail.BitVec.extractLsb (← readReg vmcs).guest_ds_access 6 5))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) DS
                        { (GetElem?.getElem! (← readReg SegCache) DS) with seg_present := ← (pure ((BitVec.access
                                (← readReg vmcs).guest_ds_access 7) &&& (Complement.complement
                                (BitVec.access (← readReg vmcs).guest_ds_access 16)))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) DS
                        { (GetElem?.getElem! (← readReg SegCache) DS) with seg_db := ← (pure (BitVec.access
                              (← readReg vmcs).guest_ds_access 14)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) DS
                        { (GetElem?.getElem! (← readReg SegCache) DS) with seg_g := ← (pure (BitVec.access
                              (← readReg vmcs).guest_ds_access 15)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) DS
                        { (GetElem?.getElem! (← readReg SegCache) DS) with seg_l := ← (pure (BitVec.access
                              (← readReg vmcs).guest_ds_access 13)) })
                      (write_segreg FS (← readReg vmcs).guest_fs_selector)
                      writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                        { (GetElem?.getElem! (← readReg SegCache) FS) with seg_base := ← (pure (← readReg vmcs).guest_fs_base) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                        { (GetElem?.getElem! (← readReg SegCache) FS) with seg_limit := ← (pure (← readReg vmcs).guest_fs_limit) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                        { (GetElem?.getElem! (← readReg SegCache) FS) with seg_type := ← (pure (Sail.BitVec.extractLsb
                              (← readReg vmcs).guest_fs_access 3 0)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                        { (GetElem?.getElem! (← readReg SegCache) FS) with seg_s := ← (pure (BitVec.access
                              (← readReg vmcs).guest_fs_access 4)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                        { (GetElem?.getElem! (← readReg SegCache) FS) with seg_dpl := ← (pure (BitVec.toNatInt
                              (Sail.BitVec.extractLsb (← readReg vmcs).guest_fs_access 6 5))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                        { (GetElem?.getElem! (← readReg SegCache) FS) with seg_present := ← (pure ((BitVec.access
                                (← readReg vmcs).guest_fs_access 7) &&& (Complement.complement
                                (BitVec.access (← readReg vmcs).guest_fs_access 16)))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                        { (GetElem?.getElem! (← readReg SegCache) FS) with seg_db := ← (pure (BitVec.access
                              (← readReg vmcs).guest_fs_access 14)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                        { (GetElem?.getElem! (← readReg SegCache) FS) with seg_g := ← (pure (BitVec.access
                              (← readReg vmcs).guest_fs_access 15)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                        { (GetElem?.getElem! (← readReg SegCache) FS) with seg_l := ← (pure (BitVec.access
                              (← readReg vmcs).guest_fs_access 13)) })
                      (write_segreg GS (← readReg vmcs).guest_gs_selector)
                      writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                        { (GetElem?.getElem! (← readReg SegCache) GS) with seg_base := ← (pure (← readReg vmcs).guest_gs_base) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                        { (GetElem?.getElem! (← readReg SegCache) GS) with seg_limit := ← (pure (← readReg vmcs).guest_gs_limit) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                        { (GetElem?.getElem! (← readReg SegCache) GS) with seg_type := ← (pure (Sail.BitVec.extractLsb
                              (← readReg vmcs).guest_gs_access 3 0)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                        { (GetElem?.getElem! (← readReg SegCache) GS) with seg_s := ← (pure (BitVec.access
                              (← readReg vmcs).guest_gs_access 4)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                        { (GetElem?.getElem! (← readReg SegCache) GS) with seg_dpl := ← (pure (BitVec.toNatInt
                              (Sail.BitVec.extractLsb (← readReg vmcs).guest_gs_access 6 5))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                        { (GetElem?.getElem! (← readReg SegCache) GS) with seg_present := ← (pure ((BitVec.access
                                (← readReg vmcs).guest_gs_access 7) &&& (Complement.complement
                                (BitVec.access (← readReg vmcs).guest_gs_access 16)))) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                        { (GetElem?.getElem! (← readReg SegCache) GS) with seg_db := ← (pure (BitVec.access
                              (← readReg vmcs).guest_gs_access 14)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                        { (GetElem?.getElem! (← readReg SegCache) GS) with seg_g := ← (pure (BitVec.access
                              (← readReg vmcs).guest_gs_access 15)) })
                      writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                        { (GetElem?.getElem! (← readReg SegCache) GS) with seg_l := ← (pure (BitVec.access
                              (← readReg vmcs).guest_gs_access 13)) })
                      writeReg LDTR (← readReg vmcs).guest_ldtr_selector
                      writeReg LDTR_base (← readReg vmcs).guest_ldtr_base
                      writeReg LDTR_limit (← readReg vmcs).guest_ldtr_limit
                      writeReg LDTR_valid ((BitVec.access (← readReg vmcs).guest_ldtr_access 16) == 0#1)
                      writeReg TR (← readReg vmcs).guest_tr_selector
                      writeReg TR_base (← readReg vmcs).guest_tr_base
                      writeReg TR_limit (← readReg vmcs).guest_tr_limit
                      writeReg TR_type (Sail.BitVec.extractLsb (← readReg vmcs).guest_tr_access 3
                        0)
                      writeReg GDTR_base (← readReg vmcs).guest_gdtr_base
                      writeReg GDTR_limit (Sail.BitVec.extractLsb
                        (← readReg vmcs).guest_gdtr_limit 15 0)
                      writeReg IDTR_base (← readReg vmcs).guest_idtr_base
                      writeReg IDTR_limit (Sail.BitVec.extractLsb
                        (← readReg vmcs).guest_idtr_limit 15 0)
                      (set_mode
                        (← do
                          if (((BitVec.access (← readReg EFER) 10) == 1#1) : Bool)
                          then
                            (do
                              if (((GetElem?.getElem! (← readReg SegCache) CS).seg_l == 1#1) : Bool)
                              then (pure LongMode)
                              else (pure CompatibilityMode))
                          else
                            (do
                              if (((BitVec.access (← readReg CR0) 0) == 1#1) : Bool)
                              then
                                (do
                                  if (((BitVec.access (← readReg vmcs).guest_rflags 17) == 1#1) : Bool)
                                  then (pure Virtual8086Mode)
                                  else (pure ProtectedMode))
                              else (pure RealMode))))
                      writeReg cur_cpl (← do
                        if (((← readReg cur_mode) == Virtual8086Mode) : Bool)
                        then (pure 3)
                        else
                          (pure (BitVec.toNatInt
                              (Sail.BitVec.extractLsb (← readReg vmcs).guest_cs_selector 1 0))))
                      writeReg sti_shadow (← do
                        if (((BitVec.access (← readReg vmcs).guest_interruptibility 0) == 1#1) : Bool)
                        then (pure 2)
                        else (pure 0))
                      writeReg ss_shadow (← do
                        if (((BitVec.access (← readReg vmcs).guest_interruptibility 1) == 1#1) : Bool)
                        then (pure 2)
                        else (pure 0))
                      writeReg system_state (← do
                        match (← readReg vmcs).guest_activity_state with
                        | 0x00000001 => (pure SysHalted)
                        | 0x00000003 => (pure SysWaitForSIPI)
                        | _ => (pure SysRunning))
                      let msr_fail : qword := (zeros (n := 64))
                      let msr_fail ← (( do
                        if (((BitVec.toNatInt (← readReg vmcs).entry_msr_load_count) >b 0) : Bool)
                        then
                          (do
                            let msr_off : qword := (zeros (n := 64))
                            let msr_idx_n : qword := (zeros (n := 64))
                            let msr_rem ← (( do (pure (← readReg vmcs).entry_msr_load_count) ) :
                              SailME Unit dword )
                            let (msr_fail, msr_idx_n, msr_off, msr_rem) ← (( do
                              let mut loop_vars := (msr_fail, msr_idx_n, msr_off, msr_rem)
                              while (λ (msr_fail, msr_idx_n, msr_off, msr_rem) =>
                                (((BitVec.toNatInt msr_rem) >b 0) && (msr_fail == (zeros (n := 64)))))
                                loop_vars
                                do
                                let (msr_fail, msr_idx_n, msr_off, msr_rem) := loop_vars
                                loop_vars ← do
                                  let entry_addr ← (( do
                                    (pure ((← readReg vmcs).entry_msr_load_addr + msr_off)) ) :
                                    SailME Unit qword )
                                  let header ← (( do (host_phys_read (n := 64) entry_addr) ) :
                                    SailME Unit qword )
                                  let msr_idx := (Sail.BitVec.extractLsb header 31 0)
                                  let msr_val ← (( do
                                    (host_phys_read (n := 64) (BitVec.addInt entry_addr 8)) ) :
                                    SailME Unit qword )
                                  let msr_idx_n : qword := (BitVec.addInt msr_idx_n 1)
                                  let msr_fail ← (( do
                                    if ((((Sail.BitVec.extractLsb header 63 32) != (zeros
                                             (n := ((63 -i 32) +i 1)))) || ((msr_idx == 0xC0000100#32) || ((msr_idx == 0xC0000101#32) || ((Sail.BitVec.extractLsb
                                                 msr_idx 31 8) == 0x000008#24)))) : Bool)
                                    then (pure msr_idx_n)
                                    else
                                      (do
                                        match msr_idx with
                                        | 0xC0000080 =>
                                          (do
                                            if ((← (efer_write_ok msr_val)) : Bool)
                                            then
                                              (do
                                                (efer_write msr_val)
                                                (pure msr_fail))
                                            else (pure msr_idx_n))
                                        | 0xC0000102 =>
                                          (do
                                            writeReg KERNEL_GS_BASE msr_val
                                            (pure msr_fail))
                                        | _ =>
                                          (do
                                            (msr_write msr_idx msr_val)
                                            (pure msr_fail))) ) : SailME Unit (BitVec 64) )
                                  let msr_off : qword := (BitVec.addInt msr_off 16)
                                  let msr_rem : dword := (BitVec.subInt msr_rem 1)
                                  (pure (msr_fail, msr_idx_n, msr_off, msr_rem))
                              (pure loop_vars) ) : SailME Unit
                              ((BitVec 64) × (BitVec 64) × (BitVec 64) × (BitVec 32)) )
                            (pure msr_fail))
                        else (pure msr_fail) ) : SailME Unit (BitVec 64) )
                      if ((msr_fail != (zeros (n := 64))) : Bool)
                      then
                        (do
                          (vm_exit_load_host (0x80000000#32 ||| VMEXIT_ENTRY_FAIL_MSR) msr_fail))
                      else
                        (do
                          writeReg in_vmx_non_root true
                          writeReg ept_active (((BitVec.access
                                (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
                                (← readReg vmcs).secondary_proc_controls 1) == 1#1))
                          if (is_launch : Bool)
                          then
                            writeReg vmcs { (← readReg vmcs) with launch_state := 0x00000001#32 }
                          else (pure ())
                          writeReg vmx_mtf_pending false
                          if ((((BitVec.access (← readReg vmcs).entry_interruption_info 31) == 1#1) && ((Sail.BitVec.extractLsb
                                   (← readReg vmcs).entry_interruption_info 10 8) == 0b111#3)) : Bool)
                          then
                            (do
                              writeReg vmx_mtf_pending true
                              writeReg vmcs { (← readReg vmcs) with entry_interruption_info := ← (pure ((← readReg vmcs).entry_interruption_info &&& 0x7FFFFFFF#32)) })
                          else
                            (do
                              if (((BitVec.access (← readReg vmcs).entry_interruption_info 31) == 1#1) : Bool)
                              then
                                (do
                                  writeReg vmx_mtf_pending ((BitVec.access
                                      (← readReg vmcs).primary_proc_controls 27) == 1#1)
                                  let inj_vec ← (( do
                                    (pure (BitVec.toNatInt
                                        (Sail.BitVec.extractLsb
                                          (← readReg vmcs).entry_interruption_info 7 0))) ) :
                                    SailME Unit exception_vector )
                                  let inj_type ← (( do
                                    (pure (Sail.BitVec.extractLsb
                                        (← readReg vmcs).entry_interruption_info 10 8)) ) : SailME
                                    Unit (BitVec 3) )
                                  let has_ec ← (( do
                                    (pure ((BitVec.access (← readReg vmcs).entry_interruption_info
                                          11) == 1#1)) ) : SailME Unit Bool )
                                  let ec ← (( do
                                    if (has_ec : Bool)
                                    then (pure (← readReg vmcs).entry_exception_errcode)
                                    else (pure 0x00000000#32) ) : SailME Unit dword )
                                  let kind : EventKind :=
                                    if (((inj_type == 0b000#3) || (inj_type == 0b010#3)) : Bool)
                                    then EV_ExternalInt
                                    else
                                      (if (((inj_type == 0b100#3) || (inj_type == 0b110#3)) : Bool)
                                      then EV_SoftwareInt
                                      else EV_Exception)
                                  writeReg next_event_type (some inj_type)
                                  writeReg next_event_injected true
                                  if (((inj_type == 0b100#3) || ((inj_type == 0b101#3) || (inj_type == 0b110#3))) : Bool)
                                  then
                                    writeReg sw_return_rip (some
                                      ((← readReg RIP) + (zero_extend (m := 64)
                                          (← readReg vmcs).entry_instr_length)))
                                  else (pure ())
                                  (deliver_exception_fuel 64 inj_vec ec kind)
                                  writeReg vmcs { (← readReg vmcs) with entry_interruption_info := ← (pure ((← readReg vmcs).entry_interruption_info &&& 0x7FFFFFFF#32)) })
                              else (pure ()))
                          writeReg next_rip (some (← readReg RIP))))))))

/-- Type quantifiers: seg : Nat, 0 ≤ seg ∧ seg ≤ 5 -/
def encode_seg_access (seg : Nat) : SailM (BitVec 32) := do
  (pure ((zero_extend (m := 32) (GetElem?.getElem! (← readReg SegCache) seg).seg_type) ||| ((shiftl
          (zero_extend (m := 32) (GetElem?.getElem! (← readReg SegCache) seg).seg_s) 4) ||| ((shiftl
            (to_bits (l := 32) (GetElem?.getElem! (← readReg SegCache) seg).seg_dpl) 5) ||| ((shiftl
              (zero_extend (m := 32) (GetElem?.getElem! (← readReg SegCache) seg).seg_present) 7) ||| ((shiftl
                (zero_extend (m := 32) (GetElem?.getElem! (← readReg SegCache) seg).seg_l) 13) ||| ((shiftl
                  (zero_extend (m := 32) (GetElem?.getElem! (← readReg SegCache) seg).seg_db) 14) ||| ((shiftl
                    (zero_extend (m := 32) (GetElem?.getElem! (← readReg SegCache) seg).seg_g) 15) ||| (← do
                    if (((seg != CS) && ((GetElem?.getElem! (← readReg SegCache) seg).seg_present == 0#1)) : Bool)
                    then (pure 0x00010000#32)
                    else (pure 0x00000000#32))))))))))

def vm_exit_msr_store (_ : Unit) : SailM Unit := do
  let msr_off : qword := (zeros (n := 64))
  let msr_rem ← (( do (pure (← readReg vmcs).exit_msr_store_count) ) : SailM dword )
  let (msr_off, msr_rem) ← (( do
    let mut loop_vars := (msr_off, msr_rem)
    while (λ (msr_off, msr_rem) => ((BitVec.toNatInt msr_rem) >b 0)) loop_vars do
      let (msr_off, msr_rem) := loop_vars
      loop_vars ← do
        let entry_addr ← (( do (pure ((← readReg vmcs).exit_msr_store_addr + msr_off)) ) : SailM
          qword )
        let msr_idx ← (( do (host_phys_read (n := 32) entry_addr) ) : SailM dword )
        let msr_val ← (( do
          match msr_idx with
          | 0xC0000080 => readReg EFER
          | 0xC0000100 => (pure (GetElem?.getElem! (← readReg SegCache) FS).seg_base)
          | 0xC0000101 => (pure (GetElem?.getElem! (← readReg SegCache) GS).seg_base)
          | 0xC0000102 => readReg KERNEL_GS_BASE
          | _ => (msr_read msr_idx) ) : SailM qword )
        (host_phys_write (n := 64) (BitVec.addInt entry_addr 8) msr_val)
        let msr_off : qword := (BitVec.addInt msr_off 16)
        let msr_rem : dword := (BitVec.subInt msr_rem 1)
        (pure (msr_off, msr_rem))
    (pure loop_vars) ) : SailM ((BitVec 64) × (BitVec 32)) )
  (pure ())

def complete_vm_exit (reason : (BitVec 32)) (qual : (BitVec 64)) : SailM Unit := do
  writeReg vmcs { (← readReg vmcs) with idt_vectoring_info := ← readReg vectoring_info }
  writeReg vmcs { (← readReg vmcs) with idt_vectoring_errcode := ← readReg vectoring_err }
  let vtype ← do (pure (Sail.BitVec.extractLsb (← readReg vectoring_info) 10 8))
  if ((((BitVec.access (← readReg vectoring_info) 31) == 1#1) && ((vtype == 0b100#3) || ((vtype == 0b101#3) || (vtype == 0b110#3)))) : Bool)
  then writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← readReg vectoring_len }
  else (pure ())
  writeReg vectoring_info (zeros (n := 32))
  writeReg sw_return_rip none
  writeReg vmcs { (← readReg vmcs) with guest_cr0 := ← readReg CR0 }
  writeReg vmcs { (← readReg vmcs) with guest_cr3 := ← readReg CR3 }
  writeReg vmcs { (← readReg vmcs) with guest_cr4 := ← readReg CR4 }
  if ((← readReg ept_active) : Bool)
  then
    (do
      if ((pae_paging (← readReg CR0) (← readReg CR4) (BitVec.access (← readReg EFER) 10)) : Bool)
      then
        writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (pae_pdptes_to_vector
              (← do
                match (← readReg pae_pdptes) with
                | .some e => (pure e)
                | none => (read_pae_pdptes (← readReg CR3))))) }
      else
        (do
          let loop_i_lower := 0
          let loop_i_upper := 3
          let mut loop_vars := ()
          for i in [loop_i_lower:loop_i_upper:1]i do
            let () := loop_vars
            loop_vars ← do
              let e ← (( do (undefined_bitvector 64) ) : SailM qword )
              writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (vectorUpdate
                    (← readReg vmcs).guest_pdpte i e)) }
          (pure loop_vars)))
  else (pure ())
  if (((BitVec.access (← readReg vmcs).exit_controls 2) == 1#1) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with guest_dr7 := ← readReg DR7 }
      writeReg vmcs { (← readReg vmcs) with guest_debugctl := ← readReg IA32_DEBUGCTL })
  else (pure ())
  if (((BitVec.access (← readReg vmcs).exit_controls 18) == 1#1) : Bool)
  then writeReg vmcs { (← readReg vmcs) with guest_pat := ← readReg IA32_PAT }
  else (pure ())
  if (((BitVec.access (← readReg vmcs).exit_controls 20) == 1#1) : Bool)
  then writeReg vmcs { (← readReg vmcs) with guest_efer := ← readReg EFER }
  else (pure ())
  writeReg vmcs { (← readReg vmcs) with guest_sysenter_cs := ← (pure (Sail.BitVec.extractLsb
        (← readReg IA32_SYSENTER_CS) 31 0)) }
  writeReg vmcs { (← readReg vmcs) with guest_sysenter_esp := ← readReg IA32_SYSENTER_ESP }
  writeReg vmcs { (← readReg vmcs) with guest_sysenter_eip := ← readReg IA32_SYSENTER_EIP }
  writeReg vmcs { (← readReg vmcs) with entry_controls := ← (pure (BitVec.update
        (← readReg vmcs).entry_controls 9 (BitVec.access (← readReg EFER) 10))) }
  writeReg vmcs { (← readReg vmcs) with guest_rip := ← readReg RIP }
  writeReg vmcs { (← readReg vmcs) with guest_rsp := ← (read_gpr (os := 64) RSP) }
  writeReg vmcs { (← readReg vmcs) with guest_rflags := ← (read_rflags ()) }
  writeReg vmcs { (← readReg vmcs) with guest_es_selector := ← (read_segreg ES) }
  writeReg vmcs { (← readReg vmcs) with guest_cs_selector := ← (read_segreg CS) }
  writeReg vmcs { (← readReg vmcs) with guest_ss_selector := ← (read_segreg SS) }
  writeReg vmcs { (← readReg vmcs) with guest_ds_selector := ← (read_segreg DS) }
  writeReg vmcs { (← readReg vmcs) with guest_fs_selector := ← (read_segreg FS) }
  writeReg vmcs { (← readReg vmcs) with guest_gs_selector := ← (read_segreg GS) }
  writeReg vmcs { (← readReg vmcs) with guest_es_base := ← (pure (GetElem?.getElem!
        (← readReg SegCache) ES).seg_base) }
  writeReg vmcs { (← readReg vmcs) with guest_cs_base := ← (pure (GetElem?.getElem!
        (← readReg SegCache) CS).seg_base) }
  writeReg vmcs { (← readReg vmcs) with guest_ss_base := ← (pure (GetElem?.getElem!
        (← readReg SegCache) SS).seg_base) }
  writeReg vmcs { (← readReg vmcs) with guest_ds_base := ← (pure (GetElem?.getElem!
        (← readReg SegCache) DS).seg_base) }
  writeReg vmcs { (← readReg vmcs) with guest_fs_base := ← (pure (GetElem?.getElem!
        (← readReg SegCache) FS).seg_base) }
  writeReg vmcs { (← readReg vmcs) with guest_gs_base := ← (pure (GetElem?.getElem!
        (← readReg SegCache) GS).seg_base) }
  writeReg vmcs { (← readReg vmcs) with guest_es_limit := ← (pure (GetElem?.getElem!
        (← readReg SegCache) ES).seg_limit) }
  writeReg vmcs { (← readReg vmcs) with guest_cs_limit := ← (pure (GetElem?.getElem!
        (← readReg SegCache) CS).seg_limit) }
  writeReg vmcs { (← readReg vmcs) with guest_ss_limit := ← (pure (GetElem?.getElem!
        (← readReg SegCache) SS).seg_limit) }
  writeReg vmcs { (← readReg vmcs) with guest_ds_limit := ← (pure (GetElem?.getElem!
        (← readReg SegCache) DS).seg_limit) }
  writeReg vmcs { (← readReg vmcs) with guest_fs_limit := ← (pure (GetElem?.getElem!
        (← readReg SegCache) FS).seg_limit) }
  writeReg vmcs { (← readReg vmcs) with guest_gs_limit := ← (pure (GetElem?.getElem!
        (← readReg SegCache) GS).seg_limit) }
  writeReg vmcs { (← readReg vmcs) with guest_es_access := ← (encode_seg_access ES) }
  writeReg vmcs { (← readReg vmcs) with guest_cs_access := ← (encode_seg_access CS) }
  writeReg vmcs { (← readReg vmcs) with guest_ss_access := ← (encode_seg_access SS) }
  writeReg vmcs { (← readReg vmcs) with guest_ds_access := ← (encode_seg_access DS) }
  writeReg vmcs { (← readReg vmcs) with guest_fs_access := ← (encode_seg_access FS) }
  writeReg vmcs { (← readReg vmcs) with guest_gs_access := ← (encode_seg_access GS) }
  writeReg vmcs { (← readReg vmcs) with guest_gdtr_base := ← readReg GDTR_base }
  writeReg vmcs { (← readReg vmcs) with guest_gdtr_limit := ← (pure (zero_extend (m := 32)
        (← readReg GDTR_limit))) }
  writeReg vmcs { (← readReg vmcs) with guest_idtr_base := ← readReg IDTR_base }
  writeReg vmcs { (← readReg vmcs) with guest_idtr_limit := ← (pure (zero_extend (m := 32)
        (← readReg IDTR_limit))) }
  writeReg vmcs { (← readReg vmcs) with guest_tr_selector := ← readReg TR }
  writeReg vmcs { (← readReg vmcs) with guest_tr_base := ← readReg TR_base }
  writeReg vmcs { (← readReg vmcs) with guest_tr_limit := ← readReg TR_limit }
  writeReg vmcs { (← readReg vmcs) with guest_tr_access := ← (pure (Sail.BitVec.updateSubrange
        (← readReg vmcs).guest_tr_access 3 0 (← readReg TR_type))) }
  writeReg vmcs { (← readReg vmcs) with guest_ldtr_selector := ← readReg LDTR }
  writeReg vmcs { (← readReg vmcs) with guest_ldtr_base := ← readReg LDTR_base }
  writeReg vmcs { (← readReg vmcs) with guest_ldtr_limit := ← readReg LDTR_limit }
  writeReg vmcs { (← readReg vmcs) with guest_ldtr_access := ← (pure (BitVec.update
        (← readReg vmcs).guest_ldtr_access 16
        (← do
          if ((← readReg LDTR_valid) : Bool)
          then (pure 0#1)
          else (pure 1#1)))) }
  writeReg vmcs { (← readReg vmcs) with guest_activity_state := ← match (← readReg system_state) with
    | .SysHalted => (pure 0x00000001#32)
    | .SysWaitForSIPI => (pure 0x00000003#32)
    | _ => (pure 0x00000000#32) }
  writeReg vmcs { (← readReg vmcs) with guest_interruptibility := ← (pure (Sail.BitVec.updateSubrange
        (← readReg vmcs).guest_interruptibility 1 0
        ((← do
            if (((← readReg ss_shadow) != 0) : Bool)
            then (pure 1#1)
            else (pure 0#1)) +++ (← do
            if (((← readReg sti_shadow) != 0) : Bool)
            then (pure 1#1)
            else (pure 0#1))))) }
  writeReg ept_active false
  if (((BitVec.toNatInt (← readReg vmcs).exit_msr_store_count) >b 0) : Bool)
  then (vm_exit_msr_store ())
  else (pure ())
  (vm_exit_load_host reason qual)

def vmx_exit_cpuid (_ : Unit) : SailM Unit := do
  if ((← readReg in_vmx_non_root) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_CPUID, 0x0000000000000000#64))))
  else (pure ())

def vmx_exit_invd (_ : Unit) : SailM Unit := do
  if ((← readReg in_vmx_non_root) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_INVD, 0x0000000000000000#64))))
  else (pure ())

def vmx_exit_xsetbv (_ : Unit) : SailM Unit := do
  if ((← readReg in_vmx_non_root) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_XSETBV, 0x0000000000000000#64))))
  else (pure ())

def vmx_exit_vmx_insn (reason : (BitVec 32)) : SailM Unit := do
  if ((← readReg in_vmx_non_root) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (reason, 0x0000000000000000#64))))
  else (pure ())

def vmx_exit_if_hlt (_ : Unit) : SailM Unit := do
  if (((← readReg in_vmx_non_root) && ((BitVec.access (← readReg vmcs).primary_proc_controls 7) == 1#1)) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_HLT, 0x0000000000000000#64))))
  else (pure ())

def vmx_exit_if_invlpg (linear_addr : (BitVec 64)) : SailM Unit := do
  if (((← readReg in_vmx_non_root) && ((BitVec.access (← readReg vmcs).primary_proc_controls 9) == 1#1)) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_INVLPG, linear_addr))))
  else (pure ())

def vmx_exit_descriptor (reason : (BitVec 32)) (modrm : (BitVec 8)) (pfx : Prefixes) : SailM Unit := do
  let md := (Sail.BitVec.extractLsb modrm 7 6)
  let rm := (Sail.BitVec.extractLsb modrm 2 0)
  let asz ← do (get_address_size pfx)
  let info ← (( do (undefined_bitvector 32) ) : SailM dword )
  let info : (BitVec 32) :=
    if (((reason == VMEXIT_INVEPT) || ((reason == VMEXIT_INVVPID) || ((reason == VMEXIT_INVPCID) || ((reason == VMEXIT_VMREAD) || (reason == VMEXIT_VMWRITE))))) : Bool)
    then (Sail.BitVec.updateSubrange info 31 28 (pfx.rex_r +++ (Sail.BitVec.extractLsb modrm 5 3)))
    else info
  let info : dword := (BitVec.update info 10 (bool_to_bit (md == 0b11#2)))
  let info ← (( do
    if ((md == 0b11#2) : Bool)
    then
      (do
        let info : dword := (Sail.BitVec.updateSubrange info 6 3 (pfx.rex_b +++ rm))
        writeReg vmcs { (← readReg vmcs) with exit_instr_info := info }
        (vmx_exit_vmx_insn reason)
        (pure info))
    else (pure info) ) : SailM (BitVec 32) )
  let info : dword := (BitVec.update info 27 0#1)
  let info : dword := (BitVec.update info 22 1#1)
  let seg : segreg_idx := DS
  let disp : qword := (zeros (n := 64))
  let (disp, info, seg) ← (( do
    if ((asz == 16) : Bool)
    then
      (do
        let info : dword := (Sail.BitVec.updateSubrange info 9 7 0b000#3)
        let bp := ((rm == 0b010#3) || ((rm == 0b011#3) || ((rm == 0b110#3) && (md != 0b00#2))))
        let seg : Nat :=
          if (bp : Bool)
          then SS
          else seg
        let info : dword :=
          (Sail.BitVec.updateSubrange info 26 23
            (match rm with
            | 0b100 => 0x6#4
            | 0b101 => 0x7#4
            | _ =>
              (if (bp : Bool)
              then 0x5#4
              else 0x3#4)))
        let info : (BitVec 32) :=
          if (((BitVec.access rm 2) == 0#1) : Bool)
          then
            (let info : dword := (Sail.BitVec.updateSubrange info 1 0 0b00#2)
            let info : dword := (BitVec.update info 22 0#1)
            (Sail.BitVec.updateSubrange info 21 18 (0b011#3 +++ (BitVec.access rm 0))))
          else info
        let info : (BitVec 32) :=
          if (((md == 0b00#2) && (rm == 0b110#3)) : Bool)
          then (BitVec.update info 27 1#1)
          else info
        let disp ← (( do
          if ((md == 0b01#2) : Bool)
          then
            (do
              (pure (sign_extend (m := 64) (← (fetch 1)))))
          else
            (do
              if (((md == 0b10#2) || ((BitVec.access info 27) == 1#1)) : Bool)
              then
                (do
                  (pure (sign_extend (m := 64) (← (fetch 2)))))
              else (pure disp)) ) : SailM (BitVec 64) )
        (pure (disp, info, seg)))
    else
      (do
        let info : dword :=
          (Sail.BitVec.updateSubrange info 9 7
            (if ((asz == 64) : Bool)
            then 0b010#3
            else 0b001#3))
        let base := rm
        let (base, info) ← (( do
          if ((rm == 0b100#3) : Bool)
          then
            (do
              let sib ← do (fetch 1)
              let base : (BitVec (2 - 0 + 1)) := (Sail.BitVec.extractLsb sib 2 0)
              let info : dword :=
                (Sail.BitVec.updateSubrange info 1 0 (Sail.BitVec.extractLsb sib 7 6))
              let info : dword :=
                (Sail.BitVec.updateSubrange info 21 18
                  (pfx.rex_x +++ (Sail.BitVec.extractLsb sib 5 3)))
              let info : (BitVec 32) :=
                if (((Sail.BitVec.extractLsb info 21 18) != 0x4#4) : Bool)
                then (BitVec.update info 22 0#1)
                else info
              (pure (base, info)))
          else (pure (base, info)) ) : SailM ((BitVec (2 - 0 + 1)) × (BitVec 32)) )
        let info : dword := (Sail.BitVec.updateSubrange info 26 23 (pfx.rex_b +++ base))
        let seg : segreg_idx := (base_default_seg base (BitVec.toNatInt md) pfx)
        let info : (BitVec 32) :=
          if (((md == 0b00#2) && (base == 0b101#3)) : Bool)
          then (BitVec.update info 27 1#1)
          else info
        let disp ← (( do
          if ((md == 0b01#2) : Bool)
          then
            (do
              (pure (sign_extend (m := 64) (← (fetch 1)))))
          else
            (do
              if (((md == 0b10#2) || ((BitVec.access info 27) == 1#1)) : Bool)
              then
                (do
                  (pure (sign_extend (m := 64) (← (fetch 4)))))
              else (pure disp)) ) : SailM (BitVec 64) )
        let disp ← (( do
          if ((((← readReg cur_mode) == LongMode) && ((md == 0b00#2) && (rm == 0b101#3))) : Bool)
          then
            (do
              (pure (disp + (← readReg decode_pos))))
          else (pure disp) ) : SailM (BitVec 64) )
        (pure (disp, info, seg))) ) : SailM ((BitVec 64) × (BitVec 32) × Nat) )
  if (((reason == VMEXIT_INVPCID) && (← do
         (pure ((← readReg cur_cpl) != 0)))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let info ← (( do
    if (((BitVec.access info 22) == 1#1) : Bool)
    then
      (do
        let info ← (pure (Sail.BitVec.updateSubrange info 1 0 (← (undefined_bitvector 2))))
        (pure (Sail.BitVec.updateSubrange info 21 18 (← (undefined_bitvector 4)))))
    else (pure info) ) : SailM (BitVec 32) )
  let info ← (( do
    if (((BitVec.access info 27) == 1#1) : Bool)
    then
      (do
        (pure (Sail.BitVec.updateSubrange info 26 23 (← (undefined_bitvector 4)))))
    else (pure info) ) : SailM (BitVec 32) )
  let disp ← (( do
    if ((asz == 16) : Bool)
    then
      (do
        (pure (Sail.BitVec.updateSubrange disp 63 16 (← (undefined_bitvector 48)))))
    else (pure disp) ) : SailM (BitVec 64) )
  let disp ← (( do
    if ((asz == 32) : Bool)
    then
      (do
        (pure (Sail.BitVec.updateSubrange disp 63 32 (← (undefined_bitvector 32)))))
    else (pure disp) ) : SailM (BitVec 64) )
  let info : dword :=
    (Sail.BitVec.updateSubrange info 17 15 (to_bits (l := 3) (resolve_seg pfx seg)))
  writeReg vmcs { (← readReg vmcs) with exit_instr_info := info }
  writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
        ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
  sailThrow ((VMExit (reason, disp)))

def vmx_exit_if_rdpmc (_ : Unit) : SailM Unit := do
  if (((← readReg in_vmx_non_root) && (((BitVec.access (← readReg vmcs).primary_proc_controls 11) == 1#1) && (← do
           (pure (((← readReg cur_cpl) == 0) || ((BitVec.access (← readReg CR4) 8) == 1#1)))))) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_RDPMC, (zeros (n := 64))))))
  else (pure ())

def vmx_tsc_offset (_ : Unit) : SailM (BitVec 64) := do
  (pure ((← readReg vmcs).tsc_offset &&& (sign_extend (m := 64)
        (bool_to_bit
          ((← readReg in_vmx_non_root) && ((BitVec.access (← readReg vmcs).primary_proc_controls
                3) == 1#1))))))

def vmx_exit_if_rdtsc (_ : Unit) : SailM Unit := do
  if (((← readReg in_vmx_non_root) && ((BitVec.access (← readReg vmcs).primary_proc_controls 12) == 1#1)) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_RDTSC, 0x0000000000000000#64))))
  else (pure ())

/-- Type quantifiers: k_ex1350275_ : Bool -/
def vmx_check_msr_bitmap (msr_idx : (BitVec 32)) (is_write : Bool) : SailM Bool := do
  let region_base : qword := (zeros (n := 64))
  let msr_rel : (BitVec 13) := (zeros (n := 13))
  let in_range : Bool := false
  let (in_range, msr_rel, region_base) : (Bool × (BitVec 13) × (BitVec 64)) :=
    if ((zopz0zIzJ_u msr_idx 0x00001FFF#32) : Bool)
    then
      (let region_base : qword :=
        if (is_write : Bool)
        then 0x0000000000000800#64
        else (zeros (n := 64))
      let msr_rel : (BitVec 13) := (Sail.BitVec.extractLsb msr_idx 12 0)
      let in_range : Bool := true
      (in_range, msr_rel, region_base))
    else
      (let (in_range, msr_rel, region_base) : (Bool × (BitVec 13) × (BitVec 64)) :=
        if (((zopz0zKzJ_u msr_idx 0xC0000000#32) && (zopz0zIzJ_u msr_idx 0xC0001FFF#32)) : Bool)
        then
          (let region_base : qword :=
            if (is_write : Bool)
            then 0x0000000000000C00#64
            else 0x0000000000000400#64
          let msr_rel : (BitVec 13) := (Sail.BitVec.extractLsb msr_idx 12 0)
          let in_range : Bool := true
          (in_range, msr_rel, region_base))
        else (in_range, msr_rel, region_base)
      (in_range, msr_rel, region_base))
  if ((! in_range) : Bool)
  then (pure true)
  else
    (do
      let addr ← (( do
        (pure (((← readReg vmcs).msr_bitmap + region_base) + (zero_extend (m := 64)
              (Sail.BitVec.extractLsb msr_rel 12 3)))) ) : SailM qword )
      let byte_val ← (( do (host_phys_read (n := 8) addr) ) : SailM (BitVec 8) )
      let bit_in_byte : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb msr_rel 2 0))
      (pure ((BitVec.access byte_val bit_in_byte) == 1#1)))

def vmx_exit_if_rdmsr (_ : Unit) : SailM Unit := do
  if ((← readReg in_vmx_non_root) : Bool)
  then
    (do
      let should_exit ← (( do
        if (((BitVec.access (← readReg vmcs).primary_proc_controls 28) == 0#1) : Bool)
        then (pure true)
        else (vmx_check_msr_bitmap (← (read_gpr (os := 32) RCX)) false) ) : SailM Bool )
      if (should_exit : Bool)
      then
        (do
          writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
                ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
          sailThrow ((VMExit (VMEXIT_RDMSR, 0x0000000000000000#64))))
      else (pure ()))
  else (pure ())

def vmx_exit_if_wrmsr (_ : Unit) : SailM Unit := do
  if ((← readReg in_vmx_non_root) : Bool)
  then
    (do
      let should_exit ← (( do
        if (((BitVec.access (← readReg vmcs).primary_proc_controls 28) == 0#1) : Bool)
        then (pure true)
        else (vmx_check_msr_bitmap (← (read_gpr (os := 32) RCX)) true) ) : SailM Bool )
      if (should_exit : Bool)
      then
        (do
          writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
                ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
          sailThrow ((VMExit (VMEXIT_WRMSR, 0x0000000000000000#64))))
      else (pure ()))
  else (pure ())

def vmx_exit_if_dr_access (_ : Unit) : SailM Unit := do
  if (((← readReg in_vmx_non_root) && ((BitVec.access (← readReg vmcs).primary_proc_controls 23) == 1#1)) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_DR_ACCESS, 0x0000000000000000#64))))
  else (pure ())

/-- Type quantifiers: size : Nat, List.elem size [8, 16, 32, 64] -/
def vmx_check_io_bitmap (port : (BitVec 16)) (size : Nat) : SailM Bool := do
  let nbytes : (BitVec 3) :=
    match size with
    | 8 => 0b001#3
    | 16 => 0b010#3
    | 32 => 0b100#3
    | _ => 0b100#3
  let any_set : Bool := false
  let loop_i_lower := 0
  let loop_i_upper := 3
  let mut loop_vars := any_set
  for i in [loop_i_lower:loop_i_upper:1]i do
    let any_set := loop_vars
    loop_vars ← do
      if ((zopz0zI_u (to_bits (l := 3) i) nbytes) : Bool)
      then
        (do
          let p : (BitVec 17) :=
            ((zero_extend (m := 17) port) + (zero_extend (m := 17) (to_bits (l := 3) i)))
          if (((BitVec.access p 16) == 0#1) : Bool)
          then
            (do
              let port16 : word := (Sail.BitVec.extractLsb p 15 0)
              let bitmap_base ← (( do
                if (((BitVec.access port16 15) == 0#1) : Bool)
                then (pure (← readReg vmcs).io_bitmap_a)
                else (pure (← readReg vmcs).io_bitmap_b) ) : SailM qword )
              let bit_idx : (BitVec 15) := (Sail.BitVec.extractLsb port16 14 0)
              let addr : qword :=
                (bitmap_base + (zero_extend (m := 64) (Sail.BitVec.extractLsb bit_idx 14 3)))
              let byte_val ← (( do (host_phys_read (n := 8) addr) ) : SailM (BitVec 8) )
              let bit_in_byte : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb bit_idx 2 0))
              if (((BitVec.access byte_val bit_in_byte) == 1#1) : Bool)
              then (pure true)
              else (pure any_set))
          else (pure true))
      else (pure any_set)
  (pure loop_vars)

def undefined_IOForm (_ : Unit) : SailM IOForm := do
  (internal_pick [IO_dx, IO_imm, IO_string, IO_rep_string])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def IOForm_of_num (arg_ : Nat) : IOForm :=
  match arg_ with
  | 0 => IO_dx
  | 1 => IO_imm
  | 2 => IO_string
  | _ => IO_rep_string

def num_of_IOForm (arg_ : IOForm) : Int :=
  match arg_ with
  | .IO_dx => 0
  | .IO_imm => 1
  | .IO_string => 2
  | .IO_rep_string => 3

/-- Type quantifiers: k_ex1350278_ : Bool, size : Nat, List.elem size [8, 16, 32, 64] -/
def check_io_access (port : (BitVec 16)) (size : Nat) (is_in : Bool) (form : IOForm) : SailM Unit := do
  (check_io_permission port
    (if ((size == 64) : Bool)
    then 4
    else (Int.tdiv size 8)))
  let should_exit ← (( do
    if (((← readReg in_vmx_non_root) && ((BitVec.access (← readReg vmcs).primary_proc_controls
             25) == 1#1)) : Bool)
    then (vmx_check_io_bitmap port size)
    else (pure ((BitVec.access (← readReg vmcs).primary_proc_controls 24) == 1#1)) ) : SailM Bool
    )
  if (((← readReg in_vmx_non_root) && should_exit) : Bool)
  then
    (do
      let form_bits : qword :=
        match form with
        | .IO_dx => 0x0000000000000000#64
        | .IO_imm => 0x0000000000000040#64
        | .IO_string => 0x0000000000000010#64
        | .IO_rep_string => 0x0000000000000030#64
      let size_enc : qword :=
        match size with
        | 8 => 0x0000000000000000#64
        | 16 => 0x0000000000000001#64
        | 32 => 0x0000000000000003#64
        | _ => 0x0000000000000003#64
      let dir_bit : qword :=
        if (is_in : Bool)
        then 0x0000000000000008#64
        else 0x0000000000000000#64
      let qual : qword :=
        (size_enc ||| (dir_bit ||| (form_bits ||| (shiftl (zero_extend (m := 64) port) 16))))
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_IO_INSTRUCTION, qual))))
  else (pure ())

def vmx_exit_if_pause (_ : Unit) : SailM Unit := do
  if (((← readReg in_vmx_non_root) && ((BitVec.access (← readReg vmcs).primary_proc_controls 30) == 1#1)) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_PAUSE, 0x0000000000000000#64))))
  else (pure ())

def vmx_exit_if_wbinvd (_ : Unit) : SailM Unit := do
  if ((← readReg in_vmx_non_root) : Bool)
  then
    (do
      if ((((BitVec.access (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
               (← readReg vmcs).secondary_proc_controls 6) == 1#1)) : Bool)
      then
        (do
          writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
                ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
          sailThrow ((VMExit (VMEXIT_WBINVD, 0x0000000000000000#64))))
      else (pure ()))
  else (pure ())

/-- Type quantifiers: n : Nat, 0 ≤ n ∧ n ≤ 31 -/
def vmx_secondary_on (n : Nat) : SailM Bool := do
  (pure (((BitVec.access (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
          (← readReg vmcs).secondary_proc_controls n) == 1#1)))

def vmx_rdtscp_enabled (_ : Unit) : SailM Bool := do
  (pure ((! (← readReg in_vmx_non_root)) || (← (vmx_secondary_on 3))))

def vmx_xsaves_enabled (_ : Unit) : SailM Bool := do
  (pure ((! (← readReg in_vmx_non_root)) || (← (vmx_secondary_on 20))))

def vmx_exit_if_rdtscp (_ : Unit) : SailM Unit := do
  if (((← readReg in_vmx_non_root) && ((BitVec.access (← readReg vmcs).primary_proc_controls 12) == 1#1)) : Bool)
  then
    (do
      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
            ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
      sailThrow ((VMExit (VMEXIT_RDTSCP, 0x0000000000000000#64))))
  else (pure ())

def cr3_is_target (value : (BitVec 64)) : SailM Bool := do
  let n ← do (pure (BitVec.toNatInt (← readReg vmcs).cr3_target_count))
  (pure (((n >b 0) && (value == (← readReg vmcs).cr3_target_0)) || (((n >b 1) && (value == (← readReg vmcs).cr3_target_1)) || (((n >b 2) && (value == (← readReg vmcs).cr3_target_2)) || ((n >b 3) && (value == (← readReg vmcs).cr3_target_3))))))

/-- Type quantifiers: reg : Nat, cr_idx : Nat, 0 ≤ cr_idx ∧ cr_idx ≤ 15, 0 ≤ reg ∧
  reg ≤ 15 -/
def vmx_prepare_cr_write (cr_idx : Nat) (reg : Nat) (source : (BitVec 64)) : SailM (BitVec 64) := do
  if ((! (← readReg in_vmx_non_root)) : Bool)
  then (pure source)
  else
    (do
      let (owned, shadow_val, actual) ← (( do
        match cr_idx with
        | 0 =>
          (pure ((← readReg vmcs).cr0_guest_host_mask, (← readReg vmcs).cr0_read_shadow, (← readReg CR0)))
        | 4 =>
          (pure ((← readReg vmcs).cr4_guest_host_mask, (← readReg vmcs).cr4_read_shadow, (← readReg CR4)))
        | _ => (pure ((zeros (n := 64)), (zeros (n := 64)), (zeros (n := 64)))) ) : SailM
        (qword × qword × qword) )
      let cr3_exit ← do
        (pure ((cr_idx == 3) && (((BitVec.access (← readReg vmcs).primary_proc_controls 15) == 1#1) && (! (← (cr3_is_target
                    source))))))
      if ((cr3_exit || (((source ^^^ shadow_val) &&& owned) != (zeros (n := 64)))) : Bool)
      then
        (do
          let qual : qword :=
            (zero_extend (m := 64)
              ((to_bits (l := 4) reg) +++ (0x0#4 +++ (to_bits (l := 4) cr_idx))))
          writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
                ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
          sailThrow ((VMExit (VMEXIT_CR_ACCESS, qual))))
      else (pure ())
      let value := ((source &&& (Complement.complement owned)) ||| (actual &&& owned))
      let unrestricted ← do
        (pure (((BitVec.access (← readReg vmcs).primary_proc_controls 31) == 1#1) && ((BitVec.access
                (← readReg vmcs).secondary_proc_controls 7) == 1#1)))
      let required : qword :=
        match cr_idx with
        | 0 =>
          (if (unrestricted : Bool)
          then 0x0000000000000020#64
          else 0x0000000080000021#64)
        | 4 => 0x0000000000002000#64
        | _ => (zeros (n := 64))
      if (((value &&& required) != required) : Bool)
      then (raise_GP0 ())
      else (pure ())
      (pure value))

/-- Type quantifiers: cr_idx : Nat, 0 ≤ cr_idx ∧ cr_idx ≤ 15 -/
def vmx_cr_fixed_check (cr_idx : Nat) (value : (BitVec 64)) : SailM Unit := do
  if ((← readReg in_vmx_root) : Bool)
  then
    (do
      let ok ← (( do
        match cr_idx with
        | 0 =>
          (pure (vmx_valid_cr0 value ((← readReg in_vmx_non_root) && (← (vmx_secondary_on 7)))))
        | 4 => (vmx_valid_cr4 value)
        | _ => (pure true) ) : SailM Bool )
      if ((! ok) : Bool)
      then (raise_GP0 ())
      else (pure ()))
  else (pure ())

def write_vtpr (tpr : (BitVec 4)) : SailM Unit := do
  let vtpr : dword := (zero_extend (m := 32) (tpr +++ 0x0#4))
  (mem_write_event (n := 32) acc_implicit
    ((← readReg vmcs).virtual_apic_page_addr + 0x0000000000000080#64) vtpr)
  if (((BitVec.toNatInt tpr) <b (BitVec.toNatInt
         (Sail.BitVec.extractLsb (← readReg vmcs).tpr_threshold 3 0))) : Bool)
  then writeReg vmx_tpr_below_pending true
  else (pure ())

/-- Type quantifiers: cr_idx : Nat, 0 ≤ cr_idx ∧ cr_idx ≤ 15 -/
def vmx_cr_read_shadow (cr_idx : Nat) : SailM (Option (BitVec 64)) := do
  if ((← readReg in_vmx_non_root) : Bool)
  then
    (do
      match cr_idx with
      | 0 =>
        (pure (some
            (((← readReg CR0) &&& (Complement.complement (← readReg vmcs).cr0_guest_host_mask)) ||| ((← readReg vmcs).cr0_read_shadow &&& (← readReg vmcs).cr0_guest_host_mask))))
      | 4 =>
        (pure (some
            (((← readReg CR4) &&& (Complement.complement (← readReg vmcs).cr4_guest_host_mask)) ||| ((← readReg vmcs).cr4_read_shadow &&& (← readReg vmcs).cr4_guest_host_mask))))
      | 8 =>
        (do
          if ((← (vmx_tpr_shadow ())) : Bool)
          then
            (pure (some (zero_extend (m := 64) (Sail.BitVec.extractLsb (← (read_vtpr ())) 7 4))))
          else (pure none))
      | _ => (pure none))
  else (pure none)

def vmx_guest_cr0 (_ : Unit) : SailM (BitVec 64) := do
  match (← (vmx_cr_read_shadow 0)) with
  | .some v => (pure v)
  | none => readReg CR0

