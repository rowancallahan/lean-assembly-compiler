import X86S.X86S
import X86S.Prelude
import X86S.Regs
import X86S.Paging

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

def vmcs_read_field (encoding : (BitVec 32)) : SailM (Option (BitVec 64)) := do
  match encoding with
  | 0x00000000 => (pure (some (zero_extend (m := 64) (← readReg vmcs).vpid)))
  | 0x00000800 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_es_selector)))
  | 0x00000802 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_cs_selector)))
  | 0x00000804 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_ss_selector)))
  | 0x00000806 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_ds_selector)))
  | 0x00000808 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_fs_selector)))
  | 0x0000080A => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_gs_selector)))
  | 0x0000080C => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_ldtr_selector)))
  | 0x0000080E => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_tr_selector)))
  | 0x00000C00 => (pure (some (zero_extend (m := 64) (← readReg vmcs).host_es_selector)))
  | 0x00000C02 => (pure (some (zero_extend (m := 64) (← readReg vmcs).host_cs_selector)))
  | 0x00000C04 => (pure (some (zero_extend (m := 64) (← readReg vmcs).host_ss_selector)))
  | 0x00000C06 => (pure (some (zero_extend (m := 64) (← readReg vmcs).host_ds_selector)))
  | 0x00000C08 => (pure (some (zero_extend (m := 64) (← readReg vmcs).host_fs_selector)))
  | 0x00000C0A => (pure (some (zero_extend (m := 64) (← readReg vmcs).host_gs_selector)))
  | 0x00000C0C => (pure (some (zero_extend (m := 64) (← readReg vmcs).host_tr_selector)))
  | 0x00002000 => (pure (some (← readReg vmcs).io_bitmap_a))
  | 0x00002002 => (pure (some (← readReg vmcs).io_bitmap_b))
  | 0x00002004 => (pure (some (← readReg vmcs).msr_bitmap))
  | 0x00002006 => (pure (some (← readReg vmcs).exit_msr_store_addr))
  | 0x00002008 => (pure (some (← readReg vmcs).exit_msr_load_addr))
  | 0x0000200A => (pure (some (← readReg vmcs).entry_msr_load_addr))
  | 0x0000200C => (pure (some (← readReg vmcs).executive_vmcs_pointer))
  | 0x00002010 => (pure (some (← readReg vmcs).tsc_offset))
  | 0x00002400 => (pure (some (← readReg vmcs).guest_physical_address))
  | 0x00002012 => (pure (some (← readReg vmcs).virtual_apic_page_addr))
  | 0x0000201A => (pure (some (← readReg vmcs).ept_pointer))
  | 0x00002018 => (pure (some (← readReg vmcs).vm_function_controls))
  | 0x00002024 => (pure (some (← readReg vmcs).eptp_list_address))
  | 0x0000202C => (pure (some (← readReg vmcs).xss_exiting_bitmap))
  | 0x00002800 => (pure (some (← readReg vmcs).guest_vmcs_link_pointer))
  | 0x00002802 => (pure (some (← readReg vmcs).guest_debugctl))
  | 0x00002804 => (pure (some (← readReg vmcs).guest_pat))
  | 0x00002806 => (pure (some (← readReg vmcs).guest_efer))
  | 0x00002808 => (pure (some (← readReg vmcs).guest_perf_global_ctrl))
  | 0x0000280A => (pure (some (GetElem?.getElem! (← readReg vmcs).guest_pdpte 0)))
  | 0x0000280C => (pure (some (GetElem?.getElem! (← readReg vmcs).guest_pdpte 1)))
  | 0x0000280E => (pure (some (GetElem?.getElem! (← readReg vmcs).guest_pdpte 2)))
  | 0x00002810 => (pure (some (GetElem?.getElem! (← readReg vmcs).guest_pdpte 3)))
  | 0x00002C00 => (pure (some (← readReg vmcs).host_pat))
  | 0x00002C02 => (pure (some (← readReg vmcs).host_efer))
  | 0x00002C04 => (pure (some (← readReg vmcs).host_perf_global_ctrl))
  | 0x00004000 => (pure (some (zero_extend (m := 64) (← readReg vmcs).pin_based_controls)))
  | 0x00004002 => (pure (some (zero_extend (m := 64) (← readReg vmcs).primary_proc_controls)))
  | 0x00004004 => (pure (some (zero_extend (m := 64) (← readReg vmcs).exception_bitmap)))
  | 0x00004006 => (pure (some (zero_extend (m := 64) (← readReg vmcs).page_fault_error_mask)))
  | 0x00004008 => (pure (some (zero_extend (m := 64) (← readReg vmcs).page_fault_error_match)))
  | 0x0000400A => (pure (some (zero_extend (m := 64) (← readReg vmcs).cr3_target_count)))
  | 0x0000400C => (pure (some (zero_extend (m := 64) (← readReg vmcs).exit_controls)))
  | 0x0000400E => (pure (some (zero_extend (m := 64) (← readReg vmcs).exit_msr_store_count)))
  | 0x00004010 => (pure (some (zero_extend (m := 64) (← readReg vmcs).exit_msr_load_count)))
  | 0x00004012 => (pure (some (zero_extend (m := 64) (← readReg vmcs).entry_controls)))
  | 0x00004014 => (pure (some (zero_extend (m := 64) (← readReg vmcs).entry_msr_load_count)))
  | 0x00004016 => (pure (some (zero_extend (m := 64) (← readReg vmcs).entry_interruption_info)))
  | 0x00004018 => (pure (some (zero_extend (m := 64) (← readReg vmcs).entry_exception_errcode)))
  | 0x0000401A => (pure (some (zero_extend (m := 64) (← readReg vmcs).entry_instr_length)))
  | 0x0000401C => (pure (some (zero_extend (m := 64) (← readReg vmcs).tpr_threshold)))
  | 0x0000401E => (pure (some (zero_extend (m := 64) (← readReg vmcs).secondary_proc_controls)))
  | 0x00004400 => (pure (some (zero_extend (m := 64) (← readReg vmcs).vm_instruction_error)))
  | 0x00004402 => (pure (some (zero_extend (m := 64) (← readReg vmcs).exit_reason)))
  | 0x00004404 => (pure (some (zero_extend (m := 64) (← readReg vmcs).exit_interruption_info)))
  | 0x00004406 => (pure (some (zero_extend (m := 64) (← readReg vmcs).exit_interruption_errcode)))
  | 0x00004408 => (pure (some (zero_extend (m := 64) (← readReg vmcs).idt_vectoring_info)))
  | 0x0000440A => (pure (some (zero_extend (m := 64) (← readReg vmcs).idt_vectoring_errcode)))
  | 0x0000440C => (pure (some (zero_extend (m := 64) (← readReg vmcs).exit_instr_length)))
  | 0x0000440E => (pure (some (zero_extend (m := 64) (← readReg vmcs).exit_instr_info)))
  | 0x00004800 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_es_limit)))
  | 0x00004802 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_cs_limit)))
  | 0x00004804 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_ss_limit)))
  | 0x00004806 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_ds_limit)))
  | 0x00004808 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_fs_limit)))
  | 0x0000480A => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_gs_limit)))
  | 0x0000480C => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_ldtr_limit)))
  | 0x0000480E => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_tr_limit)))
  | 0x00004810 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_gdtr_limit)))
  | 0x00004812 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_idtr_limit)))
  | 0x00004814 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_es_access)))
  | 0x00004816 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_cs_access)))
  | 0x00004818 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_ss_access)))
  | 0x0000481A => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_ds_access)))
  | 0x0000481C => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_fs_access)))
  | 0x0000481E => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_gs_access)))
  | 0x00004820 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_ldtr_access)))
  | 0x00004822 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_tr_access)))
  | 0x00004824 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_interruptibility)))
  | 0x00004826 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_activity_state)))
  | 0x00004828 => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_smbase)))
  | 0x0000482A => (pure (some (zero_extend (m := 64) (← readReg vmcs).guest_sysenter_cs)))
  | 0x00004C00 => (pure (some (zero_extend (m := 64) (← readReg vmcs).host_sysenter_cs)))
  | 0x00006000 => (pure (some (← readReg vmcs).cr0_guest_host_mask))
  | 0x00006002 => (pure (some (← readReg vmcs).cr4_guest_host_mask))
  | 0x00006004 => (pure (some (← readReg vmcs).cr0_read_shadow))
  | 0x00006006 => (pure (some (← readReg vmcs).cr4_read_shadow))
  | 0x00006008 => (pure (some (← readReg vmcs).cr3_target_0))
  | 0x0000600A => (pure (some (← readReg vmcs).cr3_target_1))
  | 0x0000600C => (pure (some (← readReg vmcs).cr3_target_2))
  | 0x0000600E => (pure (some (← readReg vmcs).cr3_target_3))
  | 0x00006400 => (pure (some (← readReg vmcs).exit_qualification))
  | 0x00006402 =>
    (pure (some
        (← do
          (undefined_bitvector 64))))
  | 0x00006404 =>
    (pure (some
        (← do
          (undefined_bitvector 64))))
  | 0x00006406 =>
    (pure (some
        (← do
          (undefined_bitvector 64))))
  | 0x00006408 =>
    (pure (some
        (← do
          (undefined_bitvector 64))))
  | 0x0000640A => (pure (some (← readReg vmcs).guest_linear_address))
  | 0x00006800 => (pure (some (← readReg vmcs).guest_cr0))
  | 0x00006802 => (pure (some (← readReg vmcs).guest_cr3))
  | 0x00006804 => (pure (some (← readReg vmcs).guest_cr4))
  | 0x00006806 => (pure (some (← readReg vmcs).guest_es_base))
  | 0x00006808 => (pure (some (← readReg vmcs).guest_cs_base))
  | 0x0000680A => (pure (some (← readReg vmcs).guest_ss_base))
  | 0x0000680C => (pure (some (← readReg vmcs).guest_ds_base))
  | 0x0000680E => (pure (some (← readReg vmcs).guest_fs_base))
  | 0x00006810 => (pure (some (← readReg vmcs).guest_gs_base))
  | 0x00006812 => (pure (some (← readReg vmcs).guest_ldtr_base))
  | 0x00006814 => (pure (some (← readReg vmcs).guest_tr_base))
  | 0x00006816 => (pure (some (← readReg vmcs).guest_gdtr_base))
  | 0x00006818 => (pure (some (← readReg vmcs).guest_idtr_base))
  | 0x0000681A => (pure (some (← readReg vmcs).guest_dr7))
  | 0x0000681C => (pure (some (← readReg vmcs).guest_rsp))
  | 0x0000681E => (pure (some (← readReg vmcs).guest_rip))
  | 0x00006820 => (pure (some (← readReg vmcs).guest_rflags))
  | 0x00006822 => (pure (some (← readReg vmcs).guest_pending_dbg_exc))
  | 0x00006824 => (pure (some (← readReg vmcs).guest_sysenter_esp))
  | 0x00006826 => (pure (some (← readReg vmcs).guest_sysenter_eip))
  | 0x00006C00 => (pure (some (← readReg vmcs).host_cr0))
  | 0x00006C02 => (pure (some (← readReg vmcs).host_cr3))
  | 0x00006C04 => (pure (some (← readReg vmcs).host_cr4))
  | 0x00006C06 => (pure (some (← readReg vmcs).host_fs_base))
  | 0x00006C08 => (pure (some (← readReg vmcs).host_gs_base))
  | 0x00006C0A => (pure (some (← readReg vmcs).host_tr_base))
  | 0x00006C0C => (pure (some (← readReg vmcs).host_gdtr_base))
  | 0x00006C0E => (pure (some (← readReg vmcs).host_idtr_base))
  | 0x00006C10 => (pure (some (← readReg vmcs).host_sysenter_esp))
  | 0x00006C12 => (pure (some (← readReg vmcs).host_sysenter_eip))
  | 0x00006C14 => (pure (some (← readReg vmcs).host_rsp))
  | 0x00006C16 => (pure (some (← readReg vmcs).host_rip))
  | _ => (pure none)

def vmcs_write_field (encoding : (BitVec 32)) (value : (BitVec 64)) : SailM Bool := do
  match encoding with
  | 0x00000000 =>
    (do
      writeReg vmcs { (← readReg vmcs) with vpid := (Sail.BitVec.extractLsb value 15 0) }
      (pure true))
  | 0x00000800 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_es_selector := (Sail.BitVec.extractLsb value 15
          0) }
      (pure true))
  | 0x00000802 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_cs_selector := (Sail.BitVec.extractLsb value 15
          0) }
      (pure true))
  | 0x00000804 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ss_selector := (Sail.BitVec.extractLsb value 15
          0) }
      (pure true))
  | 0x00000806 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ds_selector := (Sail.BitVec.extractLsb value 15
          0) }
      (pure true))
  | 0x00000808 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_fs_selector := (Sail.BitVec.extractLsb value 15
          0) }
      (pure true))
  | 0x0000080A =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_gs_selector := (Sail.BitVec.extractLsb value 15
          0) }
      (pure true))
  | 0x0000080C =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ldtr_selector := (Sail.BitVec.extractLsb value
          15 0) }
      (pure true))
  | 0x0000080E =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_tr_selector := (Sail.BitVec.extractLsb value 15
          0) }
      (pure true))
  | 0x00000C00 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_es_selector := (Sail.BitVec.extractLsb value 15 0) }
      (pure true))
  | 0x00000C02 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_cs_selector := (Sail.BitVec.extractLsb value 15 0) }
      (pure true))
  | 0x00000C04 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_ss_selector := (Sail.BitVec.extractLsb value 15 0) }
      (pure true))
  | 0x00000C06 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_ds_selector := (Sail.BitVec.extractLsb value 15 0) }
      (pure true))
  | 0x00000C08 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_fs_selector := (Sail.BitVec.extractLsb value 15 0) }
      (pure true))
  | 0x00000C0A =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_gs_selector := (Sail.BitVec.extractLsb value 15 0) }
      (pure true))
  | 0x00000C0C =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_tr_selector := (Sail.BitVec.extractLsb value 15 0) }
      (pure true))
  | 0x00002000 =>
    (do
      writeReg vmcs { (← readReg vmcs) with io_bitmap_a := value }
      (pure true))
  | 0x00002002 =>
    (do
      writeReg vmcs { (← readReg vmcs) with io_bitmap_b := value }
      (pure true))
  | 0x00002004 =>
    (do
      writeReg vmcs { (← readReg vmcs) with msr_bitmap := value }
      (pure true))
  | 0x00002006 =>
    (do
      writeReg vmcs { (← readReg vmcs) with exit_msr_store_addr := value }
      (pure true))
  | 0x00002008 =>
    (do
      writeReg vmcs { (← readReg vmcs) with exit_msr_load_addr := value }
      (pure true))
  | 0x0000200A =>
    (do
      writeReg vmcs { (← readReg vmcs) with entry_msr_load_addr := value }
      (pure true))
  | 0x0000200C =>
    (do
      writeReg vmcs { (← readReg vmcs) with executive_vmcs_pointer := value }
      (pure true))
  | 0x00002010 =>
    (do
      writeReg vmcs { (← readReg vmcs) with tsc_offset := value }
      (pure true))
  | 0x00002400 => (pure false)
  | 0x00002012 =>
    (do
      writeReg vmcs { (← readReg vmcs) with virtual_apic_page_addr := value }
      (pure true))
  | 0x0000201A =>
    (do
      writeReg vmcs { (← readReg vmcs) with ept_pointer := value }
      (pure true))
  | 0x00002018 =>
    (do
      writeReg vmcs { (← readReg vmcs) with vm_function_controls := value }
      (pure true))
  | 0x00002024 =>
    (do
      writeReg vmcs { (← readReg vmcs) with eptp_list_address := value }
      (pure true))
  | 0x0000202C =>
    (do
      writeReg vmcs { (← readReg vmcs) with xss_exiting_bitmap := value }
      (pure true))
  | 0x00002800 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_vmcs_link_pointer := value }
      (pure true))
  | 0x00002802 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_debugctl := value }
      (pure true))
  | 0x00002804 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_pat := value }
      (pure true))
  | 0x00002806 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_efer := value }
      (pure true))
  | 0x00002808 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_perf_global_ctrl := value }
      (pure true))
  | 0x0000280A =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (vectorUpdate
            (← readReg vmcs).guest_pdpte 0 value)) }
      (pure true))
  | 0x0000280C =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (vectorUpdate
            (← readReg vmcs).guest_pdpte 1 value)) }
      (pure true))
  | 0x0000280E =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (vectorUpdate
            (← readReg vmcs).guest_pdpte 2 value)) }
      (pure true))
  | 0x00002810 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (vectorUpdate
            (← readReg vmcs).guest_pdpte 3 value)) }
      (pure true))
  | 0x00002C00 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_pat := value }
      (pure true))
  | 0x00002C02 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_efer := value }
      (pure true))
  | 0x00002C04 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_perf_global_ctrl := value }
      (pure true))
  | 0x00004000 =>
    (do
      writeReg vmcs { (← readReg vmcs) with pin_based_controls := (Sail.BitVec.extractLsb value 31
          0) }
      (pure true))
  | 0x00004002 =>
    (do
      writeReg vmcs { (← readReg vmcs) with primary_proc_controls := (Sail.BitVec.extractLsb value
          31 0) }
      (pure true))
  | 0x00004004 =>
    (do
      writeReg vmcs { (← readReg vmcs) with exception_bitmap := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004006 =>
    (do
      writeReg vmcs { (← readReg vmcs) with page_fault_error_mask := (Sail.BitVec.extractLsb value
          31 0) }
      (pure true))
  | 0x00004008 =>
    (do
      writeReg vmcs { (← readReg vmcs) with page_fault_error_match := (Sail.BitVec.extractLsb
          value 31 0) }
      (pure true))
  | 0x0000400A =>
    (do
      writeReg vmcs { (← readReg vmcs) with cr3_target_count := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000400C =>
    (do
      writeReg vmcs { (← readReg vmcs) with exit_controls := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000400E =>
    (do
      writeReg vmcs { (← readReg vmcs) with exit_msr_store_count := (Sail.BitVec.extractLsb value
          31 0) }
      (pure true))
  | 0x00004010 =>
    (do
      writeReg vmcs { (← readReg vmcs) with exit_msr_load_count := (Sail.BitVec.extractLsb value
          31 0) }
      (pure true))
  | 0x00004012 =>
    (do
      writeReg vmcs { (← readReg vmcs) with entry_controls := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004014 =>
    (do
      writeReg vmcs { (← readReg vmcs) with entry_msr_load_count := (Sail.BitVec.extractLsb value
          31 0) }
      (pure true))
  | 0x00004016 =>
    (do
      writeReg vmcs { (← readReg vmcs) with entry_interruption_info := (Sail.BitVec.extractLsb
          value 31 0) }
      (pure true))
  | 0x00004018 =>
    (do
      writeReg vmcs { (← readReg vmcs) with entry_exception_errcode := (Sail.BitVec.extractLsb
          value 31 0) }
      (pure true))
  | 0x0000401A =>
    (do
      writeReg vmcs { (← readReg vmcs) with entry_instr_length := (Sail.BitVec.extractLsb value 31
          0) }
      (pure true))
  | 0x0000401C =>
    (do
      writeReg vmcs { (← readReg vmcs) with tpr_threshold := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000401E =>
    (do
      writeReg vmcs { (← readReg vmcs) with secondary_proc_controls := (Sail.BitVec.extractLsb
          value 31 0) }
      (pure true))
  | 0x00004400 => (pure false)
  | 0x00004402 => (pure false)
  | 0x00004404 => (pure false)
  | 0x00004406 => (pure false)
  | 0x00004408 => (pure false)
  | 0x0000440A => (pure false)
  | 0x0000440C => (pure false)
  | 0x0000440E => (pure false)
  | 0x00004800 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_es_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004802 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_cs_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004804 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ss_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004806 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ds_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004808 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_fs_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000480A =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_gs_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000480C =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ldtr_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000480E =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_tr_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004810 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_gdtr_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004812 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_idtr_limit := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004814 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_es_access := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004816 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_cs_access := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004818 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ss_access := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000481A =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ds_access := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000481C =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_fs_access := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000481E =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_gs_access := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004820 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ldtr_access := (Sail.BitVec.extractLsb value 31
          0) }
      (pure true))
  | 0x00004822 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_tr_access := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00004824 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_interruptibility := (Sail.BitVec.extractLsb
          value 31 0) }
      (pure true))
  | 0x00004826 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_activity_state := (Sail.BitVec.extractLsb value
          31 0) }
      (pure true))
  | 0x00004828 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_smbase := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x0000482A =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_sysenter_cs := (Sail.BitVec.extractLsb value 31
          0) }
      (pure true))
  | 0x00004C00 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_sysenter_cs := (Sail.BitVec.extractLsb value 31 0) }
      (pure true))
  | 0x00006000 =>
    (do
      writeReg vmcs { (← readReg vmcs) with cr0_guest_host_mask := value }
      (pure true))
  | 0x00006002 =>
    (do
      writeReg vmcs { (← readReg vmcs) with cr4_guest_host_mask := value }
      (pure true))
  | 0x00006004 =>
    (do
      writeReg vmcs { (← readReg vmcs) with cr0_read_shadow := value }
      (pure true))
  | 0x00006006 =>
    (do
      writeReg vmcs { (← readReg vmcs) with cr4_read_shadow := value }
      (pure true))
  | 0x00006008 =>
    (do
      writeReg vmcs { (← readReg vmcs) with cr3_target_0 := value }
      (pure true))
  | 0x0000600A =>
    (do
      writeReg vmcs { (← readReg vmcs) with cr3_target_1 := value }
      (pure true))
  | 0x0000600C =>
    (do
      writeReg vmcs { (← readReg vmcs) with cr3_target_2 := value }
      (pure true))
  | 0x0000600E =>
    (do
      writeReg vmcs { (← readReg vmcs) with cr3_target_3 := value }
      (pure true))
  | 0x00006400 => (pure false)
  | 0x00006402 => (pure false)
  | 0x00006404 => (pure false)
  | 0x00006406 => (pure false)
  | 0x00006408 => (pure false)
  | 0x0000640A => (pure false)
  | 0x00006800 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_cr0 := value }
      (pure true))
  | 0x00006802 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_cr3 := value }
      (pure true))
  | 0x00006804 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_cr4 := value }
      (pure true))
  | 0x00006806 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_es_base := value }
      (pure true))
  | 0x00006808 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_cs_base := value }
      (pure true))
  | 0x0000680A =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ss_base := value }
      (pure true))
  | 0x0000680C =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ds_base := value }
      (pure true))
  | 0x0000680E =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_fs_base := value }
      (pure true))
  | 0x00006810 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_gs_base := value }
      (pure true))
  | 0x00006812 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_ldtr_base := value }
      (pure true))
  | 0x00006814 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_tr_base := value }
      (pure true))
  | 0x00006816 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_gdtr_base := value }
      (pure true))
  | 0x00006818 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_idtr_base := value }
      (pure true))
  | 0x0000681A =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_dr7 := value }
      (pure true))
  | 0x0000681C =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_rsp := value }
      (pure true))
  | 0x0000681E =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_rip := value }
      (pure true))
  | 0x00006820 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_rflags := value }
      (pure true))
  | 0x00006822 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_pending_dbg_exc := value }
      (pure true))
  | 0x00006824 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_sysenter_esp := value }
      (pure true))
  | 0x00006826 =>
    (do
      writeReg vmcs { (← readReg vmcs) with guest_sysenter_eip := value }
      (pure true))
  | 0x00006C00 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_cr0 := value }
      (pure true))
  | 0x00006C02 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_cr3 := value }
      (pure true))
  | 0x00006C04 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_cr4 := value }
      (pure true))
  | 0x00006C06 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_fs_base := value }
      (pure true))
  | 0x00006C08 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_gs_base := value }
      (pure true))
  | 0x00006C0A =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_tr_base := value }
      (pure true))
  | 0x00006C0C =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_gdtr_base := value }
      (pure true))
  | 0x00006C0E =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_idtr_base := value }
      (pure true))
  | 0x00006C10 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_sysenter_esp := value }
      (pure true))
  | 0x00006C12 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_sysenter_eip := value }
      (pure true))
  | 0x00006C14 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_rsp := value }
      (pure true))
  | 0x00006C16 =>
    (do
      writeReg vmcs { (← readReg vmcs) with host_rip := value }
      (pure true))
  | _ => (pure false)

def vmcs_key_byte (pa : (BitVec 64)) (addr : (BitVec 64)) : SailM (BitVec 8) := do
  let off := (BitVec.toNatInt (addr - pa))
  assert ((0 ≤b off) && (off <b 792)) "VMCS image offset"
  (pure (GetElem?.getElem! (← readReg vmcs_format_key) off))

/-- Type quantifiers: n : Nat, List.elem n [16, 32, 64] -/
def vmcs_key (n : Nat) (pa : (BitVec 64)) (addr : (BitVec 64)) : SailM (BitVec n) := do
  let k : (BitVec n) := (zeros (n := n))
  let loop_i_lower := 0
  let loop_i_upper := ((Int.tdiv n 8) -i 1)
  let mut loop_vars := k
  for i in [loop_i_lower:loop_i_upper:1]i do
    let k := loop_vars
    loop_vars ← do
      (pure (k ||| ((Sail.BitVec.zeroExtend (← (vmcs_key_byte pa (BitVec.addInt addr i))) n) <<< (8 *i i))))
  (pure loop_vars)

/-- Type quantifiers: n : Nat, List.elem n [16, 32, 64] -/
def vmcs_put (n : Nat) (pa : (BitVec 64)) (addr : (BitVec 64)) (v : (BitVec n)) : SailM Unit := do
  (phys_write (n := n) addr (v ^^^ (← (vmcs_key n pa addr))))

/-- Type quantifiers: n : Nat, List.elem n [16, 32, 64] -/
def vmcs_get (n : Nat) (pa : (BitVec 64)) (addr : (BitVec 64)) : SailM (BitVec n) := do
  (pure ((← (phys_read (n := n) addr)) ^^^ (← (vmcs_key n pa addr))))

def vmcs_serialize (pa : (BitVec 64)) (d : VMCS_data) : SailM Unit := do
  let base : qword := (BitVec.addInt pa 8)
  (vmcs_put 32 pa (BitVec.addInt base 0) d.pin_based_controls)
  (vmcs_put 32 pa (BitVec.addInt base 4) d.primary_proc_controls)
  (vmcs_put 32 pa (BitVec.addInt base 8) d.secondary_proc_controls)
  (vmcs_put 32 pa (BitVec.addInt base 12) d.exception_bitmap)
  (vmcs_put 64 pa (BitVec.addInt base 16) d.io_bitmap_a)
  (vmcs_put 64 pa (BitVec.addInt base 24) d.io_bitmap_b)
  (vmcs_put 64 pa (BitVec.addInt base 32) d.msr_bitmap)
  (vmcs_put 64 pa (BitVec.addInt base 40) d.tsc_offset)
  (vmcs_put 64 pa (BitVec.addInt base 48) d.cr0_guest_host_mask)
  (vmcs_put 64 pa (BitVec.addInt base 56) d.cr0_read_shadow)
  (vmcs_put 64 pa (BitVec.addInt base 64) d.cr4_guest_host_mask)
  (vmcs_put 64 pa (BitVec.addInt base 72) d.cr4_read_shadow)
  (vmcs_put 32 pa (BitVec.addInt base 80) d.cr3_target_count)
  (vmcs_put 64 pa (BitVec.addInt base 84) d.cr3_target_0)
  (vmcs_put 64 pa (BitVec.addInt base 92) d.cr3_target_1)
  (vmcs_put 64 pa (BitVec.addInt base 100) d.cr3_target_2)
  (vmcs_put 64 pa (BitVec.addInt base 108) d.cr3_target_3)
  (vmcs_put 16 pa (BitVec.addInt base 116) d.vpid)
  let exit_base : qword := (BitVec.addInt base 126)
  (vmcs_put 32 pa (BitVec.addInt exit_base 0) d.exit_controls)
  (vmcs_put 32 pa (BitVec.addInt exit_base 4) d.exit_msr_store_count)
  (vmcs_put 64 pa (BitVec.addInt exit_base 8) d.exit_msr_store_addr)
  (vmcs_put 32 pa (BitVec.addInt exit_base 16) d.exit_msr_load_count)
  (vmcs_put 64 pa (BitVec.addInt exit_base 20) d.exit_msr_load_addr)
  let entry_base : qword := (BitVec.addInt base 154)
  (vmcs_put 32 pa (BitVec.addInt entry_base 0) d.entry_controls)
  (vmcs_put 32 pa (BitVec.addInt entry_base 4) d.entry_msr_load_count)
  (vmcs_put 64 pa (BitVec.addInt entry_base 8) d.entry_msr_load_addr)
  (vmcs_put 32 pa (BitVec.addInt entry_base 16) d.entry_interruption_info)
  (vmcs_put 32 pa (BitVec.addInt entry_base 20) d.entry_exception_errcode)
  (vmcs_put 32 pa (BitVec.addInt entry_base 24) d.entry_instr_length)
  let guest_base : qword := (BitVec.addInt base 186)
  (vmcs_put 64 pa (BitVec.addInt guest_base 0) d.guest_cr0)
  (vmcs_put 64 pa (BitVec.addInt guest_base 8) d.guest_cr3)
  (vmcs_put 64 pa (BitVec.addInt guest_base 16) d.guest_cr4)
  (vmcs_put 64 pa (BitVec.addInt guest_base 24) d.guest_dr7)
  (vmcs_put 64 pa (BitVec.addInt guest_base 32) d.guest_rsp)
  (vmcs_put 64 pa (BitVec.addInt guest_base 40) d.guest_rip)
  (vmcs_put 64 pa (BitVec.addInt guest_base 48) d.guest_rflags)
  (vmcs_put 16 pa (BitVec.addInt guest_base 56) d.guest_es_selector)
  (vmcs_put 16 pa (BitVec.addInt guest_base 58) d.guest_cs_selector)
  (vmcs_put 16 pa (BitVec.addInt guest_base 60) d.guest_ss_selector)
  (vmcs_put 16 pa (BitVec.addInt guest_base 62) d.guest_ds_selector)
  (vmcs_put 16 pa (BitVec.addInt guest_base 64) d.guest_fs_selector)
  (vmcs_put 16 pa (BitVec.addInt guest_base 66) d.guest_gs_selector)
  (vmcs_put 16 pa (BitVec.addInt guest_base 68) d.guest_ldtr_selector)
  (vmcs_put 16 pa (BitVec.addInt guest_base 70) d.guest_tr_selector)
  (vmcs_put 64 pa (BitVec.addInt guest_base 72) d.guest_es_base)
  (vmcs_put 64 pa (BitVec.addInt guest_base 80) d.guest_cs_base)
  (vmcs_put 64 pa (BitVec.addInt guest_base 88) d.guest_ss_base)
  (vmcs_put 64 pa (BitVec.addInt guest_base 96) d.guest_ds_base)
  (vmcs_put 64 pa (BitVec.addInt guest_base 104) d.guest_fs_base)
  (vmcs_put 64 pa (BitVec.addInt guest_base 112) d.guest_gs_base)
  (vmcs_put 64 pa (BitVec.addInt guest_base 120) d.guest_ldtr_base)
  (vmcs_put 64 pa (BitVec.addInt guest_base 128) d.guest_tr_base)
  (vmcs_put 32 pa (BitVec.addInt guest_base 136) d.guest_es_limit)
  (vmcs_put 32 pa (BitVec.addInt guest_base 140) d.guest_cs_limit)
  (vmcs_put 32 pa (BitVec.addInt guest_base 144) d.guest_ss_limit)
  (vmcs_put 32 pa (BitVec.addInt guest_base 148) d.guest_ds_limit)
  (vmcs_put 32 pa (BitVec.addInt guest_base 152) d.guest_fs_limit)
  (vmcs_put 32 pa (BitVec.addInt guest_base 156) d.guest_gs_limit)
  (vmcs_put 32 pa (BitVec.addInt guest_base 160) d.guest_ldtr_limit)
  (vmcs_put 32 pa (BitVec.addInt guest_base 164) d.guest_tr_limit)
  (vmcs_put 32 pa (BitVec.addInt guest_base 168) d.guest_es_access)
  (vmcs_put 32 pa (BitVec.addInt guest_base 172) d.guest_cs_access)
  (vmcs_put 32 pa (BitVec.addInt guest_base 176) d.guest_ss_access)
  (vmcs_put 32 pa (BitVec.addInt guest_base 180) d.guest_ds_access)
  (vmcs_put 32 pa (BitVec.addInt guest_base 184) d.guest_fs_access)
  (vmcs_put 32 pa (BitVec.addInt guest_base 188) d.guest_gs_access)
  (vmcs_put 32 pa (BitVec.addInt guest_base 192) d.guest_ldtr_access)
  (vmcs_put 32 pa (BitVec.addInt guest_base 196) d.guest_tr_access)
  (vmcs_put 64 pa (BitVec.addInt guest_base 200) d.guest_gdtr_base)
  (vmcs_put 32 pa (BitVec.addInt guest_base 208) d.guest_gdtr_limit)
  (vmcs_put 64 pa (BitVec.addInt guest_base 212) d.guest_idtr_base)
  (vmcs_put 32 pa (BitVec.addInt guest_base 220) d.guest_idtr_limit)
  (vmcs_put 64 pa (BitVec.addInt guest_base 224) d.guest_efer)
  (vmcs_put 64 pa (BitVec.addInt guest_base 232) d.guest_debugctl)
  (vmcs_put 32 pa (BitVec.addInt guest_base 240) d.guest_sysenter_cs)
  (vmcs_put 64 pa (BitVec.addInt guest_base 244) d.guest_sysenter_esp)
  (vmcs_put 64 pa (BitVec.addInt guest_base 252) d.guest_sysenter_eip)
  (vmcs_put 32 pa (BitVec.addInt guest_base 260) d.guest_activity_state)
  (vmcs_put 32 pa (BitVec.addInt guest_base 264) d.guest_interruptibility)
  (vmcs_put 64 pa (BitVec.addInt guest_base 268) d.guest_pending_dbg_exc)
  (vmcs_put 64 pa (BitVec.addInt guest_base 276) d.guest_vmcs_link_pointer)
  (vmcs_put 32 pa (BitVec.addInt guest_base 284) d.guest_smbase)
  let host_base : qword := (BitVec.addInt base 474)
  (vmcs_put 64 pa (BitVec.addInt host_base 0) d.host_cr0)
  (vmcs_put 64 pa (BitVec.addInt host_base 8) d.host_cr3)
  (vmcs_put 64 pa (BitVec.addInt host_base 16) d.host_cr4)
  (vmcs_put 64 pa (BitVec.addInt host_base 24) d.host_rsp)
  (vmcs_put 64 pa (BitVec.addInt host_base 32) d.host_rip)
  (vmcs_put 16 pa (BitVec.addInt host_base 40) d.host_es_selector)
  (vmcs_put 16 pa (BitVec.addInt host_base 42) d.host_cs_selector)
  (vmcs_put 16 pa (BitVec.addInt host_base 44) d.host_ss_selector)
  (vmcs_put 16 pa (BitVec.addInt host_base 46) d.host_ds_selector)
  (vmcs_put 16 pa (BitVec.addInt host_base 48) d.host_fs_selector)
  (vmcs_put 16 pa (BitVec.addInt host_base 50) d.host_gs_selector)
  (vmcs_put 16 pa (BitVec.addInt host_base 52) d.host_tr_selector)
  (vmcs_put 64 pa (BitVec.addInt host_base 54) d.host_fs_base)
  (vmcs_put 64 pa (BitVec.addInt host_base 62) d.host_gs_base)
  (vmcs_put 64 pa (BitVec.addInt host_base 70) d.host_tr_base)
  (vmcs_put 64 pa (BitVec.addInt host_base 78) d.host_gdtr_base)
  (vmcs_put 64 pa (BitVec.addInt host_base 86) d.host_idtr_base)
  (vmcs_put 64 pa (BitVec.addInt host_base 94) d.host_efer)
  (vmcs_put 32 pa (BitVec.addInt host_base 102) d.host_sysenter_cs)
  (vmcs_put 64 pa (BitVec.addInt host_base 106) d.host_sysenter_esp)
  (vmcs_put 64 pa (BitVec.addInt host_base 114) d.host_sysenter_eip)
  let exit_info_base : qword := (BitVec.addInt base 596)
  (vmcs_put 32 pa (BitVec.addInt exit_info_base 0) d.exit_reason)
  (vmcs_put 64 pa (BitVec.addInt exit_info_base 4) d.exit_qualification)
  (vmcs_put 32 pa (BitVec.addInt exit_info_base 12) d.exit_interruption_info)
  (vmcs_put 32 pa (BitVec.addInt exit_info_base 16) d.exit_interruption_errcode)
  (vmcs_put 32 pa (BitVec.addInt exit_info_base 20) d.idt_vectoring_info)
  (vmcs_put 32 pa (BitVec.addInt exit_info_base 24) d.idt_vectoring_errcode)
  (vmcs_put 32 pa (BitVec.addInt exit_info_base 28) d.exit_instr_length)
  (vmcs_put 32 pa (BitVec.addInt exit_info_base 32) d.exit_instr_info)
  (vmcs_put 64 pa (BitVec.addInt exit_info_base 36) d.guest_linear_address)
  (vmcs_put 64 pa (BitVec.addInt exit_info_base 44) d.guest_physical_address)
  (vmcs_put 32 pa (BitVec.addInt exit_info_base 52) d.vm_instruction_error)
  (vmcs_put 32 pa (BitVec.addInt base 656) d.launch_state)
  (vmcs_put 64 pa (BitVec.addInt base 660) d.virtual_apic_page_addr)
  (vmcs_put 32 pa (BitVec.addInt base 668) d.page_fault_error_mask)
  (vmcs_put 32 pa (BitVec.addInt base 672) d.page_fault_error_match)
  (vmcs_put 32 pa (BitVec.addInt base 676) d.tpr_threshold)
  (vmcs_put 64 pa (BitVec.addInt base 680) d.guest_pat)
  (vmcs_put 64 pa (BitVec.addInt base 688) d.host_pat)
  (vmcs_put 64 pa (BitVec.addInt base 696) d.ept_pointer)
  (vmcs_put 64 pa (BitVec.addInt base 704) d.vm_function_controls)
  (vmcs_put 64 pa (BitVec.addInt base 712) d.eptp_list_address)
  (vmcs_put 64 pa (BitVec.addInt base 720) (GetElem?.getElem! d.guest_pdpte 0))
  (vmcs_put 64 pa (BitVec.addInt base 728) (GetElem?.getElem! d.guest_pdpte 1))
  (vmcs_put 64 pa (BitVec.addInt base 736) (GetElem?.getElem! d.guest_pdpte 2))
  (vmcs_put 64 pa (BitVec.addInt base 744) (GetElem?.getElem! d.guest_pdpte 3))
  (vmcs_put 64 pa (BitVec.addInt base 752) d.executive_vmcs_pointer)
  (vmcs_put 64 pa (BitVec.addInt base 760) d.xss_exiting_bitmap)
  (vmcs_put 64 pa (BitVec.addInt base 768) d.guest_perf_global_ctrl)
  (vmcs_put 64 pa (BitVec.addInt base 776) d.host_perf_global_ctrl)

def vmcs_deserialize (pa : (BitVec 64)) : SailM Unit := do
  let base : qword := (BitVec.addInt pa 8)
  writeReg vmcs { (← readReg vmcs) with pin_based_controls := ← (vmcs_get 32 pa
      (BitVec.addInt base 0)) }
  writeReg vmcs { (← readReg vmcs) with primary_proc_controls := ← (vmcs_get 32 pa
      (BitVec.addInt base 4)) }
  writeReg vmcs { (← readReg vmcs) with secondary_proc_controls := ← (vmcs_get 32 pa
      (BitVec.addInt base 8)) }
  writeReg vmcs { (← readReg vmcs) with exception_bitmap := ← (vmcs_get 32 pa
      (BitVec.addInt base 12)) }
  writeReg vmcs { (← readReg vmcs) with io_bitmap_a := ← (vmcs_get 64 pa (BitVec.addInt base 16)) }
  writeReg vmcs { (← readReg vmcs) with io_bitmap_b := ← (vmcs_get 64 pa (BitVec.addInt base 24)) }
  writeReg vmcs { (← readReg vmcs) with msr_bitmap := ← (vmcs_get 64 pa (BitVec.addInt base 32)) }
  writeReg vmcs { (← readReg vmcs) with tsc_offset := ← (vmcs_get 64 pa (BitVec.addInt base 40)) }
  writeReg vmcs { (← readReg vmcs) with cr0_guest_host_mask := ← (vmcs_get 64 pa
      (BitVec.addInt base 48)) }
  writeReg vmcs { (← readReg vmcs) with cr0_read_shadow := ← (vmcs_get 64 pa
      (BitVec.addInt base 56)) }
  writeReg vmcs { (← readReg vmcs) with cr4_guest_host_mask := ← (vmcs_get 64 pa
      (BitVec.addInt base 64)) }
  writeReg vmcs { (← readReg vmcs) with cr4_read_shadow := ← (vmcs_get 64 pa
      (BitVec.addInt base 72)) }
  writeReg vmcs { (← readReg vmcs) with cr3_target_count := ← (vmcs_get 32 pa
      (BitVec.addInt base 80)) }
  writeReg vmcs { (← readReg vmcs) with cr3_target_0 := ← (vmcs_get 64 pa
      (BitVec.addInt base 84)) }
  writeReg vmcs { (← readReg vmcs) with cr3_target_1 := ← (vmcs_get 64 pa
      (BitVec.addInt base 92)) }
  writeReg vmcs { (← readReg vmcs) with cr3_target_2 := ← (vmcs_get 64 pa
      (BitVec.addInt base 100)) }
  writeReg vmcs { (← readReg vmcs) with cr3_target_3 := ← (vmcs_get 64 pa
      (BitVec.addInt base 108)) }
  writeReg vmcs { (← readReg vmcs) with vpid := ← (vmcs_get 16 pa (BitVec.addInt base 116)) }
  let exit_base : qword := (BitVec.addInt base 126)
  writeReg vmcs { (← readReg vmcs) with exit_controls := ← (vmcs_get 32 pa
      (BitVec.addInt exit_base 0)) }
  writeReg vmcs { (← readReg vmcs) with exit_msr_store_count := ← (vmcs_get 32 pa
      (BitVec.addInt exit_base 4)) }
  writeReg vmcs { (← readReg vmcs) with exit_msr_store_addr := ← (vmcs_get 64 pa
      (BitVec.addInt exit_base 8)) }
  writeReg vmcs { (← readReg vmcs) with exit_msr_load_count := ← (vmcs_get 32 pa
      (BitVec.addInt exit_base 16)) }
  writeReg vmcs { (← readReg vmcs) with exit_msr_load_addr := ← (vmcs_get 64 pa
      (BitVec.addInt exit_base 20)) }
  let entry_base : qword := (BitVec.addInt base 154)
  writeReg vmcs { (← readReg vmcs) with entry_controls := ← (vmcs_get 32 pa
      (BitVec.addInt entry_base 0)) }
  writeReg vmcs { (← readReg vmcs) with entry_msr_load_count := ← (vmcs_get 32 pa
      (BitVec.addInt entry_base 4)) }
  writeReg vmcs { (← readReg vmcs) with entry_msr_load_addr := ← (vmcs_get 64 pa
      (BitVec.addInt entry_base 8)) }
  writeReg vmcs { (← readReg vmcs) with entry_interruption_info := ← (vmcs_get 32 pa
      (BitVec.addInt entry_base 16)) }
  writeReg vmcs { (← readReg vmcs) with entry_exception_errcode := ← (vmcs_get 32 pa
      (BitVec.addInt entry_base 20)) }
  writeReg vmcs { (← readReg vmcs) with entry_instr_length := ← (vmcs_get 32 pa
      (BitVec.addInt entry_base 24)) }
  let guest_base : qword := (BitVec.addInt base 186)
  writeReg vmcs { (← readReg vmcs) with guest_cr0 := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 0)) }
  writeReg vmcs { (← readReg vmcs) with guest_cr3 := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 8)) }
  writeReg vmcs { (← readReg vmcs) with guest_cr4 := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 16)) }
  writeReg vmcs { (← readReg vmcs) with guest_dr7 := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 24)) }
  writeReg vmcs { (← readReg vmcs) with guest_rsp := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 32)) }
  writeReg vmcs { (← readReg vmcs) with guest_rip := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 40)) }
  writeReg vmcs { (← readReg vmcs) with guest_rflags := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 48)) }
  writeReg vmcs { (← readReg vmcs) with guest_es_selector := ← (vmcs_get 16 pa
      (BitVec.addInt guest_base 56)) }
  writeReg vmcs { (← readReg vmcs) with guest_cs_selector := ← (vmcs_get 16 pa
      (BitVec.addInt guest_base 58)) }
  writeReg vmcs { (← readReg vmcs) with guest_ss_selector := ← (vmcs_get 16 pa
      (BitVec.addInt guest_base 60)) }
  writeReg vmcs { (← readReg vmcs) with guest_ds_selector := ← (vmcs_get 16 pa
      (BitVec.addInt guest_base 62)) }
  writeReg vmcs { (← readReg vmcs) with guest_fs_selector := ← (vmcs_get 16 pa
      (BitVec.addInt guest_base 64)) }
  writeReg vmcs { (← readReg vmcs) with guest_gs_selector := ← (vmcs_get 16 pa
      (BitVec.addInt guest_base 66)) }
  writeReg vmcs { (← readReg vmcs) with guest_ldtr_selector := ← (vmcs_get 16 pa
      (BitVec.addInt guest_base 68)) }
  writeReg vmcs { (← readReg vmcs) with guest_tr_selector := ← (vmcs_get 16 pa
      (BitVec.addInt guest_base 70)) }
  writeReg vmcs { (← readReg vmcs) with guest_es_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 72)) }
  writeReg vmcs { (← readReg vmcs) with guest_cs_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 80)) }
  writeReg vmcs { (← readReg vmcs) with guest_ss_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 88)) }
  writeReg vmcs { (← readReg vmcs) with guest_ds_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 96)) }
  writeReg vmcs { (← readReg vmcs) with guest_fs_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 104)) }
  writeReg vmcs { (← readReg vmcs) with guest_gs_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 112)) }
  writeReg vmcs { (← readReg vmcs) with guest_ldtr_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 120)) }
  writeReg vmcs { (← readReg vmcs) with guest_tr_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 128)) }
  writeReg vmcs { (← readReg vmcs) with guest_es_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 136)) }
  writeReg vmcs { (← readReg vmcs) with guest_cs_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 140)) }
  writeReg vmcs { (← readReg vmcs) with guest_ss_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 144)) }
  writeReg vmcs { (← readReg vmcs) with guest_ds_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 148)) }
  writeReg vmcs { (← readReg vmcs) with guest_fs_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 152)) }
  writeReg vmcs { (← readReg vmcs) with guest_gs_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 156)) }
  writeReg vmcs { (← readReg vmcs) with guest_ldtr_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 160)) }
  writeReg vmcs { (← readReg vmcs) with guest_tr_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 164)) }
  writeReg vmcs { (← readReg vmcs) with guest_es_access := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 168)) }
  writeReg vmcs { (← readReg vmcs) with guest_cs_access := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 172)) }
  writeReg vmcs { (← readReg vmcs) with guest_ss_access := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 176)) }
  writeReg vmcs { (← readReg vmcs) with guest_ds_access := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 180)) }
  writeReg vmcs { (← readReg vmcs) with guest_fs_access := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 184)) }
  writeReg vmcs { (← readReg vmcs) with guest_gs_access := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 188)) }
  writeReg vmcs { (← readReg vmcs) with guest_ldtr_access := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 192)) }
  writeReg vmcs { (← readReg vmcs) with guest_tr_access := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 196)) }
  writeReg vmcs { (← readReg vmcs) with guest_gdtr_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 200)) }
  writeReg vmcs { (← readReg vmcs) with guest_gdtr_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 208)) }
  writeReg vmcs { (← readReg vmcs) with guest_idtr_base := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 212)) }
  writeReg vmcs { (← readReg vmcs) with guest_idtr_limit := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 220)) }
  writeReg vmcs { (← readReg vmcs) with guest_efer := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 224)) }
  writeReg vmcs { (← readReg vmcs) with guest_debugctl := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 232)) }
  writeReg vmcs { (← readReg vmcs) with guest_sysenter_cs := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 240)) }
  writeReg vmcs { (← readReg vmcs) with guest_sysenter_esp := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 244)) }
  writeReg vmcs { (← readReg vmcs) with guest_sysenter_eip := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 252)) }
  writeReg vmcs { (← readReg vmcs) with guest_activity_state := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 260)) }
  writeReg vmcs { (← readReg vmcs) with guest_interruptibility := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 264)) }
  writeReg vmcs { (← readReg vmcs) with guest_pending_dbg_exc := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 268)) }
  writeReg vmcs { (← readReg vmcs) with guest_vmcs_link_pointer := ← (vmcs_get 64 pa
      (BitVec.addInt guest_base 276)) }
  writeReg vmcs { (← readReg vmcs) with guest_smbase := ← (vmcs_get 32 pa
      (BitVec.addInt guest_base 284)) }
  let host_base : qword := (BitVec.addInt base 474)
  writeReg vmcs { (← readReg vmcs) with host_cr0 := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 0)) }
  writeReg vmcs { (← readReg vmcs) with host_cr3 := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 8)) }
  writeReg vmcs { (← readReg vmcs) with host_cr4 := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 16)) }
  writeReg vmcs { (← readReg vmcs) with host_rsp := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 24)) }
  writeReg vmcs { (← readReg vmcs) with host_rip := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 32)) }
  writeReg vmcs { (← readReg vmcs) with host_es_selector := ← (vmcs_get 16 pa
      (BitVec.addInt host_base 40)) }
  writeReg vmcs { (← readReg vmcs) with host_cs_selector := ← (vmcs_get 16 pa
      (BitVec.addInt host_base 42)) }
  writeReg vmcs { (← readReg vmcs) with host_ss_selector := ← (vmcs_get 16 pa
      (BitVec.addInt host_base 44)) }
  writeReg vmcs { (← readReg vmcs) with host_ds_selector := ← (vmcs_get 16 pa
      (BitVec.addInt host_base 46)) }
  writeReg vmcs { (← readReg vmcs) with host_fs_selector := ← (vmcs_get 16 pa
      (BitVec.addInt host_base 48)) }
  writeReg vmcs { (← readReg vmcs) with host_gs_selector := ← (vmcs_get 16 pa
      (BitVec.addInt host_base 50)) }
  writeReg vmcs { (← readReg vmcs) with host_tr_selector := ← (vmcs_get 16 pa
      (BitVec.addInt host_base 52)) }
  writeReg vmcs { (← readReg vmcs) with host_fs_base := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 54)) }
  writeReg vmcs { (← readReg vmcs) with host_gs_base := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 62)) }
  writeReg vmcs { (← readReg vmcs) with host_tr_base := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 70)) }
  writeReg vmcs { (← readReg vmcs) with host_gdtr_base := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 78)) }
  writeReg vmcs { (← readReg vmcs) with host_idtr_base := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 86)) }
  writeReg vmcs { (← readReg vmcs) with host_efer := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 94)) }
  writeReg vmcs { (← readReg vmcs) with host_sysenter_cs := ← (vmcs_get 32 pa
      (BitVec.addInt host_base 102)) }
  writeReg vmcs { (← readReg vmcs) with host_sysenter_esp := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 106)) }
  writeReg vmcs { (← readReg vmcs) with host_sysenter_eip := ← (vmcs_get 64 pa
      (BitVec.addInt host_base 114)) }
  let exit_info_base : qword := (BitVec.addInt base 596)
  writeReg vmcs { (← readReg vmcs) with exit_reason := ← (vmcs_get 32 pa
      (BitVec.addInt exit_info_base 0)) }
  writeReg vmcs { (← readReg vmcs) with exit_qualification := ← (vmcs_get 64 pa
      (BitVec.addInt exit_info_base 4)) }
  writeReg vmcs { (← readReg vmcs) with exit_interruption_info := ← (vmcs_get 32 pa
      (BitVec.addInt exit_info_base 12)) }
  writeReg vmcs { (← readReg vmcs) with exit_interruption_errcode := ← (vmcs_get 32 pa
      (BitVec.addInt exit_info_base 16)) }
  writeReg vmcs { (← readReg vmcs) with idt_vectoring_info := ← (vmcs_get 32 pa
      (BitVec.addInt exit_info_base 20)) }
  writeReg vmcs { (← readReg vmcs) with idt_vectoring_errcode := ← (vmcs_get 32 pa
      (BitVec.addInt exit_info_base 24)) }
  writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (vmcs_get 32 pa
      (BitVec.addInt exit_info_base 28)) }
  writeReg vmcs { (← readReg vmcs) with exit_instr_info := ← (vmcs_get 32 pa
      (BitVec.addInt exit_info_base 32)) }
  writeReg vmcs { (← readReg vmcs) with guest_linear_address := ← (vmcs_get 64 pa
      (BitVec.addInt exit_info_base 36)) }
  writeReg vmcs { (← readReg vmcs) with guest_physical_address := ← (vmcs_get 64 pa
      (BitVec.addInt exit_info_base 44)) }
  writeReg vmcs { (← readReg vmcs) with vm_instruction_error := ← (vmcs_get 32 pa
      (BitVec.addInt exit_info_base 52)) }
  writeReg vmcs { (← readReg vmcs) with launch_state := ← (vmcs_get 32 pa
      (BitVec.addInt base 656)) }
  writeReg vmcs { (← readReg vmcs) with virtual_apic_page_addr := ← (vmcs_get 64 pa
      (BitVec.addInt base 660)) }
  writeReg vmcs { (← readReg vmcs) with page_fault_error_mask := ← (vmcs_get 32 pa
      (BitVec.addInt base 668)) }
  writeReg vmcs { (← readReg vmcs) with page_fault_error_match := ← (vmcs_get 32 pa
      (BitVec.addInt base 672)) }
  writeReg vmcs { (← readReg vmcs) with tpr_threshold := ← (vmcs_get 32 pa
      (BitVec.addInt base 676)) }
  writeReg vmcs { (← readReg vmcs) with guest_pat := ← (vmcs_get 64 pa (BitVec.addInt base 680)) }
  writeReg vmcs { (← readReg vmcs) with host_pat := ← (vmcs_get 64 pa (BitVec.addInt base 688)) }
  writeReg vmcs { (← readReg vmcs) with ept_pointer := ← (vmcs_get 64 pa
      (BitVec.addInt base 696)) }
  writeReg vmcs { (← readReg vmcs) with vm_function_controls := ← (vmcs_get 64 pa
      (BitVec.addInt base 704)) }
  writeReg vmcs { (← readReg vmcs) with eptp_list_address := ← (vmcs_get 64 pa
      (BitVec.addInt base 712)) }
  writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (vectorUpdate
        (← readReg vmcs).guest_pdpte 0 (← (vmcs_get 64 pa (BitVec.addInt base 720))))) }
  writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (vectorUpdate
        (← readReg vmcs).guest_pdpte 1 (← (vmcs_get 64 pa (BitVec.addInt base 728))))) }
  writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (vectorUpdate
        (← readReg vmcs).guest_pdpte 2 (← (vmcs_get 64 pa (BitVec.addInt base 736))))) }
  writeReg vmcs { (← readReg vmcs) with guest_pdpte := ← (pure (vectorUpdate
        (← readReg vmcs).guest_pdpte 3 (← (vmcs_get 64 pa (BitVec.addInt base 744))))) }
  writeReg vmcs { (← readReg vmcs) with executive_vmcs_pointer := ← (vmcs_get 64 pa
      (BitVec.addInt base 752)) }
  writeReg vmcs { (← readReg vmcs) with xss_exiting_bitmap := ← (vmcs_get 64 pa
      (BitVec.addInt base 760)) }
  writeReg vmcs { (← readReg vmcs) with guest_perf_global_ctrl := ← (vmcs_get 64 pa
      (BitVec.addInt base 768)) }
  writeReg vmcs { (← readReg vmcs) with host_perf_global_ctrl := ← (vmcs_get 64 pa
      (BitVec.addInt base 776)) }

def vmcs_slot_find (pa : (BitVec 64)) : SailM (Option Nat) := do
  let r : (Option Nat) := none
  let loop_i_lower := 0
  let loop_i_upper := 3
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars ← do
      match (GetElem?.getElem! (← readReg vmcs_slot_pa) i) with
      | .some p =>
        (if ((p == pa) : Bool)
        then (pure (some i))
        else (pure r))
      | none => (pure r)
  (pure loop_vars)

def vmcs_slot_put (pa : (BitVec 64)) (d : VMCS_data) : SailM Unit := do
  let free : (Option Nat) := none
  let free ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 3
    let mut loop_vars := free
    for i in [loop_i_lower:loop_i_upper:1]i do
      let free := loop_vars
      loop_vars ← do
        match (GetElem?.getElem! (← readReg vmcs_slot_pa) i) with
        | .some _ => (pure free)
        | none => (pure (some i))
    (pure loop_vars) ) : SailM (Option Nat) )
  let i ← (( do
    match free with
    | .some i => (pure i)
    | none =>
      (do
        match (GetElem?.getElem! (← readReg vmcs_slot_pa) 0) with
        | .some old => (vmcs_serialize old (GetElem?.getElem! (← readReg vmcs_slot_data) 0))
        | none => (pure ())
        (pure 0)) ) : SailM Nat )
  writeReg vmcs_slot_pa (vectorUpdate (← readReg vmcs_slot_pa) i (some pa))
  writeReg vmcs_slot_data (vectorUpdate (← readReg vmcs_slot_data) i d)

def vmcs_slots_drop (_ : Unit) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper := 3
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do writeReg vmcs_slot_pa (vectorUpdate (← readReg vmcs_slot_pa) i none)
  (pure loop_vars)

