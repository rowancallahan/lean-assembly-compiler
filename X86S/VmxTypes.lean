import X86S.Prelude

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

def VMEXIT_EXCEPTION_NMI : dword := 0x00000000#32

def VMEXIT_EXTERNAL_INT : dword := 0x00000001#32

def VMEXIT_TRIPLE_FAULT : dword := 0x00000002#32

def VMEXIT_INIT_SIGNAL : dword := 0x00000003#32

def VMEXIT_SIPI : dword := 0x00000004#32

def VMEXIT_IO_SMI : dword := 0x00000005#32

def VMEXIT_OTHER_SMI : dword := 0x00000006#32

def VMEXIT_INTERRUPT_WINDOW : dword := 0x00000007#32

def VMEXIT_NMI_WINDOW : dword := 0x00000008#32

def VMEXIT_TASK_SWITCH : dword := 0x00000009#32

def VMEXIT_CPUID : dword := 0x0000000A#32

def VMEXIT_GETSEC : dword := 0x0000000B#32

def VMEXIT_HLT : dword := 0x0000000C#32

def VMEXIT_INVD : dword := 0x0000000D#32

def VMEXIT_INVLPG : dword := 0x0000000E#32

def VMEXIT_RDPMC : dword := 0x0000000F#32

def VMEXIT_RDTSC : dword := 0x00000010#32

def VMEXIT_RSM : dword := 0x00000011#32

def VMEXIT_VMCALL : dword := 0x00000012#32

def VMEXIT_VMCLEAR : dword := 0x00000013#32

def VMEXIT_VMLAUNCH : dword := 0x00000014#32

def VMEXIT_VMPTRLD : dword := 0x00000015#32

def VMEXIT_VMPTRST : dword := 0x00000016#32

def VMEXIT_VMREAD : dword := 0x00000017#32

def VMEXIT_VMRESUME : dword := 0x00000018#32

def VMEXIT_VMWRITE : dword := 0x00000019#32

def VMEXIT_VMXOFF : dword := 0x0000001A#32

def VMEXIT_VMXON : dword := 0x0000001B#32

def VMEXIT_CR_ACCESS : dword := 0x0000001C#32

def VMEXIT_DR_ACCESS : dword := 0x0000001D#32

def VMEXIT_IO_INSTRUCTION : dword := 0x0000001E#32

def VMEXIT_RDMSR : dword := 0x0000001F#32

def VMEXIT_WRMSR : dword := 0x00000020#32

def VMEXIT_ENTRY_FAIL_GUEST : dword := 0x00000021#32

def VMEXIT_ENTRY_FAIL_MSR : dword := 0x00000022#32

def VMEXIT_MWAIT : dword := 0x00000024#32

def VMEXIT_MONITOR_TRAP : dword := 0x00000025#32

def VMEXIT_MONITOR : dword := 0x00000027#32

def VMEXIT_PAUSE : dword := 0x00000028#32

def VMEXIT_ENTRY_FAIL_MC : dword := 0x00000029#32

def VMEXIT_TPR_BELOW : dword := 0x0000002B#32

def VMEXIT_APIC_ACCESS : dword := 0x0000002C#32

def VMEXIT_VIRTUALIZED_EOI : dword := 0x0000002D#32

def VMEXIT_GDTR_IDTR_ACCESS : dword := 0x0000002E#32

def VMEXIT_LDTR_TR_ACCESS : dword := 0x0000002F#32

def VMEXIT_EPT_VIOLATION : dword := 0x00000030#32

def VMEXIT_EPT_MISCONFIG : dword := 0x00000031#32

def VMEXIT_INVEPT : dword := 0x00000032#32

def VMEXIT_RDTSCP : dword := 0x00000033#32

def VMEXIT_PREEMPTION_TIMER : dword := 0x00000034#32

def VMEXIT_INVVPID : dword := 0x00000035#32

def VMEXIT_WBINVD : dword := 0x00000036#32

def VMEXIT_XSETBV : dword := 0x00000037#32

def VMEXIT_APIC_WRITE : dword := 0x00000038#32

def VMEXIT_RDRAND : dword := 0x00000039#32

def VMEXIT_INVPCID : dword := 0x0000003A#32

def VMEXIT_VMFUNC : dword := 0x0000003B#32

def VMEXIT_ENCLS : dword := 0x0000003C#32

def VMEXIT_RDSEED : dword := 0x0000003D#32

def VMEXIT_PML_FULL : dword := 0x0000003E#32

def VMEXIT_XSAVES : dword := 0x0000003F#32

def VMEXIT_XRSTORS : dword := 0x00000040#32

def VMXERR_VMCALL_IN_ROOT : dword := 0x00000001#32

def VMXERR_VMCLEAR_INVALID_ADDR : dword := 0x00000002#32

def VMXERR_VMCLEAR_VMXON_PTR : dword := 0x00000003#32

def VMXERR_VMLAUNCH_NONCLEAR : dword := 0x00000004#32

def VMXERR_VMRESUME_NONLAUNCHED : dword := 0x00000005#32

def VMXERR_VMRESUME_AFTER_VMXOFF : dword := 0x00000006#32

def VMXERR_VMENTRY_INVALID_CTRL : dword := 0x00000007#32

def VMXERR_VMENTRY_INVALID_HOST : dword := 0x00000008#32

def VMXERR_VMPTRLD_INVALID_ADDR : dword := 0x00000009#32

def VMXERR_VMPTRLD_VMXON_PTR : dword := 0x0000000A#32

def VMXERR_VMPTRLD_WRONG_REV : dword := 0x0000000B#32

def VMXERR_VMRW_UNSUPPORTED_FIELD : dword := 0x0000000C#32

def VMXERR_VMWRITE_READONLY : dword := 0x0000000D#32

def VMXERR_VMXON_IN_ROOT : dword := 0x0000000F#32

def VMXERR_VMENTRY_MOV_SS : dword := 0x0000001A#32

def VMXERR_INVALID_INVEPT : dword := 0x0000001C#32

def VMCS_REVISION_ID : dword := 0x00000001#32

def undefined_VMCS_data (_ : Unit) : SailM VMCS_data := do
  (pure { pin_based_controls := ← (undefined_bitvector 32)
          primary_proc_controls := ← (undefined_bitvector 32)
          secondary_proc_controls := ← (undefined_bitvector 32)
          exception_bitmap := ← (undefined_bitvector 32)
          io_bitmap_a := ← (undefined_bitvector 64)
          io_bitmap_b := ← (undefined_bitvector 64)
          msr_bitmap := ← (undefined_bitvector 64)
          tsc_offset := ← (undefined_bitvector 64)
          virtual_apic_page_addr := ← (undefined_bitvector 64)
          page_fault_error_mask := ← (undefined_bitvector 32)
          page_fault_error_match := ← (undefined_bitvector 32)
          tpr_threshold := ← (undefined_bitvector 32)
          ept_pointer := ← (undefined_bitvector 64)
          vm_function_controls := ← (undefined_bitvector 64)
          eptp_list_address := ← (undefined_bitvector 64)
          executive_vmcs_pointer := ← (undefined_bitvector 64)
          xss_exiting_bitmap := ← (undefined_bitvector 64)
          cr0_guest_host_mask := ← (undefined_bitvector 64)
          cr0_read_shadow := ← (undefined_bitvector 64)
          cr4_guest_host_mask := ← (undefined_bitvector 64)
          cr4_read_shadow := ← (undefined_bitvector 64)
          cr3_target_count := ← (undefined_bitvector 32)
          cr3_target_0 := ← (undefined_bitvector 64)
          cr3_target_1 := ← (undefined_bitvector 64)
          cr3_target_2 := ← (undefined_bitvector 64)
          cr3_target_3 := ← (undefined_bitvector 64)
          vpid := ← (undefined_bitvector 16)
          exit_controls := ← (undefined_bitvector 32)
          exit_msr_store_count := ← (undefined_bitvector 32)
          exit_msr_store_addr := ← (undefined_bitvector 64)
          exit_msr_load_count := ← (undefined_bitvector 32)
          exit_msr_load_addr := ← (undefined_bitvector 64)
          entry_controls := ← (undefined_bitvector 32)
          entry_msr_load_count := ← (undefined_bitvector 32)
          entry_msr_load_addr := ← (undefined_bitvector 64)
          entry_interruption_info := ← (undefined_bitvector 32)
          entry_exception_errcode := ← (undefined_bitvector 32)
          entry_instr_length := ← (undefined_bitvector 32)
          guest_cr0 := ← (undefined_bitvector 64)
          guest_cr3 := ← (undefined_bitvector 64)
          guest_cr4 := ← (undefined_bitvector 64)
          guest_dr7 := ← (undefined_bitvector 64)
          guest_rsp := ← (undefined_bitvector 64)
          guest_rip := ← (undefined_bitvector 64)
          guest_rflags := ← (undefined_bitvector 64)
          guest_es_selector := ← (undefined_bitvector 16)
          guest_cs_selector := ← (undefined_bitvector 16)
          guest_ss_selector := ← (undefined_bitvector 16)
          guest_ds_selector := ← (undefined_bitvector 16)
          guest_fs_selector := ← (undefined_bitvector 16)
          guest_gs_selector := ← (undefined_bitvector 16)
          guest_ldtr_selector := ← (undefined_bitvector 16)
          guest_tr_selector := ← (undefined_bitvector 16)
          guest_es_base := ← (undefined_bitvector 64)
          guest_cs_base := ← (undefined_bitvector 64)
          guest_ss_base := ← (undefined_bitvector 64)
          guest_ds_base := ← (undefined_bitvector 64)
          guest_fs_base := ← (undefined_bitvector 64)
          guest_gs_base := ← (undefined_bitvector 64)
          guest_ldtr_base := ← (undefined_bitvector 64)
          guest_tr_base := ← (undefined_bitvector 64)
          guest_es_limit := ← (undefined_bitvector 32)
          guest_cs_limit := ← (undefined_bitvector 32)
          guest_ss_limit := ← (undefined_bitvector 32)
          guest_ds_limit := ← (undefined_bitvector 32)
          guest_fs_limit := ← (undefined_bitvector 32)
          guest_gs_limit := ← (undefined_bitvector 32)
          guest_ldtr_limit := ← (undefined_bitvector 32)
          guest_tr_limit := ← (undefined_bitvector 32)
          guest_es_access := ← (undefined_bitvector 32)
          guest_cs_access := ← (undefined_bitvector 32)
          guest_ss_access := ← (undefined_bitvector 32)
          guest_ds_access := ← (undefined_bitvector 32)
          guest_fs_access := ← (undefined_bitvector 32)
          guest_gs_access := ← (undefined_bitvector 32)
          guest_ldtr_access := ← (undefined_bitvector 32)
          guest_tr_access := ← (undefined_bitvector 32)
          guest_gdtr_base := ← (undefined_bitvector 64)
          guest_gdtr_limit := ← (undefined_bitvector 32)
          guest_idtr_base := ← (undefined_bitvector 64)
          guest_idtr_limit := ← (undefined_bitvector 32)
          guest_efer := ← (undefined_bitvector 64)
          guest_pdpte := ← (undefined_vector 4 (← (undefined_bitvector 64)))
          guest_pat := ← (undefined_bitvector 64)
          guest_perf_global_ctrl := ← (undefined_bitvector 64)
          guest_debugctl := ← (undefined_bitvector 64)
          guest_sysenter_cs := ← (undefined_bitvector 32)
          guest_sysenter_esp := ← (undefined_bitvector 64)
          guest_sysenter_eip := ← (undefined_bitvector 64)
          guest_activity_state := ← (undefined_bitvector 32)
          guest_interruptibility := ← (undefined_bitvector 32)
          guest_pending_dbg_exc := ← (undefined_bitvector 64)
          guest_vmcs_link_pointer := ← (undefined_bitvector 64)
          guest_smbase := ← (undefined_bitvector 32)
          host_cr0 := ← (undefined_bitvector 64)
          host_cr3 := ← (undefined_bitvector 64)
          host_cr4 := ← (undefined_bitvector 64)
          host_rsp := ← (undefined_bitvector 64)
          host_rip := ← (undefined_bitvector 64)
          host_es_selector := ← (undefined_bitvector 16)
          host_cs_selector := ← (undefined_bitvector 16)
          host_ss_selector := ← (undefined_bitvector 16)
          host_ds_selector := ← (undefined_bitvector 16)
          host_fs_selector := ← (undefined_bitvector 16)
          host_gs_selector := ← (undefined_bitvector 16)
          host_tr_selector := ← (undefined_bitvector 16)
          host_fs_base := ← (undefined_bitvector 64)
          host_gs_base := ← (undefined_bitvector 64)
          host_tr_base := ← (undefined_bitvector 64)
          host_gdtr_base := ← (undefined_bitvector 64)
          host_idtr_base := ← (undefined_bitvector 64)
          host_efer := ← (undefined_bitvector 64)
          host_pat := ← (undefined_bitvector 64)
          host_perf_global_ctrl := ← (undefined_bitvector 64)
          host_sysenter_cs := ← (undefined_bitvector 32)
          host_sysenter_esp := ← (undefined_bitvector 64)
          host_sysenter_eip := ← (undefined_bitvector 64)
          exit_reason := ← (undefined_bitvector 32)
          exit_qualification := ← (undefined_bitvector 64)
          exit_interruption_info := ← (undefined_bitvector 32)
          exit_interruption_errcode := ← (undefined_bitvector 32)
          idt_vectoring_info := ← (undefined_bitvector 32)
          idt_vectoring_errcode := ← (undefined_bitvector 32)
          exit_instr_length := ← (undefined_bitvector 32)
          exit_instr_info := ← (undefined_bitvector 32)
          guest_linear_address := ← (undefined_bitvector 64)
          guest_physical_address := ← (undefined_bitvector 64)
          vm_instruction_error := ← (undefined_bitvector 32)
          launch_state := ← (undefined_bitvector 32) })

def default_vmcs (_ : Unit) : VMCS_data :=
  { pin_based_controls := (zeros (n := 32))
    primary_proc_controls := (zeros (n := 32))
    secondary_proc_controls := (zeros (n := 32))
    exception_bitmap := (zeros (n := 32))
    io_bitmap_a := (zeros (n := 64))
    io_bitmap_b := (zeros (n := 64))
    msr_bitmap := (zeros (n := 64))
    tsc_offset := (zeros (n := 64))
    virtual_apic_page_addr := (zeros (n := 64))
    page_fault_error_mask := (zeros (n := 32))
    page_fault_error_match := (zeros (n := 32))
    tpr_threshold := (zeros (n := 32))
    ept_pointer := (zeros (n := 64))
    vm_function_controls := (zeros (n := 64))
    eptp_list_address := (zeros (n := 64))
    executive_vmcs_pointer := (zeros (n := 64))
    xss_exiting_bitmap := (zeros (n := 64))
    cr0_guest_host_mask := (zeros (n := 64))
    cr0_read_shadow := (zeros (n := 64))
    cr4_guest_host_mask := (zeros (n := 64))
    cr4_read_shadow := (zeros (n := 64))
    cr3_target_count := (zeros (n := 32))
    cr3_target_0 := (zeros (n := 64))
    cr3_target_1 := (zeros (n := 64))
    cr3_target_2 := (zeros (n := 64))
    cr3_target_3 := (zeros (n := 64))
    vpid := (zeros (n := 16))
    exit_controls := (zeros (n := 32))
    exit_msr_store_count := (zeros (n := 32))
    exit_msr_store_addr := (zeros (n := 64))
    exit_msr_load_count := (zeros (n := 32))
    exit_msr_load_addr := (zeros (n := 64))
    entry_controls := (zeros (n := 32))
    entry_msr_load_count := (zeros (n := 32))
    entry_msr_load_addr := (zeros (n := 64))
    entry_interruption_info := (zeros (n := 32))
    entry_exception_errcode := (zeros (n := 32))
    entry_instr_length := (zeros (n := 32))
    guest_cr0 := (zeros (n := 64))
    guest_cr3 := (zeros (n := 64))
    guest_cr4 := (zeros (n := 64))
    guest_dr7 := (zeros (n := 64))
    guest_rsp := (zeros (n := 64))
    guest_rip := (zeros (n := 64))
    guest_rflags := (zeros (n := 64))
    guest_es_selector := (zeros (n := 16))
    guest_cs_selector := (zeros (n := 16))
    guest_ss_selector := (zeros (n := 16))
    guest_ds_selector := (zeros (n := 16))
    guest_fs_selector := (zeros (n := 16))
    guest_gs_selector := (zeros (n := 16))
    guest_ldtr_selector := (zeros (n := 16))
    guest_tr_selector := (zeros (n := 16))
    guest_es_base := (zeros (n := 64))
    guest_cs_base := (zeros (n := 64))
    guest_ss_base := (zeros (n := 64))
    guest_ds_base := (zeros (n := 64))
    guest_fs_base := (zeros (n := 64))
    guest_gs_base := (zeros (n := 64))
    guest_ldtr_base := (zeros (n := 64))
    guest_tr_base := (zeros (n := 64))
    guest_es_limit := (zeros (n := 32))
    guest_cs_limit := (zeros (n := 32))
    guest_ss_limit := (zeros (n := 32))
    guest_ds_limit := (zeros (n := 32))
    guest_fs_limit := (zeros (n := 32))
    guest_gs_limit := (zeros (n := 32))
    guest_ldtr_limit := (zeros (n := 32))
    guest_tr_limit := (zeros (n := 32))
    guest_es_access := (zeros (n := 32))
    guest_cs_access := (zeros (n := 32))
    guest_ss_access := (zeros (n := 32))
    guest_ds_access := (zeros (n := 32))
    guest_fs_access := (zeros (n := 32))
    guest_gs_access := (zeros (n := 32))
    guest_ldtr_access := (zeros (n := 32))
    guest_tr_access := (zeros (n := 32))
    guest_gdtr_base := (zeros (n := 64))
    guest_gdtr_limit := (zeros (n := 32))
    guest_idtr_base := (zeros (n := 64))
    guest_idtr_limit := (zeros (n := 32))
    guest_efer := (zeros (n := 64))
    guest_pdpte := #v[(zeros (n := 64)), (zeros (n := 64)), (zeros (n := 64)), (zeros (n := 64))]
    guest_pat := (zeros (n := 64))
    guest_perf_global_ctrl := (zeros (n := 64))
    guest_debugctl := (zeros (n := 64))
    guest_sysenter_cs := (zeros (n := 32))
    guest_sysenter_esp := (zeros (n := 64))
    guest_sysenter_eip := (zeros (n := 64))
    guest_activity_state := (zeros (n := 32))
    guest_interruptibility := (zeros (n := 32))
    guest_pending_dbg_exc := (zeros (n := 64))
    guest_vmcs_link_pointer := 0xFFFFFFFFFFFFFFFF#64
    guest_smbase := (zeros (n := 32))
    host_cr0 := (zeros (n := 64))
    host_cr3 := (zeros (n := 64))
    host_cr4 := (zeros (n := 64))
    host_rsp := (zeros (n := 64))
    host_rip := (zeros (n := 64))
    host_es_selector := (zeros (n := 16))
    host_cs_selector := (zeros (n := 16))
    host_ss_selector := (zeros (n := 16))
    host_ds_selector := (zeros (n := 16))
    host_fs_selector := (zeros (n := 16))
    host_gs_selector := (zeros (n := 16))
    host_tr_selector := (zeros (n := 16))
    host_fs_base := (zeros (n := 64))
    host_gs_base := (zeros (n := 64))
    host_tr_base := (zeros (n := 64))
    host_gdtr_base := (zeros (n := 64))
    host_idtr_base := (zeros (n := 64))
    host_efer := (zeros (n := 64))
    host_pat := (zeros (n := 64))
    host_perf_global_ctrl := (zeros (n := 64))
    host_sysenter_cs := (zeros (n := 32))
    host_sysenter_esp := (zeros (n := 64))
    host_sysenter_eip := (zeros (n := 64))
    exit_reason := (zeros (n := 32))
    exit_qualification := (zeros (n := 64))
    exit_interruption_info := (zeros (n := 32))
    exit_interruption_errcode := (zeros (n := 32))
    idt_vectoring_info := (zeros (n := 32))
    idt_vectoring_errcode := (zeros (n := 32))
    exit_instr_length := (zeros (n := 32))
    exit_instr_info := (zeros (n := 32))
    guest_linear_address := (zeros (n := 64))
    guest_physical_address := (zeros (n := 64))
    vm_instruction_error := (zeros (n := 32))
    launch_state := (zeros (n := 32)) }

