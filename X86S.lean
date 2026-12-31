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
import X86S.InsnX87
import X86S.Mp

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

def initialize_registers (_ : Unit) : SailM Unit := do
  writeReg simd_fp_pending (← (undefined_bitvector 6))
  writeReg RIP (← (undefined_bitvector 64))
  writeReg cur_mode (← (undefined_ProcessorMode ()))
  writeReg cur_cpl (← (undefined_range 0 3))
  writeReg GPR (← (undefined_vector 16 (← (undefined_bitvector 64))))
  writeReg x87_ST (← (undefined_vector 8 (← (undefined_bitvector 80))))
  writeReg x87_cw (← (undefined_bitvector 16))
  writeReg x87_sw (← (undefined_bitvector 16))
  writeReg x87_tw (← (undefined_bitvector 16))
  writeReg x87_fip (← (undefined_bitvector 64))
  writeReg x87_fcs (← (undefined_bitvector 16))
  writeReg x87_fop (← (undefined_bitvector 11))
  writeReg x87_fdp (← (undefined_bitvector 64))
  writeReg x87_fds (← (undefined_bitvector 16))
  writeReg ZMM (← (undefined_vector 32 (← (undefined_bitvector 512))))
  writeReg KREG (← (undefined_vector 8 (← (undefined_bitvector 64))))
  writeReg SegReg (← (undefined_vector 6 (← (undefined_bitvector 16))))
  writeReg SegCache (← (undefined_vector 6 (← (undefined_SegDescCache ()))))
  writeReg KERNEL_GS_BASE (← (undefined_bitvector 64))
  writeReg GDTR_base (← (undefined_bitvector 64))
  writeReg GDTR_limit (← (undefined_bitvector 16))
  writeReg IDTR_base (← (undefined_bitvector 64))
  writeReg IDTR_limit (← (undefined_bitvector 16))
  writeReg LDTR (← (undefined_bitvector 16))
  writeReg LDTR_base (← (undefined_bitvector 64))
  writeReg LDTR_limit (← (undefined_bitvector 32))
  writeReg TR (← (undefined_bitvector 16))
  writeReg TR_base (← (undefined_bitvector 64))
  writeReg TR_limit (← (undefined_bitvector 32))
  writeReg decode_pos (← (undefined_bitvector 64))
  writeReg insn_start (← (undefined_bitvector 64))
  writeReg mem_window (← (undefined_bitvector 2048))
  writeReg rip_rel_pending (← (undefined_bool ()))
  writeReg rip_rel_disp (← (undefined_bitvector 64))
  writeReg rip_rel_mask (← (undefined_bitvector 64))
  writeReg CR0 (← (undefined_bitvector 64))
  writeReg CR2 (← (undefined_bitvector 64))
  writeReg CR3 (← (undefined_bitvector 64))
  writeReg CR4 (← (undefined_bitvector 64))
  writeReg CR8 (← (undefined_bitvector 4))
  writeReg EFER (← (undefined_bitvector 64))
  writeReg XCR0 (← (undefined_bitvector 64))
  writeReg XCR0_SUPPORTED (← (undefined_bitvector 64))
  writeReg has_sse3 (← (undefined_bool ()))
  writeReg has_ssse3 (← (undefined_bool ()))
  writeReg has_sse4_1 (← (undefined_bool ()))
  writeReg has_sse4_2 (← (undefined_bool ()))
  writeReg has_cx16 (← (undefined_bool ()))
  writeReg has_popcnt (← (undefined_bool ()))
  writeReg has_altmovcr8 (← (undefined_bool ()))
  writeReg has_lzcnt (← (undefined_bool ()))
  writeReg has_bmi1 (← (undefined_bool ()))
  writeReg has_bmi2 (← (undefined_bool ()))
  writeReg has_fma (← (undefined_bool ()))
  writeReg has_aesni (← (undefined_bool ()))
  writeReg has_pclmulqdq (← (undefined_bool ()))
  writeReg has_vpclmulqdq (← (undefined_bool ()))
  writeReg has_vaes (← (undefined_bool ()))
  writeReg has_gfni (← (undefined_bool ()))
  writeReg has_cmpccxadd (← (undefined_bool ()))
  writeReg has_avx_vnni (← (undefined_bool ()))
  writeReg has_f16c (← (undefined_bool ()))
  writeReg has_movbe (← (undefined_bool ()))
  writeReg has_adx (← (undefined_bool ()))
  writeReg has_sha (← (undefined_bool ()))
  writeReg has_rdrand (← (undefined_bool ()))
  writeReg has_rdseed (← (undefined_bool ()))
  writeReg has_fsgsbase (← (undefined_bool ()))
  writeReg has_rdtscp (← (undefined_bool ()))
  writeReg has_rdpid (← (undefined_bool ()))
  writeReg has_movdiri (← (undefined_bool ()))
  writeReg has_movdir64b (← (undefined_bool ()))
  writeReg has_enqcmd (← (undefined_bool ()))
  writeReg has_xsave (← (undefined_bool ()))
  writeReg has_avx512f (← (undefined_bool ()))
  writeReg has_avx512dq (← (undefined_bool ()))
  writeReg has_avx512_ifma (← (undefined_bool ()))
  writeReg has_avx512pf (← (undefined_bool ()))
  writeReg has_avx512er (← (undefined_bool ()))
  writeReg has_avx512cd (← (undefined_bool ()))
  writeReg has_avx512bw (← (undefined_bool ()))
  writeReg has_avx512vl (← (undefined_bool ()))
  writeReg has_avx512_vbmi (← (undefined_bool ()))
  writeReg has_avx512_vbmi2 (← (undefined_bool ()))
  writeReg has_avx512_vnni (← (undefined_bool ()))
  writeReg has_avx512_bitalg (← (undefined_bool ()))
  writeReg has_avx512_vpopcntdq (← (undefined_bool ()))
  writeReg has_avx512_vp2intersect (← (undefined_bool ()))
  writeReg has_xsaveopt (← (undefined_bool ()))
  writeReg has_xsavec (← (undefined_bool ()))
  writeReg has_xgetbv1 (← (undefined_bool ()))
  writeReg has_xsaves (← (undefined_bool ()))
  writeReg has_xfd (← (undefined_bool ()))
  writeReg has_avx512_fp16 (← (undefined_bool ()))
  writeReg has_avx512_bf16 (← (undefined_bool ()))
  writeReg has_la57 (← (undefined_bool ()))
  writeReg has_page1gb (← (undefined_bool ()))
  writeReg has_pcid (← (undefined_bool ()))
  writeReg has_vmx (← (undefined_bool ()))
  writeReg has_amx_tile (← (undefined_bool ()))
  writeReg has_amx_int8 (← (undefined_bool ()))
  writeReg has_amx_bf16 (← (undefined_bool ()))
  writeReg has_prefetchw (← (undefined_bool ()))
  writeReg has_clflushopt (← (undefined_bool ()))
  writeReg has_clzero (← (undefined_bool ()))
  writeReg has_monitorx (← (undefined_bool ()))
  writeReg has_clwb (← (undefined_bool ()))
  writeReg has_cldemote (← (undefined_bool ()))
  writeReg has_tsxldtrk (← (undefined_bool ()))
  writeReg has_serialize (← (undefined_bool ()))
  writeReg has_waitpkg (← (undefined_bool ()))
  writeReg has_invpcid (← (undefined_bool ()))
  writeReg has_smap (← (undefined_bool ()))
  writeReg has_ptwrite (← (undefined_bool ()))
  writeReg has_sse4a (← (undefined_bool ()))
  writeReg has_misalignsse (← (undefined_bool ()))
  writeReg xsave_comp_size (← (undefined_vector 19 (← (undefined_bitvector 32))))
  writeReg xsave_comp_offset (← (undefined_vector 19 (← (undefined_bitvector 32))))
  writeReg xsave_comp_align (← (undefined_vector 19 (← (undefined_bool ()))))
  writeReg tilecfg_colsb (← (undefined_vector 8 (← (undefined_bitvector 16))))
  writeReg tilecfg_rows (← (undefined_vector 8 (← (undefined_bitvector 8))))
  writeReg TMM (← (undefined_vector 128 (← (undefined_bitvector 512))))
  writeReg system_mode (← (undefined_bool ()))
  writeReg exception_depth (← (undefined_range 0 3))
  writeReg delivering_exc_class (← (undefined_ExceptionClass ()))
  writeReg vmcs_format_key (← (undefined_vector 792 (← (undefined_bitvector 8))))
  writeReg CF (← (undefined_bitvector 1))
  writeReg PF (← (undefined_bitvector 1))
  writeReg AF (← (undefined_bitvector 1))
  writeReg ZF (← (undefined_bitvector 1))
  writeReg SF (← (undefined_bitvector 1))
  writeReg OF (← (undefined_bitvector 1))
  writeReg DF (← (undefined_bitvector 1))
  writeReg IF_flag (← (undefined_bitvector 1))
  writeReg TF (← (undefined_bitvector 1))
  writeReg IOPL (← (undefined_bitvector 2))
  writeReg NT (← (undefined_bitvector 1))
  writeReg RF (← (undefined_bitvector 1))
  writeReg ID (← (undefined_bitvector 1))
  writeReg AC_flag (← (undefined_bitvector 1))
  writeReg system_state (← (undefined_SystemState ()))
  writeReg fault_pending (← (undefined_bool ()))
  writeReg fault_vector (← (undefined_range 0 255))
  writeReg fault_error_code (← (undefined_bitvector 32))
  writeReg simd_fp_flags (← (undefined_bitvector 6))
  writeReg simd_fp_sae (← (undefined_bool ()))
  writeReg simd_fp_snapshot (← (undefined_bool ()))
  writeReg simd_fp_saved_zmm (← (undefined_vector 32 (← (undefined_bitvector 512))))
  writeReg simd_fp_saved_gpr (← (undefined_vector 16 (← (undefined_bitvector 64))))
  writeReg simd_fp_saved_kreg (← (undefined_vector 8 (← (undefined_bitvector 64))))
  writeReg simd_fp_saved_x87_st (← (undefined_vector 8 (← (undefined_bitvector 80))))
  writeReg simd_fp_saved_x87_sw (← (undefined_bitvector 16))
  writeReg simd_fp_saved_x87_tw (← (undefined_bitvector 16))
  writeReg x87_fp_pending (← (undefined_bitvector 7))
  writeReg smm_descriptors (← (undefined_SmmDescriptorState ()))
  writeReg x87_stack_faulted (← (undefined_bool ()))

def sail_model_init (x_0 : Unit) : SailM Unit := do
  writeReg MXCSR 0x00001F80#32
  writeReg next_rip none
  writeReg pf_prev_cr2 0x0000000000000000#64
  writeReg ptc_speculating false
  writeReg ptc []
  writeReg ept_active false
  writeReg vmcs (default_vmcs ())
  writeReg in_vmx_non_root false
  writeReg a20_enabled false
  writeReg ptc_always false
  writeReg pae_pdptes none
  writeReg locked_insn false
  writeReg DR0 0x0000000000000000#64
  writeReg DR1 0x0000000000000000#64
  writeReg DR2 0x0000000000000000#64
  writeReg DR3 0x0000000000000000#64
  writeReg DR7 0x0000000000000400#64
  writeReg open_dbp 0x0#4
  writeReg pending_dbp 0x0#4
  writeReg vendor Vendor_Intel
  writeReg repe_cmpsb_source_first false
  writeReg cpu_vex_em_ud false
  writeReg cpu_vpextrd_w1_ud false
  writeReg cpu_null_selector_keeps_base false
  writeReg cpu_vm86_iret_limit_gp false
  writeReg cpuid_vendor_id (0x49656E69#32 +++ (0x6C65746E#32 +++ 0x756E6547#32))
  writeReg cpuid_signature 0x000506E3#32
  writeReg cpuid_leaf1_ebx 0x00010800#32
  writeReg cpuid_leaf2 (0x00C30000#32 +++ (0x00000000#32 +++ (0x00F0B5FF#32 +++ 0x76036301#32)))
  writeReg cpuid_leaf4 (BitVec.zero 128)
  writeReg cpuid_leaf15 (0x00000000#32 +++ (0x017D7840#32 +++ (0x00000028#32 +++ 0x00000001#32)))
  writeReg cpuid_leaf16 (0x00000000#32 +++ (0x00000064#32 +++ (0x000003E8#32 +++ 0x000003E8#32)))
  writeReg cpuid_brand ((BitVec.zero 224) +++ (0x726F7461#32 +++ (0x6C756D45#32 +++ (0x2034362D#32 +++ (0x36387820#32 +++ 0x6C696153#32)))))
  writeReg kvm_guest false
  writeReg x87_mmx_last false
  writeReg has_fdp_excptn_only true
  writeReg has_fcs_fds_deprecation true
  writeReg has_rstr_fp_err_ptrs false
  writeReg LDTR_valid false
  writeReg TR_type 0xB#4
  writeReg insn_buf (zeros (n := 120))
  writeReg Final_result (zeros (n := 128))
  writeReg DR6 0x00000000FFFF0FF0#64
  writeReg dr6_writable_extra 0x0000000000000000#64
  writeReg rtm_force_abort false
  writeReg event_delivered false
  writeReg next_event_type none
  writeReg next_event_injected false
  writeReg vectoring_info 0x00000000#32
  writeReg vmx_mtf_pending false
  writeReg vectoring_err 0x00000000#32
  writeReg vectoring_len 0x00000000#32
  writeReg db_prev_dr6 0x0000000000000000#64
  writeReg db_prev_dr7 0x0000000000000000#64
  writeReg db_exit_qual 0x0000000000000000#64
  writeReg ss_shadow 0
  writeReg sti_shadow 0
  writeReg nmi_pending false
  writeReg nmi_blocked false
  writeReg rep_trap_rf false
  writeReg rep_keep_flags false
  writeReg efer_guest_controls 0x0000000000000000#64
  writeReg XSTATE_RESTORED (zeros (n := 64))
  writeReg MXCSR_MASK 0x0000FFFF#32
  writeReg umonitor_armed false
  writeReg IA32_PASID (zeros (n := 64))
  writeReg tilecfg_palette 0x00#8
  writeReg tilecfg_start_row 0x00#8
  writeReg IA32_XFD (zeros (n := 64))
  writeReg IA32_XFD_ERR (zeros (n := 64))
  writeReg in_smm false
  writeReg smm_saved_nmi_blocked false
  writeReg smbase 0x00030000#32
  writeReg in_vmx_root false
  writeReg vmcs_ptr none
  writeReg vmxon_region_pa (zeros (n := 64))
  writeReg vmcs_slot_pa #v[none, none, none, none]
  writeReg vmcs_slot_data #v[(default_vmcs ()), (default_vmcs ()), (default_vmcs ()), (default_vmcs
      ())]
  writeReg ia32_feature_control 0x0000000000000005#64
  writeReg vmx_tpr_below_pending false
  writeReg IA32_STAR (zeros (n := 64))
  writeReg IA32_LSTAR (zeros (n := 64))
  writeReg IA32_CSTAR (zeros (n := 64))
  writeReg IA32_FMASK (zeros (n := 64))
  writeReg IA32_SYSENTER_CS (zeros (n := 64))
  writeReg IA32_SYSENTER_ESP (zeros (n := 64))
  writeReg IA32_SYSENTER_EIP (zeros (n := 64))
  writeReg IA32_TSC_AUX (zeros (n := 64))
  writeReg IA32_UMWAIT_CONTROL (zeros (n := 64))
  writeReg IA32_PAT 0x0007040600070406#64
  writeReg IA32_DEBUGCTL (zeros (n := 64))
  writeReg VIF 0#1
  writeReg VIP 0#1
  writeReg sw_return_rip none
  (initialize_registers ())

end X86S.Functions

open X86S
open X86S.Functions

def main (_ : List String) : IO UInt32 := do
  main_of_sail_main default (sail_model_init >=> (λ() ↦ (pure (sail_main ()) : SailM Unit)))
