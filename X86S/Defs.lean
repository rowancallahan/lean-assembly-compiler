import Sail
open PreSail

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ArchSem

noncomputable section
namespace X86S

/-- Type quantifiers: k_a : Type -/
inductive option (k_a : Type) where
  | Some (_ : k_a)
  | None (_ : Unit)
  deriving Inhabited, BEq, Repr
  open option

abbrev bit := (BitVec 1)

abbrev bits k_n := (BitVec k_n)

abbrev operand_size := Int

abbrev address_size := Int

abbrev MAXPHYADDR  : Int := 39

inductive ProcessorMode where | RealMode | ProtectedMode | Virtual8086Mode | CompatibilityMode | LongMode
  deriving BEq, Inhabited, Repr
  open ProcessorMode

abbrev cpl_t := Nat

abbrev byte := (BitVec 8)

abbrev word := (BitVec 16)

abbrev dword := (BitVec 32)

abbrev qword := (BitVec 64)

abbrev fp80 := (BitVec 80)

abbrev xmmword := (BitVec 128)

abbrev ymmword := (BitVec 256)

abbrev zmmword := (BitVec 512)

inductive PTAccess where | PT_Read | PT_Write | PT_Execute | PT_Implicit | PT_ImplicitWrite
  deriving BEq, Inhabited, Repr
  open PTAccess

abbrev gpr_idx := Nat

structure GPRRef where
  gpr_idx : gpr_idx
  has_rex : Bool
  deriving BEq, Inhabited, Repr

abbrev segreg_idx := Nat

structure MemRef where
  seg : segreg_idx
  addr : qword
  deriving BEq, Inhabited, Repr

structure SegDescCache where
  seg_base : qword
  seg_limit : dword
  seg_type : (BitVec 4)
  seg_s : (BitVec 1)
  seg_dpl : Nat
  seg_present : (BitVec 1)
  seg_db : (BitVec 1)
  seg_l : (BitVec 1)
  seg_g : (BitVec 1)
  deriving BEq, Inhabited, Repr

inductive ExceptionClass where | EC_Benign | EC_Contributory | EC_PageFault
  deriving BEq, Inhabited, Repr
  open ExceptionClass

inductive EventKind where | EV_Exception | EV_SoftwareInt | EV_ExternalInt
  deriving BEq, Inhabited, Repr
  open EventKind

abbrev exception_vector := Nat

inductive FPCompareResult where | FP_GT | FP_LT | FP_EQ | FP_UNORDERED
  deriving BEq, Inhabited, Repr
  open FPCompareResult

structure fpr16 where
  r : word
  f : (BitVec 6)
  deriving BEq, Inhabited, Repr

structure fpr32 where
  r : dword
  f : (BitVec 6)
  deriving BEq, Inhabited, Repr

structure fpr64 where
  r : qword
  f : (BitVec 6)
  deriving BEq, Inhabited, Repr

structure fprcmp where
  r : FPCompareResult
  f : (BitVec 6)
  deriving BEq, Inhabited, Repr

structure fxr16 where
  r : word
  f : (BitVec 7)
  deriving BEq, Inhabited, Repr

structure fxr32 where
  r : dword
  f : (BitVec 7)
  deriving BEq, Inhabited, Repr

structure fxr64 where
  r : qword
  f : (BitVec 7)
  deriving BEq, Inhabited, Repr

structure fxr80 where
  r : fp80
  f : (BitVec 7)
  deriving BEq, Inhabited, Repr

structure fxr84 where
  r : (BitVec 84)
  f : (BitVec 7)
  deriving BEq, Inhabited, Repr

structure fxr160 where
  r : (BitVec 160)
  f : (BitVec 7)
  deriving BEq, Inhabited, Repr

structure fxrcmp where
  r : FPCompareResult
  f : (BitVec 7)
  deriving BEq, Inhabited, Repr

structure VMCS_data where
  pin_based_controls : dword
  primary_proc_controls : dword
  secondary_proc_controls : dword
  exception_bitmap : dword
  io_bitmap_a : qword
  io_bitmap_b : qword
  msr_bitmap : qword
  tsc_offset : qword
  virtual_apic_page_addr : qword
  page_fault_error_mask : dword
  page_fault_error_match : dword
  tpr_threshold : dword
  ept_pointer : qword
  vm_function_controls : qword
  eptp_list_address : qword
  executive_vmcs_pointer : qword
  xss_exiting_bitmap : qword
  cr0_guest_host_mask : qword
  cr0_read_shadow : qword
  cr4_guest_host_mask : qword
  cr4_read_shadow : qword
  cr3_target_count : dword
  cr3_target_0 : qword
  cr3_target_1 : qword
  cr3_target_2 : qword
  cr3_target_3 : qword
  vpid : word
  exit_controls : dword
  exit_msr_store_count : dword
  exit_msr_store_addr : qword
  exit_msr_load_count : dword
  exit_msr_load_addr : qword
  entry_controls : dword
  entry_msr_load_count : dword
  entry_msr_load_addr : qword
  entry_interruption_info : dword
  entry_exception_errcode : dword
  entry_instr_length : dword
  guest_cr0 : qword
  guest_cr3 : qword
  guest_cr4 : qword
  guest_dr7 : qword
  guest_rsp : qword
  guest_rip : qword
  guest_rflags : qword
  guest_es_selector : word
  guest_cs_selector : word
  guest_ss_selector : word
  guest_ds_selector : word
  guest_fs_selector : word
  guest_gs_selector : word
  guest_ldtr_selector : word
  guest_tr_selector : word
  guest_es_base : qword
  guest_cs_base : qword
  guest_ss_base : qword
  guest_ds_base : qword
  guest_fs_base : qword
  guest_gs_base : qword
  guest_ldtr_base : qword
  guest_tr_base : qword
  guest_es_limit : dword
  guest_cs_limit : dword
  guest_ss_limit : dword
  guest_ds_limit : dword
  guest_fs_limit : dword
  guest_gs_limit : dword
  guest_ldtr_limit : dword
  guest_tr_limit : dword
  guest_es_access : dword
  guest_cs_access : dword
  guest_ss_access : dword
  guest_ds_access : dword
  guest_fs_access : dword
  guest_gs_access : dword
  guest_ldtr_access : dword
  guest_tr_access : dword
  guest_gdtr_base : qword
  guest_gdtr_limit : dword
  guest_idtr_base : qword
  guest_idtr_limit : dword
  guest_efer : qword
  guest_pdpte : (Vector qword 4)
  guest_pat : qword
  guest_perf_global_ctrl : qword
  guest_debugctl : qword
  guest_sysenter_cs : dword
  guest_sysenter_esp : qword
  guest_sysenter_eip : qword
  guest_activity_state : dword
  guest_interruptibility : dword
  guest_pending_dbg_exc : qword
  guest_vmcs_link_pointer : qword
  guest_smbase : dword
  host_cr0 : qword
  host_cr3 : qword
  host_cr4 : qword
  host_rsp : qword
  host_rip : qword
  host_es_selector : word
  host_cs_selector : word
  host_ss_selector : word
  host_ds_selector : word
  host_fs_selector : word
  host_gs_selector : word
  host_tr_selector : word
  host_fs_base : qword
  host_gs_base : qword
  host_tr_base : qword
  host_gdtr_base : qword
  host_idtr_base : qword
  host_efer : qword
  host_pat : qword
  host_perf_global_ctrl : qword
  host_sysenter_cs : dword
  host_sysenter_esp : qword
  host_sysenter_eip : qword
  exit_reason : dword
  exit_qualification : qword
  exit_interruption_info : dword
  exit_interruption_errcode : dword
  idt_vectoring_info : dword
  idt_vectoring_errcode : dword
  exit_instr_length : dword
  exit_instr_info : dword
  guest_linear_address : qword
  guest_physical_address : qword
  vm_instruction_error : dword
  launch_state : dword
  deriving BEq, Inhabited, Repr

inductive PTCKind where | PTC_Paging32 | PTC_PAE | PTC_Paging4 | PTC_Paging5 | PTC_EPT
  deriving BEq, Inhabited, Repr
  open PTCKind

structure ptc_entry where
  ptc_kind : PTCKind
  ptc_vpid : (BitVec 16)
  ptc_pcid : (BitVec 12)
  ptc_combined : Bool
  ptc_ep4ta : qword
  ptc_level : Nat
  ptc_mask : qword
  ptc_addr : qword
  ptc_entry : qword
  ptc_rights : qword
  ptc_leaf : Bool
  ptc_global : Bool
  deriving BEq, Inhabited, Repr

structure ptc_sel where
  sel_ept : Bool
  sel_vpid : (Option (BitVec 16))
  sel_not_vpid0 : Bool
  sel_pcid : (Option (BitVec 12))
  sel_globals : Bool
  sel_combined : (Option Bool)
  sel_ep4ta : (Option qword)
  sel_addr : (Option qword)
  sel_leaf : (Option Bool)
  deriving BEq, Inhabited, Repr

inductive exception where
  | Fault (_ : (exception_vector × dword))
  | VMExit (_ : (dword × qword))
  | X87Unmasked (_ : Unit)
  | X87Freeze (_ : Unit)
  deriving Inhabited, BEq, Repr
  open exception

inductive x86_access_type where | AT_data | AT_ifetch | AT_ttw | AT_implicit
  deriving BEq, Inhabited, Repr
  open x86_access_type

structure x86_mem_acc where
  access_type : x86_access_type
  locked : Bool
  deriving BEq, Inhabited, Repr

inductive SegAccess where | Seg_Address | Seg_Read | Seg_Write
  deriving BEq, Inhabited, Repr
  open SegAccess

inductive RM where
  | RM_reg (_ : GPRRef)
  | RM_mem (_ : MemRef)
  deriving Inhabited, BEq, Repr
  open RM

inductive Vendor where | Vendor_Intel | Vendor_AMD
  deriving BEq, Inhabited, Repr
  open Vendor

abbrev simd_idx := Nat

abbrev kreg_idx := Nat

structure VSIB where
  vsib_base : qword
  vsib_vidx : simd_idx
  vsib_scale : Nat
  vsib_seg : segreg_idx
  vsib_addr64 : Bool
  deriving BEq, Inhabited, Repr

inductive x86_barrier where | Barrier_MFENCE | Barrier_LFENCE | Barrier_SFENCE
  deriving BEq, Inhabited, Repr
  open x86_barrier

structure x86_barrier_event where
  kind : x86_barrier
  deriving BEq, Inhabited, Repr

abbrev cc_idx := Nat

inductive SystemState where | SysRunning | SysHalted | SysSyscall | SysWaitForSIPI
  deriving BEq, Inhabited, Repr
  open SystemState

structure IDTGate where
  gate_offset : qword
  gate_sel : word
  gate_ist : Nat
  gate_type : (BitVec 4)
  gate_dpl : Nat
  gate_present : Bool
  gate_s : (BitVec 1)
  deriving BEq, Inhabited, Repr

structure Prefixes where
  has_lock : Bool
  has_repne : Bool
  has_rep : Bool
  seg_override : (Option segreg_idx)
  has_opsize : Bool
  has_adsize : (BitVec 1)
  rex_w : Bool
  rex_r : (BitVec 1)
  rex_x : (BitVec 1)
  rex_b : (BitVec 1)
  has_rex : Bool
  vex_present : Bool
  vex_l : Bool
  vex_vvvv : simd_idx
  vex_w : Bool
  evex_present : Bool
  evex_ll : Nat
  evex_vvvvv : simd_idx
  evex_aaa : kreg_idx
  evex_z : (BitVec 1)
  evex_b : Bool
  evex_rr : (BitVec 1)
  deriving BEq, Inhabited, Repr

inductive XRM where
  | XRM_reg (_ : simd_idx)
  | XRM_mem (_ : MemRef)
  deriving Inhabited, BEq, Repr
  open XRM

inductive ALUOp where | ALU_ADD | ALU_OR | ALU_ADC | ALU_SBB | ALU_AND | ALU_SUB | ALU_XOR | ALU_CMP
  deriving BEq, Inhabited, Repr
  open ALUOp

inductive MandatoryPrefix where | MP_NONE | MP_66 | MP_F2 | MP_F3
  deriving BEq, Inhabited, Repr
  open MandatoryPrefix

inductive PackedUnaryOp where | PU_Abs | PU_Popcnt | PU_Lzcnt | PU_FSqrt | PU_FRsqrt | PU_FRcp | PU_CvtDQ2PS | PU_CvtPS2DQ | PU_CvtTPS2DQ | PU_CvtPS2UDQ | PU_CvtTPS2UDQ | PU_CvtUDQ2PS | PU_CvtPD2QQ | PU_CvtTPD2QQ | PU_CvtPD2UQQ | PU_CvtTPD2UQQ | PU_CvtQQ2PD | PU_CvtUQQ2PD | PU_CvtPH2W | PU_CvtPH2UW | PU_CvtTPH2W | PU_CvtTPH2UW | PU_CvtW2PH | PU_CvtUW2PH | PU_FPGetexp | PU_FPRcp14 | PU_FPRsqrt14 | PU_FPRcp28 | PU_FPRsqrt28 | PU_FPExp2
  deriving BEq, Inhabited, Repr
  open PackedUnaryOp

inductive PackedBinOp where | PB_Add | PB_Sub | PB_SatAddS | PB_SatSubS | PB_SatAddU | PB_SatSubU | PB_MinU | PB_MaxU | PB_MinS | PB_MaxS | PB_Avg | PB_Srl | PB_Sra | PB_Sll | PB_MulLow | PB_MulHighS | PB_MulHighU | PB_MulHRS | PB_Ror | PB_Rol | PB_CmpEq | PB_CmpGt | PB_PSign | PB_FAdd | PB_FSub | PB_FMul | PB_FDiv | PB_FMin | PB_FMax | PB_FPScalef | PB_Psadbw | PB_Pmaddubsw | PB_Pmaddwd | PB_Pmuludq | PB_Pmuldq | PB_Pshufb | PB_HorizAddW | PB_HorizAddD | PB_HorizSatAddW | PB_HorizSubW | PB_HorizSubD | PB_HorizSatSubW | PB_HorizFAddS | PB_HorizFAddD | PB_HorizFSubS | PB_HorizFSubD | PB_FAddSubS | PB_FAddSubD | PB_And | PB_Or | PB_Xor | PB_Andn
  deriving BEq, Inhabited, Repr
  open PackedBinOp

inductive PackedLaneImmOp where | PLI_Pshufd | PLI_Pshufhw | PLI_Pshuflw
  deriving BEq, Inhabited, Repr
  open PackedLaneImmOp

inductive PackedShiftOp where | PS_Srl | PS_Sra | PS_Sll
  deriving BEq, Inhabited, Repr
  open PackedShiftOp

inductive PackedNarrowOp where | PN_Trunc | PN_SatU | PN_SatS | PN_SatSU | PN_FP32toBF16
  deriving BEq, Inhabited, Repr
  open PackedNarrowOp

inductive PackedWidenOp where | PW_SignExtend | PW_ZeroExtend
  deriving BEq, Inhabited, Repr
  open PackedWidenOp

inductive PackedTernaryOp where | PT_FMAdd | PT_FMSub | PT_FNMAdd | PT_FNMSub | PT_FunnelShl | PT_FunnelShr | PT_DPBusd | PT_DPBusds | PT_DPWssd | PT_DPWssds
  deriving BEq, Inhabited, Repr
  open PackedTernaryOp

inductive AesRound where | AES_Enc | AES_EncLast | AES_Dec | AES_DecLast
  deriving BEq, Inhabited, Repr
  open AesRound

structure SmmDescriptorState where
  segments : (Vector SegDescCache 6)
  cpl : cpl_t
  gdt_limit : word
  idt_limit : word
  ldt_limit : dword
  ldt_valid : Bool
  tss_base : qword
  tss_limit : dword
  tss_type : (BitVec 4)
  deriving BEq, Inhabited, Repr

inductive IOForm where | IO_dx | IO_imm | IO_string | IO_rep_string
  deriving BEq, Inhabited, Repr
  open IOForm

inductive X87Class where | X87_Operation | X87_Control | X87_NoWait
  deriving BEq, Inhabited, Repr
  open X87Class

inductive LegacyArea where
  | LegacyLinear (_ : qword)
  | LegacyOffset (_ : (segreg_idx × qword × qword × SegAccess))
  deriving Inhabited, BEq, Repr
  open LegacyArea

inductive FMAOrder where | FMA_132 | FMA_213 | FMA_231
  deriving BEq, Inhabited, Repr
  open FMAOrder

inductive VexLaneBinImmOp where | VLBI_Palignr | VLBI_BlendW | VLBI_Pclmulqdq
  deriving BEq, Inhabited, Repr
  open VexLaneBinImmOp

/-- Type quantifiers: k_n : Int, k_n > 0 -/
structure Writemask (k_n : Nat) where
  bits : (BitVec k_n)
  zeroing : (BitVec 1)
  deriving BEq, Inhabited, Repr

inductive Widen32to64 where | W3264_F2F | W3264_F2I | W3264_FT2I | W3264_F2U | W3264_FT2U | W3264_I2F | W3264_U2F
  deriving BEq, Inhabited, Repr
  open Widen32to64

inductive Narrow64to32 where | N6432_F2F | N6432_F2I | N6432_FT2I | N6432_F2U | N6432_FT2U | N6432_I2F | N6432_U2F
  deriving BEq, Inhabited, Repr
  open Narrow64to32

inductive EvexConversion where
  | CvtSame (_ : PackedUnaryOp)
  | CvtWiden (_ : Widen32to64)
  | CvtNarrow (_ : Narrow64to32)
  deriving Inhabited, BEq, Repr
  open EvexConversion

inductive CmpOp where | CMP_EQ | CMP_GT
  deriving BEq, Inhabited, Repr
  open CmpOp

inductive RotateDir where | ROT_Left | ROT_Right
  deriving BEq, Inhabited, Repr
  open RotateDir

inductive EvexFpImm where | E_RndScale | E_GetMant | E_Reduce | E_Fixup | E_Range
  deriving BEq, Inhabited, Repr
  open EvexFpImm

inductive EvexVvvv where | V_REG | V_NONE | V_VSIB
  deriving BEq, Inhabited, Repr
  open EvexVvvv

inductive EvexMasking where | K_NONE | K_NONE_RM | K_NONE_K | K_MERGE | K_ZERO | K_ZERO_RM
  deriving BEq, Inhabited, Repr
  open EvexMasking

inductive EvexRounding where | RC_NONE | RC_ER | RC_SAE
  deriving BEq, Inhabited, Repr
  open EvexRounding

structure EvexForm where
  lengths : (BitVec 3)
  vvvv : EvexVvvv
  masking : EvexMasking
  bcst : Int
  rounding : EvexRounding
  deriving BEq, Inhabited, Repr

inductive EvexExt where | EXT_F | EXT_CD | EXT_ER | EXT_PF | EXT_BW | EXT_DQ | EXT_IFMA | EXT_VBMI | EXT_VBMI2 | EXT_VNNI | EXT_BITALG | EXT_VPOPCNTDQ | EXT_VP2INTERSECT | EXT_BF16 | EXT_FP16 | EXT_GFNI | EXT_VAES | EXT_VPCLMULQDQ | EXT_NONE
  deriving BEq, Inhabited, Repr
  open EvexExt

inductive LoopVariant where | LOOP_always | LOOP_e | LOOP_ne
  deriving BEq, Inhabited, Repr
  open LoopVariant

inductive RepPrefix where | REP_none | REP_rep | REP_repe | REP_repne
  deriving BEq, Inhabited, Repr
  open RepPrefix

inductive StringOp where | STR_movs | STR_stos | STR_lods | STR_cmps | STR_scas | STR_ins | STR_outs
  deriving BEq, Inhabited, Repr
  open StringOp

inductive RMForms where | RMF_None | RMF_Reg | RMF_Mem | RMF_Any
  deriving BEq, Inhabited, Repr
  open RMForms

inductive Register : Type where
  | x87_stack_faulted
  | smm_descriptors
  | sw_return_rip
  | simd_fp_saved_x87_tw
  | simd_fp_saved_x87_sw
  | simd_fp_saved_x87_st
  | simd_fp_saved_kreg
  | simd_fp_saved_gpr
  | simd_fp_saved_zmm
  | simd_fp_snapshot
  | simd_fp_sae
  | simd_fp_flags
  | fault_error_code
  | fault_vector
  | fault_pending
  | system_state
  | AC_flag
  | ID
  | VIP
  | VIF
  | RF
  | NT
  | IOPL
  | TF
  | IF_flag
  | DF
  | OF
  | SF
  | ZF
  | AF
  | PF
  | CF
  | IA32_DEBUGCTL
  | IA32_PAT
  | IA32_UMWAIT_CONTROL
  | IA32_TSC_AUX
  | IA32_SYSENTER_EIP
  | IA32_SYSENTER_ESP
  | IA32_SYSENTER_CS
  | IA32_FMASK
  | IA32_CSTAR
  | IA32_LSTAR
  | IA32_STAR
  | vmx_tpr_below_pending
  | ia32_feature_control
  | vmcs_format_key
  | vmcs_slot_data
  | vmcs_slot_pa
  | vmxon_region_pa
  | vmcs_ptr
  | in_vmx_root
  | smbase
  | smm_saved_nmi_blocked
  | in_smm
  | delivering_exc_class
  | exception_depth
  | IA32_XFD_ERR
  | IA32_XFD
  | TMM
  | tilecfg_rows
  | tilecfg_colsb
  | tilecfg_start_row
  | tilecfg_palette
  | IA32_PASID
  | umonitor_armed
  | xsave_comp_align
  | xsave_comp_offset
  | xsave_comp_size
  | MXCSR_MASK
  | has_misalignsse
  | has_sse4a
  | has_ptwrite
  | has_smap
  | has_invpcid
  | has_waitpkg
  | has_serialize
  | has_tsxldtrk
  | has_cldemote
  | has_clwb
  | has_monitorx
  | has_clzero
  | has_clflushopt
  | has_prefetchw
  | has_amx_bf16
  | has_amx_int8
  | has_amx_tile
  | has_vmx
  | has_pcid
  | has_la57
  | has_avx512_bf16
  | has_avx512_fp16
  | has_xfd
  | has_xsaves
  | has_xgetbv1
  | has_xsavec
  | has_xsaveopt
  | has_avx512_vp2intersect
  | has_avx512_vpopcntdq
  | has_avx512_bitalg
  | has_avx512_vnni
  | has_avx512_vbmi2
  | has_avx512_vbmi
  | has_avx512vl
  | has_avx512bw
  | has_avx512cd
  | has_avx512er
  | has_avx512pf
  | has_avx512_ifma
  | has_avx512dq
  | has_avx512f
  | has_xsave
  | has_enqcmd
  | has_movdir64b
  | has_movdiri
  | has_rdpid
  | has_rdtscp
  | has_fsgsbase
  | has_rdseed
  | has_rdrand
  | has_sha
  | has_adx
  | has_movbe
  | has_f16c
  | has_avx_vnni
  | has_cmpccxadd
  | has_gfni
  | has_vaes
  | has_vpclmulqdq
  | has_pclmulqdq
  | has_aesni
  | has_fma
  | has_bmi2
  | has_bmi1
  | has_lzcnt
  | has_altmovcr8
  | has_popcnt
  | has_cx16
  | has_sse4_2
  | has_sse4_1
  | has_ssse3
  | has_sse3
  | XSTATE_RESTORED
  | XCR0_SUPPORTED
  | XCR0
  | efer_guest_controls
  | rep_keep_flags
  | rep_trap_rf
  | nmi_blocked
  | nmi_pending
  | sti_shadow
  | ss_shadow
  | db_exit_qual
  | db_prev_dr7
  | db_prev_dr6
  | vectoring_len
  | vectoring_err
  | vmx_mtf_pending
  | vectoring_info
  | next_event_injected
  | next_event_type
  | event_delivered
  | rtm_force_abort
  | dr6_writable_extra
  | DR6
  | CR8
  | mem_window
  | Final_result
  | insn_buf
  | insn_start
  | TR_type
  | TR_limit
  | TR_base
  | TR
  | LDTR_valid
  | LDTR_limit
  | LDTR_base
  | LDTR
  | IDTR_limit
  | IDTR_base
  | GDTR_limit
  | GDTR_base
  | KERNEL_GS_BASE
  | SegReg
  | KREG
  | ZMM
  | has_rstr_fp_err_ptrs
  | has_fcs_fds_deprecation
  | has_fdp_excptn_only
  | x87_mmx_last
  | x87_fds
  | x87_fdp
  | x87_fop
  | x87_fcs
  | x87_fip
  | x87_tw
  | x87_sw
  | x87_ST
  | kvm_guest
  | cpuid_brand
  | cpuid_leaf16
  | cpuid_leaf15
  | cpuid_leaf4
  | cpuid_leaf2
  | cpuid_leaf1_ebx
  | cpuid_signature
  | cpuid_vendor_id
  | cpu_vm86_iret_limit_gp
  | cpu_null_selector_keeps_base
  | cpu_vpextrd_w1_ud
  | cpu_vex_em_ud
  | repe_cmpsb_source_first
  | vendor
  | rip_rel_mask
  | rip_rel_disp
  | decode_pos
  | rip_rel_pending
  | SegCache
  | pending_dbp
  | open_dbp
  | DR7
  | DR3
  | DR2
  | DR1
  | DR0
  | locked_insn
  | pae_pdptes
  | has_page1gb
  | ptc_always
  | system_mode
  | a20_enabled
  | in_vmx_non_root
  | vmcs
  | ept_active
  | ptc
  | ptc_speculating
  | pf_prev_cr2
  | CR2
  | CR3
  | EFER
  | CR4
  | CR0
  | GPR
  | cur_cpl
  | cur_mode
  | next_rip
  | RIP
  | x87_fp_pending
  | x87_cw
  | simd_fp_pending
  | MXCSR
  deriving DecidableEq, Hashable, Repr
open Register

abbrev RegisterType : Register → Type
  | .x87_stack_faulted => Bool
  | .smm_descriptors => SmmDescriptorState
  | .sw_return_rip => (Option (BitVec 64))
  | .simd_fp_saved_x87_tw => (BitVec 16)
  | .simd_fp_saved_x87_sw => (BitVec 16)
  | .simd_fp_saved_x87_st => (Vector (BitVec 80) 8)
  | .simd_fp_saved_kreg => (Vector (BitVec 64) 8)
  | .simd_fp_saved_gpr => (Vector (BitVec 64) 16)
  | .simd_fp_saved_zmm => (Vector (BitVec 512) 32)
  | .simd_fp_snapshot => Bool
  | .simd_fp_sae => Bool
  | .simd_fp_flags => (BitVec 6)
  | .fault_error_code => (BitVec 32)
  | .fault_vector => Nat
  | .fault_pending => Bool
  | .system_state => SystemState
  | .AC_flag => (BitVec 1)
  | .ID => (BitVec 1)
  | .VIP => (BitVec 1)
  | .VIF => (BitVec 1)
  | .RF => (BitVec 1)
  | .NT => (BitVec 1)
  | .IOPL => (BitVec 2)
  | .TF => (BitVec 1)
  | .IF_flag => (BitVec 1)
  | .DF => (BitVec 1)
  | .OF => (BitVec 1)
  | .SF => (BitVec 1)
  | .ZF => (BitVec 1)
  | .AF => (BitVec 1)
  | .PF => (BitVec 1)
  | .CF => (BitVec 1)
  | .IA32_DEBUGCTL => (BitVec 64)
  | .IA32_PAT => (BitVec 64)
  | .IA32_UMWAIT_CONTROL => (BitVec 64)
  | .IA32_TSC_AUX => (BitVec 64)
  | .IA32_SYSENTER_EIP => (BitVec 64)
  | .IA32_SYSENTER_ESP => (BitVec 64)
  | .IA32_SYSENTER_CS => (BitVec 64)
  | .IA32_FMASK => (BitVec 64)
  | .IA32_CSTAR => (BitVec 64)
  | .IA32_LSTAR => (BitVec 64)
  | .IA32_STAR => (BitVec 64)
  | .vmx_tpr_below_pending => Bool
  | .ia32_feature_control => (BitVec 64)
  | .vmcs_format_key => (Vector (BitVec 8) 792)
  | .vmcs_slot_data => (Vector VMCS_data 4)
  | .vmcs_slot_pa => (Vector (Option (BitVec 64)) 4)
  | .vmxon_region_pa => (BitVec 64)
  | .vmcs_ptr => (Option (BitVec 64))
  | .in_vmx_root => Bool
  | .smbase => (BitVec 32)
  | .smm_saved_nmi_blocked => Bool
  | .in_smm => Bool
  | .delivering_exc_class => ExceptionClass
  | .exception_depth => Nat
  | .IA32_XFD_ERR => (BitVec 64)
  | .IA32_XFD => (BitVec 64)
  | .TMM => (Vector (BitVec 512) 128)
  | .tilecfg_rows => (Vector (BitVec 8) 8)
  | .tilecfg_colsb => (Vector (BitVec 16) 8)
  | .tilecfg_start_row => (BitVec 8)
  | .tilecfg_palette => (BitVec 8)
  | .IA32_PASID => (BitVec 64)
  | .umonitor_armed => Bool
  | .xsave_comp_align => (Vector Bool 19)
  | .xsave_comp_offset => (Vector (BitVec 32) 19)
  | .xsave_comp_size => (Vector (BitVec 32) 19)
  | .MXCSR_MASK => (BitVec 32)
  | .has_misalignsse => Bool
  | .has_sse4a => Bool
  | .has_ptwrite => Bool
  | .has_smap => Bool
  | .has_invpcid => Bool
  | .has_waitpkg => Bool
  | .has_serialize => Bool
  | .has_tsxldtrk => Bool
  | .has_cldemote => Bool
  | .has_clwb => Bool
  | .has_monitorx => Bool
  | .has_clzero => Bool
  | .has_clflushopt => Bool
  | .has_prefetchw => Bool
  | .has_amx_bf16 => Bool
  | .has_amx_int8 => Bool
  | .has_amx_tile => Bool
  | .has_vmx => Bool
  | .has_pcid => Bool
  | .has_la57 => Bool
  | .has_avx512_bf16 => Bool
  | .has_avx512_fp16 => Bool
  | .has_xfd => Bool
  | .has_xsaves => Bool
  | .has_xgetbv1 => Bool
  | .has_xsavec => Bool
  | .has_xsaveopt => Bool
  | .has_avx512_vp2intersect => Bool
  | .has_avx512_vpopcntdq => Bool
  | .has_avx512_bitalg => Bool
  | .has_avx512_vnni => Bool
  | .has_avx512_vbmi2 => Bool
  | .has_avx512_vbmi => Bool
  | .has_avx512vl => Bool
  | .has_avx512bw => Bool
  | .has_avx512cd => Bool
  | .has_avx512er => Bool
  | .has_avx512pf => Bool
  | .has_avx512_ifma => Bool
  | .has_avx512dq => Bool
  | .has_avx512f => Bool
  | .has_xsave => Bool
  | .has_enqcmd => Bool
  | .has_movdir64b => Bool
  | .has_movdiri => Bool
  | .has_rdpid => Bool
  | .has_rdtscp => Bool
  | .has_fsgsbase => Bool
  | .has_rdseed => Bool
  | .has_rdrand => Bool
  | .has_sha => Bool
  | .has_adx => Bool
  | .has_movbe => Bool
  | .has_f16c => Bool
  | .has_avx_vnni => Bool
  | .has_cmpccxadd => Bool
  | .has_gfni => Bool
  | .has_vaes => Bool
  | .has_vpclmulqdq => Bool
  | .has_pclmulqdq => Bool
  | .has_aesni => Bool
  | .has_fma => Bool
  | .has_bmi2 => Bool
  | .has_bmi1 => Bool
  | .has_lzcnt => Bool
  | .has_altmovcr8 => Bool
  | .has_popcnt => Bool
  | .has_cx16 => Bool
  | .has_sse4_2 => Bool
  | .has_sse4_1 => Bool
  | .has_ssse3 => Bool
  | .has_sse3 => Bool
  | .XSTATE_RESTORED => (BitVec 64)
  | .XCR0_SUPPORTED => (BitVec 64)
  | .XCR0 => (BitVec 64)
  | .efer_guest_controls => (BitVec 64)
  | .rep_keep_flags => Bool
  | .rep_trap_rf => Bool
  | .nmi_blocked => Bool
  | .nmi_pending => Bool
  | .sti_shadow => Nat
  | .ss_shadow => Nat
  | .db_exit_qual => (BitVec 64)
  | .db_prev_dr7 => (BitVec 64)
  | .db_prev_dr6 => (BitVec 64)
  | .vectoring_len => (BitVec 32)
  | .vectoring_err => (BitVec 32)
  | .vmx_mtf_pending => Bool
  | .vectoring_info => (BitVec 32)
  | .next_event_injected => Bool
  | .next_event_type => (Option (BitVec 3))
  | .event_delivered => Bool
  | .rtm_force_abort => Bool
  | .dr6_writable_extra => (BitVec 64)
  | .DR6 => (BitVec 64)
  | .CR8 => (BitVec 4)
  | .mem_window => (BitVec 2048)
  | .Final_result => (BitVec 128)
  | .insn_buf => (BitVec 120)
  | .insn_start => (BitVec 64)
  | .TR_type => (BitVec 4)
  | .TR_limit => (BitVec 32)
  | .TR_base => (BitVec 64)
  | .TR => (BitVec 16)
  | .LDTR_valid => Bool
  | .LDTR_limit => (BitVec 32)
  | .LDTR_base => (BitVec 64)
  | .LDTR => (BitVec 16)
  | .IDTR_limit => (BitVec 16)
  | .IDTR_base => (BitVec 64)
  | .GDTR_limit => (BitVec 16)
  | .GDTR_base => (BitVec 64)
  | .KERNEL_GS_BASE => (BitVec 64)
  | .SegReg => (Vector (BitVec 16) 6)
  | .KREG => (Vector (BitVec 64) 8)
  | .ZMM => (Vector (BitVec 512) 32)
  | .has_rstr_fp_err_ptrs => Bool
  | .has_fcs_fds_deprecation => Bool
  | .has_fdp_excptn_only => Bool
  | .x87_mmx_last => Bool
  | .x87_fds => (BitVec 16)
  | .x87_fdp => (BitVec 64)
  | .x87_fop => (BitVec 11)
  | .x87_fcs => (BitVec 16)
  | .x87_fip => (BitVec 64)
  | .x87_tw => (BitVec 16)
  | .x87_sw => (BitVec 16)
  | .x87_ST => (Vector (BitVec 80) 8)
  | .kvm_guest => Bool
  | .cpuid_brand => (BitVec 384)
  | .cpuid_leaf16 => (BitVec 128)
  | .cpuid_leaf15 => (BitVec 128)
  | .cpuid_leaf4 => (BitVec 128)
  | .cpuid_leaf2 => (BitVec 128)
  | .cpuid_leaf1_ebx => (BitVec 32)
  | .cpuid_signature => (BitVec 32)
  | .cpuid_vendor_id => (BitVec 96)
  | .cpu_vm86_iret_limit_gp => Bool
  | .cpu_null_selector_keeps_base => Bool
  | .cpu_vpextrd_w1_ud => Bool
  | .cpu_vex_em_ud => Bool
  | .repe_cmpsb_source_first => Bool
  | .vendor => Vendor
  | .rip_rel_mask => (BitVec 64)
  | .rip_rel_disp => (BitVec 64)
  | .decode_pos => (BitVec 64)
  | .rip_rel_pending => Bool
  | .SegCache => (Vector SegDescCache 6)
  | .pending_dbp => (BitVec 4)
  | .open_dbp => (BitVec 4)
  | .DR7 => (BitVec 64)
  | .DR3 => (BitVec 64)
  | .DR2 => (BitVec 64)
  | .DR1 => (BitVec 64)
  | .DR0 => (BitVec 64)
  | .locked_insn => Bool
  | .pae_pdptes => (Option (BitVec 256))
  | .has_page1gb => Bool
  | .ptc_always => Bool
  | .system_mode => Bool
  | .a20_enabled => Bool
  | .in_vmx_non_root => Bool
  | .vmcs => VMCS_data
  | .ept_active => Bool
  | .ptc => (List ptc_entry)
  | .ptc_speculating => Bool
  | .pf_prev_cr2 => (BitVec 64)
  | .CR2 => (BitVec 64)
  | .CR3 => (BitVec 64)
  | .EFER => (BitVec 64)
  | .CR4 => (BitVec 64)
  | .CR0 => (BitVec 64)
  | .GPR => (Vector (BitVec 64) 16)
  | .cur_cpl => Nat
  | .cur_mode => ProcessorMode
  | .next_rip => (Option (BitVec 64))
  | .RIP => (BitVec 64)
  | .x87_fp_pending => (BitVec 7)
  | .x87_cw => (BitVec 16)
  | .simd_fp_pending => (BitVec 6)
  | .MXCSR => (BitVec 32)

def acc_is_atomic_rmw (acc : x86_mem_acc) : Bool :=
  acc.locked

def acc_is_exclusive (acc : x86_mem_acc) : Bool :=
  acc.locked

def acc_is_explicit (acc : x86_mem_acc) : Bool :=
  (acc.access_type == AT_data)

def acc_is_ifetch (acc : x86_mem_acc) : Bool :=
  (acc.access_type == AT_ifetch)

def acc_is_rel_acq_rcpc (acc : x86_mem_acc) : Bool :=
  false

def acc_is_rel_acq_rcsc (acc : x86_mem_acc) : Bool :=
  (acc.access_type == AT_data)

def acc_is_relaxed (acc : x86_mem_acc) : Bool :=
  false

def acc_is_standalone (acc : x86_mem_acc) : Bool :=
  (! acc.locked)

def acc_is_ttw (acc : x86_mem_acc) : Bool :=
  (acc.access_type == AT_ttw)

@[reducible]
instance : Arch where
  addr_size := 64
  addr_space := Unit
  CHERI := false
  cap_size_log := 0
  register := Register
  register_type := RegisterType
  mem_acc := x86_mem_acc
  mem_acc_is_explicit := acc_is_explicit
  mem_acc_is_ifetch := acc_is_ifetch
  mem_acc_is_ttw := acc_is_ttw
  mem_acc_is_relaxed := acc_is_relaxed
  mem_acc_is_rel_acq_rcpc := acc_is_rel_acq_rcpc
  mem_acc_is_rel_acq_rcsc := acc_is_rel_acq_rcsc
  mem_acc_is_standalone := acc_is_standalone
  mem_acc_is_exclusive := acc_is_exclusive
  mem_acc_is_atomic_rmw := acc_is_atomic_rmw
  trans_start := Unit
  trans_end := Unit
  abort := Unit
  barrier := x86_barrier_event
  cache_op := Unit
  tlbi := Unit
  exn := Unit
  sys_reg_id := Unit

abbrev SailM := PreSailM exception
abbrev SailME := PreSailME exception



instance : Inhabited (RegisterRef ExceptionClass) where
  default := .Reg delivering_exc_class
instance : Inhabited (RegisterRef ProcessorMode) where
  default := .Reg cur_mode
instance : Inhabited (RegisterRef SmmDescriptorState) where
  default := .Reg smm_descriptors
instance : Inhabited (RegisterRef SystemState) where
  default := .Reg system_state
instance : Inhabited (RegisterRef VMCS_data) where
  default := .Reg vmcs
instance : Inhabited (RegisterRef Vendor) where
  default := .Reg vendor
instance : Inhabited (RegisterRef (BitVec 1)) where
  default := .Reg CF
instance : Inhabited (RegisterRef (BitVec 11)) where
  default := .Reg x87_fop
instance : Inhabited (RegisterRef (BitVec 120)) where
  default := .Reg insn_buf
instance : Inhabited (RegisterRef (BitVec 128)) where
  default := .Reg cpuid_leaf2
instance : Inhabited (RegisterRef (BitVec 16)) where
  default := .Reg x87_cw
instance : Inhabited (RegisterRef (BitVec 2)) where
  default := .Reg IOPL
instance : Inhabited (RegisterRef (BitVec 2048)) where
  default := .Reg mem_window
instance : Inhabited (RegisterRef (BitVec 32)) where
  default := .Reg MXCSR
instance : Inhabited (RegisterRef (BitVec 384)) where
  default := .Reg cpuid_brand
instance : Inhabited (RegisterRef (BitVec 4)) where
  default := .Reg open_dbp
instance : Inhabited (RegisterRef (BitVec 6)) where
  default := .Reg simd_fp_pending
instance : Inhabited (RegisterRef (BitVec 64)) where
  default := .Reg RIP
instance : Inhabited (RegisterRef (BitVec 7)) where
  default := .Reg x87_fp_pending
instance : Inhabited (RegisterRef (BitVec 8)) where
  default := .Reg tilecfg_palette
instance : Inhabited (RegisterRef (BitVec 96)) where
  default := .Reg cpuid_vendor_id
instance : Inhabited (RegisterRef Bool) where
  default := .Reg ptc_speculating
instance : Inhabited (RegisterRef (List ptc_entry)) where
  default := .Reg ptc
instance : Inhabited (RegisterRef (Option (BitVec 256))) where
  default := .Reg pae_pdptes
instance : Inhabited (RegisterRef (Option (BitVec 3))) where
  default := .Reg next_event_type
instance : Inhabited (RegisterRef (Option (BitVec 64))) where
  default := .Reg next_rip
instance : Inhabited (RegisterRef Nat) where
  default := .Reg ss_shadow
instance : Inhabited (RegisterRef Nat) where
  default := .Reg fault_vector
instance : Inhabited (RegisterRef Nat) where
  default := .Reg cur_cpl
instance : Inhabited (RegisterRef (Vector (BitVec 512) 128)) where
  default := .Reg TMM
instance : Inhabited (RegisterRef (Vector (BitVec 64) 16)) where
  default := .Reg GPR
instance : Inhabited (RegisterRef (Vector (BitVec 32) 19)) where
  default := .Reg xsave_comp_size
instance : Inhabited (RegisterRef (Vector Bool 19)) where
  default := .Reg xsave_comp_align
instance : Inhabited (RegisterRef (Vector (BitVec 512) 32)) where
  default := .Reg ZMM
instance : Inhabited (RegisterRef (Vector VMCS_data 4)) where
  default := .Reg vmcs_slot_data
instance : Inhabited (RegisterRef (Vector (Option (BitVec 64)) 4)) where
  default := .Reg vmcs_slot_pa
instance : Inhabited (RegisterRef (Vector SegDescCache 6)) where
  default := .Reg SegCache
instance : Inhabited (RegisterRef (Vector (BitVec 16) 6)) where
  default := .Reg SegReg
instance : Inhabited (RegisterRef (Vector (BitVec 8) 792)) where
  default := .Reg vmcs_format_key
instance : Inhabited (RegisterRef (Vector (BitVec 16) 8)) where
  default := .Reg tilecfg_colsb
instance : Inhabited (RegisterRef (Vector (BitVec 64) 8)) where
  default := .Reg KREG
instance : Inhabited (RegisterRef (Vector (BitVec 8) 8)) where
  default := .Reg tilecfg_rows
instance : Inhabited (RegisterRef (Vector (BitVec 80) 8)) where
  default := .Reg x87_ST