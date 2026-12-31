import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.VmxTypes
import X86S.Regs
import X86S.MemInterface
import X86S.Rflags
import X86S.Exceptions
import X86S.Paging
import X86S.Mem
import X86S.Operands
import X86S.Branchless
import X86S.InsnPrefixes
import X86S.InsnModrm
import X86S.Smm
import X86S.Vmx
import X86S.InsnVmx
import X86S.InsnSseInt
import X86S.InsnXsave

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

/-- Type quantifiers: k_ex1350372_ : Bool -/
def dr6_after_db (icebp : Bool) : SailM (BitVec 64) := do
  let mask ← (( do
    if ((← readReg kvm_guest) : Bool)
    then (pure 0x0000000000010800#64)
    else
      (if (icebp : Bool)
      then (pure (zeros (n := 64)))
      else (pure 0x0000000000010000#64)) ) : SailM qword )
  (pure ((← readReg DR6) ||| ((← readReg dr6_writable_extra) &&& mask)))

def general_detect_check (_ : Unit) : SailM Unit := do
  if (((BitVec.access (← readReg DR7) 13) == 1#1) : Bool)
  then
    (do
      writeReg db_prev_dr6 (← readReg DR6)
      writeReg db_prev_dr7 (← readReg DR7)
      writeReg db_exit_qual 0x0000000000002000#64
      writeReg DR7 (BitVec.update (← readReg DR7) 13 0#1)
      writeReg DR6 (((← (dr6_after_db false)) &&& 0xFFFFFFFFFFFFFFF0#64) ||| 0x0000000000002000#64)
      writeReg RF (bool_to_bit (! (← readReg kvm_guest)))
      sailThrow ((Fault (EXN_DB, 0x00000000#32))))
  else (pure ())

def altmovcr8_enabled (_ : Unit) : SailM Bool := do
  (pure (((← readReg vendor) == Vendor_AMD) && (← readReg has_altmovcr8)))

/-- Type quantifiers: k_ex1350373_ : Bool -/
def check_lock_rm (pfx : Prefixes) (dest : RM) (read_only : Bool) : SailM Unit := do
  if (pfx.has_lock : Bool)
  then
    (do
      match dest with
      | .RM_reg _ => (raise_UD ())
      | .RM_mem _ =>
        (do
          if (read_only : Bool)
          then (raise_UD ())
          else (pure ())))
  else (pure ())

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_xadd (dst : GPRRef) (src : GPRRef) (os : Nat) : SailM Unit := do
  let a ← do (read_gpr_ref (os := os) dst)
  let b ← do (read_gpr_ref (os := os) src)
  (update_flags_add (a + b) a b)
  (write_gpr_ref (os := os) src a)
  (write_gpr_ref (os := os) dst (a + b))

def read_query_selector (src : RM) : SailM (BitVec 16) := do
  match src with
  | .RM_reg reg => (read_gpr_ref (os := 16) reg)
  | .RM_mem m =>
    (do
      let addr ← do (seg_linear m 2)
      (check_operand_ac addr 0x1#4)
      (read_mem_data (n := 16) addr))

def desc_privilege_ok (desc_hi : (BitVec 32)) (selector : (BitVec 16)) : SailM Bool := do
  let s_bit : (BitVec 1) := (BitVec.access desc_hi 12)
  let is_conforming : Bool :=
    ((s_bit == 1#1) && (((BitVec.access desc_hi 11) == 1#1) && ((BitVec.access desc_hi 10) == 1#1)))
  let dpl : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb desc_hi 14 13))
  let rpl : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb selector 1 0))
  (pure (is_conforming || (← do
        (pure (((← readReg cur_cpl) ≤b dpl) && (rpl ≤b dpl))))))

/-- Type quantifiers: k_ex1350375_ : Bool -/
def query_descriptor_valid (sel : (BitVec 16)) (hi : (BitVec 32)) (lar : Bool) : SailM Bool := do
  let typ := (Sail.BitVec.extractLsb hi 11 8)
  let mask ← (( do
    if (((← readReg cur_mode) == ProtectedMode) : Bool)
    then
      (if (lar : Bool)
      then (pure 0x1A3E#16)
      else (pure 0x0A0E#16))
    else
      (if (lar : Bool)
      then (pure 0x1A04#16)
      else (pure 0x0A04#16)) ) : SailM word )
  let valid ← do
    (pure (((BitVec.access hi 12) ||| (BitVec.access mask (BitVec.toNatInt typ))) &&& (bool_to_bit
          (← (desc_privilege_ok hi sel)))))
  let compat ← do (pure (bool_to_bit ((← readReg cur_mode) == CompatibilityMode)))
  let check_hi ← do
    (pure ((bool_to_bit ((← readReg cur_mode) == LongMode)) ||| (compat &&& (bool_to_bit
            (typ == 0xC#4)))))
  let pair ← do
    (pure (check_hi ||| (compat &&& (bool_to_bit ((← readReg vendor) == Vendor_AMD)))))
  let fits ← do
    (pure ((BitVec.access hi 12) ||| ((Complement.complement pair) ||| (bool_to_bit
            (← (descriptor_bytes_in_bounds sel 16))))))
  if (((valid &&& (fits &&& ((Complement.complement (BitVec.access hi 12)) &&& pair))) == 1#1) : Bool)
  then
    (do
      let ext ← do (read_descriptor_entry (BitVec.addInt (← (descriptor_address sel)) 8))
      (pure ((check_hi == 0#1) || ((Sail.BitVec.extractLsb ext 44 40) == 0b00000#5))))
  else (pure ((valid &&& fits) == 1#1))

def canonical_cpu_address (base : (BitVec 64)) : SailM Bool := do
  if ((← readReg has_la57) : Bool)
  then
    (pure (((Sail.BitVec.extractLsb base 63 56) == (zeros (n := ((63 -i 56) +i 1)))) || ((Sail.BitVec.extractLsb
            base 63 56) == (ones (n := ((63 -i 56) +i 1))))))
  else
    (pure (((Sail.BitVec.extractLsb base 63 47) == (zeros (n := ((63 -i 47) +i 1)))) || ((Sail.BitVec.extractLsb
            base 63 47) == (ones (n := ((63 -i 47) +i 1))))))

/-- Type quantifiers: k_ex1350376_ : Bool -/
def load_system_descriptor (sel : (BitVec 16)) (task : Bool) : SailM Unit := do
  if (((Sail.BitVec.extractLsb sel 15 2) == (zeros (n := ((15 -i 2) +i 1)))) : Bool)
  then
    (do
      if (task : Bool)
      then (raise_GP0 ())
      else (pure ())
      writeReg LDTR sel
      writeReg LDTR_valid false)
  else
    (do
      let err := (selector_error_code sel)
      let early_size ← (( do
        if ((task && (((← readReg cur_mode) == LongMode) && ((← readReg vendor) == Vendor_Intel))) : Bool)
        then (pure 16)
        else (pure 8) ) : SailM Int )
      if ((((BitVec.access sel 2) == 1#1) || (! (← (descriptor_bytes_in_bounds sel early_size)))) : Bool)
      then (raise_GP err)
      else (pure ())
      let addr ← do (descriptor_address sel)
      let raw ← do (read_descriptor_entry addr)
      let early_upper ← (( do
        if ((early_size == 16) : Bool)
        then (read_descriptor_entry (BitVec.addInt addr 8))
        else (pure (zeros (n := 64))) ) : SailM qword )
      let desc :=
        (parse_seg_descriptor (Sail.BitVec.extractLsb raw 31 0) (Sail.BitVec.extractLsb raw 63 32))
      let valid_type ← (( do
        if (task : Bool)
        then
          (pure ((desc.seg_type == 0x9#4) || (((← readReg cur_mode) == ProtectedMode) && (desc.seg_type == 0x1#4))))
        else (pure (desc.seg_type == 0x2#4)) ) : SailM Bool )
      if (((desc.seg_s == 1#1) || (! valid_type)) : Bool)
      then (raise_GP err)
      else (pure ())
      if ((desc.seg_present == 0#1) : Bool)
      then sailThrow ((Fault (EXN_NP, err)))
      else (pure ())
      let base ← (( do
        if (((← readReg cur_mode) == LongMode) : Bool)
        then
          (do
            if ((! (← (descriptor_bytes_in_bounds sel 16))) : Bool)
            then (raise_GP err)
            else (pure ())
            let upper ← do
              if ((early_size == 16) : Bool)
              then (pure early_upper)
              else (read_descriptor_entry (BitVec.addInt addr 8))
            let base :=
              ((Sail.BitVec.extractLsb upper 31 0) +++ (Sail.BitVec.extractLsb desc.seg_base 31 0))
            if ((((Sail.BitVec.extractLsb upper 44 40) != 0b00000#5) || (! (← (canonical_cpu_address
                       base)))) : Bool)
            then (raise_GP err)
            else (pure ())
            (pure base))
        else (pure desc.seg_base) ) : SailM qword )
      if (task : Bool)
      then
        (do
          (write_descriptor_access addr 0x02#8)
          writeReg TR sel
          writeReg TR_base base
          writeReg TR_limit desc.seg_limit
          writeReg TR_type (desc.seg_type ||| 0x2#4))
      else
        (do
          writeReg LDTR sel
          writeReg LDTR_base base
          writeReg LDTR_limit desc.seg_limit
          writeReg LDTR_valid true))

def cpuid_basic_edx (_ : Unit) : SailM (BitVec 32) := do
  let edx : dword := 0x078BF9FF#32
  (pure (BitVec.update edx 9 (BitVec.access (← (__rdmsr 0x0000001B#32)) 11)))

def cpuid_regs (v : (BitVec 128)) : ((BitVec 32) × (BitVec 32) × (BitVec 32) × (BitVec 32)) :=
  ((Sail.BitVec.extractLsb v 31 0), (Sail.BitVec.extractLsb v 63 32), (Sail.BitVec.extractLsb v 95
    64), (Sail.BitVec.extractLsb v 127 96))

def cpuid (leaf : (BitVec 32)) (subleaf : (BitVec 32)) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 32) × (BitVec 32)) := do
  let max_basic ← (( do
    if ((← readReg has_amx_tile) : Bool)
    then (pure 0x0000001E#32)
    else (pure 0x00000016#32) ) : SailM dword )
  let limited ← do
    (pure ((bool_to_bit ((← readReg vendor) == Vendor_Intel)) &&& (BitVec.access
          (← (__rdmsr 0x000001A0#32)) 22)))
  let max_basic := (blend max_basic 0x00000002#32 limited)
  let max_extended : dword := 0x80000008#32
  let limit := (blend max_basic max_extended (BitVec.access leaf 31))
  let fallback ← do
    (pure ((bool_to_bit ((← readReg vendor) == Vendor_Intel)) &&& ((is_ne
            (Sail.BitVec.extractLsb leaf 31 28) 0x4#4) &&& (is_gt_u leaf limit))))
  let leaf_val : Nat := (BitVec.toNatInt (blend leaf max_basic fallback))
  let sub_val : Nat := (BitVec.toNatInt subleaf)
  match leaf_val with
  | 0 =>
    (pure (max_basic, (Sail.BitVec.extractLsb (← readReg cpuid_vendor_id) 31 0), (Sail.BitVec.extractLsb
        (← readReg cpuid_vendor_id) 63 32), (Sail.BitVec.extractLsb (← readReg cpuid_vendor_id)
        95 64)))
  | 1 =>
    (do
      let eax ← (( do readReg cpuid_signature ) : SailM dword )
      let ebx ← (( do readReg cpuid_leaf1_ebx ) : SailM dword )
      let ecx : dword := 0x00000000#32
      let ecx ← (( do
        if ((← readReg has_sse3) : Bool)
        then (pure (ecx ||| 0x00000001#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_pclmulqdq) : Bool)
        then (pure (ecx ||| 0x00000002#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_vmx) : Bool)
        then (pure (ecx ||| 0x00000020#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_ssse3) : Bool)
        then (pure (ecx ||| 0x00000200#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_fma) : Bool)
        then (pure (ecx ||| 0x00001000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_cx16) : Bool)
        then (pure (ecx ||| 0x00002000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_pcid) : Bool)
        then (pure (ecx ||| 0x00020000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_sse4_1) : Bool)
        then (pure (ecx ||| 0x00080000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_sse4_2) : Bool)
        then (pure (ecx ||| 0x00100000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_movbe) : Bool)
        then (pure (ecx ||| 0x00400000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_popcnt) : Bool)
        then (pure (ecx ||| 0x00800000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_aesni) : Bool)
        then (pure (ecx ||| 0x02000000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_xsave) : Bool)
        then (pure (ecx ||| 0x04000000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if (((BitVec.access (← readReg CR4) 18) == 1#1) : Bool)
        then (pure (ecx ||| 0x08000000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (pure (BitVec.update ecx 28 (BitVec.access (← readReg XCR0_SUPPORTED) 2)))
      let ecx ← (( do
        if ((← readReg has_f16c) : Bool)
        then (pure (ecx ||| 0x20000000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_rdrand) : Bool)
        then (pure (ecx ||| 0x40000000#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      (pure (eax, ebx, ecx, (← (cpuid_basic_edx ())))))
  | 2 => (pure (cpuid_regs (← readReg cpuid_leaf2)))
  | 4 => (pure (cpuid_regs (← readReg cpuid_leaf4)))
  | 5 =>
    (do
      if ((← readReg has_monitorx) : Bool)
      then (pure (0x00000040#32, 0x00000040#32, 0x00000003#32, 0x00000011#32))
      else (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32)))
  | 7 =>
    (do
      if ((sub_val == 0) : Bool)
      then
        (do
          let ebx : dword := 0x00000000#32
          let ebx : dword := (ebx ||| 0x00000200#32)
          let ebx ← (( do
            if ((← readReg has_bmi1) : Bool)
            then (pure (ebx ||| 0x00000008#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (pure (BitVec.update ebx 5 (BitVec.access (← readReg XCR0_SUPPORTED) 2)))
          let ebx ← (( do
            if ((← readReg has_bmi2) : Bool)
            then (pure (ebx ||| 0x00000100#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_invpcid) : Bool)
            then (pure (ebx ||| 0x00000400#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_avx512f) : Bool)
            then (pure (ebx ||| 0x00010000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_avx512dq) : Bool)
            then (pure (ebx ||| 0x00020000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_avx512_ifma) : Bool)
            then (pure (ebx ||| 0x00200000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_avx512pf) : Bool)
            then (pure (ebx ||| 0x04000000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_avx512er) : Bool)
            then (pure (ebx ||| 0x08000000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_avx512cd) : Bool)
            then (pure (ebx ||| 0x10000000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_avx512bw) : Bool)
            then (pure (ebx ||| 0x40000000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_avx512vl) : Bool)
            then (pure (ebx ||| 0x80000000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_rdseed) : Bool)
            then (pure (ebx ||| 0x00040000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_adx) : Bool)
            then (pure (ebx ||| 0x00080000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_smap) : Bool)
            then (pure (ebx ||| 0x00100000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_clflushopt) : Bool)
            then (pure (ebx ||| 0x00800000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_clwb) : Bool)
            then (pure (ebx ||| 0x01000000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_ptwrite) : Bool)
            then (pure (ebx ||| 0x02000000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_sha) : Bool)
            then (pure (ebx ||| 0x20000000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (pure (BitVec.update ebx 0 (bool_to_bit (← readReg has_fsgsbase))))
          let ebx ← (( do
            if ((← readReg has_fdp_excptn_only) : Bool)
            then (pure (ebx ||| 0x00000040#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if ((← readReg has_fcs_fds_deprecation) : Bool)
            then (pure (ebx ||| 0x00002000#32))
            else (pure ebx) ) : SailM (BitVec 32) )
          let ecx : dword := 0x00000000#32
          let ecx ← (( do
            if ((← readReg has_avx512_vbmi) : Bool)
            then (pure (ecx ||| 0x00000002#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_avx512_vbmi2) : Bool)
            then (pure (ecx ||| 0x00000040#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_avx512_vnni) : Bool)
            then (pure (ecx ||| 0x00000800#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_avx512_bitalg) : Bool)
            then (pure (ecx ||| 0x00001000#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_avx512_vpopcntdq) : Bool)
            then (pure (ecx ||| 0x00004000#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_waitpkg) : Bool)
            then (pure (ecx ||| 0x00000020#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_gfni) : Bool)
            then (pure (ecx ||| 0x00000100#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_vaes) : Bool)
            then (pure (ecx ||| 0x00000200#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_vpclmulqdq) : Bool)
            then (pure (ecx ||| 0x00000400#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_la57) : Bool)
            then (pure (ecx ||| 0x00010000#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_rdpid) : Bool)
            then (pure (ecx ||| 0x00400000#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_cldemote) : Bool)
            then (pure (ecx ||| 0x02000000#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_movdiri) : Bool)
            then (pure (ecx ||| 0x08000000#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_movdir64b) : Bool)
            then (pure (ecx ||| 0x10000000#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let ecx ← (( do
            if ((← readReg has_enqcmd) : Bool)
            then (pure (ecx ||| 0x20000000#32))
            else (pure ecx) ) : SailM (BitVec 32) )
          let edx : dword := 0x00000000#32
          let edx ← (( do
            if ((← readReg has_avx512_vp2intersect) : Bool)
            then (pure (edx ||| 0x00000100#32))
            else (pure edx) ) : SailM (BitVec 32) )
          let edx ← (( do
            if ((← readReg has_tsxldtrk) : Bool)
            then (pure (edx ||| 0x00010000#32))
            else (pure edx) ) : SailM (BitVec 32) )
          let edx ← (( do
            if ((← readReg has_serialize) : Bool)
            then (pure (edx ||| 0x00004000#32))
            else (pure edx) ) : SailM (BitVec 32) )
          let edx ← (( do
            if ((← readReg has_avx512_fp16) : Bool)
            then (pure (edx ||| 0x00800000#32))
            else (pure edx) ) : SailM (BitVec 32) )
          let edx ← (( do
            if ((← readReg has_amx_bf16) : Bool)
            then (pure (edx ||| 0x00400000#32))
            else (pure edx) ) : SailM (BitVec 32) )
          let edx ← (( do
            if ((← readReg has_amx_tile) : Bool)
            then (pure (edx ||| 0x01000000#32))
            else (pure edx) ) : SailM (BitVec 32) )
          let edx ← (( do
            if ((← readReg has_amx_int8) : Bool)
            then (pure (edx ||| 0x02000000#32))
            else (pure edx) ) : SailM (BitVec 32) )
          let max_sub ← (( do
            if (((← readReg has_avx_vnni) || ((← readReg has_avx512_bf16) || (← readReg has_cmpccxadd))) : Bool)
            then (pure 0x00000001#32)
            else (pure 0x00000000#32) ) : SailM dword )
          (pure (max_sub, ebx, ecx, edx)))
      else
        (do
          if ((sub_val == 1) : Bool)
          then
            (do
              let eax : dword := 0x00000000#32
              let eax ← (( do
                if ((← readReg has_avx_vnni) : Bool)
                then (pure (eax ||| 0x00000010#32))
                else (pure eax) ) : SailM (BitVec 32) )
              let eax ← (( do
                if ((← readReg has_avx512_bf16) : Bool)
                then (pure (eax ||| 0x00000020#32))
                else (pure eax) ) : SailM (BitVec 32) )
              let eax ← (( do
                if ((← readReg has_cmpccxadd) : Bool)
                then (pure (eax ||| 0x00000080#32))
                else (pure eax) ) : SailM (BitVec 32) )
              (pure (eax, 0x00000000#32, 0x00000000#32, 0x00000000#32)))
          else (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32))))
  | 13 =>
    (do
      match ((← readReg has_xsave), sub_val) with
      | (true, 0) =>
        (pure ((Sail.BitVec.extractLsb (← readReg XCR0_SUPPORTED) 31 0), (← (xsave_area_size_standard
              (← readReg XCR0))), (← (xsave_area_size_standard (← readReg XCR0_SUPPORTED))), (Sail.BitVec.extractLsb
            (← readReg XCR0_SUPPORTED) 63 32)))
      | (true, 1) =>
        (do
          let eax : dword := 0x00000000#32
          let eax ← (( do
            if ((← readReg has_xsaveopt) : Bool)
            then (pure (eax ||| 0x00000001#32))
            else (pure eax) ) : SailM (BitVec 32) )
          let eax ← (( do
            if ((← readReg has_xsavec) : Bool)
            then (pure (eax ||| 0x00000002#32))
            else (pure eax) ) : SailM (BitVec 32) )
          let eax ← (( do
            if ((← readReg has_xgetbv1) : Bool)
            then (pure (eax ||| 0x00000004#32))
            else (pure eax) ) : SailM (BitVec 32) )
          let eax ← (( do
            if ((← readReg has_xsaves) : Bool)
            then (pure (eax ||| 0x00000008#32))
            else (pure eax) ) : SailM (BitVec 32) )
          let eax ← (( do
            if ((← readReg has_xfd) : Bool)
            then (pure (eax ||| 0x00000010#32))
            else (pure eax) ) : SailM (BitVec 32) )
          let ebx ← (( do
            if (((← readReg has_xsavec) || (← readReg has_xsaves)) : Bool)
            then (xsave_area_size_compacted (← readReg XCR0))
            else (pure 0x00000000#32) ) : SailM dword )
          (pure (eax, ebx, 0x00000000#32, 0x00000000#32)))
      | (true, i) =>
        (do
          if (((2 ≤b i) && (i ≤b 18)) : Bool)
          then
            (do
              if (((BitVec.access (← readReg XCR0_SUPPORTED) i) == 1#1) : Bool)
              then
                (do
                  let ecx ← (( do
                    (pure ((← do
                          if ((GetElem?.getElem! (← readReg xsave_comp_align) i) : Bool)
                          then (pure 0x00000002#32)
                          else (pure 0x00000000#32)) ||| (← do
                          if (((BitVec.access (← (xfd_supported ())) i) == 1#1) : Bool)
                          then (pure 0x00000004#32)
                          else (pure 0x00000000#32)))) ) : SailM dword )
                  (pure ((GetElem?.getElem! (← readReg xsave_comp_size) i), (GetElem?.getElem!
                      (← readReg xsave_comp_offset) i), ecx, 0x00000000#32)))
              else (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32)))
          else (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32)))
      | _ => (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32)))
  | 29 =>
    (do
      match ((← readReg has_amx_tile), sub_val) with
      | (true, 0) => (pure (0x00000001#32, 0x00000000#32, 0x00000000#32, 0x00000000#32))
      | (true, 1) => (pure (0x04002000#32, 0x00080040#32, 0x00000010#32, 0x00000000#32))
      | _ => (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32)))
  | 30 =>
    (do
      if (((← readReg has_amx_tile) && (sub_val == 0)) : Bool)
      then (pure (0x00000000#32, 0x00004010#32, 0x00000000#32, 0x00000000#32))
      else (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32)))
  | 20 =>
    (do
      if (((← readReg has_ptwrite) && (sub_val == 0)) : Bool)
      then (pure (0x00000000#32, 0x00000010#32, 0x00000000#32, 0x00000000#32))
      else (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32)))
  | 21 => (pure (cpuid_regs (← readReg cpuid_leaf15)))
  | 22 => (pure (cpuid_regs (← readReg cpuid_leaf16)))
  | 2147483648 => (pure (max_extended, 0x00000000#32, 0x00000000#32, 0x00000000#32))
  | 2147483649 =>
    (do
      let ecx : dword := 0x00000001#32
      let ecx ← (pure (BitVec.update ecx 4 (bool_to_bit (← (altmovcr8_enabled ())))))
      let ecx ← (( do
        if ((← readReg has_lzcnt) : Bool)
        then (pure (ecx ||| 0x00000020#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_sse4a) : Bool)
        then (pure (ecx ||| 0x00000040#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_misalignsse) : Bool)
        then (pure (ecx ||| 0x00000080#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (( do
        if ((← readReg has_prefetchw) : Bool)
        then (pure (ecx ||| 0x00000100#32))
        else (pure ecx) ) : SailM (BitVec 32) )
      let ecx ← (pure (BitVec.update ecx 29 (bool_to_bit (← readReg has_monitorx))))
      let shared ← do
        (pure ((← (cpuid_basic_edx ())) &&& (0x0183F3FF#32 &&& (sign_extend (m := 32)
                (bool_to_bit ((← readReg vendor) == Vendor_AMD))))))
      let edx : dword := (shared ||| 0x20100000#32)
      let edx ← (pure (BitVec.update edx 26 (bool_to_bit (← readReg has_page1gb))))
      let edx ← (pure (BitVec.update edx 27 (bool_to_bit (← readReg has_rdtscp))))
      let edx ←
        (pure (BitVec.update edx 11
            ((bool_to_bit ((← readReg cur_mode) == LongMode)) ||| ((bool_to_bit
                  ((← readReg vendor) == Vendor_AMD)) ||| (bool_to_bit (← readReg kvm_guest))))))
      (pure (0x00000000#32, 0x00000000#32, ecx, edx)))
  | 2147483650 => (pure (cpuid_regs (Sail.BitVec.extractLsb (← readReg cpuid_brand) 127 0)))
  | 2147483651 => (pure (cpuid_regs (Sail.BitVec.extractLsb (← readReg cpuid_brand) 255 128)))
  | 2147483652 => (pure (cpuid_regs (Sail.BitVec.extractLsb (← readReg cpuid_brand) 383 256)))
  | 2147483655 => (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000100#32))
  | 2147483656 =>
    (do
      let virt_bits ← (( do
        if ((← readReg has_la57) : Bool)
        then (pure 0x00003900#32)
        else (pure 0x00003000#32) ) : SailM dword )
      let ebx : dword := (zeros (n := 32))
      let ebx ← (pure (BitVec.update ebx 0 (bool_to_bit (← readReg has_clzero))))
      let ebx ← (pure (BitVec.update ebx 2 (bool_to_bit (← readReg has_rstr_fp_err_ptrs))))
      (pure ((virt_bits ||| (to_bits_truncate (l := 32) 39)), ebx, 0x00000000#32, 0x00000000#32)))
  | _ => (pure (0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def exec_shld {os : _} (d : (BitVec os)) (s : (BitVec os)) (count_raw : (BitVec 8)) : SailM (BitVec os) := do
  let count : Nat :=
    match os with
    | 64 => (Int.tmod (BitVec.toNatInt count_raw) 64)
    | _ => (Int.tmod (BitVec.toNatInt count_raw) 32)
  let count_bv : (BitVec 6) := (to_bits (l := 6) count)
  let old_CF ← do readReg CF
  let old_OF ← do readReg OF
  let old_SF ← do readReg SF
  let old_ZF ← do readReg ZF
  let old_PF ← do readReg PF
  let old_AF ← do readReg AF
  let clamped_bv : (BitVec 7) := (min_u (to_bits (l := 7) count) (to_bits (l := 7) os))
  let clamped : Nat := (BitVec.toNatInt clamped_bv)
  let cf_count := (clamped +i (BitVec.toNatInt (is_zero count_bv)))
  assert ((cf_count ≥b 1) && (cf_count ≤b os)) "insn_baseline.sail:477.39-477.40"
  let wide := (d +++ s)
  let shifted := (shiftl wide clamped)
  let r := (Sail.BitVec.extractLsb shifted ((os *i 2) -i 1) os)
  writeReg CF (BitVec.access wide ((os *i 2) -i cf_count))
  (update_SF_ZF_PF r)
  writeReg OF ((BitVec.access r (os -i 1)) ^^^ (BitVec.access d (os -i 1)))
  writeReg AF (← (undefined_bitvector 1))
  writeReg OF (blend (← (undefined_bitvector 1)) (← readReg OF) (is_eq count_bv 0b000001#6))
  let count_nz : (BitVec 1) := (is_nonzero count_bv)
  writeReg CF (blend old_CF (← readReg CF) count_nz)
  writeReg OF (blend old_OF (← readReg OF) count_nz)
  writeReg SF (blend old_SF (← readReg SF) count_nz)
  writeReg ZF (blend old_ZF (← readReg ZF) count_nz)
  writeReg PF (blend old_PF (← readReg PF) count_nz)
  writeReg AF (blend old_AF (← readReg AF) count_nz)
  let result : (BitVec os) := (blend d r count_nz)
  let count_gt_os : (BitVec 1) := (is_gt_u (to_bits (l := 7) count) (to_bits (l := 7) os))
  writeReg CF (blend (← readReg CF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg OF (blend (← readReg OF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg SF (blend (← readReg SF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg ZF (blend (← readReg ZF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg PF (blend (← readReg PF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg AF (blend (← readReg AF) (← (undefined_bitvector 1)) count_gt_os)
  (pure (blend result (← (undefined_bitvector os)) count_gt_os))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def exec_shrd {os : _} (d : (BitVec os)) (s : (BitVec os)) (count_raw : (BitVec 8)) : SailM (BitVec os) := do
  let count : Nat :=
    match os with
    | 64 => (Int.tmod (BitVec.toNatInt count_raw) 64)
    | _ => (Int.tmod (BitVec.toNatInt count_raw) 32)
  let count_bv : (BitVec 6) := (to_bits (l := 6) count)
  let old_CF ← do readReg CF
  let old_OF ← do readReg OF
  let old_SF ← do readReg SF
  let old_ZF ← do readReg ZF
  let old_PF ← do readReg PF
  let old_AF ← do readReg AF
  let clamped_bv : (BitVec 7) := (min_u (to_bits (l := 7) count) (to_bits (l := 7) os))
  let clamped : Nat := (BitVec.toNatInt clamped_bv)
  let cf_count := (clamped +i (BitVec.toNatInt (is_zero count_bv)))
  assert ((cf_count ≥b 1) && (cf_count ≤b 64)) "insn_baseline.sail:535.39-535.40"
  let wide := (s +++ d)
  let shifted := (shiftr wide clamped)
  let r := (Sail.BitVec.extractLsb shifted (os -i 1) 0)
  let d_ext : (BitVec 64) := (zero_extend (m := 64) d)
  writeReg CF (BitVec.access d_ext (cf_count -i 1))
  (update_SF_ZF_PF r)
  writeReg OF ((BitVec.access r (os -i 1)) ^^^ (BitVec.access d (os -i 1)))
  writeReg AF (← (undefined_bitvector 1))
  writeReg OF (blend (← (undefined_bitvector 1)) (← readReg OF) (is_eq count_bv 0b000001#6))
  let count_nz : (BitVec 1) := (is_nonzero count_bv)
  writeReg CF (blend old_CF (← readReg CF) count_nz)
  writeReg OF (blend old_OF (← readReg OF) count_nz)
  writeReg SF (blend old_SF (← readReg SF) count_nz)
  writeReg ZF (blend old_ZF (← readReg ZF) count_nz)
  writeReg PF (blend old_PF (← readReg PF) count_nz)
  writeReg AF (blend old_AF (← readReg AF) count_nz)
  let result : (BitVec os) := (blend d r count_nz)
  let count_gt_os : (BitVec 1) := (is_gt_u (to_bits (l := 7) count) (to_bits (l := 7) os))
  writeReg CF (blend (← readReg CF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg OF (blend (← readReg OF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg SF (blend (← readReg SF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg ZF (blend (← readReg ZF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg PF (blend (← readReg PF) (← (undefined_bitvector 1)) count_gt_os)
  writeReg AF (blend (← readReg AF) (← (undefined_bitvector 1)) count_gt_os)
  (pure (blend result (← (undefined_bitvector os)) count_gt_os))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def bt_adjust {os : _} (pfx : Prefixes) (rm : RM) (bit_idx : (BitVec os)) : SailM (RM × Nat) := do
  match rm with
  | .RM_reg _ =>
    (let bit_num : Nat := (Int.tmod (BitVec.toNatInt bit_idx) os)
    (pure (rm, bit_num)))
  | .RM_mem m =>
    (do
      let base_addr ← (( do (fixup_addr m.addr) ) : SailM qword )
      writeReg rip_rel_pending false
      let off := (BitVec.toInt bit_idx)
      let r := (Int.tmod off os)
      let q := (Int.tdiv off os)
      let r_bv : (BitVec 7) := (get_slice_int 7 r 0)
      let sign : Int := (Neg.neg (BitVec.toNatInt (BitVec.access r_bv 6)))
      let byte_disp : Int := ((q +i sign) *i (Int.tdiv os 8))
      let bit_num_int : Int := (r -i (sign *i os))
      let sum : qword := (base_addr + (get_slice_int 64 byte_disp 0))
      let new_addr ← (( do
        match (← (get_address_size pfx)) with
        | 16 => (pure (zero_extend (m := 64) (Sail.BitVec.extractLsb sum 15 0)))
        | 32 => (pure (zero_extend (m := 64) (Sail.BitVec.extractLsb sum 31 0)))
        | _ => (pure sum) ) : SailM qword )
      let bit_num : Nat := (BitVec.toNatInt (get_slice_int 6 bit_num_int 0))
      assert (bit_num <b os) "insn_baseline.sail:608.25-608.26"
      (pure ((RM_mem
          { seg := m.seg
            addr := new_addr }), bit_num)))

def check_waitpkg (_ : Unit) : SailM Unit := do
  if (((! (← readReg has_waitpkg)) || (← readReg in_vmx_non_root)) : Bool)
  then (raise_UD ())
  else (pure ())

/-- Type quantifiers: k_ex1350377_ : Bool -/
def exec_tpause_umwait (r : GPRRef) (is_umwait : Bool) : SailM Unit := do
  (check_waitpkg ())
  let ctl ← (( do (read_gpr_ref (os := 32) r) ) : SailM dword )
  if (((Sail.BitVec.extractLsb ctl 31 1) != (zeros (n := ((31 -i 1) +i 1)))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  if ((((BitVec.access (← readReg CR4) 2) == 1#1) && (← do
         (pure ((← readReg cur_cpl) != 0)))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let limit ← (( do
    (pure (zero_extend (m := 64)
        ((Sail.BitVec.extractLsb (← readReg IA32_UMWAIT_CONTROL) 31 2) +++ 0b00#2))) ) : SailM
    qword )
  let tsc ← (( do (pure ((← (__rdtsc ())) + (← (vmx_tsc_offset ())))) ) : SailM qword )
  let instr_deadline ← (( do
    (pure ((← (read_gpr (os := 32) RDX)) +++ (← (read_gpr (os := 32) RAX)))) ) : SailM qword )
  let rests ← (( do (pure ((! is_umwait) || (← readReg umonitor_armed))) ) : SailM Bool )
  let using_os_deadline : Bool :=
    ((limit != (zeros (n := 64))) && (zopz0zI_u (tsc + limit) instr_deadline))
  writeReg CF (blend 0#1 (← (undefined_bitvector 1)) (bool_to_bit (rests && using_os_deadline)))
  writeReg OF 0#1
  writeReg SF 0#1
  writeReg ZF 0#1
  writeReg AF 0#1
  writeReg PF 0#1
  if (is_umwait : Bool)
  then writeReg umonitor_armed false
  else (pure ())

def exec_umonitor (r : GPRRef) (pfx : Prefixes) : SailM Unit := do
  (check_waitpkg ())
  if ((! ((← readReg kvm_guest) && ((← readReg vendor) == Vendor_Intel))) : Bool)
  then
    (do
      let ea ← (( do
        match (← (get_address_size pfx)) with
        | 16 => (pure (zero_extend (m := 64) (← (read_gpr_ref (os := 16) r))))
        | 32 => (pure (zero_extend (m := 64) (← (read_gpr_ref (os := 32) r))))
        | _ => (read_gpr_ref (os := 64) r) ) : SailM qword )
      let _ ← (( do
        (read_mem_ref (n := 8)
          { seg := (resolve_seg pfx DS)
            addr := ea }) ) : SailM byte )
      (pure ()))
  else (pure ())
  writeReg umonitor_armed true

def es_dest64_paddr (pfx : Prefixes) (reg : GPRRef) : SailM (BitVec 64) := do
  writeReg rip_rel_pending false
  let asz ← do (get_address_size pfx)
  let offset ← (( do (pure (zero_extend (m := 64) (← (read_gpr_ref (os := asz) reg)))) ) : SailM
    qword )
  let dst : MemRef :=
    { seg := ES
      addr := offset }
  let lin ← (( do (seg_linear_write dst 64) ) : SailM qword )
  if (((Sail.BitVec.extractLsb lin 5 0) != 0b000000#6) : Bool)
  then (raise_GP0 ())
  else (pure ())
  (note_data_access lin 64 true)
  (translate_addr lin PT_Write)

def exec_movdir64b (pfx : Prefixes) : SailM Unit := do
  let (reg, src) ← do (fetch_modrm pfx)
  if ((! (← readReg has_movdir64b)) : Bool)
  then (raise_UD ())
  else (pure ())
  let data ← (( do (read_mem_rm (n := 512) src) ) : SailM zmmword )
  (phys_write_acc (n := 512) (← (acc_data ())) (← (es_dest64_paddr pfx reg)) data)

/-- Type quantifiers: k_ex1350378_ : Bool -/
def enqcmd_payload (supervisor : Bool) (data : (BitVec 512)) (pasid : (BitVec 64)) : (BitVec 512) :=
  if (supervisor : Bool)
  then data
  else
    ((Sail.BitVec.extractLsb data 511 32) +++ (0b000000000000#12 +++ (Sail.BitVec.extractLsb pasid
          19 0)))

/-- Type quantifiers: k_ex1350379_ : Bool -/
def exec_enqcmd (pfx : Prefixes) (supervisor : Bool) : SailM Unit := do
  let (reg, src) ← do (fetch_modrm pfx)
  if ((! (← readReg has_enqcmd)) : Bool)
  then (raise_UD ())
  else (pure ())
  let m ← (( do
    match src with
    | .RM_mem m => (pure m)
    | .RM_reg _ => (raise_UD ()) ) : SailM MemRef )
  if (supervisor : Bool)
  then
    (do
      if (((← readReg cur_cpl) != 0) : Bool)
      then (raise_GP0 ())
      else (pure ()))
  else
    (do
      if (((BitVec.access (← readReg IA32_PASID) 31) == 0#1) : Bool)
      then (raise_GP0 ())
      else (pure ()))
  let data ← (( do (read_mem_ref (n := 512) m) ) : SailM zmmword )
  if (supervisor : Bool)
  then
    (do
      if (((Sail.BitVec.extractLsb data 30 20) != (zeros (n := ((30 -i 20) +i 1)))) : Bool)
      then (raise_GP0 ())
      else (pure ()))
  else
    (do
      if (((Sail.BitVec.extractLsb data 31 0) != (zeros (n := ((31 -i 0) +i 1)))) : Bool)
      then (raise_GP0 ())
      else (pure ()))
  let _command ← do (pure (enqcmd_payload supervisor data (← readReg IA32_PASID)))
  let _ ← do (es_dest64_paddr pfx reg)
  writeReg CF 0#1
  writeReg PF 0#1
  writeReg AF 0#1
  writeReg ZF 1#1
  writeReg SF 0#1
  writeReg OF 0#1

def cache_line_access (m : MemRef) : SailM Unit := do
  let _ ← do (translate_addr (← (seg_linear_at m 0 1 Seg_Address)) PT_Read)
  (pure ())

/-- Type quantifiers: k_ex1350381_ : Bool, dpl : Nat, 0 ≤ dpl ∧ dpl ≤ 3 -/
def fast_call_code (dpl : Nat) (long : Bool) : SegDescCache :=
  { seg_base := 0x0000000000000000#64
    seg_limit := 0xFFFFFFFF#32
    seg_type := 0xB#4
    seg_s := 1#1
    seg_dpl := dpl
    seg_present := 1#1
    seg_db := if (long : Bool)
      then 0#1
      else 1#1
    seg_l := if (long : Bool)
      then 1#1
      else 0#1
    seg_g := 1#1 }

/-- Type quantifiers: dpl : Nat, 0 ≤ dpl ∧ dpl ≤ 3 -/
def fast_call_stack (dpl : Nat) : SegDescCache :=
  { seg_base := 0x0000000000000000#64
    seg_limit := 0xFFFFFFFF#32
    seg_type := 0x3#4
    seg_s := 1#1
    seg_dpl := dpl
    seg_present := 1#1
    seg_db := 1#1
    seg_l := 0#1
    seg_g := 1#1 }

def check_syscall_mode (_ : Unit) : SailM Unit := do
  if ((((BitVec.access (← readReg EFER) 0) != 1#1) || (((← readReg vendor) == Vendor_Intel) && (bne
           (← readReg cur_mode) LongMode))) : Bool)
  then (raise_UD ())
  else (pure ())

def exec_syscall (_ : Unit) : SailM Unit := do
  let star ← (( do readReg IA32_STAR ) : SailM qword )
  let flags ← do (read_rflags ())
  if (((BitVec.access (← readReg EFER) 10) == 1#1) : Bool)
  then
    (do
      let target ← (( do
        if (((← readReg cur_mode) == LongMode) : Bool)
        then readReg IA32_LSTAR
        else readReg IA32_CSTAR ) : SailM qword )
      (check_canonical_range CS target 1)
      (write_gpr (os := 64) RCX (← readReg decode_pos))
      (write_gpr (os := 64) R11 flags)
      let fmask ← (( do readReg IA32_FMASK ) : SailM qword )
      (write_rflags (flags &&& (Complement.complement fmask)))
      writeReg VIF ((← readReg VIF) &&& (Complement.complement (BitVec.access fmask 19)))
      writeReg VIP ((← readReg VIP) &&& (Complement.complement (BitVec.access fmask 20)))
      writeReg SegCache (vectorUpdate (← readReg SegCache) CS (fast_call_code 0 true))
      writeReg cur_mode LongMode
      writeReg next_rip (some target))
  else
    (do
      (write_gpr (os := 32) RCX (Sail.BitVec.extractLsb (← readReg decode_pos) 31 0))
      writeReg IF_flag 0#1
      writeReg SegCache (vectorUpdate (← readReg SegCache) CS (fast_call_code 0 false))
      if (((← readReg cur_mode) == Virtual8086Mode) : Bool)
      then writeReg cur_mode ProtectedMode
      else (pure ())
      writeReg next_rip (some (zero_extend (m := 64) (Sail.BitVec.extractLsb star 31 0))))
  (write_segreg CS ((Sail.BitVec.extractLsb star 47 32) &&& 0xFFFC#16))
  (write_segreg SS ((Sail.BitVec.extractLsb star 47 32) + 0x0008#16))
  writeReg SegCache (vectorUpdate (← readReg SegCache) SS (fast_call_stack 0))
  writeReg cur_cpl 0

def exec_sysret (pfx : Prefixes) : SailM Unit := do
  (check_syscall_mode ())
  if ((((← readReg cur_mode) == RealMode) || (((← readReg cur_mode) == Virtual8086Mode) || (← do
           (pure ((← readReg cur_cpl) != 0))))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let star ← (( do readReg IA32_STAR ) : SailM qword )
  let sysret_cs : word := (Sail.BitVec.extractLsb star 63 48)
  if (((← readReg cur_mode) == LongMode) : Bool)
  then
    (do
      let rcx ← (( do
        if (pfx.rex_w : Bool)
        then (read_gpr (os := 64) RCX)
        else (pure (zero_extend (m := 64) (← (read_gpr (os := 32) RCX)))) ) : SailM qword )
      let new_rip ← (( do
        if (((← readReg vendor) == Vendor_Intel) : Bool)
        then (pure rcx)
        else
          (do
            if ((← readReg has_la57) : Bool)
            then (pure (sign_extend (m := 64) (Sail.BitVec.extractLsb rcx 57 0)))
            else (pure (sign_extend (m := 64) (Sail.BitVec.extractLsb rcx 48 0)))) ) : SailM qword )
      if (((← readReg vendor) == Vendor_Intel) : Bool)
      then (check_canonical_range CS new_rip 1)
      else (pure ())
      let r11 ← (( do (read_gpr (os := 64) R11) ) : SailM qword )
      (write_rflags ((r11 &&& 0x00000000003C7FD7#64) ||| 0x0000000000000002#64))
      writeReg VIF (BitVec.access r11 19)
      writeReg VIP (BitVec.access r11 20)
      (write_segreg CS
        ((if (pfx.rex_w : Bool)
          then (sysret_cs + 0x0010#16)
          else sysret_cs) ||| 0x0003#16))
      writeReg SegCache (vectorUpdate (← readReg SegCache) CS (fast_call_code 3 pfx.rex_w))
      let force_rpl ← (( do
        if (((← readReg vendor) == Vendor_Intel) : Bool)
        then (pure 0x0003#16)
        else (pure 0x0000#16) ) : SailM word )
      (write_segreg SS ((sysret_cs + 0x0008#16) ||| force_rpl))
      if (((← readReg vendor) == Vendor_Intel) : Bool)
      then writeReg SegCache (vectorUpdate (← readReg SegCache) SS (fast_call_stack 3))
      else (pure ())
      writeReg cur_cpl 3
      (set_mode
        (if (pfx.rex_w : Bool)
        then LongMode
        else CompatibilityMode))
      writeReg next_rip (some new_rip))
  else
    (do
      (write_segreg CS (sysret_cs ||| 0x0003#16))
      writeReg SegCache (vectorUpdate (← readReg SegCache) CS (fast_call_code 3 false))
      (write_segreg SS (sysret_cs + 0x0008#16))
      writeReg IF_flag 1#1
      writeReg cur_cpl 3
      writeReg next_rip (some (zero_extend (m := 64) (← (read_gpr (os := 32) RCX)))))

def exec_sysenter (_ : Unit) : SailM Unit := do
  let ia32e ← (( do (pure ((BitVec.access (← readReg EFER) 10) == 1#1)) ) : SailM Bool )
  if ((((← readReg vendor) == Vendor_AMD) && ia32e) : Bool)
  then (raise_UD ())
  else (pure ())
  let sysenter_cs ← (( do readReg IA32_SYSENTER_CS ) : SailM qword )
  if ((((BitVec.access (← readReg CR0) 0) == 0#1) || ((Sail.BitVec.extractLsb sysenter_cs 15 2) == (zeros
           (n := ((15 -i 2) +i 1))))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let sysenter_eip ← (( do readReg IA32_SYSENTER_EIP ) : SailM qword )
  if (ia32e : Bool)
  then (check_canonical_range CS sysenter_eip 1)
  else (pure ())
  let cs_sel : word := ((Sail.BitVec.extractLsb sysenter_cs 15 0) &&& 0xFFFC#16)
  (write_segreg CS cs_sel)
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS (fast_call_code 0 ia32e))
  (write_segreg SS (cs_sel + 0x0008#16))
  writeReg SegCache (vectorUpdate (← readReg SegCache) SS (fast_call_stack 0))
  writeReg cur_cpl 0
  writeReg cur_mode (if (ia32e : Bool)
  then LongMode
  else ProtectedMode)
  writeReg IF_flag 0#1
  let sysenter_esp ← (( do readReg IA32_SYSENTER_ESP ) : SailM qword )
  (write_gpr (os := 64) RSP
    (if (ia32e : Bool)
    then sysenter_esp
    else (zero_extend (m := 64) (Sail.BitVec.extractLsb sysenter_esp 31 0))))
  writeReg next_rip (some
    (if (ia32e : Bool)
    then sysenter_eip
    else (zero_extend (m := 64) (Sail.BitVec.extractLsb sysenter_eip 31 0))))

def exec_sysexit (pfx : Prefixes) : SailM Unit := do
  let amd_long ← do
    (pure (((← readReg vendor) == Vendor_AMD) && ((BitVec.access (← readReg EFER) 10) == 1#1)))
  if ((amd_long && (! (← readReg kvm_guest))) : Bool)
  then (raise_UD ())
  else (pure ())
  let sysenter_cs ← (( do readReg IA32_SYSENTER_CS ) : SailM qword )
  let null_cs :=
    if ((amd_long && pfx.rex_w) : Bool)
    then (sysenter_cs == (zeros (n := 64)))
    else ((Sail.BitVec.extractLsb sysenter_cs 15 2) == (zeros (n := ((15 -i 2) +i 1))))
  if ((null_cs || (((BitVec.access (← readReg CR0) 0) == 0#1) || (← do
           (pure ((← readReg cur_cpl) != 0))))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  if ((pfx.rex_w && (! ((← (is_canonical_linear (← (read_gpr (os := 64) RCX)))) && (← (is_canonical_linear
               (← (read_gpr (os := 64) RDX))))))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let base : word :=
    ((Sail.BitVec.extractLsb sysenter_cs 15 0) + (if (pfx.rex_w : Bool)
      then 0x0020#16
      else 0x0010#16))
  let cs_sel : word := (base ||| 0x0003#16)
  (write_segreg CS cs_sel)
  writeReg SegCache (vectorUpdate (← readReg SegCache) CS (fast_call_code 3 pfx.rex_w))
  (write_segreg SS (cs_sel + 0x0008#16))
  writeReg SegCache (vectorUpdate (← readReg SegCache) SS (fast_call_stack 3))
  writeReg cur_cpl 3
  if (pfx.rex_w : Bool)
  then
    (do
      writeReg cur_mode LongMode
      (write_gpr (os := 64) RSP (← (read_gpr (os := 64) RCX)))
      writeReg next_rip (some (← (read_gpr (os := 64) RDX))))
  else
    (do
      (set_mode
        (← do
          if (((BitVec.access (← readReg EFER) 10) == 1#1) : Bool)
          then (pure CompatibilityMode)
          else (pure ProtectedMode)))
      (write_gpr (os := 32) RSP (← (read_gpr (os := 32) RCX)))
      writeReg next_rip (some (zero_extend (m := 64) (← (read_gpr (os := 32) RDX)))))

def variable_mtrr (idx : (BitVec 32)) : Bool :=
  ((zopz0zKzJ_u idx 0x00000200#32) && (zopz0zIzJ_u idx 0x0000020F#32))

def fixed_mtrr (idx : (BitVec 32)) : Bool :=
  ((idx == 0x00000250#32) || ((idx == 0x00000258#32) || ((idx == 0x00000259#32) || ((zopz0zKzJ_u idx
            0x00000268#32) && (zopz0zIzJ_u idx 0x0000026F#32)))))

def is_mtrr (idx : (BitVec 32)) : Bool :=
  ((variable_mtrr idx) || ((fixed_mtrr idx) || (idx == 0x000002FF#32)))

def invalid_memory_type_write (idx : (BitVec 32)) (raw : (BitVec 64)) : Bool :=
  let bad_pat :=
    ((raw &&& 0xF8F8F8F8F8F8F8F8#64) ||| (raw &&& ((Complement.complement (shiftr raw 1)) &&& 0x0202020202020202#64)))
  let bad_mtrr :=
    (bad_pat ||| (raw &&& ((shiftr raw 1) &&& ((shiftr raw 2) &&& 0x0101010101010101#64))))
  let bad_type := ((Sail.BitVec.extractLsb bad_mtrr 7 0) != 0x00#8)
  let address : qword := ((zero_extend (m := 64) (ones (n := 39))) &&& 0xFFFFFFFFFFFFF000#64)
  let bad_base :=
    (((raw &&& (Complement.complement (address ||| 0x00000000000000FF#64))) != (zeros (n := 64))) || bad_type)
  let bad_mask :=
    ((raw &&& (Complement.complement (address ||| 0x0000000000000800#64))) != (zeros (n := 64)))
  (((idx == 0x00000277#32) && (bad_pat != (zeros (n := 64)))) || (((fixed_mtrr idx) && (bad_mtrr != (zeros
            (n := 64)))) || (((idx == 0x000002FF#32) && (((raw &&& 0xFFFFFFFFFFFFF300#64) != (zeros
                (n := 64))) || bad_type)) || ((variable_mtrr idx) && ((((BitVec.access idx 0) == 0#1) && bad_base) || (((BitVec.access
                  idx 0) == 1#1) && bad_mask))))))

/-- Type quantifiers: k_ex1350383_ : Bool -/
def msr_unavailable (idx : (BitVec 32)) (writing : Bool) : SailM Bool := do
  let vmx_msr :=
    (((zopz0zKzJ_u idx 0x00000480#32) && (zopz0zIzJ_u idx 0x00000490#32)) || (((idx == 0x00000491#32) && ((BitVec.access
              VMX_SECONDARY_ALLOWED1 13) == 1#1)) || ((idx == 0x00000492#32) && ((BitVec.access
              VMX_PRIMARY_ALLOWED1 17) == 1#1))))
  let read_only ← do
    (pure ((idx == 0x000000FE#32) || ((idx == 0x00000179#32) || ((← readReg has_vmx) && vmx_msr))))
  let platform ← do
    (pure ((idx == 0x00000010#32) || ((idx == 0x00000017#32) || ((idx == 0x0000001B#32) || ((idx == 0x00000034#32) || ((idx == 0x00000048#32) || ((idx == 0x0000008B#32) || ((idx == 0x000000CE#32) || ((idx == 0x00000140#32) || ((idx == 0x0000017A#32) || ((idx == 0x000001A0#32) || ((idx == 0x000001D9#32) || ((idx == 0x00000277#32) || (((← readReg vendor) == Vendor_Intel) && ((idx == 0x00000122#32) || (idx == 0x00000600#32))))))))))))))))
  let features ← do
    (pure (((← readReg has_vmx) && (idx == 0x0000003A#32)) || (((← readReg has_waitpkg) && (idx == 0x000000E1#32)) || (((← readReg has_xfd) && ((idx == 0x000001C4#32) || (idx == 0x000001C5#32))) || (((← readReg has_enqcmd) && (idx == 0x00000D93#32)) || (((← readReg has_xsaves) && (idx == 0x00000DA0#32)) || (((← readReg has_rdtscp) || (← readReg has_rdpid)) && (idx == 0xC0000103#32))))))))
  let sysenter_msrs := ((zopz0zKzJ_u idx 0x00000174#32) && (zopz0zIzJ_u idx 0x00000176#32))
  let syscall_msrs := ((zopz0zKzJ_u idx 0xC0000080#32) && (zopz0zIzJ_u idx 0xC0000084#32))
  let base_msrs := ((zopz0zKzJ_u idx 0xC0000100#32) && (zopz0zIzJ_u idx 0xC0000102#32))
  (pure (! ((is_mtrr idx) || ((read_only && (! writing)) || (platform || (features || (sysenter_msrs || (syscall_msrs || base_msrs))))))))

def invalid_efer_write (raw : (BitVec 64)) : SailM Bool := do
  let native_amd ← do (pure (((← readReg vendor) == Vendor_AMD) && (! (← readReg kvm_guest))))
  let raz : qword := (0x00000000000000FE#64 &&& (sign_extend (m := 64) (bool_to_bit native_amd)))
  let extra ← (( do
    (pure ((← readReg efer_guest_controls) &&& (sign_extend (m := 64)
          (bool_to_bit (← readReg kvm_guest))))) ) : SailM qword )
  let allowed : qword := (0x0000000000000D01#64 ||| (raz ||| extra))
  (pure (((raw &&& (Complement.complement allowed)) != (zeros (n := 64))) || ((((BitVec.access
              (← readReg CR0) 31) == 1#1) && ((BitVec.access raw 8) != (BitVec.access
              (← readReg EFER) 8))) || (native_amd && ((BitVec.access raw 10) != (BitVec.access
              (← readReg EFER) 10))))))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 15 -/
def read_system_gpr (idx : Nat) : SailM (BitVec 64) := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then (read_gpr (os := 64) idx)
  else (pure (zero_extend (m := 64) (← (read_gpr (os := 32) idx))))

/-- Type quantifiers: idx : Nat, 0 ≤ idx ∧ idx ≤ 15 -/
def write_system_gpr (idx : Nat) (value : (BitVec 64)) : SailM Unit := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then (write_gpr (os := 64) idx value)
  else
    (do
      if (((← readReg vendor) == Vendor_AMD) : Bool)
      then (write_gpr (os := 64) idx (zero_extend (m := 64) (Sail.BitVec.extractLsb value 31 0)))
      else (write_gpr (os := 32) idx (Sail.BitVec.extractLsb value 31 0)))

def decode_mov_cr (pfx : Prefixes) : SailM (Nat × Nat) := do
  let modrm ← do (fetch 1)
  if ((pfx.has_lock && (pfx.rex_r == 1#1)) : Bool)
  then (raise_UD ())
  else (pure ())
  let high := (pfx.rex_r ||| (bool_to_bit pfx.has_lock))
  let cr := (BitVec.toNatInt (high +++ (Sail.BitVec.extractLsb modrm 5 3)))
  if (((cr == 1) || ((cr ≥b 5) && (cr != 8))) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((← readReg cur_cpl) != 0) : Bool)
  then (raise_GP0 ())
  else (pure ())
  (pure (cr, (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0)))))

/-- Type quantifiers: cr : Nat, 0 ≤ cr ∧ cr ≤ 15 -/
def cr_reserved_mask (cr : Nat) : SailM (BitVec 64) := do
  match cr with
  | 0 => (pure 0xFFFFFFFF00000000#64)
  | 3 =>
    (pure (Complement.complement
        ((BitVec.access (← readReg CR4) 17) +++ (zero_extend (m := 63) (ones (n := 39))))))
  | 4 => (pure (Complement.complement (← (cr4_supported_mask ()))))
  | 8 => (pure 0xFFFFFFFFFFFFFFF0#64)
  | _ => (pure (zeros (n := 64)))

def decode_mov_dr (pfx : Prefixes) : SailM (Nat × Nat) := do
  let modrm ← do (fetch 1)
  let dr := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
  if ((pfx.rex_r == 1#1) : Bool)
  then (raise_UD ())
  else (pure ())
  if ((((dr == 4) || (dr == 5)) && ((BitVec.access (← readReg CR4) 3) == 1#1)) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((← readReg cur_cpl) != 0) : Bool)
  then (raise_GP0 ())
  else (pure ())
  (general_detect_check ())
  (vmx_exit_if_dr_access ())
  (pure (dr, (BitVec.toNatInt (pfx.rex_b +++ (Sail.BitVec.extractLsb modrm 2 0)))))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def finish_bit_scan {os : _} (reg : GPRRef) (result : (BitVec os)) (zf : (BitVec 1)) : SailM Unit := do
  let old ← do (pure (GetElem?.getElem! (← readReg GPR) reg.gpr_idx))
  let kept ← do
    if (((os == 32) && ((← readReg vendor) == Vendor_Intel)) : Bool)
    then
      (pure (blend old (zero_extend (m := 64) (Sail.BitVec.extractLsb old 31 0))
          (← (undefined_bitvector 1))))
    else (pure old)
  (write_gpr_ref (os := os) reg result)
  writeReg GPR (vectorUpdate (← readReg GPR) reg.gpr_idx
    (blend (GetElem?.getElem! (← readReg GPR) reg.gpr_idx) kept zf))
  writeReg ZF zf
  writeReg CF (← (undefined_bitvector 1))
  writeReg OF (← (undefined_bitvector 1))
  writeReg SF (← (undefined_bitvector 1))
  writeReg AF (← (undefined_bitvector 1))
  writeReg PF (← (undefined_bitvector 1))

/-- Type quantifiers: op : Nat, 0 ≤ op ∧ op ≤ 255 -/
def dispatch_2byte_gpr (op : Nat) (pfx : Prefixes) : SailM Unit := do
  match op with
  | 0 =>
    (do
      let (reg_field, rm) ← do (fetch_modrm_raw pfx)
      if ((pfx.has_lock || (((← readReg cur_mode) == RealMode) || ((← readReg cur_mode) == Virtual8086Mode))) : Bool)
      then (raise_UD ())
      else (pure ())
      let r := reg_field
      if ((r ≤b 1) : Bool)
      then
        (do
          if ((((BitVec.access (← readReg CR4) 11) == 1#1) && (← do
                 (pure ((← readReg cur_cpl) != 0)))) : Bool)
          then (raise_GP0 ())
          else (pure ())
          let sel ← do
            if ((r == 0) : Bool)
            then readReg LDTR
            else readReg TR
          match rm with
          | .RM_reg reg =>
            (do
              let os ← do (opsize pfx)
              (write_gpr_ref (os := os) reg (zero_extend (m := os) sel)))
          | .RM_mem m => (write_memref_val (os := 16) m sel))
      else
        (do
          if (((r == 2) || (r == 3)) : Bool)
          then
            (do
              if (((← readReg cur_cpl) != 0) : Bool)
              then (raise_GP0 ())
              else (pure ())
              (load_system_descriptor (← (read_rm_val (os := 16) rm)) (reg_field == 3)))
          else
            (do
              if (((r == 4) || (r == 5)) : Bool)
              then
                (do
                  let sel ← do (read_query_selector rm)
                  writeReg ZF 0#1
                  if ((((Sail.BitVec.extractLsb sel 15 2) != (zeros (n := ((15 -i 2) +i 1)))) && (← (descriptor_in_bounds
                           sel))) : Bool)
                  then
                    (do
                      let hi ← do
                        (pure (Sail.BitVec.extractLsb
                            (← (read_descriptor_entry (← (descriptor_address sel)))) 63 32))
                      let data := (Complement.complement (BitVec.access hi 11))
                      let allowed :=
                        if ((reg_field == 4) : Bool)
                        then (data ||| (BitVec.access hi 9))
                        else (data &&& (BitVec.access hi 9))
                      writeReg ZF ((BitVec.access hi 12) &&& (allowed &&& (bool_to_bit
                            (← (desc_privilege_ok hi sel))))))
                  else (pure ()))
              else (raise_UD ()))))
  | 1 =>
    (do
      let modrm ← do (fetch 1)
      let modrm_val : Nat := (BitVec.toNatInt modrm)
      let reg_field : Nat := (BitVec.toNatInt (Sail.BitVec.extractLsb modrm 5 3))
      match modrm_val with
      | 209 =>
        (do
          if ((bne (get_mandatory_prefix pfx) MP_NONE) : Bool)
          then (raise_UD ())
          else (pure ())
          (check_xsave_enabled true)
          (vmx_exit_xsetbv ())
          if (((← readReg cur_cpl) != 0) : Bool)
          then (raise_GP0 ())
          else (pure ())
          let ecx_val ← (( do (read_gpr (os := 32) RCX) ) : SailM dword )
          if ((ecx_val != 0x00000000#32) : Bool)
          then (raise_GP0 ())
          else (pure ())
          let new_xcr0 ← (( do
            (pure ((← (read_gpr (os := 32) RDX)) +++ (← (read_gpr (os := 32) RAX)))) ) : SailM
            qword )
          if (((new_xcr0 &&& (Complement.complement (← readReg XCR0_SUPPORTED))) != (zeros
                 (n := 64))) : Bool)
          then (raise_GP0 ())
          else (pure ())
          if (((BitVec.access new_xcr0 0) == 0#1) : Bool)
          then (raise_GP0 ())
          else (pure ())
          if (((Sail.BitVec.extractLsb new_xcr0 2 1) == 0b10#2) : Bool)
          then (raise_GP0 ())
          else (pure ())
          let avx512_bits : (BitVec 3) := (Sail.BitVec.extractLsb new_xcr0 7 5)
          if (((avx512_bits != 0b000#3) && (avx512_bits != 0b111#3)) : Bool)
          then (raise_GP0 ())
          else (pure ())
          if (((avx512_bits == 0b111#3) && (((BitVec.access new_xcr0 2) == 0#1) || ((BitVec.access
                     new_xcr0 1) == 0#1))) : Bool)
          then (raise_GP0 ())
          else (pure ())
          if (((BitVec.access new_xcr0 17) != (BitVec.access new_xcr0 18)) : Bool)
          then (raise_GP0 ())
          else (pure ())
          writeReg XCR0 new_xcr0)
      | 208 =>
        (do
          if ((bne (get_mandatory_prefix pfx) MP_NONE) : Bool)
          then (raise_UD ())
          else (pure ())
          (check_xsave_enabled true)
          let ecx_val ← (( do (read_gpr (os := 32) RCX) ) : SailM dword )
          if (((ecx_val == 0x00000000#32) || ((ecx_val == 0x00000001#32) && (← readReg has_xgetbv1))) : Bool)
          then
            (do
              let xcr ← (( do readReg XCR0 ) : SailM qword )
              let xcr ← (( do
                if ((ecx_val == 0x00000001#32) : Bool)
                then
                  (do
                    let xcr ← (pure ((← readReg XCR0) &&& (← (xinuse ()))))
                    (pure (BitVec.update xcr 1
                        ((BitVec.access xcr 1) ||| ((BitVec.access (← readReg XCR0) 1) &&& (is_ne
                              (← readReg MXCSR) 0x00001F80#32))))))
                else (pure xcr) ) : SailM (BitVec 64) )
              (write_gpr (os := ((31 -i 0) +i 1)) RAX (Sail.BitVec.extractLsb xcr 31 0))
              (write_gpr (os := ((63 -i 32) +i 1)) RDX (Sail.BitVec.extractLsb xcr 63 32)))
          else (raise_GP0 ()))
      | op =>
        (do
          if (((op == 202) || (op == 203)) : Bool)
          then
            (do
              if ((((← readReg vendor) == Vendor_Intel) && (bne (get_mandatory_prefix pfx) MP_NONE)) : Bool)
              then (raise_UD ())
              else (pure ())
              if (((! (← readReg has_smap)) || (((← readReg cur_mode) == Virtual8086Mode) || (← do
                       (pure ((← readReg cur_cpl) != 0))))) : Bool)
              then (raise_UD ())
              else (pure ())
              writeReg AC_flag (BitVec.access modrm 0))
          else
            (do
              match op with
              | 213 =>
                (do
                  if (((! (← readReg rtm_force_abort)) || (bne (get_mandatory_prefix pfx) MP_NONE)) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  (raise_GP0 ()))
              | 214 =>
                (do
                  if (((! (← readReg rtm_force_abort)) || (bne (get_mandatory_prefix pfx) MP_NONE)) : Bool)
                  then (raise_UD ())
                  else (pure ())
                  writeReg ZF 1#1
                  writeReg CF 0#1
                  writeReg OF 0#1
                  writeReg SF 0#1
                  writeReg PF 0#1
                  writeReg AF 0#1)
              | op =>
                (do
                  if (((op == 232) || (op == 233)) : Bool)
                  then
                    (do
                      if (((get_mandatory_prefix pfx) == MP_F2) : Bool)
                      then
                        (do
                          if ((! (← readReg has_tsxldtrk)) : Bool)
                          then (raise_UD ())
                          else (pure ()))
                      else
                        (do
                          if (((op != 232) || ((! (← readReg has_serialize)) || (bne
                                   (get_mandatory_prefix pfx) MP_NONE))) : Bool)
                          then (raise_UD ())
                          else (pure ())))
                  else
                    (do
                      match op with
                      | 238 => (raise_UD ())
                      | 239 => (raise_UD ())
                      | 250 =>
                        (do
                          if (((! (← readReg has_monitorx)) || (bne (get_mandatory_prefix pfx)
                                 MP_NONE)) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          if (((← (read_gpr (os := 32) RCX)) != 0x00000000#32) : Bool)
                          then (raise_GP0 ())
                          else (pure ())
                          if ((! ((← readReg kvm_guest) && ((← readReg vendor) == Vendor_AMD))) : Bool)
                          then
                            (do
                              let ea ← (( do
                                (pure (zero_extend (m := 64)
                                    (← (read_gpr (os := (← (get_address_size pfx))) RAX)))) ) :
                                SailM qword )
                              let _ ← (( do
                                (read_mem_ref (n := 8)
                                  { seg := (resolve_seg pfx DS)
                                    addr := ea }) ) : SailM byte )
                              (pure ()))
                          else (pure ()))
                      | 251 =>
                        (do
                          if (((! (← readReg has_monitorx)) || (bne (get_mandatory_prefix pfx)
                                 MP_NONE)) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          if (((Sail.BitVec.extractLsb (← (read_gpr (os := 32) RCX)) 31 2) != (zeros
                                 (n := ((31 -i 2) +i 1)))) : Bool)
                          then (raise_GP0 ())
                          else (pure ()))
                      | 252 =>
                        (do
                          if ((! (← readReg has_clzero)) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          let seg := (resolve_seg pfx DS)
                          let ea ← (( do
                            (pure (zero_extend (m := 64)
                                (← (read_gpr (os := (← (get_address_size pfx))) RAX)))) ) :
                            SailM qword )
                          let lin ← do (pure ((← (get_seg_base seg)) + ea))
                          let offset :=
                            (ea - (zero_extend (m := 64) (Sail.BitVec.extractLsb lin 5 0)))
                          (write_mem_ref (n := 512)
                            { seg := seg
                              addr := offset } (zeros (n := 512))))
                      | 249 =>
                        (do
                          if ((! ((← readReg has_rdtscp) && (← (vmx_rdtscp_enabled ())))) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          if ((((BitVec.access (← readReg CR4) 2) == 1#1) && (← do
                                 (pure ((← readReg cur_cpl) != 0)))) : Bool)
                          then (raise_GP0 ())
                          else (pure ())
                          (vmx_exit_if_rdtscp ())
                          let tsc ← do (pure ((← (__rdtsc ())) + (← (vmx_tsc_offset ()))))
                          (write_gpr (os := 64) RAX
                            (zero_extend (m := 64) (Sail.BitVec.extractLsb tsc 31 0)))
                          (write_gpr (os := 64) RDX
                            (zero_extend (m := 64) (Sail.BitVec.extractLsb tsc 63 32)))
                          (write_gpr (os := 64) RCX
                            (zero_extend (m := 64)
                              (Sail.BitVec.extractLsb (← readReg IA32_TSC_AUX) 31 0))))
                      | 193 => (exec_vmcall ())
                      | 194 => (exec_vmlaunch ())
                      | 195 => (exec_vmresume ())
                      | 196 => (exec_vmxoff ())
                      | 212 =>
                        (do
                          if ((bne (get_mandatory_prefix pfx) MP_NONE) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          (exec_vmfunc ()))
                      | 248 =>
                        (do
                          if ((bne (← readReg cur_mode) LongMode) : Bool)
                          then (raise_UD ())
                          else (pure ())
                          if (((← readReg cur_cpl) != 0) : Bool)
                          then (raise_GP0 ())
                          else (pure ())
                          let tmp ← do
                            (pure (GetElem?.getElem! (← readReg SegCache) GS).seg_base)
                          writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                            { (GetElem?.getElem! (← readReg SegCache) GS) with seg_base := ← readReg KERNEL_GS_BASE })
                          writeReg KERNEL_GS_BASE tmp)
                      | _ =>
                        (do
                          let dest ← do (modrm_rm modrm pfx)
                          let r := reg_field
                          if ((r ≤b 3) : Bool)
                          then
                            (do
                              match dest with
                              | .RM_reg _ => (raise_UD ())
                              | .RM_mem m =>
                                (do
                                  if ((((← readReg cur_cpl) != 0) && ((r ≥b 2) || ((BitVec.access
                                             (← readReg CR4) 11) == 1#1))) : Bool)
                                  then (raise_GP0 ())
                                  else (pure ())
                                  let first ← do (pure { m with addr := ← (fixup_addr m.addr) })
                                  writeReg rip_rel_pending false
                                  let second ← do
                                    (pure (next_mem_field first (← (get_address_size pfx)) 2))
                                  if ((r <b 2) : Bool)
                                  then
                                    (do
                                      let limit ← do
                                        if ((r == 0) : Bool)
                                        then readReg GDTR_limit
                                        else readReg IDTR_limit
                                      let base ← do
                                        if ((r == 0) : Bool)
                                        then readReg GDTR_base
                                        else readReg IDTR_base
                                      (write_mem_ref (n := 16) first limit)
                                      if (((← readReg cur_mode) == LongMode) : Bool)
                                      then (write_mem_ref (n := 64) second base)
                                      else
                                        (write_mem_ref (n := 32) second
                                          (Sail.BitVec.extractLsb base 31 0)))
                                  else
                                    (do
                                      let limit ← (( do (read_mem_ref (n := 16) first) ) : SailM
                                        word )
                                      let base ← (( do
                                        if (((← readReg cur_mode) == LongMode) : Bool)
                                        then
                                          (do
                                            let b ← (( do (read_mem_ref (n := 64) second) ) :
                                              SailM qword )
                                            if ((! (← (canonical_cpu_address b))) : Bool)
                                            then (raise_GP0 ())
                                            else (pure ())
                                            (pure b))
                                        else
                                          (do
                                            let b ← (( do (read_mem_ref (n := 32) second) ) :
                                              SailM dword )
                                            if (((← (opsize pfx)) == 16) : Bool)
                                            then
                                              (pure (zero_extend (m := 64)
                                                  (Sail.BitVec.extractLsb b 23 0)))
                                            else (pure (zero_extend (m := 64) b))) ) : SailM qword )
                                      if ((r == 2) : Bool)
                                      then
                                        (do
                                          writeReg GDTR_limit limit
                                          writeReg GDTR_base base)
                                      else
                                        (do
                                          writeReg IDTR_limit limit
                                          writeReg IDTR_base base))))
                          else
                            (do
                              match r with
                              | 4 =>
                                (do
                                  if ((((BitVec.access (← readReg CR4) 11) == 1#1) && (← do
                                         (pure ((← readReg cur_cpl) != 0)))) : Bool)
                                  then (raise_GP0 ())
                                  else (pure ())
                                  let visible ← (( do
                                    match (← (vmx_cr_read_shadow 0)) with
                                    | .some shadow_val => (pure shadow_val)
                                    | none => readReg CR0 ) : SailM qword )
                                  match dest with
                                  | .RM_reg r =>
                                    (do
                                      let os ← do (opsize pfx)
                                      if (((os == 32) && ((bne (← readReg cur_mode) LongMode) && ((← readReg vendor) == Vendor_Intel))) : Bool)
                                      then
                                        (write_gpr_ref (os := (16 +i ((15 -i 0) +i 1))) r
                                          ((← do
                                              (undefined_bitvector 16)) +++ (Sail.BitVec.extractLsb
                                              visible 15 0)))
                                      else
                                        (write_gpr_ref (os := (((os -i 1) -i 0) +i 1)) r
                                          (Sail.BitVec.extractLsb visible (os -i 1) 0)))
                                  | .RM_mem m =>
                                    (write_memref_val (os := ((15 -i 0) +i 1)) m
                                      (Sail.BitVec.extractLsb visible 15 0)))
                              | 6 =>
                                (do
                                  if (((← readReg cur_cpl) != 0) : Bool)
                                  then (raise_GP0 ())
                                  else (pure ())
                                  let msw ← (( do (read_rm_val (os := 16) dest) ) : SailM word )
                                  let owned ← (( do
                                    if ((← readReg in_vmx_non_root) : Bool)
                                    then
                                      (pure (Sail.BitVec.extractLsb
                                          (← readReg vmcs).cr0_guest_host_mask 3 0))
                                    else (pure (zeros (n := 4))) ) : SailM (BitVec 4) )
                                  let requested : (BitVec 4) := (0b111#3 +++ (BitVec.access msw 0))
                                  let changed ← do
                                    (pure ((Sail.BitVec.extractLsb msw 3 0) ^^^ (Sail.BitVec.extractLsb
                                          (← readReg vmcs).cr0_read_shadow 3 0)))
                                  if (((changed &&& (owned &&& requested)) != 0x0#4) : Bool)
                                  then
                                    (do
                                      let qual : qword := 0x0000000000000030#64
                                      let qual : qword :=
                                        (Sail.BitVec.updateSubrange qual 31 16 msw)
                                      let qual ← (( do
                                        match dest with
                                        | .RM_reg _ => (pure qual)
                                        | .RM_mem m =>
                                          (do
                                            let qual : qword := (BitVec.update qual 6 1#1)
                                            writeReg vmcs { (← readReg vmcs) with guest_linear_address := ← (seg_linear
                                                m 2) }
                                            (pure qual)) ) : SailM (BitVec 64) )
                                      writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
                                            ((← readReg decode_pos) - (← readReg insn_start)) 31
                                            0)) }
                                      sailThrow ((VMExit (VMEXIT_CR_ACCESS, qual))))
                                  else (pure ())
                                  let keep := (owned ||| (Complement.complement requested))
                                  let new_cr0 ← do readReg CR0
                                  let new_cr0 ←
                                    (pure (Sail.BitVec.updateSubrange new_cr0 3 0
                                        (((Sail.BitVec.extractLsb (← readReg CR0) 3 0) &&& keep) ||| ((Sail.BitVec.extractLsb
                                              msw 3 0) &&& (Complement.complement keep)))))
                                  writeReg CR0 new_cr0
                                  if ((((← readReg cur_mode) == RealMode) && ((BitVec.access
                                           new_cr0 0) == 1#1)) : Bool)
                                  then writeReg cur_mode ProtectedMode
                                  else (pure ()))
                              | 7 =>
                                (do
                                  match dest with
                                  | .RM_mem m =>
                                    (do
                                      if (((← readReg cur_cpl) != 0) : Bool)
                                      then (raise_GP0 ())
                                      else (pure ())
                                      let raw ← do
                                        (pure ((← (get_seg_base m.seg)) + (← (fixup_addr m.addr))))
                                      let linear ← do
                                        if (((← readReg cur_mode) == LongMode) : Bool)
                                        then (pure raw)
                                        else
                                          (pure (zero_extend (m := 64)
                                              (Sail.BitVec.extractLsb raw 31 0)))
                                      (vmx_exit_if_invlpg linear)
                                      if ((← (is_canonical_linear linear)) : Bool)
                                      then
                                        (do
                                          let pcid ← do (ptc_cur_pcid ())
                                          (ptc_invalidate
                                            { (← (ptc_sel_linear ())) with sel_pcid := (some pcid), sel_addr := (some
                                                linear), sel_leaf := (some true) })
                                          (ptc_invalidate
                                            { (← (ptc_sel_linear ())) with sel_pcid := (some pcid), sel_globals := false, sel_leaf := (some
                                                false) })
                                          (pure (__tlb_flush ())))
                                      else (pure ()))
                                  | .RM_reg _ => (raise_UD ()))
                              | _ => (raise_UD ()))))))))
  | op =>
    (do
      if (((op == 2) || (op == 3)) : Bool)
      then
        (do
          let os ← do (opsize pfx)
          let (reg, src) ← do (fetch_modrm pfx)
          if ((pfx.has_lock || (((← readReg cur_mode) == RealMode) || ((← readReg cur_mode) == Virtual8086Mode))) : Bool)
          then (raise_UD ())
          else (pure ())
          let sel ← do (read_query_selector src)
          writeReg ZF 0#1
          if ((((sel &&& 0xFFFC#16) != (zeros (n := 16))) && (← (descriptor_in_bounds sel))) : Bool)
          then
            (do
              let desc ← do (read_descriptor_entry (← (descriptor_address sel)))
              let hi := (Sail.BitVec.extractLsb desc 63 32)
              if ((← (query_descriptor_valid sel hi (op == 2))) : Bool)
              then
                (do
                  let result ← (( do
                    if ((op == 2) : Bool)
                    then
                      (do
                        let limit_hi ← (( do
                          if (((← readReg vendor) == Vendor_AMD) : Bool)
                          then (pure (Sail.BitVec.extractLsb hi 19 16))
                          else (undefined_bitvector 4) ) : SailM (BitVec 4) )
                        (pure (0x00#8 +++ ((Sail.BitVec.extractLsb hi 23 20) +++ (limit_hi +++ ((Sail.BitVec.extractLsb
                                    hi 15 8) +++ 0x00#8))))))
                    else
                      (pure (parse_seg_descriptor (Sail.BitVec.extractLsb desc 31 0) hi).seg_limit)
                    ) : SailM dword )
                  let ext : qword := (zero_extend (m := 64) result)
                  (write_gpr_ref (os := (((os -i 1) -i 0) +i 1)) reg
                    (Sail.BitVec.extractLsb ext (os -i 1) 0))
                  writeReg ZF 1#1)
              else (pure ()))
          else (pure ()))
      else
        (do
          match op with
          | 5 =>
            (do
              (check_syscall_mode ())
              if ((← readReg system_mode) : Bool)
              then (exec_syscall ())
              else (pure (__syscall (← readReg RIP) (← (read_rflags ())))))
          | 6 =>
            (do
              if (((← readReg cur_cpl) != 0) : Bool)
              then (raise_GP0 ())
              else (pure ())
              let owned ← do
                (pure ((bool_to_bit (← readReg in_vmx_non_root)) &&& (BitVec.access
                      (← readReg vmcs).cr0_guest_host_mask 3)))
              if (((owned &&& (BitVec.access (← readReg vmcs).cr0_read_shadow 3)) == 1#1) : Bool)
              then
                (do
                  writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
                        ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
                  sailThrow ((VMExit (VMEXIT_CR_ACCESS, 0x0000000000000020#64))))
              else (pure ())
              writeReg CR0 (BitVec.update (← readReg CR0) 3
                ((BitVec.access (← readReg CR0) 3) &&& owned)))
          | 7 =>
            (do
              (exec_sysret pfx)
              writeReg umonitor_armed false)
          | 8 =>
            (do
              if (((← readReg cur_cpl) != 0) : Bool)
              then (raise_GP0 ())
              else (pure ())
              (vmx_exit_invd ()))
          | 9 =>
            (do
              if (((← readReg cur_cpl) != 0) : Bool)
              then (raise_GP0 ())
              else (pure ())
              (vmx_exit_if_wbinvd ()))
          | 11 => (raise_UD ())
          | 31 =>
            (do
              let modrm ← do (fetch 1)
              let _ ← do (modrm_rm modrm pfx)
              (pure ()))
          | 32 =>
            (do
              let (cr_idx, rm_idx) ← do (decode_mov_cr pfx)
              let store_exit ← do
                (pure (((cr_idx == 3) && ((BitVec.access (← readReg vmcs).primary_proc_controls 16) == 1#1)) || ((cr_idx == 8) && ((BitVec.access
                          (← readReg vmcs).primary_proc_controls 20) == 1#1))))
              if (((← readReg in_vmx_non_root) && store_exit) : Bool)
              then
                (do
                  let qual : qword :=
                    (zero_extend (m := 64)
                      ((to_bits (l := 4) rm_idx) +++ (0x1#4 +++ (to_bits (l := 4) cr_idx))))
                  writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
                        ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
                  sailThrow ((VMExit (VMEXIT_CR_ACCESS, qual))))
              else (pure ())
              let cr_val ← (( do
                match (← (vmx_cr_read_shadow cr_idx)) with
                | .some shadow_val => (pure shadow_val)
                | none =>
                  (do
                    match cr_idx with
                    | 0 => readReg CR0
                    | 2 => readReg CR2
                    | 3 => readReg CR3
                    | 4 => readReg CR4
                    | 8 => (pure (zero_extend (m := 64) (← (__read_cr8 ()))))
                    | _ => (raise_UD ())) ) : SailM qword )
              (write_system_gpr rm_idx cr_val)
              (finish_system_register_move ()))
          | 34 =>
            (do
              let (cr_idx, rm_idx) ← do (decode_mov_cr pfx)
              if (((← readReg in_vmx_non_root) && ((cr_idx == 8) && ((BitVec.access
                         (← readReg vmcs).primary_proc_controls 19) == 1#1))) : Bool)
              then
                (do
                  let qual : qword := (zero_extend (m := 64) ((to_bits (l := 4) rm_idx) +++ 0x08#8))
                  writeReg vmcs { (← readReg vmcs) with exit_instr_length := ← (pure (Sail.BitVec.extractLsb
                        ((← readReg decode_pos) - (← readReg insn_start)) 31 0)) }
                  sailThrow ((VMExit (VMEXIT_CR_ACCESS, qual))))
              else (pure ())
              let cr_val ← do (vmx_prepare_cr_write cr_idx rm_idx (← (read_system_gpr rm_idx)))
              if (((cr_val &&& (← (cr_reserved_mask cr_idx))) != (zeros (n := 64))) : Bool)
              then (raise_GP0 ())
              else (pure ())
              match cr_idx with
              | 0 =>
                (do
                  let cr_val : qword :=
                    ((cr_val &&& 0x00000000E005003F#64) ||| 0x0000000000000010#64)
                  let pg := (BitVec.access cr_val 31)
                  let entering ← do
                    (pure ((BitVec.access (← readReg EFER) 8) &&& (pg &&& (Complement.complement
                            (BitVec.access (← readReg CR0) 31)))))
                  let tss16 ← do
                    (pure ((bool_to_bit ((← readReg vendor) == Vendor_Intel)) &&& (Complement.complement
                          (BitVec.access (← readReg TR_type) 3))))
                  let bad_entry ← do
                    (pure (entering &&& ((Complement.complement (BitVec.access (← readReg CR4) 5)) ||| ((GetElem?.getElem!
                              (← readReg SegCache) CS).seg_l ||| tss16))))
                  let pg_required ← do
                    (pure ((bool_to_bit ((← readReg cur_mode) == LongMode)) ||| (BitVec.access
                          (← readReg CR4) 17)))
                  let bad_pg :=
                    ((pg &&& (Complement.complement (BitVec.access cr_val 0))) ||| (pg_required &&& (Complement.complement
                          pg)))
                  let bad_cache :=
                    ((BitVec.access cr_val 29) &&& (Complement.complement (BitVec.access cr_val 30)))
                  if (((bad_pg ||| (bad_entry ||| bad_cache)) == 1#1) : Bool)
                  then (raise_GP0 ())
                  else (pure ())
                  (vmx_cr_fixed_check 0 cr_val)
                  if ((((← readReg vendor) == Vendor_Intel) && ((pg == 1#1) && (((BitVec.access
                               (← readReg CR4) 5) == 1#1) && (((BitVec.access (← readReg EFER) 8) == 0#1) && ((Sail.BitVec.extractLsb
                                 (← readReg CR0) 31 29) != (Sail.BitVec.extractLsb cr_val 31 29)))))) : Bool)
                  then (load_pae_pdptes (← readReg CR3))
                  else (pure ())
                  if ((((BitVec.access (← readReg CR0) 31) == 1#1) && (pg == 0#1)) : Bool)
                  then (ptc_invalidate (← (ptc_sel_linear ())))
                  else (pure ())
                  writeReg CR0 cr_val
                  let _ : Unit := (__tlb_flush ())
                  let lme ← do (pure (BitVec.access (← readReg EFER) 8))
                  writeReg EFER (BitVec.update (← readReg EFER) 10 (lme &&& pg))
                  if (((lme == 1#1) && (pg == 1#1)) : Bool)
                  then
                    (do
                      if (((GetElem?.getElem! (← readReg SegCache) CS).seg_l == 1#1) : Bool)
                      then writeReg cur_mode LongMode
                      else writeReg cur_mode CompatibilityMode)
                  else
                    (do
                      if (((BitVec.access cr_val 0) == 1#1) : Bool)
                      then writeReg cur_mode ProtectedMode
                      else writeReg cur_mode RealMode))
              | 2 => writeReg CR2 cr_val
              | 3 =>
                (do
                  if ((((← readReg vendor) == Vendor_Intel) && (((BitVec.access (← readReg CR0)
                             31) == 1#1) && (((BitVec.access (← readReg CR4) 5) == 1#1) && ((BitVec.access
                               (← readReg EFER) 10) == 0#1)))) : Bool)
                  then (load_pae_pdptes cr_val)
                  else (pure ())
                  writeReg CR3 (0#1 +++ (Sail.BitVec.extractLsb cr_val 62 0))
                  if (((BitVec.access (← readReg CR4) 17) == 1#1) : Bool)
                  then
                    (do
                      if (((BitVec.access cr_val 63) == 0#1) : Bool)
                      then (ptc_invalidate_pcid (Sail.BitVec.extractLsb cr_val 11 0))
                      else (pure ()))
                  else (ptc_invalidate_pcid (zeros (n := 12)))
                  (pure (__tlb_flush ())))
              | 4 =>
                (do
                  let bad_pae ← do
                    (pure ((BitVec.access (← readReg EFER) 10) &&& (Complement.complement
                          (BitVec.access cr_val 5))))
                  let bad_la57 ← do
                    (pure ((BitVec.access (← readReg CR0) 31) &&& ((BitVec.access cr_val 12) ^^^ (BitVec.access
                            (← readReg CR4) 12))))
                  let bad_pcid ← do
                    (pure ((BitVec.access cr_val 17) &&& ((Complement.complement
                            (BitVec.access (← readReg CR4) 17)) &&& ((Complement.complement
                              (BitVec.access (← readReg EFER) 10)) ||| (is_nonzero
                              (Sail.BitVec.extractLsb (← readReg CR3) 11 0))))))
                  if (((bad_pae ||| (bad_la57 ||| bad_pcid)) == 1#1) : Bool)
                  then (raise_GP0 ())
                  else (pure ())
                  (vmx_cr_fixed_check 4 cr_val)
                  if ((((← readReg vendor) == Vendor_Intel) && (((BitVec.access (← readReg CR0)
                             31) == 1#1) && (((BitVec.access cr_val 5) == 1#1) && (((BitVec.access
                                 (← readReg EFER) 10) == 0#1) && ((((← readReg CR4) ^^^ cr_val) &&& 0x00000000001000B0#64) != (zeros
                                 (n := 64))))))) : Bool)
                  then (load_pae_pdptes (← readReg CR3))
                  else (pure ())
                  if ((((BitVec.access cr_val 7) != (BitVec.access (← readReg CR4) 7)) || (((BitVec.access
                             (← readReg CR4) 17) == 1#1) && ((BitVec.access cr_val 17) == 0#1))) : Bool)
                  then (ptc_invalidate (← (ptc_sel_linear ())))
                  else
                    (do
                      if ((((BitVec.access cr_val 5) != (BitVec.access (← readReg CR4) 5)) || (((BitVec.access
                                 (← readReg CR4) 20) == 0#1) && ((BitVec.access cr_val 20) == 1#1))) : Bool)
                      then (ptc_invalidate_pcid (← (ptc_cur_pcid ())))
                      else (pure ()))
                  writeReg CR4 cr_val
                  (pure (__tlb_flush ())))
              | 8 =>
                (do
                  if ((← (vmx_tpr_shadow ())) : Bool)
                  then (write_vtpr (Sail.BitVec.extractLsb cr_val 3 0))
                  else
                    (do
                      writeReg CR8 (Sail.BitVec.extractLsb cr_val 3 0)
                      (pure (__write_cr8 (← readReg CR8)))))
              | _ => (raise_UD ())
              (finish_system_register_move ()))
          | 33 =>
            (do
              let (dr_idx, rm_idx) ← do (decode_mov_dr pfx)
              let dr_val ← (( do
                match dr_idx with
                | 0 => readReg DR0
                | 1 => readReg DR1
                | 2 => readReg DR2
                | 3 => readReg DR3
                | 4 => readReg DR6
                | 5 => readReg DR7
                | 6 => readReg DR6
                | _ => readReg DR7 ) : SailM qword )
              (write_system_gpr rm_idx dr_val)
              (finish_system_register_move ()))
          | 35 =>
            (do
              let (dr_idx, rm_idx) ← do (decode_mov_dr pfx)
              let dr_val ← do (read_system_gpr rm_idx)
              let status_reg : Bool := (dr_idx ≥b 4)
              if ((status_reg && ((Sail.BitVec.extractLsb dr_val 63 32) != (zeros
                       (n := ((63 -i 32) +i 1))))) : Bool)
              then (raise_GP0 ())
              else (pure ())
              let status ← do (dr6_with_reserved_bits dr_val)
              let rtm_control ← do
                (pure (shiftr ((← readReg dr6_writable_extra) &&& 0x0000000000010000#64) 5))
              let control :=
                ((dr_val &&& (0x00000000FFFF23FF#64 ||| rtm_control)) ||| 0x0000000000000400#64)
              match dr_idx with
              | 0 => writeReg DR0 dr_val
              | 1 => writeReg DR1 dr_val
              | 2 => writeReg DR2 dr_val
              | 3 => writeReg DR3 dr_val
              | 4 => writeReg DR6 status
              | 5 => writeReg DR7 control
              | 6 => writeReg DR6 status
              | _ => writeReg DR7 control
              (finish_system_register_move ()))
          | 48 =>
            (do
              if (((← readReg cur_cpl) != 0) : Bool)
              then (raise_GP0 ())
              else (pure ())
              (vmx_exit_if_wrmsr ())
              let ecx ← (( do (read_gpr (os := 32) RCX) ) : SailM dword )
              let raw ← (( do
                (pure ((← (read_gpr (os := 32) RDX)) +++ (← (read_gpr (os := 32) RAX)))) ) :
                SailM qword )
              let sysenter_addr := ((ecx == 0x00000175#32) || (ecx == 0x00000176#32))
              let addr_msr ← do
                (pure (((zopz0zKzJ_u ecx 0xC0000100#32) && (zopz0zIzJ_u ecx 0xC0000102#32)) || ((ecx == 0xC0000082#32) || ((ecx == 0x00000600#32) || (((ecx == 0xC0000083#32) && (((← readReg vendor) == Vendor_AMD) || (← readReg kvm_guest))) || (sysenter_addr && ((← readReg vendor) == Vendor_Intel)))))))
              let aux := (ecx == 0xC0000103#32)
              let bad_wait :=
                ((ecx == 0x000000E1#32) && (((Sail.BitVec.extractLsb raw 63 32) != (zeros
                        (n := ((63 -i 32) +i 1)))) || ((BitVec.access raw 1) == 1#1)))
              if (((← (msr_unavailable ecx true)) || ((addr_msr && (! (← (canonical_cpu_address
                             raw)))) || ((invalid_memory_type_write ecx raw) || (bad_wait || (((ecx == 0xC0000080#32) && (← (invalid_efer_write
                                 raw))) || (aux && (((← readReg vendor) == Vendor_Intel) && ((Sail.BitVec.extractLsb
                                   raw 63 32) != (zeros (n := ((63 -i 32) +i 1))))))))))) : Bool)
              then (raise_GP0 ())
              else (pure ())
              let narrow ← do
                (pure ((ecx == 0x00000174#32) || (aux || (((← readReg vendor) == Vendor_AMD) && (sysenter_addr || (ecx == 0xC0000084#32))))))
              let mask : qword :=
                (0x00000000FFFFFFFF#64 ||| (sign_extend (m := 64) (bool_to_bit (! narrow))))
              let msr_val : qword := (raw &&& mask)
              if ((ecx == 0xC0000080#32) : Bool)
              then
                (do
                  writeReg EFER ((Sail.BitVec.extractLsb msr_val 63 11) +++ ((BitVec.access
                        (← readReg EFER) 10) +++ ((Sail.BitVec.extractLsb msr_val 9 8) +++ (0b0000000#7 +++ (BitVec.access
                            msr_val 0)))))
                  (pure (__tlb_flush ())))
              else
                (do
                  if ((ecx == 0x0000003A#32) : Bool)
                  then
                    (do
                      if (((BitVec.access (← readReg ia32_feature_control) 0) == 1#1) : Bool)
                      then (raise_GP0 ())
                      else (pure ())
                      writeReg ia32_feature_control msr_val)
                  else
                    (do
                      if ((ecx == 0xC0000100#32) : Bool)
                      then
                        writeReg SegCache (vectorUpdate (← readReg SegCache) FS
                          { (GetElem?.getElem! (← readReg SegCache) FS) with seg_base := msr_val })
                      else
                        (do
                          if ((ecx == 0xC0000101#32) : Bool)
                          then
                            writeReg SegCache (vectorUpdate (← readReg SegCache) GS
                              { (GetElem?.getElem! (← readReg SegCache) GS) with seg_base := msr_val })
                          else
                            (do
                              if ((ecx == 0xC0000102#32) : Bool)
                              then writeReg KERNEL_GS_BASE msr_val
                              else
                                (do
                                  if ((ecx == 0x00000DA0#32) : Bool)
                                  then
                                    (do
                                      if ((msr_val != (zeros (n := 64))) : Bool)
                                      then (raise_GP0 ())
                                      else (pure ()))
                                  else
                                    (do
                                      if ((is_mtrr ecx) : Bool)
                                      then
                                        (let _ : Unit := (__wrmsr ecx msr_val)
                                        (pure (__tlb_flush ())))
                                      else
                                        (do
                                          if (((ecx == 0x000001C4#32) || (ecx == 0x000001C5#32)) : Bool)
                                          then
                                            (do
                                              if (((msr_val &&& (Complement.complement
                                                       (← (xfd_supported ())))) != (zeros
                                                     (n := 64))) : Bool)
                                              then (raise_GP0 ())
                                              else (pure ())
                                              if ((ecx == 0x000001C4#32) : Bool)
                                              then writeReg IA32_XFD msr_val
                                              else writeReg IA32_XFD_ERR msr_val)
                                          else
                                            (do
                                              if ((ecx == 0x00000D93#32) : Bool)
                                              then
                                                (do
                                                  if (((msr_val &&& (Complement.complement
                                                           (0x00000000800FFFFF#64 : qword))) != (zeros
                                                         (n := 64))) : Bool)
                                                  then (raise_GP0 ())
                                                  else (pure ())
                                                  writeReg IA32_PASID msr_val)
                                              else (msr_write ecx msr_val))))))))))
          | 13 =>
            (do
              let modrm ← do (fetch 1)
              if ((((← readReg vendor) == Vendor_AMD) && ((Sail.BitVec.extractLsb modrm 7 6) == 0b11#2)) : Bool)
              then (raise_UD ())
              else (pure ())
              let _ ← do (modrm_rm modrm pfx)
              (pure ()))
          | op =>
            (do
              if (((24 ≤b op) && (op ≤b 30)) : Bool)
              then
                (do
                  let modrm ← do (fetch 1)
                  let _ ← do (modrm_rm modrm pfx)
                  (pure ()))
              else
                (do
                  match op with
                  | 49 =>
                    (do
                      if ((((BitVec.access (← readReg CR4) 2) == 1#1) && (← do
                             (pure ((← readReg cur_cpl) != 0)))) : Bool)
                      then (raise_GP0 ())
                      else (pure ())
                      (vmx_exit_if_rdtsc ())
                      let tsc ← do (pure ((← (__rdtsc ())) + (← (vmx_tsc_offset ()))))
                      (write_gpr (os := 64) RAX
                        (zero_extend (m := 64) (Sail.BitVec.extractLsb tsc 31 0)))
                      (write_gpr (os := 64) RDX
                        (zero_extend (m := 64) (Sail.BitVec.extractLsb tsc 63 32))))
                  | 51 =>
                    (do
                      (vmx_exit_if_rdpmc ())
                      (raise_GP0 ()))
                  | 52 => (exec_sysenter ())
                  | 53 =>
                    (do
                      (exec_sysexit pfx)
                      writeReg umonitor_armed false)
                  | 50 =>
                    (do
                      if (((← readReg cur_cpl) != 0) : Bool)
                      then (raise_GP0 ())
                      else (pure ())
                      (vmx_exit_if_rdmsr ())
                      let ecx ← (( do (read_gpr (os := 32) RCX) ) : SailM dword )
                      if ((← (msr_unavailable ecx false)) : Bool)
                      then (raise_GP0 ())
                      else (pure ())
                      let msr ← (( do
                        match ecx with
                        | 0xC0000080 => readReg EFER
                        | 0x0000003A => readReg ia32_feature_control
                        | 0x00000DA0 => (pure (zeros (n := 64)))
                        | 0x000000E1 => (msr_read ecx)
                        | 0x000001C4 => readReg IA32_XFD
                        | 0x000001C5 => readReg IA32_XFD_ERR
                        | 0x00000D93 => readReg IA32_PASID
                        | 0xC0000100 =>
                          (pure (GetElem?.getElem! (← readReg SegCache) FS).seg_base)
                        | 0xC0000101 =>
                          (pure (GetElem?.getElem! (← readReg SegCache) GS).seg_base)
                        | 0xC0000102 => readReg KERNEL_GS_BASE
                        | 0x00000480 => (pure VMX_BASIC)
                        | 0x00000481 => (pure VMX_PINBASED_CTLS)
                        | 0x00000482 => (pure VMX_PROCBASED_CTLS)
                        | 0x00000483 => (pure VMX_EXIT_CTLS)
                        | 0x00000484 => (pure VMX_ENTRY_CTLS)
                        | 0x00000485 => (pure 0x0000000000040160#64)
                        | 0x00000486 => (pure VMX_CR0_FIXED0)
                        | 0x00000487 => (pure VMX_CR0_FIXED1)
                        | 0x00000488 => (pure VMX_CR4_FIXED0)
                        | 0x00000489 => (cr4_supported_mask ())
                        | 0x0000048A => (pure 0x000000000000002C#64)
                        | 0x0000048B => (pure VMX_PROCBASED_CTLS2)
                        | 0x0000048C => (pure 0x00000F0106134141#64)
                        | 0x0000048D => (pure VMX_TRUE_PINBASED_CTLS)
                        | 0x0000048E => (pure VMX_TRUE_PROCBASED_CTLS)
                        | 0x0000048F => (pure VMX_TRUE_EXIT_CTLS)
                        | 0x00000490 => (pure VMX_TRUE_ENTRY_CTLS)
                        | 0x00000491 => (pure 0x0000000000000001#64)
                        | 0x00000492 => (pure 0x0000000000000000#64)
                        | _ => (msr_read ecx) ) : SailM qword )
                      let mask : qword :=
                        (sign_extend (m := 64) (bool_to_bit (ecx == 0x00000010#32)))
                      let value ← do (pure (msr + ((← (vmx_tsc_offset ())) &&& mask)))
                      (write_gpr (os := 64) RAX
                        (zero_extend (m := 64) (Sail.BitVec.extractLsb value 31 0)))
                      (write_gpr (os := 64) RDX
                        (zero_extend (m := 64) (Sail.BitVec.extractLsb value 63 32))))
                  | op =>
                    (do
                      if (((64 ≤b op) && (op ≤b 79)) : Bool)
                      then
                        (do
                          let cc : cc_idx := (op -i 64)
                          let os ← do (opsize pfx)
                          let (reg, src) ← do (fetch_modrm pfx)
                          if ((((← readReg cur_mode) == CompatibilityMode) && (os == 32)) : Bool)
                          then
                            (do
                              let kept ← (( do
                                (pure (zero_extend (m := 64) (← (read_gpr_ref (os := 32) reg)))) )
                                : SailM qword )
                              (write_gpr_ref (os := 64) reg
                                (blend kept (← (gpr32_result (← (read_rm_val (os := 32) src))))
                                  (← (eval_cc cc)))))
                          else
                            (write_gpr_ref (os := os) reg
                              (blend (← (read_gpr_ref (os := os) reg))
                                (← (read_rm_val (os := os) src)) (← (eval_cc cc)))))
                      else
                        (do
                          match op with
                          | 119 =>
                            (do
                              if ((bne (get_mandatory_prefix pfx) MP_NONE) : Bool)
                              then (raise_UD ())
                              else (pure ())
                              (check_cr0_sse ())
                              (check_pending_x87 ())
                              (x87_set_top 0)
                              writeReg x87_tw 0xFFFF#16
                              writeReg x87_mmx_last true)
                          | op =>
                            (do
                              if (((128 ≤b op) && (op ≤b 143)) : Bool)
                              then
                                (do
                                  let cc : cc_idx := (op -i 128)
                                  let rs ← do (opsize_rel pfx)
                                  let offset ← (( do
                                    (pure (sign_extend (m := 64) (← (fetch (Int.tdiv rs 8))))) ) :
                                    SailM qword )
                                  if (((← (eval_cc cc)) == 1#1) : Bool)
                                  then
                                    (do
                                      let os ← do (opsize_forced64 pfx)
                                      (branch_near (← (relative_target os offset))))
                                  else (pure ()))
                              else
                                (do
                                  if (((144 ≤b op) && (op ≤b 159)) : Bool)
                                  then
                                    (do
                                      let cc : cc_idx := (op -i 144)
                                      let modrm ← do (fetch 1)
                                      let dest ← do (modrm_rm modrm pfx)
                                      (write_rm_val (os := 8) dest
                                        (zero_extend (m := 8) (← (eval_cc cc)))))
                                  else
                                    (do
                                      match op with
                                      | 174 =>
                                        (do
                                          let (reg_field, dest) ← do (fetch_modrm_raw pfx)
                                          let is_reg : Bool :=
                                            match dest with
                                            | .RM_reg _ => true
                                            | .RM_mem _ => false
                                          if (((reg_field ≤b 1) && (← do
                                                 if (((← readReg vendor) == Vendor_AMD) : Bool)
                                                 then (pure (! pfx.has_rep))
                                                 else (pure (! is_reg)))) : Bool)
                                          then (check_cr0_x87 ())
                                          else (pure ())
                                          let ptwrite ← (( do
                                            (pure ((reg_field == 4) && ((← readReg has_ptwrite) && (! pfx.has_opsize))))
                                            ) : SailM Bool )
                                          let defined ← (( do
                                            match ((get_mandatory_prefix pfx), is_reg) with
                                            | (.MP_NONE, false) => (pure true)
                                            | (.MP_NONE, true) => (pure (reg_field ≥b 5))
                                            | (.MP_66, false) =>
                                              (pure (((reg_field == 6) && (← readReg has_clwb)) || ((reg_field == 7) && (← readReg has_clflushopt))))
                                            | (.MP_66, true) => (pure (reg_field == 6))
                                            | (.MP_F3, true) =>
                                              (pure ((reg_field ≤b 3) || ((reg_field == 6) || ptwrite)))
                                            | (.MP_F3, false) => (pure ptwrite)
                                            | (.MP_F2, true) => (pure (reg_field == 6))
                                            | _ => (pure false) ) : SailM Bool )
                                          if ((! defined) : Bool)
                                          then (raise_UD ())
                                          else (pure ())
                                          if ((ptwrite && pfx.has_rep) : Bool)
                                          then
                                            (do
                                              match dest with
                                              | .RM_reg _ => (pure ())
                                              | .RM_mem m =>
                                                (do
                                                  let addr ← do
                                                    (seg_linear m
                                                      (if (pfx.rex_w : Bool)
                                                      then 8
                                                      else 4))
                                                  (check_operand_ac addr
                                                    (0#1 +++ ((bool_to_bit pfx.rex_w) +++ 0b11#2)))
                                                  let _ ← do
                                                    if (pfx.rex_w : Bool)
                                                    then (read_mem_data (n := 64) addr)
                                                    else
                                                      (pure (zero_extend (m := 64)
                                                          (← (read_mem_data (n := 32) addr))))
                                                  (pure ())))
                                          else
                                            (do
                                              if ((pfx.has_rep && (reg_field ≤b 3)) : Bool)
                                              then
                                                (do
                                                  if (((! (← readReg has_fsgsbase)) || ((bne
                                                           (← readReg cur_mode) LongMode) || ((BitVec.access
                                                             (← readReg CR4) 16) != 1#1))) : Bool)
                                                  then (raise_UD ())
                                                  else (pure ())
                                                  let seg : segreg_idx :=
                                                    if (((reg_field == 0) || (reg_field == 2)) : Bool)
                                                    then FS
                                                    else GS
                                                  match dest with
                                                  | .RM_reg r =>
                                                    (do
                                                      if ((reg_field ≤b 1) : Bool)
                                                      then
                                                        (do
                                                          if (pfx.rex_w : Bool)
                                                          then
                                                            (write_gpr_ref (os := 64) r
                                                              (GetElem?.getElem!
                                                                (← readReg SegCache) seg).seg_base)
                                                          else
                                                            (write_gpr_ref (os := ((31 -i 0) +i 1))
                                                              r
                                                              (Sail.BitVec.extractLsb
                                                                (GetElem?.getElem!
                                                                  (← readReg SegCache) seg).seg_base
                                                                31 0)))
                                                      else
                                                        (do
                                                          let base ← (( do
                                                            if (pfx.rex_w : Bool)
                                                            then (read_gpr_ref (os := 64) r)
                                                            else
                                                              (pure (zero_extend (m := 64)
                                                                  (← (read_gpr_ref (os := 32) r))))
                                                            ) : SailM qword )
                                                          (check_canonical_range seg base 1)
                                                          writeReg SegCache (vectorUpdate
                                                            (← readReg SegCache) seg
                                                            { (GetElem?.getElem!
                                                              (← readReg SegCache) seg) with seg_base := base })))
                                                  | .RM_mem _ => (raise_UD ()))
                                              else
                                                (do
                                                  match reg_field with
                                                  | 0 =>
                                                    (do
                                                      match dest with
                                                      | .RM_mem m =>
                                                        (do
                                                          (check_memref_alignment m 16)
                                                          (exec_fxsave
                                                            (← (fx_area m pfx Seg_Write))
                                                            pfx.rex_w))
                                                      | _ => (raise_UD ()))
                                                  | 1 =>
                                                    (do
                                                      match dest with
                                                      | .RM_mem m =>
                                                        (do
                                                          (check_memref_alignment m 16)
                                                          (exec_fxrstor
                                                            (← (fx_area m pfx Seg_Read)) pfx.rex_w))
                                                      | _ => (raise_UD ()))
                                                  | 2 =>
                                                    (do
                                                      (check_legacy_sse ())
                                                      (load_mxcsr (← (read_mem_rm (n := 32) dest))))
                                                  | 3 =>
                                                    (do
                                                      (check_legacy_sse ())
                                                      (write_mem_rm (n := 32) dest
                                                        (← readReg MXCSR)))
                                                  | 4 =>
                                                    (do
                                                      match dest with
                                                      | .RM_mem m =>
                                                        (do
                                                          (check_xsave_enabled true)
                                                          (check_cr0_ts ())
                                                          let mask ← (( do
                                                            (pure ((← (read_gpr (os := 32) RDX)) +++ (← (read_gpr
                                                                    (os := 32) RAX)))) ) : SailM
                                                            qword )
                                                          (exec_xsave
                                                            (← (xsave_area_base m pfx Seg_Write))
                                                            mask pfx.rex_w))
                                                      | .RM_reg _ => (raise_UD ()))
                                                  | 5 =>
                                                    (do
                                                      match dest with
                                                      | .RM_mem m =>
                                                        (do
                                                          (check_xsave_enabled true)
                                                          (check_cr0_ts ())
                                                          let mask ← (( do
                                                            (pure ((← (read_gpr (os := 32) RDX)) +++ (← (read_gpr
                                                                    (os := 32) RAX)))) ) : SailM
                                                            qword )
                                                          (exec_xrstor
                                                            (← (xsave_area_base m pfx Seg_Read))
                                                            mask pfx.rex_w))
                                                      | .RM_reg _ => (mem_barrier Barrier_LFENCE))
                                                  | 6 =>
                                                    (do
                                                      match dest with
                                                      | .RM_mem m =>
                                                        (do
                                                          if (pfx.has_opsize : Bool)
                                                          then (cache_line_access m)
                                                          else
                                                            (do
                                                              (check_xsave_enabled
                                                                (← readReg has_xsaveopt))
                                                              (check_cr0_ts ())
                                                              let mask ← (( do
                                                                (pure ((← (read_gpr (os := 32) RDX)) +++ (← (read_gpr
                                                                        (os := 32) RAX)))) ) : SailM
                                                                qword )
                                                              (exec_xsaveopt
                                                                (← (xsave_area_base m pfx
                                                                    Seg_Write)) mask pfx.rex_w)))
                                                      | .RM_reg r =>
                                                        (do
                                                          match (get_mandatory_prefix pfx) with
                                                          | .MP_NONE => (mem_barrier Barrier_MFENCE)
                                                          | .MP_66 => (exec_tpause_umwait r false)
                                                          | .MP_F2 => (exec_tpause_umwait r true)
                                                          | .MP_F3 => (exec_umonitor r pfx)))
                                                  | _ =>
                                                    (do
                                                      match dest with
                                                      | .RM_mem m => (cache_line_access m)
                                                      | .RM_reg _ => (mem_barrier Barrier_SFENCE)))))
                                      | 162 =>
                                        (do
                                          (vmx_exit_cpuid ())
                                          let leaf ← (( do (read_gpr (os := 32) RAX) ) : SailM
                                            dword )
                                          let subleaf ← (( do (read_gpr (os := 32) RCX) ) : SailM
                                            dword )
                                          let (eax, ebx, ecx, edx) ← do (cpuid leaf subleaf)
                                          (write_gpr (os := 64) RAX (zero_extend (m := 64) eax))
                                          (write_gpr (os := 64) RBX (zero_extend (m := 64) ebx))
                                          (write_gpr (os := 64) RCX (zero_extend (m := 64) ecx))
                                          (write_gpr (os := 64) RDX (zero_extend (m := 64) edx)))
                                      | 160 => (push_segreg (← (opsize_default64 pfx)) FS)
                                      | 161 =>
                                        (load_data_segment_register FS
                                          (← (pop_selector (← (opsize_default64 pfx)))))
                                      | 163 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, src) ← do (fetch_modrm pfx)
                                          let bit_idx ← do (read_gpr_ref (os := os) reg)
                                          let (adj_rm, bit_num) ← do
                                            (bt_adjust (os := os) pfx src bit_idx)
                                          writeReg CF (BitVec.access
                                            (← (read_rm_val (os := os) adj_rm)) bit_num)
                                          writeReg OF (← (undefined_bitvector 1))
                                          writeReg SF (← (undefined_bitvector 1))
                                          writeReg AF (← (undefined_bitvector 1))
                                          writeReg PF (← (undefined_bitvector 1)))
                                      | 164 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          let count ← do (fetch 1)
                                          (write_rm_val (os := os) dest
                                            (← (exec_shld (os := os)
                                                (← (read_rmw (os := os) dest))
                                                (← (read_gpr_ref (os := os) reg)) count))))
                                      | 165 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          let count ← (( do (read_gpr (os := 8) RCX) ) : SailM
                                            byte )
                                          (write_rm_val (os := os) dest
                                            (← (exec_shld (os := os)
                                                (← (read_rmw (os := os) dest))
                                                (← (read_gpr_ref (os := os) reg)) count))))
                                      | 168 => (push_segreg (← (opsize_default64 pfx)) GS)
                                      | 169 =>
                                        (load_data_segment_register GS
                                          (← (pop_selector (← (opsize_default64 pfx)))))
                                      | 170 => (exec_rsm ())
                                      | 171 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          (check_lock_rm pfx dest false)
                                          let bit_idx ← do (read_gpr_ref (os := os) reg)
                                          let (adj_rm, bit_num) ← do
                                            (bt_adjust (os := os) pfx dest bit_idx)
                                          let x ← do (read_rmw (os := os) adj_rm)
                                          writeReg CF (BitVec.access x bit_num)
                                          let x := (BitVec.update x bit_num 1#1)
                                          (write_rm_val (os := (Sail.BitVec.length x)) adj_rm x)
                                          writeReg OF (← (undefined_bitvector 1))
                                          writeReg SF (← (undefined_bitvector 1))
                                          writeReg AF (← (undefined_bitvector 1))
                                          writeReg PF (← (undefined_bitvector 1)))
                                      | 172 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          let count ← do (fetch 1)
                                          (write_rm_val (os := os) dest
                                            (← (exec_shrd (os := os)
                                                (← (read_rmw (os := os) dest))
                                                (← (read_gpr_ref (os := os) reg)) count))))
                                      | 173 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          let count ← (( do (read_gpr (os := 8) RCX) ) : SailM
                                            byte )
                                          (write_rm_val (os := os) dest
                                            (← (exec_shrd (os := os)
                                                (← (read_rmw (os := os) dest))
                                                (← (read_gpr_ref (os := os) reg)) count))))
                                      | 175 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, src) ← do (fetch_modrm pfx)
                                          let a ← do (read_gpr_ref (os := os) reg)
                                          let b ← do (read_rm_val (os := os) src)
                                          let product : Int :=
                                            ((BitVec.toInt ((sign_extend (m := 64) a) : qword)) *i (BitVec.toInt
                                                ((sign_extend (m := 64) b) : qword)))
                                          let result : qword := (to_bits_truncate (l := 64) product)
                                          let w := (to_bits_truncate (l := (os *i 2)) product)
                                          writeReg CF (is_nonzero
                                            ((Sail.BitVec.extractLsb w ((os *i 2) -i 1) os) ^^^ (sign_extend
                                                (m := ((((os *i 2) -i 1) -i os) +i 1))
                                                (BitVec.access w (os -i 1)))))
                                          writeReg OF (← readReg CF)
                                          writeReg SF (← (undefined_bitvector 1))
                                          writeReg ZF (← (undefined_bitvector 1))
                                          writeReg AF (← (undefined_bitvector 1))
                                          writeReg PF (← (undefined_bitvector 1))
                                          (write_gpr_ref (os := os) reg
                                            (to_bits_truncate (l := os) product)))
                                      | 179 =>
                                        (do
                                          let os ← do (opsize pfx)
                                          let (reg, dest) ← do (fetch_modrm pfx)
                                          (check_lock_rm pfx dest false)
                                          let bit_idx ← do (read_gpr_ref (os := os) reg)
                                          let (adj_rm, bit_num) ← do
                                            (bt_adjust (os := os) pfx dest bit_idx)
                                          let x ← do (read_rmw (os := os) adj_rm)
                                          writeReg CF (BitVec.access x bit_num)
                                          let x := (BitVec.update x bit_num 0#1)
                                          (write_rm_val (os := os) adj_rm x)
                                          writeReg OF (← (undefined_bitvector 1))
                                          writeReg SF (← (undefined_bitvector 1))
                                          writeReg AF (← (undefined_bitvector 1))
                                          writeReg PF (← (undefined_bitvector 1)))
                                      | op =>
                                        (do
                                          if (((op == 178) || ((op == 180) || (op == 181))) : Bool)
                                          then
                                            (do
                                              let os ← do
                                                (far_pointer_offset_size (← (opsize pfx)))
                                              let (reg, src) ← do (fetch_modrm pfx)
                                              match src with
                                              | .RM_mem m =>
                                                (do
                                                  let (far_offset, selector) ← do
                                                    (read_far_pointer os
                                                      (← (get_address_size pfx)) m)
                                                  let seg : segreg_idx :=
                                                    match op with
                                                    | 178 => SS
                                                    | 180 => FS
                                                    | _ => GS
                                                  (load_data_segment_register seg selector)
                                                  (write_gpr_ref (os := (((os -i 1) -i 0) +i 1)) reg
                                                    (Sail.BitVec.extractLsb far_offset (os -i 1) 0)))
                                              | .RM_reg _ => (raise_UD ()))
                                          else
                                            (do
                                              if (((op == 176) || (op == 177)) : Bool)
                                              then
                                                (do
                                                  let os ← (( do
                                                    if ((op == 176) : Bool)
                                                    then (pure 8)
                                                    else (opsize pfx) ) : SailM Int )
                                                  let (reg, dest) ← do (fetch_modrm pfx)
                                                  (check_lock_rm pfx dest false)
                                                  let dest_val ← do (read_rmw (os := os) dest)
                                                  let acc ← do (read_gpr (os := os) RAX)
                                                  let src ← do (read_gpr_ref (os := os) reg)
                                                  (update_flags_sub (acc - dest_val) acc dest_val)
                                                  if ((os == 32) : Bool)
                                                  then
                                                    (do
                                                      match dest with
                                                      | .RM_mem m =>
                                                        (write_memref_val
                                                          (os := (Sail.BitVec.length src)) m
                                                          (blend dest_val src (← readReg ZF)))
                                                      | .RM_reg r =>
                                                        writeReg GPR (vectorUpdate (← readReg GPR)
                                                          r.gpr_idx
                                                          (blend
                                                            (GetElem?.getElem! (← readReg GPR)
                                                              r.gpr_idx) (← (gpr32_result src))
                                                            (← readReg ZF)))
                                                      writeReg GPR (vectorUpdate (← readReg GPR)
                                                        RAX
                                                        (blend (← (gpr32_result dest_val))
                                                          (GetElem?.getElem! (← readReg GPR) RAX)
                                                          (← readReg ZF))))
                                                  else
                                                    (do
                                                      (write_rm_val (os := os) dest
                                                        (blend dest_val src (← readReg ZF)))
                                                      (write_gpr (os := (Sail.BitVec.length src))
                                                        RAX
                                                        (blend dest_val
                                                          (← (read_gpr (os := os) RAX))
                                                          (← readReg ZF)))))
                                              else
                                                (do
                                                  match op with
                                                  | 182 =>
                                                    (do
                                                      let os ← do (opsize pfx)
                                                      let (reg, src) ← do (fetch_modrm pfx)
                                                      (write_gpr_ref (os := os) reg
                                                        (zero_extend (m := os)
                                                          (← (read_rm_val (os := 8) src)))))
                                                  | 183 =>
                                                    (do
                                                      let os ← do (opsize pfx)
                                                      let (reg, src) ← do (fetch_modrm pfx)
                                                      (write_gpr_ref (os := os) reg
                                                        (zero_extend (m := os)
                                                          (← (read_mov_rm (n := 16) src)))))
                                                  | 186 =>
                                                    (do
                                                      let os ← do (opsize pfx)
                                                      let (reg_field, dest) ← do
                                                        (fetch_modrm_raw pfx)
                                                      if ((pfx.has_lock && (reg_field == 4)) : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      (check_lock_rm pfx dest false)
                                                      if ((reg_field <b 4) : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      let imm ← do (fetch 1)
                                                      let x ← do
                                                        if ((reg_field == 4) : Bool)
                                                        then (read_rm_val (os := os) dest)
                                                        else (read_rmw (os := os) dest)
                                                      let bit_num : Nat :=
                                                        (Int.tmod (BitVec.toNatInt imm) os)
                                                      assert (bit_num <b os) "insn_baseline.sail:2362.25-2362.26"
                                                      writeReg CF (BitVec.access x bit_num)
                                                      match reg_field with
                                                      | 4 => (pure ())
                                                      | 5 =>
                                                        (do
                                                          let x := (BitVec.update x bit_num 1#1)
                                                          (write_rm_val
                                                            (os := (Sail.BitVec.length x)) dest x))
                                                      | 6 =>
                                                        (do
                                                          let x := (BitVec.update x bit_num 0#1)
                                                          (write_rm_val
                                                            (os := (Sail.BitVec.length x)) dest x))
                                                      | 7 =>
                                                        (do
                                                          let x :=
                                                            (BitVec.update x bit_num
                                                              (Complement.complement
                                                                (BitVec.access x bit_num)))
                                                          (write_rm_val
                                                            (os := (Sail.BitVec.length x)) dest x))
                                                      | _ => (raise_UD ())
                                                      writeReg OF (← (undefined_bitvector 1))
                                                      writeReg SF (← (undefined_bitvector 1))
                                                      writeReg AF (← (undefined_bitvector 1))
                                                      writeReg PF (← (undefined_bitvector 1)))
                                                  | 187 =>
                                                    (do
                                                      let os ← do (opsize pfx)
                                                      let (reg, dest) ← do (fetch_modrm pfx)
                                                      (check_lock_rm pfx dest false)
                                                      let bit_idx ← do
                                                        (read_gpr_ref (os := os) reg)
                                                      let (adj_rm, bit_num) ← do
                                                        (bt_adjust (os := os) pfx dest bit_idx)
                                                      let x ← do (read_rmw (os := os) adj_rm)
                                                      writeReg CF (BitVec.access x bit_num)
                                                      let x :=
                                                        (BitVec.update x bit_num
                                                          (Complement.complement
                                                            (BitVec.access x bit_num)))
                                                      (write_rm_val (os := os) adj_rm x)
                                                      writeReg OF (← (undefined_bitvector 1))
                                                      writeReg SF (← (undefined_bitvector 1))
                                                      writeReg AF (← (undefined_bitvector 1))
                                                      writeReg PF (← (undefined_bitvector 1)))
                                                  | 188 =>
                                                    (do
                                                      let os ← do (opsize pfx)
                                                      let (reg, src) ← do (fetch_modrm pfx)
                                                      if (pfx.has_lock : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      if ((pfx.has_rep && (← readReg has_bmi1)) : Bool)
                                                      then
                                                        (do
                                                          let src_val ← do
                                                            (read_rm_val (os := os) src)
                                                          let count ← do (ctz src_val)
                                                          let result : qword :=
                                                            (to_bits_truncate (l := 64) count)
                                                          (write_gpr_ref
                                                            (os := ((((Sail.BitVec.length src_val) -i 1) -i 0) +i 1))
                                                            reg
                                                            (Sail.BitVec.extractLsb result (os -i 1)
                                                              0))
                                                          writeReg CF (is_zero src_val)
                                                          writeReg ZF (BitVec.access src_val 0)
                                                          writeReg OF (← (undefined_bitvector 1))
                                                          writeReg SF (← (undefined_bitvector 1))
                                                          writeReg AF (← (undefined_bitvector 1))
                                                          writeReg PF (← (undefined_bitvector 1)))
                                                      else
                                                        (do
                                                          let src_val ← do
                                                            (read_rm_val (os := os) src)
                                                          let zf : (BitVec 1) := (is_zero src_val)
                                                          let idx ← do (ctz src_val)
                                                          let result : qword :=
                                                            (to_bits_truncate (l := 64) idx)
                                                          (finish_bit_scan
                                                            (os := ((((Sail.BitVec.length src_val) -i 1) -i 0) +i 1))
                                                            reg
                                                            (Sail.BitVec.extractLsb result (os -i 1)
                                                              0) zf)))
                                                  | 189 =>
                                                    (do
                                                      let os ← do (opsize pfx)
                                                      let (reg, src) ← do (fetch_modrm pfx)
                                                      if (pfx.has_lock : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      if ((pfx.has_rep && (← readReg has_lzcnt)) : Bool)
                                                      then
                                                        (do
                                                          let src_val ← do
                                                            (read_rm_val (os := os) src)
                                                          let count ← do (clz src_val)
                                                          let result : qword :=
                                                            (to_bits_truncate (l := 64) count)
                                                          (write_gpr_ref
                                                            (os := ((((Sail.BitVec.length src_val) -i 1) -i 0) +i 1))
                                                            reg
                                                            (Sail.BitVec.extractLsb result (os -i 1)
                                                              0))
                                                          writeReg CF (is_zero src_val)
                                                          writeReg ZF (BitVec.access src_val
                                                            (os -i 1))
                                                          writeReg OF (← (undefined_bitvector 1))
                                                          writeReg SF (← (undefined_bitvector 1))
                                                          writeReg AF (← (undefined_bitvector 1))
                                                          writeReg PF (← (undefined_bitvector 1)))
                                                      else
                                                        (do
                                                          let src_val ← do
                                                            (read_rm_val (os := os) src)
                                                          let zf : (BitVec 1) := (is_zero src_val)
                                                          let idx ← (( do
                                                            (bsr
                                                              ((zero_extend (m := (63 +i 1)) src_val) ||| 0x0000000000000001#64))
                                                            ) : SailM Nat )
                                                          let result : qword :=
                                                            (to_bits_truncate (l := 64) idx)
                                                          (finish_bit_scan
                                                            (os := ((((Sail.BitVec.length src_val) -i 1) -i 0) +i 1))
                                                            reg
                                                            (Sail.BitVec.extractLsb result (os -i 1)
                                                              0) zf)))
                                                  | 190 =>
                                                    (do
                                                      let os ← do (opsize pfx)
                                                      let (reg, src) ← do (fetch_modrm pfx)
                                                      let sx ← (( do
                                                        (pure (sign_extend (m := 64)
                                                            (← (read_rm_val (os := 8) src)))) ) :
                                                        SailM qword )
                                                      (write_gpr_ref (os := (((os -i 1) -i 0) +i 1))
                                                        reg (Sail.BitVec.extractLsb sx (os -i 1) 0)))
                                                  | 191 =>
                                                    (do
                                                      let os ← do (opsize pfx)
                                                      let (reg, src) ← do (fetch_modrm pfx)
                                                      let sx ← (( do
                                                        (pure (sign_extend (m := 64)
                                                            (← (read_mov_rm (n := 16) src)))) ) :
                                                        SailM qword )
                                                      (write_gpr_ref (os := (((os -i 1) -i 0) +i 1))
                                                        reg (Sail.BitVec.extractLsb sx (os -i 1) 0)))
                                                  | 192 =>
                                                    (do
                                                      let (reg, dest) ← do (fetch_modrm pfx)
                                                      (check_lock_rm pfx dest false)
                                                      match dest with
                                                      | .RM_reg dst => (exec_xadd dst reg 8)
                                                      | .RM_mem m =>
                                                        (do
                                                          let mem_val ← (( do
                                                            (read_rmw_mem (n := 8) m) ) : SailM byte
                                                            )
                                                          let reg_val ← (( do
                                                            (read_gpr_ref (os := 8) reg) ) : SailM
                                                            byte )
                                                          let sum : byte := (mem_val + reg_val)
                                                          (write_memref_val (os := 8) m sum)
                                                          (write_gpr_ref (os := 8) reg mem_val)
                                                          (update_flags_add sum mem_val reg_val)))
                                                  | 193 =>
                                                    (do
                                                      let os ← do (opsize pfx)
                                                      let (reg, dest) ← do (fetch_modrm pfx)
                                                      (check_lock_rm pfx dest false)
                                                      match dest with
                                                      | .RM_reg dst => (exec_xadd dst reg os)
                                                      | .RM_mem _ =>
                                                        (do
                                                          let mem_val ← do
                                                            (read_rmw (os := os) dest)
                                                          let reg_val ← do
                                                            (read_gpr_ref (os := os) reg)
                                                          let sum := (mem_val + reg_val)
                                                          (write_rm_val (os := os) dest sum)
                                                          (write_gpr_ref
                                                            (os := (Sail.BitVec.length sum)) reg
                                                            mem_val)
                                                          (update_flags_add sum mem_val reg_val)))
                                                  | 184 =>
                                                    (do
                                                      let mp := (get_mandatory_prefix pfx)
                                                      if ((bne mp MP_F3) : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      if ((! (← readReg has_popcnt)) : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      let os ← do (opsize pfx)
                                                      let (reg, src) ← do (fetch_modrm pfx)
                                                      if (pfx.has_lock : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      let src_val ← do
                                                        (read_rm_val (os := os) src)
                                                      let count ← (( do
                                                        (popcount
                                                          ((zero_extend (m := 64) src_val) : qword))
                                                        ) : SailM Nat )
                                                      writeReg OF 0#1
                                                      writeReg SF 0#1
                                                      writeReg AF 0#1
                                                      writeReg CF 0#1
                                                      writeReg PF 0#1
                                                      writeReg ZF (is_zero src_val)
                                                      let result : qword :=
                                                        (to_bits_truncate (l := 64) count)
                                                      (write_gpr_ref
                                                        (os := ((((Sail.BitVec.length src_val) -i 1) -i 0) +i 1))
                                                        reg
                                                        (Sail.BitVec.extractLsb result (os -i 1) 0)))
                                                  | 195 =>
                                                    (do
                                                      if ((bne (get_mandatory_prefix pfx) MP_NONE) : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      let os : Int :=
                                                        if (pfx.rex_w : Bool)
                                                        then 64
                                                        else 32
                                                      let (reg, dest) ← do (fetch_modrm pfx)
                                                      (write_mem_rm (n := os) dest
                                                        (← (read_gpr_ref (os := os) reg))))
                                                  | 199 =>
                                                    (do
                                                      let modrm ← do (fetch 1)
                                                      let reg_field :=
                                                        (BitVec.toNatInt
                                                          (Sail.BitVec.extractLsb modrm 5 3))
                                                      let mp := (get_mandatory_prefix pfx)
                                                      let is_reg :=
                                                        ((Sail.BitVec.extractLsb modrm 7 6) == 0b11#2)
                                                      if (((← readReg in_vmx_non_root) && ((! is_reg) && (! pfx.has_lock))) : Bool)
                                                      then
                                                        (do
                                                          if (((reg_field == 6) && (bne mp MP_F2)) : Bool)
                                                          then
                                                            (do
                                                              let reason :=
                                                                if ((mp == MP_F3) : Bool)
                                                                then VMEXIT_VMXON
                                                                else
                                                                  (if ((mp == MP_66) : Bool)
                                                                  then VMEXIT_VMCLEAR
                                                                  else VMEXIT_VMPTRLD)
                                                              (vmx_intercept_operand reason modrm
                                                                pfx))
                                                          else
                                                            (do
                                                              if (((reg_field == 7) && (mp == MP_NONE)) : Bool)
                                                              then
                                                                (vmx_intercept_operand
                                                                  VMEXIT_VMPTRST modrm pfx)
                                                              else (pure ())))
                                                      else (pure ())
                                                      let dest ← do (modrm_rm modrm pfx)
                                                      let defined ← (( do
                                                        match (reg_field, is_reg) with
                                                        | (1, false) => (pure true)
                                                        | (r, false) =>
                                                          (do
                                                            if (((3 ≤b r) && (r ≤b 5)) : Bool)
                                                            then (pure (mp == MP_NONE))
                                                            else
                                                              (do
                                                                match (r, false) with
                                                                | (6, false) =>
                                                                  (pure (bne mp MP_F2))
                                                                | (7, false) =>
                                                                  (pure (mp == MP_NONE))
                                                                | _ => throw Error.Exit))
                                                        | (6, true) =>
                                                          (pure ((mp == MP_NONE) || (mp == MP_66)))
                                                        | (7, true) => (pure (bne mp MP_F2))
                                                        | _ => (pure false) ) : SailM Bool )
                                                      if (((! defined) || (pfx.has_lock && (reg_field != 1))) : Bool)
                                                      then (raise_UD ())
                                                      else (pure ())
                                                      match reg_field with
                                                      | 1 =>
                                                        (do
                                                          match dest with
                                                          | .RM_mem m =>
                                                            (do
                                                              if (pfx.rex_w : Bool)
                                                              then
                                                                (do
                                                                  if ((! (← readReg has_cx16)) : Bool)
                                                                  then (raise_UD ())
                                                                  else (pure ())
                                                                  (check_memref_alignment m 16)
                                                                  let mem_val ← (( do
                                                                    (read_rmw_mem (n := 128) m) ) :
                                                                    SailM (BitVec 128) )
                                                                  let mem_lo : qword :=
                                                                    (Sail.BitVec.extractLsb mem_val
                                                                      63 0)
                                                                  let mem_hi : qword :=
                                                                    (Sail.BitVec.extractLsb mem_val
                                                                      127 64)
                                                                  let eq ← (( do
                                                                    (pure ((is_eq
                                                                          (← (read_gpr (os := 64)
                                                                              RAX)) mem_lo) &&& (is_eq
                                                                          (← (read_gpr (os := 64)
                                                                              RDX)) mem_hi))) ) :
                                                                    SailM (BitVec 1) )
                                                                  (write_mem_ref (n := 128) m
                                                                    (blend mem_val
                                                                      ((← (read_gpr (os := 64) RCX)) +++ (← (read_gpr
                                                                            (os := 64) RBX))) eq))
                                                                  writeReg ZF eq
                                                                  (write_gpr (os := 64) RAX
                                                                    (blend mem_lo
                                                                      (← (read_gpr (os := 64) RAX))
                                                                      eq))
                                                                  (write_gpr (os := 64) RDX
                                                                    (blend mem_hi
                                                                      (← (read_gpr (os := 64) RDX))
                                                                      eq)))
                                                              else
                                                                (do
                                                                  let mem_val ← (( do
                                                                    (read_rmw_mem (n := 64) m) ) :
                                                                    SailM qword )
                                                                  let mem_lo : dword :=
                                                                    (Sail.BitVec.extractLsb mem_val
                                                                      31 0)
                                                                  let mem_hi : dword :=
                                                                    (Sail.BitVec.extractLsb mem_val
                                                                      63 32)
                                                                  let eq ← (( do
                                                                    (pure ((is_eq
                                                                          (← (read_gpr (os := 32)
                                                                              RAX)) mem_lo) &&& (is_eq
                                                                          (← (read_gpr (os := 32)
                                                                              RDX)) mem_hi))) ) :
                                                                    SailM (BitVec 1) )
                                                                  (write_memref_val (os := 64) m
                                                                    (blend mem_val
                                                                      ((← (read_gpr (os := 32) RCX)) +++ (← (read_gpr
                                                                            (os := 32) RBX))) eq))
                                                                  writeReg ZF eq
                                                                  writeReg GPR (vectorUpdate
                                                                    (← readReg GPR) RAX
                                                                    (blend
                                                                      (← (gpr32_result mem_lo))
                                                                      (GetElem?.getElem!
                                                                        (← readReg GPR) RAX) eq))
                                                                  writeReg GPR (vectorUpdate
                                                                    (← readReg GPR) RDX
                                                                    (blend
                                                                      (← (gpr32_result mem_hi))
                                                                      (GetElem?.getElem!
                                                                        (← readReg GPR) RDX) eq))))
                                                          | .RM_reg _ => (raise_UD ()))
                                                      | 3 =>
                                                        (do
                                                          match dest with
                                                          | .RM_mem m =>
                                                            (do
                                                              (check_xsave_enabled
                                                                ((← readReg has_xsaves) && (← (vmx_xsaves_enabled
                                                                      ()))))
                                                              (check_cr0_ts ())
                                                              if (((← readReg cur_cpl) != 0) : Bool)
                                                              then (raise_GP0 ())
                                                              else (pure ())
                                                              let mask ← (( do
                                                                (pure ((← (read_gpr (os := 32) RDX)) +++ (← (read_gpr
                                                                        (os := 32) RAX)))) ) : SailM
                                                                qword )
                                                              (exec_xrstors
                                                                (← (xsave_area_base m pfx Seg_Read))
                                                                mask pfx.rex_w))
                                                          | _ => (raise_UD ()))
                                                      | 4 =>
                                                        (do
                                                          match dest with
                                                          | .RM_mem m =>
                                                            (do
                                                              (check_xsave_enabled
                                                                (← readReg has_xsavec))
                                                              (check_cr0_ts ())
                                                              let mask ← (( do
                                                                (pure ((← (read_gpr (os := 32) RDX)) +++ (← (read_gpr
                                                                        (os := 32) RAX)))) ) : SailM
                                                                qword )
                                                              (exec_xsavec
                                                                (← (xsave_area_base m pfx
                                                                    Seg_Write)) mask pfx.rex_w))
                                                          | _ => (raise_UD ()))
                                                      | 5 =>
                                                        (do
                                                          match dest with
                                                          | .RM_mem m =>
                                                            (do
                                                              (check_xsave_enabled
                                                                ((← readReg has_xsaves) && (← (vmx_xsaves_enabled
                                                                      ()))))
                                                              (check_cr0_ts ())
                                                              if (((← readReg cur_cpl) != 0) : Bool)
                                                              then (raise_GP0 ())
                                                              else (pure ())
                                                              let mask ← (( do
                                                                (pure ((← (read_gpr (os := 32) RDX)) +++ (← (read_gpr
                                                                        (os := 32) RAX)))) ) : SailM
                                                                qword )
                                                              (exec_xsaves
                                                                (← (xsave_area_base m pfx
                                                                    Seg_Write)) mask pfx.rex_w))
                                                          | _ => (raise_UD ()))
                                                      | 6 =>
                                                        (do
                                                          match dest with
                                                          | .RM_reg r =>
                                                            (do
                                                              if ((! (← readReg has_rdrand)) : Bool)
                                                              then (raise_UD ())
                                                              else (pure ())
                                                              let os ← do (opsize pfx)
                                                              let (rnd, cf_val) ← do
                                                                (__rdrand64 ())
                                                              (write_gpr_ref
                                                                (os := (((os -i 1) -i 0) +i 1)) r
                                                                ((Sail.BitVec.extractLsb rnd
                                                                    (os -i 1) 0) &&& (sign_extend
                                                                    (m := (((os -i 1) -i 0) +i 1))
                                                                    cf_val)))
                                                              writeReg CF cf_val
                                                              writeReg OF 0#1
                                                              writeReg SF 0#1
                                                              writeReg ZF 0#1
                                                              writeReg AF 0#1
                                                              writeReg PF 0#1)
                                                          | .RM_mem m =>
                                                            (do
                                                              if ((mp == MP_F3) : Bool)
                                                              then (exec_vmxon m)
                                                              else
                                                                (do
                                                                  if ((mp == MP_66) : Bool)
                                                                  then (exec_vmclear m)
                                                                  else (exec_vmptrld m))))
                                                      | 7 =>
                                                        (do
                                                          match dest with
                                                          | .RM_reg r =>
                                                            (do
                                                              if (pfx.has_rep : Bool)
                                                              then
                                                                (do
                                                                  if ((! ((← readReg has_rdpid) && (← (vmx_rdtscp_enabled
                                                                             ())))) : Bool)
                                                                  then (raise_UD ())
                                                                  else (pure ())
                                                                  let aux ← (( do
                                                                    (pure (Sail.BitVec.extractLsb
                                                                        (← readReg IA32_TSC_AUX)
                                                                        31 0)) ) : SailM dword )
                                                                  if (((← readReg cur_mode) == LongMode) : Bool)
                                                                  then
                                                                    (write_gpr_ref (os := 64) r
                                                                      (zero_extend (m := 64) aux))
                                                                  else
                                                                    (write_gpr_ref (os := 32) r aux))
                                                              else
                                                                (do
                                                                  if ((! (← readReg has_rdseed)) : Bool)
                                                                  then (raise_UD ())
                                                                  else (pure ())
                                                                  let os ← do (opsize pfx)
                                                                  let (rnd, cf_val) ← do
                                                                    (__rdseed64 ())
                                                                  (write_gpr_ref
                                                                    (os := (((os -i 1) -i 0) +i 1))
                                                                    r
                                                                    ((Sail.BitVec.extractLsb rnd
                                                                        (os -i 1) 0) &&& (sign_extend
                                                                        (m := (((os -i 1) -i 0) +i 1))
                                                                        cf_val)))
                                                                  writeReg CF cf_val
                                                                  writeReg OF 0#1
                                                                  writeReg SF 0#1
                                                                  writeReg ZF 0#1
                                                                  writeReg AF 0#1
                                                                  writeReg PF 0#1))
                                                          | .RM_mem m => (exec_vmptrst m))
                                                      | _ => (raise_UD ()))
                                                  | op =>
                                                    (do
                                                      if (((200 ≤b op) && (op ≤b 207)) : Bool)
                                                      then
                                                        (do
                                                          let reg_field : Nat := (op -i 200)
                                                          let reg :=
                                                            (BitVec.toNatInt
                                                              (pfx.rex_b +++ (to_bits (l := 3)
                                                                  reg_field)))
                                                          let os ← do (opsize pfx)
                                                          if ((os == 16) : Bool)
                                                          then
                                                            (write_gpr (os := 16) reg
                                                              (← do
                                                                (undefined_bitvector 16)))
                                                          else
                                                            (write_gpr (os := os) reg
                                                              (bswap (← (read_gpr (os := os) reg)))))
                                                      else
                                                        (do
                                                          if ((((op == 120) || (op == 121)) && ((← readReg has_sse4a) && (((get_mandatory_prefix
                                                                       pfx) == MP_66) || ((get_mandatory_prefix
                                                                       pfx) == MP_F2)))) : Bool)
                                                          then (exec_sse4a op pfx)
                                                          else
                                                            (do
                                                              if (((op == 120) || (op == 121)) : Bool)
                                                              then
                                                                (do
                                                                  let modrm ← do (fetch 1)
                                                                  if ((bne
                                                                       (get_mandatory_prefix pfx)
                                                                       MP_NONE) : Bool)
                                                                  then (raise_UD ())
                                                                  else (pure ())
                                                                  let reason :=
                                                                    if ((op == 120) : Bool)
                                                                    then VMEXIT_VMREAD
                                                                    else VMEXIT_VMWRITE
                                                                  (vmx_intercept_operand reason
                                                                    modrm pfx)
                                                                  let reg := (modrm_reg modrm pfx)
                                                                  let operand ← do
                                                                    (modrm_rm modrm pfx)
                                                                  if ((op == 120) : Bool)
                                                                  then
                                                                    (exec_vmread operand reg.gpr_idx)
                                                                  else
                                                                    (exec_vmwrite operand
                                                                      reg.gpr_idx))
                                                              else (raise_UD ()))))))))))))))))

