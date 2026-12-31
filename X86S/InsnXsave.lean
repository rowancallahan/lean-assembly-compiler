import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.CoreTypes
import X86S.Extern
import X86S.Regs
import X86S.Exceptions
import X86S.Mem
import X86S.Operands
import X86S.Branchless
import X86S.InsnX87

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

/-- Type quantifiers: k_ex1350340_ : Bool -/
def check_xsave_enabled (ext : Bool) : SailM Unit := do
  if (((! (← readReg has_xsave)) || ((! ext) || ((BitVec.access (← readReg CR4) 18) == 0#1))) : Bool)
  then (raise_UD ())
  else (pure ())

/-- Type quantifiers: component : Nat, 0 ≤ component ∧ component ≤ 18 -/
def xsave_std_offset (component : Nat) : SailM Int := do
  (pure (BitVec.toNatInt (GetElem?.getElem! (← readReg xsave_comp_offset) component)))

/-- Type quantifiers: component : Nat, 0 ≤ component ∧ component ≤ 18 -/
def xsave_comp_bytes (component : Nat) : SailM Int := do
  (pure (BitVec.toNatInt (GetElem?.getElem! (← readReg xsave_comp_size) component)))

def xsave_area_size_standard (mask : (BitVec 64)) : SailM (BitVec 32) := do
  let size : qword := (to_bits (l := 64) 576)
  let size ← (( do
    let loop_i_lower := 2
    let loop_i_upper := 18
    let mut loop_vars := size
    for i in [loop_i_lower:loop_i_upper:1]i do
      let size := loop_vars
      loop_vars ← do
        let last ← do
          (pure ((zero_extend (m := 64) (GetElem?.getElem! (← readReg xsave_comp_offset) i)) + (zero_extend
                (m := 64) (GetElem?.getElem! (← readReg xsave_comp_size) i))))
        (pure (blend size last ((BitVec.access mask i) &&& (is_gt_u last size))))
    (pure loop_vars) ) : SailM (BitVec 64) )
  (pure (Sail.BitVec.extractLsb size 31 0))

/-- Type quantifiers: i : Nat, 0 ≤ i ∧ i ≤ 18 -/
def xsave_compacted_place (offset : (BitVec 64)) (i : Nat) : SailM (BitVec 64) := do
  if ((GetElem?.getElem! (← readReg xsave_comp_align) i) : Bool)
  then (pure ((BitVec.addInt offset 63) &&& 0xFFFFFFFFFFFFFFC0#64))
  else (pure offset)

def xsave_compacted_end (layout : (BitVec 64)) (requested : (BitVec 64)) : SailM (BitVec 32) := do
  let offset : qword := (to_bits (l := 64) 576)
  let limit : qword := offset
  let (limit, offset) ← (( do
    let loop_i_lower := 2
    let loop_i_upper := 18
    let mut loop_vars := (limit, offset)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (limit, offset) := loop_vars
      loop_vars ← do
        let last ← do
          (pure (BitVec.addInt (← (xsave_compacted_place offset i)) (← (xsave_comp_bytes i))))
        let offset : qword := (blend offset last (BitVec.access layout i))
        let limit : qword :=
          (blend limit offset ((BitVec.access layout i) &&& (BitVec.access requested i)))
        (pure (limit, offset))
    (pure loop_vars) ) : SailM ((BitVec 64) × (BitVec 64)) )
  (pure (Sail.BitVec.extractLsb limit 31 0))

def xsave_area_size_compacted (mask : (BitVec 64)) : SailM (BitVec 32) := do
  (xsave_compacted_end mask mask)

def ftw_full_to_abridged (tw : (BitVec 16)) : (BitVec 8) := Id.run do
  let result : byte := 0x00#8
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := result
  for i in [loop_i_lower:loop_i_upper:1]i do
    let result := loop_vars
    loop_vars :=
      (BitVec.update result i
        (Complement.complement ((BitVec.access tw (2 *i i)) &&& (BitVec.access tw ((2 *i i) +i 1)))))
  (pure loop_vars)

def ftw_abridged_to_full (ab : (BitVec 8)) : (BitVec 16) := Id.run do
  let tw : word := 0x0000#16
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := tw
  for i in [loop_i_lower:loop_i_upper:1]i do
    let tw := loop_vars
    loop_vars :=
      (Sail.BitVec.updateSubrange tw ((2 *i i) +i 1) (2 *i i)
        (sign_extend (m := ((((2 *i i) +i 1) -i (2 *i i)) +i 1))
          (Complement.complement (BitVec.access ab i))))
  (pure loop_vars)

/-- Type quantifiers: displacement : Int -/
def legacy_at (area : LegacyArea) (displacement : Int) : SailM (BitVec 64) := do
  match area with
  | .LegacyLinear base => (pure (BitVec.addInt base displacement))
  | .LegacyOffset (seg, offset, mask, _) =>
    (do
      let linear ← do
        (pure ((← (get_seg_base seg)) + ((BitVec.addInt offset displacement) &&& mask)))
      if (((← readReg cur_mode) == LongMode) : Bool)
      then (pure linear)
      else (pure (zero_extend (m := 64) (Sail.BitVec.extractLsb linear 31 0))))

/-- Type quantifiers: bytes : Int, seg : Nat, 0 ≤ seg ∧ seg ≤ 5 -/
def segmented_area (seg : Nat) (offset : (BitVec 64)) (mask : (BitVec 64)) (bytes : Int) (access : SegAccess) : SailM LegacyArea := do
  let last := (BitVec.subInt (BitVec.addInt offset bytes) 1)
  let wraps : qword := (sign_extend (m := 64) (is_gt_u last mask))
  let first := (offset &&& (Complement.complement wraps))
  let high := ((last ||| wraps) &&& mask)
  let size := (((BitVec.toNatInt high) -i (BitVec.toNatInt first)) +i 1)
  (check_seg_access seg first size access)
  if (((← readReg cur_mode) == LongMode) : Bool)
  then (check_canonical_range seg ((← (get_seg_base seg)) + first) size)
  else (pure ())
  (pure (LegacyOffset (seg, offset, mask, access)))

/-- Type quantifiers: bytes : Int -/
def image_area (m : MemRef) (pfx : Prefixes) (bytes : Int) (access : SegAccess) : SailM LegacyArea := do
  let asz ← do (get_address_size pfx)
  if ((asz == 64) : Bool)
  then (pure (LegacyLinear (← (seg_linear_at m 0 bytes access))))
  else
    (do
      let mask : qword :=
        if ((asz == 16) : Bool)
        then 0x000000000000FFFF#64
        else 0x00000000FFFFFFFF#64
      (segmented_area m.seg ((← (fixup_addr m.addr)) &&& mask) mask bytes access))

def fx_area (m : MemRef) (pfx : Prefixes) (access : SegAccess) : SailM LegacyArea := do
  (image_area m pfx 512 access)

def xsave_area_base (m : MemRef) (pfx : Prefixes) (access : SegAccess) : SailM LegacyArea := do
  let area ← do
    (image_area m pfx
      (← do
        if (((← readReg cur_mode) == LongMode) : Bool)
        then (pure 1)
        else (pure 576)) access)
  if (((Sail.BitVec.extractLsb (← (legacy_at area 0)) 5 0) != 0b000000#6) : Bool)
  then (raise_GP0 ())
  else (pure ())
  (pure area)

/-- Type quantifiers: k_ex1350348_ : Bool -/
def check_xsave_segment (area : LegacyArea) (layout : (BitVec 64)) (requested : (BitVec 64)) (compact : Bool) : SailM Unit := do
  match area with
  | .LegacyLinear _ => (pure ())
  | .LegacyOffset (seg, offset, mask, access) =>
    (do
      if ((bne (← readReg cur_mode) LongMode) : Bool)
      then
        (do
          let size ← do
            if (compact : Bool)
            then (xsave_compacted_end layout requested)
            else (xsave_area_size_standard requested)
          let _ ← do (segmented_area seg offset mask (BitVec.toNatInt size) access)
          (pure ()))
      else (pure ()))

/-- Type quantifiers: displacement : Int -/
def component_area (area : LegacyArea) (displacement : Int) : LegacyArea :=
  match area with
  | .LegacyLinear base => (LegacyLinear (BitVec.addInt base displacement))
  | .LegacyOffset (seg, offset, mask, access) =>
    (LegacyOffset (seg, ((BitVec.addInt offset displacement) &&& mask), mask, access))

/-- Type quantifiers: k_ex1350350_ : Bool, k_n : Nat, List.elem k_n [11, 16, 64] -/
def xsave_pointer (value : (BitVec k_n)) (fx : Bool) : SailM (BitVec k_n) := do
  let absent ← (( do
    if (((! fx) && (← readReg has_rstr_fp_err_ptrs)) : Bool)
    then (pure (zeros (n := (Sail.BitVec.length value))))
    else (undefined_bitvector (Sail.BitVec.length value)) ) : SailM (BitVec k_n) )
  (pure (blend absent value (BitVec.access (← readReg x87_sw) 7)))

/-- Type quantifiers: k_ex1350352_ : Bool, k_ex1350351_ : Bool -/
def xsave_x87 (base : LegacyArea) (w : Bool) (fx : Bool) : SailM Unit := do
  let fop ← do (xsave_pointer (← readReg x87_fop) fx)
  let fip ← do (xsave_pointer (← readReg x87_fip) fx)
  let fdp ← do (xsave_pointer (← readReg x87_fdp) fx)
  let fcs ← do (xsave_pointer (← (x87_saved_selector (← readReg x87_fcs))) fx)
  let fds ← do (xsave_pointer (← (x87_saved_selector (← readReg x87_fds))) fx)
  let mode16 ← do (pure ((bne (← readReg cur_mode) LongMode) && ((← (get_cs_db ())) == 0#1)))
  let fip32 ← (( do
    if (mode16 : Bool)
    then do
      (pure ((← do
            (undefined_bitvector 16)) +++ (Sail.BitVec.extractLsb fip 15 0)))
    else (pure (Sail.BitVec.extractLsb fip 31 0)) ) : SailM dword )
  let fdp32 ← (( do
    if (mode16 : Bool)
    then do
      (pure ((← do
            (undefined_bitvector 16)) +++ (Sail.BitVec.extractLsb fdp 15 0)))
    else (pure (Sail.BitVec.extractLsb fdp 31 0)) ) : SailM dword )
  (write_mem_linear (n := 16) (← (legacy_at base 0)) (← readReg x87_cw))
  (write_mem_linear (n := 16) (← (legacy_at base 2)) (← readReg x87_sw))
  (write_mem_linear (n := 8) (← (legacy_at base 4)) (ftw_full_to_abridged (← readReg x87_tw)))
  (write_mem_linear (n := 8) (← (legacy_at base 5))
    (← do
      (undefined_bitvector 8)))
  (write_mem_linear (n := (5 +i 11)) (← (legacy_at base 6))
    ((← do
        (undefined_bitvector 5)) +++ fop))
  if (w : Bool)
  then
    (do
      (write_mem_linear (n := 64) (← (legacy_at base 8)) fip)
      (write_mem_linear (n := 64) (← (legacy_at base 16)) fdp))
  else
    (do
      (write_mem_linear (n := 32) (← (legacy_at base 8)) fip32)
      (write_mem_linear (n := (16 +i 16)) (← (legacy_at base 12))
        ((← do
            (undefined_bitvector 16)) +++ fcs))
      (write_mem_linear (n := 32) (← (legacy_at base 16)) fdp32)
      (write_mem_linear (n := (16 +i 16)) (← (legacy_at base 20))
        ((← do
            (undefined_bitvector 16)) +++ fds)))
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let st ← (( do (x87_read_st i) ) : SailM fp80 )
      let high ← (( do
        if ((← readReg x87_mmx_last) : Bool)
        then (undefined_bitvector 16)
        else (pure (Sail.BitVec.extractLsb st 79 64)) ) : SailM word )
      (write_mem_linear (n := (16 +i ((63 -i 0) +i 1))) (← (legacy_at base (32 +i (16 *i i))))
        (high +++ (Sail.BitVec.extractLsb st 63 0)))
      (write_mem_linear (n := 48) (← (legacy_at base ((32 +i (16 *i i)) +i 10)))
        (← (undefined_bitvector 48)))
  (pure loop_vars)

/-- Type quantifiers: k_ex1350354_ : Bool, k_ex1350353_ : Bool -/
def xrstor_x87 (base : LegacyArea) (w : Bool) (fx : Bool) : SailM Unit := do
  (x87_set_cw (← (read_mem_data (n := 16) (← (legacy_at base 0)))))
  (x87_set_sw (← (read_mem_data (n := 16) (← (legacy_at base 2)))))
  writeReg x87_tw (ftw_abridged_to_full (← (read_mem_data (n := 8) (← (legacy_at base 4)))))
  let rstr ← (( do (pure ((! fx) && (← readReg has_rstr_fp_err_ptrs))) ) : SailM Bool )
  let pointers ← (( do (pure (((BitVec.access (← readReg x87_sw) 7) == 1#1) || rstr)) ) : SailM
    Bool )
  let no_selectors ← (( do (pure (w || (rstr && ((← readReg cur_mode) == LongMode)))) ) : SailM
    Bool )
  if (pointers : Bool)
  then
    (do
      let fop ← (( do (read_mem_data (n := 16) (← (legacy_at base 6))) ) : SailM word )
      writeReg x87_fop (Sail.BitVec.extractLsb fop 10 0)
      if (w : Bool)
      then
        (do
          writeReg x87_fip (← (read_mem_data (n := 64) (← (legacy_at base 8))))
          writeReg x87_fdp (← (read_mem_data (n := 64) (← (legacy_at base 16)))))
      else
        (do
          writeReg x87_fip (zero_extend (m := 64)
            (← do
              (read_mem_data (n := 32) (← (legacy_at base 8)))))
          writeReg x87_fdp (zero_extend (m := 64)
            (← do
              (read_mem_data (n := 32) (← (legacy_at base 16))))))
      writeReg x87_fcs (← do
        if (no_selectors : Bool)
        then (pure (zeros (n := 16)))
        else (read_mem_data (n := 16) (← (legacy_at base 12))))
      writeReg x87_fds (← do
        if (no_selectors : Bool)
        then (pure (zeros (n := 16)))
        else (read_mem_data (n := 16) (← (legacy_at base 20)))))
  else (x87_forget_last ())
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg x87_ST (vectorUpdate (← readReg x87_ST) (← (x87_physical i))
        (← (read_mem_data (n := 80) (← (legacy_at base (32 +i (16 *i i)))))))
  (pure loop_vars)

def mxcsr_mask (_ : Unit) : SailM (BitVec 32) := do
  if (((← readReg MXCSR_MASK) == (zeros (n := 32))) : Bool)
  then (pure 0x0000FFBF#32)
  else readReg MXCSR_MASK

def load_mxcsr (value : (BitVec 32)) : SailM Unit := do
  if (((value &&& (Complement.complement (← (mxcsr_mask ())))) != (zeros (n := 32))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  writeReg MXCSR value

def xsave_mxcsr (base : LegacyArea) : SailM Unit := do
  (write_mem_linear (n := 32) (← (legacy_at base 24)) (← (__stmxcsr ())))
  (write_mem_linear (n := 32) (← (legacy_at base 28)) (← readReg MXCSR_MASK))

def legacy_xmm_count (_ : Unit) : SailM Int := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then (pure 16)
  else (pure 8)

def xsave_sse (base : LegacyArea) : SailM Unit := do
  (xsave_mxcsr base)
  let loop_i_lower := 0
  let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      (write_mem_linear (n := 128) (← (legacy_at base (160 +i (16 *i i))))
        (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) i) 127 0))
  (pure loop_vars)

def xrstor_mxcsr (base : LegacyArea) : SailM Unit := do
  (__ldmxcsr (← (read_mem_data (n := 32) (← (legacy_at base 24)))))

def xrstor_xmm (base : LegacyArea) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let xmm_val ← (( do (read_mem_data (n := 128) (← (legacy_at base (160 +i (16 *i i))))) ) :
        SailM xmmword )
      writeReg ZMM (vectorUpdate (← readReg ZMM) i
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) i) 127 0 xmm_val))
  (pure loop_vars)

def xrstor_sse (base : LegacyArea) : SailM Unit := do
  (xrstor_mxcsr base)
  (xrstor_xmm base)

def check_image_mxcsr (base : LegacyArea) : SailM Unit := do
  let mxcsr ← (( do (read_mem_data (n := 32) (← (legacy_at base 24))) ) : SailM dword )
  if (((mxcsr &&& (Complement.complement (← (mxcsr_mask ())))) != (zeros (n := 32))) : Bool)
  then (raise_GP0 ())
  else (pure ())

/-- Type quantifiers: k_ex1350355_ : Bool -/
def exec_fxsave (base : LegacyArea) (w : Bool) : SailM Unit := do
  let _ ← do (translate_addr (← (legacy_at base 511)) PT_Write)
  (xsave_x87 base w true)
  if (((BitVec.access (← readReg CR4) 9) == 1#1) : Bool)
  then (xsave_sse base)
  else (xsave_mxcsr base)

/-- Type quantifiers: k_ex1350356_ : Bool -/
def exec_fxrstor (base : LegacyArea) (w : Bool) : SailM Unit := do
  let _ ← do (translate_addr (← (legacy_at base 511)) PT_Read)
  (check_image_mxcsr base)
  (xrstor_x87 base w true)
  (xrstor_mxcsr base)
  if (((BitVec.access (← readReg CR4) 9) == 1#1) : Bool)
  then (xrstor_xmm base)
  else (pure ())

def xsave_avx_at (addr : LegacyArea) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      (write_mem_linear (n := 128) (← (legacy_at addr (16 *i i)))
        (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) i) 255 128))
  (pure loop_vars)

def xsave_opmask_at (addr : LegacyArea) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      (write_mem_linear (n := 64) (← (legacy_at addr (8 *i i)))
        (GetElem?.getElem! (← readReg KREG) i))
  (pure loop_vars)

def xsave_zmm_hi256_at (addr : LegacyArea) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      (write_mem_linear (n := 256) (← (legacy_at addr (32 *i i)))
        (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) i) 511 256))
  (pure loop_vars)

def xsave_hi16_zmm_at (addr : LegacyArea) : SailM Unit := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then
    (do
      let loop_i_lower := 0
      let loop_i_upper := 15
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          (write_mem_linear (n := 512) (← (legacy_at addr (64 *i i)))
            (GetElem?.getElem! (← readReg ZMM) (16 +i i)))
      (pure loop_vars))
  else (pure ())

def xrstor_avx_at (addr : LegacyArea) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let upper ← (( do (read_mem_data (n := 128) (← (legacy_at addr (16 *i i)))) ) : SailM
        xmmword )
      writeReg ZMM (vectorUpdate (← readReg ZMM) i
        ((Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) i) 511 256) +++ (upper +++ (Sail.BitVec.extractLsb
              (GetElem?.getElem! (← readReg ZMM) i) 127 0))))
  (pure loop_vars)

def xrstor_opmask_at (addr : LegacyArea) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg KREG (vectorUpdate (← readReg KREG) i
        (← (read_mem_data (n := 64) (← (legacy_at addr (8 *i i))))))
  (pure loop_vars)

def xrstor_zmm_hi256_at (addr : LegacyArea) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      let upper ← (( do (read_mem_data (n := 256) (← (legacy_at addr (32 *i i)))) ) : SailM
        ymmword )
      writeReg ZMM (vectorUpdate (← readReg ZMM) i
        (upper +++ (Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) i) 255 0)))
  (pure loop_vars)

/-- Type quantifiers: i : Nat, 0 ≤ i ∧ i ≤ 63 -/
def xfd_enabled (i : Nat) : SailM Bool := do
  (pure (((BitVec.access (← readReg XCR0) i) == 1#1) && ((BitVec.access (← readReg IA32_XFD) i) == 1#1)))

def xfd_supported (_ : Unit) : SailM (BitVec 64) := do
  if (((← readReg has_xfd) && ((BitVec.access (← readReg XCR0_SUPPORTED) 18) == 1#1)) : Bool)
  then (pure 0x0000000000040000#64)
  else (pure (zeros (n := 64)))

/-- Type quantifiers: i : Nat, k_a : Type, 0 ≤ i ∧ i ≤ 63 -/
def raise_xfd_nm (i : Nat) : SailM k_a := do
  writeReg IA32_XFD_ERR ((← readReg IA32_XFD) &&& (shiftl (zero_extend (m := 64) 1#1) i))
  sailThrow ((Fault (EXN_NM, 0x00000000#32)))

def xsave_tilecfg_at (addr : LegacyArea) : SailM Unit := do
  let buf : (BitVec 512) := (zeros (n := 512))
  let buf ← (pure (Sail.BitVec.updateSubrange buf 7 0 (← readReg tilecfg_palette)))
  let buf ← (pure (Sail.BitVec.updateSubrange buf 15 8 (← readReg tilecfg_start_row)))
  let buf ← (( do
    let loop_n_lower := 0
    let loop_n_upper := 7
    let mut loop_vars := buf
    for n in [loop_n_lower:loop_n_upper:1]i do
      let buf := loop_vars
      loop_vars ← do
        let buf ←
          (pure (Sail.BitVec.updateSubrange buf ((16 *i n) +i 143) ((16 *i n) +i 128)
              (GetElem?.getElem! (← readReg tilecfg_colsb) n)))
        (pure (Sail.BitVec.updateSubrange buf ((8 *i n) +i 391) ((8 *i n) +i 384)
            (GetElem?.getElem! (← readReg tilecfg_rows) n)))
    (pure loop_vars) ) : SailM (BitVec 512) )
  (write_mem_linear (n := 512) (← (legacy_at addr 0)) buf)

def xsave_tiledata_at (addr : LegacyArea) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper := 127
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      (write_mem_linear (n := 512) (← (legacy_at addr (64 *i i)))
        (← do
          if ((← (xfd_enabled 18)) : Bool)
          then (pure ((zeros (n := 512)) : zmmword))
          else (pure (GetElem?.getElem! (← readReg TMM) i))))
  (pure loop_vars)

def xrstor_tilecfg_at (addr : LegacyArea) : SailM Unit := do
  let buf ← (( do (read_mem_data (n := 512) (← (legacy_at addr 0))) ) : SailM (BitVec 512) )
  let palette : byte := (Sail.BitVec.extractLsb buf 7 0)
  let error : Bool := (zopz0zK_u palette 0x01#8)
  let error ← (( do
    if ((palette != 0x00#8) : Bool)
    then
      (do
        let error : Bool :=
          if ((((Sail.BitVec.extractLsb buf 127 16) != (zeros (n := ((127 -i 16) +i 1)))) || (((Sail.BitVec.extractLsb
                     buf 383 256) != (zeros (n := ((383 -i 256) +i 1)))) || ((Sail.BitVec.extractLsb
                     buf 511 448) != (zeros (n := ((511 -i 448) +i 1)))))) : Bool)
          then true
          else error
        let loop_n_lower := 0
        let loop_n_upper := 7
        let mut loop_vars := error
        for n in [loop_n_lower:loop_n_upper:1]i do
          let error := loop_vars
          loop_vars :=
            let colsb : word := (velem_nat 16 buf (8 +i n))
            let rows : byte := (velem_nat 8 buf (48 +i n))
            let error : Bool :=
              if (((zopz0zK_u colsb 0x0040#16) || (zopz0zK_u rows 0x10#8)) : Bool)
              then true
              else error
            if ((neq_bool (rows == 0x00#8) (colsb == 0x0000#16)) : Bool)
            then true
            else error
        (pure loop_vars))
    else (pure error) ) : SailM Bool )
  if ((error || (palette == 0x00#8)) : Bool)
  then (amx_init_tilecfg ())
  else
    (do
      writeReg tilecfg_palette palette
      writeReg tilecfg_start_row (Sail.BitVec.extractLsb buf 15 8)
      let loop_n_lower := 0
      let loop_n_upper := 7
      let mut loop_vars_1 := ()
      for n in [loop_n_lower:loop_n_upper:1]i do
        let () := loop_vars_1
        loop_vars_1 ← do
          writeReg tilecfg_colsb (vectorUpdate (← readReg tilecfg_colsb) n
            (velem_nat 16 buf (8 +i n)))
          writeReg tilecfg_rows (vectorUpdate (← readReg tilecfg_rows) n
            (velem_nat 8 buf (48 +i n)))
      (pure loop_vars_1))

def xrstor_tiledata_at (addr : LegacyArea) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper := 127
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg TMM (vectorUpdate (← readReg TMM) i
        (← (read_mem_data (n := 512) (← (legacy_at addr (64 *i i))))))
  (pure loop_vars)

def xrstor_hi16_zmm_at (addr : LegacyArea) : SailM Unit := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then
    (do
      let loop_i_lower := 0
      let loop_i_upper := 15
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          writeReg ZMM (vectorUpdate (← readReg ZMM) (16 +i i)
            (← (read_mem_data (n := 512) (← (legacy_at addr (64 *i i))))))
      (pure loop_vars))
  else (pure ())

def xsave_avx (base : LegacyArea) : SailM Unit := do
  (xsave_avx_at (component_area base (← (xsave_std_offset 2))))

def xsave_opmask (base : LegacyArea) : SailM Unit := do
  (xsave_opmask_at (component_area base (← (xsave_std_offset 5))))

def xsave_zmm_hi256 (base : LegacyArea) : SailM Unit := do
  (xsave_zmm_hi256_at (component_area base (← (xsave_std_offset 6))))

def xsave_hi16_zmm (base : LegacyArea) : SailM Unit := do
  (xsave_hi16_zmm_at (component_area base (← (xsave_std_offset 7))))

def xrstor_avx (base : LegacyArea) : SailM Unit := do
  (xrstor_avx_at (component_area base (← (xsave_std_offset 2))))

def xrstor_opmask (base : LegacyArea) : SailM Unit := do
  (xrstor_opmask_at (component_area base (← (xsave_std_offset 5))))

def xrstor_zmm_hi256 (base : LegacyArea) : SailM Unit := do
  (xrstor_zmm_hi256_at (component_area base (← (xsave_std_offset 6))))

def xrstor_hi16_zmm (base : LegacyArea) : SailM Unit := do
  (xrstor_hi16_zmm_at (component_area base (← (xsave_std_offset 7))))

def xinit_x87 (_ : Unit) : SailM Unit := do
  (x87_init ())

def xinit_xmm (_ : Unit) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg ZMM (vectorUpdate (← readReg ZMM) i
        (Sail.BitVec.updateSubrange (GetElem?.getElem! (← readReg ZMM) i) 127 0 (zeros (n := 128))))
  (pure loop_vars)

def xinit_sse (_ : Unit) : SailM Unit := do
  (xinit_xmm ())
  writeReg MXCSR 0x00001F80#32

def xinit_avx (_ : Unit) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg ZMM (vectorUpdate (← readReg ZMM) i
        ((Sail.BitVec.extractLsb (GetElem?.getElem! (← readReg ZMM) i) 511 256) +++ (((zeros
              (n := 128)) : xmmword) +++ (Sail.BitVec.extractLsb
              (GetElem?.getElem! (← readReg ZMM) i) 127 0))))
  (pure loop_vars)

def xinit_opmask (_ : Unit) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do writeReg KREG (vectorUpdate (← readReg KREG) i (zeros (n := 64)))
  (pure loop_vars)

def xinit_zmm_hi256 (_ : Unit) : SailM Unit := do
  let loop_i_lower := 0
  let loop_i_upper ← do (pure ((← (legacy_xmm_count ())) -i 1))
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      writeReg ZMM (vectorUpdate (← readReg ZMM) i
        (((zeros (n := 256)) : ymmword) +++ (Sail.BitVec.extractLsb
            (GetElem?.getElem! (← readReg ZMM) i) 255 0)))
  (pure loop_vars)

def xinit_hi16_zmm (_ : Unit) : SailM Unit := do
  if (((← readReg cur_mode) == LongMode) : Bool)
  then
    (do
      let loop_i_lower := 0
      let loop_i_upper := 15
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do writeReg ZMM (vectorUpdate (← readReg ZMM) (16 +i i) (zeros (n := 512)))
      (pure loop_vars))
  else (pure ())

/-- Type quantifiers: i : Nat, 0 ≤ i ∧ i ≤ 18 -/
def xsave_component_at (i : Nat) (addr : LegacyArea) : SailM Unit := do
  match i with
  | 2 => (xsave_avx_at addr)
  | 5 => (xsave_opmask_at addr)
  | 6 => (xsave_zmm_hi256_at addr)
  | 7 => (xsave_hi16_zmm_at addr)
  | 17 => (xsave_tilecfg_at addr)
  | 18 => (xsave_tiledata_at addr)
  | _ => (pure ())

/-- Type quantifiers: i : Nat, 0 ≤ i ∧ i ≤ 18 -/
def xrstor_component_at (i : Nat) (addr : LegacyArea) : SailM Unit := do
  match i with
  | 2 => (xrstor_avx_at addr)
  | 5 => (xrstor_opmask_at addr)
  | 6 => (xrstor_zmm_hi256_at addr)
  | 7 => (xrstor_hi16_zmm_at addr)
  | 17 => (xrstor_tilecfg_at addr)
  | 18 => (xrstor_tiledata_at addr)
  | _ => (pure ())

/-- Type quantifiers: i : Nat, 0 ≤ i ∧ i ≤ 18 -/
def xinit_component (i : Nat) : SailM Unit := do
  match i with
  | 2 => (xinit_avx ())
  | 5 => (xinit_opmask ())
  | 6 => (xinit_zmm_hi256 ())
  | 7 => (xinit_hi16_zmm ())
  | 17 => (amx_init_tilecfg ())
  | 18 => (amx_zero_all_tiles ())
  | _ => (pure ())

def xinuse (_ : Unit) : SailM (BitVec 64) := do
  let n ← do
    if (((← readReg vendor) == Vendor_AMD) : Bool)
    then (pure 16)
    else (legacy_xmm_count ())
  let st : fp80 := (zeros (n := 80))
  let opmask : qword := (zeros (n := 64))
  let (opmask, st) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 7
    let mut loop_vars := (opmask, st)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (opmask, st) := loop_vars
      loop_vars ← do
        let st ← (pure (st ||| (GetElem?.getElem! (← readReg x87_ST) i)))
        let opmask ← (pure (opmask ||| (GetElem?.getElem! (← readReg KREG) i)))
        (pure (opmask, st))
    (pure loop_vars) ) : SailM ((BitVec 64) × (BitVec 80)) )
  let lo : zmmword := (zeros (n := 512))
  let lo ← (( do
    let loop_i_lower := 0
    let loop_i_upper := (n -i 1)
    let mut loop_vars_1 := lo
    for i in [loop_i_lower:loop_i_upper:1]i do
      let lo := loop_vars_1
      loop_vars_1 ← do (pure (lo ||| (GetElem?.getElem! (← readReg ZMM) i)))
    (pure loop_vars_1) ) : SailM (BitVec 512) )
  let hi : zmmword := (zeros (n := 512))
  let hi ← (( do
    if ((((← readReg cur_mode) == LongMode) || ((← readReg vendor) == Vendor_AMD)) : Bool)
    then
      (do
        let loop_i_lower := 16
        let loop_i_upper := 31
        let mut loop_vars_2 := hi
        for i in [loop_i_lower:loop_i_upper:1]i do
          let hi := loop_vars_2
          loop_vars_2 ← do (pure (hi ||| (GetElem?.getElem! (← readReg ZMM) i)))
        (pure loop_vars_2))
    else (pure hi) ) : SailM (BitVec 512) )
  let cfg ← (( do
    (pure (zero_extend (m := 24) ((← readReg tilecfg_palette) +++ (← readReg tilecfg_start_row))))
    ) : SailM (BitVec 24) )
  let cfg ← (( do
    let loop_j_lower := 0
    let loop_j_upper := 7
    let mut loop_vars_3 := cfg
    for j in [loop_j_lower:loop_j_upper:1]i do
      let cfg := loop_vars_3
      loop_vars_3 ← do
        (pure (cfg ||| ((GetElem?.getElem! (← readReg tilecfg_colsb) j) +++ (GetElem?.getElem!
                (← readReg tilecfg_rows) j))))
    (pure loop_vars_3) ) : SailM (BitVec 24) )
  let tiles : zmmword := (zeros (n := 512))
  let tiles ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 127
    let mut loop_vars_4 := tiles
    for i in [loop_i_lower:loop_i_upper:1]i do
      let tiles := loop_vars_4
      loop_vars_4 ← do (pure (tiles ||| (GetElem?.getElem! (← readReg TMM) i)))
    (pure loop_vars_4) ) : SailM (BitVec 512) )
  let used : qword := (zeros (n := 64))
  let used ←
    (pure (BitVec.update used 0
        ((is_ne ((← readReg x87_cw) +++ ((← readReg x87_sw) +++ (← readReg x87_tw)))
            0x037F0000FFFF#48) ||| (is_nonzero
            ((← readReg x87_fcs) +++ ((← readReg x87_fds) +++ ((← readReg x87_fip) +++ ((← readReg x87_fdp) +++ st))))))))
  let used : qword := (BitVec.update used 1 (is_nonzero (Sail.BitVec.extractLsb lo 127 0)))
  let used : qword := (BitVec.update used 2 (is_nonzero (Sail.BitVec.extractLsb lo 255 128)))
  let used : qword := (BitVec.update used 5 (is_nonzero opmask))
  let used : qword := (BitVec.update used 6 (is_nonzero (Sail.BitVec.extractLsb lo 511 256)))
  let used : qword := (BitVec.update used 7 (is_nonzero hi))
  let used : qword :=
    (Sail.BitVec.updateSubrange used 18 17
      (sign_extend (m := 2) ((is_nonzero cfg) ||| (is_nonzero tiles))))
  if (((← readReg vendor) == Vendor_Intel) : Bool)
  then
    (do
      let used ← (pure (used ||| (← readReg XSTATE_RESTORED)))
      if ((bne (← readReg cur_mode) LongMode) : Bool)
      then (pure (BitVec.update used 7 0#1))
      else (pure used))
  else (pure used)

def xinuse_saved (_ : Unit) : SailM (BitVec 64) := do
  (pure ((← (xinuse ())) &&& (Complement.complement
        ((← readReg XCR0) &&& (← readReg IA32_XFD)))))

/-- Type quantifiers: k_ex1350363_ : Bool, k_ex1350362_ : Bool -/
def xsave_standard (base : LegacyArea) (mask : (BitVec 64)) (w : Bool) (opt : Bool) : SailM Unit := do
  let rfbm ← (( do (pure (mask &&& (← readReg XCR0))) ) : SailM qword )
  (check_xsave_segment base rfbm rfbm false)
  let used ← (( do (xinuse_saved ()) ) : SailM qword )
  let save : qword :=
    if (opt : Bool)
    then (rfbm &&& used)
    else rfbm
  if (((BitVec.access save 0) == 1#1) : Bool)
  then (xsave_x87 base w false)
  else (pure ())
  if (((BitVec.access save 1) == 1#1) : Bool)
  then (xsave_sse base)
  else
    (do
      if ((((BitVec.access rfbm 1) == 1#1) || ((BitVec.access rfbm 2) == 1#1)) : Bool)
      then (xsave_mxcsr base)
      else (pure ()))
  if (((BitVec.access save 2) == 1#1) : Bool)
  then (xsave_avx base)
  else (pure ())
  if (((BitVec.access save 5) == 1#1) : Bool)
  then (xsave_opmask base)
  else (pure ())
  if (((BitVec.access save 6) == 1#1) : Bool)
  then (xsave_zmm_hi256 base)
  else (pure ())
  if (((BitVec.access save 7) == 1#1) : Bool)
  then (xsave_hi16_zmm base)
  else (pure ())
  if (((BitVec.access save 17) == 1#1) : Bool)
  then (xsave_tilecfg_at (component_area base (← (xsave_std_offset 17))))
  else (pure ())
  if (((BitVec.access save 18) == 1#1) : Bool)
  then (xsave_tiledata_at (component_area base (← (xsave_std_offset 18))))
  else (pure ())
  let old_bv ← (( do (read_mem_data (n := 64) (← (legacy_at base 512))) ) : SailM qword )
  (write_mem_linear (n := 64) (← (legacy_at base 512))
    ((old_bv &&& (Complement.complement rfbm)) ||| (used &&& rfbm)))

/-- Type quantifiers: k_ex1350364_ : Bool -/
def exec_xsave (base : LegacyArea) (mask : (BitVec 64)) (w : Bool) : SailM Unit := do
  (xsave_standard base mask w false)

/-- Type quantifiers: k_ex1350365_ : Bool -/
def exec_xsaveopt (base : LegacyArea) (mask : (BitVec 64)) (w : Bool) : SailM Unit := do
  (xsave_standard base mask w true)

/-- Type quantifiers: k_ex1350366_ : Bool -/
def exec_xsavec (base : LegacyArea) (mask : (BitVec 64)) (w : Bool) : SailM Unit := do
  let rfbm ← (( do (pure (mask &&& (← readReg XCR0))) ) : SailM qword )
  (check_xsave_segment base rfbm rfbm true)
  let save ← (( do (pure (rfbm &&& (← (xinuse_saved ())))) ) : SailM qword )
  let save ←
    (pure (BitVec.update save 1
        ((BitVec.access save 1) ||| ((BitVec.access rfbm 1) &&& (is_ne (← (__stmxcsr ()))
              0x00001F80#32)))))
  if (((BitVec.access save 0) == 1#1) : Bool)
  then (xsave_x87 base w false)
  else (pure ())
  if (((BitVec.access save 1) == 1#1) : Bool)
  then (xsave_sse base)
  else (pure ())
  let offset : qword := (to_bits (l := 64) 576)
  let offset ← (( do
    let loop_i_lower := 2
    let loop_i_upper := 18
    let mut loop_vars := offset
    for i in [loop_i_lower:loop_i_upper:1]i do
      let offset := loop_vars
      loop_vars ← do
        if (((BitVec.access rfbm i) == 1#1) : Bool)
        then
          (do
            let offset ← (xsave_compacted_place offset i)
            if (((BitVec.access save i) == 1#1) : Bool)
            then (xsave_component_at i (component_area base (BitVec.toNatInt offset)))
            else (pure ())
            (pure (BitVec.addInt offset (← (xsave_comp_bytes i)))))
        else (pure offset)
    (pure loop_vars) ) : SailM (BitVec 64) )
  (write_mem_linear (n := 64) (← (legacy_at base 512)) save)
  (write_mem_linear (n := 64) (← (legacy_at base 520)) (rfbm ||| 0x8000000000000000#64))

/-- Type quantifiers: k_ex1350367_ : Bool -/
def exec_xsaves (base : LegacyArea) (mask : (BitVec 64)) (w : Bool) : SailM Unit := do
  (exec_xsavec base mask w)

/-- Type quantifiers: k_ex1350368_ : Bool -/
def xrstor_standard (base : LegacyArea) (rfbm : (BitVec 64)) (xstate_bv : (BitVec 64)) (w : Bool) : SailM Unit := do
  (check_xsave_segment base rfbm rfbm false)
  let to_restore : qword := (rfbm &&& xstate_bv)
  let to_init : qword := (rfbm &&& (Complement.complement xstate_bv))
  if (((BitVec.access to_restore 0) == 1#1) : Bool)
  then (xrstor_x87 base w false)
  else (pure ())
  if (((BitVec.access to_init 0) == 1#1) : Bool)
  then (xinit_x87 ())
  else (pure ())
  if ((((BitVec.access rfbm 1) == 1#1) || ((BitVec.access rfbm 2) == 1#1)) : Bool)
  then (xrstor_mxcsr base)
  else (pure ())
  if (((BitVec.access to_restore 1) == 1#1) : Bool)
  then (xrstor_xmm base)
  else (pure ())
  if (((BitVec.access to_init 1) == 1#1) : Bool)
  then (xinit_xmm ())
  else (pure ())
  if (((BitVec.access to_restore 2) == 1#1) : Bool)
  then (xrstor_avx base)
  else (pure ())
  if (((BitVec.access to_init 2) == 1#1) : Bool)
  then (xinit_avx ())
  else (pure ())
  if (((BitVec.access to_restore 5) == 1#1) : Bool)
  then (xrstor_opmask base)
  else (pure ())
  if (((BitVec.access to_init 5) == 1#1) : Bool)
  then (xinit_opmask ())
  else (pure ())
  if (((BitVec.access to_restore 6) == 1#1) : Bool)
  then (xrstor_zmm_hi256 base)
  else (pure ())
  if (((BitVec.access to_init 6) == 1#1) : Bool)
  then (xinit_zmm_hi256 ())
  else (pure ())
  if (((BitVec.access to_restore 7) == 1#1) : Bool)
  then (xrstor_hi16_zmm base)
  else (pure ())
  if (((BitVec.access to_init 7) == 1#1) : Bool)
  then (xinit_hi16_zmm ())
  else (pure ())
  if (((BitVec.access to_restore 17) == 1#1) : Bool)
  then (xrstor_tilecfg_at (component_area base (← (xsave_std_offset 17))))
  else (pure ())
  if (((BitVec.access to_init 17) == 1#1) : Bool)
  then (amx_init_tilecfg ())
  else (pure ())
  if (((BitVec.access to_restore 18) == 1#1) : Bool)
  then (xrstor_tiledata_at (component_area base (← (xsave_std_offset 18))))
  else (pure ())
  if (((BitVec.access to_init 18) == 1#1) : Bool)
  then (amx_zero_all_tiles ())
  else (pure ())
  writeReg XSTATE_RESTORED (((← readReg XSTATE_RESTORED) &&& (Complement.complement rfbm)) ||| to_restore)

/-- Type quantifiers: k_ex1350369_ : Bool -/
def xrstor_compacted (base : LegacyArea) (rfbm : (BitVec 64)) (xstate_bv : (BitVec 64)) (xcomp_bv : (BitVec 64)) (w : Bool) : SailM Unit := do
  let requested ← do
    if (((← readReg vendor) == Vendor_AMD) : Bool)
    then (pure (rfbm &&& xstate_bv))
    else (pure rfbm)
  (check_xsave_segment base xcomp_bv requested true)
  if (((BitVec.access rfbm 0) == 1#1) : Bool)
  then
    (do
      if (((BitVec.access xstate_bv 0) == 1#1) : Bool)
      then (xrstor_x87 base w false)
      else (xinit_x87 ()))
  else (pure ())
  if (((BitVec.access rfbm 1) == 1#1) : Bool)
  then
    (do
      if (((BitVec.access xstate_bv 1) == 1#1) : Bool)
      then (xrstor_sse base)
      else (xinit_sse ()))
  else (pure ())
  let offset : qword := (to_bits (l := 64) 576)
  let offset ← (( do
    let loop_i_lower := 2
    let loop_i_upper := 18
    let mut loop_vars := offset
    for i in [loop_i_lower:loop_i_upper:1]i do
      let offset := loop_vars
      loop_vars ← do
        let offset ← (( do
          if (((BitVec.access xcomp_bv i) == 1#1) : Bool)
          then
            (do
              (xsave_compacted_place offset i))
          else (pure offset) ) : SailM (BitVec 64) )
        if (((BitVec.access rfbm i) == 1#1) : Bool)
        then
          (do
            if (((BitVec.access xstate_bv i) == 1#1) : Bool)
            then (xrstor_component_at i (component_area base (BitVec.toNatInt offset)))
            else (xinit_component i))
        else (pure ())
        if (((BitVec.access xcomp_bv i) == 1#1) : Bool)
        then
          (do
            (pure (BitVec.addInt offset (← (xsave_comp_bytes i)))))
        else (pure offset)
    (pure loop_vars) ) : SailM (BitVec 64) )
  writeReg XSTATE_RESTORED (((← readReg XSTATE_RESTORED) &&& (Complement.complement rfbm)) ||| (xstate_bv &&& rfbm))

def xrstor_check_xfd (rfbm : (BitVec 64)) (xstate_bv : (BitVec 64)) : SailM Unit := do
  if ((((BitVec.access rfbm 18) == 1#1) && (((BitVec.access xstate_bv 18) == 1#1) && (← (xfd_enabled
             18)))) : Bool)
  then (raise_xfd_nm 18)
  else (pure ())

/-- Type quantifiers: k_ex1350370_ : Bool -/
def exec_xrstor (base : LegacyArea) (mask : (BitVec 64)) (w : Bool) : SailM Unit := do
  let rfbm ← (( do (pure (mask &&& (← readReg XCR0))) ) : SailM qword )
  let xstate_bv ← (( do (read_mem_data (n := 64) (← (legacy_at base 512))) ) : SailM qword )
  let xcomp_bv ← (( do (read_mem_data (n := 64) (← (legacy_at base 520))) ) : SailM qword )
  if (((BitVec.access xcomp_bv 63) == 1#1) : Bool)
  then
    (do
      if ((! (← readReg has_xsavec)) : Bool)
      then (raise_GP0 ())
      else (pure ())
      if (((xcomp_bv &&& (0x7FFFFFFFFFFFFFFF#64 &&& (Complement.complement (← readReg XCR0)))) != (zeros
             (n := 64))) : Bool)
      then (raise_GP0 ())
      else (pure ())
      if (((xstate_bv &&& (Complement.complement (xcomp_bv &&& 0x7FFFFFFFFFFFFFFF#64))) != (zeros
             (n := 64))) : Bool)
      then (raise_GP0 ())
      else (pure ())
      let loop_i_lower := 0
      let loop_i_upper := 5
      let mut loop_vars := ()
      for i in [loop_i_lower:loop_i_upper:1]i do
        let () := loop_vars
        loop_vars ← do
          if (((← (read_mem_data (n := 64) (← (legacy_at base (528 +i (8 *i i)))))) != (zeros
                 (n := 64))) : Bool)
          then (raise_GP0 ())
          else (pure ())
      (pure loop_vars)
      if ((((BitVec.access rfbm 1) == 1#1) && ((BitVec.access xstate_bv 1) == 1#1)) : Bool)
      then (check_image_mxcsr base)
      else (pure ())
      (xrstor_check_xfd rfbm xstate_bv)
      (xrstor_compacted base rfbm xstate_bv xcomp_bv w))
  else
    (do
      if (((xstate_bv &&& (Complement.complement (← readReg XCR0))) != (zeros (n := 64))) : Bool)
      then (raise_GP0 ())
      else (pure ())
      if (((xcomp_bv ||| (← (read_mem_data (n := 64) (← (legacy_at base 528))))) != (zeros
             (n := 64))) : Bool)
      then (raise_GP0 ())
      else (pure ())
      if ((((BitVec.access rfbm 1) == 1#1) || ((BitVec.access rfbm 2) == 1#1)) : Bool)
      then (check_image_mxcsr base)
      else (pure ())
      (xrstor_check_xfd rfbm xstate_bv)
      (xrstor_standard base rfbm xstate_bv w))

/-- Type quantifiers: k_ex1350371_ : Bool -/
def exec_xrstors (base : LegacyArea) (mask : (BitVec 64)) (w : Bool) : SailM Unit := do
  let rfbm ← (( do (pure (mask &&& (← readReg XCR0))) ) : SailM qword )
  let xstate_bv ← (( do (read_mem_data (n := 64) (← (legacy_at base 512))) ) : SailM qword )
  let xcomp_bv ← (( do (read_mem_data (n := 64) (← (legacy_at base 520))) ) : SailM qword )
  if (((BitVec.access xcomp_bv 63) == 0#1) : Bool)
  then (raise_GP0 ())
  else (pure ())
  if (((xcomp_bv &&& (0x7FFFFFFFFFFFFFFF#64 &&& (Complement.complement (← readReg XCR0)))) != (zeros
         (n := 64))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  if (((xstate_bv &&& (Complement.complement (xcomp_bv &&& 0x7FFFFFFFFFFFFFFF#64))) != (zeros
         (n := 64))) : Bool)
  then (raise_GP0 ())
  else (pure ())
  let loop_i_lower := 0
  let loop_i_upper := 5
  let mut loop_vars := ()
  for i in [loop_i_lower:loop_i_upper:1]i do
    let () := loop_vars
    loop_vars ← do
      if (((← (read_mem_data (n := 64) (← (legacy_at base (528 +i (8 *i i)))))) != (zeros
             (n := 64))) : Bool)
      then (raise_GP0 ())
      else (pure ())
  (pure loop_vars)
  if ((((BitVec.access rfbm 1) == 1#1) && ((BitVec.access xstate_bv 1) == 1#1)) : Bool)
  then (check_image_mxcsr base)
  else (pure ())
  (xrstor_check_xfd rfbm xstate_bv)
  (xrstor_compacted base rfbm xstate_bv xcomp_bv w)

