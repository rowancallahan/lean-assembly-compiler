import X86S.X86S
import X86S.Flow
import X86S.Prelude
import X86S.Regs
import X86S.Rflags
import X86S.Exceptions
import X86S.Mem
import X86S.Operands
import X86S.Branchless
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

/-- Type quantifiers: k_os : Nat, List.elem k_os [8, 16, 32, 64] -/
def exec_inc (a : (BitVec k_os)) : SailM (BitVec k_os) := do
  (update_flags_add_no_cf (BitVec.addInt a 1) a (zero_extend (m := (Sail.BitVec.length a)) 1#1))
  (pure (BitVec.addInt a 1))

/-- Type quantifiers: k_os : Nat, List.elem k_os [8, 16, 32, 64] -/
def exec_dec (a : (BitVec k_os)) : SailM (BitVec k_os) := do
  (update_flags_sub_no_cf (BitVec.subInt a 1) a (zero_extend (m := (Sail.BitVec.length a)) 1#1))
  (pure (BitVec.subInt a 1))

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_mul {os : _} (src : (BitVec os)) : SailM Unit := do
  let product ← (( do
    (pure ((BitVec.toNatInt (← (read_gpr (os := os) RAX))) *i (BitVec.toNatInt src))) ) : SailM
    Int )
  let result : (BitVec (os * 2)) := (to_bits_truncate (l := (os *i 2)) product)
  if ((os == 8) : Bool)
  then (write_gpr (os := (os *i 2)) RAX result)
  else
    (do
      (write_gpr (os := (((os -i 1) -i 0) +i 1)) RAX (Sail.BitVec.extractLsb result (os -i 1) 0))
      (write_gpr (os := ((((os *i 2) -i 1) -i os) +i 1)) RDX
        (Sail.BitVec.extractLsb result ((os *i 2) -i 1) os)))
  writeReg CF (is_nonzero (Sail.BitVec.extractLsb result ((os *i 2) -i 1) os))
  writeReg OF (← readReg CF)
  writeReg SF (← (undefined_bitvector 1))
  writeReg ZF (← (undefined_bitvector 1))
  writeReg AF (← (undefined_bitvector 1))
  writeReg PF (← (undefined_bitvector 1))

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_div {os : _} (src : (BitVec os)) : SailM Unit := do
  let divisor := (BitVec.toNatInt src)
  if ((divisor == 0) : Bool)
  then (raise_DE ())
  else (pure ())
  sail_assert (divisor >b 0) "insn_groups.sail:46.20-46.21"
  let dividend ← do
    if ((os == 8) : Bool)
    then (pure (BitVec.toNatInt (← (read_gpr (os := 16) RAX))))
    else do
      (pure (BitVec.toNatInt ((← (read_gpr (os := os) RDX)) +++ (← (read_gpr (os := os) RAX)))))
  let quotient := (Int.tdiv dividend divisor)
  let remainder := (dividend -i (quotient *i divisor))
  if ((quotient ≥b (2 ^i os)) : Bool)
  then (raise_DE ())
  else (pure ())
  let q_bits := (to_bits_truncate (l := os) quotient)
  let r_bits := (to_bits_truncate (l := os) remainder)
  if ((os == 8) : Bool)
  then (write_gpr (os := (os +i os)) RAX (r_bits +++ q_bits))
  else
    (do
      (write_gpr (os := os) RAX q_bits)
      (write_gpr (os := os) RDX r_bits))
  writeReg CF (← (undefined_bitvector 1))
  writeReg OF (← (undefined_bitvector 1))
  writeReg SF (← (undefined_bitvector 1))
  writeReg ZF (← (undefined_bitvector 1))
  writeReg AF (← (undefined_bitvector 1))
  writeReg PF (← (undefined_bitvector 1))

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_idiv {os : _} (src : (BitVec os)) : SailM Unit := do
  let divisor := (BitVec.toInt src)
  if ((divisor == 0) : Bool)
  then (raise_DE ())
  else (pure ())
  sail_assert (divisor != 0) "insn_groups.sail:75.21-75.22"
  let dividend ← do
    if ((os == 8) : Bool)
    then (pure (BitVec.toInt (← (read_gpr (os := 16) RAX))))
    else (pure (BitVec.toInt ((← (read_gpr (os := os) RDX)) +++ (← (read_gpr (os := os) RAX)))))
  let quotient := (Int.tdiv dividend divisor)
  let remainder := (Int.tmod dividend divisor)
  if (((quotient <b (Neg.neg (2 ^i (os -i 1)))) || (((2 ^i (os -i 1)) -i 1) <b quotient)) : Bool)
  then (raise_DE ())
  else (pure ())
  let q_bits := (to_bits_truncate (l := os) quotient)
  let r_bits := (to_bits_truncate (l := os) remainder)
  if ((os == 8) : Bool)
  then (write_gpr (os := (os +i os)) RAX (r_bits +++ q_bits))
  else
    (do
      (write_gpr (os := os) RAX q_bits)
      (write_gpr (os := os) RDX r_bits))
  writeReg CF (← (undefined_bitvector 1))
  writeReg OF (← (undefined_bitvector 1))
  writeReg SF (← (undefined_bitvector 1))
  writeReg ZF (← (undefined_bitvector 1))
  writeReg AF (← (undefined_bitvector 1))
  writeReg PF (← (undefined_bitvector 1))

/-- Type quantifiers: os : Nat, List.elem os [8, 16, 32, 64] -/
def exec_imul_1 {os : _} (src : (BitVec os)) : SailM Unit := do
  let product ← (( do
    (pure ((BitVec.toInt (← (read_gpr (os := os) RAX))) *i (BitVec.toInt src))) ) : SailM Int )
  let result : (BitVec (os * 2)) := (to_bits_truncate (l := (os *i 2)) product)
  if ((os == 8) : Bool)
  then (write_gpr (os := (os *i 2)) RAX result)
  else
    (do
      (write_gpr (os := (((os -i 1) -i 0) +i 1)) RAX (Sail.BitVec.extractLsb result (os -i 1) 0))
      (write_gpr (os := ((((os *i 2) -i 1) -i os) +i 1)) RDX
        (Sail.BitVec.extractLsb result ((os *i 2) -i 1) os)))
  writeReg CF (is_nonzero
    ((Sail.BitVec.extractLsb result ((os *i 2) -i 1) os) ^^^ (sign_extend
        (m := ((((os *i 2) -i 1) -i os) +i 1)) (BitVec.access result (os -i 1)))))
  writeReg OF (← readReg CF)
  writeReg SF (← (undefined_bitvector 1))
  writeReg ZF (← (undefined_bitvector 1))
  writeReg AF (← (undefined_bitvector 1))
  writeReg PF (← (undefined_bitvector 1))

/-- Type quantifiers: os : Nat, List.elem os [16, 32, 64] -/
def exec_push_imm {os : _} (imm : (BitVec os)) : SailM Unit := do
  match os with
  | 16 => (push (n := 16) imm)
  | 32 =>
    (do
      if (((← readReg cur_mode) == LongMode) : Bool)
      then (push (n := 64) (sign_extend (m := 64) imm))
      else (push (n := 32) imm))
  | _ => (push (n := 64) imm)

/-- Type quantifiers: reg_field : Nat, 0 ≤ reg_field ∧ reg_field ≤ 7 -/
def dispatch_group3_byte (pfx : Prefixes) (reg_field : Nat) (dest : RM) : SailM Unit := do
  if (((reg_field == 0) || (reg_field == 1)) : Bool)
  then
    (do
      let imm ← (( do (fetch 1) ) : SailM byte )
      if (pfx.has_lock : Bool)
      then (raise_UD ())
      else (pure ())
      (update_flags_logic ((← (read_rm_val (os := 8) dest)) &&& imm)))
  else
    (do
      (check_lock_rm pfx dest (reg_field ≥b 4))
      let x ← do
        if ((reg_field ≤b 3) : Bool)
        then (read_rmw (os := 8) dest)
        else (read_rm_val (os := 8) dest)
      match reg_field with
      | 2 => (write_rm_val (os := 8) dest (x ^^^ 0xFF#8))
      | 3 =>
        (do
          (update_flags_sub ((zeros (n := 8)) - x) (zeros (n := 8)) x)
          (write_rm_val (os := 8) dest ((zeros (n := 8)) - x)))
      | 4 => (exec_mul (os := 8) x)
      | 5 => (exec_imul_1 (os := 8) x)
      | 6 => (exec_div (os := 8) x)
      | _ => (exec_idiv (os := 8) x))

/-- Type quantifiers: os : Nat, reg_field : Nat, 0 ≤ reg_field ∧ reg_field ≤ 7, List.elem os
  [16, 32, 64] -/
def dispatch_group3 (pfx : Prefixes) (reg_field : Nat) (dest : RM) (os : Nat) : SailM Unit := do
  if (((reg_field == 0) || (reg_field == 1)) : Bool)
  then
    (do
      let imm ← (( do
        (pure (sign_extend (m := 64)
            (← (fetch
                (if ((os == 16) : Bool)
                then 2
                else 4))))) ) : SailM qword )
      if (pfx.has_lock : Bool)
      then (raise_UD ())
      else (pure ())
      (update_flags_logic
        ((← (read_rm_val (os := os) dest)) &&& (Sail.BitVec.extractLsb imm (os -i 1) 0))))
  else
    (do
      (check_lock_rm pfx dest (reg_field ≥b 4))
      let x ← do
        if ((reg_field ≤b 3) : Bool)
        then (read_rmw (os := os) dest)
        else (read_rm_val (os := os) dest)
      match reg_field with
      | 2 => (write_rm_val (os := (Sail.BitVec.length x)) dest (Complement.complement x))
      | 3 =>
        (do
          (update_flags_sub ((zeros (n := (Sail.BitVec.length x))) - x)
            (zeros (n := (Sail.BitVec.length x))) x)
          (write_rm_val (os := os) dest ((zeros (n := (Sail.BitVec.length x))) - x)))
      | 4 => (exec_mul (os := (Sail.BitVec.length x)) x)
      | 5 => (exec_imul_1 (os := (Sail.BitVec.length x)) x)
      | 6 => (exec_div (os := (Sail.BitVec.length x)) x)
      | _ => (exec_idiv (os := (Sail.BitVec.length x)) x))

/-- Type quantifiers: reg_field : Nat, 0 ≤ reg_field ∧ reg_field ≤ 7 -/
def dispatch_group5 (reg_field : Nat) (dest : RM) (pfx : Prefixes) : SailM Unit := do
  match reg_field with
  | 0 =>
    (do
      let os ← do (opsize pfx)
      (write_rm_val (os := os) dest (← (exec_inc (← (read_rmw (os := os) dest))))))
  | 1 =>
    (do
      let os ← do (opsize pfx)
      (write_rm_val (os := os) dest (← (exec_dec (← (read_rmw (os := os) dest))))))
  | 2 =>
    (do
      let os ← do (opsize_forced64 pfx)
      let target ← (( do (pure (zero_extend (m := 64) (← (read_rm_val (os := os) dest)))) ) :
        SailM qword )
      (call_near os target))
  | 3 =>
    (do
      match dest with
      | .RM_reg _ => (raise_UD ())
      | .RM_mem m =>
        (do
          let os ← do (opsize pfx)
          let (far_offset, far_selector) ← do
            (read_far_pointer (← (far_pointer_offset_size os)) (← (get_address_size pfx)) m)
          (exec_far_call far_selector far_offset os)))
  | 4 =>
    (branch_near
      (zero_extend (m := 64) (← (read_rm_val (os := (← (opsize_forced64 pfx))) dest))))
  | 5 =>
    (do
      match dest with
      | .RM_reg _ => (raise_UD ())
      | .RM_mem m =>
        (do
          let os ← do (opsize pfx)
          let (far_offset, far_selector) ← do
            (read_far_pointer (← (far_pointer_offset_size os)) (← (get_address_size pfx)) m)
          (exec_far_jmp far_selector far_offset os)))
  | 6 =>
    (do
      let os ← do (opsize_default64 pfx)
      (exec_push_imm (os := os) (← (read_rm_val (os := os) dest))))
  | _ => (raise_UD ())

/-- Type quantifiers: k_os : Nat, List.elem k_os [8, 16, 32, 64] -/
def exec_shl (a : (BitVec k_os)) (count_raw : (BitVec 8)) : SailM (BitVec k_os) := do
  let count : Nat :=
    match (Sail.BitVec.length a) with
    | 64 => (Int.tmod (BitVec.toNatInt count_raw) 64)
    | _ => (Int.tmod (BitVec.toNatInt count_raw) 32)
  let count_bv : (BitVec 6) := (to_bits (l := 6) count)
  let old_CF ← do readReg CF
  let old_OF ← do readReg OF
  let old_SF ← do readReg SF
  let old_ZF ← do readReg ZF
  let old_PF ← do readReg PF
  let old_AF ← do readReg AF
  let result : (BitVec k_os) := (shiftl a count)
  let cf_count : Nat := (count +i (BitVec.toNatInt (is_zero count_bv)))
  let cf_idx : Nat := (Int.tmod (((Sail.BitVec.length result) +i 64) -i cf_count) 64)
  let a_ext : (BitVec 64) := (zero_extend (m := 64) a)
  writeReg CF (BitVec.access a_ext cf_idx)
  (update_SF_ZF_PF result)
  writeReg OF ((BitVec.access result ((Sail.BitVec.length result) -i 1)) ^^^ (← readReg CF))
  writeReg AF (← (undefined_bitvector 1))
  writeReg OF (blend (← (undefined_bitvector 1)) (← readReg OF) (is_eq count_bv 0b000001#6))
  writeReg CF (blend (← readReg CF) (← (undefined_bitvector 1))
    (is_ge_u (to_bits (l := 7) count) (to_bits (l := 7) (Sail.BitVec.length result))))
  let count_nz : (BitVec 1) := (is_nonzero count_bv)
  writeReg CF (blend old_CF (← readReg CF) count_nz)
  writeReg OF (blend old_OF (← readReg OF) count_nz)
  writeReg SF (blend old_SF (← readReg SF) count_nz)
  writeReg ZF (blend old_ZF (← readReg ZF) count_nz)
  writeReg PF (blend old_PF (← readReg PF) count_nz)
  writeReg AF (blend old_AF (← readReg AF) count_nz)
  (pure (blend a result count_nz))

/-- Type quantifiers: k_os : Nat, List.elem k_os [8, 16, 32, 64] -/
def exec_shr (a : (BitVec k_os)) (count_raw : (BitVec 8)) : SailM (BitVec k_os) := do
  let mod_val : Nat :=
    if (((Sail.BitVec.length a) == 64) : Bool)
    then 64
    else 32
  let count : Nat := (Int.tmod (BitVec.toNatInt count_raw) mod_val)
  let count_bv : (BitVec 6) := (to_bits (l := 6) count)
  let old_CF ← do readReg CF
  let old_OF ← do readReg OF
  let old_SF ← do readReg SF
  let old_ZF ← do readReg ZF
  let old_PF ← do readReg PF
  let old_AF ← do readReg AF
  let result : (BitVec k_os) := (shiftr a count)
  let cf_count : Nat := (count +i (BitVec.toNatInt (is_zero count_bv)))
  sail_assert (cf_count ≥b 1) "insn_groups.sail:317.22-317.23"
  let a_ext : (BitVec 64) := (zero_extend (m := 64) a)
  writeReg CF (BitVec.access a_ext (cf_count -i 1))
  (update_SF_ZF_PF result)
  writeReg OF (BitVec.access a ((Sail.BitVec.length result) -i 1))
  writeReg AF (← (undefined_bitvector 1))
  writeReg OF (blend (← (undefined_bitvector 1)) (← readReg OF) (is_eq count_bv 0b000001#6))
  writeReg CF (blend (← readReg CF) (← (undefined_bitvector 1))
    (is_ge_u (to_bits (l := 7) count) (to_bits (l := 7) (Sail.BitVec.length result))))
  let count_nz : (BitVec 1) := (is_nonzero count_bv)
  writeReg CF (blend old_CF (← readReg CF) count_nz)
  writeReg OF (blend old_OF (← readReg OF) count_nz)
  writeReg SF (blend old_SF (← readReg SF) count_nz)
  writeReg ZF (blend old_ZF (← readReg ZF) count_nz)
  writeReg PF (blend old_PF (← readReg PF) count_nz)
  writeReg AF (blend old_AF (← readReg AF) count_nz)
  (pure (blend a result count_nz))

/-- Type quantifiers: k_os : Nat, List.elem k_os [8, 16, 32, 64] -/
def exec_sar (a : (BitVec k_os)) (count_raw : (BitVec 8)) : SailM (BitVec k_os) := do
  let mod_val : Nat :=
    if (((Sail.BitVec.length a) == 64) : Bool)
    then 64
    else 32
  let count : Nat := (Int.tmod (BitVec.toNatInt count_raw) mod_val)
  let count_bv : (BitVec 6) := (to_bits (l := 6) count)
  let old_CF ← do readReg CF
  let old_OF ← do readReg OF
  let old_SF ← do readReg SF
  let old_ZF ← do readReg ZF
  let old_PF ← do readReg PF
  let old_AF ← do readReg AF
  let cf_count : Nat := (count +i (BitVec.toNatInt (is_zero count_bv)))
  sail_assert (cf_count ≥b 1) "insn_groups.sail:352.22-352.23"
  let cf_idx_bv : (BitVec 7) :=
    (min_u (to_bits (l := 7) (cf_count -i 1)) (to_bits (l := 7) ((Sail.BitVec.length a) -i 1)))
  let cf_idx := (BitVec.toNatInt cf_idx_bv)
  sail_assert (cf_idx <b (Sail.BitVec.length a)) "insn_groups.sail:355.21-355.22"
  writeReg CF (BitVec.access a cf_idx)
  let result : (BitVec k_os) := (zopz0zKzKzK a count)
  (update_SF_ZF_PF result)
  writeReg OF 0#1
  writeReg AF (← (undefined_bitvector 1))
  writeReg OF (blend (← (undefined_bitvector 1)) (← readReg OF) (is_eq count_bv 0b000001#6))
  let count_nz : (BitVec 1) := (is_nonzero count_bv)
  writeReg CF (blend old_CF (← readReg CF) count_nz)
  writeReg OF (blend old_OF (← readReg OF) count_nz)
  writeReg SF (blend old_SF (← readReg SF) count_nz)
  writeReg ZF (blend old_ZF (← readReg ZF) count_nz)
  writeReg PF (blend old_PF (← readReg PF) count_nz)
  writeReg AF (blend old_AF (← readReg AF) count_nz)
  (pure (blend a result count_nz))

/-- Type quantifiers: k_os : Nat, List.elem k_os [8, 16, 32, 64] -/
def exec_rol (a : (BitVec k_os)) (count_raw : (BitVec 8)) : SailM (BitVec k_os) := do
  let count : Nat :=
    match (Sail.BitVec.length a) with
    | 64 => (Int.tmod (BitVec.toNatInt count_raw) 64)
    | _ => (Int.tmod (BitVec.toNatInt count_raw) 32)
  let old_CF ← do readReg CF
  let old_OF ← do readReg OF
  let result : (BitVec k_os) := (rotl a (Int.tmod count (Sail.BitVec.length a)))
  writeReg CF (BitVec.access result 0)
  writeReg OF ((BitVec.access result ((Sail.BitVec.length result) -i 1)) ^^^ (← readReg CF))
  writeReg OF (blend (← (undefined_bitvector 1)) (← readReg OF)
    (is_eq (to_bits (l := 6) count) 0b000001#6))
  let count_nz : (BitVec 1) := (is_nonzero (to_bits (l := 6) count))
  writeReg CF (blend old_CF (← readReg CF) count_nz)
  writeReg OF (blend old_OF (← readReg OF) count_nz)
  (pure (blend a result count_nz))

/-- Type quantifiers: k_os : Nat, List.elem k_os [8, 16, 32, 64] -/
def exec_ror (a : (BitVec k_os)) (count_raw : (BitVec 8)) : SailM (BitVec k_os) := do
  let count : Nat :=
    match (Sail.BitVec.length a) with
    | 64 => (Int.tmod (BitVec.toNatInt count_raw) 64)
    | _ => (Int.tmod (BitVec.toNatInt count_raw) 32)
  let old_CF ← do readReg CF
  let old_OF ← do readReg OF
  let result : (BitVec k_os) := (rotr a (Int.tmod count (Sail.BitVec.length a)))
  writeReg CF (BitVec.access result ((Sail.BitVec.length result) -i 1))
  writeReg OF ((BitVec.access result ((Sail.BitVec.length result) -i 1)) ^^^ (BitVec.access result
      ((Sail.BitVec.length result) -i 2)))
  writeReg OF (blend (← (undefined_bitvector 1)) (← readReg OF)
    (is_eq (to_bits (l := 6) count) 0b000001#6))
  let count_nz : (BitVec 1) := (is_nonzero (to_bits (l := 6) count))
  writeReg CF (blend old_CF (← readReg CF) count_nz)
  writeReg OF (blend old_OF (← readReg OF) count_nz)
  (pure (blend a result count_nz))

/-- Type quantifiers: k_os : Nat, List.elem k_os [8, 16, 32, 64] -/
def exec_rcl (a : (BitVec k_os)) (count_raw : (BitVec 8)) : SailM (BitVec k_os) := do
  let masked : Nat :=
    match (Sail.BitVec.length a) with
    | 64 => (Int.tmod (BitVec.toNatInt count_raw) 64)
    | _ => (Int.tmod (BitVec.toNatInt count_raw) 32)
  let masked_bv : (BitVec 6) := (to_bits (l := 6) masked)
  let old_OF ← do readReg OF
  let wide ← do (pure (a +++ (← readReg CF)))
  let rotated := (rotl wide (Int.tmod masked ((Sail.BitVec.length a) +i 1)))
  writeReg CF (BitVec.access rotated 0)
  writeReg OF ((BitVec.access rotated (Sail.BitVec.length a)) ^^^ (BitVec.access rotated 0))
  writeReg OF (blend (← (undefined_bitvector 1)) (← readReg OF) (is_eq masked_bv 0b000001#6))
  writeReg OF (blend old_OF (← readReg OF) (is_nonzero masked_bv))
  (pure (Sail.BitVec.extractLsb rotated (Sail.BitVec.length a) 1))

/-- Type quantifiers: k_os : Nat, List.elem k_os [8, 16, 32, 64] -/
def exec_rcr (a : (BitVec k_os)) (count_raw : (BitVec 8)) : SailM (BitVec k_os) := do
  let masked : Nat :=
    match (Sail.BitVec.length a) with
    | 64 => (Int.tmod (BitVec.toNatInt count_raw) 64)
    | _ => (Int.tmod (BitVec.toNatInt count_raw) 32)
  let masked_bv : (BitVec 6) := (to_bits (l := 6) masked)
  let old_OF ← do readReg OF
  writeReg OF ((BitVec.access a ((Sail.BitVec.length a) -i 1)) ^^^ (← readReg CF))
  writeReg OF (blend (← (undefined_bitvector 1)) (← readReg OF) (is_eq masked_bv 0b000001#6))
  writeReg OF (blend old_OF (← readReg OF) (is_nonzero masked_bv))
  let wide ← do (pure (a +++ (← readReg CF)))
  let rotated := (rotr wide (Int.tmod masked ((Sail.BitVec.length a) +i 1)))
  writeReg CF (BitVec.access rotated 0)
  (pure (Sail.BitVec.extractLsb rotated (Sail.BitVec.length a) 1))

/-- Type quantifiers: shift_op : Nat, os : Nat, List.elem os [8, 16, 32, 64], 0 ≤ shift_op ∧
  shift_op ≤ 7 -/
def exec_shift_rm (shift_op : Nat) (dest : RM) (count_raw : (BitVec 8)) (os : Nat) : SailM Unit := do
  let src_val ← do (read_rmw (os := os) dest)
  let new_val ← (( do
    match shift_op with
    | 0 => (exec_rol src_val count_raw)
    | 1 => (exec_ror src_val count_raw)
    | 2 => (exec_rcl src_val count_raw)
    | 3 => (exec_rcr src_val count_raw)
    | 4 => (exec_shl src_val count_raw)
    | 5 => (exec_shr src_val count_raw)
    | 6 => (exec_shl src_val count_raw)
    | _ => (exec_sar src_val count_raw) ) : SailM (BitVec os) )
  (write_rm_val (os := os) dest new_val)

