import X86S.Prelude
import X86S.Regs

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

def read_rflags (_ : Unit) : SailM (BitVec 64) := do
  let r : qword := (zeros (n := 64))
  let r ← (pure (BitVec.update r 0 (← readReg CF)))
  let r : qword := (BitVec.update r 1 1#1)
  let r ← (pure (BitVec.update r 2 (← readReg PF)))
  let r ← (pure (BitVec.update r 4 (← readReg AF)))
  let r ← (pure (BitVec.update r 6 (← readReg ZF)))
  let r ← (pure (BitVec.update r 7 (← readReg SF)))
  let r ← (pure (BitVec.update r 8 (← readReg TF)))
  let r ← (pure (BitVec.update r 9 (← readReg IF_flag)))
  let r ← (pure (BitVec.update r 10 (← readReg DF)))
  let r ← (pure (BitVec.update r 11 (← readReg OF)))
  let r ← (pure (Sail.BitVec.updateSubrange r 13 12 (← readReg IOPL)))
  let r ← (pure (BitVec.update r 14 (← readReg NT)))
  let r ← (pure (BitVec.update r 16 (← readReg RF)))
  let r ←
    (pure (BitVec.update r 17
        (← do
          if (((← readReg cur_mode) == Virtual8086Mode) : Bool)
          then (pure 1#1)
          else (pure 0#1))))
  let r ← (pure (BitVec.update r 18 (← readReg AC_flag)))
  let r ← (pure (BitVec.update r 19 (← readReg VIF)))
  let r ← (pure (BitVec.update r 20 (← readReg VIP)))
  (pure (BitVec.update r 21 (← readReg ID)))

def write_rflags (v : (BitVec 64)) : SailM Unit := do
  writeReg CF (BitVec.access v 0)
  writeReg PF (BitVec.access v 2)
  writeReg AF (BitVec.access v 4)
  writeReg ZF (BitVec.access v 6)
  writeReg SF (BitVec.access v 7)
  writeReg TF (BitVec.access v 8)
  writeReg IF_flag (BitVec.access v 9)
  writeReg DF (BitVec.access v 10)
  writeReg OF (BitVec.access v 11)
  writeReg IOPL (Sail.BitVec.extractLsb v 13 12)
  writeReg NT (BitVec.access v 14)
  writeReg AC_flag (BitVec.access v 18)
  writeReg ID (BitVec.access v 21)

def finish_system_register_move (_ : Unit) : SailM Unit := do
  if (((← readReg vendor) == Vendor_Intel) : Bool)
  then
    (do
      writeReg CF (← (undefined_bitvector 1))
      writeReg PF (← (undefined_bitvector 1))
      writeReg AF (← (undefined_bitvector 1))
      writeReg ZF (← (undefined_bitvector 1))
      writeReg SF (← (undefined_bitvector 1))
      writeReg OF (← (undefined_bitvector 1)))
  else (pure ())

def compute_PF (val8 : (BitVec 8)) : (BitVec 1) :=
  let r4 : (BitVec 4) := ((Sail.BitVec.extractLsb val8 7 4) ^^^ (Sail.BitVec.extractLsb val8 3 0))
  let r2 : (BitVec 2) := ((Sail.BitVec.extractLsb r4 3 2) ^^^ (Sail.BitVec.extractLsb r4 1 0))
  let r1 : (BitVec 1) := ((BitVec.access r2 1) ^^^ (BitVec.access r2 0))
  (BitVec.access (Complement.complement r1) 0)

/-- Type quantifiers: k_n : Nat, k_n ≥ 8 -/
def update_SF_ZF_PF (result : (BitVec k_n)) : SailM Unit := do
  writeReg SF (BitVec.access result ((Sail.BitVec.length result) -i 1))
  let zf_wide : (BitVec (k_n + 1)) := (BitVec.subInt (0#1 +++ result) 1)
  writeReg ZF (BitVec.access zf_wide (Sail.BitVec.length result))
  writeReg PF (compute_PF (Sail.BitVec.extractLsb result 7 0))

/-- Type quantifiers: k_n : Nat, k_n ≥ 8 -/
def update_flags_add_no_cf (result : (BitVec k_n)) (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM Unit := do
  writeReg OF (BitVec.access
    ((Complement.complement
        ((Sail.BitVec.extractLsb a ((Sail.BitVec.length result) -i 1)
            ((Sail.BitVec.length result) -i 1)) ^^^ (Sail.BitVec.extractLsb b
            ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)))) &&& ((Sail.BitVec.extractLsb
          result ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)) ^^^ (Sail.BitVec.extractLsb
          a ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)))) 0)
  let af_wide : (BitVec 5) :=
    ((0#1 +++ (Sail.BitVec.extractLsb a 3 0)) + (0#1 +++ (Sail.BitVec.extractLsb b 3 0)))
  writeReg AF (BitVec.access af_wide 4)
  (update_SF_ZF_PF result)

/-- Type quantifiers: k_n : Nat, k_n ≥ 8 -/
def update_flags_sub_no_cf (result : (BitVec k_n)) (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM Unit := do
  writeReg OF (BitVec.access
    (((Sail.BitVec.extractLsb a ((Sail.BitVec.length result) -i 1)
          ((Sail.BitVec.length result) -i 1)) ^^^ (Sail.BitVec.extractLsb b
          ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1))) &&& ((Sail.BitVec.extractLsb
          result ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)) ^^^ (Sail.BitVec.extractLsb
          a ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)))) 0)
  let af_wide : (BitVec 5) :=
    ((0#1 +++ (Sail.BitVec.extractLsb a 3 0)) - (0#1 +++ (Sail.BitVec.extractLsb b 3 0)))
  writeReg AF (BitVec.access af_wide 4)
  (update_SF_ZF_PF result)

/-- Type quantifiers: k_n : Nat, k_n ≥ 8 -/
def update_flags_add (result : (BitVec k_n)) (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM Unit := do
  let cf_wide : (BitVec (k_n + 1)) := ((0#1 +++ a) + (0#1 +++ b))
  writeReg CF (BitVec.access cf_wide (Sail.BitVec.length result))
  writeReg OF (BitVec.access
    ((Complement.complement
        ((Sail.BitVec.extractLsb a ((Sail.BitVec.length result) -i 1)
            ((Sail.BitVec.length result) -i 1)) ^^^ (Sail.BitVec.extractLsb b
            ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)))) &&& ((Sail.BitVec.extractLsb
          result ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)) ^^^ (Sail.BitVec.extractLsb
          a ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)))) 0)
  let af_wide : (BitVec 5) :=
    ((0#1 +++ (Sail.BitVec.extractLsb a 3 0)) + (0#1 +++ (Sail.BitVec.extractLsb b 3 0)))
  writeReg AF (BitVec.access af_wide 4)
  (update_SF_ZF_PF result)

/-- Type quantifiers: k_n : Nat, k_n ≥ 8 -/
def update_flags_sub (result : (BitVec k_n)) (a : (BitVec k_n)) (b : (BitVec k_n)) : SailM Unit := do
  let cf_wide : (BitVec (k_n + 1)) := ((0#1 +++ a) - (0#1 +++ b))
  writeReg CF (BitVec.access cf_wide (Sail.BitVec.length result))
  writeReg OF (BitVec.access
    (((Sail.BitVec.extractLsb a ((Sail.BitVec.length result) -i 1)
          ((Sail.BitVec.length result) -i 1)) ^^^ (Sail.BitVec.extractLsb b
          ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1))) &&& ((Sail.BitVec.extractLsb
          result ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)) ^^^ (Sail.BitVec.extractLsb
          a ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1)))) 0)
  let af_wide : (BitVec 5) :=
    ((0#1 +++ (Sail.BitVec.extractLsb a 3 0)) - (0#1 +++ (Sail.BitVec.extractLsb b 3 0)))
  writeReg AF (BitVec.access af_wide 4)
  (update_SF_ZF_PF result)

/-- Type quantifiers: k_n : Nat, k_n ≥ 8 -/
def update_flags_adc (result : (BitVec k_n)) (a : (BitVec k_n)) (b : (BitVec k_n)) (carry_in : (BitVec 1)) : SailM Unit := do
  let cf_wide : (BitVec (k_n + 1)) :=
    (((0#1 +++ a) + (0#1 +++ b)) + (zero_extend (m := ((Sail.BitVec.length result) +i 1)) carry_in))
  let of_wide : (BitVec (k_n + 1)) :=
    (((sign_extend (m := ((Sail.BitVec.length result) +i 1)) a) + (sign_extend
          (m := ((Sail.BitVec.length result) +i 1)) b)) + (zero_extend
        (m := ((Sail.BitVec.length result) +i 1)) carry_in))
  writeReg OF (BitVec.access
    ((Sail.BitVec.extractLsb of_wide (Sail.BitVec.length result) (Sail.BitVec.length result)) ^^^ (Sail.BitVec.extractLsb
        of_wide ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1))) 0)
  let af_wide : (BitVec 5) :=
    (((0#1 +++ (Sail.BitVec.extractLsb a 3 0)) + (0#1 +++ (Sail.BitVec.extractLsb b 3 0))) + (zero_extend
        (m := 5) carry_in))
  writeReg AF (BitVec.access af_wide 4)
  writeReg CF (BitVec.access cf_wide (Sail.BitVec.length result))
  (update_SF_ZF_PF result)

/-- Type quantifiers: k_n : Nat, k_n ≥ 8 -/
def update_flags_sbb (result : (BitVec k_n)) (a : (BitVec k_n)) (b : (BitVec k_n)) (borrow_in : (BitVec 1)) : SailM Unit := do
  let cf_wide : (BitVec (k_n + 1)) :=
    (((0#1 +++ a) - (0#1 +++ b)) - (zero_extend (m := ((Sail.BitVec.length result) +i 1)) borrow_in))
  let of_wide : (BitVec (k_n + 1)) :=
    (((sign_extend (m := ((Sail.BitVec.length result) +i 1)) a) - (sign_extend
          (m := ((Sail.BitVec.length result) +i 1)) b)) - (zero_extend
        (m := ((Sail.BitVec.length result) +i 1)) borrow_in))
  writeReg OF (BitVec.access
    ((Sail.BitVec.extractLsb of_wide (Sail.BitVec.length result) (Sail.BitVec.length result)) ^^^ (Sail.BitVec.extractLsb
        of_wide ((Sail.BitVec.length result) -i 1) ((Sail.BitVec.length result) -i 1))) 0)
  let af_wide : (BitVec 5) :=
    (((0#1 +++ (Sail.BitVec.extractLsb a 3 0)) - (0#1 +++ (Sail.BitVec.extractLsb b 3 0))) - (zero_extend
        (m := 5) borrow_in))
  writeReg AF (BitVec.access af_wide 4)
  writeReg CF (BitVec.access cf_wide (Sail.BitVec.length result))
  (update_SF_ZF_PF result)

/-- Type quantifiers: cc : Nat, 0 ≤ cc ∧ cc ≤ 15 -/
def eval_cc (cc : Nat) : SailM (BitVec 1) := do
  let sf_ne_of ← (( do (pure ((← readReg SF) ^^^ (← readReg OF))) ) : SailM (BitVec 1) )
  let results ← (( do
    (pure (((Complement.complement (← readReg ZF)) &&& (Complement.complement sf_ne_of)) +++ (((← readReg ZF) ||| sf_ne_of) +++ ((Complement.complement
              sf_ne_of) +++ (sf_ne_of +++ ((Complement.complement (← readReg PF)) +++ ((← readReg PF) +++ ((Complement.complement
                      (← readReg SF)) +++ ((← readReg SF) +++ (((Complement.complement
                            (← readReg CF)) &&& (Complement.complement (← readReg ZF))) +++ (((← readReg CF) ||| (← readReg ZF)) +++ ((Complement.complement
                              (← readReg ZF)) +++ ((← readReg ZF) +++ ((Complement.complement
                                  (← readReg CF)) +++ ((← readReg CF) +++ ((Complement.complement
                                      (← readReg OF)) +++ (← readReg OF))))))))))))))))) ) :
    SailM (BitVec 16) )
  (pure (BitVec.access results cc))

/-- Type quantifiers: k_n : Nat, k_n ≥ 8 -/
def update_flags_logic (result : (BitVec k_n)) : SailM Unit := do
  writeReg CF 0#1
  writeReg OF 0#1
  writeReg AF (← (undefined_bitvector 1))
  (update_SF_ZF_PF result)

