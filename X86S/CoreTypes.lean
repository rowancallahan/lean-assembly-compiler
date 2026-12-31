import Sail
import X86S.Defs
import X86S.SpecializationArchSem
import X86S.FakeReal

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

def undefined_ProcessorMode (_ : Unit) : SailM ProcessorMode := do
  (internal_pick [RealMode, ProtectedMode, Virtual8086Mode, CompatibilityMode, LongMode])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 4 -/
def ProcessorMode_of_num (arg_ : Nat) : ProcessorMode :=
  match arg_ with
  | 0 => RealMode
  | 1 => ProtectedMode
  | 2 => Virtual8086Mode
  | 3 => CompatibilityMode
  | _ => LongMode

def num_of_ProcessorMode (arg_ : ProcessorMode) : Int :=
  match arg_ with
  | .RealMode => 0
  | .ProtectedMode => 1
  | .Virtual8086Mode => 2
  | .CompatibilityMode => 3
  | .LongMode => 4

def undefined_PTAccess (_ : Unit) : SailM PTAccess := do
  (internal_pick [PT_Read, PT_Write, PT_Execute, PT_Implicit, PT_ImplicitWrite])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 4 -/
def PTAccess_of_num (arg_ : Nat) : PTAccess :=
  match arg_ with
  | 0 => PT_Read
  | 1 => PT_Write
  | 2 => PT_Execute
  | 3 => PT_Implicit
  | _ => PT_ImplicitWrite

def num_of_PTAccess (arg_ : PTAccess) : Int :=
  match arg_ with
  | .PT_Read => 0
  | .PT_Write => 1
  | .PT_Execute => 2
  | .PT_Implicit => 3
  | .PT_ImplicitWrite => 4

def undefined_GPRRef (_ : Unit) : SailM GPRRef := do
  (pure { gpr_idx := ← (undefined_range 0 15)
          has_rex := ← (undefined_bool ()) })

def ES : segreg_idx := 0

def CS : segreg_idx := 1

def SS : segreg_idx := 2

def DS : segreg_idx := 3

def FS : segreg_idx := 4

def GS : segreg_idx := 5

def undefined_MemRef (_ : Unit) : SailM MemRef := do
  (pure { seg := ← (undefined_range 0 5)
          addr := ← (undefined_bitvector 64) })

def undefined_SegDescCache (_ : Unit) : SailM SegDescCache := do
  (pure { seg_base := ← (undefined_bitvector 64)
          seg_limit := ← (undefined_bitvector 32)
          seg_type := ← (undefined_bitvector 4)
          seg_s := ← (undefined_bitvector 1)
          seg_dpl := ← (undefined_range 0 3)
          seg_present := ← (undefined_bitvector 1)
          seg_db := ← (undefined_bitvector 1)
          seg_l := ← (undefined_bitvector 1)
          seg_g := ← (undefined_bitvector 1) })

def default_seg_desc_cache (_ : Unit) : SegDescCache :=
  { seg_base := 0x0000000000000000#64
    seg_limit := 0x0000FFFF#32
    seg_type := 0x3#4
    seg_s := 1#1
    seg_dpl := 0
    seg_present := 1#1
    seg_db := 0#1
    seg_l := 0#1
    seg_g := 0#1 }

def undefined_ExceptionClass (_ : Unit) : SailM ExceptionClass := do
  (internal_pick [EC_Benign, EC_Contributory, EC_PageFault])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def ExceptionClass_of_num (arg_ : Nat) : ExceptionClass :=
  match arg_ with
  | 0 => EC_Benign
  | 1 => EC_Contributory
  | _ => EC_PageFault

def num_of_ExceptionClass (arg_ : ExceptionClass) : Int :=
  match arg_ with
  | .EC_Benign => 0
  | .EC_Contributory => 1
  | .EC_PageFault => 2

def undefined_EventKind (_ : Unit) : SailM EventKind := do
  (internal_pick [EV_Exception, EV_SoftwareInt, EV_ExternalInt])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def EventKind_of_num (arg_ : Nat) : EventKind :=
  match arg_ with
  | 0 => EV_Exception
  | 1 => EV_SoftwareInt
  | _ => EV_ExternalInt

def num_of_EventKind (arg_ : EventKind) : Int :=
  match arg_ with
  | .EV_Exception => 0
  | .EV_SoftwareInt => 1
  | .EV_ExternalInt => 2

def EXN_DE : exception_vector := 0

def EXN_DB : exception_vector := 1

def EXN_NMI : exception_vector := 2

def EXN_BP : exception_vector := 3

def EXN_OF : exception_vector := 4

def EXN_BR : exception_vector := 5

def EXN_UD : exception_vector := 6

def EXN_NM : exception_vector := 7

def EXN_DF : exception_vector := 8

def EXN_TS : exception_vector := 10

def EXN_NP : exception_vector := 11

def EXN_SS : exception_vector := 12

def EXN_GP : exception_vector := 13

def EXN_PF : exception_vector := 14

def EXN_MF : exception_vector := 16

def EXN_AC : exception_vector := 17

def EXN_MC : exception_vector := 18

def EXN_XM : exception_vector := 19

