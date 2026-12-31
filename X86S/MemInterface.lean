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

def undefined_x86_access_type (_ : Unit) : SailM x86_access_type := do
  (internal_pick [AT_data, AT_ifetch, AT_ttw, AT_implicit])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def x86_access_type_of_num (arg_ : Nat) : x86_access_type :=
  match arg_ with
  | 0 => AT_data
  | 1 => AT_ifetch
  | 2 => AT_ttw
  | _ => AT_implicit

def num_of_x86_access_type (arg_ : x86_access_type) : Int :=
  match arg_ with
  | .AT_data => 0
  | .AT_ifetch => 1
  | .AT_ttw => 2
  | .AT_implicit => 3

def undefined_x86_mem_acc (_ : Unit) : SailM x86_mem_acc := do
  (pure { access_type := ← (undefined_x86_access_type ())
          locked := ← (undefined_bool ()) })

def undefined_x86_barrier (_ : Unit) : SailM x86_barrier := do
  (internal_pick [Barrier_MFENCE, Barrier_LFENCE, Barrier_SFENCE])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def x86_barrier_of_num (arg_ : Nat) : x86_barrier :=
  match arg_ with
  | 0 => Barrier_MFENCE
  | 1 => Barrier_LFENCE
  | _ => Barrier_SFENCE

def num_of_x86_barrier (arg_ : x86_barrier) : Int :=
  match arg_ with
  | .Barrier_MFENCE => 0
  | .Barrier_LFENCE => 1
  | .Barrier_SFENCE => 2

def undefined_x86_barrier_event (_ : Unit) : SailM x86_barrier_event := do
  (pure { kind := ← (undefined_x86_barrier ()) })

def mem_barrier (b : x86_barrier) : SailM Unit := do
  (sail_barrier { kind := b })

