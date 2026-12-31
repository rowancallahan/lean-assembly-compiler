import X86S.CoreTypes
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

def undefined_SystemState (_ : Unit) : SailM SystemState := do
  (internal_pick [SysRunning, SysHalted, SysSyscall, SysWaitForSIPI])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 3 -/
def SystemState_of_num (arg_ : Nat) : SystemState :=
  match arg_ with
  | 0 => SysRunning
  | 1 => SysHalted
  | 2 => SysSyscall
  | _ => SysWaitForSIPI

def num_of_SystemState (arg_ : SystemState) : Int :=
  match arg_ with
  | .SysRunning => 0
  | .SysHalted => 1
  | .SysSyscall => 2
  | .SysWaitForSIPI => 3

/-- Type quantifiers: k_a : Type -/
def raise_GP (sel : (BitVec 32)) : SailM k_a := do
  sailThrow ((Fault (EXN_GP, sel)))

/-- Type quantifiers: k_a : Type -/
def raise_UD (_ : Unit) : SailM k_a := do
  sailThrow ((Fault (EXN_UD, 0x00000000#32)))

/-- Type quantifiers: k_a : Type -/
def raise_DE (_ : Unit) : SailM k_a := do
  sailThrow ((Fault (EXN_DE, 0x00000000#32)))

/-- Type quantifiers: k_a : Type -/
def raise_BR (_ : Unit) : SailM k_a := do
  sailThrow ((Fault (EXN_BR, 0x00000000#32)))

/-- Type quantifiers: k_a : Type -/
def raise_NM (_ : Unit) : SailM k_a := do
  sailThrow ((Fault (EXN_NM, 0x00000000#32)))

def check_cr0_sse (_ : Unit) : SailM Unit := do
  if (((BitVec.access (← readReg CR0) 2) == 1#1) : Bool)
  then (raise_UD ())
  else (pure ())
  if (((BitVec.access (← readReg CR0) 3) == 1#1) : Bool)
  then (raise_NM ())
  else (pure ())

def check_legacy_sse (_ : Unit) : SailM Unit := do
  if (((BitVec.access (← readReg CR4) 9) == 0#1) : Bool)
  then (raise_UD ())
  else (pure ())
  (check_cr0_sse ())

def check_cr0_ts (_ : Unit) : SailM Unit := do
  if (((BitVec.access (← readReg CR0) 3) == 1#1) : Bool)
  then (raise_NM ())
  else (pure ())

def check_cr0_em_vex (_ : Unit) : SailM Unit := do
  if ((((BitVec.access (← readReg CR0) 2) == 1#1) && (← readReg cpu_vex_em_ud)) : Bool)
  then (raise_UD ())
  else (pure ())

def check_cr0_x87 (_ : Unit) : SailM Unit := do
  if ((((BitVec.access (← readReg CR0) 2) == 1#1) || ((BitVec.access (← readReg CR0) 3) == 1#1)) : Bool)
  then (raise_NM ())
  else (pure ())

/-- Type quantifiers: k_a : Type -/
def raise_MF (_ : Unit) : SailM k_a := do
  sailThrow ((Fault (EXN_MF, 0x00000000#32)))

def check_pending_x87 (_ : Unit) : SailM Unit := do
  if (((BitVec.access (← readReg x87_sw) 7) == 1#1) : Bool)
  then
    (do
      if (((BitVec.access (← readReg CR0) 5) == 1#1) : Bool)
      then (raise_MF ())
      else (pure ())
      let freeze ← (( do (undefined_bool ()) ) : SailM Bool )
      if (freeze : Bool)
      then sailThrow ((X87Freeze ()))
      else (pure ()))
  else (pure ())

