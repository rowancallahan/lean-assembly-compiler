/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Model/Failures.lhs, Model/Syscall.lhs
-/
import SEL4.Model.PSpace

namespace SEL4

abbrev KernelF (f : Type) := ExceptT f Kernel

def withoutFailure {f α : Type} (m : Kernel α) : KernelF f α := ExceptT.lift m
def throwF {f α : Type} (e : f) : KernelF f α := ExceptT.mk (pure (.error e))

def catchFailure {f α : Type} (m : KernelF f α) (h : f → Kernel α) : Kernel α := do
  match ← m.run with
  | .error e => h e
  | .ok a => pure a

def rethrowFailure {f g α : Type} (t : f → g) (m : KernelF f α) : KernelF g α := ExceptT.mk do
  match ← m.run with
  | .error e => pure (.error (t e))
  | .ok a => pure (.ok a)

def capFaultOnFailure {α : Type} (cptr : CPtr) (rp : Bool) (m : KernelF LookupFailure α) : KernelF Fault α :=
  rethrowFailure (.CapFault cptr rp) m

def lookupErrorOnFailure {α : Type} (isSource : Bool) (m : KernelF LookupFailure α) : KernelF SyscallError α :=
  rethrowFailure (.FailedLookup isSource) m

def rangeCheck (w : Nat) (minN : Nat) (maxN : Nat) : KernelF SyscallError Unit :=
  if minN ≤ w ∧ w ≤ maxN then pure () else throwF (.RangeError minN.toUInt64 maxN.toUInt64)

def syscall {α β γ : Type} (mFault : KernelF Fault α) (hFault : Fault → Kernel γ)
    (mError : α → KernelF SyscallError β) (hError : SyscallError → Kernel γ) (mFinalise : β → Kernel γ) :
    Kernel γ := do
  match ← mFault.run with
  | .error f => hFault f
  | .ok a =>
    match ← (mError a).run with
    | .error e => hError e
    | .ok b => mFinalise b

end SEL4
