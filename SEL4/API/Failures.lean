/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/API/Failures.lhs (without ArchFault)
-/
import SEL4.API.Types

namespace SEL4

inductive LookupFailure where
  | MissingCapability (missingCapBitsLeft : Nat)
  | DepthMismatch (depthMismatchBitsLeft : Nat) (depthMismatchBitsFound : Nat)
  | InvalidRoot
  | GuardMismatch (guardMismatchBitsLeft : Nat) (guardMismatchGuardFound : Word) (guardMismatchGuardSize : Nat)
deriving DecidableEq, Repr

inductive Fault where
  | UserException (userExceptionNumber : Word) (userExceptionErrorCode : Word)
  | CapFault (capFaultAddress : CPtr) (capFaultInReceivePhase : Bool) (capFaultFailure : LookupFailure)
  | UnknownSyscallException (unknownSyscallNumber : Word)
deriving DecidableEq, Repr

inductive SyscallError where
  | IllegalOperation
  | InvalidArgument (invalidArgumentNumber : Nat)
  | TruncatedMessage
  | DeleteFirst
  | RangeError (rangeErrorMin : Word) (rangeErrorMax : Word)
  | FailedLookup (failedLookupWasSource : Bool) (failedLookupDescription : LookupFailure)
  | InvalidCapability (invalidCapNumber : Nat)
  | RevokeFirst
  | NotEnoughMemory (memoryLeft : Word)
  | AlignmentError
deriving DecidableEq, Repr

def msgFromLookupFailure : LookupFailure → List Word
  | .InvalidRoot => [1]
  | .MissingCapability bl => [2, bl.toUInt64]
  | .DepthMismatch bl bf => [3, bl.toUInt64, bf.toUInt64]
  | .GuardMismatch bl g gs => [4, bl.toUInt64, g, gs.toUInt64]

def msgFromSyscallError : SyscallError → Word × List Word
  | .InvalidArgument n => (1, [n.toUInt64])
  | .InvalidCapability n => (2, [n.toUInt64])
  | .IllegalOperation => (3, [])
  | .RangeError minW maxW => (4, [minW, maxW])
  | .AlignmentError => (5, [])
  | .FailedLookup s lf => (6, s.toUInt64 :: msgFromLookupFailure lf)
  | .TruncatedMessage => (7, [])
  | .DeleteFirst => (8, [])
  | .RevokeFirst => (9, [])
  | .NotEnoughMemory n => (10, [n])

end SEL4
