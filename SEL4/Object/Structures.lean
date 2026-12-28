/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Object/Structures.lhs
-/
import SEL4.API.Failures

namespace SEL4

/-- Left out: UntypedCap, ArchObjectCap, IRQControlCap, IRQHandlerCap, DomainCap, Zombie. -/
inductive Capability where
  | ThreadCap (capTCBPtr : PPtr .TCB)
  | NullCap
  | NotificationCap (capNtfnPtr : PPtr .Notification) (capNtfnBadge : Word) (capNtfnCanSend : Bool)
      (capNtfnCanReceive : Bool)
  | EndpointCap (capEPPtr : PPtr .Endpoint) (capEPBadge : Word) (capEPCanSend : Bool) (capEPCanReceive : Bool)
      (capEPCanGrant : Bool) (capEPCanGrantReply : Bool)
  | ReplyCap (capTCBPtr : PPtr .TCB) (capReplyMaster : Bool) (capReplyCanGrant : Bool)
  | CNodeCap (capCNodePtr : PPtr .CTE) (capCNodeBits : Nat) (capCNodeGuard : Word) (capCNodeGuardSize : Nat)
deriving DecidableEq, Repr

open Capability

def isNullCap (cap : Capability) : Bool := cap == NullCap
def isReplyCap : Capability → Bool
  | ReplyCap .. => true
  | _ => false
def isReplyMaster : Capability → Bool
  | ReplyCap _ m _ => m
  | _ => false

inductive Endpoint where
  | RecvEP (epQueue : List (PPtr .TCB))
  | IdleEP
  | SendEP (epQueue : List (PPtr .TCB))
deriving DecidableEq, Repr

def Endpoint.epQueue : Endpoint → List (PPtr .TCB)
  | .RecvEP q => q
  | .SendEP q => q
  | .IdleEP => []

inductive NTFN where
  | IdleNtfn
  | ActiveNtfn (ntfnMsgIdentifier : Word)
  | WaitingNtfn (ntfnQueue : List (PPtr .TCB))
deriving DecidableEq, Repr

structure Notification where
  ntfnObj : NTFN
  ntfnBoundTCB : Option (PPtr .TCB)
deriving DecidableEq, Repr

structure MDBNode where
  mdbNext : PPtr .CTE
  mdbPrev : PPtr .CTE
  mdbRevocable : Bool
  mdbFirstBadged : Bool
deriving DecidableEq, Repr

def nullMDBNode : MDBNode := ⟨nullPointer, nullPointer, false, false⟩

structure CTE where
  cteCap : Capability
  cteMDBNode : MDBNode
deriving DecidableEq, Repr

inductive ThreadState where
  | BlockedOnReceive (blockingObject : PPtr .Endpoint) (blockingIPCCanGrant : Bool)
  | BlockedOnReply
  | BlockedOnNotification (waitingOnNotification : PPtr .Notification)
  | Running
  | Inactive
  | IdleThreadState
  | BlockedOnSend (blockingObject : PPtr .Endpoint) (blockingIPCBadge : Word) (blockingIPCCanGrant : Bool)
      (blockingIPCCanGrantReply : Bool) (blockingIPCIsCall : Bool)
  | Restart
deriving DecidableEq, Repr

/-- Left out: tcbVTable, tcbIPCBufferFrame, tcbIPCBuffer (virtual memory), tcbFlags. `tcbContext` is
`atcbContextGet . tcbArch`. -/
structure TCB where
  tcbCTable : CTE
  tcbReply : CTE
  tcbCaller : CTE
  tcbDomain : Domain
  tcbState : ThreadState
  tcbMCP : Priority
  tcbPriority : Priority
  tcbQueued : Bool
  tcbFault : Option Fault
  tcbTimeSlice : Nat
  tcbFaultHandler : CPtr
  tcbBoundNotification : Option (PPtr .Notification)
  tcbSchedPrev : Option (PPtr .TCB)
  tcbSchedNext : Option (PPtr .TCB)
  tcbContext : UserContext
deriving Repr

def tcbCTableSlot : Word := 0
def tcbReplySlot : Word := 2
def tcbCallerSlot : Word := 3

inductive KernelObject where
  | KOEndpoint (e : Endpoint)
  | KONotification (n : Notification)
  | KOTCB (t : TCB)
  | KOCTE (c : CTE)
deriving Repr

def epSizeBits : Nat := 4
def ntfnSizeBits : Nat := 5
def cteSizeBits : Nat := 5
def tcbBlockSizeBits : Nat := 10

def objBitsKO : KernelObject → Nat
  | .KOEndpoint _ => epSizeBits
  | .KONotification _ => ntfnSizeBits
  | .KOCTE _ => cteSizeBits
  | .KOTCB _ => tcbBlockSizeBits

def maxPriority : Priority := (numPriorities - 1).toUInt8
def l2BitmapSize : Nat := (numPriorities + wordBits - 1) / wordBits

inductive SchedulerAction where
  | ResumeCurrentThread
  | ChooseNewThread
  | SwitchToThread (schActTarget : PPtr .TCB)
deriving DecidableEq, Repr

def isReceive : ThreadState → Bool
  | .BlockedOnReceive .. => true
  | _ => false
def isSend : ThreadState → Bool
  | .BlockedOnSend .. => true
  | _ => false
def isReply : ThreadState → Bool
  | .BlockedOnReply => true
  | _ => false

/-- A queue of threads: head and end; the links are in the TCBs. -/
structure TcbQueue where
  tcbQueueHead : Option (PPtr .TCB)
  tcbQueueEnd : Option (PPtr .TCB)
deriving DecidableEq, Repr

def emptyQueue : TcbQueue := ⟨none, none⟩

def defaultCTE : CTE := ⟨NullCap, nullMDBNode⟩

/-- `makeObject :: TCB` (Object/Instances.lhs). -/
def defaultTCB : TCB where
  tcbCTable := defaultCTE
  tcbReply := defaultCTE
  tcbCaller := defaultCTE
  tcbDomain := 0
  tcbState := .Inactive
  tcbMCP := 0
  tcbPriority := 0
  tcbQueued := false
  tcbFault := none
  tcbTimeSlice := timeSlice
  tcbFaultHandler := ⟨0⟩
  tcbBoundNotification := none
  tcbSchedPrev := none
  tcbSchedNext := none
  tcbContext := newContext

end SEL4
