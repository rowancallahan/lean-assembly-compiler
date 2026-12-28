/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Model/StateData.lhs
-/
import SEL4.Object.Structures
import Std.Data.TreeMap

namespace SEL4

structure PSpace where
  psMap : Std.TreeMap Word KernelObject

/-- Left out: the ghost state (gsUserPages, gsCNodes, gsUntypedZeroRanges), the domain schedule, interrupts, work
units, the architecture's state. The three arrays are finite maps with a default, as Haskell's `funPartialArray`. -/
structure KernelState where
  ksPSpace : PSpace
  ksCurDomain : Domain
  ksReadyQueues : Std.TreeMap Nat TcbQueue
  ksReadyQueuesL1Bitmap : Std.TreeMap Nat Word
  ksReadyQueuesL2Bitmap : Std.TreeMap Nat Word
  ksCurThread : PPtr .TCB
  ksIdleThread : PPtr .TCB
  ksSchedulerAction : SchedulerAction

/-- Haskell: `StateT KernelState MachineMonad`. A failed assertion ends the kernel's run with its text. -/
abbrev Kernel := StateT KernelState (Except String)

def fail {α : Type} (e : String) : Kernel α := fun _ => .error e
/-- Haskell: `assert`, a keyword in Lean. -/
def kassert (p : Bool) (e : String) : Kernel Unit := if p then pure () else fail e
def gets {α : Type} (f : KernelState → α) : Kernel α := fun s => .ok (f s, s)

def getCurThread : Kernel (PPtr .TCB) := gets (·.ksCurThread)
def setCurThread (tptr : PPtr .TCB) : Kernel Unit := modify fun ks => { ks with ksCurThread := tptr }
def getIdleThread : Kernel (PPtr .TCB) := gets (·.ksIdleThread)
def curDomain : Kernel Domain := gets (·.ksCurDomain)

/-- Index of (domain, priority). -/
def qIndex (qdom : Domain) (prio : Priority) : Nat := qdom.toNat * numPriorities + prio.toNat

def getQueue (qdom : Domain) (prio : Priority) : Kernel TcbQueue :=
  gets fun ks => ks.ksReadyQueues.getD (qIndex qdom prio) emptyQueue
def setQueue (qdom : Domain) (prio : Priority) (q : TcbQueue) : Kernel Unit :=
  modify fun ks => { ks with ksReadyQueues := ks.ksReadyQueues.insert (qIndex qdom prio) q }

def getSchedulerAction : Kernel SchedulerAction := gets (·.ksSchedulerAction)
def setSchedulerAction (a : SchedulerAction) : Kernel Unit := modify fun ks => { ks with ksSchedulerAction := a }

end SEL4
