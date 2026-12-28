/-
SPDX-License-Identifier: GPL-2.0-only
Not a port: the invariants of Proofs/, decided on the states of real runs.
-/
import Sim.Programs
import Proofs.EndpointInv

/-! The theorems assume `EndpointInv` and `queues_relation`. Here both are computed for each state of the simulator's runs,
so that the assumptions are known to hold where the kernel really is. A test, not a proof. -/

namespace Sim
open SEL4

def tcbs (s : KernelState) : List (Word × TCB) :=
  s.ksPSpace.psMap.toList.filterMap fun | (p, .KOTCB t) => some (p, t) | _ => none
def endpoints (s : KernelState) : List (Word × Endpoint) :=
  s.ksPSpace.psMap.toList.filterMap fun | (p, .KOEndpoint e) => some (p, e) | _ => none

/-- `EndpointInv` -/
def checkWaits (s : KernelState) : Bool :=
  (tcbs s).all (fun (t, x) => match waitsOn x.tcbState with
    | some (p, d) => (endpoints s).any fun (q, e) => q == p.fromPPtr && (e.queue d).contains ⟨t⟩
    | none => true)
  && (endpoints s).all fun (p, e) => (e == .IdleEP || e.epQueue ≠ []) && e.epQueue.Nodup &&
    [true, false].all fun d => (e.queue d).all fun t => (stateOf s t).bind waitsOn == some (⟨p⟩, d)

/-- Follows the links from `t`; none if a link back is wrong or the list does not end. -/
def follow (s : KernelState) (before : Option (PPtr .TCB)) : Nat → Option (PPtr .TCB) → Option (List (PPtr .TCB))
  | _, none => some []
  | 0, some _ => none
  | n + 1, some t => do
    let x ← lookupTCB t.fromPPtr s.ksPSpace
    guard (x.tcbSchedPrev = before)
    return t :: (← follow s (some t) n x.tcbSchedNext)

/-- `queues_relation` for the list that the links give, and the bitmaps. -/
def checkQueues (s : KernelState) : Bool :=
  (List.range numPriorities).all fun p =>
    let q := s.ksReadyQueues.getD (qIndex 0 p.toUInt8) emptyQueue
    match follow s none (tcbs s).length q.tcbQueueHead with
    | none => false
    | some l => q.tcbQueueEnd = l.getLast? && l.Nodup
      && (tcbs s).all (fun (t, x) => l.contains ⟨t⟩ == (x.tcbQueued && x.tcbDomain == 0 && x.tcbPriority.toNat == p))
      && (testBit (s.ksReadyQueuesL2Bitmap.getD (l2Index 0 (invertL1Index (p / 64))) 0) (p % 64) == !l.isEmpty)
      && (l.isEmpty || testBit (s.ksReadyQueuesL1Bitmap.getD 0 0) (p / 64))
  && (tcbs s).all fun (_, x) => x.tcbQueued || (x.tcbSchedPrev.isNone && x.tcbSchedNext.isNone)

def check (s : KernelState) : Bool := checkWaits s && checkQueues s

/-- Each state after a run of the kernel. -/
def checkUser (ps : List Prog) : Nat → Run → Nat → Except String Nat
  | 0, _, _ => throw "out of fuel"
  | n + 1, m, k => do
    if !check m.s then throw s!"state {k}: an invariant does not hold"
    if isIdle m.s then return k
    let m' := step ps m
    checkUser ps n m' (if m'.out.size > m.out.size && m'.out.back!.startsWith "K" then k + 1 else k)

def checkSpin : Nat → Run → Except String Unit
  | 0, _ => return
  | n + 1, m => if check m.s then checkSpin n (trap m 1 0) else throw "spin: an invariant does not hold"

/-- The checks must also be able to fail: one TCB says that it is not in a queue, or that it waits. -/
def broken (s : KernelState) (f : TCB → TCB) : KernelState :=
  match (threadSet f (tcbAt 2)).run s with
  | .ok ((), s) => s
  | .error e => panic! e

def checkAll : Except String String := do
  let k ← checkUser ipcPrograms 1000 (boot 0) 1
  checkSpin 100 (boot 1)
  let s := (boot 1).s
  if check (broken s ({ · with tcbQueued := false })) then throw "the check of the queues finds nothing"
  if check (broken s ({ · with tcbState := .BlockedOnReceive ⟨0x30000⟩ false })) then throw "the check of the endpoints finds nothing"
  return s!"invariants hold in {k} states of ipc and 100 of spin"

end Sim
