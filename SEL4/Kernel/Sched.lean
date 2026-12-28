/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Kernel/Thread.lhs (thread states, ready queues, scheduler)
-/
import SEL4.Object.TCB

namespace SEL4

def getThreadState (tptr : PPtr .TCB) : Kernel ThreadState := threadGet (·.tcbState) tptr

def isStoppedState : ThreadState → Bool
  | .Running | .Restart | .IdleThreadState => false
  | _ => true

def isRunnableState : ThreadState → Bool
  | .Running | .Restart => true
  | _ => false

def isRunnable (thread : PPtr .TCB) : Kernel Bool := do return isRunnableState (← getThreadState thread)

/-! Bitmaps: bit `prio / 64` of the domain's L1 word says that the L2 word for these 64 priorities is not 0. -/

def countLeadingZeros (w : Word) : Nat := ((List.range wordBits).reverse.takeWhile fun i => !testBit w i).length
def wordLog2 (w : Word) : Nat := wordBits - 1 - countLeadingZeros w
def invertL1Index (i : Nat) : Nat := l2BitmapSize - 1 - i
def prioToL1Index (prio : Priority) : Nat := prio.toNat / 2 ^ wordRadix
def l1IndexToPrio (i : Nat) : Priority := (i * 2 ^ wordRadix).toUInt8
def l2Index (tdom : Domain) (i : Nat) : Nat := tdom.toNat * l2BitmapSize + i

def getReadyQueuesL1Bitmap (tdom : Domain) : Kernel Word := gets fun ks => ks.ksReadyQueuesL1Bitmap.getD tdom.toNat 0
def modifyReadyQueuesL1Bitmap (tdom : Domain) (f : Word → Word) : Kernel Unit := do
  let l1 ← getReadyQueuesL1Bitmap tdom
  modify fun ks => { ks with ksReadyQueuesL1Bitmap := ks.ksReadyQueuesL1Bitmap.insert tdom.toNat (f l1) }

def getReadyQueuesL2Bitmap (tdom : Domain) (i : Nat) : Kernel Word :=
  gets fun ks => ks.ksReadyQueuesL2Bitmap.getD (l2Index tdom i) 0
def modifyReadyQueuesL2Bitmap (tdom : Domain) (i : Nat) (f : Word → Word) : Kernel Unit := do
  let l2 ← getReadyQueuesL2Bitmap tdom i
  modify fun ks => { ks with ksReadyQueuesL2Bitmap := ks.ksReadyQueuesL2Bitmap.insert (l2Index tdom i) (f l2) }

def addToBitmap (tdom : Domain) (prio : Priority) : Kernel Unit := do
  let l1index := prioToL1Index prio
  let l2bit := prio.toNat % 2 ^ wordRadix
  modifyReadyQueuesL1Bitmap tdom (· ||| bit l1index)
  modifyReadyQueuesL2Bitmap tdom (invertL1Index l1index) (· ||| bit l2bit)

def removeFromBitmap (tdom : Domain) (prio : Priority) : Kernel Unit := do
  let l1index := prioToL1Index prio
  let l1indexInverted := invertL1Index l1index
  let l2bit := prio.toNat % 2 ^ wordRadix
  modifyReadyQueuesL2Bitmap tdom l1indexInverted (· &&& ~~~ bit l2bit)
  let l2 ← getReadyQueuesL2Bitmap tdom l1indexInverted
  if l2 = 0 then modifyReadyQueuesL1Bitmap tdom (· &&& ~~~ bit l1index)

def getHighestPrio (d : Domain) : Kernel Priority := do
  let l1 ← getReadyQueuesL1Bitmap d
  let l1index := wordLog2 l1
  let l2 ← getReadyQueuesL2Bitmap d (invertL1Index l1index)
  return l1IndexToPrio l1index ||| (wordLog2 l2).toUInt8

def isHighestPrio (d : Domain) (p : Priority) : Kernel Bool := do
  let l1 ← getReadyQueuesL1Bitmap d
  if l1 = 0 then return true
  let hprio ← getHighestPrio d
  return p ≥ hprio

/-! Ready queues: doubly linked through tcbSchedPrev and tcbSchedNext. -/

def fromJust {α : Type} (o : Option α) (e : String) : Kernel α :=
  match o with
  | some a => pure a
  | none => fail e

def tcbQueueEmpty (queue : TcbQueue) : Bool := queue.tcbQueueHead == none

def tcbQueuePrepend (queue : TcbQueue) (tcbPtr : PPtr .TCB) : Kernel TcbQueue := do
  if tcbQueueEmpty queue then return ⟨some tcbPtr, some tcbPtr⟩
  let head ← fromJust queue.tcbQueueHead "tcbQueuePrepend"
  threadSet ({ · with tcbSchedNext := some head }) tcbPtr
  threadSet ({ · with tcbSchedPrev := some tcbPtr }) head
  return { queue with tcbQueueHead := some tcbPtr }

def tcbQueueAppend (queue : TcbQueue) (tcbPtr : PPtr .TCB) : Kernel TcbQueue := do
  if tcbQueueEmpty queue then return ⟨some tcbPtr, some tcbPtr⟩
  let last ← fromJust queue.tcbQueueEnd "tcbQueueAppend: a queue with a head has an end"
  threadSet ({ · with tcbSchedPrev := some last }) tcbPtr
  threadSet ({ · with tcbSchedNext := some tcbPtr }) last
  return { queue with tcbQueueEnd := some tcbPtr }

def tcbQueueRemove (queue : TcbQueue) (tcbPtr : PPtr .TCB) : Kernel TcbQueue := do
  let tcb : TCB ← getObject tcbPtr
  let beforePtrOpt := tcb.tcbSchedPrev
  let afterPtrOpt := tcb.tcbSchedNext
  if queue.tcbQueueHead = some tcbPtr ∧ queue.tcbQueueEnd = some tcbPtr then return emptyQueue
  if queue.tcbQueueHead = some tcbPtr then
    let after ← fromJust afterPtrOpt "the queue is not a singleton"
    threadSet ({ · with tcbSchedPrev := none }) after
    threadSet ({ · with tcbSchedNext := none }) tcbPtr
    return { queue with tcbQueueHead := afterPtrOpt }
  if queue.tcbQueueEnd = some tcbPtr then
    let before ← fromJust beforePtrOpt "the queue is not a singleton"
    threadSet ({ · with tcbSchedNext := none }) before
    threadSet ({ · with tcbSchedPrev := none }) tcbPtr
    return { queue with tcbQueueEnd := beforePtrOpt }
  let after ← fromJust afterPtrOpt "the queue is not a singleton"
  let before ← fromJust beforePtrOpt "the queue is not a singleton"
  threadSet ({ · with tcbSchedNext := afterPtrOpt }) before
  threadSet ({ · with tcbSchedPrev := beforePtrOpt }) after
  threadSet ({ · with tcbSchedPrev := none }) tcbPtr
  threadSet ({ · with tcbSchedNext := none }) tcbPtr
  return queue

/-- `tcbSchedEnqueue` and `tcbSchedAppend` differ only in the end of the queue. -/
def tcbSchedInsert (add : TcbQueue → PPtr .TCB → Kernel TcbQueue) (thread : PPtr .TCB) : Kernel Unit := do
  let runnable ← isRunnable thread
  kassert runnable "thread must be runnable"
  let queued ← threadGet (·.tcbQueued) thread
  if queued then return
  let tdom ← threadGet (·.tcbDomain) thread
  let prio ← threadGet (·.tcbPriority) thread
  let queue ← getQueue tdom prio
  if tcbQueueEmpty queue then addToBitmap tdom prio
  let queue' ← add queue thread
  setQueue tdom prio queue'
  threadSet ({ · with tcbQueued := true }) thread

def tcbSchedEnqueue (thread : PPtr .TCB) : Kernel Unit := tcbSchedInsert tcbQueuePrepend thread
def tcbSchedAppend (thread : PPtr .TCB) : Kernel Unit := tcbSchedInsert tcbQueueAppend thread

def tcbSchedDequeue (thread : PPtr .TCB) : Kernel Unit := do
  let queued ← threadGet (·.tcbQueued) thread
  if !queued then return
  let tdom ← threadGet (·.tcbDomain) thread
  let prio ← threadGet (·.tcbPriority) thread
  let queue ← getQueue tdom prio
  let queue' ← tcbQueueRemove queue thread
  setQueue tdom prio queue'
  threadSet ({ · with tcbQueued := false }) thread
  if tcbQueueEmpty queue' then removeFromBitmap tdom prio

/-! Changes of state, and which thread runs next. -/

def rescheduleRequired : Kernel Unit := do
  let action ← getSchedulerAction
  match action with
  | .SwitchToThread target => tcbSchedEnqueue target
  | _ => pure ()
  setSchedulerAction .ChooseNewThread

def setThreadState (st : ThreadState) (tptr : PPtr .TCB) : Kernel Unit := do
  threadSet ({ · with tcbState := st }) tptr
  let runnable ← isRunnable tptr
  let curThread ← getCurThread
  let action ← getSchedulerAction
  if !runnable && curThread == tptr && action == .ResumeCurrentThread then setSchedulerAction .ChooseNewThread

def possibleSwitchTo (target : PPtr .TCB) : Kernel Unit := do
  let curDom ← curDomain
  let targetDom ← threadGet (·.tcbDomain) target
  let action ← getSchedulerAction
  if targetDom ≠ curDom then tcbSchedEnqueue target
  else if action ≠ .ResumeCurrentThread then
    rescheduleRequired
    tcbSchedEnqueue target
  else setSchedulerAction (.SwitchToThread target)

/-- Without `Arch.switchToThread` (the thread's address space). -/
def switchToThread (thread : PPtr .TCB) : Kernel Unit := do
  let runnable ← isRunnable thread
  kassert runnable "thread must be runnable"
  tcbSchedDequeue thread
  setCurThread thread

def switchToIdleThread : Kernel Unit := do setCurThread (← getIdleThread)

def chooseThread : Kernel Unit := do
  let curdom ← curDomain
  let l1 ← getReadyQueuesL1Bitmap curdom
  if l1 = 0 then switchToIdleThread else
  let prio ← getHighestPrio curdom
  let queue ← getQueue curdom prio
  let thread ← fromJust queue.tcbQueueHead "chooseThread: the bitmap says that the queue is not empty"
  let runnable ← isRunnable thread
  kassert runnable "Scheduled a non-runnable thread"
  switchToThread thread

/-- Without domain time. -/
def scheduleChooseNewThread : Kernel Unit := do
  chooseThread
  setSchedulerAction .ResumeCurrentThread

def schedule : Kernel Unit := do
  let curThread ← getCurThread
  let action ← getSchedulerAction
  match action with
  | .ResumeCurrentThread => pure ()
  | .SwitchToThread candidate =>
    let wasRunnable ← isRunnable curThread
    if wasRunnable then tcbSchedEnqueue curThread
    let idleThread ← getIdleThread
    let targetPrio ← threadGet (·.tcbPriority) candidate
    let curPrio ← threadGet (·.tcbPriority) curThread
    let fastfail := if curThread ≠ idleThread then decide (targetPrio < curPrio) else true
    let curDom ← curDomain
    let highest ← isHighestPrio curDom targetPrio
    if fastfail && !highest then
      tcbSchedEnqueue candidate
      setSchedulerAction .ChooseNewThread
      scheduleChooseNewThread
    else if wasRunnable && curPrio == targetPrio then
      tcbSchedAppend candidate
      setSchedulerAction .ChooseNewThread
      scheduleChooseNewThread
    else
      switchToThread candidate
      setSchedulerAction .ResumeCurrentThread
  | .ChooseNewThread =>
    let curRunnable ← isRunnable curThread
    if curRunnable then tcbSchedEnqueue curThread
    scheduleChooseNewThread

def activateThread : Kernel Unit := do
  let thread ← getCurThread
  let state ← getThreadState thread
  match state with
  | .Running => pure ()
  | .Restart =>
    let pc ← asUser thread getRestartPC
    asUser thread (setNextPC pc)
    setThreadState .Running thread
  | .IdleThreadState => pure ()
  | _ => fail "Current thread is blocked"

/-- Without domain time. -/
def timerTick : Kernel Unit := do
  let thread ← getCurThread
  let state ← getThreadState thread
  match state with
  | .Running =>
    let ts ← threadGet (·.tcbTimeSlice) thread
    let ts' := ts - 1
    if ts' > 0 then threadSet ({ · with tcbTimeSlice := ts' }) thread
    else
      threadSet ({ · with tcbTimeSlice := timeSlice }) thread
      tcbSchedAppend thread
      rescheduleRequired
  | _ => pure ()

end SEL4
