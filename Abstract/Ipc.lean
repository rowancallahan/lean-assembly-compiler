/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/abstract/{KHeap_A,TcbAcc_A,Tcb_A,Ipc_A}.thy (send_ipc and what it uses)
-/
import Abstract.Structures
import SEL4.API.Types

/-! Left out, as `fail`: messages about faults, and the reply capability for a call that meets a waiting receiver.
No IPC buffers, as in the port. -/

namespace Abstract
open SEL4 (Word Domain Priority UserMonad MessageInfo Register getRegister setRegister)

/-! KHeap_A -/

def set_object (p : obj_ref) (ko : kernel_object) : s_monad Unit :=
  modify fun s => { s with kheap := fun q => if q = p then some ko else s.kheap q }

def thread_get {α : Type} (f : tcb → α) (t : obj_ref) : s_monad α := do return f (← get_tcb t)

def get_endpoint (p : obj_ref) : s_monad endpoint := fun s =>
  match s.kheap p with
  | some (.Endpoint e) => some (e, s)
  | _ => none

def set_endpoint (p : obj_ref) (e : endpoint) : s_monad Unit := do
  let _ ← get_endpoint p
  set_object p (.Endpoint e)

def set_scheduler_action (x : scheduler_action) : s_monad Unit := modify fun s => { s with scheduler_action := x }

def get_tcb_queue (d : Domain) (prio : Priority) : s_monad (List obj_ref) := gets fun s => s.ready_queues d prio
def set_tcb_queue (d : Domain) (prio : Priority) (q : List obj_ref) : s_monad Unit :=
  modify fun s => { s with ready_queues := fun d' p' => if d' = d ∧ p' = prio then q else s.ready_queues d' p' }

def tcb_sched_action (action : obj_ref → List obj_ref → List obj_ref) (thread : obj_ref) : s_monad Unit := do
  let d ← thread_get (·.tcb_domain) thread
  let prio ← thread_get (·.tcb_priority) thread
  let queue ← get_tcb_queue d prio
  set_tcb_queue d prio (action thread queue)

def tcb_sched_enqueue (thread : obj_ref) (queue : List obj_ref) : List obj_ref :=
  if thread ∉ queue then thread :: queue else queue

def reschedule_required : s_monad Unit := do
  let action ← gets (·.scheduler_action)
  match action with
  | .switch_thread t => tcb_sched_action tcb_sched_enqueue t
  | _ => pure ()   -- `return` would leave the whole function here
  set_scheduler_action .choose_new_thread

def possible_switch_to (target : obj_ref) : s_monad Unit := do
  let cur_dom ← gets (·.cur_domain)
  let target_dom ← thread_get (·.tcb_domain) target
  let action ← gets (·.scheduler_action)
  if target_dom ≠ cur_dom then tcb_sched_action tcb_sched_enqueue target
  else if action ≠ .resume_cur_thread then
    reschedule_required
    tcb_sched_action tcb_sched_enqueue target
  else set_scheduler_action (.switch_thread target)

def runnable : thread_state → Bool
  | .Running | .Restart => true
  | _ => false

def get_thread_state (t : obj_ref) : s_monad thread_state := thread_get (·.tcb_state) t

def set_thread_state_act (t : obj_ref) : s_monad Unit := do
  let ts ← get_thread_state t
  let cur ← gets (·.cur_thread)
  let sched_act ← gets (·.scheduler_action)
  if t = cur ∧ sched_act = .resume_cur_thread ∧ ¬ runnable ts then set_scheduler_action .choose_new_thread

def set_thread_state (ref : obj_ref) (ts : thread_state) : s_monad Unit := do
  let tcb ← get_tcb ref
  set_object ref (.TCB { tcb with tcb_state := ts })
  set_thread_state_act ref

/-! TcbAcc_A, Tcb_A -/

def as_user {α : Type} (t : obj_ref) (f : UserMonad α) : s_monad α := do
  let tcb ← get_tcb t
  let (a, uc') := f.run tcb.tcb_context
  set_object t (.TCB { tcb with tcb_context := uc' })
  return a

def set_message_info (thread : obj_ref) (info : MessageInfo) : s_monad Unit :=
  as_user thread (setRegister SEL4.msgInfoRegister (SEL4.wordFromMessageInfo info))

def get_message_info (thread : obj_ref) : s_monad MessageInfo := do
  let x ← as_user thread (getRegister SEL4.msgInfoRegister)
  return SEL4.messageInfoFromWord x

def copy_mrs (sender : obj_ref) (receiver : obj_ref) (n : Word) : s_monad Word := do
  let hardware_mrs := SEL4.msgRegisters.take n.toNat
  hardware_mrs.forM fun r => do
    let w ← as_user sender (getRegister r)
    as_user receiver (setRegister r w)
  return min n hardware_mrs.length.toUInt64

/-! Ipc_A -/

def do_normal_transfer (sender : obj_ref) (badge : Word) (receiver : obj_ref) : s_monad Unit := do
  let mi ← get_message_info sender
  let mrs_transferred ← copy_mrs sender receiver mi.msgLength
  set_message_info receiver { msgLength := mrs_transferred, msgExtraCaps := 0, msgCapsUnwrapped := 0, msgLabel := mi.msgLabel }
  as_user receiver (setRegister SEL4.badgeRegister badge)

def do_ipc_transfer (sender : obj_ref) (badge : Word) (receiver : obj_ref) : s_monad Unit := do
  let fault ← thread_get (·.tcb_fault) sender
  match fault with
  | none => do_normal_transfer sender badge receiver
  | some _ => fail

def send_ipc (block : Bool) (call : Bool) (badge : Word) (can_grant : Bool) (can_grant_reply : Bool)
    (thread : obj_ref) (epptr : obj_ref) : s_monad Unit := do
  let ep ← get_endpoint epptr
  match ep with
  | .IdleEP =>
    if block then
      set_thread_state thread (.BlockedOnSend epptr badge can_grant can_grant_reply call)
      set_endpoint epptr (.SendEP [thread])
  | .SendEP queue =>
    if block then
      set_thread_state thread (.BlockedOnSend epptr badge can_grant can_grant_reply call)
      set_endpoint epptr (.SendEP (queue ++ [thread]))
  | .RecvEP (dest :: queue) =>
    set_endpoint epptr (match queue with | [] => .IdleEP | _ => .RecvEP queue)
    let recv_state ← get_thread_state dest
    match recv_state with
    | .BlockedOnReceive _ _ =>
      do_ipc_transfer thread badge dest
      set_thread_state dest .Running
      possible_switch_to dest
      if call then fail
    | _ => fail
  | .RecvEP [] => fail

end Abstract
