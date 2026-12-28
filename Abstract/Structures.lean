/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/abstract/{CapRights_A,Structures_A,ExceptionTypes_A,KHeap_A,CSpaceAcc_A}.thy (a small part)
-/
import SEL4.API.Failures
import SEL4.Object.Structures

/-! The abstract specification has addresses of capabilities as lists of bits, CNodes as functions, queues as lists. Its
nondeterministic monad is here a function to at most one result, enough for this part of it. -/

namespace Abstract
open SEL4 (Word Domain Priority UserContext)

abbrev obj_ref := Word
/-- An address in a capability space, first bit first. -/
abbrev cap_ref := List Bool
/-- A CNode, and an index in it. -/
abbrev cslot_ptr := obj_ref × cap_ref

/-- Left out: Untyped, IRQ, Domain, Zombie, Arch, as in the port. -/
inductive cap where
  | NullCap
  | EndpointCap (ref : obj_ref) (badge : Word) (rights : SEL4.CapRights)
  | NotificationCap (ref : obj_ref) (badge : Word) (rights : SEL4.CapRights)
  | ReplyCap (ref : obj_ref) (master : Bool) (grant : Bool)
  | CNodeCap (ref : obj_ref) (sz : Nat) (guard : List Bool)
  | ThreadCap (ref : obj_ref)

inductive lookup_failure where
  | InvalidRoot
  | MissingCapability (bitsLeft : Nat)
  | DepthMismatch (bitsLeft : Nat) (bitsFound : Nat)
  | GuardMismatch (bitsLeft : Nat) (guard : List Bool)

inductive thread_state where
  | Running | Inactive | Restart | IdleThreadState | BlockedOnReply
  | BlockedOnReceive (ep : obj_ref) (can_grant : Bool)
  | BlockedOnSend (ep : obj_ref) (badge : Word) (can_grant : Bool) (can_grant_reply : Bool) (is_call : Bool)
  | BlockedOnNotification (ntfn : obj_ref)
deriving DecidableEq

inductive endpoint where
  | IdleEP
  | SendEP (q : List obj_ref)
  | RecvEP (q : List obj_ref)

structure tcb where
  tcb_ctable : cap
  tcb_state : thread_state
  tcb_priority : Priority
  tcb_domain : Domain
  tcb_fault : Option SEL4.Fault
  tcb_context : UserContext

inductive kernel_object where
  | CNode (sz : Nat) (cs : cap_ref → Option cap)
  | TCB (t : tcb)
  | Endpoint (e : endpoint)

inductive scheduler_action where
  | resume_cur_thread
  | switch_thread (t : obj_ref)
  | choose_new_thread
deriving DecidableEq

structure state where
  kheap : obj_ref → Option kernel_object
  cur_domain : Domain
  cur_thread : obj_ref
  ready_queues : Domain → Priority → List obj_ref
  scheduler_action : scheduler_action

/-- `None` is `fail`. -/
abbrev s_monad := StateT state Option

def fail {α : Type} : s_monad α := fun _ => none
def gets {α : Type} (f : state → α) : s_monad α := fun s => some (f s, s)

def get_cap (p : cslot_ptr) : s_monad cap := fun s =>
  match s.kheap p.1 with
  | some (.CNode sz cs) => if p.2.length = sz then (cs p.2).map (·, s) else none
  | _ => none

def get_tcb (t : obj_ref) : s_monad tcb := fun s =>
  match s.kheap t with
  | some (.TCB tcb) => some (tcb, s)
  | _ => none

end Abstract
