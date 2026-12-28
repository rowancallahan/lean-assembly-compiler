/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/abstract/CSpace_A.thy (resolve_address_bits, lookup_slot_for_thread)
-/
import Abstract.Structures

namespace Abstract

def resolve_address_bits (c : cap) (cref : cap_ref) : s_monad (Except lookup_failure (cslot_ptr × cap_ref)) := do
  match c with
  | .CNodeCap oref radix_bits guard =>
    if _h : radix_bits + guard.length = 0 then fail else
    if ¬ guard <+: cref then return .error (.GuardMismatch cref.length guard) else
    if cref.length < radix_bits + guard.length then
      return .error (.DepthMismatch cref.length (radix_bits + guard.length)) else
    let offset := (cref.drop guard.length).take radix_bits
    let rest := cref.drop (radix_bits + guard.length)
    if _h' : rest = [] then return .ok ((oref, offset), []) else
    let next_cap ← get_cap (oref, offset)
    match next_cap with
    | .CNodeCap .. => resolve_address_bits next_cap rest
    | _ => return .ok ((oref, offset), rest)
  | _ => return .error .InvalidRoot
termination_by cref.length
decreasing_by
  have := List.length_pos_iff.mpr _h'
  simp only [rest, List.length_drop] at this ⊢
  omega

def lookup_slot_for_thread (thread : obj_ref) (cref : cap_ref) :
    s_monad (Except lookup_failure (cslot_ptr × cap_ref)) := do
  let tcb ← get_tcb thread
  resolve_address_bits tcb.tcb_ctable cref

end Abstract
