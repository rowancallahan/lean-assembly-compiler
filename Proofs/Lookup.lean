/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: the statement follows rab_corres' and lookupSlotForThread_corres of proof/refine/CSpace1_R.thy
-/
import Abstract.CSpace
import SEL4.Kernel.CSpace
import Proofs.Monad

/-! The port's capability lookup refines the abstract one. That both terminate is checked where they are defined. -/

namespace Refine
open SEL4 Abstract

/-! Addresses as lists of bits -/

/-- The low `n` bits of `w`, highest first (Isabelle: `drop (word_bits - n) (to_bl w)`). -/
def crefOf (w : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => w.testBit n :: crefOf w n

/-- Isabelle: `of_bl`. -/
def ofBl : List Bool → Nat
  | [] => 0
  | b :: l => b.toNat * 2 ^ l.length + ofBl l

@[simp] theorem length_crefOf (w : Nat) (n : Nat) : (crefOf w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [crefOf, ih]

theorem crefOf_add (w : Nat) (a : Nat) (b : Nat) : crefOf w (a + b) = crefOf (w / 2 ^ b) a ++ crefOf w b := by
  induction a with
  | zero => simp [crefOf]
  | succ a ih => rw [Nat.succ_add, crefOf, ih, crefOf, Nat.testBit_div_two_pow, List.cons_append]

theorem ofBl_crefOf (w : Nat) (n : Nat) : ofBl (crefOf w n) = w % 2 ^ n := by
  induction n with
  | zero => simp [crefOf, ofBl, Nat.mod_one]
  | succ n ih =>
    rw [crefOf, ofBl, ih, length_crefOf, Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm, Nat.add_comm]

theorem ofBl_lt (l : List Bool) : ofBl l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBl]
  | cons b l ih => cases b <;> simp [ofBl, Nat.pow_succ] <;> omega

theorem ofBl_inj (l : List Bool) (l' : List Bool) (hl : l.length = l'.length) (h : ofBl l = ofBl l') : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons b l ih =>
    match l', hl with
    | b' :: l', hl' =>
      have hl : l.length = l'.length := by simpa using hl'
      have h1 := ofBl_lt l
      have h2 := ofBl_lt l'
      simp only [ofBl, hl] at h h1
      have : b = b' := by cases b <;> cases b' <;> simp at h ⊢ <;> omega
      subst this
      rw [ih l' hl (by omega)]

/-- The guard is a prefix of the address iff the port's shifted and masked word is the guard. -/
theorem prefix_iff (w : Nat) (n : Nat) (g : List Bool) (h : g.length ≤ n) :
    g <+: crefOf w n ↔ w / 2 ^ (n - g.length) % 2 ^ g.length = ofBl g := by
  have e : crefOf w n = crefOf (w / 2 ^ (n - g.length)) g.length ++ crefOf w (n - g.length) := by
    rw [← crefOf_add]; congr 1; omega
  rw [← ofBl_crefOf, e]
  constructor
  · rintro ⟨t, ht⟩
    exact (congrArg ofBl (List.append_inj ht (by simp)).1).symm
  · intro h
    rw [ofBl_inj _ _ (by simp) h]
    exact List.prefix_append _ _

theorem drop_crefOf (w : Nat) (n : Nat) (k : Nat) (h : k ≤ n) : (crefOf w n).drop k = crefOf w (n - k) := by
  have e : crefOf w n = crefOf (w / 2 ^ (n - k)) k ++ crefOf w (n - k) := by rw [← crefOf_add]; congr 1; omega
  rw [e, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]

theorem take_crefOf (w : Nat) (n : Nat) (k : Nat) (h : k ≤ n) : (crefOf w n).take k = crefOf (w / 2 ^ (n - k)) k := by
  have e : crefOf w n = crefOf (w / 2 ^ (n - k)) k ++ crefOf w (n - k) := by rw [← crefOf_add]; congr 1; omega
  rw [e, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

/-- The port's shift and mask, as numbers. -/
theorem toNat_shift_mask (w : Word) (k : Nat) (n : Nat) (hn : n ≤ 64) :
    (shiftR w k &&& mask n).toNat = w.toNat / 2 ^ k % 2 ^ n := by
  have hm : (mask n).toNat = 2 ^ n - 1 := by
    unfold mask bit shiftL
    split
    · rename_i h
      have : (2 : Nat) ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
      have h0 := Nat.two_pow_pos n
      rw [UInt64.toNat_sub_of_le]
      · simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt this]
      · simp [UInt64.le_iff_toNat_le, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt this]; omega
    · have : n = 64 := by omega
      subst this; decide
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  congr 1
  unfold shiftR
  split
  · rename_i h
    simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h]
  · have : w.toNat < 2 ^ k := Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.div_eq_of_lt this]

/-! The states -/

/-- `cte_map`, with `cteSizeBits` = 5. -/
def cte_map (p : cslot_ptr) : Word := p.1 + 32 * (ofBl p.2).toUInt64

/-- `cap_relation` -/
def cap_relation : cap → Capability → Prop
  | .NullCap, c => c = .NullCap
  | .EndpointCap ref b r, c => c = .EndpointCap ⟨ref⟩ b r.capAllowWrite r.capAllowRead r.capAllowGrant r.capAllowGrantReply
  | .NotificationCap ref b r, c => c = .NotificationCap ⟨ref⟩ b r.capAllowWrite r.capAllowRead
  | .ReplyCap ref m g, c => c = .ReplyCap ⟨ref⟩ m g
  | .CNodeCap ref n l, c => c = .CNodeCap ⟨ref⟩ n (ofBl l).toUInt64 l.length
  | .ThreadCap ref, c => c = .ThreadCap ⟨ref⟩

/-- `lookup_failure_map` -/
def lookup_failure_map : lookup_failure → LookupFailure
  | .InvalidRoot => .InvalidRoot
  | .MissingCapability n => .MissingCapability n
  | .DepthMismatch n m => .DepthMismatch n m
  | .GuardMismatch n g => .GuardMismatch n (ofBl g).toUInt64 g.length

/-- The part of `state_relation` that a lookup sees: each capability of the abstract state is at its address. -/
structure cspace_relation (a : state) (c : KernelState) : Prop where
  cte : ∀ (p : cslot_ptr) (x : cap) (a' : state), get_cap p a = some (x, a') →
    ∃ cte, loadCTE (cte_map p) c.ksPSpace = some cte ∧ cap_relation x cte.cteCap
  tcb : ∀ (t : obj_ref) (x : tcb) (a' : state), get_tcb t a = some (x, a') →
    ∃ cte, loadCTE t c.ksPSpace = some cte ∧ cap_relation x.tcb_ctable cte.cteCap

/-- `valid_cap`'s part for CNodes, for a capability and for all in the state. -/
def cap_ok : cap → Prop
  | .CNodeCap _ n l => n ≤ 64 ∧ l.length ≤ 64
  | _ => True
structure caps_ok (a : state) : Prop where
  cte : ∀ (p : cslot_ptr) (x : cap) (a' : state), get_cap p a = some (x, a') → cap_ok x
  tcb : ∀ (t : obj_ref) (x : tcb) (a' : state), get_tcb t a = some (x, a') → cap_ok x.tcb_ctable

/-- `lfr ⊕ (λ(cte, bits) (cte', bits'). cte' = cte_map cte ∧ length bits = bits')` -/
def result_relation : Except lookup_failure (cslot_ptr × cap_ref) → Except LookupFailure (PPtr .CTE × Nat)
  | .error e => .error (lookup_failure_map e)
  | .ok (p, rest) => .ok (⟨cte_map p⟩, rest.length)

/-! The refinement -/

/-- One run of the port's function on a CNode capability. -/
theorem resolveAddressBits_run (p : PPtr .CTE) (r : Nat) (g : Word) (gs : Nat) (w : CPtr) (n : Nat) (s : KernelState) :
    (resolveAddressBits (.CNodeCap p r g gs) w n).run s =
      if r + gs = 0 then .error "All CNodes must resolve bits" else
      if ¬ (gs ≤ n ∧ shiftR w.fromCPtr (n - gs) &&& mask gs = g) then .ok (.error (.GuardMismatch n g gs), s) else
      if r + gs > n then .ok (.error (.DepthMismatch n (r + gs)), s) else
      let slot := locateSlotCNode p (shiftR w.fromCPtr (n - (r + gs)) &&& mask r)
      if n - (r + gs) = 0 then .ok (.ok (slot, 0), s) else
      match loadCTE slot.fromPPtr s.ksPSpace with
      | none => .error "getObject: no such object"
      | some cte =>
        match cte.cteCap with
        | .CNodeCap .. => (resolveAddressBits cte.cteCap w (n - (r + gs))).run s
        | _ => .ok (.ok (slot, n - (r + gs)), s) := by
  rw [resolveAddressBits]
  by_cases h1 : r + gs = 0
  · simp only [h1, dite_true, ite_true]; rfl
  by_cases h2 : gs ≤ n ∧ shiftR w.fromCPtr (n - gs) &&& mask gs = g
  case neg => simp only [h1, h2, dite_false, ite_false, not_false_eq_true, ite_true]; rfl
  by_cases h3 : r + gs > n
  · simp only [h1, h2, h3, dite_false, not_true_eq_false, and_self, ite_false, ite_true]; rfl
  by_cases h4 : n - (r + gs) = 0
  · simp only [h1, h2, h3, h4, dite_false, dite_true, not_true_eq_false, and_self, ite_false, ite_true]; rfl
  simp only [h1, h2, h3, h4, dite_false, not_true_eq_false, and_self, ite_false]
  generalize locateSlotCNode p _ = slot
  rw [lift_bind_run, getSlotCap, bind_run, getCTE, getObject_run]
  rw [show loadObject .CTE slot.fromPPtr s.ksPSpace = loadCTE slot.fromPPtr s.ksPSpace from rfl]
  cases loadCTE slot.fromPPtr s.ksPSpace with
  | none => rfl
  | some cte => simp only [pure_run]; cases h : cte.cteCap <;> rfl

theorem abind_some {α β : Type} (m : s_monad α) (k : α → s_monad β) (a : state) (q : β × state)
    (h : (m >>= k) a = some q) : ∃ y a1, m a = some (y, a1) ∧ k y a1 = some q := by
  cases hm : m a with
  | none => simp [bind, StateT.bind, hm] at h
  | some z => exact ⟨z.1, z.2, rfl, by simpa [bind, StateT.bind, hm] using h⟩

theorem get_cap_state (p : cslot_ptr) (a : state) (y : cap) (a1 : state) (h : get_cap p a = some (y, a1)) : a1 = a := by
  unfold get_cap at h
  repeat' split at h
  all_goals simp at h
  obtain ⟨_, _, _, h⟩ := h
  exact h.symm

theorem resolve_address_bits_corres (a : state) (c : KernelState) (hr : cspace_relation a c) (hv : caps_ok a)
    (w : Word) (n : Nat) (x : cap) (x' : Capability) (hx : cap_relation x x') (hok : cap_ok x)
    (r : Except lookup_failure (cslot_ptr × cap_ref)) (a' : state)
    (h : resolve_address_bits x (crefOf w.toNat n) a = some (r, a')) :
    a' = a ∧ (resolveAddressBits x' ⟨w⟩ n).run c = .ok (result_relation r, c) := by
  induction n using Nat.strongRecOn generalizing x x' with
  | _ n ih =>
  cases x with
  | CNodeCap oref radix guard =>
    rw [resolve_address_bits] at h
    cases hx
    obtain ⟨hr64, hg64⟩ := hok
    rw [resolveAddressBits_run]
    rw [length_crefOf] at h
    -- guard
    have hguard : (guard <+: crefOf w.toNat n) ↔ guard.length ≤ n ∧
        shiftR w (n - guard.length) &&& mask guard.length = (ofBl guard).toUInt64 := by
      have hlt : ofBl guard < 2 ^ 64 := Nat.lt_of_lt_of_le (ofBl_lt _) (Nat.pow_le_pow_right (by decide) hg64)
      rw [← UInt64.toNat_inj, toNat_shift_mask _ _ _ hg64, UInt64.toNat_ofNat_of_lt' hlt]
      constructor
      · intro hp
        have := by simpa using hp.length_le
        exact ⟨this, (prefix_iff _ _ _ this).mp hp⟩
      · rintro ⟨hl, hp⟩
        exact (prefix_iff _ _ _ hl).mpr hp
    split at h
    · cases h
    rw [ite_eq_right (by assumption)]
    simp only [← hguard]
    split at h
    · rw [ite_eq_left (by assumption)]; cases h; exact ⟨rfl, rfl⟩
    rw [ite_eq_right (by assumption)]
    split at h
    · rw [ite_eq_left (by omega)]; cases h; exact ⟨rfl, rfl⟩
    rw [ite_eq_right (by omega)]
    -- the slot
    have hle : radix + guard.length ≤ n := by omega
    have hslot : cte_map (oref, ((crefOf w.toNat n).drop guard.length).take radix) =
        (locateSlotCNode ⟨oref⟩ (shiftR w (n - (radix + guard.length)) &&& mask radix)).fromPPtr := by
      rw [drop_crefOf _ _ _ (by omega), take_crefOf _ _ _ (by omega), cte_map, locateSlotCNode, locateSlotBasic]
      show _ = oref + shiftL 1 cteSizeBits * _
      rw [show shiftL 1 cteSizeBits = 32 by decide, ofBl_crefOf]
      congr 2
      rw [← UInt64.toNat_inj, toNat_shift_mask _ _ _ hr64, Nat.sub_sub, Nat.add_comm guard.length]
      exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) hr64))
    rw [drop_crefOf _ _ _ hle] at h
    dsimp only at h ⊢
    generalize locateSlotCNode ⟨oref⟩ _ = slot at hslot ⊢
    have hs : slot = ⟨cte_map (oref, ((crefOf w.toNat n).drop guard.length).take radix)⟩ := by rw [hslot]
    by_cases h0 : n - (radix + guard.length) = 0
    · rw [ite_eq_left h0]
      rw [dite_eq_left (by rw [h0]; rfl)] at h
      cases h
      exact ⟨rfl, by rw [hs]; rfl⟩
    rw [ite_eq_right h0]
    rw [dite_eq_right (by intro hc; exact h0 (by simpa using congrArg List.length hc))] at h
    obtain ⟨y, a1, hget, h⟩ := abind_some _ _ _ _ h
    cases get_cap_state _ _ _ _ hget
    obtain ⟨cte, hload, hrel⟩ := hr.cte _ _ _ hget
    rw [hs]
    simp only [hload]
    cases y with
    | CNodeCap ref' radix' guard' =>
      have hrel' := hrel
      rw [cap_relation] at hrel'
      have := ih (n - (radix + guard.length)) (by omega) _ _ hrel (hv.cte _ _ _ hget) h
      rw [hrel'] at this ⊢
      exact this
    | _ => cases h; rw [cap_relation] at hrel; rw [hrel]; exact ⟨rfl, by simp [result_relation]⟩
  | _ =>
    rw [resolve_address_bits] at h
    · cases h; cases hx
      rw [resolveAddressBits]
      · exact ⟨rfl, rfl⟩
      · intros; contradiction
    · intros; contradiction

theorem lookup_slot_for_thread_corres (a : state) (c : KernelState) (hr : cspace_relation a c) (hv : caps_ok a)
    (t : PPtr .TCB) (w : CPtr) (r : Except lookup_failure (cslot_ptr × cap_ref)) (a' : state)
    (h : lookup_slot_for_thread t.fromPPtr (crefOf w.fromCPtr.toNat wordBits) a = some (r, a')) :
    a' = a ∧ (lookupSlotForThread t w).run c = .ok ((result_relation r).map (·.1), c) := by
  obtain ⟨x, a1, hget, h'⟩ := abind_some _ _ _ _ h
  clear h
  have ha : a1 = a := by
    unfold get_tcb at hget
    split at hget <;> simp at hget
    exact hget.2.symm
  subst ha
  obtain ⟨cte, hload, hrel⟩ := hr.tcb _ _ _ hget
  obtain ⟨ha, hrun⟩ := resolve_address_bits_corres a1 c hr hv _ _ _ _ hrel (hv.tcb _ _ _ hget) _ _ h'
  refine ⟨ha, ?_⟩
  have hslot : getThreadCSpaceRoot t = ⟨t.fromPPtr⟩ := by
    simp [getThreadCSpaceRoot, locateSlotTCB, locateSlotBasic, tcbCTableSlot]
  rw [lookupSlotForThread, lift_bind_run, getSlotCap, bind_run, getCTE, getObject_run, hslot,
    show loadObject .CTE t.fromPPtr c.ksPSpace = _ from hload]
  simp only [pure_run]
  rw [bindF_run, show (resolveAddressBits cte.cteCap w wordBits).run c = _ from hrun]
  cases r <;> rfl

end Refine
