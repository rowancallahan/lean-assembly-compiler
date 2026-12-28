/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: resolveAddressBits of SEL4/Kernel/CSpace.lean and of Bytes/Lookup.lean
-/
import Bytes.Lookup
import Proofs.Lookup

/-! The program on bytes (the text that nano compiles, read as Lean) gives the port's answer. -/

namespace BytesLookup
open SEL4 Refine

/-- The capability at position `p` of the input is this one. A pointer is the position of a slot, 16 mod 32; the object is
at the position plus `base`. -/
def cap_at (x : List UInt8) (base : Word) (p : UInt64) : Capability → Prop
  | .CNodeCap ptr r g gs => wd x p = 5 ∧ ptr = ⟨wd x (p + 8) + base⟩ ∧ r = (wd x (p + 16) &&& 255).toNat ∧
      gs = (wd x (p + 16) >>> 8).toNat ∧ g = wd x (p + 24) ∧ wd x (p + 8) % 32 = 16
  | _ => wd x p ≠ 5

/-- The CNodes of the input are those of the state, and nothing is where the input has ended. -/
structure cnodes_in (x : List UInt8) (base : Word) (s : KernelState) : Prop where
  inside : ∀ p, p % 32 = 16 → p ≤ len x - 32 → ∃ cte, loadCTE (p + base) s.ksPSpace = some cte ∧ cap_at x base p cte.cteCap
  outside : ∀ p, p % 32 = 16 → len x - 32 < p → loadCTE (p + base) s.ksPSpace = none

/-- The answer in words. A failed run is answer 9 or 10. -/
def answer (x : List UInt8) (base : Word) (o : List UInt8) :
    Except String (Except LookupFailure (PPtr .CTE × Nat) × KernelState) → List UInt8 → Prop
  | .ok (.ok (slot, left), _), r => r = res x 0 (slot.fromPPtr - base) left.toUInt64 0 o
  | .ok (.error .InvalidRoot, _), r => r = res x 1 0 0 0 o
  | .ok (.error (.DepthMismatch a b), _), r => r = res x 3 a.toUInt64 b.toUInt64 0 o
  | .ok (.error (.GuardMismatch a g b), _), r => r = res x 4 a.toUInt64 g b.toUInt64 o
  | .ok (.error (.MissingCapability _), _), _ => False
  | .error _, r => r = res x 9 0 0 0 o ∨ ∃ p, r = res x 10 p 0 0 o

theorem rsh_eq (a : UInt64) (k : UInt64) : rsh a k = shiftR a k.toNat := by
  unfold rsh shiftR
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat, Nat.toUInt64_eq, UInt64.ofNat_toNat]

theorem msk_eq (k : UInt64) : msk k = mask k.toNat := by
  unfold msk mask bit shiftL
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat, Nat.toUInt64_eq, UInt64.ofNat_toNat]
  split <;> rfl

theorem go_eq (x : List UInt8) (base : Word) (s : KernelState) (hx : cnodes_in x base s) (o : List UInt8) (n : Nat) (c : UInt64)
    (b : UInt64) (cap : Capability) (hc : cap_at x base c cap) (hn : b.toNat ≤ n) (hb : 0 < b.toNat) :
    answer x base o ((resolveAddressBits cap ⟨wd x 0⟩ b.toNat).run s) (go n x c b o) := by
  induction n generalizing c b cap with
  | zero => omega
  | succ n ih =>
  rw [go]
  cases cap with
  | CNodeCap ptr r g gs =>
    obtain ⟨h5, rfl, rfl, rfl, rfl, hp⟩ := hc
    simp only [h5, beq_self_eq_true, ite_true]
    generalize hr : wd x (c + 16) &&& 255 = r
    generalize hg : wd x (c + 16) >>> 8 = g
    have hr' : r.toNat < 256 := by
      rw [← hr, UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hg' : g.toNat < 2 ^ 56 := by
      rw [← hg, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have := (wd x (c + 16)).toNat_lt
      simp; omega
    have hk : (r + g).toNat = r.toNat + g.toNat := by rw [UInt64.toNat_add]; omega
    rw [resolveAddressBits_run]
    -- a CNode without bits
    by_cases h0 : r + g = 0
    · have : r.toNat + g.toNat = 0 := by rw [← hk, h0]; rfl
      rw [ite_eq_left this]; simp only [h0, beq_self_eq_true, ite_true]; exact .inl rfl
    have h0' : ¬ r.toNat + g.toNat = 0 := fun h => h0 (UInt64.toNat_inj.mp (by rw [hk, h]; rfl))
    rw [ite_eq_right h0']
    simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ite_false]
    -- the guard
    by_cases h1 : b < g
    · rw [ite_eq_left (fun h => by have := UInt64.lt_iff_toNat_lt.mp h1; omega)]
      simp only [h1, ite_true, answer, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    have h1' : g.toNat ≤ b.toNat := by have := mt UInt64.lt_iff_toNat_lt.mpr h1; omega
    have hbg : (b - g).toNat = b.toNat - g.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1')
    simp only [h1, ite_false, rsh_eq, msk_eq, hbg]
    by_cases h2 : shiftR (wd x 0) (b.toNat - g.toNat) &&& mask g.toNat = wd x (c + 24)
    case neg =>
      rw [ite_eq_left (fun h => h2 h.2)]
      simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ite_false, answer, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    rw [ite_eq_right (fun h => h ⟨h1', h2⟩)]
    simp only [h2, beq_self_eq_true, ite_true]
    -- enough bits
    by_cases h3 : b < r + g
    · have := UInt64.lt_iff_toNat_lt.mp h3
      rw [ite_eq_left (by omega)]
      simp only [h3, ite_true, answer, Nat.toUInt64_eq, UInt64.ofNat_toNat, ← hk]
    have h3' : r.toNat + g.toNat ≤ b.toNat := by have := mt UInt64.lt_iff_toNat_lt.mpr h3; omega
    have hbk : (b - (r + g)).toNat = b.toNat - (r.toNat + g.toNat) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hk]
    rw [ite_eq_right (by omega)]
    simp only [h3, ite_false, hbk]
    generalize hoff : shiftR (wd x 0) (b.toNat - (r.toNat + g.toNat)) &&& mask r.toNat = off
    -- the slot
    have hslot : (locateSlotCNode ⟨wd x (c + 8) + base⟩ off).fromPPtr = wd x (c + 8) + 32 * off + base := by
      show wd x (c + 8) + base + shiftL 1 cteSizeBits * off = _
      rw [show shiftL 1 cteSizeBits = 32 by decide]; ac_rfl
    have hmod : (wd x (c + 8) + 32 * off) % 32 = 16 := by
      rw [← UInt64.toNat_inj] at hp ⊢
      simp only [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_mul] at hp ⊢
      simp at hp ⊢; omega
    generalize hq : wd x (c + 8) + 32 * off = q at hslot hmod
    have hs : locateSlotCNode ⟨wd x (c + 8) + base⟩ off = ⟨q + base⟩ := by rw [← hslot]
    rw [hs]
    dsimp only
    by_cases h4 : b = r + g
    · rw [ite_eq_left (by rw [h4, hk]; omega)]
      simp only [h4, beq_self_eq_true, ite_true, answer, UInt64.add_sub_cancel]; rfl
    have h4' : ¬ b.toNat = r.toNat + g.toNat := fun h => h4 (UInt64.toNat_inj.mp (by rw [hk, h]))
    rw [ite_eq_right (by omega)]
    simp only [beq_eq_false_iff_ne.mpr h4, Bool.false_eq_true, ite_false]
    by_cases h5 : len x - 32 < q
    · rw [hx.outside q hmod h5]
      simp only [h5, ite_true]; exact .inr ⟨q, rfl⟩
    obtain ⟨cte, hl, hcap⟩ := hx.inside q hmod (UInt64.not_lt.mp h5)
    rw [hl]
    simp only [h5, ite_false]
    rw [← hbk]
    cases hcte : cte.cteCap with
    | CNodeCap p' r' g' gs' =>
      rw [hcte] at hcap
      have := ih q (b - (r + g)) _ hcap (by omega) (by omega)
      simp only [hcap.1, beq_self_eq_true, ite_true]
      exact this
    | _ =>
      rw [hcte] at hcap
      simp only [beq_eq_false_iff_ne.mpr hcap, Bool.false_eq_true, ite_false, answer, UInt64.add_sub_cancel, Nat.toUInt64_eq,
        UInt64.ofNat_toNat]
  | _ =>
    simp only [beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ite_false]
    rw [resolveAddressBits]
    · exact rfl
    · intros; contradiction

/-- `m`, the whole program: the root capability is at position 16, the number of bits is the second word. -/
theorem lookup_bytes_eq (x : List UInt8) (base : Word) (s : KernelState) (hx : cnodes_in x base s) (cap : Capability)
    (hc : cap_at x base 16 cap) (h1 : 0 < (wd x 8).toNat) (h2 : (wd x 8).toNat ≤ 64) :
    answer x base [] ((resolveAddressBits cap ⟨wd x 0⟩ (wd x 8).toNat).run s) (m x) :=
  go_eq x base s hx [] 64 16 (wd x 8) cap hc h2 h1

end BytesLookup
