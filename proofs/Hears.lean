-- SPDX-License-Identifier: GPL-2.0-only
import Keyed
/-! # The key that `sys` looks at is one that has come
`Hears P`: the records of a round are done, and what record 5 leaves in cell 2 is always a key of `P` (on the machine: one that the firmware has reported since the round began). `hears`: whenever `sys` stands in state 3, where it looks at a key, that key is one of `P`: every way into that state goes through record 5. With `keys_line` (Keyed.lean) the letters of the line are the keys that came. -/
set_option autoImplicit false
namespace Sys
open Keyed (keyOf long Ends)
inductive Hears (P K : Nat → Prop) (W : Prop) : List UInt8 → State → State → Prop where
  | nil (s : State) : Hears P K W [] s s
  | snoc {o c : List UInt8} {s t u : State} : Hears P K W o s t → c.length = 16 → Obey (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t u → (field c 0 3 = 5 → P (keyOf u)) → (field c 0 3 = 12 → K (keyOf u)) → (field c 0 3 = 12 → field c 0 0 ≠ 0 → W) → Hears P K W (o ++ c) s u
theorem Hears.exec {P K : Nat → Prop} {W : Prop} {o : List UInt8} {s t : State} (h : Hears P K W o s t) : Exec o s t := by
  induction h with
  | nil => exact .nil _
  | snoc _ l g _ _ _ ih => exact .snoc ih l g
theorem Hears.later {P P' K K' : Nat → Prop} {W W' : Prop} (le : ∀ (k : Nat), P k → P' k) (le2 : ∀ (k : Nat), K k → K' k) (le3 : W → W') {o : List UInt8} {s t : State} (h : Hears P K W o s t) : Hears P' K' W' o s t := by
  induction h with
  | nil => exact .nil _
  | snoc _ l g q q2 q3 ih => exact .snoc ih l g (fun e => le _ (q e)) (fun e => le2 _ (q2 e)) fun e n => le3 (q3 e n)
variable {P K : Nat → Prop} {W : Prop} {x o : List UInt8} {s t : State}
/-- the last record -/
theorem hears_rcd {k a b c : UInt64} (h : Hears P K W (rcd x k a b c o) s t) : ∃ (v : State), (Hears P K W o s v) ∧ (Obey (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v t) ∧ (k.toNat % 4294967296 = 5 → P (keyOf t)) ∧ (k.toNat % 4294967296 = 12 → K (keyOf t)) ∧ (k.toNat % 4294967296 = 12 → a.toNat % 4294967296 ≠ 0 → W) := by
  rw [rcd_eq] at h; generalize e : o ++ enc (k, a, b, c) = w at h; cases h with
  | nil => have := congrArg List.length e; rw [List.length_append, enc_length] at this; simp at this
  | snoc h1 h2 h3 h4 h5 h6 =>
    obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [enc_length, h2]); subst e1; subst e2
    obtain ⟨f1, f2, f3, f4⟩ := field_enc k a b c; rw [f1, f2, f3, f4] at h3; rw [f1] at h4 h5 h6; rw [f2] at h6; exact ⟨_, h1, h3, h4, h5, h6⟩
/-- what cell 2 holds when the next round begins is what it held before its last four records -/
theorem hears_nxt {f a n : UInt64} (hn : n.toNat ≤ 16777216) (h : Hears P K W (nxt x f a n o) s t) : ∃ (v : State), (Hears P K W o s v) ∧ (keyOf t = keyOf v) := by
  unfold nxt run cp ce pk at h
  obtain ⟨v1, h1, g1, _⟩ := hears_rcd h
  obtain ⟨v2, h2, g2, _⟩ := hears_rcd h1
  obtain ⟨v3, h3, g3, _⟩ := hears_rcd h2
  obtain ⟨v4, h4, g4, _⟩ := hears_rcd h3
  have c4 : ((cEL x).toNat + 32) % 4294967296 = CEL + 32 := by simp only [cEL]; decide
  have e : CEL = 0x1200000 := rfl
  simp [Obey] at g1 g2 g3 g4
  have m1 : t.mem = v1.mem := g1.2.1
  have same : ∀ {m m' : Mem}, (∀ (i : Nat), i < 8 → m' (CEL + 16 + i) = m (CEL + 16 + i)) → n8 m' (CEL + 16) = n8 m (CEL + 16) := fun w => n8_congr w
  have k4 : keyOf v3 = keyOf v4 := same fun i hi => g4.2.2.1 _ (by rw [c4]; omega)
  have k3 : keyOf v2 = keyOf v3 := same fun i hi => g3.2.2.1 _ (by omega)
  have k2 : keyOf v1 = keyOf v2 := same fun i hi => g2.2.2.1 _ (by omega)
  have k1 : keyOf t = keyOf v1 := by unfold keyOf; rw [m1]
  exact ⟨v4, h4, by rw [k1, k2, k3, k4]⟩
/-- record 5, and then the next round in state 3 -/
theorem hears_wait (h : Hears P K W (nxt x 3 0 0 (rcd x 5 0 0 0 o)) s t) : P (keyOf t) := by
  obtain ⟨v, h, e⟩ := hears_nxt (by decide) h; obtain ⟨_, _, _, p5, _⟩ := hears_rcd h
  rw [e]; exact p5 (by decide)
/-- record 12, and then the next round: the key has come, and if it was told to wait, it has waited -/
theorem hears_look {f a n b : UInt64} (hn : n.toNat ≤ 16777216) (h : Hears P K W (nxt x f a n (rcd x 12 b 0 0 o)) s t) : (K (keyOf t)) ∧ (b.toNat % 4294967296 ≠ 0 → W) := by
  obtain ⟨v, h, e⟩ := hears_nxt hn h; obtain ⟨_, _, _, _, p12, w⟩ := hears_rcd h
  rw [e]; exact ⟨p12 (by decide), w (by decide)⟩
/-- **in state 3 the key is one that has come** -/
theorem hears {b : State} (B : Start b) (r : Rounds b s) (h : Hears P K W (m s.next) s t) (p : phase t = 3) : P (keyOf t) := by
  obtain ⟨l1, l4, l2⟩ := long B r
  have x := h.exec
  have other : ∀ {f a n : UInt64} {o : List UInt8}, f ≠ 3 → n.toNat ≤ 16777216 → m s.next = nxt s.next f a n o → P (keyOf t) := fun h3 hn e => by
    rw [e] at x; exact absurd (UInt64.toNat_inj.1 ((Keyed.nxt_phase hn t x).symm.trans (p.trans (show 3 = (3 : UInt64).toNat from rfl)))) h3
  have pr : ∀ {o : List UInt8}, m s.next = prompt s.next o → P (keyOf t) := fun e => by rw [e] at h; unfold prompt at h; exact hears_wait h
  have ha : ∀ {o : List UInt8}, m s.next = halt s.next o → P (keyOf t) := fun e => by rw [e] at x; exact (halt_a (Q := fun _ => True) (R := fun _ => False) (fun _ _ => trivial) t x).elim
  have wa : ∀ {o : List UInt8}, m s.next = nxt s.next 3 0 0 (rcd s.next 5 0 0 0 o) → P (keyOf t) := fun e => by rw [e] at h; exact hears_wait h
  by_cases f : phase s = 3 ∧ keyOf s ≠ 13
  · have e := m_3 (l4.trans f.1)
    have k13 : ¬ (g s.next 2 == 13) = true := fun q => f.2 (l2.symm.trans (congrArg UInt64.toNat (beq_iff_eq.1 q)))
    unfold key at e; dsimp only at e; rw [if_neg k13] at e
    repeat' split at e
    all_goals exact wa e
  · rcases Keyed.m_ends l1 (by rw [l4, l2]; exact Decidable.or_iff_not_not_and_not.2 fun q => f ⟨Classical.not_not.1 q.1, q.2⟩) with ⟨o', e⟩ | ⟨f', a, n, o', h3, hn, _, e⟩ | ⟨o', e⟩
    · exact pr e
    · exact other h3 hn e
    · exact ha e
/-- **in the states 11 and 12, behind a look, the key is one that has come**, or 0 -/
theorem hears_12 {b : State} (B : Start b) (r : Rounds b s) (h : Hears P K W (m s.next) s t) (p : phase t = 11 ∨ phase t = 12) : K (keyOf t) := by
  obtain ⟨l1, l4, l2⟩ := long B r
  have x := h.exec
  have no : ∀ {f a n : UInt64} {o : List UInt8}, f.toNat ≠ 11 ∧ f.toNat ≠ 12 → n.toNat ≤ 16777216 → m s.next = nxt s.next f a n o → K (keyOf t) := fun h3 hn e => by
    rw [e] at x; have := Keyed.nxt_phase hn t x; omega
  have pr : ∀ {o : List UInt8}, m s.next = prompt s.next o → K (keyOf t) := fun e => by unfold prompt at e; exact no (by decide) (by decide) e
  have ha : ∀ {o : List UInt8}, m s.next = halt s.next o → K (keyOf t) := fun e => by rw [e] at x; exact (halt_a (Q := fun _ => True) (R := fun _ => False) (fun _ _ => trivial) t x).elim
  by_cases f : phase s = 3 ∧ keyOf s ≠ 13
  · have e := m_3 (l4.trans f.1)
    have k13 : ¬ (g s.next 2 == 13) = true := fun q => f.2 (l2.symm.trans (congrArg UInt64.toNat (beq_iff_eq.1 q)))
    unfold key at e; dsimp only at e; rw [if_neg k13] at e
    repeat' split at e
    all_goals exact no (by decide) (by decide) e
  · rcases Keyed.m_ends l1 (by rw [l4, l2]; exact Decidable.or_iff_not_not_and_not.2 fun q => f ⟨Classical.not_not.1 q.1, q.2⟩) with ⟨o', e⟩ | ⟨f', a, n, o', h3, hn, w, e⟩ | ⟨o', e⟩
    · exact pr e
    · by_cases f12 : f' = 11 ∨ f' = 12
      · obtain ⟨b', o2, rfl⟩ := w f12; rw [e] at h; exact (hears_look hn h).1
      · exact no ⟨fun q => f12 (.inl (UInt64.toNat_inj.1 q)), fun q => f12 (.inr (UInt64.toNat_inj.1 q))⟩ hn e
    · exact ha e
end Sys
