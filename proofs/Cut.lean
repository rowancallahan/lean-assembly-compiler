-- SPDX-License-Identifier: GPL-2.0-only
import Onward
/-! # Power cuts
The first point does not need whole rounds: the machine may go off between any two records, and also while a block is being written, for `Obey` says of such a block nothing but that no other one changes. -/
namespace Sys
open Sandbox (Space Rights)
/-- some of the records of a round, from the first one on -/
def Part (s t : State) : Prop := ∃ (o o' : List UInt8), (m s.next = o ++ o') ∧ (o.length % 16 = 0) ∧ (Exec o s t)
theorem records_length (l : List Rec) : (l.flatMap enc).length = 16 * l.length := by
  induction l with | nil => rfl | cons r l ih => rw [List.flatMap_cons, List.length_append, enc_length, ih, List.length_cons]; omega
/-- a piece of whole records is the first records -/
theorem first_records {l : List Rec} {o o' : List UInt8} (h : l.flatMap enc = o ++ o') (q : o.length % 16 = 0) : o = (l.take (o.length / 16)).flatMap enc := by
  have e : l.flatMap enc = (l.take (o.length / 16)).flatMap enc ++ (l.drop (o.length / 16)).flatMap enc := by rw [← List.flatMap_append, List.take_append_drop]
  have n := congrArg List.length h; rw [records_length, List.length_append] at n
  exact (List.append_inj (h.symm.trans e) (by rw [records_length, List.length_take]; omega)).1
/-- one record: a block that is not the one of an order to write stays -/
theorem other_blocks {k a b c : Nat} {t u : State} (g : Obey k a b c t u) (e q : Nat) (h : k = 6 → (e ≠ a ∨ q ≠ b + 4294967296 * c)) : u.disk e q = t.disk e q := by
  rcases g with ⟨_, d, _⟩ | ⟨_, d, _⟩ | ⟨_, _, d, _⟩ | ⟨_, _, d, _⟩ | ⟨_, d, _⟩ | ⟨_, d, _⟩ | ⟨_, _, _, d⟩ | ⟨_, d⟩ | ⟨_, d, _⟩ | ⟨_, d, _⟩ | ⟨_, d, _⟩ | ⟨_, d, _⟩ | ⟨_, d, _⟩
  all_goals first | exact d e q (h ‹_›) | rw [d]
theorem records_disk {W : Prop} {x : List UInt8} {s : State} (e q : Nat) (hq : W → (e ≠ (g x 9).toNat % 4294967296 ∨ ¬ Sandbox.may (rights' x).write q)) (n : Nat) : ∀ (l : List Rec) (t : State), l.length = n → (∀ r ∈ l, (r.1.toNat < 256) ∧ (Fair W x r)) → Exec (l.flatMap enc) s t → t.disk e q = s.disk e q := by
  induction n with
  | zero =>
    intro l t hl _ b; have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this; exact after_nil (Q := fun t => t.disk e q = s.disk e q) rfl t b
  | succ n ih =>
    intro l u hl hr bo
    obtain ⟨l', r, rfl⟩ : ∃ l' r, l = l' ++ [r] := ⟨l.dropLast, l.getLast (by intro e; subst e; simp at hl), (List.dropLast_concat_getLast _).symm⟩
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at bo; obtain ⟨t, h1, ob⟩ := exec_snoc bo
    refine (other_blocks ob e q fun k6 => ?_).trans (ih l' t (by simpa using hl) (fun q hq => hr q (List.mem_append_left _ hq)) h1)
    obtain ⟨hk, f⟩ := hr r (by simp); obtain ⟨k, a, b, c⟩ := r; obtain ⟨e1, e2, e3, e4⟩ := field_enc k a b c; rw [e1] at k6; dsimp only at hk
    obtain ⟨w, p1, p2, p3, _, p5⟩ := f (UInt64.toNat_inj.1 (show k.toNat = 6 by omega)); dsimp only at p1 p2 p3; rw [e2, e3, e4, p1, p2, p3]
    refine (hq w).imp id fun nm e => nm ?_; have := (rg x 7).toNat_lt
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at e; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at e
    rw [show q = (rg x 7).toNat by omega]; exact p5
/-- in any part of a round only a block that the limits allow may change -/
theorem part_disk {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s t : State} (G : Good E Z L D d s) (h : Part s t) (e q : Nat) (hq : e ≠ d % 4294967296 ∨ ¬ Sandbox.may L.write q) : t.disk e q = s.disk e q := by
  obtain ⟨o, o', h1, h2, h3⟩ := h; obtain ⟨l, h4, hl⟩ := m_made s.next
  have p := first_records (h4.symm.trans h1) h2; rw [p] at h3
  refine records_disk e q (fun w => ?_) _ _ _ rfl (fun r hr => hl r (List.mem_of_mem_take hr)) h3
  rw [cell G 9 (by decide), show CEL + 8 * (9 : UInt64).toNat = CEL + 72 from rfl, G.inv.ours]
  refine hq.imp id fun n m => n ?_
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  have r := row_of G (by rw [cell G 14 (by decide)]; exact G.inv.who) (w.elim (fun w => Or.inl (by rw [← c4, w]; rfl)) (fun w => Or.inr (Or.inl (by rw [← c4, w]; rfl))))
  exact Sandbox.may_part _ _ _ r.2.2 m
/-- **`never`, also in the middle of a round** -/
theorem never_cut {s t u : State} (h : Rounds s t) (b : Start s) (p : Part t u) (e c : Nat) : (u.disk e c = s.disk e c) ∨ (Allowed (s.disk e 0) (s.disk e 1) c) := by
  have k := never h b e c
  cases always h b with
  | begins G => exact k.imp (fun k => (part_disk G p e c (Or.inr (no_may c))).trans k) id
  | first d G => exact k.imp (fun k => (part_disk G p e c (Or.inr (no_may c))).trans k) id
  | tables d i _ G => exact k.imp (fun k => (part_disk G p e c (Or.inr (no_may c))).trans k) id
  | gates d G => exact k.imp (fun k => (part_disk G p e c (Or.inr (no_may c))).trans k) id
  | search d G => exact k.imp (fun k => (part_disk G p e c (Or.inr (no_may c))).trans k) id
  | mark d G => exact k.imp (fun k => (part_disk G p e c (Or.inr (no_may c))).trans k) id
  | limits d G => exact k.imp (fun k => (part_disk G p e c (Or.inr (no_may c))).trans k) id
  | runs d L G o l w =>
    by_cases q : e = d % 4294967296 ∧ Sandbox.may L.write c
    · obtain ⟨q1, q2⟩ := q; subst q1; exact Or.inr ⟨o, by rw [← l]; exact q2, w c q2⟩
    · exact k.imp (fun k => (part_disk G p e c (by by_cases r : e = d % 4294967296; exact Or.inr fun h => q ⟨r, h⟩; exact Or.inl r)).trans k) id
/-- any number of starts, each with any number of rounds and a part of one more: then the power is gone, or somebody turns the machine off. Between two starts nobody else changes a disk -/
inductive Lives (D : Nat → Nat → List UInt8) : (Nat → Nat → List UInt8) → Prop where
  | none : Lives D D
  | more {s t u} : Lives D s.disk → Start s → Rounds s t → Part t u → Lives D u.disk
/-- **The limits hold over any number of starts and power cuts**: blocks 0 and 1 of a disk never change, so what it allows never changes either. -/
theorem limits_hold {D D' : Nat → Nat → List UInt8} (h : Lives D D') (e c : Nat) : (D' e c = D e c) ∨ (Allowed (D e 0) (D e 1) c) := by
  induction h generalizing c with
  | none => exact Or.inl rfl
  | @more s t u _ b r p ih =>
    have low : ∀ c, c < 2 → s.disk e c = D e c := fun c hc => (ih c).resolve_right fun ⟨o, _, w⟩ => by have := o.2.2; unfold behind at w; omega
    rcases never_cut r b p e c with q | q
    · rw [q]; exact ih c
    · rw [low 0 (by omega), low 1 (by omega)] at q; exact Or.inr q
end Sys
