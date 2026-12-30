-- SPDX-License-Identifier: GPL-2.0-only
import Onward
/-! # Power cuts
The first point does not need whole rounds: the machine may go off between any two records, and also while a block is being written. What we assume then about the disk is `Dark`. -/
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
/-! ## What a power cut may damage
A disk whose physical sectors are larger than a block reads a whole sector, changes a block of it and writes it again. If the power is cut then, all its blocks may be damaged; and as long as nothing was flushed, this may be the sector of any earlier order. We assume that nothing else is damaged. -/
/-- blocks `q` and `c` lie in the same physical sector; `l`: the first block that begins one, `z`: how many blocks it has -/
def Near (l z q c : Nat) : Prop := ((l ≤ q) ∧ (l ≤ c) ∧ ((c - l) / z = (q - l) / z)) ∨ ((q < l) ∧ (c < l))
/-- in the round that begins in `s` there is an order to write block `q` of disk `e` -/
def Order (s : State) (e q : Nat) : Prop := ∃ (n : Nat), (16 * n < (m s.next).length) ∧ (field (m s.next) n 3 = 6) ∧ (field (m s.next) n 0 = e) ∧ (field (m s.next) n 1 + 4294967296 * field (m s.next) n 2 = q)
/-- in some round after `s` -/
def Sent (s : State) (e q : Nat) : Prop := ∃ (w : State), (Rounds s w) ∧ (Order w e q)
/-- **The power is cut** in the round that begins in `t`: some of its records are done; each block is as it was then, or it lies in the physical sector of a block for which there was an order (`F`). `M`: the memory at the start, with what the firmware said about the sectors -/
def Dark (M : Mem) (F : Nat → Nat → Prop) (t u : State) : Prop := ∃ (w : State), (Part t w) ∧ (∀ (e c : Nat), (u.disk e c = w.disk e c) ∨ (∃ (q : Nat), (F e q) ∧ (Near (lowOf M e) (perOf M e) q c)))
theorem dark_part {M : Mem} {F : Nat → Nat → Prop} {t u : State} (h : Part t u) : Dark M F t u := ⟨u, h, fun _ _ => Or.inl rfl⟩
theorem near_may {l z q c : Nat} {sp : List Space} (w : Whole l z sp) (h : Sandbox.may sp q) (n : Near l z q c) : Sandbox.may sp c := by
  refine whole_near w h fun k => ?_; rcases n with n | n
  · exact n.2
  · omega
/-- an order to write is one for our disk, and for a block that the limits allow -/
theorem order_may {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} (G : Good E Z L D d s) {e q : Nat} (h : Order s e q) : (e = d % 4294967296) ∧ (Sandbox.may L.write q) := by
  obtain ⟨n, h1, h2, h3, h4⟩ := h; obtain ⟨w, _, a, b, c⟩ := only_with_a_right s.next n h1 h2
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  have r := row_of G (by rw [cell G 14 (by decide)]; exact G.inv.who) (w.elim (fun w => Or.inl (by rw [← c4, w]; rfl)) (fun w => Or.inr (Or.inl (by rw [← c4, w]; rfl))))
  refine ⟨?_, by rw [← h4, a]; exact Sandbox.may_part _ _ _ r.2.2 b⟩
  rw [← h3, c, cell G 9 (by decide), show CEL + 8 * (9 : UInt64).toNat = CEL + 72 from rfl, G.inv.ours]
/-- all blocks of the physical sector of an order are blocks that the disk itself allows -/
theorem sent_allowed {s : State} (b : Start s) {e q c : Nat} (h : Sent s e q) (n : Near (lowOf s.mem e) (perOf s.mem e) q c) : Allowed (s.disk e 0) (s.disk e 1) c := by
  obtain ⟨w, r, o⟩ := h
  cases always r b with
  | begins G => exact absurd (order_may G o).2 (no_may q)
  | first d G => exact absurd (order_may G o).2 (no_may q)
  | tables d i _ G => exact absurd (order_may G o).2 (no_may q)
  | gates d G => exact absurd (order_may G o).2 (no_may q)
  | search d G => exact absurd (order_may G o).2 (no_may q)
  | mark d G => exact absurd (order_may G o).2 (no_may q)
  | limits d G => exact absurd (order_may G o).2 (no_may q)
  | runs d L G ow l w W q6 =>
    obtain ⟨e1, e2⟩ := order_may G o; have ed : e = d := by omega
    subst ed; rw [show e % 4294967296 = e by omega] at ow l w
    have k := near_may W e2 n; exact ⟨ow, by rw [← l]; exact k, w c k⟩
/-- `never`, also in the middle of a round -/
theorem never_part {s t u : State} (h : Rounds s t) (b : Start s) (p : Part t u) (e c : Nat) : (u.disk e c = s.disk e c) ∨ (Allowed (s.disk e 0) (s.disk e 1) c) := by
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
/-- **`never`, also when the power is cut**, and the physical sectors of the disk that were being written are damaged -/
theorem never_cut {s t u : State} (h : Rounds s t) (b : Start s) (p : Dark s.mem (Sent s) t u) (e c : Nat) : (u.disk e c = s.disk e c) ∨ (Allowed (s.disk e 0) (s.disk e 1) c) := by
  obtain ⟨w, p, k⟩ := p
  rcases k e c with k | ⟨q, k1, k2⟩
  · rw [k]; exact never_part h b p e c
  · exact Or.inr (sent_allowed b k1 k2)
/-- any number of starts, each with any number of rounds and a part of one more: then the power is gone, or somebody turns the machine off. Between two starts nobody else changes a disk -/
inductive Lives (D : Nat → Nat → List UInt8) : (Nat → Nat → List UInt8) → Prop where
  | none : Lives D D
  | more {s t u} : Lives D s.disk → Start s → Rounds s t → Dark s.mem (Sent s) t u → Lives D u.disk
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
