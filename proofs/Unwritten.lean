-- SPDX-License-Identifier: GPL-2.0-only
import Kept
/-! # Commands and processes: each function of sandbox/sys.lean that runs after the start keeps the tables, the limits and the disks (`Good`). The start and the theorem over all rounds: Onward.lean -/
namespace Sys
open Sandbox (Space Rights)
/-- places and lengths: numbers -/
macro "num_" : tactic => `(tactic| (simp only [oUT, cEL, iNF, wRD, bLK, lIN, pRC, nEW, lIM, tAB, eND, aSK, mEM, Clear, ROW, PRC, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub, UInt64.reduceToNat, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at *; omega))
theorem still_who' {i : UInt64} {a n : Nat} (c : a + n ≤ 0x1200070 ∨ 0x1200078 ≤ a) : Still (who i) a n := fun m m' h p => by
  unfold who at *; rw [n8_same (m := m) fun j h1 h2 => h j (by unfold CEL at h1 h2; omega)]; exact p
macro "st_" : tactic => `(tactic| first | exact still_any _ _ | (apply still_who'; first | decide | num_))
def High (P : Mem → Prop) : Prop := ∀ m m' : Mem, (∀ i, (0x1200028 ≤ i) → m' i = m i) → P m → P m'
theorem high_any : High Any := fun _ _ _ _ => trivial
theorem high_who (i : UInt64) : High (who i) := fun m m' h p => by unfold who at *; rw [n8_same (m := m) fun j h1 h2 => h j (by unfold CEL at h1; omega)]; exact p
section
variable {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8} {P : Mem → Prop}
/-- a phase that sees only the cells -/
theorem plain {f a n : UInt64} (h : After o s (I E L D d P)) (q : High P) (hf : f.toNat < 4294967296) (hn : n.toNat ≤ 16777216) (hs : ∀ i, (shows f.toNat i).2 = 0) (he : starting f.toNat → Z) : After (nxt x f a n o) s (Good E Z L D d) :=
  nxt_a h q hf hn (fun i _ _ _ _ => Or.inl (hs i)) he
macro "plain_" h:term : tactic => `(tactic| exact plain $h (by first | exact high_any | exact high_who _) (by decide) (by first | decide | num_) (by intro i; rfl) (by first | assumption | (intro e; exact absurd e (by unfold starting; decide))))
theorem ce_a {i v : UInt64} (h : After o s (I E L D d P)) (c : Clear ((cEL x + 8 * i).toNat % 4294967296) 8) (q : Still P ((cEL x + 8 * i).toNat % 4294967296) 8) : After (ce x i v o) s (I E L D d P) := pk_a h c q
macro "ce_" h:term : term => `(ce_a $h (by num_) (by st_))
macro "pk_" h:term : term => `(pk_a $h (by num_) (by st_))
macro "cp_" h:term : term => `(cp_a $h (by num_) (by st_))
macro "zer_" h:term : term => `(zer_a $h (by num_) (by st_))
macro "run_" h:term : term => `(run_a (by decide) $h (by st_))
theorem say_a {k a c : UInt64} (h : After o s (I E L D d Any)) : After (say x k a c o) s (I E L D d Any) := r8_a (run_ (pk_ (pk_ h)))
theorem raw_a {a n c w : UInt64} (hn : n.toNat ≤ 4096) (h : After o s (I E L D d (who w))) : After (raw x a n c o) s (I E L D d (who w)) := r8_a (run_ (cp_ (pk_ h)))
theorem any {Q : Mem → Prop} (h : After o s (I E L D d Q)) : After o s (I E L D d Any) := weak h fun _ _ => trivial
theorem prompt_a (h : After o s (I E L D d P)) : After (prompt x o) s (Good E Z L D d) := by unfold prompt; plain_ (r5_a (ce_ (say_a (any (clean_a h)))) (by st_))
theorem bad_a {k : UInt64} (h : After o s (I E L D d P)) : After (bad x k o) s (Good E Z L D d) := by unfold bad; exact prompt_a (say_a (any h))
theorem leave_a (h : After o s (I E L D d P)) : After (leave x o) s (Good E Z L D d) := by unfold leave; plain_ (r14_a (any h) (by st_))
theorem quit_a {k : UInt64} (h : After o s (I E L D d P)) : After (quit x k o) s (Good E Z L D d) := by unfold quit; exact leave_a (say_a (any h))
theorem empty_a (h : After o s (I E L D d Any)) : After (empty x o) s (I E L D d Any) := empty_ind (P := fun o => After o s (I E L D d Any)) (fun _ _ _ h => r12_a h fun _ _ _ _ => trivial) h
theorem early_a (h : After o s (I E L D d P)) : After (early x o) s (I E L D d Any) := by
  unfold early; split
  · exact empty_a (any h)
  · exact empty_a (say_a (any h))
theorem settled_a (h : After o s (I E L D d P)) : After (settled x o) s (Good E Z L D d) := by
  unfold settled; split
  · exact prompt_a (empty_a (any h))
  · exact prompt_a (empty_a (say_a (any h)))
theorem key_a {w : UInt64} (h : After o s (I E L D d (who w))) : After (key x o) s (Good E Z L D d) := by
  unfold key; dsimp only; split
  · split
    · exact prompt_a (raw_a (by decide) (ce_ h))
    · split
      · exact halt_a h
      · rename_i q; have q' : (g x 12).toNat ≤ 200 := by rw [UInt64.lt_iff_toNat_lt] at q; simp only [UInt64.reduceToNat] at q; omega
        plain_ (run_ (cp_ (raw_a (by decide) (ce_ h))))
  split
  · plain_ (r5_a (ce_ (say_a (any h))) (by st_))
  split
  · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at q; have q' := q.2
    plain_ (r5_a (ce_ (raw_a (by decide) (pk_ h))) (by st_))
  · plain_ (r5_a h (by st_))
theorem ask_a {n : UInt64} (hn : n.toNat ≤ 1000516) (h : After o s (I E L D d P)) : After (ask x n o) s (Good E Z L D d) := by unfold ask; plain_ (run_ (cp_ (ce_ (any h))))
theorem ite_a {a b : List UInt8} {c : Prop} [Decidable c] {Q : State → Prop} (h : After a s Q) (k : After b s Q) : After (if c then a else b) s Q := by split <;> assumption
theorem name_a {p : UInt64} (h : After o s (I E L D d P)) : After (name x p o) s (Good E Z L D d) := by
  delta name; extract_lets e f t; refine ite_a (bad_a h) ?_
  refine nxt_a (P := Any) (ce_ (ce_ (ce_ (ce_ (pk_ (pk_ (any h))))))) high_any (by decide) (by decide) (fun i _ m _ _ => Or.inr ⟨?_, by num_, by num_⟩) (fun e => absurd e (by unfold starting; decide)); rfl
theorem rights_a (n : Nat) : ∀ (p r w : UInt64) (o : List UInt8), r.toNat ≤ 8 → w.toNat ≤ 8 → After o s (I E L D d Any) → After (rights n x p r w o) s (Good E Z L D d) := by
  induction n with
  | zero => intro p r w o _ _ h; unfold rights; exact bad_a h
  | succ n ih =>
    intro p r w o hr hw h; unfold rights; dsimp only; split
    · have key : ∀ (k t : UInt64), k.toNat ≤ 8 → ¬ (k = 8) → t = 0 ∨ t = 128 → ∀ {z b : UInt64}, After (pk x (nEW x + 16 + t + 16 * k + 8) z (pk x (nEW x + 16 + t + 16 * k) b o)) s (I E L D d Any) := by
        intro k t hk hk8 ht z b; have : k.toNat ≠ 8 := fun e => hk8 (UInt64.toNat_inj.1 e)
        rcases ht with e | e <;> subst e <;> exact pk_ (pk_ (any h))
      have up : ∀ (k : UInt64), k.toNat ≤ 8 → ¬ (k = 8) → (k + 1).toNat ≤ 8 := by
        intro k hk hk8; have : k.toNat ≠ 8 := fun e => hk8 (UInt64.toNat_inj.1 e); num_
      split
      · rename_i e; split
        · exact bad_a h
        · rename_i q; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at q; exact ih _ _ _ _ (up r hr q.2) hw (key r 0 hr q.2 (Or.inl rfl))
      · rename_i e; split
        · exact bad_a h
        · rename_i q; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at q; exact ih _ _ _ _ hr (up w hw q.2) (key w 128 hw q.2 (Or.inr rfl))
    · exact name_a (pk_ (pk_ (any h)))
theorem front_a (h : After o s (I E L D d Any)) : After (front x o) s (Good E Z L D d) := by unfold front; exact rights_a _ _ _ _ _ (by decide) (by decide) (ce_ h)
theorem again_a (h : After o s (I E L D d Any)) : After (again x o) s (Good E Z L D d) := by unfold again; exact ite_a (front_a h) (halt_a h)
theorem line_a (h : After o s (I E L D d P)) : After (line x o) s (Good E Z L D d) := by
  unfold line; split
  · exact halt_a h
  · rename_i q; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at q; have q' := q.2
    plain_ (r4_a (cp_ (cp_ (r4_a (ce_ (cp_ (zer_ (zer_ (any h))))) (by st_)))) (by st_))
theorem fat_a (h1 : (g x 1).toNat ≤ 16777216) (h : After o s (I E L D d P)) : After (fat x o) s (Good E Z L D d) := by
  unfold fat; dsimp only; split
  · exact bad_a h
  split
  · split
    · exact bad_a h
    · plain_ (r4_a (ce_ (any h)) (by st_))
  split
  · exact bad_a h
  split
  · exact bad_a h
  · exact plain (empty_a (any h)) high_any (by decide) h1 (by intro i; rfl) (fun e => absurd e (by unfold starting; decide))
theorem more_a (h : After o s (I E L D d P)) : After (more x o) s (Good E Z L D d) := by
  unfold more; dsimp only; split
  · exact bad_a h
  split
  · exact halt_a h
  · rename_i q; have q' : (g x 20).toNat ≤ 1000000 := by rw [UInt64.lt_iff_toNat_lt] at q; simp only [UInt64.reduceToNat] at q; omega
    exact ask_a (by num_) (cp_ (pk_ (any h)))
/-- the places of process `i` -/
theorem at_row {i : UInt64} (hi : i.toNat ≤ 3) : (pRC x i + 1024).toNat = ROW i.toNat := by num_
theorem go_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) {i : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I E L D d (who i))) : After (go x i o) s (Good E Z L D d) := by
  have h1 : After (rcd x 9 (pRC x i) (tAB x i) 0 o) s (I E L D d (who i)) := by
    refine after_rcd h fun t u ⟨v, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g
    have e1 : (pRC x i).toNat % 4294967296 = PRC i.toNat := by num_
    have e2 : (tAB x i).toNat % 4294967296 = TAB i.toNat := by unfold TAB; num_
    rw [e1, e2] at g3; have z := g3 i.toNat (by omega) rfl (hE _ v.more _ (by omega))
    have k : ∀ j, Kept j → u.mem j = t.mem j := fun j hj => z j (by unfold Kept Extra at hj; unfold PRC; omega) (by unfold Kept Extra at hj; unfold MEM; omega)
    exact ⟨inv_of v g1 k, by unfold who at *; rw [n8_same (m := t.mem) fun j h1 h2 => k j (by unfold Kept; unfold CEL at h1 h2; omega)]; exact p⟩
  unfold go; refine nxt_a h1 (high_who i) (by decide) (by decide) (fun j _ m p e => Or.inr ?_) (fun e => absurd e (by unfold starting; decide))
  have e' : j = i.toNat := e.symm.trans p
  refine ⟨?_, by num_, by num_⟩; subst e'; show (PRC i.toNat + 832, 472) = _; congr 1; num_
theorem reg_a {i r v w : UInt64} (hi : i.toNat ≤ 3) (hr : r.toNat ≤ 23) (h : After o s (I E L D d (who w))) : After (reg x i r v o) s (I E L D d (who w)) := pk_ h
theorem reg_a' {i r v : UInt64} (hi : i.toNat ≤ 3) (hr : r.toNat ≤ 23) (h : After o s (I E L D d Any)) : After (reg x i r v o) s (I E L D d Any) := pk_ h
theorem begin_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) {i n : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I E L D d Any)) : After (begin' x i n o) s (Good E Z L D d) := by
  unfold begin'; refine go_a hE hi (who_a (P := Any) hi ?_)
  refine reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) ?_)))))))
  have h1 : After (cp x (pRC x i + 1024) (mEM x i + 0x1FF100) 272 (cp x (eND x) (mEM x i + 0x1FF000) 64 o)) s (I E L D d Any) := cp_ (cp_ h)
  have h2 : After (zer x (pRC x i) 1024 (cp x (pRC x i + 1024) (mEM x i + 0x1FF100) 272 (cp x (eND x) (mEM x i + 0x1FF000) 64 o))) s (I E L D d Any) := zer_ h1
  exact pk_ h2
theorem file_a (n : Nat) : ∀ (p q j a e : UInt64) (o : List UInt8), 0x2000000 ≤ a.toNat → e.toNat ≤ 0x2100000 → After o s (I E L D d Any) → After (file n x p q j a e o) s (I E L D d Any) := by
  induction n with
  | zero => intro p q j a e o _ _ h; unfold file; exact h
  | succ n ih =>
    intro p q j a e o ha he h; unfold file; split
    · rename_i c; have c' := UInt64.lt_iff_toNat_lt.1 c; split
      · exact ih _ _ _ _ _ _ ha he h
      · refine ih _ _ _ _ _ _ (by num_) he (cp_a (r4_a h (by st_)) ?_ (still_any _ _))
        have : (if e - a < 512 then e - a else (512 : UInt64)).toNat ≤ 512 := by
          split
          · rename_i q; have := UInt64.lt_iff_toNat_lt.1 q; simp only [UInt64.reduceToNat] at this; omega
          · decide
        unfold Clear; omega
    · exact h
theorem program_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (h : After o s (I E L D d P)) : After (program x o) s (Good E Z L D d) := by
  unfold program; split
  · exact halt_a h
  · rename_i q; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at q; obtain ⟨q1, q2⟩ := q
    exact begin_a hE (by decide) (ce_ (ce_ (cp_ (file_a _ _ _ _ _ _ _ (by num_) (by num_) (zer_ (early_a h))))))
theorem answer_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) {r : UInt64} (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : After (answer x r o) s (Good E Z L D d) := by unfold answer; exact go_a hE h14 (reg_a h14 (by decide) h)
theorem told_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : After (told x o) s (Good E Z L D d) := by unfold told; exact go_a hE h14 (cp_ h)
theorem over_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) {r : UInt64} (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : After (over x r o) s (Good E Z L D d) := by
  unfold over; dsimp only; split
  · split
    · exact leave_a h
    · exact leave_a (say_a (any h))
  · rename_i q; have q' : (g x 14).toNat ≠ 0 := fun e => q (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 e)
    have hi : (g x 14 - 1).toNat ≤ 3 := by num_
    exact go_a hE hi (who_a hi (reg_a' hi (by decide) (reg_a' hi (by decide) (any h))))
/-- where `spot` says yes, it is in the memory of process `i` -/
theorem spot_in {i a n w : UInt64} (hi : i.toNat ≤ 3) (h : spot x i a n w ≠ 0) : (0x2000000 ≤ (spot x i a n w).toNat) ∧ ((spot x i a n w).toNat + n.toNat ≤ 0x12000000) := by
  have l : ∀ (p z : UInt64), (lies x a n p z == 1) = true → (p.toNat ≤ a.toNat) ∧ (a.toNat + n.toNat ≤ p.toNat + z.toNat) := by
    intro p z e; unfold lies at e; split at e
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; obtain ⟨⟨c1, c2⟩, c3⟩ := c
      have d1 := UInt64.le_iff_toNat_le.1 c1; have d2 := UInt64.le_iff_toNat_le.1 c2; have d3 := UInt64.le_iff_toNat_le.1 c3
      rw [UInt64.toNat_sub_of_le _ _ c2] at d3; rw [UInt64.toNat_sub_of_le _ _ c1] at d2 d3; omega
    · simp at e
  unfold spot at h ⊢; split
  · rename_i c; have := l _ _ c; num_
  split
  · rename_i c; have := l _ _ c; num_
  split
  · rename_i c1 c2 c; rw [if_neg c1, if_neg c2, if_pos c] at h; exact absurd rfl h
  split
  · rename_i c; have := l _ _ c; num_
  split
  · rename_i c; have := l _ _ c; num_
  · rename_i c1 c2 c3 c4 c5; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5] at h; exact absurd rfl h
theorem store_a {b : UInt64} (hd : (g x 9).toNat = d) (hb : Sandbox.may L.write b.toNat) (h : After o s (I E L D d P)) (q : Still P (CEL + 24) 8) : After (store x b o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g
  have k := inv_of (u := { u with disk := t.disk }) i rfl fun j hj => g1 j (by unfold Kept Extra at hj; unfold CEL; omega)
  refine ⟨⟨k.limit, k.rows, k.who, k.long, k.ours, k.more, k.last, fun e c he => ?_⟩, q _ _ g1 p⟩
  rw [g3 e c ?_]; exact i.disk e c he
  rcases he with q | q
  · left; rw [hd]; exact q
  · right; intro e; apply q; rw [e]; have : b.toNat % 4294967296 + 4294967296 * ((b >>> 32).toNat % 4294967296) = b.toNat := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := b.toNat_lt; omega
    simp only [UInt64.toNat_shiftRight] at this ⊢; first | (rw [this]; exact hb) | (simp only [UInt64.reduceToNat, Nat.reduceMod] at this ⊢; rw [this]; exact hb)
theorem fetch_a {b : UInt64} (h : After o s (I E L D d P)) (q : Still P BLK 512) (q' : Still P (CEL + 24) 8) : After (fetch x b o) s (I E L D d P) := r15_a h q q'
theorem take_w {i : UInt64} (h : After o s (I E L D d (who i))) : After (take x o) s (I E L D d (who i)) := by
  unfold take; dsimp only; have := slot (g x 29); split
  · exact h
  · exact ce_ (ce_ h)
theorem gives_w {i k : UInt64} (h : After o s (I E L D d (who i))) (h14 : (g x 14).toNat ≤ 3) : After (reg x (g x 14) 2 k (reg x (g x 14) 0 1 (ce x 15 0 o))) s (I E L D d (who i)) := by
  unfold reg; exact pk_ (pk_ (ce_ h))
theorem out_w {i : UInt64} (h : After o s (I E L D d (who i))) : After (ce x (32 + g x 31 % 8) 0 (ce x 31 (g x 31 + 1) (take x o))) s (I E L D d (who i)) := by
  have := slot (g x 31); have t := take_w (x := x) h; exact ce_ (ce_ t)
theorem waits_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : After (waits x o) s (Good E Z L D d) := by
  unfold waits; dsimp only; split
  · exact answer_a hE h14 h
  split
  · exact answer_a hE h14 h
  split
  · exact go_a hE h14 (gives_w (out_w h) h14)
  split
  · exact go_a hE h14 (gives_w h h14)
  split
  · exact answer_a hE h14 (ce_ h)
  · refine nxt_a (P := who (g x 14)) (r12_a (ce_ h) (by st_)) (high_who _) (by decide) (by decide) (fun j _ m p e => Or.inr ?_) (fun e => absurd e (by unfold starting; decide))
    have e' : j = (g x 14).toNat := e.symm.trans p
    refine ⟨?_, by num_, by num_⟩; subst e'; show (PRC (g x 14).toNat + 832, 472) = _; congr 1; num_
theorem asks_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (h14 : (g x 14).toNat ≤ 3) (hd : (g x 9).toNat = d) (hr : (rights' x).within L) (h : After o s (I E L D d (who (g x 14)))) : After (asks x o) s (Good E Z L D d) := by
  unfold asks; dsimp only; split
  · exact over_a hE h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, bne_iff_ne] at c; have p := spot_in h14 c.1; simp only [UInt64.reduceToNat] at p
      exact told_a hE h14 (cp_a (fetch_a h (by st_) (by st_)) (by unfold Clear; simp only [UInt64.reduceToNat, Nat.reduceMod]; omega) (still_who' (by omega)))
    · exact answer_a hE h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
      exact told_a hE h14 (store_a hd (Sandbox.may_part _ _ _ hr.2 (may_of 9 _ _ _ _ c.2)) (cp_ h) (by st_))
    · exact answer_a hE h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact answer_a hE h14 (raw_a (by simpa using UInt64.le_iff_toNat_le.1 c.2) h)
    · exact answer_a hE h14 h
  split
  · split
    · refine nxt_a (P := who (g x 14)) (cp_ h) (high_who _) (by decide) (by decide) (fun j _ m p e => Or.inr ?_) (fun e => absurd e (by unfold starting; decide))
      have e' : j = (g x 14).toNat := e.symm.trans p
      refine ⟨?_, by num_, by num_⟩; subst e'; show (PRC (g x 14).toNat + 832, 784) = _; congr 1; num_
    · exact answer_a hE h14 h
  split
  · split
    · exact answer_a hE h14 h
    · exact told_a hE h14 (r14_a h (by st_))
  · exact answer_a hE h14 h
theorem left_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (h14 : (g x 14).toNat ≤ 3) (hd : (g x 9).toNat = d) (hr : (rights' x).within L) (h : After o s (I E L D d (who (g x 14)))) : After (left x o) s (Good E Z L D d) := by
  have q : After (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) s (I E L D d (who (g x 14))) := by
    split
    · exact ce_ (ce_ h)
    · exact h
  unfold left; dsimp only; split
  · exact halt_a h
  split
  · exact go_a hE h14 h
  split
  · unfold say; exact over_a hE h14 (r8_a (run_ (pk_ (pk_ h))))
  split
  · apply quit_a (P := who (g x 14)); split
    · exact q
    · exact r10_a q
  split
  · plain_ (r12_a (r10_a q) (by st_))
  split
  · refine nxt_a (P := who (g x 14)) (r12_a (ce_ (ce_ q)) (by st_)) (high_who _) (by decide) (by decide) (fun j _ m p e => Or.inr ?_) (fun e => absurd e (by unfold starting; decide))
    have e' : j = (g x 14).toNat := e.symm.trans p
    refine ⟨?_, by num_, by num_⟩; subst e'; show (PRC (g x 14).toNat + 832, 472) = _; congr 1; num_
  · exact asks_a hE h14 hd hr q
theorem resume_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : After (resume x o) s (Good E Z L D d) := by
  unfold resume; split
  · exact quit_a h
  · exact go_a hE h14 (take_w h)
/-! ## Where a table comes in -/
theorem table_look (x : List UInt8) (p q r t : UInt64) (hq : q.toNat = p.toNat + 8) (hr : r.toNat = p.toNat + 16) (ht : t.toNat = p.toNat + 144) (hp : p.toNat ≤ 4096) (h1 : (l8 x p).toNat ≤ 8) (h2 : (l8 x q).toNat ≤ 8) :
    ((⟨spaces (l8 x p).toNat x r, spaces (l8 x q).toNat x t, false, false, false⟩ : Rights) = table (look x) p.toNat) ∧ (Few (look x) p.toNat) := by
  have e1 := l8_look x p (by omega); have e2 := l8_look x q (by omega); rw [hq] at e2
  refine ⟨?_, by unfold Few; omega⟩; unfold table; rw [spaces_look _ x r (by omega), spaces_look _ x t (by omega), e1, e2, hr, ht]
theorem from_input {m : Mem} {x : List UInt8} {a b : Nat} (h : ∀ j, j < 272 → m (a + j) = look x (b + j)) (f : Few (look x) b) : (table m a = table (look x) b) ∧ (Few m a) := by
  obtain ⟨e, g⟩ := table_congr (m := look x) (m' := m) (a := b) (a' := a) (fun i hi => (h i hi).symm) f; exact ⟨e.symm, g⟩
theorem within_trans {a b c : Rights} (h : a.within b) (k : b.within c) : a.within c := ⟨Sandbox.part_trans _ _ _ h.1 k.1, Sandbox.part_trans _ _ _ h.2 k.2⟩
theorem child_a (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (h14 : (g x 14).toNat ≤ 3) (hn : ((l8 x 704).toNat ≤ 8) ∧ ((l8 x 712).toNat ≤ 8)) (hr : (rights' x).within L)
    (h : After o s (I E L D d (fun m => (who (g x 14) m) ∧ (∀ j, j < 272 → m (PRC (g x 14).toNat + 1336 + j) = look x (1016 + j))))) : After (child x o) s (Good E Z L D d) := by
  delta child; extract_lets i c n p q; split
  · rename_i e; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at e; obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, _⟩ := e
    have hi : i.toNat < 3 := UInt64.lt_iff_toNat_lt.1 e0; have n3 := UInt64.le_iff_toNat_le.1 e3; have n4 := UInt64.le_iff_toNat_le.1 e4; have n5 := UInt64.le_iff_toNat_le.1 e5; have n6 := UInt64.le_iff_toNat_le.1 e6
    simp only [UInt64.reduceToNat] at n3 n4 n5 n6
    have w1 := (part_iff 9 x 720 (l8 x 704) 1032 (l8 x 1016) (by omega) (by omega)).1 e7; have w2 := (part_iff 9 x 848 (l8 x 712) 1160 (l8 x 1024) (by omega) (by omega)).1 e8
    obtain ⟨t1, t2⟩ := table_look x 1016 1024 1032 1160 rfl rfl rfl (by decide) n5 n6
    have hw : (table (look x) 1016).within L := by have : (⟨spaces (l8 x 1016).toNat x 1032, spaces (l8 x 1024).toNat x 1160, false, false, false⟩ : Rights).within L := within_trans (b := rights' x) ⟨w1, w2⟩ hr; rw [t1] at this; exact this
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have z : ∀ a n : Nat, 0x2000000 ≤ a → Still (fun m => (who (g x 14) m) ∧ (∀ j, j < 272 → m (PRC (g x 14).toNat + 1336 + j) = look x (1016 + j))) a n := by
      intro a n ha m m' hm ⟨p1, p2⟩; refine ⟨still_who' (Or.inr (by omega)) m m' hm p1, fun j hj => ?_⟩; rw [hm _ (Or.inl (by unfold PRC; omega))]; exact p2 j hj
    have m1 : (mEM x (i + 1)).toNat = 0x2000000 + (i.toNat + 1) * 0x4000000 := by unfold mEM; rw [UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    have m2 : (mEM x (i + 1) + 0x200000).toNat = 0x2200000 + (i.toNat + 1) * 0x4000000 := by rw [UInt64.toNat_add, m1]; simp only [UInt64.reduceToNat]; omega
    have a1 : (pRC x i + 1336).toNat % 4294967296 = PRC i.toNat + 1336 := by unfold pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    have a2 : (pRC x (i + 1) + 1296).toNat % 4294967296 = PRC (i.toNat + 1) + 1296 := by unfold pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    refine begin_a hE (by omega) (pk_a (row_a (i.toNat + 1) (by omega) ?_ (cp_a (cp_a (zer_a h ?_ (z _ _ ?_)) ?_ (z _ _ ?_)) ?_ (z _ _ ?_)) ?_) (by rw [a2]; unfold Clear PRC; omega) (still_any _ _))
    · unfold pRC ROW PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    · rw [m1]; simp only [UInt64.reduceToNat]; unfold Clear; omega
    · rw [m1]; omega
    · rw [m1]; unfold Clear; omega
    · rw [m1]; omega
    · rw [m2]; unfold Clear; omega
    · rw [m2]; omega
    · intro m hm; rw [a1]; obtain ⟨f1, f2⟩ := from_input hm.2 t2; exact ⟨f2, by rw [f1]; exact hw⟩
  · exact answer_a hE h14 (weak h fun _ q => q.1)
theorem grant_a (hn : ((l8 x 784).toNat ≤ 8) ∧ ((l8 x 792).toNat ≤ 8)) (hl : limit x = L) (h : After o s (I E L D d (fun m => ∀ j, j < 272 → m (NEW + j) = look x (512 + j)))) : After (grant x o) s (Good E Z L D d) := by
  rw [grants x o hn.1 hn.2]; split; split
  · rename_i e _; obtain ⟨e1, e2, e3⟩ := e; have n1 := UInt64.le_iff_toNat_le.1 e1; have n2 := UInt64.le_iff_toNat_le.1 e2; simp only [UInt64.reduceToNat] at n1 n2
    obtain ⟨t1, t2⟩ := table_look x 512 520 528 656 rfl rfl rfl (by decide) n1 n2
    refine ask_a (by decide) (pk_a (row_a 0 (by omega) (show (pRC x 0 + 1024).toNat = ROW 0 from rfl) h fun m hm => ?_) (by num_) (still_any _ _))
    have a1 : (nEW x).toNat % 4294967296 = NEW := rfl
    rw [a1]; obtain ⟨f1, f2⟩ := from_input hm t2; refine ⟨f2, ?_⟩; rw [f1]; rw [hl] at e3; unfold typed at e3; rw [t1] at e3; exact e3
  · exact prompt_a (say_a (any h))
  · exact bad_a h
end
end Sys
