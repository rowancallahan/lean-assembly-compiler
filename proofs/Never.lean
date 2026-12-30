-- SPDX-License-Identifier: GPL-2.0-only
import Kept
/-! # What the disk never sees: `never`, over any number of rounds; what is assumed stands in `Obey` (Rounds.lean) -/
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
variable {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8} {P : Mem → Prop}
/-- a phase that sees only the cells -/
theorem plain {f a n : UInt64} (h : After o s (I L D d P)) (q : High P) (hf : f.toNat < 4294967296) (hn : n.toNat ≤ 16777216) (hs : ∀ i, (shows f.toNat i).2 = 0) (he : starting f.toNat → L = ⟨[], []⟩) : After (nxt x f a n o) s (Good L D d) :=
  nxt_a h q hf hn (fun i _ _ _ _ => Or.inl (hs i)) he
macro "plain_" h:term : tactic => `(tactic| exact plain $h (by first | exact high_any | exact high_who _) (by decide) (by first | decide | num_) (by intro i; rfl) (by first | assumption | (intro e; exact absurd e (by unfold starting; decide))))
theorem ce_a {i v : UInt64} (h : After o s (I L D d P)) (c : Clear ((cEL x + 8 * i).toNat % 4294967296) 8) (q : Still P ((cEL x + 8 * i).toNat % 4294967296) 8) : After (ce x i v o) s (I L D d P) := pk_a h c q
macro "ce_" h:term : term => `(ce_a $h (by num_) (by st_))
macro "pk_" h:term : term => `(pk_a $h (by num_) (by st_))
macro "cp_" h:term : term => `(cp_a $h (by num_) (by st_))
macro "zer_" h:term : term => `(zer_a $h (by num_) (by st_))
macro "run_" h:term : term => `(run_a (by decide) $h (by st_))
theorem say_a {k a c : UInt64} (h : After o s (I L D d Any)) : After (say x k a c o) s (I L D d Any) := r8_a (run_ (pk_ (pk_ h)))
theorem raw_a {a n c w : UInt64} (hn : n.toNat ≤ 4096) (h : After o s (I L D d (who w))) : After (raw x a n c o) s (I L D d (who w)) := r8_a (run_ (cp_ (pk_ h)))
theorem any {Q : Mem → Prop} (h : After o s (I L D d Q)) : After o s (I L D d Any) := weak h fun _ _ => trivial
theorem prompt_a (h : After o s (I L D d P)) : After (prompt x o) s (Good L D d) := by unfold prompt; plain_ (r5_a (ce_ (say_a (any h))) (by st_))
theorem bad_a {k : UInt64} (h : After o s (I L D d P)) : After (bad x k o) s (Good L D d) := by unfold bad; exact prompt_a (say_a (any h))
theorem key_a {w : UInt64} (h : After o s (I L D d (who w))) : After (key x o) s (Good L D d) := by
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
theorem ask_a {n : UInt64} (hn : n.toNat ≤ 1000516) (h : After o s (I L D d P)) : After (ask x n o) s (Good L D d) := by unfold ask; plain_ (run_ (cp_ (ce_ (any h))))
theorem ite_a {a b : List UInt8} {c : Prop} [Decidable c] {Q : State → Prop} (h : After a s Q) (k : After b s Q) : After (if c then a else b) s Q := by split <;> assumption
theorem name_a {p : UInt64} (h : After o s (I L D d P)) : After (name x p o) s (Good L D d) := by
  delta name; extract_lets e f t; refine ite_a (bad_a h) ?_
  refine nxt_a (P := Any) (ce_ (ce_ (ce_ (pk_ (pk_ (any h)))))) high_any (by decide) (by decide) (fun i _ m _ _ => Or.inr ⟨?_, by num_, by num_⟩) (fun e => absurd e (by unfold starting; decide)); rfl
theorem rights_a (n : Nat) : ∀ (p r w : UInt64) (o : List UInt8), r.toNat ≤ 8 → w.toNat ≤ 8 → After o s (I L D d Any) → After (rights n x p r w o) s (Good L D d) := by
  induction n with
  | zero => intro p r w o _ _ h; unfold rights; exact bad_a h
  | succ n ih =>
    intro p r w o hr hw h; unfold rights; dsimp only; split
    · have key : ∀ (k t : UInt64), k.toNat ≤ 8 → ¬ (k = 8) → t = 0 ∨ t = 128 → ∀ {z b : UInt64}, After (pk x (nEW x + 16 + t + 16 * k + 8) z (pk x (nEW x + 16 + t + 16 * k) b o)) s (I L D d Any) := by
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
theorem line_a (h : After o s (I L D d P)) : After (line x o) s (Good L D d) := by
  unfold line; split
  · exact halt_a h
  · rename_i q; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at q; have q' := q.2
    plain_ (r4_a (ce_ (cp_ (zer_ (zer_ (any h))))) (by st_))
theorem fat_a (h1 : (g x 1).toNat ≤ 16777216) (h : After o s (I L D d P)) : After (fat x o) s (Good L D d) := by
  unfold fat; dsimp only; split
  · exact bad_a h
  split
  · split
    · exact bad_a h
    · plain_ (r4_a (ce_ (any h)) (by st_))
  split
  · exact bad_a h
  · exact plain (any h) high_any (by decide) h1 (by intro i; rfl) (fun e => absurd e (by unfold starting; decide))
theorem more_a (h : After o s (I L D d P)) : After (more x o) s (Good L D d) := by
  unfold more; dsimp only; split
  · exact halt_a h
  · rename_i q; have q' : (g x 20).toNat ≤ 1000000 := by rw [UInt64.lt_iff_toNat_lt] at q; simp only [UInt64.reduceToNat] at q; omega
    exact ask_a (by num_) (cp_ (pk_ (any h)))
/-- the places of process `i` -/
theorem at_row {i : UInt64} (hi : i.toNat ≤ 3) : (pRC x i + 1024).toNat = ROW i.toNat := by num_
theorem go_a {i : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I L D d (who i))) : After (go x i o) s (Good L D d) := by
  have h1 : After (rcd x 9 (pRC x i) (tAB x i) 0 o) s (I L D d (who i)) := by
    refine after_rcd h fun t u ⟨v, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g
    have e1 : (pRC x i).toNat % 4294967296 = PRC i.toNat := by num_
    have e2 : (tAB x i).toNat % 4294967296 = TAB i.toNat := by unfold TAB; num_
    rw [e1, e2] at g3; have z := g3 i.toNat (by omega) rfl
    have k : ∀ j, Kept j → u.mem j = t.mem j := fun j hj => z j (by unfold Kept at hj; unfold PRC; omega) (by unfold Kept at hj; unfold MEM; omega)
    exact ⟨inv_of v g1 k, by unfold who at *; rw [n8_same (m := t.mem) fun j h1 h2 => k j (by unfold Kept; unfold CEL at h1 h2; omega)]; exact p⟩
  unfold go; refine nxt_a h1 (high_who i) (by decide) (by decide) (fun j _ m p e => Or.inr ?_) (fun e => absurd e (by unfold starting; decide))
  have e' : j = i.toNat := e.symm.trans p
  refine ⟨?_, by num_, by num_⟩; subst e'; show (PRC i.toNat + 832, 464) = _; congr 1; num_
theorem reg_a {i r v w : UInt64} (hi : i.toNat ≤ 3) (hr : r.toNat ≤ 23) (h : After o s (I L D d (who w))) : After (reg x i r v o) s (I L D d (who w)) := pk_ h
theorem reg_a' {i r v : UInt64} (hi : i.toNat ≤ 3) (hr : r.toNat ≤ 23) (h : After o s (I L D d Any)) : After (reg x i r v o) s (I L D d Any) := pk_ h
theorem begin_a {i n : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I L D d Any)) : After (begin' x i n o) s (Good L D d) := by
  unfold begin'; refine go_a hi (who_a (P := Any) hi ?_)
  refine reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) ?_)))))))
  have h1 : After (cp x (pRC x i + 1024) (mEM x i + 0x1FF100) 272 (cp x (eND x) (mEM x i + 0x1FF000) 64 o)) s (I L D d Any) := cp_ (cp_ h)
  have h2 : After (zer x (pRC x i) 1024 (cp x (pRC x i + 1024) (mEM x i + 0x1FF100) 272 (cp x (eND x) (mEM x i + 0x1FF000) 64 o))) s (I L D d Any) := zer_ h1
  exact pk_ h2
theorem file_a (n : Nat) : ∀ (p q j a e : UInt64) (o : List UInt8), 0x2000000 ≤ a.toNat → e.toNat ≤ 0x2100000 → After o s (I L D d Any) → After (file n x p q j a e o) s (I L D d Any) := by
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
theorem program_a (h : After o s (I L D d P)) : After (program x o) s (Good L D d) := by
  unfold program; split
  · exact halt_a h
  · rename_i q; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at q; obtain ⟨q1, q2⟩ := q
    exact begin_a (by decide) (ce_ (ce_ (cp_ (file_a _ _ _ _ _ _ _ (by num_) (by num_) (zer_ (any h))))))
theorem answer_a {r : UInt64} (h14 : (g x 14).toNat ≤ 3) (h : After o s (I L D d (who (g x 14)))) : After (answer x r o) s (Good L D d) := by unfold answer; exact go_a h14 (reg_a h14 (by decide) h)
theorem over_a {r : UInt64} (h14 : (g x 14).toNat ≤ 3) (h : After o s (I L D d (who (g x 14)))) : After (over x r o) s (Good L D d) := by
  unfold over; dsimp only; split
  · split
    · exact prompt_a h
    · exact prompt_a (say_a (any h))
  · rename_i q; have q' : (g x 14).toNat ≠ 0 := fun e => q (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 e)
    have hi : (g x 14 - 1).toNat ≤ 3 := by num_
    exact go_a hi (who_a hi (reg_a' hi (by decide) (reg_a' hi (by decide) (any h))))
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
theorem store_a {b : UInt64} (hd : (g x 9).toNat = d) (hb : Sandbox.may L.write b.toNat) (h : After o s (I L D d P)) : After (store x b o) s (I L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g
  refine ⟨⟨by rw [g1]; exact i.limit, by rw [g1]; exact i.rows, by rw [g1]; exact i.who, by rw [g1]; exact i.long, by rw [g1]; exact i.ours, fun e c he => ?_⟩, by rw [g1]; exact p⟩
  rw [g3 e c ?_]; exact i.disk e c he
  rcases he with q | q
  · left; rw [hd]; exact q
  · right; intro e; apply q; rw [e]; have : b.toNat % 4294967296 + 4294967296 * ((b >>> 32).toNat % 4294967296) = b.toNat := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := b.toNat_lt; omega
    simp only [UInt64.toNat_shiftRight] at this ⊢; first | (rw [this]; exact hb) | (simp only [UInt64.reduceToNat, Nat.reduceMod] at this ⊢; rw [this]; exact hb)
theorem asks_a (h14 : (g x 14).toNat ≤ 3) (hd : (g x 9).toNat = d) (hr : (rights' x).within L) (h : After o s (I L D d (who (g x 14)))) : After (asks x o) s (Good L D d) := by
  unfold asks; dsimp only; split
  · exact over_a h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, bne_iff_ne] at c; have p := spot_in h14 c.1; simp only [UInt64.reduceToNat] at p
      exact answer_a h14 (cp_a (r4_a h (by st_)) (by unfold Clear; simp only [UInt64.reduceToNat, Nat.reduceMod]; omega) (still_who' (by omega)))
    · exact answer_a h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
      exact answer_a h14 (store_a hd (Sandbox.may_part _ _ _ hr.2 (may_of 9 _ _ _ _ c.2)) (cp_ h))
    · exact answer_a h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact answer_a h14 (raw_a (by simpa using UInt64.le_iff_toNat_le.1 c.2) h)
    · exact answer_a h14 h
  split
  · split
    · refine nxt_a (P := who (g x 14)) (cp_ h) (high_who _) (by decide) (by decide) (fun j _ m p e => Or.inr ?_) (fun e => absurd e (by unfold starting; decide))
      have e' : j = (g x 14).toNat := e.symm.trans p
      refine ⟨?_, by num_, by num_⟩; subst e'; show (PRC (g x 14).toNat + 832, 768) = _; congr 1; num_
    · exact answer_a h14 h
  split
  · split
    · exact answer_a h14 h
    · exact answer_a h14 (r14_a h)
  · exact answer_a h14 h
theorem left_a (h14 : (g x 14).toNat ≤ 3) (hd : (g x 9).toNat = d) (hr : (rights' x).within L) (h : After o s (I L D d (who (g x 14)))) : After (left x o) s (Good L D d) := by
  have q : After (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) s (I L D d (who (g x 14))) := by
    split
    · exact ce_ (ce_ h)
    · exact h
  unfold left; dsimp only; split
  · exact halt_a h
  split
  · exact go_a h14 h
  split
  · unfold say; exact over_a h14 (r8_a (run_ (pk_ (pk_ h))))
  split
  · apply bad_a (P := who (g x 14)); split
    · exact q
    · exact r10_a q
  split
  · plain_ (r12_a (r10_a q) (by st_))
  split
  · refine nxt_a (P := who (g x 14)) (r12_a (ce_ q) (by st_)) (high_who _) (by decide) (by decide) (fun j _ m p e => Or.inr ?_) (fun e => absurd e (by unfold starting; decide))
    have e' : j = (g x 14).toNat := e.symm.trans p
    refine ⟨?_, by num_, by num_⟩; subst e'; show (PRC (g x 14).toNat + 832, 464) = _; congr 1; num_
  · exact asks_a h14 hd hr q
theorem resume_a (h14 : (g x 14).toNat ≤ 3) (h : After o s (I L D d (who (g x 14)))) : After (resume x o) s (Good L D d) := by
  unfold resume; split
  · exact bad_a h
  · exact go_a h14 h
/-! ## Where a table comes in -/
theorem table_look (x : List UInt8) (p q r t : UInt64) (hq : q.toNat = p.toNat + 8) (hr : r.toNat = p.toNat + 16) (ht : t.toNat = p.toNat + 144) (hp : p.toNat ≤ 4096) (h1 : (l8 x p).toNat ≤ 8) (h2 : (l8 x q).toNat ≤ 8) :
    ((⟨spaces (l8 x p).toNat x r, spaces (l8 x q).toNat x t⟩ : Rights) = table (look x) p.toNat) ∧ (Few (look x) p.toNat) := by
  have e1 := l8_look x p (by omega); have e2 := l8_look x q (by omega); rw [hq] at e2
  refine ⟨?_, by unfold Few; omega⟩; unfold table; rw [spaces_look _ x r (by omega), spaces_look _ x t (by omega), e1, e2, hr, ht]
theorem from_input {m : Mem} {x : List UInt8} {a b : Nat} (h : ∀ j, j < 272 → m (a + j) = look x (b + j)) (f : Few (look x) b) : (table m a = table (look x) b) ∧ (Few m a) := by
  obtain ⟨e, g⟩ := table_congr (m := look x) (m' := m) (a := b) (a' := a) (fun i hi => (h i hi).symm) f; exact ⟨e.symm, g⟩
theorem within_trans {a b c : Rights} (h : a.within b) (k : b.within c) : a.within c := ⟨Sandbox.part_trans _ _ _ h.1 k.1, Sandbox.part_trans _ _ _ h.2 k.2⟩
theorem child_a (h14 : (g x 14).toNat ≤ 3) (hn : ((l8 x 704).toNat ≤ 8) ∧ ((l8 x 712).toNat ≤ 8)) (hr : (rights' x).within L)
    (h : After o s (I L D d (fun m => (who (g x 14) m) ∧ (∀ j, j < 272 → m (PRC (g x 14).toNat + 1328 + j) = look x (1008 + j))))) : After (child x o) s (Good L D d) := by
  delta child; extract_lets i c n p q; split
  · rename_i e; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at e; obtain ⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := e
    have hi : i.toNat < 3 := UInt64.lt_iff_toNat_lt.1 e0; have n3 := UInt64.le_iff_toNat_le.1 e3; have n4 := UInt64.le_iff_toNat_le.1 e4; have n5 := UInt64.le_iff_toNat_le.1 e5; have n6 := UInt64.le_iff_toNat_le.1 e6
    simp only [UInt64.reduceToNat] at n3 n4 n5 n6
    have w1 := (part_iff 9 x 720 (l8 x 704) 1024 (l8 x 1008) (by omega) (by omega)).1 e7; have w2 := (part_iff 9 x 848 (l8 x 712) 1152 (l8 x 1016) (by omega) (by omega)).1 e8
    obtain ⟨t1, t2⟩ := table_look x 1008 1016 1024 1152 rfl rfl rfl (by decide) n5 n6
    have hw : (table (look x) 1008).within L := by have : (wanted x).within L := within_trans (b := rights' x) ⟨w1, w2⟩ hr; unfold wanted at this; rw [t1] at this; exact this
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have z : ∀ a n : Nat, 0x2000000 ≤ a → Still (fun m => (who (g x 14) m) ∧ (∀ j, j < 272 → m (PRC (g x 14).toNat + 1328 + j) = look x (1008 + j))) a n := by
      intro a n ha m m' hm ⟨p1, p2⟩; refine ⟨still_who' (Or.inr (by omega)) m m' hm p1, fun j hj => ?_⟩; rw [hm _ (Or.inl (by unfold PRC; omega))]; exact p2 j hj
    have m1 : (mEM x (i + 1)).toNat = 0x2000000 + (i.toNat + 1) * 0x4000000 := by unfold mEM; rw [UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    have m2 : (mEM x (i + 1) + 0x200000).toNat = 0x2200000 + (i.toNat + 1) * 0x4000000 := by rw [UInt64.toNat_add, m1]; simp only [UInt64.reduceToNat]; omega
    have a1 : (pRC x i + 1328).toNat % 4294967296 = PRC i.toNat + 1328 := by unfold pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    refine begin_a (by omega) (row_a (i.toNat + 1) (by omega) ?_ (cp_a (cp_a (zer_a h ?_ (z _ _ ?_)) ?_ (z _ _ ?_)) ?_ (z _ _ ?_)) ?_)
    · unfold pRC ROW PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    · rw [m1]; simp only [UInt64.reduceToNat]; unfold Clear; omega
    · rw [m1]; omega
    · rw [m1]; unfold Clear; omega
    · rw [m1]; omega
    · rw [m2]; unfold Clear; omega
    · rw [m2]; omega
    · intro m hm; rw [a1]; obtain ⟨f1, f2⟩ := from_input hm.2 t2; exact ⟨f2, by rw [f1]; exact hw⟩
  · exact answer_a h14 (weak h fun _ q => q.1)
theorem grant_a (hn : ((l8 x 784).toNat ≤ 8) ∧ ((l8 x 792).toNat ≤ 8)) (hl : limit x = L) (h : After o s (I L D d (fun m => ∀ j, j < 272 → m (NEW + j) = look x (512 + j)))) : After (grant x o) s (Good L D d) := by
  rw [grants x o hn.1 hn.2]; split
  · rename_i e; obtain ⟨e1, e2, e3⟩ := e; have n1 := UInt64.le_iff_toNat_le.1 e1; have n2 := UInt64.le_iff_toNat_le.1 e2; simp only [UInt64.reduceToNat] at n1 n2
    obtain ⟨t1, t2⟩ := table_look x 512 520 528 656 rfl rfl rfl (by decide) n1 n2
    refine ask_a (by decide) (row_a 0 (by omega) (show (pRC x 0 + 1024).toNat = ROW 0 from rfl) h fun m hm => ?_)
    have a1 : (nEW x).toNat % 4294967296 = NEW := rfl
    rw [a1]; obtain ⟨f1, f2⟩ := from_input hm t2; refine ⟨f2, ?_⟩; rw [f1]; rw [hl] at e3; unfold typed at e3; rw [t1] at e3; exact e3
  · exact bad_a h
/-! ## The start: no rights at all -/
theorem load_a {b : UInt64} (h : After o s (I L D d P)) (q : Still P BLK 512) : After (load x b o) s (I L D d P) := r4_a h q
macro "early_" h:term "," e:term : tactic => `(tactic| exact plain $h high_any (by decide) (by first | decide | num_) (by intro i; rfl) (fun _ => $e))
theorem tables_a {i : UInt64} (hL : L = ⟨[], []⟩) (h : After o s (I L D d Any)) : After (tables x i o) s (Good L D d) := by
  unfold tables; dsimp only; early_ (ce_ (run_ (pk_ (pk_ (pk_ (pk_ (pk_ (pk_ (pk_ h))))))))), hL
theorem disk_a {i : UInt64} (hL : L = ⟨[], []⟩) (h : After o s (I L D d Any)) : After (disk x i o) s (Good L D d) := by
  unfold disk; split
  · early_ (ce_ h), hL
  split
  · exact halt_a h
  · refine nxt_a (P := Any) (load_a (pk_ (pk_ (pk_ (pk_ h)))) (still_any _ _)) high_any (by decide) (by decide) (fun i _ m _ _ => Or.inr ⟨?_, by num_, by num_⟩) (fun _ => hL); rfl
theorem made_a (hL : L = ⟨[], []⟩) (h : After o s (I L D d Any)) : After (made x o) s (Good L D d) := by
  unfold made; dsimp only; split
  · exact halt_a h
  · rename_i q; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at q; have q' := q.2; clear q
    have k : After (cp x (oUT x) (tAB x (g x 11)) 16384 o) s (I L D d Any) := cp_ h
    split
    · exact tables_a hL k
    · early_ (run_ (pk_ (pk_ (pk_ k)))), hL
/-- another disk, while nobody has a right -/
theorem dev_a {v : UInt64} (hL : L = ⟨[], []⟩) (h : After o s (I L D d P)) : After (ce x 9 v o) s (I L D v.toNat Any) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  refine ⟨⟨?_, fun j hj => ?_, ?_, ?_, n8_poke (fun i hi => (g4 i hi).trans (value v i hi)) v.toNat_lt, fun e b _ => by rw [g1]; exact i.disk e b (Or.inr (by rw [hL]; rintro ⟨_, m, _⟩; simp at m))⟩, trivial⟩
  · obtain ⟨e, f⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold LIM at h1; omega)) i.limit.2; exact ⟨e.trans i.limit.1, f⟩
  · obtain ⟨f, w⟩ := i.rows j hj; obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold ROW PRC at h1; omega)) f; exact ⟨g, by rw [e]; exact w⟩
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact i.who
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact i.long
theorem gates_a (hL : L = ⟨[], []⟩) (h : After o s (I L D d Any)) : ∃ d', After (gates x o) s (Good L D d') := by
  unfold gates; split
  · exact ⟨d, halt_a h⟩
  · refine ⟨(0xFFFFFFFF : UInt64).toNat, ?_⟩; early_ (ce_ (dev_a hL (r13_a (r13_a (r13_a h))))), hL
theorem dev_a' (hL : L = ⟨[], []⟩) (h : After o s (I L D d Any)) : After (dev x o) s (Good L D d) := by
  unfold dev; split
  · early_ (r4_a (ce_ h) (still_any _ _)), hL
  · exact disk_a hL h
theorem mark_a (hL : L = ⟨[], []⟩) (h : After o s (I L D d Any)) : ∃ d', After (mark x o) s (Good L D d') := by
  unfold mark; dsimp only; split
  · split
    · exact ⟨d, halt_a h⟩
    · refine ⟨(g x 11).toNat, ?_⟩; early_ (ce_ (ce_ (dev_a hL (ce_ h)))), hL
  · exact ⟨d, disk_a hL h⟩
/-- the limits as they stand in the block that was read -/
def read' (x : List UInt8) : Rights := table (look x) 528
theorem taken {x o : List UInt8} (hL : L = ⟨[], []⟩) (f : Few (look x) 528) (h : After o s (I L D d (fun m => ∀ j, j < 544 → m (BLK + j) = look x (512 + j)))) : After (cp x (bLK x + 16) (lIM x) 272 o) s (I (read' x) D d Any) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_
  have e1 : (bLK x + 16).toNat % 4294967296 = BLK + 16 := by unfold bLK; simp only [UInt64.reduceAdd, UInt64.reduceToNat, Nat.reduceMod]; unfold BLK; omega
  have e2 : (lIM x).toNat % 4294967296 = LIM := by unfold lIM; simp only [UInt64.reduceToNat, Nat.reduceMod]; unfold LIM; omega
  rw [e1, e2] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  have c : ∀ j, j < 272 → u.mem (LIM + j) = look x (528 + j) := by
    intro j hj; have q := p (16 + j) (by omega); rw [show 512 + (16 + j) = 528 + j by omega, ← Nat.add_assoc] at q; exact (g4 j hj).trans q
  refine ⟨⟨from_input c f, fun j hj => ?_, ?_, ?_, ?_, fun e b _ => by rw [g1]; exact i.disk e b (Or.inr (by rw [hL]; rintro ⟨_, m, _⟩; simp at m))⟩, trivial⟩
  · obtain ⟨f, w⟩ := i.rows j hj; obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold LIM; unfold ROW PRC at h1 h2; omega)) f; refine ⟨g, ?_⟩; rw [e]; rw [hL] at w
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨_, m, _⟩ := w.1 q hq; simp at m
    · obtain ⟨_, m, _⟩ := w.2 q hq; simp at m
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold LIM; unfold CEL at h1 h2; omega)]; exact i.who
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold LIM; unfold CEL at h1 h2; omega)]; exact i.long
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold LIM; unfold CEL at h1 h2; omega)]; exact i.ours
theorem limits_a (hL : L = ⟨[], []⟩) (h : After o s (I L D d (fun m => ∀ j, j < 544 → m (BLK + j) = look x (512 + j)))) : After (limits x o) s (Good (read' x) D d) := by
  unfold limits; split
  · rename_i e; simp only [Bool.and_eq_true] at e; have e1 := e.1.1.1.2; have e2 := e.1.1.2; clear e
    have n1 := UInt64.le_iff_toNat_le.1 (of_decide_eq_true e1); have n2 := UInt64.le_iff_toNat_le.1 (of_decide_eq_true e2); simp only [UInt64.reduceToNat] at n1 n2
    exact prompt_a (P := Any) (say_a (taken hL (table_look x 528 536 544 672 rfl rfl rfl (by decide) n1 n2).2 h))
  · exact halt_a (say_a (any h))
end
/-! ## One round, and any number of them -/
/-- the limits are read in this round -/
def reading (s : State) : Prop := n8 s.mem (CEL + 32) = 18
theorem ite_e {a b : List UInt8} {c : Prop} [Decidable c] {Q : List UInt8 → Prop} (h : c → Q a) (k : Q b) : Q (if c then a else b) := by
  split
  · rename_i e; exact h e
  · exact k
theorem step {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} (G : Good L D d s) : ∃ (L' : Rights) (d' : Nat), (After (m s.next) s (Good L' D d')) ∧ (L ≠ ⟨[], []⟩ → (L' = L) ∧ (d' = d)) ∧ ((L' = L) ∨ ((reading s) ∧ (L' = read' s.next))) := by
  have cell : ∀ i : UInt64, i.toNat < 64 → (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := by
    intro i hi; have e : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    unfold g; rw [l8_look _ _ (by omega), e]; exact n8_congr fun j hj => by rw [G.cells _ (by omega)]; congr 1; omega
  have c14 : (g s.next 14).toNat = n8 s.mem (CEL + 112) := cell 14 (by decide)
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell 4 (by decide)
  have h14 : (g s.next 14).toNat ≤ 3 := by rw [c14]; exact G.inv.who
  have h1 : (g s.next 1).toNat ≤ 16777216 := by rw [cell 1 (by decide)]; exact G.inv.long
  have h9 : (g s.next 9).toNat = d := by rw [cell 9 (by decide)]; exact G.inv.ours
  have w : After [] s (I L D d (who (g s.next 14))) := after_nil ⟨G.inv, c14.symm⟩
  have a : After [] s (I L D d Any) := any w
  have ph : ∀ f : UInt64, (g s.next 4 == f) = true → n8 s.mem (CEL + 32) = f.toNat := by intro f e; rw [← c4, beq_iff_eq.1 e]
  have row : (n8 s.mem (CEL + 32) = 8 ∨ n8 s.mem (CEL + 32) = 12 ∨ n8 s.mem (CEL + 32) = 10) → (((l8 s.next 704).toNat ≤ 8) ∧ ((l8 s.next 712).toNat ≤ 8)) ∧ ((rights' s.next).within L) := by
    intro f; have sh : ∀ j, j < 272 → look s.next (704 + j) = s.mem (ROW (g s.next 14).toNat + j) := by
      intro j hj; have := G.shown (192 + j) (by unfold shows; rcases f with f | f | f <;> rw [f] <;> simp <;> omega)
      rw [show 704 + j = 512 + (192 + j) by omega, this, c14]; congr 1; unfold ROW shows; rcases f with f | f | f <;> rw [f] <;> simp <;> omega
    obtain ⟨r1, r2⟩ := G.inv.rows _ (show (g s.next 14).toNat < 4 by omega); obtain ⟨e, f'⟩ := from_input (m := look s.next) (x := s.next) (a := 704) (b := 704) (fun _ _ => rfl) ((table_congr (fun i hi => (sh i hi).symm) r1).2)
    have q1 := l8_look s.next 704 (by decide); have q2 := l8_look s.next 712 (by decide); have n1 : (l8 s.next 704).toNat ≤ 8 := by rw [q1]; exact f'.1
    have n2 : (l8 s.next 712).toNat ≤ 8 := by rw [q2]; exact f'.2
    refine ⟨⟨n1, n2⟩, ?_⟩; have t := (table_look s.next 704 712 720 848 rfl rfl rfl (by decide) n1 n2).1; unfold rights'; rw [t]; have := (table_congr (fun i hi => (sh i hi).symm) r1).1; exact this ▸ r2
  have same : ∀ {o : List UInt8}, After o s (Good L D d) → ∃ (L' : Rights) (d' : Nat), (After o s (Good L' D d')) ∧ (L ≠ ⟨[], []⟩ → (L' = L) ∧ (d' = d)) ∧ ((L' = L) ∨ ((reading s) ∧ (L' = read' s.next))) := fun h => ⟨L, d, h, fun _ => ⟨rfl, rfl⟩, Or.inl rfl⟩
  let Fine : List UInt8 → Prop := fun o => ∃ (L' : Rights) (d' : Nat), (After o s (Good L' D d')) ∧ (L ≠ ⟨[], []⟩ → (L' = L) ∧ (d' = d)) ∧ ((L' = L) ∨ ((reading s) ∧ (L' = read' s.next)))
  have none' : ∀ f : UInt64, (g s.next 4 == f) = true → starting f.toNat → L = ⟨[], []⟩ := fun f e h => G.early (by rw [ph f e]; exact h)
  show Fine (m s.next); delta m; extract_lets f0
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; obtain ⟨_, r⟩ := row (Or.inl (ph _ e)); exact same (left_a h14 h9 r w)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (resume_a h14 w)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; obtain ⟨_, r⟩ := row (Or.inr (Or.inl (ph _ e))); split
    · exact same (bad_a w)
    · exact same (asks_a h14 h9 r w)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; have f := ph _ e; obtain ⟨n, r⟩ := row (Or.inr (Or.inr f)); refine same (child_a h14 n r (after_nil ⟨G.inv, c14.symm, fun j hj => ?_⟩))
    have := G.shown (496 + j) (by unfold shows; rw [f]; simp; omega); rw [show 1008 + j = 512 + (496 + j) by omega, this, c14]; congr 1; unfold shows; rw [f]; simp; omega
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (key_a w)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (line_a w)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (rights_a _ _ _ _ _ (by decide) (by decide) a)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (fat_a h1 w)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (more_a w)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (program_a w)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; have hL := none' _ e (by unfold starting; decide); refine same ?_; early_ (cp_ a), hL
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (tables_a (none' _ e (by unfold starting; decide)) a)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (made_a (none' _ e (by unfold starting; decide)) a)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; have hL := none' _ e (by unfold starting; decide); obtain ⟨d', h⟩ := gates_a (x := s.next) hL a; exact ⟨L, d', h, fun n => absurd hL n, Or.inl rfl⟩
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (dev_a' (none' _ e (by unfold starting; decide)) a)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; have hL := none' _ e (by unfold starting; decide); obtain ⟨d', h⟩ := mark_a (x := s.next) hL a; exact ⟨L, d', h, fun n => absurd hL n, Or.inl rfl⟩
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; exact same (disk_a (none' _ e (by unfold starting; decide)) a)
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; have hL := none' _ e (by unfold starting; decide); have f := ph _ e
    refine ⟨read' s.next, d, limits_a hL (after_nil ⟨G.inv, fun j hj => ?_⟩), fun n => absurd hL n, Or.inr ⟨f, rfl⟩⟩
    have := G.shown j (by unfold shows; rw [f]; simp; omega); rw [this]; unfold shows; rw [f]; simp
  refine ite_e (Q := Fine) ?_ ?_
  · intro e; have f := ph _ e
    have sh : ∀ j, j < 544 → look s.next (512 + j) = s.mem (NEW + j) := by intro j hj; rw [G.shown j (by unfold shows; rw [f]; simp; omega)]; unfold shows; rw [f]; simp
    have tl : ∀ i, i < 272 → s.mem (LIM + i) = look s.next (784 + i) := by intro i hi; rw [show 784 + i = 512 + (272 + i) by omega, sh _ (by omega)]; congr 1; unfold LIM NEW; omega
    obtain ⟨t1, t2⟩ := table_congr tl G.inv.limit.2
    have n1 : (l8 s.next 784).toNat ≤ 8 := by rw [l8_look s.next 784 (by decide)]; exact t2.1
    have n2 : (l8 s.next 792).toNat ≤ 8 := by rw [l8_look s.next 792 (by decide)]; exact t2.2
    refine same (grant_a ⟨n1, n2⟩ ?_ (after_nil ⟨G.inv, fun j hj => (sh j (by omega)).symm⟩))
    unfold limit; rw [(table_look s.next 784 792 800 928 rfl rfl rfl (by decide) n1 n2).1]; exact t1.symm.trans G.inv.limit.1
  · exact same (halt_a a)
inductive Rounds : State → State → Prop where
  | none (s) : Rounds s s
  | more {s t u} : Rounds s t → Round t u → Rounds s u
/-- how the base starts `sys`: the cells and the tables are zero, and so is the input -/
def Start (s : State) : Prop := (∀ (i : Nat), (0x1200000 ≤ i ∧ i < 0x1200200) ∨ (Kept i) → s.mem i = 0) ∧ (∀ (i : Nat), look s.next i = 0)
theorem start_good {s : State} (h : Start s) : Good ⟨[], []⟩ s.disk 0 s := by
  obtain ⟨z, n⟩ := h
  have k : ∀ a, (∀ i, a ≤ i → i < a + 8 → s.mem i = 0) → n8 s.mem a = 0 := by
    intro a h; unfold n8; rw [h a (by omega) (by omega), h (a + 1) (by omega) (by omega), h (a + 2) (by omega) (by omega), h (a + 3) (by omega) (by omega), h (a + 4) (by omega) (by omega), h (a + 5) (by omega) (by omega), h (a + 6) (by omega) (by omega), h (a + 7) (by omega) (by omega)]; rfl
  have t : ∀ a, (∀ i, a ≤ i → i < a + 272 → s.mem i = 0) → (table s.mem a = ⟨[], []⟩) ∧ (Few s.mem a) := by
    intro a h; have e0 := k a fun i h1 h2 => h i h1 (by omega); have e8 := k (a + 8) fun i h1 h2 => h i (by omega) (by omega); unfold table Few; rw [e0, e8]; exact ⟨rfl, by omega, by omega⟩
  have c : ∀ j, j < 64 → n8 s.mem (CEL + 8 * j) = 0 := fun j hj => k _ fun i h1 h2 => z i (Or.inl (by unfold CEL at h1 h2; omega))
  have c4 : n8 s.mem (CEL + 32) = 0 := c 4 (by decide); have c14 : n8 s.mem (CEL + 112) = 0 := c 14 (by decide)
  refine ⟨⟨t _ fun i h1 h2 => z i (Or.inr (by unfold Kept; unfold LIM at h1 h2; omega)), fun j hj => ?_, by omega, by have : n8 s.mem (CEL + 8) = 0 := c 1 (by decide); omega, c 9 (by decide), fun _ _ _ => rfl⟩, fun i hi => by rw [n, z _ (Or.inl (by unfold CEL; omega))], ?_, fun _ => rfl⟩
  · obtain ⟨e, f⟩ := t (ROW j) fun i h1 h2 => z i (Or.inr (row_kept hj h1 h2)); refine ⟨f, ?_⟩; rw [e]; exact ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  · intro i hi; rw [c4, c14] at hi; simp [shows] at hi
/-- once limits are there that allow anything, they stay, whatever runs, and `Good` says what holds: above all, each block that they do not allow to write, and each block of every other disk, is as it was in `D` -/
theorem stay {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s t : State} (h : Rounds s t) (G : Good L D d s) (n : L ≠ ⟨[], []⟩) : Good L D d t := by
  induction h with
  | none => exact G
  | more _ r ih => obtain ⟨L', d', a, k, _⟩ := step ih; obtain ⟨e1, e2⟩ := k n; subst e1; subst e2; exact a _ r
/-- **From the start on, after any number of rounds: with `L`, the limits that stand in the memory (nothing at all until the table was read), a block that `L` does not allow to write, and each block of every other disk than `d`, is as it was at the start.** -/
theorem never {s t : State} (h : Rounds s t) (b : Start s) : ∃ (L : Rights) (d : Nat), (table t.mem LIM = L) ∧ (n8 t.mem (CEL + 72) = d) ∧ (∀ (e c : Nat), (e ≠ d % 4294967296 ∨ ¬ Sandbox.may L.write c) → t.disk e c = s.disk e c) := by
  have : ∃ L d, Good L s.disk d t := by
    induction h with
    | none => exact ⟨_, _, start_good b⟩
    | more _ r ih => obtain ⟨L, d, G⟩ := ih; obtain ⟨L', d', a, _⟩ := step G; exact ⟨L', d', a _ r⟩
  obtain ⟨L, d, G⟩ := this; exact ⟨L, d, G.inv.limit.1, G.inv.ours, G.inv.disk⟩
end Sys
