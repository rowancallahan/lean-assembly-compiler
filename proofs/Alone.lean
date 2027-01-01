-- SPDX-License-Identifier: GPL-2.0-only
import Swept
/-! # While a command runs, no table of rights says more than the one that was typed
`K`: the rights of process 0. The tables of the processes that wait, and of the one that runs, stay within `K`, until the prompt comes back (`End`). The limits of the disk are wider than this; for what a program can learn we need the narrower ones. -/
namespace Sys
open Sandbox (Space Rights)
/-- the phases in which a process is there; 19: it has ended, and the disk is asked whether all is written -/
def running (f : Nat) : Prop := f = 8 ∨ f = 10 ∨ f = 11 ∨ f = 12 ∨ f = 19
/-- the tables of the processes 0 to `i` -/
def under (K : Rights) (i : Nat) (m : Mem) : Prop := ∀ (j : Nat), j ≤ i → j < 4 → (Few m (ROW j)) ∧ ((table m (ROW j)).within K)
def own (K : Rights) (i : UInt64) (m : Mem) : Prop := (n8 m (CEL + 112) = i.toNat) ∧ (under K i.toNat m)
/-- after a round while a command runs: the prompt is back and nothing is left; or the command goes on -/
def End (K : Rights) (t : State) : Prop := ((n8 t.mem (CEL + 32) = 3) ∧ (Blank t.mem)) ∨ ((running (n8 t.mem (CEL + 32))) ∧ ∃ (i : UInt64), (i.toNat ≤ 3) ∧ (own K i t.mem))
/-- the `n` bytes from `a` on have nothing of the four tables -/
def Off (a n : Nat) : Prop := (a + n ≤ 0x1330400 ∨ 0x1330510 ≤ a) ∧ (a + n ≤ 0x1330C00 ∨ 0x1330D10 ≤ a) ∧ (a + n ≤ 0x1331400 ∨ 0x1331510 ≤ a) ∧ (a + n ≤ 0x1331C00 ∨ 0x1331D10 ≤ a)
section
variable {E : Mem → Prop} {L K : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8} {P : Mem → Prop}
theorem under_same {m m' : Mem} {i : Nat} (h : ∀ (a : Nat), 0x1330400 ≤ a → a < 0x1331D10 → Kept a → m' a = m a) (u : under K i m) : under K i m' := by
  intro j hj h4; obtain ⟨f, w⟩ := u j hj h4
  obtain ⟨e, g⟩ := few_same (m' := m') (fun a h1 h2 => h a (by unfold ROW PRC at h1; omega) (by unfold ROW PRC at h2; omega) (row_kept h4 h1 h2)) f; exact ⟨g, by rw [e]; exact w⟩
theorem still_under {i a n : Nat} (c : Off a n) : Still (under K i) a n := fun m m' h u => under_same (fun j h1 h2 k => h j (by unfold Kept Extra at k; unfold Off at c; omega)) u
theorem still_own {i : UInt64} {a n : Nat} (c : Off a n) (c' : a + n ≤ 0x1200070 ∨ 0x1200078 ≤ a) : Still (own K i) a n := fun m m' h ⟨p, u⟩ => ⟨still_who' c' m m' h p, still_under c m m' h u⟩
macro "so_" : tactic => `(tactic| first | exact still_any _ _ | (refine still_own ?_ ?_ <;> first | decide | (unfold Off; decide) | (unfold Off; num_) | num_) | (refine still_under ?_; first | (unfold Off; decide) | (unfold Off; num_)))
macro "co_" h:term : term => `(ce_a $h (by num_) (by so_))
macro "po_" h:term : term => `(pk_a $h (by num_) (by so_))
macro "yo_" h:term : term => `(cp_a $h (by num_) (by so_))
macro "zo_" h:term : term => `(zer_a $h (by num_) (by so_))
macro "ro_" h:term : term => `(run_a (by decide) $h (by so_))
/-- a round ends, a process is still there -/
theorem nxt_o {f a n i : UInt64} (hf : running f.toNat) (hi : i.toNat ≤ 3) (hn : n.toNat ≤ 4096) (h : After o s (I E L D d (own K i))) : After (nxt x f a n o) s (End K) := by
  have k1 : After (ce x 4 f o) s (I E L D d (fun m => (own K i m) ∧ (n8 m (CEL + 32) = f.toNat))) := fun t ht => ⟨(co_ h : After (ce x 4 f o) s (I E L D d (own K i))) t ht |>.1, ((co_ h : After (ce x 4 f o) s (I E L D d (own K i))) t ht).2, (pk_new (x := x) (a := cEL x + 8 * 4) (v := f) h (by num_) t ht).2⟩
  have st : ∀ b n : Nat, b + n ≤ 0x1200000 → Still (fun m => (own K i m) ∧ (n8 m (CEL + 32) = f.toNat)) b n := fun b n c m m' e ⟨p, q⟩ => ⟨still_own (by unfold Off; omega) (by omega) m m' e p, by rw [n8_same (m := m) fun j h1 h2 => e j (by unfold CEL at h1; omega)]; exact q⟩
  have k : After (cp x a 512 n (cp x (cEL x) 0 512 (ce x 4 f o))) s (I E L D d (fun m => (own K i m) ∧ (n8 m (CEL + 32) = f.toNat))) := cp_a (cp_a k1 (by num_) (st _ _ (by num_))) (by num_) (st _ _ (by num_))
  unfold nxt run; refine after_rcd k fun t u ⟨_, p, q⟩ g => Or.inr ?_; simp [Obey] at g; rw [g.2.1]; exact ⟨by rw [q]; exact hf, i, hi, p⟩
theorem prompt_o (h : After o s (I E L D d P)) : After (prompt x o) s (End K) := after_mono (prompt_blank h) fun _ h => Or.inl h
theorem settled_o (h : After o s (I E L D d P)) : After (settled x o) s (End K) := by
  unfold settled; split
  · exact prompt_o (empty_a (any h))
  · exact prompt_o (empty_a (say_a (any h)))
theorem leave_o {i : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I E L D d (own K i))) : After (leave x o) s (End K) := by unfold leave; exact nxt_o (by unfold running; decide) hi (by decide) (r14_a h (by so_))
theorem quit_o {k i : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I E L D d (own K i))) : After (quit x k o) s (End K) := by unfold quit say; exact leave_o hi (r8_a (ro_ (po_ (po_ h))))
theorem take_i {i : UInt64} (h : After o s (I E L D d (own K i))) : After (take x o) s (I E L D d (own K i)) := by
  unfold take; dsimp only; have := slot (g x 29); split
  · exact h
  · exact co_ (co_ h)
theorem gives_i {i k : UInt64} (h : After o s (I E L D d (own K i))) (h14 : (g x 14).toNat ≤ 3) : After (reg x (g x 14) 2 k (reg x (g x 14) 0 1 (ce x 15 0 o))) s (I E L D d (own K i)) := by
  unfold reg; exact po_ (po_ (co_ h))
variable (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j)
include hE
theorem go_o {i : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I E L D d (own K i))) : After (go x i o) s (End K) := by
  unfold go; refine nxt_o (E := E) (L := L) (D := D) (d := d) (by unfold running; decide) hi (by decide) (after_rcd h fun t u ⟨v, p⟩ g => ?_); simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g
  have e1 : (pRC x i).toNat % 4294967296 = PRC i.toNat := by num_
  have e2 : (tAB x i).toNat % 4294967296 = TAB i.toNat := by unfold TAB; num_
  rw [e1, e2] at g3; have z := g3 i.toNat (by omega) rfl (hE _ v.more _ (by omega))
  have k : ∀ j, Kept j → u.mem j = t.mem j := fun j hj => z j (by unfold Kept Extra at hj; unfold PRC; omega) (by unfold Kept Extra at hj; unfold MEM; omega)
  exact ⟨inv_of v g1 k, by rw [n8_same (m := t.mem) fun j h1 h2 => k j (by unfold Kept; unfold CEL at h1 h2; omega)]; exact p.1, under_same (fun a _ _ q => k a q) p.2⟩
omit hE in
/-- cell 14: the process that runs, one of those whose tables are known -/
theorem who_o {i : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I E L D d (under K i.toNat))) : After (ce x 14 i o) s (I E L D d (own K i)) := by
  intro t ht; refine ⟨(who_a hi h t ht).1, (who_a hi h t ht).2, ?_⟩; revert t
  exact after_rcd h fun t u ⟨_, p⟩ g => by simp [Obey, cEL] at g; exact still_under (a := 18874480) (n := 8) (by unfold Off; omega) _ _ g.2.2.1 p
theorem begin_o {i n : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I E L D d (under K i.toNat))) : After (begin' x i n o) s (End K) := by
  have rg : ∀ {r v : UInt64} {o}, r.toNat ≤ 23 → After o s (I E L D d (under K i.toNat)) → After (reg x i r v o) s (I E L D d (under K i.toNat)) := fun hr h => po_ h
  unfold begin'; refine go_o (L := L) (D := D) (d := d) hE hi (who_o hi ?_)
  refine rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) (rg (by decide) ?_)))))))
  have h1 : After (cp x (pRC x i + 1024) (mEM x i + 0x1FF100) 272 (cp x (eND x) (mEM x i + 0x1FF000) 64 o)) s (I E L D d (under K i.toNat)) := yo_ (yo_ h)
  have h2 : After (zer x (pRC x i) 1024 (cp x (pRC x i + 1024) (mEM x i + 0x1FF100) 272 (cp x (eND x) (mEM x i + 0x1FF000) 64 o))) s (I E L D d (under K i.toNat)) := zo_ h1
  exact po_ h2
theorem reg_o {i r v w : UInt64} (hi : i.toNat ≤ 3) (hr : r.toNat ≤ 23) (h : After o s (I E L D d (own K w))) : After (reg x i r v o) s (I E L D d (own K w)) := po_ h
theorem answer_o {r : UInt64} (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (own K (g x 14)))) : After (answer x r o) s (End K) := by unfold answer; exact go_o hE h14 (reg_o hE h14 (by decide) h)
theorem told_o (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (own K (g x 14)))) : After (told x o) s (End K) := by unfold told; exact go_o hE h14 (yo_ h)
theorem over_o {r : UInt64} (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (own K (g x 14)))) : After (over x r o) s (End K) := by
  unfold over; dsimp only; split
  · split
    · exact leave_o h14 h
    · unfold say; exact leave_o h14 (r8_a (ro_ (po_ (po_ h))))
  · rename_i q; have q' : (g x 14).toNat ≠ 0 := fun e => q (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 e)
    have hi : (g x 14 - 1).toNat = (g x 14).toNat - 1 := by num_
    exact go_o hE (by omega) (who_o (by omega) (weak (reg_o hE (by omega) (by decide) (reg_o hE (by omega) (by decide) h)) fun m p j hj h4 => p.2 j (by omega) h4))
theorem waits_o (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (own K (g x 14)))) : After (waits x o) s (End K) := by
  unfold waits; dsimp only; split
  · exact answer_o hE h14 h
  split
  · exact answer_o hE h14 h
  split
  · have := slot (g x 31); have t := take_i (x := x) h; exact go_o hE h14 (gives_i (co_ (co_ t)) h14)
  split
  · exact go_o hE h14 (gives_i h h14)
  split
  · exact answer_o hE h14 (co_ h)
  · exact nxt_o (by unfold running; decide) h14 (by decide) (r12_a (co_ h) (by so_))
theorem asks_o (h14 : (g x 14).toNat ≤ 3) (hd : (g x 9).toNat = d) (hr : (rights' x).within L) (h : After o s (I E L D d (own K (g x 14)))) : After (asks x o) s (End K) := by
  unfold asks; dsimp only; split
  · exact over_o hE h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, bne_iff_ne] at c; have p := spot_in h14 c.1; simp only [UInt64.reduceToNat] at p
      exact told_o hE h14 (cp_a (fetch_a h (by so_) (by so_)) (by unfold Clear; simp only [UInt64.reduceToNat, Nat.reduceMod]; omega) (still_own (by unfold Off; simp only [UInt64.reduceToNat, Nat.reduceMod]; omega) (by omega)))
    · exact answer_o hE h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
      exact told_o hE h14 (store_a hd (Sandbox.may_part _ _ _ hr.2 (may_of 9 _ _ _ _ c.2)) (yo_ h) (by so_))
    · exact answer_o hE h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; have hn : (rg x 6).toNat ≤ 4096 := by simpa using UInt64.le_iff_toNat_le.1 c.2
      refine answer_o (L := L) (D := D) (d := d) hE h14 ?_; unfold raw; exact r8_a (ro_ (yo_ (po_ h)))
    · exact answer_o hE h14 h
  split
  · split
    · exact nxt_o (by unfold running; decide) h14 (by decide) (yo_ h)
    · exact answer_o hE h14 h
  split
  · split
    · exact answer_o hE h14 h
    · exact told_o hE h14 (r14_a h (by so_))
  · exact answer_o hE h14 h
theorem left_o (h14 : (g x 14).toNat ≤ 3) (hd : (g x 9).toNat = d) (hr : (rights' x).within L) (h : After o s (I E L D d (own K (g x 14)))) : After (left x o) s (End K) := by
  have q : After (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) s (I E L D d (own K (g x 14))) := by
    split
    · exact co_ (co_ h)
    · exact h
  unfold left; dsimp only; split
  · exact halt_a h
  split
  · exact go_o hE h14 h
  split
  · unfold say; exact over_o hE h14 (r8_a (ro_ (po_ (po_ h))))
  split
  · apply quit_o h14; split
    · exact q
    · exact r10_a q
  split
  · exact nxt_o (by unfold running; decide) h14 (by decide) (r12_a (r10_a q) (by so_))
  split
  · exact nxt_o (by unfold running; decide) h14 (by decide) (r12_a (co_ (co_ q)) (by so_))
  · exact asks_o hE h14 hd hr q
theorem resume_o (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (own K (g x 14)))) : After (resume x o) s (End K) := by
  unfold resume; split
  · exact quit_o h14 h
  · exact go_o hE h14 (take_i h)
/-- a process starts another one: its table is within that of its starter -/
theorem child_o (h14 : (g x 14).toNat ≤ 3) (hn : ((l8 x 704).toNat ≤ 8) ∧ ((l8 x 712).toNat ≤ 8)) (hr : (rights' x).within L) (hk : (rights' x).within K)
    (h : After o s (I E L D d (fun m => (own K (g x 14) m) ∧ (∀ j, j < 272 → m (PRC (g x 14).toNat + 1336 + j) = look x (1016 + j))))) : After (child x o) s (End K) := by
  delta child; extract_lets i c n p q; split
  · rename_i e; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at e; obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, _⟩ := e
    have hi : i.toNat < 3 := UInt64.lt_iff_toNat_lt.1 e0; have n3 := UInt64.le_iff_toNat_le.1 e3; have n4 := UInt64.le_iff_toNat_le.1 e4; have n5 := UInt64.le_iff_toNat_le.1 e5; have n6 := UInt64.le_iff_toNat_le.1 e6
    simp only [UInt64.reduceToNat] at n3 n4 n5 n6
    have w1 := (part_iff 9 x 720 (l8 x 704) 1032 (l8 x 1016) (by omega) (by omega)).1 e7; have w2 := (part_iff 9 x 848 (l8 x 712) 1160 (l8 x 1024) (by omega) (by omega)).1 e8
    obtain ⟨t1, t2⟩ := table_look x 1016 1024 1032 1160 rfl rfl rfl (by decide) n5 n6
    have hw : ∀ {M : Rights}, (rights' x).within M → (table (look x) 1016).within M := fun r => by have : (⟨spaces (l8 x 1016).toNat x 1032, spaces (l8 x 1024).toNat x 1160, false, false, false⟩ : Rights).within _ := within_trans (b := rights' x) ⟨w1, w2⟩ r; rw [t1] at this; exact this
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have z : ∀ a n : Nat, 0x2000000 ≤ a → Still (fun m => (own K (g x 14) m) ∧ (∀ j, j < 272 → m (PRC (g x 14).toNat + 1336 + j) = look x (1016 + j))) a n := by
      intro a n ha m m' hm ⟨p1, p2⟩; refine ⟨still_own (by unfold Off; omega) (Or.inr (by omega)) m m' hm p1, fun j hj => ?_⟩; rw [hm _ (Or.inl (by unfold PRC; omega))]; exact p2 j hj
    have m1 : (mEM x (i + 1)).toNat = 0x2000000 + (i.toNat + 1) * 0x4000000 := by unfold mEM; rw [UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    have m2 : (mEM x (i + 1) + 0x200000).toNat = 0x2200000 + (i.toNat + 1) * 0x4000000 := by rw [UInt64.toNat_add, m1]; simp only [UInt64.reduceToNat]; omega
    have a1 : (pRC x i + 1336).toNat % 4294967296 = PRC i.toNat + 1336 := by unfold pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    have b1 : (pRC x (i + 1) + 1024).toNat = ROW (i.toNat + 1) := by unfold pRC ROW PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    have before : After (cp x q (mEM x (i + 1) + 0x200000) n (cp x p (mEM x (i + 1)) c (zer x (mEM x (i + 1)) 0x4000000 o))) s (I E L D d (fun m => (own K (g x 14) m) ∧ (∀ j, j < 272 → m (PRC (g x 14).toNat + 1336 + j) = look x (1016 + j)))) := by
      refine cp_a (cp_a (zer_a h ?_ (z _ _ ?_)) ?_ (z _ _ ?_)) ?_ (z _ _ ?_)
      · rw [m1]; simp only [UInt64.reduceToNat]; unfold Clear; omega
      · rw [m1]; omega
      · rw [m1]; unfold Clear; omega
      · rw [m1]; omega
      · rw [m2]; unfold Clear; omega
      · rw [m2]; omega
    have a2 : (pRC x (i + 1) + 1296).toNat % 4294967296 = PRC (i.toNat + 1) + 1296 := by unfold pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    refine begin_o (L := L) (D := D) (d := d) hE (by omega) (pk_a (P := under K (i + 1).toNat) ?_ (by rw [a2]; unfold Clear PRC; omega) (still_under (by rw [a2]; unfold Off PRC; omega)))
    refine fun t ht => ⟨(row_a (i.toNat + 1) (by omega) b1 before (fun m hm => ?_) t ht).1, ?_⟩
    · rw [a1]; obtain ⟨f1, f2⟩ := from_input hm.2 t2; exact ⟨f2, by rw [f1]; exact hw hr⟩
    · revert t; refine after_rcd before fun t u ⟨_, p, r⟩ g => ?_
      have low : ROW (i.toNat + 1) < 4294967296 := by unfold ROW PRC; omega
      rw [b1, a1, Nat.mod_eq_of_lt low] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
      intro j hj h4; by_cases e : j = i.toNat + 1
      · subst e; obtain ⟨f1, f2⟩ := from_input (fun j hj => (g4 j hj).trans (r j hj)) t2; exact ⟨f2, by rw [f1]; exact hw hk⟩
      · obtain ⟨f, w⟩ := p.2 j (by have : (g x 14).toNat = i.toNat := rfl; omega) h4
        obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun a h1 h2 => g3 a (by unfold ROW PRC at *; omega)) f; exact ⟨g, by rw [e]; exact w⟩
  · exact answer_o hE h14 (weak h fun _ q => q.1)
end
end Sys
