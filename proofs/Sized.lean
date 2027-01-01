-- SPDX-License-Identifier: GPL-2.0-only
import Blind
/-! # `sys` gives only records that the base takes
The base looks at each record before it does it: do the pieces lie in the memory of `sys`, do the two pieces of a copy not meet, is there such a program? If not, it stops (`Odd`, `Ill`: proofs/Does.lean, Disks.lean). Here: while a command runs, no record of `sys` is so, and none is the 7 with which `sys` itself stops the machine; if what came back was a trap out of ring 3, and none of 2, 8 and 18 (level/Joined.lean, `rides_why`). -/
set_option autoImplicit false
namespace Sys
namespace Takes
/-- a record that the base takes; `L`: may one be there that reads a block of the system's own (4)? An error of the disk stops the machine there -/
def Fits (L : Prop) (x : List UInt8) (r : Rec) : Prop := let a := r.2.1.toNat % 4294967296; let b := r.2.2.1.toNat % 4294967296; let n := r.2.2.2.toNat % 4294967296
  ((0 < r.1.toNat) ∧ (r.1.toNat ≤ 16) ∧ (r.1 ≠ 7) ∧ (r.1 ≠ 13) ∧ (r.1 = 4 → L)) ∧
  (r.1 = 1 → (a + n ≤ 0x12000000) ∧ (b + n ≤ 0x12000000) ∧ (a + n ≤ b ∨ b + n ≤ a)) ∧ (r.1 = 2 → a + 8 ≤ 0x12000000) ∧ (r.1 = 11 → a + n ≤ 0x12000000) ∧
  (r.1 = 3 → (a < 4) ∧ (b ≤ 1048576)) ∧ ((r.1 = 4 ∨ r.1 = 15 ∨ r.1 = 6 ∨ r.1 = 14) → r.2.1 = g x 9) ∧ (r.1 = 8 → a < 0x2000000) ∧ (r.1 = 10 → a < 256)
/-- all records of an output; `n`: a process runs in at most so many of them -/
def Sized (L : Prop) (x : List UInt8) (n : Nat) (o : List UInt8) : Prop := ∃ (l : List Rec), (o = l.flatMap enc) ∧ (∀ r ∈ l, Fits L x r) ∧ (l.countP (fun r => r.1 == 9) ≤ n)
macro "zn_" : term => `(fun e => by simp at e)
macro "kn_" : term => `(⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, zn_⟩)
section
variable {L : Prop} {x o : List UInt8} {z : Nat}
theorem nil_z : Sized L x 0 [] := ⟨[], rfl, by simp, by simp⟩
theorem Sized.more (h : Sized L x z o) : Sized L x (z + 1) o := by obtain ⟨l, a, b, c⟩ := h; exact ⟨l, a, b, by omega⟩
theorem rcd_z {k a b c : UInt64} (hf : Fits L x (k, a, b, c)) (h : Sized L x z o) (n9 : k ≠ 9 := by decide) : Sized L x z (rcd x k a b c o) := by
  obtain ⟨l, rfl, hl, hc⟩ := h; refine ⟨l ++ [(k, a, b, c)], by simp [rcd_eq], fun r hr => ?_, by rw [List.countP_append]; simp [n9]; exact hc⟩
  rcases List.mem_append.mp hr with q | q
  · exact hl r q
  · rw [List.mem_singleton.mp q]; exact hf
/-- a process runs -/
theorem ring_z {a b c : UInt64} (h : Sized L x z o) : Sized L x (z + 1) (rcd x 9 a b c o) := by
  obtain ⟨l, rfl, hl, hc⟩ := h; refine ⟨l ++ [(9, a, b, c)], by simp [rcd_eq], fun r hr => ?_, by rw [List.countP_append]; simp; exact hc⟩
  rcases List.mem_append.mp hr with q | q
  · exact hl r q
  · rw [List.mem_singleton.mp q]; exact ⟨kn_, zn_, zn_, zn_, zn_, by simp, zn_, zn_⟩
/-- a copy, with the numbers as they are -/
def Copies (a b n : Nat) : Prop := (a + n ≤ 0x12000000) ∧ (b + n ≤ 0x12000000) ∧ (a + n ≤ b ∨ b + n ≤ a)
theorem cp_z {a b n : UInt64} (f : Copies a.toNat b.toNat n.toNat) (h : Sized L x z o) : Sized L x z (cp x a b n o) :=
  rcd_z ⟨kn_, fun _ => by dsimp only; unfold Copies at f; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact f, zn_, zn_, zn_, zn_, zn_, zn_⟩ h
theorem pk_z {a : UInt64} (s : UInt64) (f : a.toNat + 8 ≤ 0x12000000) (h : Sized L x z o) : Sized L x z (pk x a s o) :=
  rcd_z ⟨kn_, zn_, fun _ => by dsimp only; omega, zn_, zn_, zn_, zn_, zn_⟩ h
theorem zer_z {a n : UInt64} (f : a.toNat + n.toNat ≤ 0x12000000) (h : Sized L x z o) : Sized L x z (zer x a n o) :=
  rcd_z ⟨kn_, zn_, zn_, fun _ => by dsimp only; omega, zn_, zn_, zn_, zn_⟩ h
theorem ce_z {i : UInt64} (s : UInt64) (f : i.toNat ≤ 63) (h : Sized L x z o) : Sized L x z (ce x i s o) := pk_z _ (by num_) h
theorem run_z {k n : UInt64} (hk : k.toNat < 4) (hn : n.toNat ≤ 1048576) (h : Sized L x z o) : Sized L x z (run x k n o) :=
  rcd_z ⟨kn_, zn_, zn_, zn_, fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩, zn_, zn_, zn_⟩ h
theorem own_z {k b c : UInt64} (hk : k = 15 ∨ k = 6 ∨ k = 14) (h : Sized L x z o) : Sized L x z (rcd x k (g x 9) b c o) := by
  rcases hk with rfl | rfl | rfl <;> exact rcd_z ⟨kn_, zn_, zn_, zn_, zn_, fun _ => rfl, zn_, zn_⟩ h
/-- records without a number that the base looks at -/
theorem free_z {k a b c : UInt64} (hk : k = 5 ∨ k = 12 ∨ k = 16) (h : Sized L x z o) : Sized L x z (rcd x k a b c o) := by
  rcases hk with rfl | rfl | rfl <;> exact rcd_z ⟨kn_, zn_, zn_, zn_, zn_, by simp, zn_, zn_⟩ h
theorem text_z {a b c : UInt64} (ha : a.toNat < 0x2000000) (h : Sized L x z o) : Sized L x z (rcd x 8 a b c o) := rcd_z ⟨kn_, zn_, zn_, zn_, zn_, by simp, fun _ => by dsimp only; omega, zn_⟩ h
theorem trap_z {a b c : UInt64} (ha : a.toNat < 256) (h : Sized L x z o) : Sized L x z (rcd x 10 a b c o) := rcd_z ⟨kn_, zn_, zn_, zn_, zn_, by simp, zn_, fun _ => by dsimp only; omega⟩ h
theorem nxt_z (f : UInt64) {a n : UInt64} (ha : (1024 + n.toNat ≤ a.toNat) ∧ (a.toNat + n.toNat ≤ 0x12000000)) (hn : n.toNat ≤ 4096) (h : Sized L x z o) : Sized L x z (nxt x f a n o) :=
  run_z (by decide) (by num_) (cp_z (by unfold Copies; simp only [UInt64.reduceToNat]; omega) (cp_z (by unfold Copies cEL; decide) (ce_z _ (by decide) h)))
/-- the same without bytes to see -/
theorem nxt0_z (f : UInt64) (h : Sized L x z o) : Sized L x z (nxt x f 0 0 o) :=
  run_z (by decide) (by decide) (cp_z (by unfold Copies; decide) (cp_z (by unfold Copies cEL; decide) (ce_z _ (by decide) h)))
theorem say_z (k a c : UInt64) (h : Sized L x z o) : Sized L x z (say x k a c o) := text_z (by num_) (run_z (by decide) (by decide) (pk_z _ (by decide) (pk_z _ (by decide) h)))
theorem raw_z (c : UInt64) {a n : UInt64} (ha : (8192 ≤ a.toNat) ∧ (a.toNat + n.toNat ≤ 0x12000000)) (hn : n.toNat ≤ 4096) (h : Sized L x z o) : Sized L x z (raw x a n c o) :=
  text_z (by num_) (run_z (by decide) (by num_) (cp_z (by unfold Copies; simp only [UInt64.reduceToNat]; omega) (pk_z _ (by decide) h)))
theorem clean_z (h : Sized L x z o) : Sized L x z (clean x o) :=
  free_z (.inr (.inr rfl)) (zer_z (show (0x1400000 : UInt64).toNat + _ ≤ _ by decide) (zer_z (by decide) (zer_z (show (0x1200000 + 224 : UInt64).toNat + _ ≤ _ by decide) (zer_z (show (0x1200000 + 88 : UInt64).toNat + _ ≤ _ by decide) (zer_z (show (0x1200000 + 24 : UInt64).toNat + _ ≤ _ by decide) (zer_z (by decide) h))))))
theorem prompt_z (h : Sized L x z o) : Sized L x z (prompt x o) := nxt0_z _ (free_z (.inl rfl) (ce_z _ (by decide) (say_z _ _ _ (clean_z h))))
theorem leave_z (h : Sized L x z o) : Sized L x z (leave x o) := nxt0_z _ (own_z (.inr (.inr rfl)) h)
theorem quit_z (k : UInt64) (h : Sized L x z o) : Sized L x z (quit x k o) := leave_z (say_z _ _ _ h)
theorem empty_z (h : Sized L x z o) : Sized L x z (empty x o) := empty_ind (fun _ _ _ h => free_z (by simp) h) h
theorem early_z (h : Sized L x z o) : Sized L x z (early x o) := by
  unfold early; split
  · exact empty_z h
  · exact empty_z (say_z _ _ _ h)
theorem settled_z (h : Sized L x z o) : Sized L x z (settled x o) := by
  unfold settled; split
  · exact prompt_z (empty_z h)
  · exact prompt_z (empty_z (say_z _ _ _ h))
theorem go_z {i : UInt64} (hi : i.toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (go x i o) := nxt_z _ (by num_) (by decide) (ring_z h)
theorem reg_z {i r : UInt64} (s : UInt64) (hi : i.toNat ≤ 3) (hr : r.toNat ≤ 23) (h : Sized L x z o) : Sized L x z (reg x i r s o) := pk_z _ (by num_) h
theorem answer_z (r : UInt64) (h14 : (g x 14).toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (answer x r o) := go_z h14 (reg_z _ h14 (by decide) h)
theorem told_z (h14 : (g x 14).toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (told x o) := go_z h14 (cp_z (by unfold Copies; num_) h)
theorem over_z (r : UInt64) (h14 : (g x 14).toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (over x r o) := by
  unfold over; dsimp only; split
  · split
    · exact (leave_z h).more
    · exact (leave_z (say_z _ _ _ h)).more
  · rename_i q; have q' : (g x 14).toNat ≠ 0 := fun e => q (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 e)
    have hi : (g x 14 - 1).toNat ≤ 3 := by num_
    exact go_z hi (ce_z _ (by decide) (reg_z _ hi (by decide) (reg_z _ hi (by decide) h)))
/-- where `spot` says yes, it is in the 64 MiB of process `i`, and no other -/
theorem spot_own {i a n w : UInt64} (hi : i.toNat ≤ 3) (h : spot x i a n w ≠ 0) : (0x2000000 + i.toNat * 0x4000000 ≤ (spot x i a n w).toNat) ∧ ((spot x i a n w).toNat + n.toNat ≤ 0x6000000 + i.toNat * 0x4000000) := by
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
theorem begin_z {i : UInt64} (n : UInt64) (hi : i.toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (begin' x i n o) := by
  unfold begin'; refine go_z hi (ce_z _ (by decide) ?_)
  refine reg_z _ hi (by decide) (reg_z _ hi (by decide) (reg_z _ hi (by decide) (reg_z _ hi (by decide) (reg_z _ hi (by decide) (reg_z _ hi (by decide) (reg_z _ hi (by decide) (reg_z _ hi (by decide) ?_)))))))
  exact pk_z _ (by num_) (zer_z (by num_) (cp_z (by unfold Copies; num_) (cp_z (by unfold Copies; num_) h)))
theorem child_z (h14 : (g x 14).toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (child x o) := by
  delta child; extract_lets i c n p q; split
  · rename_i e; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at e
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := e
    have hi : i.toNat < 3 := UInt64.lt_iff_toNat_lt.1 e1; have n3 := UInt64.le_iff_toNat_le.1 e4; have n4 := UInt64.le_iff_toNat_le.1 e5; simp only [UInt64.reduceToNat] at n3 n4
    have p1 : (0x2000000 + i.toNat * 0x4000000 ≤ p.toNat) ∧ (p.toNat + c.toNat ≤ 0x6000000 + i.toNat * 0x4000000) := spot_own (by omega) e2
    have q1 : (0x2000000 + i.toNat * 0x4000000 ≤ q.toNat) ∧ (q.toNat + n.toNat ≤ 0x6000000 + i.toNat * 0x4000000) := spot_own (by omega) e3
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have m1 : (mEM x (i + 1)).toNat = 0x2000000 + (i.toNat + 1) * 0x4000000 := by unfold mEM; rw [UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    have m2 : (mEM x (i + 1) + 0x200000).toNat = 0x2200000 + (i.toNat + 1) * 0x4000000 := by rw [UInt64.toNat_add, m1]; simp only [UInt64.reduceToNat]; omega
    have b0 : (pRC x i + 1336).toNat = 0x1330538 + 2048 * i.toNat := by unfold pRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    have b1 : (pRC x (i + 1) + 1024).toNat = 0x1330400 + 2048 * (i.toNat + 1) := by unfold pRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    have a2 : (pRC x (i + 1) + 1296).toNat = 0x1330510 + 2048 * (i.toNat + 1) := by unfold pRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    refine begin_z _ (by omega) (pk_z _ (by omega) <| cp_z ?_ (cp_z ?_ (cp_z ?_ (zer_z ?_ h))))
    · unfold Copies; rw [b0, b1]; simp only [UInt64.reduceToNat]; omega
    · unfold Copies; rw [m2]; omega
    · unfold Copies; rw [m1]; omega
    · rw [m1]; simp only [UInt64.reduceToNat]; omega
  · exact answer_z _ h14 h
theorem take_z (h : Sized L x z o) : Sized L x z (take x o) := by unfold take; dsimp only; split; exact h; exact ce_z _ (by have := slot (g x 29); omega) (ce_z _ (by decide) h)
theorem gives_z (k : UInt64) (h14 : (g x 14).toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (hand x k o) := by
  unfold hand; exact go_z h14 (reg_z _ h14 (by decide) (reg_z _ h14 (by decide) (ce_z _ (by decide) h)))
theorem waits_z (h14 : (g x 14).toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (waits x o) := by
  unfold waits; dsimp only; split
  · exact answer_z _ h14 h
  split
  · exact answer_z _ h14 h
  split
  · exact gives_z _ h14 (ce_z _ (by have := slot (g x 31); omega) (ce_z _ (by decide) (take_z h)))
  split
  · exact gives_z _ h14 h
  split
  · exact answer_z _ h14 (ce_z _ (by decide) h)
  · exact Sized.more (nxt_z _ (by num_) (by decide) (free_z (.inr (.inl rfl)) (ce_z _ (by decide) h)))
theorem asks_z (h14 : (g x 14).toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (asks x o) := by
  unfold asks; dsimp only; split
  · exact over_z _ h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, bne_iff_ne] at c; have p := spot_own h14 c.1
      exact told_z h14 (cp_z (by unfold Copies bLK; simp only [UInt64.reduceToNat] at p ⊢; omega) (own_z (.inl rfl) h))
    · exact answer_z _ h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, bne_iff_ne] at c; have p := spot_own h14 c.1
      exact told_z h14 (own_z (.inr (.inl rfl)) (cp_z (by unfold Copies bLK; simp only [UInt64.reduceToNat] at p ⊢; omega) h))
    · exact answer_z _ h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at c; have p := spot_own h14 c.1
      exact answer_z _ h14 (raw_z _ (by omega) (by simpa using UInt64.le_iff_toNat_le.1 c.2) h)
    · exact answer_z _ h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at c; have p := spot_own h14 c.1
      refine Sized.more (nxt_z _ (by num_) (by decide) (cp_z ?_ h)); unfold Copies
      have b0 : (pRC x (g x 14) + 1304).toNat = 0x1330518 + 2048 * (g x 14).toNat := by unfold pRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
      rw [b0]; simp only [UInt64.reduceToNat] at p ⊢; omega
    · exact answer_z _ h14 h
  split
  · split
    · exact answer_z _ h14 h
    · exact told_z h14 (own_z (.inr (.inr rfl)) h)
  · exact answer_z _ h14 h
/-- what came back is a trap out of ring 3, and none of those after which the machine stands still -/
def Came (x : List UInt8) : Prop := ((rg x 21).toNat % 4 = 3) ∧ ((rg x 18).toNat < 256) ∧ ((rg x 18).toNat ≠ 2) ∧ ((rg x 18).toNat ≠ 8) ∧ ((rg x 18).toNat ≠ 18)
theorem left_z (h14 : (g x 14).toNat ≤ 3) (came : Came x) (h : Sized L x z o) : Sized L x (z + 1) (left x o) := by
  have q : Sized L x z (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) := by
    split
    · exact ce_z _ (by decide) (ce_z _ (by decide) h)
    · exact h
  obtain ⟨c1, c2, c3, c4, c5⟩ := came
  have ne : ∀ (v : UInt64), (rg x 18).toNat ≠ v.toNat → ¬ (rg x 18 = v) := fun v n e => n (congrArg UInt64.toNat e)
  unfold left; dsimp only; split
  · rename_i c; simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at c; rcases c with ((c | c) | c) | c
    · exact absurd (UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod]; exact c1)) c
    · exact absurd c (ne _ c5)
    · exact absurd c (ne _ c4)
    · exact absurd c (ne _ c3)
  split
  · exact go_z h14 h
  split
  · exact over_z _ h14 (say_z _ _ _ h)
  split
  · apply Sized.more; apply quit_z; split
    · exact q
    · exact trap_z c2 q
  split
  · exact Sized.more (nxt0_z _ (free_z (.inr (.inl rfl)) (trap_z c2 q)))
  split
  · exact Sized.more (nxt_z _ (by num_) (by decide) (free_z (.inr (.inl rfl)) (ce_z _ (by decide) (ce_z _ (by decide) q))))
  · exact asks_z h14 q
theorem resume_z (h14 : (g x 14).toNat ≤ 3) (h : Sized L x z o) : Sized L x (z + 1) (resume x o) := by
  unfold resume; split
  · exact (quit_z _ h).more
  · exact go_z h14 (take_z h)
/-- **while a command runs, each record of `sys` is one that the base takes, and at most one process goes on in a round** -/
theorem run_sized (h14 : (g x 14).toNat ≤ 3) (f : running (g x 4).toNat) (came : (g x 4).toNat = 8 → Came x) : Sized False x 1 (m x) := by
  rcases f with f | f | f | f | f
  · rw [m_8 f]; exact left_z h14 (came f) nil_z
  · rw [m_10 f]; exact child_z h14 nil_z
  · rw [m_11 f]; exact resume_z h14 nil_z
  · rw [m_12 f]; split
    · exact (quit_z _ nil_z).more
    split
    · exact waits_z h14 nil_z
    · exact asks_z h14 (take_z nil_z)
  · rw [m_19 f]; exact (settled_z nil_z).more
/-- **an output in which a process goes on is a `go`**: behind record 9 come only the four records with which `sys` has itself called again -/
def Goes9 (L : Prop) (x out : List UInt8) : Prop := (Sized L x 0 out) ∨ (∃ (i : UInt64) (o : List UInt8), out = go x i o)
theorem over_n (r : UInt64) (h : Sized L x 0 o) : Goes9 L x (over x r o) := by
  unfold over; dsimp only; split
  · split
    · exact .inl (leave_z h)
    · exact .inl (leave_z (say_z _ _ _ h))
  · exact .inr ⟨_, _, rfl⟩
theorem child_n : Goes9 L x (child x o) := by
  delta child; extract_lets i c n p q; split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
theorem waits_n (h14 : (g x 14).toNat ≤ 3) (h : Sized L x 0 o) : Goes9 L x (waits x o) := by
  unfold waits; dsimp only; split
  · exact .inr ⟨_, _, rfl⟩
  split
  · exact .inr ⟨_, _, rfl⟩
  split
  · exact .inr ⟨_, _, rfl⟩
  split
  · exact .inr ⟨_, _, rfl⟩
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl (nxt_z _ (by num_) (by decide) (free_z (.inr (.inl rfl)) (ce_z _ (by decide) h)))
theorem asks_n (h14 : (g x 14).toNat ≤ 3) (h : Sized L x 0 o) : Goes9 L x (asks x o) := by
  unfold asks; dsimp only; split
  · exact over_n _ h
  split
  · split <;> exact .inr ⟨_, _, rfl⟩
  split
  · split <;> exact .inr ⟨_, _, rfl⟩
  split
  · split <;> exact .inr ⟨_, _, rfl⟩
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at c; have p := spot_own h14 c.1
      refine .inl (nxt_z _ (by num_) (by decide) (cp_z ?_ h)); unfold Copies
      have b0 : (pRC x (g x 14) + 1304).toNat = 0x1330518 + 2048 * (g x 14).toNat := by unfold pRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
      rw [b0]; simp only [UInt64.reduceToNat] at p ⊢; omega
    · exact .inr ⟨_, _, rfl⟩
  split
  · split <;> exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
theorem left_n (h14 : (g x 14).toNat ≤ 3) (came : Came x) (h : Sized L x 0 o) : Goes9 L x (left x o) := by
  have q : Sized L x 0 (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) := by
    split
    · exact ce_z _ (by decide) (ce_z _ (by decide) h)
    · exact h
  obtain ⟨c1, c2, c3, c4, c5⟩ := came
  have ne : ∀ (v : UInt64), (rg x 18).toNat ≠ v.toNat → ¬ (rg x 18 = v) := fun v n e => n (congrArg UInt64.toNat e)
  unfold left; dsimp only; split
  · rename_i c; simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at c; rcases c with ((c | c) | c) | c
    · exact absurd (UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod]; exact c1)) c
    · exact absurd c (ne _ c5)
    · exact absurd c (ne _ c4)
    · exact absurd c (ne _ c3)
  split
  · exact .inr ⟨_, _, rfl⟩
  split
  · exact over_n _ (say_z _ _ _ h)
  split
  · refine .inl (quit_z _ ?_); split
    · exact q
    · exact trap_z c2 q
  split
  · exact .inl (nxt0_z _ (free_z (.inr (.inl rfl)) (trap_z c2 q)))
  split
  · exact .inl (nxt_z _ (by num_) (by decide) (free_z (.inr (.inl rfl)) (ce_z _ (by decide) (ce_z _ (by decide) q))))
  · exact asks_n h14 q
theorem resume_n (h : Sized L x 0 o) : Goes9 L x (resume x o) := by
  unfold resume; split
  · exact .inl (quit_z _ h)
  · exact .inr ⟨_, _, rfl⟩
theorem run_goes (h14 : (g x 14).toNat ≤ 3) (f : running (g x 4).toNat) (came : (g x 4).toNat = 8 → Came x) : Goes9 False x (m x) := by
  rcases f with f | f | f | f | f
  · rw [m_8 f]; exact left_n h14 (came f) nil_z
  · rw [m_10 f]; exact child_n
  · rw [m_11 f]; exact resume_n nil_z
  · rw [m_12 f]; split
    · exact .inl (quit_z _ nil_z)
    split
    · exact waits_n h14 nil_z
    · exact asks_n h14 (take_z nil_z)
  · rw [m_19 f]; exact .inl (settled_z nil_z)
end
end Takes
end Sys
