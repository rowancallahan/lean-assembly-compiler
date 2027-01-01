-- SPDX-License-Identifier: GPL-2.0-only
import Alone
/-! # What a program can learn: the second point for the machine
Two machines side by side, with the same memory of `sys` and of the processes, while a command runs with the rights `K`; their disks may differ in every block that `K` does not allow to read. `blind`: after any number of rounds the memories are still the same, so each register, each byte and each letter on the screen that a process or `sys` ever has is the same, too.
**The assumption is `Twin`**: a record does the same in both, if it finds the same memory and, for an order to read, the same block; the rest of the world (keys, clock, interrupts, the choices of the processor) is the same in both. For record 9 this is nano's `box_blind`, see code/Ring3.lean. Nothing is said about how long things take. -/
namespace Sys
open Sandbox (Space Rights)
/-- the `n` bytes from `a` on have nothing of the page tables, nor of the cells 6, 7, 8 and 23 -/
def Free (a n : Nat) : Prop := (a + n ≤ 0x1340000 ∨ 0x1350000 ≤ a) ∧ (a + n ≤ 0x1200030 ∨ 0x1200048 ≤ a) ∧ (a + n ≤ 0x12000B8 ∨ 0x12000C0 ≤ a) ∧ (a + n ≤ 0x12000D0 ∨ 0x12000E0 ≤ a) ∧ (a + n ≤ 0x1300000 ∨ 0x1308000 ≤ a) ∧ (a + n ≤ 0x20008000 ∨ 0x2000A000 ≤ a)
/-- what we want of a record: an order to read a block is for our disk, and `K` allows it; it leaves the page tables alone; a process runs with its own ones -/
def Fit (K : Rights) (x : List UInt8) (r : Rec) : Prop := ((r.1 = 4 ∨ r.1 = 15) → (r.2.1 = g x 9) ∧ (r.2.2.2 = r.2.2.1 >>> 32) ∧ (Sandbox.may K.read r.2.2.1.toNat)) ∧
  (r.1 = 1 → Free (r.2.2.1.toNat % 4294967296) (r.2.2.2.toNat % 4294967296)) ∧ ((r.1 = 2 → Free (r.2.1.toNat % 4294967296) 8)) ∧ (r.1 = 11 → (Free (r.2.1.toNat % 4294967296) (r.2.2.2.toNat % 4294967296)) ∧ (r.2.2.2.toNat % 4294967296 % 8 = 0)) ∧
  (r.1 = 9 → ∃ (j : Nat), (j < 4) ∧ (r.2.1.toNat % 4294967296 = PRC j) ∧ (r.2.2.1.toNat % 4294967296 = TAB j)) ∧ (r.1 ≠ 13)
def Tame (K : Rights) (x o : List UInt8) : Prop := ∃ (l : List Rec), (o = l.flatMap enc) ∧ (∀ r ∈ l, (r.1.toNat < 256) ∧ (Fit K x r))
macro "no_" : term => `(fun e => by simp at e)
macro "fr_" : tactic => `(tactic| first | decide | (unfold Free; first | decide | num_))
section
variable {K : Rights} {x o : List UInt8}
theorem nil_t (x : List UInt8) : Tame K x [] := ⟨[], rfl, by simp⟩
theorem rcd_t {k a b c : UInt64} (hk : k.toNat < 256) (hf : Fit K x (k, a, b, c)) (h : Tame K x o) : Tame K x (rcd x k a b c o) := by
  obtain ⟨l, rfl, hl⟩ := h; refine ⟨l ++ [(k, a, b, c)], by simp [rcd_eq], fun r hr => ?_⟩
  rcases List.mem_append.mp hr with q | q
  · exact hl r q
  · rw [List.mem_singleton.mp q]; exact ⟨hk, hf⟩
theorem else_t {k a b c : UInt64} (hk : (k.toNat < 256) ∧ (k ≠ 4) ∧ (k ≠ 15) ∧ (k ≠ 1) ∧ (k ≠ 2) ∧ (k ≠ 11) ∧ (k ≠ 9) ∧ (k ≠ 13)) (h : Tame K x o) : Tame K x (rcd x k a b c o) :=
  rcd_t hk.1 ⟨fun e => (Or.elim e hk.2.1 hk.2.2.1).elim, fun e => (hk.2.2.2.1 e).elim, fun e => (hk.2.2.2.2.1 e).elim, fun e => (hk.2.2.2.2.2.1 e).elim, fun e => (hk.2.2.2.2.2.2.1 e).elim, hk.2.2.2.2.2.2.2⟩ h
theorem cp_t (a : UInt64) {b n : UInt64} (f : Free (b.toNat % 4294967296) (n.toNat % 4294967296)) (h : Tame K x o) : Tame K x (cp x a b n o) :=
  rcd_t (by decide) ⟨no_, fun _ => f, no_, no_, no_, by simp⟩ h
theorem pk_t {a : UInt64} (s : UInt64) (f : Free (a.toNat % 4294967296) 8) (h : Tame K x o) : Tame K x (pk x a s o) :=
  rcd_t (by decide) ⟨no_, no_, fun _ => f, no_, no_, by simp⟩ h
theorem zer_t {a n : UInt64} (f : Free (a.toNat % 4294967296) (n.toNat % 4294967296)) (h : Tame K x o) (e8 : n.toNat % 4294967296 % 8 = 0 := by decide) : Tame K x (zer x a n o) :=
  rcd_t (by decide) ⟨no_, no_, no_, fun _ => ⟨f, e8⟩, no_, by simp⟩ h
theorem ce_t {i : UInt64} (s : UInt64) (f : Free ((cEL x + 8 * i).toNat % 4294967296) 8) (h : Tame K x o) : Tame K x (ce x i s o) := pk_t _ f h
theorem run_t (a n) (h : Tame K x o) : Tame K x (run x a n o) := else_t (by decide) h
theorem halt_t (h : Tame K x o) : Tame K x (halt x o) := else_t (by decide) h
theorem store_t (s) (h : Tame K x o) : Tame K x (store x s o) := else_t (by decide) h
theorem fetch_t {s : UInt64} (m : Sandbox.may K.read s.toNat) (h : Tame K x o) : Tame K x (fetch x s o) :=
  rcd_t (by decide) ⟨fun _ => ⟨rfl, rfl, m⟩, no_, no_, no_, no_, by simp⟩ h
theorem nxt_t (f a) {n : UInt64} (hn : n.toNat ≤ 4096) (h : Tame K x o) : Tame K x (nxt x f a n o) := run_t _ _ (cp_t _ (by fr_) (cp_t _ (by fr_) (ce_t _ (by fr_) h)))
theorem say_t (k a c) (h : Tame K x o) : Tame K x (say x k a c o) := else_t (by decide) (run_t _ _ (pk_t _ (by fr_) (pk_t _ (by fr_) h)))
theorem raw_t (a c) {n : UInt64} (hn : n.toNat ≤ 4096) (h : Tame K x o) : Tame K x (raw x a n c o) := else_t (by decide) (run_t _ _ (cp_t _ (by fr_) (pk_t _ (by fr_) h)))
theorem clean_t (h : Tame K x o) : Tame K x (clean x o) := else_t (by decide) (zer_t (show Free 0x1400000 0x10C00000 from by unfold Free; omega) (zer_t (show Free 0x1308000 0x30110 from by unfold Free; omega) (zer_t (show Free 0x12000E0 288 from by unfold Free; omega) (zer_t (show Free 0x1200058 96 from by unfold Free; omega) (zer_t (show Free 0x1200018 8 from by unfold Free; omega) (zer_t (show Free 0 0x1200000 from by unfold Free; omega) h))))))
theorem prompt_t (h : Tame K x o) : Tame K x (prompt x o) := nxt_t _ _ (by decide) (else_t (by decide) (ce_t _ (by fr_) (say_t _ _ _ (clean_t h))))
theorem leave_t (h : Tame K x o) : Tame K x (leave x o) := nxt_t _ _ (by decide) (else_t (by decide) h)
theorem quit_t (k) (h : Tame K x o) : Tame K x (quit x k o) := leave_t (say_t _ _ _ h)
theorem empty_t (h : Tame K x o) : Tame K x (empty x o) := empty_ind (fun _ _ _ h => else_t (by decide) h) h
theorem early_t (h : Tame K x o) : Tame K x (early x o) := by
  unfold early; split
  · exact empty_t h
  · exact empty_t (say_t _ _ _ h)
theorem settled_t (h : Tame K x o) : Tame K x (settled x o) := by
  unfold settled; split
  · exact prompt_t (empty_t h)
  · exact prompt_t (empty_t (say_t _ _ _ h))
theorem bad_t (k) (h : Tame K x o) : Tame K x (bad x k o) := prompt_t (say_t _ _ _ h)
theorem go_t {i : UInt64} (hi : i.toNat ≤ 3) (h : Tame K x o) : Tame K x (go x i o) :=
  nxt_t _ _ (by decide) (rcd_t (by decide) ⟨no_, no_, no_, no_, fun _ => ⟨i.toNat, by omega, by num_, by unfold TAB; num_⟩, by simp⟩ h)
theorem reg_t {i r : UInt64} (s) (hi : i.toNat ≤ 3) (hr : r.toNat ≤ 23) (h : Tame K x o) : Tame K x (reg x i r s o) := pk_t _ (by fr_) h
theorem answer_t (r) (h14 : (g x 14).toNat ≤ 3) (h : Tame K x o) : Tame K x (answer x r o) := go_t h14 (reg_t _ h14 (by decide) h)
theorem told_t (h14 : (g x 14).toNat ≤ 3) (h : Tame K x o) : Tame K x (told x o) := go_t h14 (cp_t _ (by fr_) h)
theorem over_t (r) (h14 : (g x 14).toNat ≤ 3) (h : Tame K x o) : Tame K x (over x r o) := by
  unfold over; dsimp only; split
  · split
    · exact leave_t h
    · exact leave_t (say_t _ _ _ h)
  · rename_i q; have q' : (g x 14).toNat ≠ 0 := fun e => q (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 e)
    have hi : (g x 14 - 1).toNat ≤ 3 := by num_
    exact go_t hi (ce_t _ (by fr_) (reg_t _ hi (by decide) (reg_t _ hi (by decide) h)))
theorem begin_t {i : UInt64} (n) (hi : i.toNat ≤ 3) (h : Tame K x o) : Tame K x (begin' x i n o) := by
  unfold begin'; refine go_t hi (ce_t _ (by fr_) ?_)
  refine reg_t _ hi (by decide) (reg_t _ hi (by decide) (reg_t _ hi (by decide) (reg_t _ hi (by decide) (reg_t _ hi (by decide) (reg_t _ hi (by decide) (reg_t _ hi (by decide) (reg_t _ hi (by decide) ?_)))))))
  exact pk_t _ (by fr_) (zer_t (by fr_) (cp_t _ (by fr_) (cp_t _ (by fr_) h)))
theorem child_t (h14 : (g x 14).toNat ≤ 3) (h : Tame K x o) : Tame K x (child x o) := by
  delta child; extract_lets i c n p q; split
  · rename_i e; simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    have hi : i.toNat < 3 := UInt64.lt_iff_toNat_lt.1 e.1.1.1.1.1.1.1.1.1; have n3 := UInt64.le_iff_toNat_le.1 e.1.1.1.1.1.1.2; have n4 := UInt64.le_iff_toNat_le.1 e.1.1.1.1.1.2; simp only [UInt64.reduceToNat] at n3 n4
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have m1 : (mEM x (i + 1)).toNat = 0x2000000 + (i.toNat + 1) * 0x4000000 := by unfold mEM; rw [UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    have m2 : (mEM x (i + 1) + 0x200000).toNat = 0x2200000 + (i.toNat + 1) * 0x4000000 := by rw [UInt64.toNat_add, m1]; simp only [UInt64.reduceToNat]; omega
    have b1 : (pRC x (i + 1) + 1024).toNat = 0x1330400 + 2048 * (i.toNat + 1) := by unfold pRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    have a2 : (pRC x (i + 1) + 1296).toNat = 0x1330510 + 2048 * (i.toNat + 1) := by unfold pRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    refine begin_t _ (by omega) (pk_t _ (by rw [a2]; unfold Free; omega) <| cp_t _ ?_ (cp_t _ ?_ (cp_t _ ?_ (zer_t ?_ h))))
    · rw [b1]; simp only [UInt64.reduceToNat]; unfold Free; omega
    · rw [m2]; unfold Free; omega
    · rw [m1]; unfold Free; omega
    · rw [m1]; simp only [UInt64.reduceToNat]; unfold Free; omega
  · exact answer_t _ h14 h
theorem take_t (h : Tame K x o) : Tame K x (take x o) := by unfold take; dsimp only; have := slot (g x 29); split; exact h; exact ce_t _ (by fr_) (ce_t _ (by fr_) h)
theorem gives_t (k : UInt64) (h14 : (g x 14).toNat ≤ 3) (h : Tame K x o) : Tame K x (hand x k o) := by
  unfold hand reg; exact go_t h14 (pk_t _ (by fr_) (pk_t _ (by fr_) (ce_t _ (by fr_) h)))
theorem waits_t (h14 : (g x 14).toNat ≤ 3) (h : Tame K x o) : Tame K x (waits x o) := by
  unfold waits; dsimp only; split
  · exact answer_t _ h14 h
  split
  · exact answer_t _ h14 h
  split
  · have := slot (g x 31); exact gives_t _ h14 (ce_t _ (by fr_) (ce_t _ (by fr_) (take_t h)))
  split
  · exact gives_t _ h14 h
  split
  · exact answer_t _ h14 (ce_t _ (by fr_) h)
  · exact nxt_t _ _ (by decide) (else_t (by decide) (ce_t _ (by fr_) h))
theorem asks_t (h14 : (g x 14).toNat ≤ 3) (hk : (rights' x).within K) (h : Tame K x o) : Tame K x (asks x o) := by
  unfold asks; dsimp only; split
  · exact over_t _ h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at c; have p := spot_in h14 c.1; simp only [UInt64.reduceToNat] at p
      exact told_t h14 (cp_t _ (by unfold Free; simp only [UInt64.reduceToNat, Nat.reduceMod]; omega) (fetch_t (Sandbox.may_part _ _ _ hk.1 (may_of 9 _ _ _ _ c.2)) h))
    · exact answer_t _ h14 h
  split
  · split
    · exact told_t h14 (store_t _ (cp_t _ (by fr_) h))
    · exact answer_t _ h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact answer_t _ h14 (raw_t _ _ (by simpa using UInt64.le_iff_toNat_le.1 c.2) h)
    · exact answer_t _ h14 h
  split
  · split
    · exact nxt_t _ _ (by decide) (cp_t _ (by fr_) h)
    · exact answer_t _ h14 h
  split
  · split
    · exact answer_t _ h14 h
    · exact told_t h14 (else_t (by decide) h)
  · exact answer_t _ h14 h
theorem left_t (h14 : (g x 14).toNat ≤ 3) (hk : (rights' x).within K) (h : Tame K x o) : Tame K x (left x o) := by
  have q : Tame K x (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) := by
    split
    · exact ce_t _ (by fr_) (ce_t _ (by fr_) h)
    · exact h
  unfold left; dsimp only; split
  · exact halt_t h
  split
  · exact go_t h14 h
  split
  · exact over_t _ h14 (say_t _ _ _ h)
  split
  · apply quit_t; split
    · exact q
    · exact else_t (by decide) q
  split
  · exact nxt_t _ _ (by decide) (else_t (by decide) (else_t (by decide) q))
  split
  · exact nxt_t _ _ (by decide) (else_t (by decide) (ce_t _ (by fr_) (ce_t _ (by fr_) q)))
  · exact asks_t h14 hk q
theorem resume_t (h14 : (g x 14).toNat ≤ 3) (h : Tame K x o) : Tame K x (resume x o) := by
  unfold resume; split
  · exact quit_t _ h
  · exact go_t h14 (take_t h)
theorem m_8 (h : (g x 4).toNat = (8 : UInt64).toNat) : m x = (left x []) := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_pos (show ((8 : UInt64) == 8) = true by decide)]
theorem m_11 (h : (g x 4).toNat = (11 : UInt64).toNat) : m x = (resume x []) := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((11 : UInt64) == 8) = true by decide), if_pos (show ((11 : UInt64) == 11) = true by decide)]
theorem m_12 (h : (g x 4).toNat = (12 : UInt64).toNat) : m x = (if g x 2 / 65536 == 3 then quit x 9 [] else if rg x 0 == 6 then waits x [] else asks x (take x [])) := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((12 : UInt64) == 8) = true by decide), if_neg (show ¬ ((12 : UInt64) == 11) = true by decide), if_pos (show ((12 : UInt64) == 12) = true by decide)]
theorem m_10 (h : (g x 4).toNat = (10 : UInt64).toNat) : m x = (child x []) := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((10 : UInt64) == 8) = true by decide), if_neg (show ¬ ((10 : UInt64) == 11) = true by decide), if_neg (show ¬ ((10 : UInt64) == 12) = true by decide), if_pos (show ((10 : UInt64) == 10) = true by decide)]
theorem m_19 (h : (g x 4).toNat = (19 : UInt64).toNat) : m x = (settled x []) := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((19 : UInt64) == 8) = true by decide), if_neg (show ¬ ((19 : UInt64) == 11) = true by decide), if_neg (show ¬ ((19 : UInt64) == 12) = true by decide), if_neg (show ¬ ((19 : UInt64) == 10) = true by decide), if_neg (show ¬ ((19 : UInt64) == 3) = true by decide), if_neg (show ¬ ((19 : UInt64) == 4) = true by decide), if_neg (show ¬ ((19 : UInt64) == 6) = true by decide), if_neg (show ¬ ((19 : UInt64) == 5) = true by decide), if_neg (show ¬ ((19 : UInt64) == 7) = true by decide), if_neg (show ¬ ((19 : UInt64) == 9) = true by decide), if_neg (show ¬ ((19 : UInt64) == 0) = true by decide), if_neg (show ¬ ((19 : UInt64) == 15) = true by decide), if_neg (show ¬ ((19 : UInt64) == 1) = true by decide), if_neg (show ¬ ((19 : UInt64) == 2) = true by decide), if_neg (show ¬ ((19 : UInt64) == 13) = true by decide), if_neg (show ¬ ((19 : UInt64) == 14) = true by decide), if_neg (show ¬ ((19 : UInt64) == 16) = true by decide), if_neg (show ¬ ((19 : UInt64) == 18) = true by decide), if_neg (show ¬ ((19 : UInt64) == 17) = true by decide), if_pos (show ((19 : UInt64) == 19) = true by decide)]
theorem run_tame (h14 : (g x 14).toNat ≤ 3) (h : running (g x 4).toNat) (hk : (g x 4).toNat ≠ 11 → (g x 4).toNat ≠ 19 → (rights' x).within K) : Tame K x (m x) := by
  rcases h with f | f | f | f | f
  · rw [m_8 f]; exact left_t h14 (hk (by omega) (by omega)) (nil_t x)
  · rw [m_10 f]; exact child_t h14 (nil_t x)
  · rw [m_11 f]; exact resume_t h14 (nil_t x)
  · rw [m_12 f]; split
    · exact quit_t _ (nil_t x)
    split
    · exact waits_t h14 (nil_t x)
    · exact asks_t h14 (hk (by omega) (by omega)) (take_t (nil_t x))
  · rw [m_19 f]; exact settled_t (nil_t x)
end
/-! ## One machine: a round while a command runs -/
/-- a command runs with the rights `K` on our disk `d`: what `Good` says, and no table of a process goes beyond `K` -/
def Runs (E : Mem → Prop) (L K : Rights) (D : Nat → Nat → List UInt8) (d : Nat) (s : State) : Prop := (Good E False L D d s) ∧ (End K s)
section
variable {E : Mem → Prop} {L K : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State}
/-- what `sys` sees at 704: the table of the process that runs -/
theorem seen (R : Runs E L K D d s) (f : running (n8 s.mem (CEL + 32))) : ((g s.next 14).toNat ≤ 3) ∧ (own K (g s.next 14) s.mem) ∧ (n8 s.mem (CEL + 32) ≠ 11 → n8 s.mem (CEL + 32) ≠ 19 → (((l8 s.next 704).toNat ≤ 8) ∧ ((l8 s.next 712).toNat ≤ 8)) ∧ ((rights' s.next).within L) ∧ ((rights' s.next).within K)) := by
  obtain ⟨G, e⟩ := R; obtain ⟨_, i, hi, p, u⟩ := e.resolve_left (fun h => by unfold running at f; omega)
  have c14 : (g s.next 14).toNat = n8 s.mem (CEL + 112) := cell G 14 (by decide)
  have ei : g s.next 14 = i := UInt64.toNat_inj.1 (c14.trans p)
  refine ⟨by rw [ei]; exact hi, by rw [ei]; exact ⟨p, u⟩, fun n n' => ?_⟩
  have sh : ∀ j, j < 272 → look s.next (704 + j) = s.mem (ROW (g s.next 14).toNat + j) := by
    intro j hj; have := G.shown (192 + j) (by unfold shows; rcases f with f | f | f | f | f <;> rw [f] at n n' ⊢ <;> simp at n n' ⊢ <;> omega)
    rw [show 704 + j = 512 + (192 + j) by omega, this, c14]; congr 1; unfold ROW shows; rcases f with f | f | f | f | f <;> rw [f] at n n' ⊢ <;> simp at n n' ⊢ <;> omega
  rw [ei] at sh; obtain ⟨r1, r2⟩ := G.inv.rows _ (show i.toNat < 4 by omega); obtain ⟨_, r3⟩ := u i.toNat (by omega) (by omega)
  obtain ⟨e, f'⟩ := table_congr (fun i hi => (sh i hi).symm) r1
  have n1 : (l8 s.next 704).toNat ≤ 8 := by rw [l8_look s.next 704 (by decide)]; exact f'.1
  have n2 : (l8 s.next 712).toNat ≤ 8 := by rw [l8_look s.next 712 (by decide)]; exact f'.2
  have t := (table_look s.next 704 712 720 848 rfl rfl rfl (by decide) n1 n2).1.trans e.symm
  exact ⟨⟨n1, n2⟩, spaces_within (t ▸ r2), spaces_within (t ▸ r3)⟩
theorem runs_on (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (R : Runs E L K D d s) (f : running (n8 s.mem (CEL + 32))) : After (m s.next) s (Runs E L K D d) := by
  intro t ht; refine ⟨run_stage hE R.1 t ht, ?_⟩; revert t; show After _ _ _
  obtain ⟨h14, w, r⟩ := seen R f; have G := R.1
  have h9 : (g s.next 9).toNat = d := (cell G 9 (by decide)).trans G.inv.ours
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  have a : After [] s (I E L D d (own K (g s.next 14))) := after_nil ⟨G.inv, w⟩
  rcases f with f | f | f | f | f
  · rw [m_8 (c4.trans f)]; obtain ⟨_, r1, _⟩ := r (by omega) (by omega); exact left_o hE h14 h9 r1 a
  · rw [m_10 (c4.trans f)]; obtain ⟨n, r1, r2⟩ := r (by omega) (by omega); refine child_o hE h14 n r1 r2 (after_nil ⟨G.inv, w, fun j hj => ?_⟩)
    have := G.shown (504 + j) (by unfold shows; rw [f]; simp; omega); rw [show 1016 + j = 512 + (504 + j) by omega, this, w.1]; congr 1; unfold shows; rw [f]; simp; omega
  · rw [m_11 (c4.trans f)]; exact resume_o hE h14 a
  · rw [m_12 (c4.trans f)]; obtain ⟨_, r1, _⟩ := r (by omega) (by omega); split
    · exact quit_o h14 a
    split
    · exact waits_o hE h14 a
    · exact asks_o hE h14 h9 r1 (take_i a)
  · rw [m_19 (c4.trans f)]; exact settled_o a
end
/-! ## Two machines -/
/-- what a record does in one machine it does in the other, if both find the same memory and, for an order to read, the same block, and a process finds its page tables; a block that is written becomes the same in both, all others stay as they are -/
def Twin (k a b c : Nat) (s s' t t' : State) : Prop := s.mem = s'.mem → s.next = s'.next → ((k = 4 ∨ k = 15) → s.disk a (b + 4294967296 * c) = s'.disk a (b + 4294967296 * c)) →
  (k = 9 → ∃ (j : Nat), (j < 4) ∧ (b = TAB j) ∧ (Right s.mem j)) →
  (t.mem = t'.mem) ∧ (t.next = t'.next) ∧ (∀ (e q : Nat), s.disk e q = s'.disk e q → t.disk e q = t'.disk e q)
/-- the same records in both -/
inductive Both : List UInt8 → State → State → State → State → Prop where
  | nil (s s') : Both [] s s' s s'
  | snoc {o c s s' t t' u u'} : Both o s s' t t' → c.length = 16 → Obey (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t u → Obey (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t' u' →
      Twin (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t t' u u' → Both (o ++ c) s s' u u'
theorem both_exec {o s s' t t'} (h : Both o s s' t t') : (Exec o s t) ∧ (Exec o s' t') := by
  induction h with
  | nil => exact ⟨.nil _, .nil _⟩
  | snoc _ l a b _ ih => exact ⟨.snoc ih.1 l a, .snoc ih.2 l b⟩
/-- the same memory and the same input; the disks agree in each block that `K` allows to read on disk `d` -/
def Alike (K : Rights) (d : Nat) (s s' : State) : Prop := (s.mem = s'.mem) ∧ (s.next = s'.next) ∧ (∀ (q : Nat), Sandbox.may K.read q → s.disk (d % 4294967296) q = s'.disk (d % 4294967296) q)
theorem both_snoc {o : List UInt8} {r : Rec} {s s' u u' : State} (h : Both (o ++ enc r) s s' u u') : ∃ t t', (Both o s s' t t') ∧ (Obey (field (enc r) 0 3) (field (enc r) 0 0) (field (enc r) 0 1) (field (enc r) 0 2) t u) ∧ (Twin (field (enc r) 0 3) (field (enc r) 0 0) (field (enc r) 0 1) (field (enc r) 0 2) t t' u u') := by
  generalize e : o ++ enc r = w at h; cases h with
  | nil => have := congrArg List.length e; rw [List.length_append, enc_length] at this; simp at this
  | snoc h1 h2 h4 _ h3 => obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [enc_length, h2]); subst e1; subst e2; exact ⟨_, _, h1, h4, h3⟩
/-- a fit record leaves the page tables alone -/
theorem extra_kept {K : Rights} {x : List UInt8} {r : Rec} {t u : State} (hk : r.1.toNat < 256) (f : Fit K x r) (w : ∀ (j : Nat), j < 4 → Right t.mem j) (g : Obey r.1.toNat (r.2.1.toNat % 4294967296) (r.2.2.1.toNat % 4294967296) (r.2.2.2.toNat % 4294967296) t u) : ∀ (i : Nat), Extra i → u.mem i = t.mem i := by
  intro i hi; obtain ⟨_, f1, f2, f3, f4, f13⟩ := f; obtain ⟨k, a, b, c⟩ := r; dsimp only at *
  have up : ∀ (q : UInt64), k.toNat = q.toNat → k = q := fun q e => UInt64.toNat_inj.1 e
  unfold Free at f1 f2 f3; unfold Extra at hi
  rcases g with ⟨e, _, _, h, _⟩ | ⟨e, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨e, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨e, _, _, h⟩ | ⟨e, _, _, h⟩
  · have := f1 (up 1 e); exact h i (by omega)
  · have := f2 (up 2 e); exact h i (by omega)
  · rw [h]
  · exact h i (by omega) (by unfold CEL; omega)
  · exact h i (by unfold BLK; omega)
  · exact h i (by unfold CEL; omega)
  · exact h i (by unfold CEL; omega)
  · rw [h]
  · exact absurd (up 13 e) f13
  · exact h i (by unfold CEL; omega)
  · exact h i (by unfold BLK; omega) (by unfold CEL; omega)
  · obtain ⟨j, hj, e1, e2⟩ := f4 (up 9 e); exact h j hj e2 (w j hj) i (by rw [e1]; unfold PRC; omega) (by unfold MEM; omega)
  · obtain ⟨_, e8⟩ := f3 (up 11 e); exact (h e8).1 i (by omega)
theorem right_last {m m' : Mem} {j : Nat} (hj : j < 4) (h : ∀ (i : Nat), Extra i → m' i = m i) (r : Right m j) : Right m' j := by
  have e7 : n8 m' (CEL + 56) = n8 m (CEL + 56) := n8_same fun i h1 h2 => h i (by unfold Extra; unfold CEL at h1 h2; omega)
  have e8 : real m' = real m := by unfold real; rw [n8_same (m := m) fun i h1 h2 => h i (by unfold Extra; unfold CEL at h1 h2; omega)]
  unfold Right Gated; rw [e7, e8]; exact ⟨r.1, r.2.1, fun k hk => by rw [h _ (by unfold Extra TAB; omega)]; exact r.2.2.1 k hk, r.2.2.2.1, eg_last m m' h r.2.2.2.2⟩
theorem records_alike {K : Rights} {d : Nat} {s s' : State} {x : List UInt8} (h9 : (g x 9).toNat = d) (h : Alike K d s s') (w0 : ∀ (j : Nat), j < 4 → Right s.mem j) (n : Nat) : ∀ (l : List Rec) (t t' : State), l.length = n → (∀ r ∈ l, (r.1.toNat < 256) ∧ (Fit K x r)) → Both (l.flatMap enc) s s' t t' → (Alike K d t t') ∧ (∀ (j : Nat), j < 4 → Right t.mem j) := by
  induction n with
  | zero =>
    intro l t t' hl _ b; have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this; generalize e : ([] : List Rec).flatMap enc = w at b; cases b with
    | nil => exact ⟨h, w0⟩
    | snoc _ h2 _ _ _ => have := congrArg List.length e; rw [List.length_append, h2] at this; simp at this
  | succ n ih =>
    intro l u u' hl hr bo
    obtain ⟨l', r, rfl⟩ : ∃ l' r, l = l' ++ [r] := ⟨l.dropLast, l.getLast (by intro e; subst e; simp at hl), (List.dropLast_concat_getLast _).symm⟩
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at bo; obtain ⟨t, t', b1, ob, w⟩ := both_snoc bo
    obtain ⟨⟨a1, a2, a3⟩, wt⟩ := ih l' t t' (by simpa using hl) (fun q hq => hr q (List.mem_append_left _ hq)) b1
    obtain ⟨hk1, fit⟩ := hr r (by simp); obtain ⟨k, a, b, c⟩ := r; obtain ⟨e1, e2, e3, e4⟩ := field_enc k a b c; rw [e1, e2, e3, e4] at w ob; dsimp only at hk1
    rw [Nat.mod_eq_of_lt (show k.toNat < 4294967296 by omega)] at w ob
    obtain ⟨z1, z2, z3⟩ := w a1 a2 (fun q => by
      obtain ⟨p1, p2, p3⟩ := fit.1 (q.imp (fun e => UInt64.toNat_inj.1 e) (fun e => UInt64.toNat_inj.1 e)); dsimp only at p1 p2 p3
      rw [p1, h9, p2]; have : b.toNat % 4294967296 + 4294967296 * ((b >>> 32).toNat % 4294967296) = b.toNat := by
        rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := b.toNat_lt; omega
      rw [this]; exact a3 _ p3) (fun e => by obtain ⟨j, hj, _, p⟩ := fit.2.2.2.2.1 (UInt64.toNat_inj.1 e); exact ⟨j, hj, p, wt j hj⟩)
    exact ⟨⟨z1, z2, fun q hq => z3 _ _ (a3 q hq)⟩, fun j hj => right_last hj (extra_kept hk1 fit wt ob) (wt j hj)⟩
/-- the two machines go on together, round after round, as long as the command runs -/
inductive Together (s s' : State) : State → State → Prop where
  | none : Together s s' s s'
  | more {t t' u u'} : Together s s' t t' → running (n8 t.mem (CEL + 32)) → Both (m t.next) t t' u u' → Together s s' u u'
/-- **Nothing that a program learns depends on a block that the command may not read**: from any moment on at which a command runs, the two machines have the same memory after every round, up to the prompt. -/
theorem blind {E : Mem → Prop} {L K : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s s' t t' : State} (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j)
    (R : Runs E L K D d s) (a : Alike K d s s') (h : Together s s' t t') : (Alike K d t t') ∧ (Runs E L K D d t) := by
  induction h with
  | none => exact ⟨a, R⟩
  | @more t t' u u' _ f b ih =>
    obtain ⟨a, R⟩ := ih; have G := R.1; obtain ⟨h14, _, r⟩ := seen R f
    have c4 : (g t.next 4).toNat = n8 t.mem (CEL + 32) := cell G 4 (by decide)
    obtain ⟨l, e, hl⟩ := run_tame (K := K) (x := t.next) h14 (by rw [c4]; exact f) (fun n n' => (r (by rw [← c4]; exact n) (by rw [← c4]; exact n')).2.2)
    refine ⟨(records_alike ((cell G 9 (by decide)).trans G.inv.ours) a (hE _ G.inv.more) l.length l u u' rfl hl (by rw [← e]; exact b)).1, runs_on hE R f u (both_exec b).1⟩
/-! ## From the line that was typed to the first step of the program: the table of process 0 is what was typed -/
theorem m_5 {x : List UInt8} (h : (g x 4).toNat = (5 : UInt64).toNat) : m x = fat x [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((5 : UInt64) == 8) = true by decide), if_neg (show ¬ ((5 : UInt64) == 11) = true by decide), if_neg (show ¬ ((5 : UInt64) == 12) = true by decide), if_neg (show ¬ ((5 : UInt64) == 10) = true by decide), if_neg (show ¬ ((5 : UInt64) == 3) = true by decide), if_neg (show ¬ ((5 : UInt64) == 4) = true by decide), if_neg (show ¬ ((5 : UInt64) == 6) = true by decide), if_pos (show ((5 : UInt64) == 5) = true by decide)]
theorem m_7 {x : List UInt8} (h : (g x 4).toNat = (7 : UInt64).toNat) : m x = more x [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((7 : UInt64) == 8) = true by decide), if_neg (show ¬ ((7 : UInt64) == 11) = true by decide), if_neg (show ¬ ((7 : UInt64) == 12) = true by decide), if_neg (show ¬ ((7 : UInt64) == 10) = true by decide), if_neg (show ¬ ((7 : UInt64) == 3) = true by decide), if_neg (show ¬ ((7 : UInt64) == 4) = true by decide), if_neg (show ¬ ((7 : UInt64) == 6) = true by decide), if_neg (show ¬ ((7 : UInt64) == 5) = true by decide), if_pos (show ((7 : UInt64) == 7) = true by decide)]
theorem m_9 {x : List UInt8} (h : (g x 4).toNat = (9 : UInt64).toNat) : m x = program x [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((9 : UInt64) == 8) = true by decide), if_neg (show ¬ ((9 : UInt64) == 11) = true by decide), if_neg (show ¬ ((9 : UInt64) == 12) = true by decide), if_neg (show ¬ ((9 : UInt64) == 10) = true by decide), if_neg (show ¬ ((9 : UInt64) == 3) = true by decide), if_neg (show ¬ ((9 : UInt64) == 4) = true by decide), if_neg (show ¬ ((9 : UInt64) == 6) = true by decide), if_neg (show ¬ ((9 : UInt64) == 5) = true by decide), if_neg (show ¬ ((9 : UInt64) == 7) = true by decide), if_pos (show ((9 : UInt64) == 9) = true by decide)]
theorem m_17 {x : List UInt8} (h : (g x 4).toNat = (17 : UInt64).toNat) : m x = grant x [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((17 : UInt64) == 8) = true by decide), if_neg (show ¬ ((17 : UInt64) == 11) = true by decide), if_neg (show ¬ ((17 : UInt64) == 12) = true by decide), if_neg (show ¬ ((17 : UInt64) == 10) = true by decide), if_neg (show ¬ ((17 : UInt64) == 3) = true by decide), if_neg (show ¬ ((17 : UInt64) == 4) = true by decide), if_neg (show ¬ ((17 : UInt64) == 6) = true by decide), if_neg (show ¬ ((17 : UInt64) == 5) = true by decide), if_neg (show ¬ ((17 : UInt64) == 7) = true by decide), if_neg (show ¬ ((17 : UInt64) == 9) = true by decide), if_neg (show ¬ ((17 : UInt64) == 0) = true by decide), if_neg (show ¬ ((17 : UInt64) == 15) = true by decide), if_neg (show ¬ ((17 : UInt64) == 1) = true by decide), if_neg (show ¬ ((17 : UInt64) == 2) = true by decide), if_neg (show ¬ ((17 : UInt64) == 13) = true by decide), if_neg (show ¬ ((17 : UInt64) == 14) = true by decide), if_neg (show ¬ ((17 : UInt64) == 16) = true by decide), if_neg (show ¬ ((17 : UInt64) == 18) = true by decide), if_pos (show ((17 : UInt64) == 17) = true by decide)]
/-- the program is being loaded with the rights `K`, or the prompt is back -/
def finding (f : Nat) : Prop := f = 5 ∨ f = 7 ∨ f = 9
def Loads (K : Rights) (t : State) : Prop := (n8 t.mem (CEL + 32) = 3) ∨ ((finding (n8 t.mem (CEL + 32))) ∧ (under K 0 t.mem))
section
variable {E : Mem → Prop} {L K : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8} {P : Mem → Prop}
theorem prompt_l (h : After o s (I E L D d P)) : After (prompt x o) s (Loads K) := by
  unfold prompt; exact after_mono (nxt_p (Z := True) (r5_a (ce_ (say_a (any (clean_a h)))) (by st_)) (by decide) (by decide) (fun _ => rfl) (fun _ => trivial)) fun t h => Or.inl h.2
theorem bad_l {k : UInt64} (h : After o s (I E L D d P)) : After (bad x k o) s (Loads K) := by unfold bad; exact prompt_l (say_a (any h))
theorem nxt_l {f a n : UInt64} (hf : finding f.toNat) (hn : n.toNat ≤ 16777216) (h : After o s (I E L D d (under K 0))) : After (nxt x f a n o) s (Loads K) := by
  have lt : f.toNat < 4294967296 := by unfold finding at hf; omega
  have k1 : After (ce x 4 f o) s (I E L D d (fun m => (under K 0 m) ∧ (n8 m (CEL + 32) = f.toNat))) := fun t ht => ⟨((co_ h : After (ce x 4 f o) s (I E L D d (under K 0))) t ht).1, ((co_ h : After (ce x 4 f o) s (I E L D d (under K 0))) t ht).2, (pk_new (x := x) (a := cEL x + 8 * 4) (v := f) h (by num_) t ht).2⟩
  have st : ∀ b n : Nat, b + n ≤ 0x1200000 → Still (fun m => (under K 0 m) ∧ (n8 m (CEL + 32) = f.toNat)) b n := fun b n c m m' e ⟨p, q⟩ => ⟨still_under (by unfold Off; omega) m m' e p, by rw [n8_same (m := m) fun j h1 h2 => e j (by unfold CEL at h1; omega)]; exact q⟩
  have k : After (cp x a 512 n (cp x (cEL x) 0 512 (ce x 4 f o))) s (I E L D d (fun m => (under K 0 m) ∧ (n8 m (CEL + 32) = f.toNat))) := cp_a (cp_a k1 (by num_) (st _ _ (by num_))) (by num_) (st _ _ (by num_))
  unfold nxt run; refine after_rcd k fun t u ⟨_, p, q⟩ g => Or.inr ?_; simp [Obey] at g; rw [g.2.1]; exact ⟨by rw [q]; exact hf, p⟩
theorem ask_l {n : UInt64} (hn : n.toNat ≤ 1000516) (h : After o s (I E L D d (under K 0))) : After (ask x n o) s (Loads K) := by unfold ask; exact nxt_l (by unfold finding; decide) (by decide) (ro_ (yo_ (co_ h)))
theorem empty_u (h : After o s (I E L D d (under K 0))) : After (empty x o) s (I E L D d (under K 0)) := empty_ind (P := fun o => After o s (I E L D d (under K 0))) (fun _ _ _ h => r12_a h (by so_)) h
theorem early_u (h : After o s (I E L D d (under K 0))) : After (early x o) s (I E L D d (under K 0)) := by
  unfold early; split
  · exact empty_u h
  · refine empty_u ?_; unfold say; exact r8_a (ro_ (po_ (po_ h)))
theorem fat_l (h1 : (g x 1).toNat ≤ 16777216) (h : After o s (I E L D d (under K 0))) : After (fat x o) s (Loads K) := by
  unfold fat; dsimp only; split
  · exact bad_l h
  split
  · split
    · exact bad_l h
    · exact nxt_l (by unfold finding; decide) (by decide) (r4_a (co_ h) (by so_))
  split
  · exact bad_l h
  split
  · exact bad_l h
  · exact nxt_l (by unfold finding; decide) h1 (empty_u h)
theorem more_l (h : After o s (I E L D d (under K 0))) : After (more x o) s (Loads K) := by
  unfold more; dsimp only; split
  · exact bad_l h
  split
  · exact halt_a h
  · rename_i q; have q' : (g x 20).toNat ≤ 1000000 := by rw [UInt64.lt_iff_toNat_lt] at q; simp only [UInt64.reduceToNat] at q; omega
    exact ask_l (by num_) (yo_ (po_ h))
theorem file_l (n : Nat) : ∀ (p q j a e : UInt64) (o : List UInt8), 0x2000000 ≤ a.toNat → e.toNat ≤ 0x2100000 → After o s (I E L D d (under K 0)) → After (file n x p q j a e o) s (I E L D d (under K 0)) := by
  induction n with
  | zero => intro p q j a e o _ _ h; unfold file; exact h
  | succ n ih =>
    intro p q j a e o ha he h; unfold file; split
    · rename_i c; have c' := UInt64.lt_iff_toNat_lt.1 c; split
      · exact ih _ _ _ _ _ _ ha he h
      · have l : (if e - a < 512 then e - a else (512 : UInt64)).toNat ≤ 512 := by
          split
          · rename_i q; have := UInt64.lt_iff_toNat_lt.1 q; simp only [UInt64.reduceToNat] at this; omega
          · decide
        exact ih _ _ _ _ _ _ (by num_) he (cp_a (r4_a h (by so_)) (by unfold Clear; omega) (still_under (by unfold Off; omega)))
    · exact h
theorem program_l (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (h : After o s (I E L D d (under K 0))) : After (program x o) s (End K) := by
  unfold program; split
  · exact halt_a h
  · rename_i q; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at q; obtain ⟨q1, q2⟩ := q
    exact begin_o hE (by decide) (show After _ s (I E L D d (under K 0)) from co_ (co_ (yo_ (file_l _ _ _ _ _ _ _ (by num_) (by num_) (zo_ (early_u h))))))
end
section
variable {E : Mem → Prop} {L K : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State}
/-- **what was typed becomes the table of process 0**: the question for the file goes out with it, or the prompt comes back -/
theorem typed_rights (G : Good E False L D d s) (f : n8 s.mem (CEL + 32) = 17) : After (m s.next) s (Loads (typed s.next)) := by
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  have sh : ∀ j, j < 544 → look s.next (512 + j) = s.mem (NEW + j) := by intro j hj; rw [G.shown j (by unfold shows; rw [f]; simp; omega)]; unfold shows; rw [f]; simp
  have a : After [] s (I E L D d (fun m => ∀ j, j < 272 → m (NEW + j) = look s.next (512 + j))) := after_nil ⟨G.inv, fun j hj => (sh j (by omega)).symm⟩
  rw [m_17 (c4.trans f)]; unfold grant; split; split
  · rename_i e _; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e; obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    have n1 := UInt64.le_iff_toNat_le.1 e1; have n2 := UInt64.le_iff_toNat_le.1 e2; simp only [UInt64.reduceToNat] at n1 n2
    obtain ⟨t1, t2⟩ := table_look s.next 512 520 528 656 rfl rfl rfl (by decide) n1 n2
    have tl : ∀ i, i < 272 → s.mem (LIM + i) = look s.next (784 + i) := by intro i hi; rw [show 784 + i = 512 + (272 + i) by omega, sh _ (by omega)]; congr 1; unfold LIM NEW; omega
    obtain ⟨u1, u2⟩ := table_congr tl G.inv.limit.2
    have k1 : (l8 s.next 784).toNat ≤ 8 := by rw [l8_look s.next 784 (by decide)]; exact u2.1
    have k2 : (l8 s.next 792).toNat ≤ 8 := by rw [l8_look s.next 792 (by decide)]; exact u2.2
    have hl : limit s.next = L := by unfold limit; rw [(table_look s.next 784 792 800 928 rfl rfl rfl (by decide) k1 k2).1]; exact u1.symm.trans G.inv.limit.1
    have hw : (typed s.next).within L := by rw [← hl]; exact ⟨(part_iff 9 s.next 800 (l8 s.next 784) 528 (l8 s.next 512) (by omega) (by omega)).1 e3, (part_iff 9 s.next 928 (l8 s.next 792) 656 (l8 s.next 520) (by omega) (by omega)).1 e4⟩
    refine ask_l (E := E) (L := L) (D := D) (d := d) (by decide) (pk_a (P := under (typed s.next) 0) ?_ (by num_) (still_under (by unfold Off; num_)))
    refine fun t ht => ⟨(row_a 0 (by omega) (show (pRC s.next 0 + 1024).toNat = ROW 0 from rfl) a (fun m hm => ?_) t ht).1, ?_⟩
    · have a1 : (nEW s.next).toNat % 4294967296 = NEW := rfl
      rw [a1]; obtain ⟨f1, f2⟩ := from_input hm t2; refine ⟨f2, ?_⟩; rw [f1]; unfold typed at hw; rw [t1] at hw; exact hw
    · revert t; refine after_rcd a fun t u ⟨_, r⟩ g => ?_
      rw [show (pRC s.next 0 + 1024).toNat % 4294967296 = ROW 0 from rfl, show (nEW s.next).toNat % 4294967296 = NEW from rfl] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
      intro j hj _; have : j = 0 := by omega
      subst this; obtain ⟨f1, f2⟩ := from_input (fun j hj => (g4 j hj).trans (r j hj)) t2; refine ⟨f2, ?_⟩; rw [f1]; unfold typed; rw [t1]; exact ⟨Sandbox.part_self _, Sandbox.part_self _⟩
  · exact prompt_l (say_a (any a))
  · exact bad_l a
/-- the file is looked for, round after round: the table stays -/
theorem loading (G : Good E False L D d s) (f : n8 s.mem (CEL + 32) = 5 ∨ n8 s.mem (CEL + 32) = 7) (h : Loads K s) : After (m s.next) s (Loads K) := by
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  have a : After [] s (I E L D d (under K 0)) := after_nil ⟨G.inv, (h.resolve_left (by omega)).2⟩
  rcases f with f | f
  · rw [m_5 (c4.trans f)]; exact fat_l (by rw [cell G 1 (by decide)]; exact G.inv.long) a
  · rw [m_7 (c4.trans f)]; exact more_l a
/-- the file is there: the command runs, with the rights `K` -/
theorem run_begins (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (G : Good E False L D d s) (f : n8 s.mem (CEL + 32) = 9) (h : Loads K s) : After (m s.next) s (Runs E L K D d) := by
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  intro t ht; refine ⟨run_stage hE G t ht, ?_⟩; rw [m_9 (c4.trans f)] at ht; exact program_l hE (after_nil ⟨G.inv, (h.resolve_left (by omega)).2⟩) t ht
end
end Sys
