-- SPDX-License-Identifier: GPL-2.0-only
import Sized
import Loading
/-! # From Enter to the first step of the program: only records that the base takes
The same as proofs/Sized.lean for the rounds 3 (the key is Enter), 4, 6, 17, 5, 7 and 9. In each of them `sys` stops the machine (record 7) if a number in its cells is impossible, or the disk is another one than before. So here each has a hypothesis that says the numbers are possible; `again`, which looks at the disk, has as hypothesis that it goes on. Here `sys` reads blocks of its own (record 4): `Sized True`. -/
set_option autoImplicit false
namespace Sys
namespace Takes
section
variable {x o : List UInt8} {z : Nat}
theorem load_z (s : UInt64) (h : Sized True x z o) : Sized True x z (load x s o) :=
  rcd_z ⟨⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, fun _ => trivial⟩, zn_, zn_, zn_, zn_, fun _ => rfl, zn_, zn_⟩ h
theorem bad_z {L : Prop} (k : UInt64) (h : Sized L x z o) : Sized L x z (bad x k o) := prompt_z (say_z _ _ _ h)
/-- `nxt` with more bytes to see -/
theorem nxt_long {L : Prop} (f : UInt64) {a n : UInt64} (ha : (512 + n.toNat ≤ a.toNat) ∧ (a.toNat + n.toNat ≤ 0x12000000)) (hn : 512 + n.toNat ≤ 1048576) (h : Sized L x z o) : Sized L x z (nxt x f a n o) :=
  run_z (by decide) (by num_) (cp_z (by unfold Copies; simp only [UInt64.reduceToNat]; omega) (cp_z (by unfold Copies cEL; decide) (ce_z _ (by decide) h)))
theorem ask_z {L : Prop} {n : UInt64} (hn : n.toNat ≤ 1048576) (h : Sized L x z o) : Sized L x z (ask x n o) :=
  nxt_z _ (by num_) (by decide) (run_z (by decide) hn (cp_z (by unfold Copies; num_) (ce_z _ (by decide) h)))
/-- state 3, and the key is Enter: the line goes to the program `words` -/
theorem enter_z {L : Prop} (k : g x 2 = 13) (h0 : g x 12 ≠ 0) (h1 : (g x 12).toNat ≤ 200) (h : Sized L x z o) : Sized L x z (key x o) := by
  unfold key; dsimp only; rw [if_pos (by rw [k]; rfl), if_neg (by simpa using h0), if_neg (by simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; omega)]
  exact nxt0_z _ (run_z (by decide) (by omega) (cp_z (by unfold Copies; num_) (raw_z _ (by num_) (by decide) (ce_z _ (by decide) h))))
/-- state 4: the words come back -/
theorem line_z (h0 : g x 1 ≠ 0) (h1 : (g x 1).toNat ≤ 256) (h : Sized True x z o) : Sized True x z (line x o) := by
  unfold line; rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; rintro (q | q); exact h0 q; omega)]
  refine nxt_z _ (by num_) (by decide) (load_z _ (cp_z (by unfold Copies; num_) (cp_z (by unfold Copies; num_) (load_z _ (ce_z _ (by decide) (cp_z (by unfold Copies; num_) (zer_z (by num_) (zer_z (by num_) h))))))))
theorem name_z {L : Prop} (p : UInt64) (h : Sized L x z o) : Sized L x z (name x p o) := by
  delta name; extract_lets e d t; split
  · exact bad_z _ h
  · exact nxt_z _ (by num_) (by decide) (ce_z _ (by decide) (ce_z _ (by decide) (ce_z _ (by decide) (ce_z _ (by decide) (pk_z _ (by num_) (pk_z _ (by num_) h))))))
theorem rights_z {L : Prop} (n : Nat) : ∀ (p r w : UInt64) (o : List UInt8), r.toNat ≤ 8 → w.toNat ≤ 8 → Sized L x z o → Sized L x z (rights n x p r w o) := by
  induction n with
  | zero => intro p r w o _ _ h; exact bad_z _ h
  | succ n ih =>
    intro p r w o hr hw h; unfold rights; extract_lets e y k a q; split
    · split
      · exact bad_z _ h
      rename_i c; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at c
      have k8 : k.toNat ≤ 8 := by show (if _ then r else w).toNat ≤ 8; split; exact hr; exact hw
      have a8 : a.toNat + 16 ≤ 0x1338110 + 160 := by
        show (nEW x + 16 + (if rd x p == 114 then 0 else 128) + 16 * k).toNat + 16 ≤ _
        split <;> num_
      have hq : Sized L x z q := pk_z _ (by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega) (pk_z _ (by omega) h)
      have kn : k.toNat ≠ 8 := fun e => c.2 (UInt64.toNat_inj.1 e)
      split
      · rename_i e; have ek : k = r := if_pos e; rw [ek] at kn
        exact ih _ _ _ _ (by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega) hw hq
      · rename_i e; have ek : k = w := if_neg e; rw [ek] at kn
        exact ih _ _ _ _ hr (by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega) hq
    · exact name_z _ (pk_z _ (by num_) (pk_z _ (by num_) h))
theorem front_z {L : Prop} (h : Sized L x z o) : Sized L x z (front x o) := by
  unfold front; split
  · exact rights_z _ _ _ _ _ (by decide) (by decide) (ce_z _ (by decide) h)
  · exact rights_z _ _ _ _ _ (by decide) (by decide) h
/-- state 6: is it still our disk; then the rights. That it is, is the hypothesis -/
theorem again_z {L : Prop} (same : again x o = front x o) (h : Sized L x z o) : Sized L x z (again x o) := by
  rw [same]; exact front_z h
/-- state 17: the rights are within the limits, or the prompt -/
theorem grant_z {L : Prop} (h : Sized L x z o) : Sized L x z (grant x o) := by
  unfold grant; split
  · split
    · exact ask_z (by decide) (cp_z (by unfold Copies; num_) h)
    · exact prompt_z (say_z _ _ _ h)
  · exact bad_z _ h
/-- state 5: what `fat` says -/
theorem fat_z (h1 : 512 + (g x 1).toNat ≤ 1048576) (h : Sized True x z o) : Sized True x z (fat x o) := by
  unfold fat; dsimp only; split
  · exact bad_z _ h
  split
  · split
    · exact bad_z _ h
    · exact nxt_z _ (by num_) (by decide) (load_z _ (ce_z _ (by decide) h))
  split
  · exact bad_z _ h
  split
  · exact bad_z _ h
  · exact nxt_long _ (by num_) h1 (empty_z h)
/-- state 7: the sector that `fat` wanted -/
theorem more_z {L : Prop} (h20 : (g x 20).toNat ≤ 1000000) (h : Sized L x z o) : Sized L x z (more x o) := by
  unfold more; dsimp only; split
  · exact bad_z _ h
  rw [if_neg (by simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; omega)]
  exact ask_z (by num_) (cp_z (by unfold Copies; num_) (pk_z _ (by num_) h))
/-- the blocks of the file: each goes to the memory of process 0 -/
theorem file_z (n : Nat) : ∀ (p s j a e : UInt64) (o : List UInt8), 0x2000000 ≤ a.toNat → e.toNat ≤ 0x2100000 → Sized True x z o → Sized True x z (file n x p s j a e o) := by
  induction n with
  | zero => intro p s j a e o _ _ h; exact h
  | succ n ih =>
    intro p s j a e o ha he h; unfold file; split
    · rename_i lt; have lt := UInt64.lt_iff_toNat_lt.1 lt
      split
      · exact ih _ _ _ _ _ _ ha he h
      · refine ih _ _ _ _ _ _ (by num_) he (cp_z ?_ (load_z _ h))
        have sub : (e - a).toNat = e.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
        have b : (bLK x).toNat = 0x1320000 := rfl
        have q : (if e - a < 512 then e - a else 512 : UInt64).toNat ≤ 512 := by
          split
          · rename_i c; have := UInt64.lt_iff_toNat_lt.1 c; simp only [UInt64.reduceToNat] at this; omega
          · decide
        unfold Copies; rw [b]; omega
    · exact h
/-- state 9: the file is known. Its blocks, its input, and it begins -/
theorem program_z (h1 : (b4 x 514).toNat ≤ 1048576) (h18 : (g x 18).toNat ≤ 256) (h19 : (g x 19).toNat ≤ 256) (h : Sized True x z o) : Sized True x (z + 1) (program x o) := by
  unfold program; rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; omega)]
  exact begin_z _ (by decide) (ce_z _ (by decide) (ce_z _ (by decide) (cp_z (by unfold Copies; num_) (file_z _ _ _ _ _ _ _ (by num_) (by num_) (zer_z (by num_) (early_z h))))))
/-! each state for itself, with an empty output before it; a process runs only in the last one -/
theorem enter_sized (f : (g x 4).toNat = 3) (k : g x 2 = 13) (h0 : g x 12 ≠ 0) (h1 : (g x 12).toNat ≤ 200) : Sized True x 0 (m x) := by rw [m_3 f]; exact enter_z k h0 h1 nil_z
theorem typed_sized (f : (g x 4).toNat = 4) (h0 : g x 1 ≠ 0) (h1 : (g x 1).toNat ≤ 256) : Sized True x 0 (m x) := by
  rw [m_4 f]; exact (line_z h0 h1 nil_z)
theorem again_sized (same : m x = front x []) : Sized True x 0 (m x) := by rw [same]; exact front_z nil_z
theorem grant_sized (f : (g x 4).toNat = 17) : Sized True x 0 (m x) := by rw [m_17 f]; exact (grant_z nil_z)
theorem fat_sized (f : (g x 4).toNat = 5) (h1 : 512 + (g x 1).toNat ≤ 1048576) : Sized True x 0 (m x) := by rw [m_5 f]; exact (fat_z h1 nil_z)
theorem more_sized (f : (g x 4).toNat = 7) (h20 : (g x 20).toNat ≤ 1000000) : Sized True x 0 (m x) := by rw [m_7 f]; exact (more_z h20 nil_z)
theorem program_sized (f : (g x 4).toNat = 9) (h1 : (b4 x 514).toNat ≤ 1048576) (h18 : (g x 18).toNat ≤ 256) (h19 : (g x 19).toNat ≤ 256) : Sized True x 1 (m x) := by rw [m_9 f]; exact program_z h1 h18 h19 nil_z
end
end Takes
end Sys
