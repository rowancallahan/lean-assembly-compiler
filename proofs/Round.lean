-- SPDX-License-Identifier: GPL-2.0-only
import Ways
/-! # One round of `drive` as a list of records, and which places it leaves alone -/
namespace Base
theorem nil_b : ([] : List UInt8) = bytes [] := rfl
theorem bytes_snoc (l : List Act) (a : Act) : bytes l ++ a.bytes = bytes (l ++ [a]) := by simp [bytes]
theorem cp_b (x : List UInt8) (a b n : UInt64) (l : List Act) : Drive.cp x a b n (bytes l) = bytes (l ++ [.cp a b n]) := by rw [cp_eq, ← bytes_snoc]; rfl
theorem pk_b (x : List UInt8) (a w : UInt64) (l : List Act) : Drive.pk x a w (bytes l) = bytes (l ++ [.pk a w]) := by rw [pk_eq, ← bytes_snoc]; rfl
theorem ce_b (x : List UInt8) (i w : UInt64) (l : List Act) : Drive.ce x i w (bytes l) = bytes (l ++ [.ce i w]) := by rw [ce_eq, ← bytes_snoc]; rfl
theorem run_b (x : List UInt8) (p n : UInt64) (l : List Act) : Drive.run x p n (bytes l) = bytes (l ++ [.prog p n]) := by rw [run_eq, ← bytes_snoc]; rfl
theorem load_b (x : List UInt8) (d s n : UInt64) (l : List Act) : Drive.rcd x 4 d s n (bytes l) = bytes (l ++ [.load d s n]) := by rw [rcd_eq, ← bytes_snoc]; rfl
theorem draw_b (x : List UInt8) (z a y n : UInt64) (l : List Act) : Drive.rcd x (6 + 256 * z) a y n (bytes l) = bytes (l ++ [.draw z a y n]) := by rw [rcd_eq, ← bytes_snoc]; rfl
/-- the memory at each place that no record touches is as it was -/
def Act.touch : Act → Nat → Prop
  | .cp _ b n, i => low b ≤ i ∧ i < low b + low n | .pk a _, i => low a ≤ i ∧ i < low a + 8
  | .ce .., i => CELLS ≤ i ∧ i < CELLS + 384 | .prog .., i => OUT ≤ i ∧ i < OUT + 2097152 ∨ CELLS ≤ i ∧ i < CELLS + 384
  | .load .., i => SEC ≤ i ∧ i < SEC + 65536 ∨ CELLS ≤ i ∧ i < CELLS + 384 | .draw .., _ => False
theorem write_off (w : Mem) (a : Nat) (l : List UInt8) (i : Nat) (h : ¬(a ≤ i ∧ i < a + l.length)) : write w a l i = w i := by rw [write, if_neg h]
theorem act_keeps {O W} (hS : Short O) (a : Act) (hf : a.fine O W) (hw : a.was) (i : Nat) (h : ¬a.touch i) : (a.on O W).1 i = W.1 i := by
  cases a with
  | cp a b n => exact write_off _ _ _ _ (by rw [slice_len]; exact h)
  | pk a w => exact write_off _ _ _ _ h
  | ce j w => simp only [Act.touch] at h; have : j.toNat < 48 := hf; exact write_off _ _ _ _ (by rw [word_len]; omega)
  | prog p n =>
    simp only [Act.touch] at h; simp only [Act.on]
    cases q : O.program (low p) (slice W.1 0 (low n)) with
    | none =>
      unfold after; dsimp only; rw [cell_eq _ _ _ (by decide), cell_eq _ _ _ (by decide), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
    | some l =>
      have := hS _ _ _ q
      unfold after; dsimp only; rw [cell_eq _ _ _ (by omega), cell_eq _ _ _ (by decide), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by omega)]
  | load d s n =>
    simp only [Act.touch] at h; simp only [Act.on]; have hw : low n ≤ 65536 := hw
    split
    · exact write_off _ _ _ _ (by rw [word_len]; omega)
    · rename_i l q; have := hf l q; exact write_off _ _ _ _ (by omega)
  | draw => rfl
theorem effect_keeps {O} (hS : Short O) (l : List Act) : ∀ {W}, allFine O W l → (∀ a ∈ l, a.was) → ∀ i, (∀ a ∈ l, ¬a.touch i) → (effect O W l).1 i = W.1 i := by
  induction l with
  | nil => intros; rfl
  | cons a l ih =>
    intro W hf hw i h; have w := hw a (by simp)
    rw [effect, ih (hf.2 w) (fun b hb => hw b (by simp [hb])) i (fun b hb => h b (by simp [hb])), act_keeps hS a hf.1 w i (h a (by simp))]
theorem slice_congr {w w' : Mem} {a n : Nat} (h : ∀ i, a ≤ i → i < a + n → w' i = w i) : slice w' a n = slice w a n := by
  unfold slice; exact List.map_congr_left fun i hi => h _ (by omega) (by have := List.mem_range.1 hi; omega)
/-- all the records of a list were done -/
theorem run_was {O out r} (hS : Short O) (l : List Act) : ∀ {n w c d}, Holds w c → allFine O (w, c) l → obeys O n ⟨w, d⟩ (bytes l ++ r) = some out → ∀ a ∈ l, a.was := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro n w c d h hf hr b hb
    obtain ⟨w1, h1, k, hk, hr⟩ := run_act hS a h hf.1 (by rw [bytes, List.flatMap_cons, List.append_assoc] at hr; exact hr)
    rcases List.mem_cons.1 hb with q | q
    · rw [q]; exact w1
    · exact ih h1 (hf.2 w1) hr b q
end Base
