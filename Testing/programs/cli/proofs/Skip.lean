-- uses: Seg
/-- the first `k` lines, and what comes after them -/
def firstLines : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, b :: t => b :: firstLines (if b = 10 then k else k + 1) t
def dropLines : Nat → List UInt8 → List UInt8
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, b :: t => dropLines (if b = 10 then k else k + 1) t
theorem skipLines_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e k : UInt64), Seg x i e l → l.length ≤ n →
    Seg x i (skipLines n x i e k) (firstLines k.toNat l) ∧ Seg x (skipLines n x i e k) e (dropLines k.toNat l) := by
  have zero : ∀ (l) (x) (i e k : UInt64), Seg x i e l → k = 0 → Seg x i i (firstLines k.toNat l) ∧ Seg x i e (dropLines k.toNat l) := by
    intro l x i e k h q; subst q; have := h.le; simp only [UInt64.toNat_zero, firstLines, dropLines]; exact ⟨Seg.none h.1 (by omega), h⟩
  induction l with
  | nil =>
    intro n x i e k h _
    have he : ∀ k, firstLines k [] = [] ∧ dropLines k [] = [] := fun k => by cases k <;> exact ⟨rfl, rfl⟩
    have hs : skipLines n x i e k = i := by cases n <;> simp [skipLines, h.nil]
    have := h.le; rw [hs, (he _).1, (he _).2]; exact ⟨Seg.none h.1 (by omega), h⟩
  | cons b l ih =>
    intro n x i e k h hn
    obtain ⟨h1, h2, h3, h4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [skipLines]
      by_cases hk : k = 0
      · rw [if_pos (by simp [hk])]; exact zero _ _ _ _ _ h hk
      · obtain ⟨p1, p2⟩ := pred_nat k hk
        rw [if_neg (by simpa using hk), if_pos h1, h2]
        obtain ⟨g1, g2⟩ := ih n x _ e (if b.toUInt64 == 10 then k - 1 else k) h3 (by simpa using hn)
        have hm : (if b.toUInt64 == 10 then k - 1 else k).toNat = if b = 10 then k.toNat - 1 else k.toNat - 1 + 1 := by
          by_cases hb : b = 10
          · simp [hb, p1]
          · rw [if_neg (by simp [eqn, hb]), if_neg hb]; omega
        rw [hm] at g1 g2
        rw [show k.toNat = k.toNat - 1 + 1 by omega, firstLines, dropLines]
        have one : Seg x i (i + 1) [b] := by
          have := h.le; obtain ⟨j, j1, j2⟩ := Seg.append (a := [b]) (b := l) h
          have : j = i + 1 := UInt64.toNat_inj.1 (by rw [h4]; exact j1.le.1.symm)
          rw [← this]; exact j1
        exact ⟨one.join g1, g2⟩
theorem skipBytes_eq {x i e l} (k : UInt64) (h : Seg x i e l) : Seg x i (skipBytes i e k) (l.take k.toNat) ∧ Seg x (skipBytes i e k) e (l.drop k.toNat) := by
  have := h.le
  have hs : (e - i).toNat = l.length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
  rw [skipBytes]
  by_cases hk : k.toNat < l.length
  · rw [if_pos (by rw [lt64, hs]; exact hk)]
    obtain ⟨j, j1, j2⟩ := Seg.append (by rw [List.take_append_drop]; exact h : Seg x i e (l.take k.toNat ++ l.drop k.toNat))
    have h1 := j1.le; simp only [List.length_take] at h1
    have : i + k = j := UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; omega)
    rw [this]; exact ⟨j1, j2⟩
  · rw [if_neg (by rw [lt64, hs]; exact hk), List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]; exact ⟨h, Seg.none h.1 (by omega)⟩
