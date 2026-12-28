/-! A word at the front of the input block, ended by a 0 byte (`wd`). -/
section
variable (w s x : List UInt8) (h0 : 0 ∉ w) (hx : x = w ++ 0 :: s) (hl : x.length < 2 ^ 64)
include h0 hx hl
theorem word_end (i : UInt64) (hi : i.toNat ≤ w.length) : (rd x i = 0) ↔ i.toNat = w.length := by
  have hi' : i.toNat < x.length := by rw [hx]; simp; omega
  rw [rd_at x i hi', show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, u64_eq]
  subst hx
  by_cases h : i.toNat < w.length
  · rw [List.getElem_append_left h]; exact ⟨fun e => absurd (e ▸ List.getElem_mem h) h0, fun e => by omega⟩
  · have : i.toNat = w.length := by omega
    simp [this]
theorem wd_eq (n : Nat) : ∀ i : UInt64, i.toNat ≤ w.length → w.length ≤ i.toNat + n → (wd n x i).toNat = w.length := by
  have hw : w.length < x.length := by rw [hx]; simp
  induction n with
  | zero => intro i h1 h2; rw [wd]; omega
  | succ n ih =>
    intro i h1 h2
    rw [wd]
    by_cases h : i.toNat = w.length
    · rw [if_pos (by simpa using (word_end w s x h0 hx hl i h1).2 h), h]
    · rw [if_neg (by simpa using fun q => h ((word_end w s x h0 hx hl i h1).1 q))]
      have e := suc x i (by omega) hl
      exact ih _ (by omega) (by omega)
end
