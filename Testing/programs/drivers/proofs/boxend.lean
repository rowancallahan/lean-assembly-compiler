-- uses: Num Place
/-- what the entry of the supervisor records, and the longest output that is allowed -/
structure Trap where (vector error cs status length limit : Nat)
def Trap.write (t : Trap) : List UInt8 := be8 t.vector ++ be8 t.error ++ be8 t.cs ++ be8 t.status ++ be8 t.length ++ be8 t.limit
def Trap.Small (t : Trap) : Prop := t.vector < 2 ^ 64 ∧ t.error < 2 ^ 64 ∧ t.cs < 2 ^ 64 ∧ t.status < 2 ^ 64 ∧ t.length < 2 ^ 64 ∧ t.limit < 2 ^ 64
/-- the one call: interrupt 128 from ring 3 -/
def Trap.call (t : Trap) : Prop := t.vector = 128 ∧ t.cs % 4 = 3
/-- it is finished: the one call, with a status of one byte and a length that is allowed -/
def Trap.finished (t : Trap) : Prop := t.call ∧ t.status < 256 ∧ t.length ≤ t.limit ∧ t.limit < 2 ^ 32
instance (t : Trap) : Decidable t.call := inferInstanceAs (Decidable (_ ∧ _))
instance (t : Trap) : Decidable t.finished := inferInstanceAs (Decidable (_ ∧ _))
def reason (t : Trap) : UInt8 :=
  if t.call then 1 else if t.vector = 32 then 2 else if t.vector = 14 then (if t.error / 16 % 2 = 1 then 5 else if t.error / 2 % 2 = 1 then 4 else 3)
  else if t.vector = 13 then 6 else if t.vector = 6 then 7 else if t.vector = 0 then 8 else 9

/-- **The run counts as finished exactly after the one call, from ring 3, with a length that is allowed; everything else is "stopped" with its reason.** -/
theorem box_end (t : Trap) (h : t.Small) : m t.write = if t.finished then 1 :: .ofNat t.status :: [.ofNat (t.length / 2 ^ 24), .ofNat (t.length / 2 ^ 16), .ofNat (t.length / 2 ^ 8), .ofNat t.length] else [0, reason t] := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have pick : ∀ (i : UInt64) (a : Nat), i.toNat < 2 ^ 32 → a < 2 ^ 64 → (∀ j < 8, t.write.getD (i.toNat * 8 + j) 0 = (be8 a).getD j 0) → (at' t.write i).toNat = a := fun i a k l => at_nat _ i k a l
  have a0 := pick 0 _ (by decide) h0 (by intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl)
  have a1 := pick 1 _ (by decide) h1 (by intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl)
  have a2 := pick 2 _ (by decide) h2 (by intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl)
  have a3 := pick 3 _ (by decide) h3 (by intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl)
  have a4 := pick 4 _ (by decide) h4 (by intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl)
  have a5 := pick 5 _ (by decide) h5 (by intro j hj; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl)
  clear pick
  generalize t.write = x at *
  unfold m
  have c : (at' x 0 == 128 && at' x 2 % 4 == 3) = decide t.call := by
    rw [eq', eq', UInt64.toNat_mod, a0, a2, ← Bool.decide_and]; rfl
  rw [c]
  by_cases k : t.call
  · have f : (at' x 3 < 256 && at' x 4 <= at' x 5 && at' x 5 < 4294967296) = decide t.finished := by
      simp only [Trap.finished, k, true_and, lt', UInt64.le_iff_toNat_le, a3, a4, a5, UInt64.reduceToNat, ← Bool.decide_and, and_assoc]
    rw [if_pos (by simpa using k), f]
    by_cases q : t.finished
    · rw [if_pos (by simpa using q), if_pos q]
      have s : ∀ i : UInt64, i.toNat < 64 → (at' x 4 >>> i).toUInt8 = .ofNat (t.length / 2 ^ i.toNat) := fun i hi => by
        apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, a4, Nat.mod_eq_of_lt hi, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
      have e3 : (at' x 3).toUInt8 = .ofNat t.status := by apply UInt8.toNat_inj.1; simp [a3]
      have e4 : (at' x 4).toUInt8 = .ofNat t.length := by apply UInt8.toNat_inj.1; simp [a4]
      simp only [put, e3, e4, s 24 (by decide), s 16 (by decide), s 8 (by decide)]; rfl
    · rw [if_neg (by simpa using q), if_neg q, reason, if_pos k]; rfl
  · have q : ¬ t.finished := fun h => k h.1
    rw [if_neg (by simpa using k), if_neg q, reason, if_neg k]
    unfold why; simp only [eq', UInt64.toNat_mod, UInt64.toNat_div, a0, a1, UInt64.reduceToNat, decide_eq_true_eq]
    repeat' split
    all_goals rfl
/-- so no length above the limit is ever accepted -/
theorem box_limit (t : Trap) (h : t.Small) (l : List UInt8) (hm : m t.write = 1 :: l) : t.vector = 128 ∧ t.cs % 4 = 3 ∧ t.length ≤ t.limit := by
  rw [box_end t h] at hm; split at hm
  · rename_i k; exact ⟨k.1.1, k.1.2, k.2.2.1⟩
  · exact absurd (List.cons.inj hm).1 (by decide)
