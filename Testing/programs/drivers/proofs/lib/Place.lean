/-! Numbers of 8 bytes in the input, read with the program's own `at'` and `b4`. -/
/-- 8 bytes, high one first -/
def be8 (a : Nat) : List UInt8 := [.ofNat (a / 2 ^ 56), .ofNat (a / 2 ^ 48), .ofNat (a / 2 ^ 40), .ofNat (a / 2 ^ 32), .ofNat (a / 2 ^ 24), .ofNat (a / 2 ^ 16), .ofNat (a / 2 ^ 8), .ofNat a]
theorem b4_nat (x : List UInt8) (p : UInt64) (hp : p.toNat < 2 ^ 40) : (b4 x p).toNat = (x.getD p.toNat 0).toNat * 16777216 + (x.getD (p.toNat + 1) 0).toNat * 65536 + (x.getD (p.toNat + 2) 0).toNat * 256 + (x.getD (p.toNat + 3) 0).toNat := by
  have r : ∀ q : UInt64, q.toNat < 8 → (rd x (p + q)).toNat = (x.getD (p.toNat + q.toNat) 0).toNat := fun q hq => by rw [rd, UInt8.toNat_toUInt64, ad _ _ (by omega)]
  have r0 : (rd x p).toNat = (x.getD p.toNat 0).toNat := by rw [rd, UInt8.toNat_toUInt64]
  have b0 := (x.getD p.toNat 0).toNat_lt; have b1 := (x.getD (p.toNat + 1) 0).toNat_lt; have b2 := (x.getD (p.toNat + 2) 0).toNat_lt; have b3 := (x.getD (p.toNat + 3) 0).toNat_lt
  simp only [b4, UInt64.toNat_add (_ * _), UInt64.toNat_add (_ + _), UInt64.toNat_mul, r0, r 1 (by decide), r 2 (by decide), r 3 (by decide), UInt64.reduceToNat]; omega
/-- place i of the input holds a -/
theorem at_nat (x : List UInt8) (i : UInt64) (hi : i.toNat < 2 ^ 32) (a : Nat) (ha : a < 2 ^ 64) (h : ∀ j < 8, x.getD (i.toNat * 8 + j) 0 = (be8 a).getD j 0) : (at' x i).toNat = a := by
  have i8 : (i * 8).toNat = i.toNat * 8 := by rw [mu _ _ (by simp; omega)]; rfl
  have i4 : (i * 8 + 4).toNat = i.toNat * 8 + 4 := by rw [ad _ _ (by rw [i8]; simp; omega), i8]; rfl
  have q1 := b4_nat x (i * 8) (by omega); have q2 := b4_nat x (i * 8 + 4) (by omega)
  have h0 := h 0 (by decide)
  rw [i8, h 1 (by decide), h 2 (by decide), h 3 (by decide), show i.toNat * 8 = i.toNat * 8 + 0 from rfl, h0] at q1
  simp only [i4, Nat.add_assoc, Nat.reduceAdd] at q2
  rw [h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)] at q2
  simp only [be8, List.getD_cons_zero, List.getD_cons_succ, UInt8.toNat_ofNat'] at q1 q2
  have hi : (b4 x (i * 8)).toNat = a / 2 ^ 32 := by rw [q1]; clear q1 q2 h h0; omega
  have lo : (b4 x (i * 8 + 4)).toNat = a % 2 ^ 32 := by rw [q2]; clear q1 q2 h h0; omega
  rw [at', ad _ _ (by rw [mu _ _ (by rw [hi]; simp; omega), hi, lo]; simp; omega), mu _ _ (by rw [hi]; simp; omega), hi, lo]; simp; omega
