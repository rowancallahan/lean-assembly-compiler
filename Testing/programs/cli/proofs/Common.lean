/-! What the proofs of all tools need: an index loop over the input sees the bytes in order. -/
theorem u8 (b : UInt8) : b.toUInt64.toUInt8 = b := by simp
theorem idx (n k : Nat) (i : UInt64) (h : i.toNat + (n + 1) = k) (hk : k < 2 ^ 64) : (i + 1).toNat + n = k := by
  rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
theorem suc (x : List UInt8) (i : UInt64) (h : i.toNat < x.length) (hx : x.length < 2 ^ 64) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
theorem rd_at (x : List UInt8) (i : UInt64) (h : i.toNat < x.length) : rd x i = x[i.toNat].toUInt64 := by
  unfold rd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem drop_at (x : List UInt8) (i : UInt64) (h : i.toNat < x.length) (hx : x.length < 2 ^ 64) :
    x.drop i.toNat = x[i.toNat] :: x.drop (i + 1).toNat := by
  rw [suc x i h hx]; exact List.drop_eq_getElem_cons h
theorem len_nat (x : List UInt8) (hx : x.length < 2 ^ 64) : (len x).toNat = x.length := by
  unfold len; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
theorem lt_len (x : List UInt8) (i : UInt64) (hx : x.length < 2 ^ 64) : i < len x ↔ i.toNat < x.length := by
  rw [UInt64.lt_iff_toNat_lt, len_nat x hx]
