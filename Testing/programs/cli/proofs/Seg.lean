/-! `Seg x i e l`: the bytes i .. e - 1 of the input block `x` are the list `l`. Every loop of a tool walks along such a piece; the proofs follow the list, not the index. -/
theorem lt64 (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
def Seg (x : List UInt8) (i e : UInt64) (l : List UInt8) : Prop := x.length < 2 ^ 32 ∧ x.drop i.toNat = l ++ x.drop e.toNat ∧ i.toNat + l.length = e.toNat ∧ e.toNat ≤ x.length
theorem Seg.nil {x i e} (h : Seg x i e []) : ¬ i < e := by rw [lt64]; have := h.2.2.1; simp at this; omega
theorem Seg.nil_eq {x i e} (h : Seg x i e []) : i = e := UInt64.toNat_inj.1 (by have := h.2.2.1; simpa using this)
theorem Seg.none {x i} (hx : x.length < 2 ^ 32) (h : i.toNat ≤ x.length) : Seg x i i [] := ⟨hx, rfl, rfl, h⟩
theorem Seg.cons {x i e b l} (h : Seg x i e (b :: l)) : i < e ∧ rd x i = b.toUInt64 ∧ Seg x (i + 1) e l ∧ (i + 1).toNat = i.toNat + 1 := by
  obtain ⟨hx, h1, h2, h3⟩ := h; simp only [List.length_cons] at h2
  have hi : i.toNat < x.length := by omega
  have e1 := suc x i hi (by omega)
  have h1' := h1; rw [drop_at x i hi (by omega), List.cons_append, List.cons.injEq] at h1'
  exact ⟨(lt64 _ _).2 (by omega), by rw [rd_at x i hi, h1'.1], ⟨hx, h1'.2, by omega, h3⟩, e1⟩
theorem Seg.append {x i e a b} (h : Seg x i e (a ++ b)) : ∃ k, Seg x i k a ∧ Seg x k e b := by
  obtain ⟨hx, h1, h2, h3⟩ := h; simp only [List.length_append] at h2
  have hk : (UInt64.ofNat (i.toNat + a.length)).toNat = i.toNat + a.length := by rw [UInt64.toNat_ofNat']; omega
  have hd : x.drop (i.toNat + a.length) = b ++ x.drop e.toNat := by rw [← List.drop_drop, h1, List.append_assoc]; simp
  exact ⟨_, ⟨hx, by rw [hk, hd, h1, List.append_assoc], by omega, by omega⟩, ⟨hx, by rw [hk, hd], by omega, h3⟩⟩
theorem Seg.join {x i k e a b} (h : Seg x i k a) (h' : Seg x k e b) : Seg x i e (a ++ b) :=
  ⟨h.1, by rw [h.2.1, h'.2.1, List.append_assoc], by have := h.2.2.1; have := h'.2.2.1; simp; omega, h'.2.2.2⟩
theorem Seg.unique {x i e a b} (h : Seg x i e a) (h' : Seg x i e b) : a = b := List.append_cancel_right (h.2.1.symm.trans h'.2.1)
theorem Seg.end_unique {x i j k a} (h : Seg x i j a) (h' : Seg x i k a) : j = k := UInt64.toNat_inj.1 (by have := h.2.2.1; have := h'.2.2.1; omega)
theorem Seg.fuel {x i e l} (h : Seg x i e l) : l.length ≤ len' x := by have := h.2.2; unfold len'; omega
theorem Seg.le {x i e l} (h : Seg x i e l) : i.toNat + l.length = e.toNat ∧ e.toNat ≤ x.length ∧ x.length < 2 ^ 32 := ⟨h.2.2.1, h.2.2.2, h.1⟩
theorem Seg.all (x : List UInt8) (hx : x.length < 2 ^ 32) : Seg x 0 (len x) x := by
  have := len_nat x (by omega); exact ⟨hx, by rw [this]; simp, by rw [this]; simp, by omega⟩
theorem put_eq (o : List UInt8) (b : UInt64) : put o b = o ++ [b.toUInt8] := rfl
/-- a condition `rd x i == c` on the byte `b` -/
theorem u8c (b c : UInt8) : (b.toUInt64 = c.toUInt64) = (b = c) := propext (u64_eq b c)
theorem lt8 (b c : UInt8) : (b.toUInt64 < c.toUInt64) = (b < c) := by simp [UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt]
theorem le8 (b c : UInt8) : (b.toUInt64 ≤ c.toUInt64) = (b ≤ c) := by simp [UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le]
/-- the same for a number in a program: `simp [eqn]` turns `b.toUInt64 = 45` into `b = 45` -/
theorem eqn (b : UInt8) (c : UInt64) (h : c.toNat < 256) : (b.toUInt64 = c) = (b = c.toUInt8) := by
  have : c = c.toUInt8.toUInt64 := UInt64.toNat_inj.1 (by simp; omega)
  exact Eq.trans (congrArg (b.toUInt64 = ·) this) (u8c _ _)
/-- the last byte of a piece -/
theorem Seg.snoc {x i e b l} (h : Seg x i e (l ++ [b])) : i < e ∧ rd x (e - 1) = b.toUInt64 ∧ Seg x i (e - 1) l := by
  obtain ⟨k, h1, h2⟩ := h.append
  obtain ⟨h3, h4, h5, h6⟩ := h2.cons
  have hk : e - 1 = k := by rw [← h5.nil_eq]; simp
  have := h1.le; rw [hk]; exact ⟨by rw [lt64] at *; omega, h4, h1⟩
theorem Seg.of_eq {x i e a b} (h : Seg x i e a) (q : a = b) : Seg x i e b := q ▸ h
/-- the piece behind its first k bytes -/
theorem Seg.skip {x i j l} (h : Seg x i j l) (k : UInt64) (hk : k.toNat ≤ l.length) : Seg x (i + k) j (l.drop k.toNat) := by
  have hle := h.le
  obtain ⟨p, p1, p2⟩ := (h.of_eq (List.take_append_drop k.toNat l).symm).append
  have : i + k = p := UInt64.toNat_inj.1 (by have := p1.le; simp only [List.length_take] at this; rw [UInt64.toNat_add]; omega)
  rw [this]; exact p2
theorem bit (b : Bool) : ((if b then 1 else 0 : UInt64) == 1) = b := by cases b <;> rfl
theorem bit' (b : Bool) : ((if b then 1 else 0 : UInt64) = 1) = (b = true) := by cases b <;> simp
theorem bit0 (b : Bool) : ((if b then 1 else 0 : UInt64) = 0) = (b = false) := by cases b <;> simp
