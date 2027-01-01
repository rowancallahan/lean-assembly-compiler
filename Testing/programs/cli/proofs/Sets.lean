-- uses: Reading Pat
/-! The sets that lib/Read.lean builds: the last four numbers of the buffer, a bit for each byte. -/
theorem low6 (c : UInt8) : (c.toUInt64 &&& 63).toNat = c.toNat % 64 := by
  have := Nat.and_two_pow_sub_one_eq_mod c.toNat 6
  rw [UInt64.toNat_and]; simpa using this
theorem bitOf_eq (c : UInt8) (a : UInt64) : bitOf c.toUInt64 a = if a.toNat.testBit (c.toNat % 64) then 1 else 0 := by
  apply UInt64.toNat_inj.1
  have h1 := Nat.and_two_pow_sub_one_eq_mod (a.toNat >>> (c.toNat % 64)) 1
  have h2 : (bitOf c.toUInt64 a).toNat = a.toNat >>> (c.toNat % 64) % 2 := by
    rw [bitOf, UInt64.toNat_and, UInt64.toNat_shiftRight, low6, Nat.mod_mod]; simpa using h1
  rw [h2, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (a.toNat >>> (c.toNat % 64)) with h | h <;> simp [h]
theorem withBit_eq (c d : UInt8) (a : UInt64) : bitOf d.toUInt64 (withBit c.toUInt64 a) = if c.toNat % 64 = d.toNat % 64 then 1 else bitOf d.toUInt64 a := by
  rw [bitOf_eq, bitOf_eq, withBit, UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, low6, Nat.mod_mod]
  have h : (UInt64.toNat 1 <<< (c.toNat % 64)) % 2 ^ 64 = 2 ^ (c.toNat % 64) := by
    rw [Nat.shiftLeft_eq, show UInt64.toNat 1 = 1 from rfl, Nat.one_mul]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))
  rw [h, Nat.testBit_two_pow]
  by_cases q : c.toNat % 64 = d.toNat % 64 <;> simp [q]
theorem flip_eq (d : UInt8) (a : UInt64) : bitOf d.toUInt64 (a ^^^ 0xffffffffffffffff) = if bitOf d.toUInt64 a = 1 then 0 else 1 := by
  rw [bitOf_eq, bitOf_eq, UInt64.toNat_xor, Nat.testBit_xor, show UInt64.toNat 0xffffffffffffffff = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have : d.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  cases a.toNat.testBit (d.toNat % 64) <;> simp [this]
/-- `s` stands behind `pre`, not finished -/
structure Open (s : Bytewise) (pre : Buf) (b : Buf) : Prop where
  bits : ∃ w, w.length = 4 ∧ b = pre ++ w ∧ ∀ c : UInt8, bitOf c.toUInt64 (w.getD (c.toNat / 64) 0) = if s c then 1 else 0
  size : pre.length < 2 ^ 59
theorem Open.new {b : Buf} (h : b.length < 2 ^ 59) : Open (fun _ => false) b (newSet b) :=
  ⟨⟨[0, 0, 0, 0], rfl, by simp [newSet, bpush], fun c => by
    have : ∀ k, ([0, 0, 0, 0] : List UInt64).getD k 0 = 0 := fun k => by match k with | 0 | 1 | 2 | 3 => rfl | k + 4 => rfl
    rw [this, bitOf_eq]; simp⟩, h⟩
theorem Open.congr {s s' pre b} (h : Open s pre b) (e : ∀ c, s c = s' c) : Open s' pre b := (funext e : s = s') ▸ h
theorem split_at (w : Buf) (k : Nat) (h : k < w.length) : w = w.take k ++ w[k] :: w.drop (k + 1) := by rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
theorem Open.at {s pre b} (h : Open s pre b) (k : UInt64) (hk : k.toNat < 4) : (bsize b - 4 + k).toNat = pre.length + k.toNat := by
  obtain ⟨⟨w, h1, h2, _⟩, h3⟩ := h
  have e : (bsize b).toNat = pre.length + 4 := by rw [size_at _ (by rw [h2]; simp; omega), h2]; simp [h1]
  have e4 : (bsize b - 4).toNat = pre.length := by rw [sub_nat _ _ (by simp; omega), e]; simp
  rw [add_nat _ _ (by omega), e4]
theorem Open.byte {s pre b} (h : Open s pre b) (c : UInt8) : Open (fun d => s d || d == c) pre (addByte c.toUInt64 b) := by
  have hj : c.toNat / 64 < 4 := by have := c.toNat_lt; omega
  have hk := h.at (c.toUInt64 / 64) (by rw [div64]; exact hj)
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := h
  rw [div64] at hk
  have hj' : c.toNat / 64 < w.length := by omega
  have e : b = (pre ++ w.take (c.toNat / 64)) ++ w[c.toNat / 64] :: w.drop (c.toNat / 64 + 1) := by rw [List.append_assoc, ← split_at w _ hj', h2]
  have hk' : (bsize b - 4 + c.toUInt64 / 64).toNat = (pre ++ w.take (c.toNat / 64)).length := by rw [hk]; simp; omega
  refine ⟨⟨w.set (c.toNat / 64) (withBit c.toUInt64 w[c.toNat / 64]), by simp [h1], ?_, fun d => ?_⟩, h4⟩
  · simp only [addByte, bget_at _ _ _ e hk', bset_at _ _ _ _ e hk']; rw [List.append_assoc, List.set_eq_take_append_cons_drop, if_pos hj']
  · have hd := h3 d
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at hd ⊢
    by_cases q : c.toNat / 64 = d.toNat / 64
    · rw [if_pos q, if_pos hj']; simp only [Option.getD_some]
      rw [List.getElem?_eq_getElem (by omega)] at hd; simp only [Option.getD_some, ← q] at hd
      rw [withBit_eq]
      by_cases r : c.toNat % 64 = d.toNat % 64
      · have : d = c := UInt8.toNat_inj.1 (by omega)
        subst this; simp
      · have : ¬ d = c := fun h => r (by rw [h])
        rw [if_neg r, hd]; simp [this]
    · have : ¬ d = c := fun h => q (by rw [h])
      rw [if_neg q, hd]; simp [this]
theorem otherCase_eq : ∀ c : UInt8, otherCase c.toUInt64 = (otherC c).toUInt64 := allBytes (by decide)
theorem otherC_twice : ∀ c : UInt8, otherC (otherC c) = c := allBytes (by decide)
theorem otherC_iff (c d : UInt8) : (otherC d == c) = (d == otherC c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨fun h => by rw [← h, otherC_twice], fun h => by rw [h, otherC_twice]⟩
theorem Open.one {s pre b} (h : Open s pre b) (f : Bool) (c : UInt8) : Open (fun d => s d || cased f (· == c) d) pre (addOne (if f then 1 else 0) c.toUInt64 b) := by
  rw [addOne]; cases f
  · exact (h.byte c).congr fun d => by simp [cased]
  · simp only [if_true, beq_self_eq_true, otherCase_eq]
    exact ((h.byte c).byte (otherC c)).congr fun d => by simp only [cased, otherC_iff, Bool.true_and, Bool.or_assoc]
theorem Open.range {pre} (f : Bool) (z : UInt8) (n : Nat) : ∀ (a : Nat) (k : UInt64) (s : Bytewise) (b : Buf), Open s pre b → k.toNat = a → a ≤ 256 → 256 ≤ a + n →
    Open (fun d => s d || cased f (fun c => decide (a ≤ c.toNat) && c ≤ z) d) pre (addRange n (if f then 1 else 0) k z.toUInt64 b) := by
  induction n with
  | zero =>
    intro a k s b h _ h1 h2; refine h.congr fun d => ?_
    have := d.toNat_lt; have := (otherC d).toNat_lt
    simp [cased, show ¬ a ≤ d.toNat by omega, show ¬ a ≤ (otherC d).toNat by omega]
  | succ n ih =>
    intro a k s b h hk h1 h2; rw [addRange]
    by_cases q : a ≤ z.toNat
    · have hz := z.toNat_lt
      obtain ⟨c, hc⟩ : ∃ c : UInt8, c.toNat = a := ⟨a.toUInt8, by simp; omega⟩
      have hk' : k = c.toUInt64 := UInt64.toNat_inj.1 (by simp [hk, hc])
      rw [if_pos (by rw [UInt64.le_iff_toNat_le, hk]; simpa using q), hk']
      refine (ih (a + 1) _ _ _ (h.one f c) (by rw [add_nat _ _ (by simp; omega)]; simp [hc]) (by omega) (by omega)).congr fun d => ?_
      have key : ∀ d : UInt8, ((d == c) || (decide (a + 1 ≤ d.toNat) && decide (d ≤ z))) = (decide (a ≤ d.toNat) && decide (d ≤ z)) := by
        intro d; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, hc]; omega
      simp only [cased]; rw [← key d, ← key (otherC d)]
      cases s d <;> cases f <;> cases (d == c) <;> cases (otherC d == c) <;> simp
    · rw [if_neg (by rw [UInt64.le_iff_toNat_le, hk]; simpa using q)]
      refine h.congr fun d => ?_
      have : ∀ d : UInt8, (decide (a ≤ d.toNat) && decide (d ≤ z)) = false := by
        intro d; rw [Bool.eq_false_iff]; simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]; omega
      simp [cased, this]
theorem Open.cls {pre} (f : Bool) (j : UInt64) (p : Bytewise) (hp : ∀ c : UInt8, (inClass j c.toUInt64 == 1) = p c) (n : Nat) : ∀ (a : Nat) (k : UInt64) (s : Bytewise) (b : Buf), Open s pre b → k.toNat = a → a + n = 256 →
    Open (fun d => s d || cased f (fun c => decide (a ≤ c.toNat) && p c) d) pre (addClass n (if f then 1 else 0) j k b) := by
  induction n with
  | zero =>
    intro a k s b h _ h1; refine h.congr fun d => ?_
    have := d.toNat_lt; have := (otherC d).toNat_lt
    simp [cased, show ¬ a ≤ d.toNat by omega, show ¬ a ≤ (otherC d).toNat by omega]
  | succ n ih =>
    intro a k s b h hk h1; rw [addClass]
    obtain ⟨c, hc⟩ : ∃ c : UInt8, c.toNat = a := ⟨a.toUInt8, by simp; omega⟩
    have hk' : k = c.toUInt64 := UInt64.toNat_inj.1 (by simp [hk, hc])
    have hs : (k + 1).toNat = a + 1 := by rw [add_nat _ _ (by simp; omega)]; simp [hk]
    have key : ∀ d : UInt8, ((d == c) && p c || (decide (a + 1 ≤ d.toNat) && p d)) = (decide (a ≤ d.toNat) && p d) := by
      intro d; by_cases q : d = c
      · subst q; simp [hc]
      · have : d.toNat ≠ a := fun r => q (UInt8.toNat_inj.1 (by omega))
        have e : decide (a + 1 ≤ d.toNat) = decide (a ≤ d.toNat) := by rw [decide_eq_decide]; omega
        simp [q, e]
    rw [hk', hp c]
    cases q : p c
    · simp only [Bool.false_eq_true, if_false]; rw [← hk']
      refine (ih (a + 1) _ _ _ h hs (by omega)).congr fun d => ?_
      simp only [cased]; rw [← key d, ← key (otherC d)]; simp [q]
    · simp only [if_true]; rw [← hk']
      refine (ih (a + 1) _ _ _ (hk' ▸ h.one f c) hs (by omega)).congr fun d => ?_
      simp only [cased]; rw [← key d, ← key (otherC d)]; simp only [q, Bool.and_true]
      cases s d <;> cases f <;> cases (d == c) <;> cases (otherC d == c) <;> simp
theorem turn_eq (pre : Buf) (n : Nat) : ∀ (w r : Buf) (k : UInt64), w.length = n → k.toNat = pre.length → pre.length + n < 2 ^ 60 → turn n k (pre ++ (w ++ r)) = pre ++ (w.map (· ^^^ 0xffffffffffffffff) ++ r) := by
  induction n generalizing pre with
  | zero => intro w r k h _ _; rw [List.length_eq_zero_iff.1 h]; rfl
  | succ n ih =>
    intro w r k h hk hl
    cases w with
    | nil => simp at h
    | cons a w =>
      have e : pre ++ (a :: w ++ r) = pre ++ a :: (w ++ r) := rfl
      rw [turn, bget_at _ _ _ e hk, bset_at _ _ _ _ e hk]
      have := ih (pre ++ [a ^^^ 0xffffffffffffffff]) w r (k + 1) (by simpa using h) (by rw [add_nat _ _ (by simp; omega)]; simp [hk]) (by simp; omega)
      simpa using this
theorem flipped (q : Bool) : (if (if q = true then (1 : UInt64) else 0) = 1 then (0 : UInt64) else 1) = if (q != true) = true then 1 else 0 := by cases q <;> rfl
/-- the finished set -/
theorem Open.done {s pre b} (h : Open s pre b) (g : Bool) : ∃ l, endSet (if g then 1 else 0) b = pre ++ l ∧ l.length = 5 ∧ IsSet (fun c => s c != g) l := by
  have h0 := h.at 0 (by decide)
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := h
  cases g
  · exact ⟨w ++ [1], by simp [endSet, h2, bpush], by simp [h1], .inr ⟨w, h1, rfl, fun c => (h3 c).trans (by simp)⟩⟩
  · refine ⟨w.map (· ^^^ 0xffffffffffffffff) ++ [1], ?_, by simp [h1], .inr ⟨_, by simp [h1], rfl, fun c => ?_⟩⟩
    · have := turn_eq pre 4 w [] (bsize b - 4) h1 (by simpa using h0) (by omega)
      simp only [List.append_nil] at this
      simp only [endSet, if_true, beq_self_eq_true]; rw [h2] at this ⊢; rw [this]; simp [bpush]
    · have hc : c.toNat / 64 < w.length := by have := c.toNat_lt; omega
      have := h3 c
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some] at this ⊢
      rw [flip_eq, this]; exact flipped (s c)
