-- SPDX-License-Identifier: GPL-2.0-only
import ProgramDu
import Du
import CmpView
/-! # nano/du.lean does what spec/Du.lean says -/
namespace Tool.du
theorem lit_same : lit = Tool.cmp.lit := by
  funext n; induction n with
  | zero => rfl
  | succ n ih => funext x s o; rw [lit, Tool.cmp.lit, ih]
theorem says (x : List UInt8) (o : List UInt8) : bytes x o = o ++ Cmp.say " bytes in " ∧ files x o = o ++ Cmp.say " files, " ∧ dirs x o = o ++ Cmp.say " directories" ∧ more x o = o ++ Cmp.say " more lines, see find" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bytes, files, dirs, more, lit_same, Tool.cmp.lit_any x, List.append_assoc] <;> congr 1 <;> decide +kernel
/-! ## letters at a place -/
/-- the letters in a number -/
def word : Nat → UInt64 → List UInt8
  | 0, _ => []
  | n + 1, s => if s = 0 then [] else (s &&& 255).toUInt8 :: word n (s >>> 8)
theorem here_eq (n : Nat) : ∀ (l x : List UInt8) (p e s : UInt64), Seg x p e l → ((here n x p e s == 1) = true ↔ word n s <+: l) := by
  induction n with
  | zero => intro l x p e s _; simp [here, word]
  | succ n ih =>
    intro l x p e s h
    rw [here, word]
    by_cases c : s = 0
    · simp [c]
    · have low : (s &&& 255) = (s &&& 255).toUInt8.toUInt64 := by
        have : (s &&& 255).toNat < 256 := by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        apply UInt64.toNat_inj.1; simp only [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]; omega
      rw [if_neg (by simpa using c), if_neg c, low]
      rw [show ∀ b : UInt8, b.toUInt64.toUInt8 = b from allBytes (by decide +kernel)]
      generalize (s &&& 255).toUInt8 = k
      cases l with
      | nil => rw [if_neg (by simp [h.nil])]; simp
      | cons b l =>
        obtain ⟨h1, h2, h3, _⟩ := h.cons
        simp only [h1, h2, decide_true, Bool.true_and, beq_iff_eq, u8c, List.cons_prefix_cons]
        by_cases q : b = k
        · rw [if_pos q]; simpa [q] using ih l x _ e (s >>> 8) h3
        · rw [if_neg q]; simp [Ne.symm q]
/-- one piece of a text at the end of a line -/
theorem piece (a w r : List UInt8) (h : w.length + r.length ≤ a.length) : (w ++ r <:+ a) ↔ w <+: a.drop (a.length - (w.length + r.length)) ∧ r <:+ a := by
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨?_, (List.suffix_append w r).trans (List.suffix_append b (w ++ r))⟩
    rw [show (b ++ (w ++ r)).length - (w.length + r.length) = b.length by simp, List.drop_left]; exact List.prefix_append w r
  · rintro ⟨⟨u, h1⟩, ⟨b, h2⟩⟩
    refine ⟨a.take (a.length - (w.length + r.length)), ?_⟩
    have h3 : u = r := by
      have e : (a.drop (a.length - (w.length + r.length))).drop w.length = r := by
        rw [List.drop_drop, ← h2, show (b ++ r).length - (w.length + r.length) + w.length = b.length by rw [← h2] at h; simp at h ⊢; omega, List.drop_left]
      rw [← h1, List.drop_left] at e; exact e
    have h4 : w ++ r = a.drop (a.length - (w.length + r.length)) := h3 ▸ h1
    rw [h4, List.take_append_drop]
theorem ends_at {x i e a} (h : Seg x i e a) (k : UInt64) (hk : k.toNat ≤ a.length) : Seg x (e - k) e (a.drop (a.length - k.toNat)) := by
  have l := h.le
  have := h.skip (e - i - k) (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h.size]; exact hk)), h.size]; omega)
  have s : (e - i - k).toNat = a.length - k.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h.size]; exact hk)), h.size]
  rw [s] at this
  rwa [show i + (e - i - k) = e - k from UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, s, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega)] at this
theorem last {x i e a} (h : Seg x i e a) (k s : UInt64) (hk : k.toNat ≤ a.length) (hw : (word 8 s).length = k.toNat) : (here 8 x (e - k) e s == 1) = true ↔ word 8 s <:+ a := by
  rw [here_eq 8 _ x _ e s (ends_at h k hk)]
  have := piece a (word 8 s) [] (by simp; omega); simp only [List.append_nil, List.length_nil, Nat.add_zero, List.nil_suffix, and_true, hw] at this; exact this.symm
theorem more_at {x i e a} (h : Seg x i e a) (k s : UInt64) (r : List UInt8) (hk : k.toNat ≤ a.length) (hw : (word 8 s).length + r.length = k.toNat) : ((here 8 x (e - k) e s == 1) = true ∧ r <:+ a) ↔ word 8 s ++ r <:+ a := by
  rw [here_eq 8 _ x _ e s (ends_at h k hk), piece a _ _ (by omega), hw]
theorem back_eq {x i e a} (h : Seg x i e a) : (back x i e == 1) = decide (Du.back a) := by
  have l := h.le
  have le : ∀ k : UInt64, k.toNat ≤ 26 → (i + k ≤ e ↔ k.toNat ≤ a.length) := fun k hk => by rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]; omega
  have w1 : Cmp.say "/\\x2e/ not looked into" = word 8 0x6e202f6532785c2f ++ (word 8 0x656b6f6f6c20746f ++ word 8 0x6f746e692064) := by decide +kernel
  have w2 : Cmp.say "/\\x2e\\x2e/ not looked into" = word 8 0x785c6532785c2f ++ (word 8 0x20746f6e202f6532 ++ (word 8 0x692064656b6f6f6c ++ word 8 0x6f746e)) := by decide +kernel
  have c1 : (decide (i + 22 ≤ e) && here 8 x (e - 22) e 0x6e202f6532785c2f == 1 && here 8 x (e - 14) e 0x656b6f6f6c20746f == 1 && here 8 x (e - 6) e 0x6f746e692064 == 1) = decide (Cmp.say "/\\x2e/ not looked into" <:+ a) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases q : 22 ≤ a.length
    · rw [last h 6 _ (by simp; omega) (by decide +kernel), and_assoc, and_assoc, more_at h 14 _ _ (by simp; omega) (by decide +kernel), more_at h 22 _ _ (by simpa using q) (by decide +kernel), ← w1, le 22 (by decide)]
      exact ⟨fun z => z.2, fun z => ⟨q, z⟩⟩
    · rw [le 22 (by decide)]
      exact ⟨fun z => absurd z.1.1.1 q, fun z => absurd (by have := z.length_le; rwa [show (Cmp.say "/\\x2e/ not looked into").length = 22 by decide +kernel] at this) q⟩
  have c2 : (decide (i + 26 ≤ e) && here 8 x (e - 26) e 0x785c6532785c2f == 1 && here 8 x (e - 19) e 0x20746f6e202f6532 == 1 && here 8 x (e - 11) e 0x692064656b6f6f6c == 1 && here 8 x (e - 3) e 0x6f746e == 1) = decide (Cmp.say "/\\x2e\\x2e/ not looked into" <:+ a) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases q : 26 ≤ a.length
    · rw [last h 3 _ (by simp; omega) (by decide +kernel), and_assoc, and_assoc, and_assoc, more_at h 11 _ _ (by simp; omega) (by decide +kernel), more_at h 19 _ _ (by simp; omega) (by decide +kernel), more_at h 26 _ _ (by simpa using q) (by decide +kernel), ← w2, le 26 (by decide)]
      exact ⟨fun z => z.2, fun z => ⟨q, z⟩⟩
    · rw [le 26 (by decide)]
      exact ⟨fun z => absurd z.1.1.1.1 q, fun z => absurd (by have := z.length_le; rwa [show (Cmp.say "/\\x2e\\x2e/ not looked into").length = 26 by decide +kernel] at this) q⟩
  unfold back; rw [c1, c2]; unfold Du.back
  by_cases q1 : Cmp.say "/\\x2e/ not looked into" <:+ a <;> by_cases q2 : Cmp.say "/\\x2e\\x2e/ not looked into" <:+ a <;> simp [q1, q2]
theorem dir_eq {x i e a} (h : Seg x i e a) : (here 8 x i e 0x20726964 == 1 && !(decide (i + 4 ≤ e) && here 8 x (e - 4) e 0x6f746e69 == 1)) = decide (Du.dir a) := by
  have l := h.le
  have w1 : Cmp.say "dir " = word 8 0x20726964 := by decide +kernel
  have w2 : Cmp.say "into" = word 8 0x6f746e69 := by decide +kernel
  have l4 : (word 8 0x6f746e69).length = 4 := by decide +kernel
  have le : i + 4 ≤ e ↔ 4 ≤ a.length := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]; simp; omega
  have c : (decide (i + 4 ≤ e) && here 8 x (e - 4) e 0x6f746e69 == 1) = decide (Cmp.say "into" <:+ a) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, le, w2]
    by_cases q : 4 ≤ a.length
    · rw [last h 4 _ (by simpa using q) l4]; exact ⟨fun z => z.2, fun z => ⟨q, z⟩⟩
    · exact ⟨fun z => absurd z.1 q, fun z => absurd (l4 ▸ z.length_le) q⟩
  have d : (here 8 x i e 0x20726964 == 1) = decide (Cmp.say "dir " <+: a) := by rw [Bool.eq_iff_iff, decide_eq_true_eq, w1]; exact here_eq 8 a x i e _ h
  rw [c, d]; unfold Du.dir; simp
/-! ## the number in front of a line -/
def dig (b : UInt8) : Bool := 48 ≤ b ∧ b ≤ 57
theorem digits_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e a → a.length ≤ n → (digits n x i e).toNat = i.toNat + (a.takeWhile dig).length := by
  induction a with
  | nil => intro n x i e h _; cases n <;> simp [digits, h.nil]
  | cons b a ih =>
    intro n x i e h hn; obtain ⟨h1, h2, h3, h4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have q : ∀ b : UInt8, (decide (48 ≤ b.toUInt64) && decide (b.toUInt64 ≤ 57)) = dig b := allBytes (by decide +kernel)
      rw [digits, h2]; simp only [h1, decide_true, Bool.true_and, q, List.takeWhile_cons]
      cases dig b with
      | true => rw [if_pos rfl, ih n x _ e h3 (by simpa using hn), h4]; simp; omega
      | false => simp
theorem number_eq (a : List UInt8) (ha : ∀ b ∈ a, dig b = true) : ∀ (n : Nat) (x : List UInt8) (i e k : UInt64) (m : Nat), Seg x i e a → a.length ≤ n → k.toNat < 10 ^ m → m + a.length ≤ 10 →
    (number n x i e k).toNat = a.foldl (fun a b => a * 10 + (b.toNat - 48)) k.toNat ∧ a.foldl (fun a b => a * 10 + (b.toNat - 48)) k.toNat < 10 ^ (m + a.length) := by
  induction a with
  | nil => intro n x i e k m h _ hk _; cases n <;> simp [number, h.nil, hk]
  | cons b a ih =>
    intro n x i e k m h hn hk hm; obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by have := ha b (by simp); simpa [dig, UInt8.le_iff_toNat_le] using this
      simp only [List.length_cons] at hm hn
      have p : 10 ^ (m + 1) ≤ 10 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
      have p1 : 10 ^ (m + 1) = 10 ^ m * 10 := Nat.pow_succ ..
      have e1 : (k * 10 + (rd x i - 48)).toNat = k.toNat * 10 + (b.toNat - 48) := by
        have : (rd x i - 48).toNat = b.toNat - 48 := by rw [h2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using hb.1))]; simp
        rw [UInt64.toNat_add, UInt64.toNat_mul, this]; simp; omega
      have := ih (fun c hc => ha c (by simp [hc])) n x _ e (k * 10 + (rd x i - 48)) (m + 1) h3 (by omega) (by rw [e1]; omega) (by omega)
      rw [number, if_pos h1, List.foldl_cons, ← e1, show m + (b :: a).length = m + 1 + a.length by simp; omega]; exact this
/-- **what a line is** -/
theorem line_is {x i e a} (h : Seg x i e a) (h10 : a.length < 2 ^ 32) (v : Nat × Nat × Nat × Nat) :
    let p := digits (len' x) x i e
    let k := kind x i e p
    let w := if k == 1 then (number 10 x i p 0).toNat else 0
    w ≤ 10 ^ 9 * a.length ∧ Du.add v a = (v.1 + w, v.2.1 + (if k == 1 then 1 else 0), v.2.2.1 + (if k == 3 then 1 else 0), v.2.2.2 + (if k == 4 then 1 else 0)) := by
  intro p k w
  have l := h.le
  have dp : p.toNat = i.toNat + (a.takeWhile dig).length := digits_eq a _ x i e h h.fuel
  have tw : a.takeWhile dig = a.takeWhile fun b => 48 ≤ b ∧ b ≤ 57 := by congr 1
  have sp := List.takeWhile_append_dropWhile (p := dig) (l := a)
  generalize hD : a.takeWhile dig = D at *
  have hR := h; rw [← sp] at hR; obtain ⟨m, m1, m2⟩ := hR.append
  have mp : m = p := UInt64.toNat_inj.1 (by have := m1.le; omega)
  rw [mp] at m1 m2
  have all : ∀ b ∈ D, dig b = true := fun b hb => by rw [← hD] at hb; exact List.all_eq_true.1 List.all_takeWhile b hb
  have c1 : (decide (i < p) && decide (p ≤ i + 10) && decide (p < e) && rd x p == 32) = decide (0 < D.length ∧ D.length ≤ 10 ∧ a[D.length]? = some 32) := by
    have at' : a[D.length]? = (a.dropWhile dig).head? := by conv => lhs; rw [← sp, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                                                            rw [List.head?_eq_getElem?]
    rw [at', Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, lt64, UInt64.le_iff_toNat_le, UInt64.toNat_add, dp, and_assoc]
    have t : (i.toNat + UInt64.toNat 10) % 2 ^ 64 = i.toNat + 10 := by simp; omega
    rw [t]
    cases hr : a.dropWhile dig with
    | nil => rw [hr] at m2; have := m2.nil_eq; rw [this] at dp ⊢; simp; intros; omega
    | cons b r =>
      rw [hr] at m2; obtain ⟨g1, g2, _, _⟩ := m2.cons
      rw [lt64, dp] at g1; rw [g2]; simp only [g1, true_and, List.head?_cons, Option.some.injEq, show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl, u8c]
      constructor
      · rintro ⟨a1, a2, a3⟩; exact ⟨by omega, by omega, a3⟩
      · rintro ⟨a1, a2, a3⟩; exact ⟨by omega, by omega, a3⟩
  have ek : k = kind x i e p := rfl
  have ew : w = if k == 1 then (number 10 x i p 0).toNat else 0 := rfl
  obtain ⟨v1, v2, v3, v4⟩ := v
  unfold kind at ek; rw [c1] at ek
  unfold Du.add Du.size; dsimp only; rw [← tw]
  by_cases q : 0 < D.length ∧ D.length ≤ 10 ∧ a[D.length]? = some 32
  · rw [if_pos (by simpa using q)] at ek; rw [ek] at ew ⊢
    obtain ⟨n1, n2⟩ := number_eq D all 10 x i p 0 0 m1 q.2.1 (by decide) (by omega)
    simp only [BEq.rfl, if_true] at ew
    rw [ew, if_pos q, n1]; simp only [BEq.rfl, if_true, show ((1 : UInt64) == 3) = false from rfl, show ((1 : UInt64) == 4) = false from rfl, Bool.false_eq_true, if_false, Nat.add_zero]
    refine ⟨?_, rfl⟩
    have dl : D.length + 1 ≤ a.length := by have := (List.getElem?_eq_some_iff.1 q.2.2).1; omega
    have : (10 : Nat) ^ (0 + D.length) ≤ 10 ^ 9 * a.length := by
      rcases Nat.lt_or_ge D.length 10 with z | z
      · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show 0 + D.length ≤ 9 by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      · rw [show 0 + D.length = 10 by omega]; omega
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le n2 this)
  · rw [if_neg (by simpa using q)] at ek; rw [if_neg q]
    have e0 : (i == e) = decide (a = []) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact h.empty_iff
    rw [e0, back_eq h, dir_eq h] at ek
    by_cases q2 : a = [] ∨ Du.back a
    · rw [if_pos (by simpa using q2)] at ek; rw [ek] at ew ⊢; rw [ew]; dsimp only; rw [if_pos q2]; simp
    · rw [if_neg (by simpa using q2)] at ek
      by_cases q3 : Du.dir a
      · rw [if_pos (by simpa using q3)] at ek; rw [ek] at ew ⊢; rw [ew]; dsimp only; rw [if_neg q2, if_pos q3]; simp
      · rw [if_neg (by simpa using q3)] at ek; rw [ek] at ew ⊢; rw [ew]; dsimp only; rw [if_neg q2, if_neg q3]; simp
/-! ## all lines -/
def shown (v : Nat × Nat × Nat × Nat) : List UInt8 := 0 :: (_root_.digits v.1 ++ Cmp.say " bytes in " ++ _root_.digits v.2.1 ++ Cmp.say " files, " ++ _root_.digits v.2.2.1 ++ Cmp.say " directories" ++ (if v.2.2.2 = 0 then [] else Cmp.say "; " ++ _root_.digits v.2.2.2 ++ Cmp.say " more lines, see find") ++ [10])
theorem say_eq (x : List UInt8) (b f d r : UInt64) : say x b f d r = shown (b.toNat, f.toNat, d.toNat, r.toNat) := by
  unfold say shown; dsimp only
  rw [(says x _).2.2.1, dec20, (says x _).2.1, dec20, (says x _).1, dec20]
  have h0 : (r == 0) = decide (r.toNat = 0) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
  rw [h0, (says x _).2.2.2, dec20]
  by_cases q : r.toNat = 0 <;> simp [q, put, show Cmp.say "; " = [59, 32] by decide]
theorem go_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e b f d r : UInt64), Seg x i e l → l.length ≤ n → b.toNat + 10 ^ 9 * l.length < 2 ^ 63 → f.toNat + l.length < 2 ^ 63 → d.toNat + l.length < 2 ^ 63 → r.toNat + l.length < 2 ^ 63 →
    go n x i e b f d r = shown ((lines l).foldl Du.add (b.toNat, f.toNat, d.toNat, r.toNat)) := by
  induction l using byLines with
  | nil => intro n x i e b f d r h _ _ _ _ _; cases n <;> simp [go, h.nil, say_eq, lines, linesOf]
  | more l hl ih =>
    intro n x i e b f d r h hn b1 b2 b3 b4
    obtain ⟨a, t, h1, h2, h3, h4, h5, h6⟩ := line_step h hl
    have al : a.length + t.length ≤ l.length := by rcases h6 with ⟨q1, q2⟩ | q <;> simp [*]
    have pos := List.length_pos_iff.2 hl
    have le := h.le
    cases n with
    | zero => omega
    | succ n =>
      rw [go, if_pos (h.pos hl)]; dsimp only
      generalize lineEnd (len' x) x i e = j at *
      obtain ⟨w1, w2⟩ := line_is h4 (by omega) (b.toNat, f.toNat, d.toNat, r.toNat)
      dsimp only at w1 w2
      generalize digits (len' x) x i j = p at *
      generalize kind x i j p = k at *
      have m9 : 10 ^ 9 * a.length + 10 ^ 9 * t.length ≤ 10 ^ 9 * l.length := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ al
      have e1 : (if (k == 1) = true then b + number 10 x i p 0 else b).toNat = b.toNat + (if (k == 1) = true then (number 10 x i p 0).toNat else 0) := by
        split
        · rename_i q; rw [if_pos q] at w1; rw [UInt64.toNat_add]; omega
        · rfl
      have e2 : ∀ (c : Bool) (y : UInt64), y.toNat + l.length < 2 ^ 63 → (if c = true then y + 1 else y).toNat = y.toNat + (if c = true then 1 else 0) := fun c y hy => by
        cases c
        · rfl
        · rw [if_pos rfl, if_pos rfl, UInt64.toNat_add]; simp; omega
      have one : ∀ c : Bool, (if c = true then 1 else 0 : Nat) ≤ 1 := fun c => by cases c <;> decide
      have o1 := one (k == 1); have o3 := one (k == 3); have o4 := one (k == 4)
      rw [ih t h3 n x _ e _ _ _ _ h5 (by omega) (by rw [e1]; omega) (by rw [e2 _ _ b2]; omega) (by rw [e2 _ _ b3]; omega) (by rw [e2 _ _ b4]; omega), e1, e2 _ _ b2, e2 _ _ b3, e2 _ _ b4, h1, List.foldl_cons, w2]
/-- **`du` is right**, for every input -/
theorem du_correct : Correct m Du.spec 0 := by
  intro args fs inp hf h
  have hb := block_at h
  rw [List.length_eq_zero_iff.1 hf] at h hb ⊢
  obtain ⟨h1, h2, h3⟩ := hb
  generalize block args [] inp = x at *
  rw [m, Du.spec]
  cases args with
  | nil =>
    have hr : rd x 0 = 0 := UInt64.toNat_inj.1 h3
    rw [← h1.nil_eq] at h2
    have h2 : Seg x 1 (len x) inp := h2
    have l := h2.le; simp at l
    rw [if_neg (by simp [hr]), if_pos rfl, go_eq inp _ x 1 _ 0 0 0 0 h2 h2.fuel (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)]; rfl
  | cons a as =>
    have hr : ¬ rd x 0 = 0 := fun q => by rw [q] at h3; simp at h3
    rw [if_pos (by simpa using hr), if_neg (by simp)]; rfl
end Tool.du
