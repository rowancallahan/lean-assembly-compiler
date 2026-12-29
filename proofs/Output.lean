-- SPDX-License-Identifier: GPL-2.0-only
import Cells
/-! # nano/step.lean: messages, and an output as lines that fit -/
namespace Step
def plains (l : List UInt8) : List Cell := l.map (⟨·, false⟩)
/-- visible characters and spaces, the last one no space -/
def Plain (l : Text) : Prop := (∀ b ∈ l, 32 ≤ b ∧ b < 127) ∧ l.getLast? ≠ some 32
theorem draw_plain (l : Text) (h : Plain l) : ∀ p, draw p l = plains l := by
  induction l with
  | nil => intro p; rfl
  | cons b l ih =>
    intro p; obtain ⟨h1, h2⟩ := h
    have hl : Plain l := ⟨fun c hc => h1 c (by simp [hc]), fun q => h2 (by rw [List.getLast?_cons, q]; rfl)⟩
    have hg : group p b (l.any (· ≠ 32)) = [⟨b, false⟩] := by
      have hb := h1 b (by simp)
      unfold group; rw [if_pos]
      by_cases q : b = 32
      · refine .inr ⟨q, ?_⟩
        cases hz : l.getLast? with
        | none => rw [List.getLast?_eq_none_iff.1 hz, q] at h2; exact absurd rfl h2
        | some z => exact List.any_eq_true.2 ⟨z, List.mem_of_getLast? hz, by simp; intro q; exact hl.2 (by rw [hz, q])⟩
      · refine .inl ⟨?_, hb.2⟩; rw [UInt8.lt_iff_toNat_lt]; have g : 32 ≤ b.toNat := UInt8.le_iff_toNat_le.1 hb.1; have q : ¬ b.toNat = 32 := fun z => q (UInt8.toNat_inj.1 z); show 32 < b.toNat; omega
    rw [draw_cons, hg, ih hl]; rfl
theorem inner_append (a b : Text) : ∀ p, inner p (a ++ b) = inner p a ++ inner (p + (inner p a).length) b := by
  induction a with
  | nil => intro p; simp [inner]
  | cons c a ih => intro p; rw [List.cons_append, inner, ih, inner]; simp [Nat.add_assoc]
theorem inner_draw (a : Text) (h : a.getLast? ≠ some 32) (p : Nat) : inner p a = draw p a := by
  by_cases h0 : a = []
  · subst h0; rfl
  · obtain ⟨u, z, rfl⟩ : ∃ u z, a = u ++ [z] := ⟨_, _, (List.dropLast_concat_getLast h0).symm⟩
    have hz : z ≠ 32 := by simpa using h
    rw [inner_append, draw_inner u [z] (by simp [hz])]
    rw [draw_cons, List.any_nil, group_more _ z hz false true]; simp [inner, draw]
/-- the letters packed in a number, lowest first -/
def letters : Nat → UInt64 → List UInt8
  | 0, _ => []
  | n + 1, s => if s = 0 then [] else (s &&& 255).toUInt8 :: letters n (s >>> 8)
theorem letters_le (n : Nat) : ∀ s, (letters n s).length ≤ n := by
  induction n with
  | zero => intro s; simp [letters]
  | succ n ih => intro s; rw [letters]; split <;> simp [ih]
theorem lit_eq (n : Nat) : ∀ (x : List UInt8) (c w p s : UInt64) (o : List UInt8), p.toNat + n < 2 ^ 40 →
    lit n x c w p s o = o ++ strip c.toNat w.toUInt8 p.toNat ((plains (letters n s)).map Cell.duo) := by
  induction n with
  | zero => intro x c w p s o _; simp [lit, letters, plains, strip]
  | succ n ih =>
    intro x c w p s o h; rw [lit, letters]; simp only [beq_iff_eq]; split
    · simp [plains, strip]
    · have e : (p + 1).toNat = p.toNat + 1 := add_nat p 1 (by simp; omega)
      rw [ih _ _ _ _ _ _ (by omega), cel_eq, e, List.append_assoc]; congr 1
      exact (strip_append _ _ [((s &&& 255).toUInt8, 1)] _ _).symm
theorem say_first (x : List UInt8) (c w p s : UInt64) (o : List UInt8) (L : List UInt8) (hp : p.toNat < 2 ^ 39) (hL : letters 8 s = L) :
    lit 8 x c w p s o = o ++ strip c.toNat w.toUInt8 p.toNat ((plains L).map Cell.duo) := by rw [lit_eq _ _ _ _ _ _ _ (by omega), hL]
theorem say_step (x : List UInt8) (c w p k s : UInt64) (o : List UInt8) (A L : List UInt8) (hp : p.toNat < 2 ^ 39) (hk : A.length = k.toNat) (hk' : k.toNat < 200) (hL : letters 8 s = L) :
    lit 8 x c w (p + k) s (o ++ strip c.toNat w.toUInt8 p.toNat ((plains A).map Cell.duo)) = o ++ strip c.toNat w.toUInt8 p.toNat ((plains (A ++ L)).map Cell.duo) := by
  have e := add_nat p k (by omega)
  rw [lit_eq _ _ _ _ _ _ _ (by omega), hL, e, List.append_assoc, ← hk]
  simp only [plains, List.map_append, strip_append, List.length_map]
/-- how a program that says the text `K` behind `p` cells ends a row -/
def Says (f : List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8) (K : Text) : Prop := ∀ (x : List UInt8) (c p : UInt64) (o : List UInt8), 0 < c.toNat → c.toNat ≤ 253 → p.toNat < 2 ^ 39 →
  f x c p o = o ++ strip c.toNat 5 p.toNat ((plains K).map Cell.duo) ++ rest c.toNat (p.toNat + K.length)
theorem sayU_eq : Says sayU sayUsage := by
  intro x c p o h0 hc hp
  unfold sayU
  rw [say_first x c 5 p _ o [119, 114, 105, 116, 101, 58, 32, 84] hp (by decide +kernel),
    say_step x c 5 p 8 _ o [119, 114, 105, 116, 101, 58, 32, 84] [79, 79, 76, 32, 87, 79, 82, 68] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 16 _ o ([119, 114, 105, 116, 101, 58, 32, 84] ++ [79, 79, 76, 32, 87, 79, 82, 68]) [83, 32, 91, 60, 32, 70, 73, 76] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 24 _ o (([119, 114, 105, 116, 101, 58, 32, 84] ++ [79, 79, 76, 32, 87, 79, 82, 68]) ++ [83, 32, 91, 60, 32, 70, 73, 76]) [69, 93, 32, 91, 124, 32, 84, 79] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 32 _ o ((([119, 114, 105, 116, 101, 58, 32, 84] ++ [79, 79, 76, 32, 87, 79, 82, 68]) ++ [83, 32, 91, 60, 32, 70, 73, 76]) ++ [69, 93, 32, 91, 124, 32, 84, 79]) [79, 76, 32, 87, 79, 82, 68, 83] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 40 _ o (((([119, 114, 105, 116, 101, 58, 32, 84] ++ [79, 79, 76, 32, 87, 79, 82, 68]) ++ [83, 32, 91, 60, 32, 70, 73, 76]) ++ [69, 93, 32, 91, 124, 32, 84, 79]) ++ [79, 76, 32, 87, 79, 82, 68, 83]) [32, 46, 46, 93] hp rfl (by decide) (by decide +kernel),
    pad_eq _ _ _ _ h0 hc, add_nat _ _ (by simp; omega), show sayUsage = ((((([119, 114, 105, 116, 101, 58, 32, 84] ++ [79, 79, 76, 32, 87, 79, 82, 68]) ++ [83, 32, 91, 60, 32, 70, 73, 76]) ++ [69, 93, 32, 91, 124, 32, 84, 79]) ++ [79, 76, 32, 87, 79, 82, 68, 83]) ++ [32, 46, 46, 93]) by decide]; rfl
theorem sayT_eq : Says sayT sayTools := by
  intro x c p o h0 hc hp
  unfold sayT
  rw [say_first x c 5 p _ o [58, 32, 110, 111, 32, 115, 117, 99] hp (by decide +kernel),
    say_step x c 5 p 8 _ o [58, 32, 110, 111, 32, 115, 117, 99] [104, 32, 116, 111, 111, 108, 59, 32] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 16 _ o ([58, 32, 110, 111, 32, 115, 117, 99] ++ [104, 32, 116, 111, 111, 108, 59, 32]) [116, 104, 101, 114, 101, 32, 97, 114] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 24 _ o (([58, 32, 110, 111, 32, 115, 117, 99] ++ [104, 32, 116, 111, 111, 108, 59, 32]) ++ [116, 104, 101, 114, 101, 32, 97, 114]) [101, 32, 99, 97, 116, 32, 101, 99] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 32 _ o ((([58, 32, 110, 111, 32, 115, 117, 99] ++ [104, 32, 116, 111, 111, 108, 59, 32]) ++ [116, 104, 101, 114, 101, 32, 97, 114]) ++ [101, 32, 99, 97, 116, 32, 101, 99]) [104, 111, 32, 102, 105, 110, 100, 32] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 40 _ o (((([58, 32, 110, 111, 32, 115, 117, 99] ++ [104, 32, 116, 111, 111, 108, 59, 32]) ++ [116, 104, 101, 114, 101, 32, 97, 114]) ++ [101, 32, 99, 97, 116, 32, 101, 99]) ++ [104, 111, 32, 102, 105, 110, 100, 32]) [103, 114, 101, 112, 32, 104, 101, 97] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 48 _ o ((((([58, 32, 110, 111, 32, 115, 117, 99] ++ [104, 32, 116, 111, 111, 108, 59, 32]) ++ [116, 104, 101, 114, 101, 32, 97, 114]) ++ [101, 32, 99, 97, 116, 32, 101, 99]) ++ [104, 111, 32, 102, 105, 110, 100, 32]) ++ [103, 114, 101, 112, 32, 104, 101, 97]) [100, 32, 104, 101, 120, 32, 108, 115] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 56 _ o (((((([58, 32, 110, 111, 32, 115, 117, 99] ++ [104, 32, 116, 111, 111, 108, 59, 32]) ++ [116, 104, 101, 114, 101, 32, 97, 114]) ++ [101, 32, 99, 97, 116, 32, 101, 99]) ++ [104, 111, 32, 102, 105, 110, 100, 32]) ++ [103, 114, 101, 112, 32, 104, 101, 97]) ++ [100, 32, 104, 101, 120, 32, 108, 115]) [32, 115, 104, 97, 50, 53, 54, 115] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 64 _ o ((((((([58, 32, 110, 111, 32, 115, 117, 99] ++ [104, 32, 116, 111, 111, 108, 59, 32]) ++ [116, 104, 101, 114, 101, 32, 97, 114]) ++ [101, 32, 99, 97, 116, 32, 101, 99]) ++ [104, 111, 32, 102, 105, 110, 100, 32]) ++ [103, 114, 101, 112, 32, 104, 101, 97]) ++ [100, 32, 104, 101, 120, 32, 108, 115]) ++ [32, 115, 104, 97, 50, 53, 54, 115]) [117, 109, 32, 115, 111, 114, 116, 32] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 72 _ o (((((((([58, 32, 110, 111, 32, 115, 117, 99] ++ [104, 32, 116, 111, 111, 108, 59, 32]) ++ [116, 104, 101, 114, 101, 32, 97, 114]) ++ [101, 32, 99, 97, 116, 32, 101, 99]) ++ [104, 111, 32, 102, 105, 110, 100, 32]) ++ [103, 114, 101, 112, 32, 104, 101, 97]) ++ [100, 32, 104, 101, 120, 32, 108, 115]) ++ [32, 115, 104, 97, 50, 53, 54, 115]) ++ [117, 109, 32, 115, 111, 114, 116, 32]) [116, 97, 105, 108, 32, 119, 99] hp rfl (by decide) (by decide +kernel),
    pad_eq _ _ _ _ h0 hc, add_nat _ _ (by simp; omega), show sayTools = ((((((((([58, 32, 110, 111, 32, 115, 117, 99] ++ [104, 32, 116, 111, 111, 108, 59, 32]) ++ [116, 104, 101, 114, 101, 32, 97, 114]) ++ [101, 32, 99, 97, 116, 32, 101, 99]) ++ [104, 111, 32, 102, 105, 110, 100, 32]) ++ [103, 114, 101, 112, 32, 104, 101, 97]) ++ [100, 32, 104, 101, 120, 32, 108, 115]) ++ [32, 115, 104, 97, 50, 53, 54, 115]) ++ [117, 109, 32, 115, 111, 114, 116, 32]) ++ [116, 97, 105, 108, 32, 119, 99]) by decide]; rfl
theorem sayF_eq : Says sayF sayFile := by
  intro x c p o h0 hc hp
  unfold sayF
  rw [say_first x c 5 p _ o [58, 32, 110, 111, 116, 32, 116, 104] hp (by decide +kernel),
    say_step x c 5 p 8 _ o [58, 32, 110, 111, 116, 32, 116, 104] [101, 114, 101, 44, 32, 116, 104, 101] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 16 _ o ([58, 32, 110, 111, 116, 32, 116, 104] ++ [101, 114, 101, 44, 32, 116, 104, 101]) [114, 101, 32, 116, 119, 105, 99, 101] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 24 _ o (([58, 32, 110, 111, 116, 32, 116, 104] ++ [101, 114, 101, 44, 32, 116, 104, 101]) ++ [114, 101, 32, 116, 119, 105, 99, 101]) [44, 32, 100, 97, 109, 97, 103, 101] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 32 _ o ((([58, 32, 110, 111, 116, 32, 116, 104] ++ [101, 114, 101, 44, 32, 116, 104, 101]) ++ [114, 101, 32, 116, 119, 105, 99, 101]) ++ [44, 32, 100, 97, 109, 97, 103, 101]) [100, 32, 111, 114, 32, 115, 108, 111] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 40 _ o (((([58, 32, 110, 111, 116, 32, 116, 104] ++ [101, 114, 101, 44, 32, 116, 104, 101]) ++ [114, 101, 32, 116, 119, 105, 99, 101]) ++ [44, 32, 100, 97, 109, 97, 103, 101]) ++ [100, 32, 111, 114, 32, 115, 108, 111]) [119, 59, 32, 115, 101, 118, 101, 114] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 48 _ o ((((([58, 32, 110, 111, 116, 32, 116, 104] ++ [101, 114, 101, 44, 32, 116, 104, 101]) ++ [114, 101, 32, 116, 119, 105, 99, 101]) ++ [44, 32, 100, 97, 109, 97, 103, 101]) ++ [100, 32, 111, 114, 32, 115, 108, 111]) ++ [119, 59, 32, 115, 101, 118, 101, 114]) [97, 108, 32, 100, 105, 115, 107, 115] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 56 _ o (((((([58, 32, 110, 111, 116, 32, 116, 104] ++ [101, 114, 101, 44, 32, 116, 104, 101]) ++ [114, 101, 32, 116, 119, 105, 99, 101]) ++ [44, 32, 100, 97, 109, 97, 103, 101]) ++ [100, 32, 111, 114, 32, 115, 108, 111]) ++ [119, 59, 32, 115, 101, 118, 101, 114]) ++ [97, 108, 32, 100, 105, 115, 107, 115]) [58, 32, 49, 58, 47, 80, 65, 84] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 64 _ o ((((((([58, 32, 110, 111, 116, 32, 116, 104] ++ [101, 114, 101, 44, 32, 116, 104, 101]) ++ [114, 101, 32, 116, 119, 105, 99, 101]) ++ [44, 32, 100, 97, 109, 97, 103, 101]) ++ [100, 32, 111, 114, 32, 115, 108, 111]) ++ [119, 59, 32, 115, 101, 118, 101, 114]) ++ [97, 108, 32, 100, 105, 115, 107, 115]) ++ [58, 32, 49, 58, 47, 80, 65, 84]) [72] hp rfl (by decide) (by decide +kernel),
    pad_eq _ _ _ _ h0 hc, add_nat _ _ (by simp; omega), show sayFile = (((((((([58, 32, 110, 111, 116, 32, 116, 104] ++ [101, 114, 101, 44, 32, 116, 104, 101]) ++ [114, 101, 32, 116, 119, 105, 99, 101]) ++ [44, 32, 100, 97, 109, 97, 103, 101]) ++ [100, 32, 111, 114, 32, 115, 108, 111]) ++ [119, 59, 32, 115, 101, 118, 101, 114]) ++ [97, 108, 32, 100, 105, 115, 107, 115]) ++ [58, 32, 49, 58, 47, 80, 65, 84]) ++ [72]) by decide]; rfl
theorem sayI_eq : Says sayI sayInput := by
  intro x c p o h0 hc hp
  unfold sayI
  rw [say_first x c 5 p _ o [58, 32, 110, 101, 101, 100, 115, 32] hp (by decide +kernel),
    say_step x c 5 p 8 _ o [58, 32, 110, 101, 101, 100, 115, 32] [60, 32, 70, 73, 76, 69, 44, 32] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 16 _ o ([58, 32, 110, 101, 101, 100, 115, 32] ++ [60, 32, 70, 73, 76, 69, 44, 32]) [111, 114, 32, 97, 32, 124, 32, 98] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 24 _ o (([58, 32, 110, 101, 101, 100, 115, 32] ++ [60, 32, 70, 73, 76, 69, 44, 32]) ++ [111, 114, 32, 97, 32, 124, 32, 98]) [101, 102, 111, 114, 101, 32, 105, 116] hp rfl (by decide) (by decide +kernel),
    pad_eq _ _ _ _ h0 hc, add_nat _ _ (by simp; omega), show sayInput = ((([58, 32, 110, 101, 101, 100, 115, 32] ++ [60, 32, 70, 73, 76, 69, 44, 32]) ++ [111, 114, 32, 97, 32, 124, 32, 98]) ++ [101, 102, 111, 114, 101, 32, 105, 116]) by decide]; rfl
theorem sayB_eq : Says sayB sayBig := by
  intro x c p o h0 hc hp
  unfold sayB
  rw [say_first x c 5 p _ o [58, 32, 109, 111, 114, 101, 32, 116] hp (by decide +kernel),
    say_step x c 5 p 8 _ o [58, 32, 109, 111, 114, 101, 32, 116] [104, 97, 110, 32, 57, 48, 48, 48] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 16 _ o ([58, 32, 109, 111, 114, 101, 32, 116] ++ [104, 97, 110, 32, 57, 48, 48, 48]) [48, 48, 32, 98, 121, 116, 101, 115] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 24 _ o (([58, 32, 109, 111, 114, 101, 32, 116] ++ [104, 97, 110, 32, 57, 48, 48, 48]) ++ [48, 48, 32, 98, 121, 116, 101, 115]) [44, 32, 111, 114, 32, 102, 111, 114] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 32 _ o ((([58, 32, 109, 111, 114, 101, 32, 116] ++ [104, 97, 110, 32, 57, 48, 48, 48]) ++ [48, 48, 32, 98, 121, 116, 101, 115]) ++ [44, 32, 111, 114, 32, 102, 111, 114]) [32, 115, 111, 114, 116, 32, 49, 48] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 40 _ o (((([58, 32, 109, 111, 114, 101, 32, 116] ++ [104, 97, 110, 32, 57, 48, 48, 48]) ++ [48, 48, 32, 98, 121, 116, 101, 115]) ++ [44, 32, 111, 114, 32, 102, 111, 114]) ++ [32, 115, 111, 114, 116, 32, 49, 48]) [48, 48, 48, 48, 32, 108, 105, 110] hp rfl (by decide) (by decide +kernel),
    say_step x c 5 p 48 _ o ((((([58, 32, 109, 111, 114, 101, 32, 116] ++ [104, 97, 110, 32, 57, 48, 48, 48]) ++ [48, 48, 32, 98, 121, 116, 101, 115]) ++ [44, 32, 111, 114, 32, 102, 111, 114]) ++ [32, 115, 111, 114, 116, 32, 49, 48]) ++ [48, 48, 48, 48, 32, 108, 105, 110]) [101, 115] hp rfl (by decide) (by decide +kernel),
    pad_eq _ _ _ _ h0 hc, add_nat _ _ (by simp; omega), show sayBig = (((((([58, 32, 109, 111, 114, 101, 32, 116] ++ [104, 97, 110, 32, 57, 48, 48, 48]) ++ [48, 48, 32, 98, 121, 116, 101, 115]) ++ [44, 32, 111, 114, 32, 102, 111, 114]) ++ [32, 115, 111, 114, 116, 32, 49, 48]) ++ [48, 48, 48, 48, 32, 108, 105, 110]) ++ [101, 115]) by decide]; rfl
/-- **A message**: some bytes `a` of the input and then a text `K`. -/
theorem message_eq {f K} (hf : Says f K) (hK : Plain K) (hK' : K.any (· ≠ 32) = true) {x i e a} (c : UInt64) (o : List UInt8) (h : Seg x i e a) (h0 : 0 < c.toNat) (hc : c.toNat ≤ 253) :
    f x c (wide (len' x) x i e 0) (lead x c i e o) = o ++ rowBytes c.toNat .message (draw 0 (a ++ K)) := by
  have hl : a.length < 2 ^ 32 := by have := h.le; omega
  have hz : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨w1, w2, w3⟩ := wide_eq a (len' x) x i e 0 h h.fuel (by simp; omega)
  rw [hz] at w1 w2 w3; simp only [Nat.zero_add] at w1
  rw [hf _ _ _ _ h0 hc (by omega), lead, drw_inner a _ _ _ _ _ _ _ _ h h.fuel (by simp; omega), rowBytes, rows_strip _ h0, draw_inner a K hK', draw_plain K hK, w1, ← w3, hz]
  simp only [List.map_append, strip_append, List.length_append, Nat.zero_add, List.length_map, plains]
  simp [put, Bar.look, List.append_assoc]
theorem plain_says : (Plain sayUsage ∧ sayUsage.any (· ≠ 32) = true) ∧ (Plain sayTools ∧ sayTools.any (· ≠ 32) = true) ∧ (Plain sayFile ∧ sayFile.any (· ≠ 32) = true) ∧ (Plain sayInput ∧ sayInput.any (· ≠ 32) = true) ∧ (Plain sayBig ∧ sayBig.any (· ≠ 32) = true) := by
  unfold Plain; decide +kernel
/-- lines as rows of cells -/
def rowsBytes (n : Nat) (ls : List Line) : List UInt8 := ls.flatMap fun l => rowBytes n l.bar l.cells
theorem rowsBytes_append (n : Nat) (a b : List Line) : rowsBytes n (a ++ b) = rowsBytes n a ++ rowsBytes n b := by simp [rowsBytes]

/-! ## The lines of an output -/
theorem outputLines_nl (a b : Text) (h : 10 ∉ a) : ∀ l, outputLines l (a ++ 10 :: b) = .output (l ++ a) true :: outputLines [] b := by
  induction a with
  | nil => intro l; simp [outputLines]
  | cons c a ih => intro l; simp at h; rw [List.cons_append, outputLines, if_neg (Ne.symm h.1), ih h.2]; simp
theorem outputLines_last (a : Text) (h : 10 ∉ a) : ∀ l, l ++ a ≠ [] → outputLines l a = [.output (l ++ a) false] := by
  induction a with
  | nil => intro l hl; simp at hl; simp [outputLines, hl]
  | cons c a ih => intro l hl; simp at h; rw [outputLines, if_neg (Ne.symm h.1), ih h.2 _ (by simp)]; simp
/-- the first line `a` of an output `l`, and the rest `b` -/
theorem output_step {x i e l} (h : Seg x i e l) (hl : l ≠ []) :
    ∃ a b q, outputLines [] l = .output a q :: outputLines [] b ∧ b.length < l.length ∧ Seg x i (lineEnd (len' x) x i e) a ∧ Seg x (nextLine (lineEnd (len' x) x i e) e) e b ∧
      (lineEnd (len' x) x i e < e ↔ q = true) ∧ l.length = a.length + q.toNat + b.length := by
  obtain ⟨a, b, _, h2, h3, h4, h5, h6⟩ := line_step h hl
  have l1 := h.le; have l2 := h4.le
  rcases h6 with ⟨h6, h7⟩ | h6
  · subst h6; subst h7
    refine ⟨l, [], false, ?_, h3, h4, h5, ?_, by simp⟩
    · rw [outputLines_last l h2 [] (by simpa using hl)]; rfl
    · rw [lt64]; simp; omega
  · refine ⟨a, b, true, ?_, h3, h4, h5, ?_, by rw [h6]; simp; omega⟩
    · rw [h6, outputLines_nl a b h2]; rfl
    · rw [lt64]; subst h6; simp at l1 ⊢; omega
theorem count_eq (l : Text) : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), Seg x i e l → l.length ≤ n → a.toNat + l.length < 2 ^ 40 → (count n x i e a).toNat = a.toNat + (outputLines [] l).length := by
  induction l using byLines with
  | nil => intro n x i e a h _ _; cases n <;> simp [count, h.nil, outputLines]
  | more l hl ih =>
    intro n x i e a h hn ha
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨t, b, q, h1, h2, h3, h4, _, _⟩ := output_step h hl
      have e1 := add_nat a 1 (by simp; omega)
      rw [count, if_pos (h.pos hl), ih b h2 n x _ e _ h4 (by omega) (by rw [e1]; simp; omega), e1, h1]; simp; omega
theorem sizes_eq (l : Text) : ((outputLines [] l).map Line.size).sum = l.length ∧ (outputLines [] l).length ≤ l.length := by
  induction l using byLines with
  | nil => simp [outputLines]
  | more l hl ih =>
    rcases lineCases l with h | ⟨a, b, rfl, h⟩
    · rw [outputLines_last l h [] (by simpa using hl)]; have := List.length_pos_iff.2 hl; simp [Line.size]; omega
    · rw [outputLines_nl a b h]; have := ih b (by simp; omega); simp [Line.size, this.1]; omega
theorem num_eq (n : Nat) (x : List UInt8) : ∀ (a : UInt64) (o : List UInt8), a.toNat < 10 ^ n → 0 < n → num n x a o = o ++ (digits a.toNat).flatMap fun b => [b, 1] := by
  induction n with
  | zero => intro a o _ h; omega
  | succ n ih =>
    intro a o h _
    have hd : ∀ k : UInt64, (48 + k).toUInt8 = (48 + k.toNat).toUInt8 := by
      intro k; apply UInt8.toNat_inj.1; simp [UInt64.toNat_add, Nat.toUInt8]
    rw [num, digits]; simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; split
    · simp [put, hd]
    · have hn : 0 < n := by cases n with | zero => simp at h; omega | succ n => omega
      rw [ih _ _ (by rw [UInt64.toNat_div]; simp only [UInt64.reduceToNat]; rw [Nat.pow_succ] at h; omega) hn, UInt64.toNat_div]
      simp [put, hd, UInt64.toNat_mod]
theorem digits_plain (n : Nat) : ∀ b ∈ digits n, 48 ≤ b ∧ b < 58 := by
  have : ∀ k : Fin 10, 48 ≤ (48 + k.1).toUInt8 ∧ (48 + k.1).toUInt8 < 58 := by decide
  fun_induction digits n with
  | case1 n h => intro b hb; rw [List.mem_singleton] at hb; subst hb; exact this ⟨n, h⟩
  | case2 n h ih =>
    intro b hb; rcases List.mem_append.1 hb with hb | hb
    · exact ih b hb
    · rw [List.mem_singleton] at hb; subst hb; exact this ⟨n % 10, Nat.mod_lt _ (by decide)⟩
theorem plain_look (l : List UInt8) (n : Nat) (w : UInt8) (p : Nat) (h : p + l.length ≤ n) : strip n w p ((plains l).map Cell.duo) = l.flatMap fun b => [b, 1] := by
  rw [strip_plain _ _ _ _ (by simpa [plains] using h)]; simp [plains, Cell.duo, List.flatMap_map]
/-- a yellow line: `A B` between the two numbers, `Z` at the end -/
theorem tally_eq {x i e l A B Z} (c a b t z : UInt64) (o : List UInt8) (h : Seg x i e l) (h0 : 45 ≤ c.toNat) (hc : c.toNat ≤ 253) (hl : l.length < 1000000)
    (hA : letters 8 a = A ∧ A.length = 8) (hB : letters 8 b = B ∧ t.toNat = 8 + B.length ∧ B.length ≤ 7) (hZ : letters 8 z = Z ∧ Z.length = 6) (hp : (∀ q ∈ A ++ B ++ Z, 32 ≤ q ∧ q < 127) ∧ Z.getLast? ≠ some 32) :
    tally x c i e a b t z o = o ++ rowBytes c.toNat .more (draw 0 (digits (outputLines [] l).length ++ (A ++ B) ++ digits l.length ++ (txt " bytes: " ++ Z))) := by
  have hn := count_eq l (len' x) x i e 0 h h.fuel (by simp; omega)
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [hz, Nat.zero_add] at hn
  have hs := (sizes_eq l).2
  have hb : (e - i).toNat = l.length := h.size
  have k1 := digits_len 6 (outputLines [] l).length (by omega); have k2 := digits_len 6 l.length (by omega)
  have d1 := digitCount_eq 20 (count (len' x) x i e 0) (by rw [hn]; omega) (by decide) (by decide)
  have d2 := digitCount_eq 20 (e - i) (by rw [hb]; omega) (by decide) (by decide)
  rw [hn] at d1; rw [hb] at d2
  generalize hC : digits (outputLines [] l).length = C at *; generalize hD : digits l.length = D at *
  obtain ⟨a1, a2⟩ := hA; obtain ⟨b1, b2, b3⟩ := hB; obtain ⟨z1, z2⟩ := hZ
  have e1 := add_nat (digitCount 20 (count (len' x) x i e 0)) 8 (by simp; omega)
  have e2 := add_nat (digitCount 20 (count (len' x) x i e 0)) t (by omega)
  have e3 := add_nat (digitCount 20 (count (len' x) x i e 0) + t) (digitCount 20 (e - i)) (by rw [e2]; omega)
  have e4 := add_nat (digitCount 20 (count (len' x) x i e 0) + t + digitCount 20 (e - i)) 14 (by rw [e3, e2]; simp; omega)
  have e5 := add_nat (digitCount 20 (count (len' x) x i e 0) + t + digitCount 20 (e - i)) 8 (by rw [e3, e2]; simp; omega)
  rw [e2] at e3; rw [e3] at e4 e5; simp only [UInt64.reduceToNat, d1, d2, b2] at e1 e2 e3 e4 e5
  have t' : txt " bytes: " = [32, 98, 121, 116, 101, 115, 58, 32] := by decide
  have pl : Plain (C ++ (A ++ B) ++ D ++ (txt " bytes: " ++ Z)) := by
    have ds : ∀ n, ∀ b ∈ digits n, 32 ≤ b ∧ b < 127 := fun n b hb => by
      have := digits_plain n b hb; simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *; omega
    have r2 : ∀ b ∈ txt " bytes: ", 32 ≤ b ∧ b < 127 := by decide
    refine ⟨fun b hb => ?_, ?_⟩
    · simp only [List.mem_append] at hb; rcases hb with ((hb | hb) | hb) | (hb | hb)
      · exact ds _ b (hC ▸ hb)
      · exact hp.1 b (by simp only [List.mem_append]; exact .inl hb)
      · exact ds _ b (hD ▸ hb)
      · exact r2 b hb
      · exact hp.1 b (by simp only [List.mem_append]; exact .inr hb)
    · rw [List.getLast?_append, List.getLast?_append]
      cases q : Z.getLast? with
      | none => rw [List.getLast?_eq_none_iff.1 q] at z2; simp at z2
      | some y => rw [q] at hp; simpa using hp.2
  unfold tally; simp only []
  rw [pad_eq _ _ _ _ (by omega) hc, lit_eq _ _ _ _ _ _ _ (by rw [e5]; omega), lit_eq _ _ _ _ _ _ _ (by rw [e3]; omega), num_eq 20 _ _ _ (by rw [hb]; omega) (by decide), lit_eq _ _ _ _ _ _ _ (by rw [e1]; omega), lit_eq _ _ _ _ _ _ _ (by rw [d1]; omega), num_eq 20 _ _ _ (by rw [hn]; omega) (by decide), hn, hb, hC, hD, e1, d1, e3, e4, e5, a1, b1, z1]
  rw [show letters 8 _ = txt " bytes: " by decide +kernel]
  rw [plain_look _ _ _ _ (by omega), plain_look _ _ _ _ (by omega), plain_look _ _ _ _ (by rw [t']; simp; omega), plain_look _ _ _ _ (by omega)]
  simp only [rowBytes]
  rw [rows_strip _ (by omega), draw_plain _ pl, plain_look _ _ _ _ (by rw [t']; simp; omega), t']
  simp [put, Bar.look, plains, Nat.add_assoc]
  congr 1; omega
theorem more_eq {x i e l} (c : UInt64) (o : List UInt8) (h : Seg x i e l) (h0 : 45 ≤ c.toNat) (hc : c.toNat ≤ 253) (hl : l.length < 1000000) :
    more x c i e o = o ++ rowBytes c.toNat .more (Line.more (outputLines [] l).length l.length).cells := by
  rw [more, tally_eq c _ _ _ _ o h h0 hc hl (A := [32, 109, 111, 114, 101, 32, 108, 105]) (B := [110, 101, 115, 44, 32]) (Z := [67, 116, 114, 108, 45, 70]) ⟨by decide +kernel, rfl⟩ ⟨by decide +kernel, rfl, by decide⟩ ⟨by decide +kernel, rfl⟩ (by decide)]
  rw [Line.cells, show txt " more lines, " = [32, 109, 111, 114, 101, 32, 108, 105] ++ [110, 101, 115, 44, 32] by decide, show txt " bytes: Ctrl-F" = txt " bytes: " ++ [67, 116, 114, 108, 45, 70] by decide]
theorem early_eq {x i e l} (c : UInt64) (o : List UInt8) (h : Seg x i e l) (h0 : 45 ≤ c.toNat) (hc : c.toNat ≤ 253) (hl : l.length < 1000000) :
    early x c i e o = o ++ rowBytes c.toNat .more (Line.before (outputLines [] l).length l.length).cells := by
  rw [early, tally_eq c _ _ _ _ o h h0 hc hl (A := [32, 108, 105, 110, 101, 115, 32, 98]) (B := [101, 102, 111, 114, 101, 44, 32]) (Z := [67, 116, 114, 108, 45, 66]) ⟨by decide +kernel, rfl⟩ ⟨by decide +kernel, rfl, by decide⟩ ⟨by decide +kernel, rfl⟩ (by decide)]
  rw [Line.cells, show txt " lines before, " = [32, 108, 105, 110, 101, 115, 32, 98] ++ [101, 102, 111, 114, 101, 44, 32] by decide, show txt " bytes: Ctrl-B" = txt " bytes: " ++ [67, 116, 114, 108, 45, 66] by decide]
/-- **An output is shown as the specification says**: `n` rows of room, and the count of the rest. -/
theorem out_eq (s : Screen) (c : UInt64) (hs : s.cols = c.toNat) (h0 : 45 ≤ c.toNat) (hc : c.toNat ≤ 253) (l : Text) : ∀ (k : Nat) (x : List UInt8) (i e n : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ k → l.length < 1000000 → n.toNat < 1000 →
    out k x c i e n o = o ++ rowsBytes c.toNat (fit s n.toNat (outputLines [] l)) := by
  induction l using byLines with
  | nil => intro k x i e n o h _ _ _; cases k <;> simp [out, h.nil, outputLines, fit, rowsBytes]
  | more l hl ih =>
    intro k x i e n o h hk hm hn
    cases k with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ k =>
      obtain ⟨a, b, q, h1, h2, h3, h4, h5, h6⟩ := output_step h hl
      have hz : (0 : UInt64).toNat = 0 := rfl
      obtain ⟨w1, w2, _⟩ := wide_eq a (len' x) x i _ 0 h3 h3.fuel (by simp; omega)
      rw [hz] at w1 w2; simp only [Nat.zero_add] at w1
      have hq : (lineEnd (len' x) x i e < e) = (q = true) := propext h5
      -- the line as cells, and its height
      have hcells : (Line.output a q).cells = draw 0 a ++ if (if q = true then 0 else 37 : UInt64) = 0 then [] else [⟨(if q = true then 0 else 37 : UInt64).toUInt8, true⟩] := by cases q <;> simp [Line.cells] <;> rfl
      have hlen : (wide (len' x) x i (lineEnd (len' x) x i e) 0 + (if q = true then 0 else 1)).toNat = (Line.output a q).cells.length := by
        rw [add_nat _ _ (by rw [w1]; cases q <;> simp <;> omega), w1, hcells]; cases q <;> simp
      have hh := hgt_eq c _ (by omega) .output (Line.output a q).cells hlen (by rw [← hlen, add_nat _ _ (by rw [w1]; cases q <;> simp <;> omega), w1]; cases q <;> simp <;> omega)
      have hr : (Line.rows s (.output a q)).length = (fold c.toNat .output (Line.output a q).cells).length := by rw [Line.rows, hs]; rfl
      rw [out, if_pos (h.pos hl)]; simp only [hq]
      rw [h1, fit, hr, ← hh]
      simp only [UInt64.le_iff_toNat_le]
      generalize hgt c (wide (len' x) x i (lineEnd (len' x) x i e) 0 + (if q = true then 0 else 1)) = H at *
      by_cases hf : H.toNat ≤ n.toNat
      · rw [if_pos hf, if_pos hf, ih b h2 k x _ e _ _ h4 (by omega) (by omega) (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hf)]; omega), row_eq c 4 _ .output o h3 (by omega) hc rfl (by omega) (by split <;> decide), ← hcells, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hf)]
        simp only [rowsBytes, List.flatMap_cons, List.append_assoc]; rfl
      · rw [if_neg hf, if_neg hf, more_eq c o h h0 hc hm]
        have := (sizes_eq l).1; rw [h1] at this
        rw [this, h1]; simp [rowsBytes, Line.bar]
end Step
