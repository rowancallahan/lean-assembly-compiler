-- SPDX-License-Identifier: GPL-2.0-only
import ProgramCmp
import Cmp
/-! # nano/cmp.lean does what spec/Cmp.lean says -/
namespace Tool.cmp
theorem lit_any (x : List UInt8) (n : Nat) : ∀ s o, lit n x s o = o ++ lit n [] s [] := by
  induction n with
  | zero => intro s o; simp [lit]
  | succ n ih => intro s o; rw [lit]; split
                 · rename_i q; rw [lit, if_pos q]; simp
                 · rw [ih (s >>> 8) (put o _)]; conv => rhs; rw [lit, if_neg (by assumption)]
                   have : ∀ (n : Nat) s o, lit n [] s o = o ++ lit n [] s [] := by
                     intro n; induction n with
                     | zero => intro s o; simp [lit]
                     | succ n ih => intro s o; rw [lit, lit]; split; simp; rw [ih _ (put o _), ih _ (put [] _)]; simp [put]
                   rw [this n _ (put [] _)]; simp [put]
/-- the constants are the texts of the specification -/
theorem says (x : List UInt8) (o : List UInt8) : two x o = o ++ Cmp.say "cmp takes two files\n" ∧ same x o = o ++ Cmp.say "the same, " ∧ bytes x o = o ++ Cmp.say " bytes\n" ∧ one x o = o ++ Cmp.say "the first file ends after " ∧
    on x o = o ++ Cmp.say " bytes, the second goes on\n" ∧ snd x o = o ++ Cmp.say "the second file ends after " ∧ fst x o = o ++ Cmp.say " bytes, the first goes on\n" ∧ place x o = o ++ Cmp.say "they differ at byte " ∧ line x o = o ++ Cmp.say ", in line " := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [two, same, bytes, one, on, snd, fst, place, line, lit_any x, List.append_assoc] <;> congr 1 <;> decide +kernel
theorem common_le (f : List UInt8) : ∀ g, Cmp.common f g ≤ f.length ∧ Cmp.common f g ≤ g.length := by
  induction f with
  | nil => intro g; simp [Cmp.common]
  | cons a f ih => intro g; cases g with
    | nil => simp [Cmp.common]
    | cons b g => have := ih g; simp only [Cmp.common]; split <;> simp <;> omega
theorem alike_eq (f : List UInt8) : ∀ (n : Nat) (g x : List UInt8) (i e j d : UInt64), Seg x i e f → Seg x j d g → f.length ≤ n → (alike n x i e j d).toNat = i.toNat + Cmp.common f g := by
  induction f with
  | nil => intro n g x i e j d h _ _; cases n <;> simp [alike, Cmp.common, h.nil]
  | cons a f ih =>
    intro n g x i e j d h h' hn
    obtain ⟨h1, h2, h3, h4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      cases g with
      | nil => simp [alike, Cmp.common, h'.nil]
      | cons b g =>
        obtain ⟨g1, g2, g3, _⟩ := h'.cons
        rw [alike, if_pos (by simp [h1, g1]), h2, g2]; simp only [beq_iff_eq, u8c, Cmp.common]
        by_cases c : a = b
        · rw [if_pos c, if_pos c, ih n g x _ e _ d h3 g3 (by simpa using hn), h4]; omega
        · rw [if_neg c, if_neg c]; rfl
theorem newlines_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), Seg x i e l → l.length ≤ n → a.toNat + l.length < 2 ^ 33 → (newlines n x i e a).toNat = a.toNat + l.count 10 := by
  induction l with
  | nil => intro n x i e a h _ _; cases n <;> simp [newlines, h.nil]
  | cons b l ih =>
    intro n x i e a h hn ha
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at ha
      have e1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      rw [newlines, if_pos h1, h2, ih n x _ e _ h3 (by simpa using hn) (by split <;> omega)]; simp only [beq_iff_eq, show (10 : UInt64) = (10 : UInt8).toUInt64 from rfl, u8c, List.count_cons]
      by_cases hb : b = 10
      · rw [if_pos hb, if_pos hb, e1]; omega
      · rw [if_neg hb, if_neg hb]; rfl
theorem tell_eq (x f g : List UInt8) (i e d : UInt64) (h : Seg x i e f) (h' : Seg x (e + 4) d g) : tell x i e d (alike (len' x) x i e (e + 4) d) = (Cmp.spec [] [f, g] []).1 :: (Cmp.spec [] [f, g] []).2 := by
  have a := alike_eq f _ g x i e (e + 4) d h h' h.fuel
  obtain ⟨c1, c2⟩ := common_le f g
  have l1 := h.le; have l2 := h'.le
  generalize hp : alike (len' x) x i e (e + 4) d = p at a ⊢
  simp only [Cmp.spec]; generalize hk : Cmp.common f g = k at *
  have s1 : (p - i).toNat = k := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
  have s2 : (d - (e + 4)).toNat = g.length := h'.size
  have e1 : (p == e) = decide (k = f.length) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; omega
  have e2 : (p - i == d - (e + 4)) = decide (k = g.length) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, s1, s2]
  obtain ⟨-, t2, t3, t4, t5, t6, t7, t8, t9⟩ : _ := says x []
  have T := says x
  unfold tell; rw [e1, e2]
  by_cases q1 : k = f.length <;> by_cases q2 : k = g.length
  · rw [if_pos (by simp [← q1, ← q2]), if_pos ⟨q1, q2⟩, (T _).2.2.1, dec20, (T _).2.1, s1]; simp [put]
  · rw [if_neg (by simp [q2]), if_pos (by simp [q1]), if_neg (fun z => q2 z.2), if_pos q1, (T _).2.2.2.2.1, dec20, (T _).2.2.2.1, s1]; simp [put]
  · rw [if_neg (by simp [q1]), if_neg (by simp [q1]), if_pos (by simp [q2]), if_neg (fun z => q1 z.1), if_neg q1, if_pos q2, (T _).2.2.2.2.2.2.1, dec20, (T _).2.2.2.2.2.1, s1]; simp [put]
  · have pre : Seg x i p (f.take k) := by
      have := h; rw [← List.take_append_drop k f] at this; obtain ⟨m, m1, _⟩ := this.append
      have ml := m1.le; rw [List.length_take] at ml
      rwa [show m = p from UInt64.toNat_inj.1 (by omega)] at m1
    have nl := newlines_eq (f.take k) (len' x) x i p 1 pre pre.fuel (by simp; omega)
    have s3 : (p - i + 1).toNat = k + 1 := by rw [UInt64.toNat_add, s1]; simp; omega
    rw [if_neg (by simp [q1]), if_neg (by simp [q1]), if_neg (by simp [q2]), if_neg (fun z => q1 z.1), if_neg q1, if_neg q2, dec20, (T _).2.2.2.2.2.2.2.2, dec20, (T _).2.2.2.2.2.2.2.1, s3, nl]
    simp [put, Nat.add_comm]
/-- **`cmp` is right**, for any files -/
theorem cmp_correct (fs : List (List UInt8)) (h : Fine [] fs []) : m (block [] fs []) = (Cmp.spec [] fs []).1 :: (Cmp.spec [] fs []).2 := by
  have hs := h.size
  have h0 := (Seg.all _ hs).of_eq (show block [] fs [] = 0 :: (fs.flatMap (fun f => size4 f.length ++ f) ++ []) by simp [block, words])
  have h1 := h0.cons.2.2.1.of_eq (List.append_nil _)
  rw [UInt64.zero_add] at h1
  generalize block [] fs [] = x at *
  have T := fun o => (says x o).1
  unfold m; dsimp only
  have one : ∀ e l, Seg x e (len x) l → (len x == e) = decide (l = []) := fun e l q => by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact q.empty_iff'
  have non : ∀ (f : List UInt8) (l : List (List UInt8)), (f :: l).flatMap (fun f => size4 f.length ++ f) ≠ [] := fun f l => by simp [size4]
  rw [one 1 _ h1]
  match fs with
  | [] => rw [if_pos (by simp), T]; rfl
  | f :: l =>
    rw [if_neg (by simpa using non f l)]
    obtain ⟨a1, a2, _⟩ := file_at (f := f) (l := l.flatMap (fun f => size4 f.length ++ f)) (h1.of_eq (by simp))
    have e5 : (1 : UInt64) + 4 + size x 1 = 5 + size x 1 := rfl
    have e5' : (1 : UInt64) + 4 = 5 := rfl
    rw [e5] at a1 a2; rw [e5'] at a1
    generalize 5 + size x 1 = e at *
    rw [show (e == len x) = decide (l.flatMap (fun f => size4 f.length ++ f) = []) by rw [← one e _ a2, Bool.beq_comm]]
    match l with
    | [] => rw [if_pos (by simp), T]; rfl
    | g :: r =>
      rw [if_neg (by simpa using non g r)]
      obtain ⟨b1, b2, _⟩ := file_at (f := g) (l := r.flatMap (fun f => size4 f.length ++ f)) (a2.of_eq (by simp))
      generalize e + 4 + size x e = d at *
      rw [show (d == len x) = decide (r.flatMap (fun f => size4 f.length ++ f) = []) by rw [← one d _ b2, Bool.beq_comm]]
      match r with
      | [] => rw [if_pos (by simp)]; exact tell_eq x f g 5 e d a1 b1
      | y :: r => rw [if_neg (by simpa using non y r), T]; rfl
end Tool.cmp
