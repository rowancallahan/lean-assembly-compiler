-- SPDX-License-Identifier: GPL-2.0-only
import Fonts
import Picture
/-! # The three fonts are `Apart`: any two letters differ, also after the colours are mixed. Six or seven pixels are enough to see it. -/
def inks : List (Option Cell) := none :: (List.range 94).flatMap fun k => [some ⟨(33 + k).toUInt8, false⟩, some ⟨(33 + k).toUInt8, true⟩]
/-- the colours of the pixels `ps` in one number -/
def finger (s : Screen) (ps : List (Nat × Nat)) (i : Option Cell) : Nat :=
  ps.foldl (fun a p => let c := ink s i p.1 p.2; ((a * 256 + c.1) * 256 + c.2.1) * 256 + c.2.2) 0
def distinct : List Nat → Bool | [] => true | a :: l => l.all (a != ·) && distinct l
theorem inks_all : ∀ i : Option Cell, (∀ c, i = some c → Good c) → i ∈ inks := by
  have h : ∀ k : Fin 256, ∀ d : Bool, 32 < UInt8.ofFin k ∧ UInt8.ofFin k < 127 → some ⟨UInt8.ofFin k, d⟩ ∈ inks := by decide +kernel
  intro i hi; cases i with
  | none => simp [inks]
  | some c => obtain ⟨b, d⟩ := c; exact h b.toFin d (hi _ rfl)
theorem distinct_inj {A : Type} (f : A → Nat) (l : List A) (h : distinct (l.map f) = true) : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons c l ih =>
    simp only [List.map_cons, distinct, Bool.and_eq_true, List.all_eq_true, List.mem_map, bne_iff_ne] at h
    intro a ha b hb q
    rcases List.mem_cons.1 ha with ka | ka <;> rcases List.mem_cons.1 hb with kb | kb
    · rw [ka, kb]
    · subst ka; exact absurd q (h.1 _ ⟨b, kb, rfl⟩)
    · subst kb; exact absurd q.symm (h.1 _ ⟨a, ka, rfl⟩)
    · exact ih h.2 a ka b kb q
theorem finger_eq (s : Screen) (ps : List (Nat × Nat)) (i j : Option Cell) (h : ∀ p ∈ ps, ink s i p.1 p.2 = ink s j p.1 p.2) : finger s ps i = finger s ps j := by
  unfold finger; generalize 0 = a; induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons]; rw [h p (by simp)]; exact ih (fun q hq => h q (by simp [hq])) _
theorem apart_of (s : Screen) (ps : List (Nat × Nat)) (hw : 0 < s.w) (hh : 0 < s.h) (hb : ∀ x y, s.font 32 x y = 0) (h1 : ∀ p ∈ ps, p.1 < s.w ∧ p.2 < s.h) (h2 : distinct (inks.map (finger s ps)) = true) : Apart s :=
  ⟨hw, hh, hb, fun i j hi hj h => distinct_inj _ _ h2 i (inks_all i hi) j (inks_all j hj) (finger_eq s ps i j fun p hp => h _ (h1 p hp).1 _ (h1 p hp).2)⟩
theorem blank_of (w : Nat) (l : List Nat) (x y : Nat) : fontOf w (0 :: l) 32 x y = 0 := by
  show (0 >>> _) % 256 = 0; rw [Nat.zero_shiftRight]
theorem small_apart (cols rows : Nat) : Apart (small cols rows) :=
  apart_of _ [(5, 8), (3, 12), (2, 4), (3, 7), (3, 14), (2, 3), (1, 9)] (show 0 < 8 by decide) (show 0 < 18 by decide) (blank_of _ _) (show ∀ p ∈ [(5, 8), (3, 12), (2, 4), (3, 7), (3, 14), (2, 3), (1, 9)], p.1 < 8 ∧ p.2 < 18 by decide)
    (show distinct (inks.map (finger (small 1 1) [(5, 8), (3, 12), (2, 4), (3, 7), (3, 14), (2, 3), (1, 9)])) = true by decide +kernel)
theorem medium_apart (cols rows : Nat) : Apart (medium cols rows) :=
  apart_of _ [(7, 15), (6, 9), (3, 6), (4, 11), (4, 16), (3, 3), (1, 18)] (show 0 < 11 by decide) (show 0 < 24 by decide) (blank_of _ _) (show ∀ p ∈ [(7, 15), (6, 9), (3, 6), (4, 11), (4, 16), (3, 3), (1, 18)], p.1 < 11 ∧ p.2 < 24 by decide)
    (show distinct (inks.map (finger (medium 1 1) [(7, 15), (6, 9), (3, 6), (4, 11), (4, 16), (3, 3), (1, 18)])) = true by decide +kernel)
theorem large_apart (cols rows : Nat) : Apart (large cols rows) :=
  apart_of _ [(10, 25), (9, 16), (5, 15), (6, 7), (11, 17), (6, 28)] (show 0 < 17 by decide) (show 0 < 37 by decide) (blank_of _ _) (show ∀ p ∈ [(10, 25), (9, 16), (5, 15), (6, 7), (11, 17), (6, 28)], p.1 < 17 ∧ p.2 < 37 by decide)
    (show distinct (inks.map (finger (large 1 1) [(10, 25), (9, 16), (5, 15), (6, 7), (11, 17), (6, 28)])) = true by decide +kernel)
