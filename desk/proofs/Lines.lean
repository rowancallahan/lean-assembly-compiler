-- SPDX-License-Identifier: GPL-2.0-only
import Steps
import ProgramPaint
/-! # Lines of pixels, and letters -/
namespace Desk
/-- the 4 bytes of a colour, in the order of the screen: byte 76 of the input says if red comes first -/
def dots (x : List UInt8) (c : Colour) : List UInt8 := Paint.dot x c []
theorem dot_eq (x c o) : Paint.dot x c o = o ++ dots x c := by unfold dots Paint.dot; split <;> simp [put]
theorem fill_eq (x : List UInt8) (c : Colour) : ∀ n e o, e ≤ n → e < BIG → Paint.fill n x c (u e) o = o ++ (List.range' 0 e).flatMap fun _ => dots x c := by
  have k : ∀ e i, (List.range' i e).flatMap (fun _ => dots x c) = (List.range' 0 e).flatMap (fun _ => dots x c) := by intro e; induction e with | zero => intro i; rfl | succ e ih => intro i; rw [List.range'_succ, List.range'_succ, List.flatMap_cons, List.flatMap_cons, ih, ih (0 + 1)]
  intro n; induction n with
  | zero => intro e o h _; obtain rfl : e = 0 := by omega
            simp [Paint.fill]
  | succ n ih =>
    intro e o h hb; rw [Paint.fill, show (0 : UInt64) = u 0 from rfl]; simp only [u_lt (show 0 < BIG by decide) hb]
    by_cases c' : 0 < e
    · rw [if_pos c', show (1 : UInt64) = u 1 from rfl, u_sub hb (by omega), ih _ _ (by omega) (by omega), dot_eq, List.append_assoc]; congr 1
      obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
      rw [List.range'_succ, List.flatMap_cons, Nat.add_sub_cancel, k m (0 + 1)]
    · rw [if_neg c', show e = 0 by omega]; simp
theorem span_eq (x : List UInt8) (k a b s c : UInt64) : ∀ n i e o, i ≤ e → e - i ≤ n → e < BIG →
    Paint.span n x k a b s c (u i) (u e) o = o ++ (List.range' i (e - i)).flatMap fun j => dots x (Paint.pix x k a b s c (u e) (u j)) := by
  intro n; induction n with
  | zero => intro i e o h1 h2 _; rw [Paint.span, show e - i = 0 by omega]; simp
  | succ n ih =>
    intro i e o h1 h2 h3; rw [Paint.span]; simp only [u_lt (Nat.lt_of_le_of_lt h1 h3) h3]
    by_cases d : i < e
    · rw [if_pos d, show (1 : UInt64) = u 1 from rfl, u_add, ih _ _ _ (by omega) (by omega) h3, dot_eq, show e - i = (e - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]
    · rw [if_neg d, show e - i = 0 by omega]; simp
/-- a line of `w` pixels -/
def drawn (x : List UInt8) (w : Nat) (f : Nat → Colour) : List UInt8 := (List.range' 0 w).flatMap fun a => dots x (f a)
theorem flat_congr {A B : Type} {l : List A} {F G : A → List B} (h : ∀ a ∈ l, F a = G a) : l.flatMap F = l.flatMap G := by
  induction l with | nil => rfl | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]
theorem drawn_congr {x w} {f g : Nat → Colour} (h : ∀ a, a < w → f a = g a) : drawn x w f = drawn x w g := flat_congr fun a ha => by rw [h a (by simpa using ha)]
theorem drawn_add (x : List UInt8) (n m : Nat) (f : Nat → Colour) : drawn x (n + m) f = drawn x n f ++ drawn x m fun a => f (n + a) := by
  unfold drawn; rw [show List.range' 0 (n + m) = List.range' 0 n ++ (List.range' 0 m).map (n + ·) by rw [List.map_add_range', ← List.range'_append_1]; simp, List.flatMap_append, List.flatMap_map]
theorem drawn_split (x : List UInt8) (n m w : Nat) (f : Nat → Colour) (h : n + m = w) : drawn x w f = drawn x n f ++ drawn x m fun a => f (n + a) := by subst h; exact drawn_add x n m f
/-- a line that is letters, a line of a picture, .., or nothing -/
theorem line_eq (x : List UInt8) (C : Prop) [Decidable C] (k a b s c : UInt64) (w : Nat) (hw : w < 65536) (o : List UInt8) :
    (if C then Paint.span 65536 x k a b s c 0 (u w) o else Paint.fill 65536 x 0 (u w) o) = o ++ drawn x w fun i => if C then Paint.pix x k a b s c (u w) (u i) else 0 := by
  split
  · next h => rw [show (0 : UInt64) = u 0 from rfl, span_eq x k a b s c 65536 0 w o (Nat.zero_le _) (by omega) (by unfold BIG; omega), Nat.sub_zero]; simp only [drawn, if_pos h]
  · next h => rw [fill_eq x 0 65536 w o (by omega) (by unfold BIG; omega)]; simp only [drawn, if_neg h]

/-- the font that stands at `f` in the input -/
def fontOf (x : List UInt8) (f : Nat) : Font := ⟨at' x f, at' x (f + 1), fun c i j => if 32 ≤ c ∧ c < 127 then at' x (f + 2 + ((c - 32) * at' x (f + 1) + j) * at' x f + i) else 0⟩
theorem ink_eq (x : List UInt8) (f c i j : Nat) (hf : f < 4294967296) (hc : c < 256) (hi : i < 65536) (hj : j < 65536) : Paint.ink x (u f) (u c) (u i) (u j) = u ((fontOf x f).ink c i j) := by
  have g0 := at_lt x f; have g1 := at_lt x (f + 1)
  have B : ∀ n, n < 2 ^ 63 → n < BIG := fun n h => by unfold BIG; omega
  unfold Paint.ink fontOf; dsimp only
  simp only [show (32 : UInt64) = u 32 from rfl, show (127 : UInt64) = u 127 from rfl, show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl, u_le (show 32 < BIG by decide) (B c (by omega)), u_lt (B c (by omega)) (show 127 < BIG by decide), Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h =>
    have m1 : (c - 32) * at' x (f + 1) ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
    have m2 : ((c - 32) * at' x (f + 1) + j) * at' x f ≤ 200000 * 256 := Nat.mul_le_mul (by omega) (by omega)
    rw [u_sub (B c (by omega)) h.1, u_add, u_add, rd_u x (B _ (by omega)), rd_u x (B _ (by omega)), u_mul, u_add, u_mul, u_add, u_add, rd_u x (B _ (by omega))]
  · rfl
end Desk
