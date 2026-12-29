-- SPDX-License-Identifier: GPL-2.0-only
import ProgramPixels
import Shown
import Picture
/-! # Theorem 1: nano/pixels.lean draws the rows of cells as `picture` says, and the two programs together show the session -/
namespace Pixels
/-- a colour as the program writes it -/
def bgr (c : Colour) : List UInt8 := [c.2.2.toUInt8, c.2.1.toUInt8, c.1.toUInt8, 0]
theorem flat_congr {A B : Type} {l : List A} {F G : A → List B} (h : ∀ a ∈ l, F a = G a) : l.flatMap F = l.flatMap G := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]
/-- pixel (x, y) of a cell with the letter `l` and the look `k`; `f`: the font's bytes, cells of `w` x `h` -/
def dotOf (f : List UInt8) (w h : Nat) (l k : UInt8) (x y : Nat) : Colour :=
  let a := (f.getD (((l.toNat - 32) * h + y) * w + x) 0).toNat
  if k = 1 then mix plain a else if k = 2 then mix dim a else if k = 3 then Bar.typed.pixel x y else if k = 4 then Bar.output.pixel x y else if k = 5 then Bar.message.pixel x y else if k = 6 then Bar.more.pixel x y else back
/-- the question to the program: `n` lines from `y` on, of the picture of the cells `g`, `c` in a row -/
def ask (c w h : UInt8) (y n : Nat) (f g : List UInt8) : List UInt8 := [c, w, h, (y / 256).toUInt8, y.toUInt8, (n / 256).toUInt8, n.toUInt8] ++ f ++ g

theorem plain_dot : ∀ a : UInt8, bgr (mix plain a.toNat) = [a, a, a, 0] := allBytes (by decide +kernel)
theorem dim_dot : ∀ a : UInt8, bgr (mix dim a.toNat) = [(part 200 a.toUInt64).toUInt8, (part 140 a.toUInt64).toUInt8, (part 90 a.toUInt64).toUInt8, 0] := allBytes (by decide +kernel)
theorem dot_eq (x : List UInt8) (r g b : UInt64) (o : List UInt8) : dot x r g b o = o ++ [b.toUInt8, g.toUInt8, r.toUInt8, 0] := by simp [dot, put]
theorem rd_getD (x : List UInt8) (p : UInt64) : rd x p = (x.getD p.toNat 0).toUInt64 := rfl
theorem nat_add (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 40) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
theorem nat_mul (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 40) : (a * b).toNat = a.toNat * b.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
/-- one line of a letter -/
theorem ink_eq (x : List UInt8) (k : UInt64) (f : Nat → Colour) (e : UInt64) (m : Nat) : ∀ (n : Nat) (q : UInt64) (j : Nat) (o : List UInt8), q.toNat + m = e.toNat → m ≤ n → e.toNat < 2 ^ 40 → (k = 1 ∨ k = 2) →
    (∀ i < m, f (j + i) = mix (if k = 1 then plain else dim) (x.getD (q.toNat + i) 0).toNat) → ink n x k q e o = o ++ (List.range' j m).flatMap fun p => bgr (f p) := by
  induction m with
  | zero => intro n q j o h _ _ _ _; have : ¬ q < e := by rw [lt64]; omega
            cases n <;> simp [ink, this]
  | succ m ih =>
    intro n q j o h hn he hk hf
    cases n with
    | zero => omega
    | succ n =>
      have h1 : q < e := by rw [lt64]; omega
      have e1 := nat_add q 1 (by simp; omega)
      have h0 := hf 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at h0
      rw [ink, if_pos h1]; simp only [rd_getD]
      rw [ih n (q + 1) (j + 1) _ (by rw [e1]; simp; omega) (by omega) he hk (fun i hi => by have := hf (i + 1) (by omega); rw [e1]; simp only [UInt64.reduceToNat]; rw [show q.toNat + 1 + i = q.toNat + (i + 1) by omega, show j + 1 + i = j + (i + 1) by omega]; exact this)]
      rw [List.range'_succ, List.flatMap_cons, h0, ← List.append_assoc]; congr 1
      rcases hk with rfl | rfl
      · rw [if_neg (by decide), if_pos rfl, plain_dot, dot_eq, u8]
      · rw [if_pos (by decide), if_neg (by decide), dim_dot, dot_eq]
/-- the pixels of a cell without a letter -/
def barOf (k : UInt8) (x y : Nat) : Colour := if k = 3 then Bar.typed.pixel x y else if k = 4 then Bar.output.pixel x y else if k = 5 then Bar.message.pixel x y else if k = 6 then Bar.more.pixel x y else back
theorem bar_eq (x : List UInt8) (k : UInt8) (y : UInt64) (m : Nat) : ∀ (n : Nat) (p : UInt64) (o : List UInt8), p.toNat + m = (rd x 1).toNat → m ≤ n →
    bar n x k.toUInt64 y p o = o ++ (List.range' p.toNat m).flatMap fun p => bgr (barOf k p y.toNat) := by
  induction m with
  | zero => intro n p o h _; have : ¬ p < rd x 1 := by rw [lt64]; omega
            cases n <;> simp [bar, this]
  | succ m ih =>
    intro n p o h hn
    cases n with
    | zero => omega
    | succ n =>
      have w := (x.getD 1 0).toNat_lt; have w : (rd x 1).toNat < 256 := by rw [rd_getD]; simpa using w
      have h1 : p < rd x 1 := by rw [lt64]; omega
      have e1 := nat_add p 1 (by simp; omega)
      rw [bar, if_pos h1, ih n (p + 1) _ (by rw [e1]; simp; omega) (by omega), e1, List.range'_succ, List.flatMap_cons, ← List.append_assoc]
      congr 1
      have k3 : (k.toUInt64 == 3) = decide (k = 3) := by rw [Bool.eq_iff_iff, show (3 : UInt64) = (3 : UInt8).toUInt64 from rfl]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
      have k4 : (k.toUInt64 == 4) = decide (k = 4) := by rw [Bool.eq_iff_iff, show (4 : UInt64) = (4 : UInt8).toUInt64 from rfl]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
      have k5 : (k.toUInt64 == 5) = decide (k = 5) := by rw [Bool.eq_iff_iff, show (5 : UInt64) = (5 : UInt8).toUInt64 from rfl]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
      have k6 : (k.toUInt64 == 6) = decide (k = 6) := by rw [Bool.eq_iff_iff, show (6 : UInt64) = (6 : UInt8).toUInt64 from rfl]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
      have n5 : (p < 5) = (p.toNat < 5) := by rw [lt64]; rfl
      have n2 : (p < 2) = (p.toNat < 2) := by rw [lt64]; rfl
      have y4 : (y % 4 < 2) = (y.toNat % 4 < 2) := by rw [lt64, UInt64.toNat_mod]; rfl
      have y12 : (y % 12 < 6) = (y.toNat % 12 < 6) := by rw [lt64, UInt64.toNat_mod]; rfl
      simp only [k3, k4, k5, k6, n5, n2, y4, y12, dot_eq, barOf]
      by_cases c3 : k = 3
      · subst c3; by_cases c : p.toNat < 5 <;> simp [Bar.pixel, bgr, back, c]
      by_cases c4 : k = 4
      · subst c4; by_cases c : p.toNat < 2 <;> simp [Bar.pixel, bgr, back, c]
      by_cases c5 : k = 5
      · subst c5; by_cases c : p.toNat < 5 <;> by_cases c' : y.toNat % 4 < 2 <;> simp [Bar.pixel, bgr, back, c, c']
      by_cases c6 : k = 6
      · subst c6; by_cases c : p.toNat < 5 <;> by_cases c' : y.toNat % 12 < 6 <;> simp [Bar.pixel, bgr, back, c, c']
      simp [c3, c4, c5, c6, bgr, back]
/-- the input, with its parts -/
structure Q (x : List UInt8) (c w h : UInt8) (f g : List UInt8) : Prop where
  c0 : rd x 0 = c.toUInt64
  w1 : rd x 1 = w.toUInt64
  h2 : rd x 2 = h.toUInt64
  font : ∀ i < f.length, x.getD (7 + i) 0 = f.getD i 0
  flen : f.length = 95 * w.toNat * h.toNat
  grid : ∀ i < g.length, x.getD (7 + f.length + i) 0 = g.getD i 0
  /-- only visible letters and the space are drawn -/
  letters : ∀ i, 2 * i + 1 < g.length → (g.getD (2 * i + 1) 0 = 1 ∨ g.getD (2 * i + 1) 0 = 2) → 32 ≤ g.getD (2 * i) 0 ∧ g.getD (2 * i) 0 < 127
theorem cell_eq {x c w h f g} (H : Q x c w h f g) (j : Nat) (i y : UInt64) (o : List UInt8) (hi : i.toNat = 7 + f.length + 2 * j) (hj : 2 * j + 1 < g.length) (hg : g.length < 2 ^ 32) (hy : y.toNat < h.toNat) :
    cell x i y o = o ++ (List.range' 0 w.toNat).flatMap fun p => bgr (dotOf f w.toNat h.toNat (g.getD (2 * j) 0) (g.getD (2 * j + 1) 0) p y.toNat) := by
  have hw := w.toNat_lt; have hh := h.toNat_lt
  have fl : f.length ≤ 95 * 255 * 255 := by rw [H.flen]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have e1 := nat_add i 1 (by simp; omega)
  have r0 : rd x i = (g.getD (2 * j) 0).toUInt64 := by rw [rd_getD, hi, H.grid _ (by omega)]
  have r1 : rd x (i + 1) = (g.getD (2 * j + 1) 0).toUInt64 := by rw [rd_getD, e1, hi]; simp only [UInt64.reduceToNat]; rw [show 7 + f.length + 2 * j + 1 = 7 + f.length + (2 * j + 1) by omega, H.grid _ hj]
  have L := H.letters j hj
  generalize g.getD (2 * j) 0 = l at *; generalize g.getD (2 * j + 1) 0 = k at *
  have k1 : (k.toUInt64 == 1 || k.toUInt64 == 2) = decide (k = 1 ∨ k = 2) := by
    rw [Bool.eq_iff_iff, show (1 : UInt64) = (1 : UInt8).toUInt64 from rfl, show (2 : UInt64) = (2 : UInt8).toUInt64 from rfl]; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, u8c]
  unfold cell; simp only [r0, r1, H.w1, H.h2, k1, decide_eq_true_eq]
  by_cases hk : k = 1 ∨ k = 2
  · rw [if_pos hk]
    obtain ⟨l1, l2⟩ := L hk
    have l1 := UInt8.le_iff_toNat_le.1 l1; have l2 := UInt8.lt_iff_toNat_lt.1 l2; simp only [UInt8.reduceToNat] at l1 l2
    have a1 : (l.toUInt64 - 32).toNat = l.toNat - 32 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
    have b1 : (l.toNat - 32) * h.toNat + y.toNat < 95 * h.toNat := by
      have : (l.toNat - 32 + 1) * h.toNat ≤ 95 * h.toNat := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this; omega
    have b2 : ((l.toNat - 32) * h.toNat + y.toNat) * w.toNat + w.toNat ≤ f.length := by
      have : ((l.toNat - 32) * h.toNat + y.toNat + 1) * w.toNat ≤ 95 * h.toNat * w.toNat := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this; rw [H.flen, Nat.mul_assoc, Nat.mul_comm w.toNat, ← Nat.mul_assoc]; omega
    have a2 : ((l.toUInt64 - 32) * h.toUInt64).toNat = (l.toNat - 32) * h.toNat := by rw [nat_mul _ _ (by rw [a1]; simp; omega), a1]; simp
    have a3 : ((l.toUInt64 - 32) * h.toUInt64 + y).toNat = (l.toNat - 32) * h.toNat + y.toNat := by rw [nat_add _ _ (by rw [a2]; omega), a2]
    have a4 : (((l.toUInt64 - 32) * h.toUInt64 + y) * w.toUInt64).toNat = ((l.toNat - 32) * h.toNat + y.toNat) * w.toNat := by rw [nat_mul _ _ (by rw [a3]; simp; omega), a3]; simp
    have a5 : (7 + ((l.toUInt64 - 32) * h.toUInt64 + y) * w.toUInt64).toNat = 7 + ((l.toNat - 32) * h.toNat + y.toNat) * w.toNat := by rw [nat_add _ _ (by rw [a4]; simp; omega), a4]; rfl
    have a6 : (7 + ((l.toUInt64 - 32) * h.toUInt64 + y) * w.toUInt64 + w.toUInt64).toNat = 7 + ((l.toNat - 32) * h.toNat + y.toNat) * w.toNat + w.toNat := by rw [nat_add _ _ (by rw [a5]; simp; omega), a5]; simp
    refine ink_eq x k.toUInt64 (fun p => dotOf f w.toNat h.toNat l k p y.toNat) _ w.toNat 256 _ 0 o (by rw [a5, a6]) (by omega) (by rw [a6]; omega) (by rcases hk with rfl | rfl; exact .inl rfl; exact .inr rfl) (fun i hi => ?_)
    rw [a5, Nat.zero_add, show 7 + ((l.toNat - 32) * h.toNat + y.toNat) * w.toNat + i = 7 + (((l.toNat - 32) * h.toNat + y.toNat) * w.toNat + i) by omega, H.font _ (by omega)]
    rcases hk with rfl | rfl <;> rfl
  · rw [if_neg hk]
    have := bar_eq x k y w.toNat 256 0 o (by rw [H.w1]; simp) (by omega)
    rw [show (0 : UInt64).toNat = 0 from rfl] at this; rw [this]
    simp only [not_or] at hk
    simp only [dotOf, barOf, if_neg hk.1, if_neg hk.2]
theorem line_eq {x c w h f g} (H : Q x c w h f g) (y e : UInt64) (hg : g.length < 2 ^ 32) (hy : y.toNat < h.toNat) (m : Nat) : ∀ (n j : Nat) (i : UInt64) (o : List UInt8), i.toNat = 7 + f.length + 2 * j → i.toNat + 2 * m = e.toNat → 2 * j + 2 * m ≤ g.length → m ≤ n →
    line n x i e y o = o ++ (List.range' j m).flatMap fun j => (List.range' 0 w.toNat).flatMap fun p => bgr (dotOf f w.toNat h.toNat (g.getD (2 * j) 0) (g.getD (2 * j + 1) 0) p y.toNat) := by
  have hw := w.toNat_lt; have hh := h.toNat_lt
  have fl : f.length ≤ 95 * 255 * 255 := by rw [H.flen]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  induction m with
  | zero => intro n j i o _ h2 _ _; have : ¬ i < e := by rw [lt64]; omega
            cases n <;> simp [line, this]
  | succ m ih =>
    intro n j i o h1 h2 h3 hn
    cases n with
    | zero => omega
    | succ n =>
      have e1 := nat_add i 2 (by simp; omega)
      rw [line, if_pos (by rw [lt64]; omega), ih n (j + 1) (i + 2) _ (by rw [e1, h1]; simp; omega) (by rw [e1]; simp; omega) (by omega) (by omega), cell_eq H j i y o h1 (by omega) hg hy, List.range'_succ, List.flatMap_cons, List.append_assoc]
/-- pixel (x, y) of the picture of the cells `g`, `c` in a row -/
def cellsPixel (f g : List UInt8) (c w h : Nat) (x y : Nat) : Colour := dotOf f w h (g.getD (2 * (y / h * c + x / w)) 0) (g.getD (2 * (y / h * c + x / w) + 1) 0) (x % w) (y % h)
theorem range_cells {A : Type} (w : Nat) (hw : 0 < w) (F : Nat → Nat → List A) (m : Nat) : ∀ j, (List.range' j m).flatMap (fun j => (List.range' 0 w).flatMap (F j)) = (List.range' (j * w) (m * w)).flatMap fun x => F (x / w) (x % w) := by
  have one : ∀ j, (List.range' 0 w).flatMap (F j) = (List.range' (j * w) w).flatMap fun x => F (x / w) (x % w) := by
    intro j; rw [show List.range' (j * w) w = (List.range' 0 w).map (j * w + ·) by rw [List.map_add_range']; simp, List.flatMap_map]
    refine flat_congr fun p hp => ?_
    have hp : p < w := by simpa using hp
    rw [show (j * w + p) / w = j by rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hp]; rfl, show (j * w + p) % w = p by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]]
  induction m with
  | zero => intro j; simp
  | succ m ih => intro j; rw [List.range'_succ, List.flatMap_cons, one, ih, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm (m * w), ← List.range'_append_1, List.flatMap_append]
theorem go_eq {x c w h f g} (H : Q x c w h f g) (hc : 0 < c.toNat) (hw0 : 0 < w.toNat) (hh0 : 0 < h.toNat) (hg : g.length < 2 ^ 32) (R : Nat) (hR : R * (2 * c.toNat) ≤ g.length) (hR' : R < 256) (e : UInt64) (he : e.toNat ≤ R * h.toNat) (m : Nat) : ∀ (n : Nat) (y : UInt64) (o : List UInt8), y.toNat + m = e.toNat → m ≤ n →
    go n x y e o = o ++ (List.range' y.toNat m).flatMap fun y => (List.range' 0 (c.toNat * w.toNat)).flatMap fun p => bgr (cellsPixel f g c.toNat w.toNat h.toNat p y) := by
  have hw := w.toNat_lt; have hh := h.toNat_lt; have hc' := c.toNat_lt
  have fl : f.length ≤ 95 * 255 * 255 := by rw [H.flen]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have eb : e.toNat ≤ 255 * 255 := Nat.le_trans he (Nat.mul_le_mul (by omega) (by omega))
  induction m with
  | zero => intro n y o h _; have : ¬ y < e := by rw [lt64]; omega
            cases n <;> simp [go, this]
  | succ m ih =>
    intro n y o h1 hn
    cases n with
    | zero => omega
    | succ n =>
      have e1 := nat_add y 1 (by simp; omega)
      rw [go, if_pos (by rw [lt64]; omega), ih n (y + 1) _ (by rw [e1]; simp; omega) (by omega), e1]
      simp only [H.c0, H.w1, H.h2]
      have q1 : (y / h.toUInt64).toNat = y.toNat / h.toNat := by rw [UInt64.toNat_div]; simp
      have q2 : (y % h.toUInt64).toNat = y.toNat % h.toNat := by rw [UInt64.toNat_mod]; simp
      have yR : y.toNat / h.toNat < R := (Nat.div_lt_iff_lt_mul hh0).2 (by omega)
      have c2 : (2 * c.toUInt64).toNat = 2 * c.toNat := by rw [nat_mul _ _ (by simp; omega)]; simp
      have s1 : y.toNat / h.toNat * (2 * c.toNat) + 2 * c.toNat ≤ g.length := by
        have : (y.toNat / h.toNat + 1) * (2 * c.toNat) ≤ R * (2 * c.toNat) := Nat.mul_le_mul_right _ yR
        rw [Nat.add_mul] at this; omega
      have p1 : (95 * w.toUInt64).toNat = 95 * w.toNat := by rw [nat_mul _ _ (by simp; omega)]; simp
      have p2 : (95 * w.toUInt64 * h.toUInt64).toNat = f.length := by rw [H.flen, nat_mul _ _ (by rw [p1]; simp; rw [← H.flen]; omega), p1]; simp
      have p3 : (y / h.toUInt64 * (2 * c.toUInt64)).toNat = y.toNat / h.toNat * (2 * c.toNat) := by rw [nat_mul _ _ (by rw [q1, c2]; omega), q1, c2]
      have p4 : (7 + 95 * w.toUInt64 * h.toUInt64).toNat = 7 + f.length := by rw [nat_add _ _ (by rw [p2]; simp; omega), p2]; rfl
      have p5 : (7 + 95 * w.toUInt64 * h.toUInt64 + y / h.toUInt64 * (2 * c.toUInt64)).toNat = 7 + f.length + 2 * (y.toNat / h.toNat * c.toNat) := by rw [nat_add _ _ (by rw [p4, p3]; omega), p4, p3]; congr 1; rw [Nat.mul_left_comm]
      have p6 : (7 + 95 * w.toUInt64 * h.toUInt64 + y / h.toUInt64 * (2 * c.toUInt64) + 2 * c.toUInt64).toNat = 7 + f.length + 2 * (y.toNat / h.toNat * c.toNat) + 2 * c.toNat := by rw [nat_add _ _ (by rw [p5, c2]; rw [Nat.mul_left_comm] at s1; omega), p5, c2]
      rw [line_eq H (y % h.toUInt64) _ hg (by rw [q2]; exact Nat.mod_lt _ hh0) c.toNat 256 _ _ o p5 (by rw [p5, p6]) (by rw [Nat.mul_left_comm] at s1; omega) (by omega)]
      rw [List.range'_succ, List.flatMap_cons, ← List.append_assoc]; congr 2
      rw [range_cells w.toNat hw0, q2]
      -- the same pixels, counted from the row's own start
      rw [show List.range' (y.toNat / h.toNat * c.toNat * w.toNat) (c.toNat * w.toNat) = (List.range' 0 (c.toNat * w.toNat)).map (y.toNat / h.toNat * c.toNat * w.toNat + ·) by rw [List.map_add_range']; simp, List.flatMap_map]
      refine flat_congr fun p _ => ?_
      rw [Nat.mul_comm _ w.toNat, Nat.mul_add_div hw0, Nat.mul_add_mod]; rfl
/-- **The program draws the cells**: lines `y` to `y + n - 1` -/
theorem draws (c w h : UInt8) (y n R : Nat) (f g : List UInt8) (hc : 0 < c.toNat) (hw : 0 < w.toNat) (hh : 0 < h.toNat) (hf : f.length = 95 * w.toNat * h.toNat) (hg : g.length = R * (2 * c.toNat)) (hR : R < 256) (hy : y + n ≤ R * h.toNat)
    (hl : ∀ i, 2 * i + 1 < g.length → (g.getD (2 * i + 1) 0 = 1 ∨ g.getD (2 * i + 1) 0 = 2) → 32 ≤ g.getD (2 * i) 0 ∧ g.getD (2 * i) 0 < 127) :
    m (ask c w h y n f g) = (List.range' y n).flatMap fun y => (List.range' 0 (c.toNat * w.toNat)).flatMap fun p => bgr (cellsPixel f g c.toNat w.toNat h.toNat p y) := by
  have b1 := c.toNat_lt; have b2 := h.toNat_lt
  have gb : g.length ≤ 255 * 510 := by rw [hg]; exact Nat.mul_le_mul (by omega) (by omega)
  have yb : R * h.toNat ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have H : Q (ask c w h y n f g) c w h f g := by
    refine ⟨rfl, rfl, rfl, fun i hi => ?_, hf, fun i hi => ?_, hl⟩
    · simp only [ask, List.getD_eq_getElem?_getD]; rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]; simp
    · simp only [ask, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by simp; omega)]; simp; congr 2; omega
  have r3 : rd (ask c w h y n f g) 3 = (y / 256).toUInt8.toUInt64 := rfl
  have r4 : rd (ask c w h y n f g) 4 = y.toUInt8.toUInt64 := rfl
  have r5 : rd (ask c w h y n f g) 5 = (n / 256).toUInt8.toUInt64 := rfl
  have r6 : rd (ask c w h y n f g) 6 = n.toUInt8.toUInt64 := rfl
  have two : ∀ k : Nat, k < 65536 → ((k / 256).toUInt8.toUInt64 * 256 + k.toUInt8.toUInt64).toNat = k := fun k hk => by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, Nat.toUInt8, UInt8.toNat_ofNat', UInt64.reduceToNat]; omega
  have e1 := two y (by omega); have e2 := two n (by omega)
  have e3 : ((y / 256).toUInt8.toUInt64 * 256 + y.toUInt8.toUInt64 + (n / 256).toUInt8.toUInt64 * 256 + n.toUInt8.toUInt64).toNat = y + n := by
    rw [UInt64.add_assoc, nat_add _ _ (by rw [e1, e2]; omega), e1, e2]
  unfold m; simp only [r3, r4, r5, r6]
  rw [go_eq H hc hw hh (by omega) R (by omega) hR _ (by rw [e3]; exact hy) n 65536 _ _ (by rw [e1, e3]) (by omega), e1]; rfl
end Pixels
