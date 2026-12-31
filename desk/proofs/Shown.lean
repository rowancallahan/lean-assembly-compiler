-- SPDX-License-Identifier: GPL-2.0-only
import Honest
import Viewers
/-! # The picture viewer shows the pixels of its file; what the list marks is what Enter opens -/
namespace Desk
open Look
theorem slice_drop (x : List UInt8) (p n k : Nat) : (slice x p (k + n)).drop k = slice x (p + k) n := by rw [slice_add, List.drop_left' (slice_len ..)]
/-! ## Letters -/
theorem cut_eq (x : List UInt8) (p n s e i : Nat) (c : UInt64) (hp : p < 2 ^ 32) (hn : n < 2 ^ 32) (hs : s < 65536) (he : e < 65536) (hi : i < 65536) : Paint.pix x 1 (u p) (u (p + n)) (u s) c (u e) (u i) = cutLine (fontOf x 528) (slice x p n) c e i s := by
  have hw := at_lt x 528; have d1 : e / at' x 528 ≤ e := Nat.div_le_self ..; have d2 : i / at' x 528 ≤ i := Nat.div_le_self ..; have d3 : i % at' x 528 ≤ i := Nat.mod_le ..
  unfold Paint.pix cutLine; simp only [show ((1 : UInt64) == 1) = true from rfl, if_true, slice_len, show (fontOf x 528).wide = at' x 528 from rfl]
  rw [show rd x 528 = u (at' x 528) from rd_u x (p := 528) (by decide), u_div (sb (by omega)) (sb (by omega)), u_div (sb (by omega)) (sb (by omega)), u_mod (sb (by omega)) (sb (by omega)), show (1 : UInt64) = u 1 from rfl, u_add, u_add, u_add]
  rw [show (62 : UInt64) = u 62 from rfl, show (528 : UInt64) = u 528 from rfl, ink_eq x 528 62 _ _ (by decide) (by decide) (by omega) hs, rd_u x (sb (by omega)), ink_eq x 528 _ _ _ (by decide) (at_lt ..) (by omega) hs]
  generalize e / at' x 528 = E at *; generalize i / at' x 528 = I at *
  simp only [u_lt (sb (show p + E < 2 ^ 62 by omega)) (sb (show p + n < 2 ^ 62 by omega)), u_le (sb (show E < 2 ^ 62 by omega)) (sb (show I + 1 < 2 ^ 62 by omega)), u_beq (sb (show I + 1 < 2 ^ 62 by omega)) (sb (show E < 2 ^ 62 by omega)), u_lt (sb (show e < 2 ^ 62 by omega)) (sb (show at' x 528 < 2 ^ 62 by omega)), u_lt (sb (show p + I < 2 ^ 62 by omega)) (sb (show p + n < 2 ^ 62 by omega)), Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.add_lt_add_iff_left]
  split; rfl
  split
  · next h => rw [slice_get _ _ _ _ h]; rfl
  · rfl
/-- the name of file `i` -/
def nameOf (x : List UInt8) (i : Nat) : Text := slice x (four x (four x 516 + 20 * i + 4)) (four x (four x 516 + 20 * i + 8))
theorem title_shown (x : List UInt8) (p : Pane) (hp : p.what < 256) (w a b : Nat) (hw : w < 65536) (ha : a < 65536) (hb : b < 65536) : title x p w a b = cutLine (fontOf x 528) (nameOf x p.what) 65793 w a b := by
  have t := four_lt x 516
  unfold title; dsimp only; rw [ent_eq x _ (by omega), show (4 : UInt64) = u 4 from rfl, show (8 : UInt64) = u 8 from rfl, u_add, u_add, l4_u x (small_big (by omega)), l4_u x (small_big (by omega)), u_add]
  exact cut_eq x _ _ _ _ _ _ (four_lt ..) (four_lt ..) hb hw ha
/-- **a pane with the list draws `listPane`** -/
theorem list_shown (x : List UInt8) (p : Pane) (hp : p.what < four x 520) (few : four x 520 ≤ 256) (k : (filesOf x).kind p.what = 0) (pp : p.pos < 65536) (w h a b : Nat) (hw : w < 65536) (hh : h < 65536) (ha : a < 65536) (hb : b < 65536) :
    inner x p w h a b = listPane (fontOf x 528) (nameOf x) (four x 520) p.pos w h a b := by
  have K : (filesOf x).kind p.what = four x (four x 516 + 20 * p.what) := if_pos hp
  have t := four_lt x 516; have g := at_lt x 529
  unfold inner; dsimp only; rw [ent_eq x _ (by omega), l4_u x (small_big (by omega)), ← K, k, if_pos (by decide)]
  unfold namesAt listPane above; dsimp only; rw [show (fontOf x 528).high = at' x 529 from rfl]
  have g1 : at' x 529 * (b / at' x 529 + 1) ≤ 256 * 65536 := Nat.mul_le_mul (by omega) (by have : b / at' x 529 ≤ b := Nat.div_le_self ..; omega)
  rw [show (529 : UInt64) = u 529 from rfl, rd_u x (by decide), show (1 : UInt64) = u 1 from rfl, show (0 : UInt64) = u 0 from rfl, u_div (sb (by omega)) (sb (by omega)), u_div (sb (by omega)) (sb (by omega)), u_mod (sb (by omega)) (sb (by omega)), u_add p.pos, u_add (b / at' x 529) 1, u_mul]
  have d1 : h / at' x 529 ≤ h := Nat.div_le_self ..; have d2 : b / at' x 529 ≤ b := Nat.div_le_self ..; have d3 : b % at' x 529 ≤ b := Nat.mod_le ..
  generalize h / at' x 529 = c1 at *; generalize b / at' x 529 = b1 at *; generalize b % at' x 529 = b2 at *; generalize at' x 529 * (b1 + 1) = b3 at *
  have e : u b1 + (if u p.pos < u c1 then u 0 else u (p.pos + 1) - u c1) + u 1 = u (b1 + (if p.pos < c1 then 0 else p.pos + 1 - c1) + 1) := by
    simp only [u_lt (sb (show p.pos < 2 ^ 62 by omega)) (sb (show c1 < 2 ^ 62 by omega))]; split
    · rw [u_add, u_add]
    · rw [u_sub (sb (by omega)) (by omega), u_add, u_add]
  have jl : b1 + (if p.pos < c1 then 0 else p.pos + 1 - c1) + 1 < 200000 := by split <;> omega
  rw [e]; generalize b1 + (if p.pos < c1 then 0 else p.pos + 1 - c1) + 1 = j at *
  rw [show (520 : UInt64) = u 520 from rfl, l4_u x (by decide), u_beq (sb (by omega)) (sb (by omega))]
  simp only [u_lt (sb (show j < 2 ^ 62 by omega)) (sb (show four x 520 < 2 ^ 62 by omega)), u_le (sb (show b3 < 2 ^ 62 by omega)) (sb (show h < 2 ^ 62 by omega)), decide_eq_true_eq]
  split
  · next q =>
    rw [ent_eq x _ (by omega), show (4 : UInt64) = u 4 from rfl, show (8 : UInt64) = u 8 from rfl, u_add, u_add, l4_u x (small_big (by omega)), l4_u x (small_big (by omega)), u_add]
    exact cut_eq x _ _ _ _ _ _ (four_lt ..) (four_lt ..) (by omega) hw ha
  · rfl
/-- a list keeps its promise if, whenever a whole line fits, there is a line with the name of the file that Enter opens, in yellow, and no other line is yellow. `row pos rows r`: which file stands in line `r` of `rows`, and whether it is marked -/
def MarksWhatOpens (row : Nat → Nat → Nat → Nat × Bool) : Prop := ∀ (F : Files) (p : Pane) (rows : Nat), F.kind p.what = 0 → 0 < rows → (∃ r < rows, row p.pos rows r = ((p.key F 13).what, true)) ∧ ∀ r, (row p.pos rows r).2 = true → (row p.pos rows r).1 = (p.key F 13).what
theorem marked_is_opened : MarksWhatOpens fun pos rows r => (r + above pos rows + 1, decide (r + above pos rows + 1 = pos + 1)) := by
  intro F p rows k hr; have e : (p.key F 13).what = p.pos + 1 := by unfold Pane.key; rw [if_pos k, if_pos rfl]
  rw [e]; refine ⟨⟨if p.pos < rows then p.pos else rows - 1, by split <;> omega, ?_⟩, fun r h => of_decide_eq_true h⟩
  have : (if p.pos < rows then p.pos else rows - 1) + above p.pos rows + 1 = p.pos + 1 := by unfold above; split <;> omega
  dsimp only; rw [this]; simp
/-- a mistake: the list is not moved, so the marked file can be below the pane -/
theorem unmoved_does_not : ¬ MarksWhatOpens fun pos _ r => (r + 1, decide (r + 1 = pos + 1)) := fun h => by
  obtain ⟨⟨r, hr, e⟩, _⟩ := h ⟨9, fun _ => 0, fun _ => 0⟩ ⟨0, 5⟩ 2 rfl (by decide)
  have := congrArg Prod.fst e; change r + 1 = 6 at this; omega

/-! ## A picture -/
theorem number (x : List UInt8) (e : UInt8) (he : ¬(48 ≤ e ∧ e < 58)) : ∀ (ds : Text) n p r k, At x p (ds ++ [e]) → (∀ d ∈ ds, 48 ≤ d ∧ d < 58) → ds.length ≤ n → p + n < 2 ^ 40 → r < 10 ^ k → k + ds.length ≤ 5 →
    (Paint.past n x (u p) = u (p + ds.length) ∧ Paint.num n x (u p) (u r) = u (value r ds)) ∧ value r ds < 10 ^ 5 := by
  intro ds; induction ds with
  | nil =>
    intro n p r k h _ _ hp hr hk; have small : value r [] < 10 ^ 5 := Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by simpa using hk))
    refine ⟨?_, small⟩; cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      have a : at' x p = e.toNat := h.get 0 (by simp)
      have no : ¬(48 ≤ at' x p ∧ at' x p < 58) := by rw [a]; intro q; exact he ⟨UInt8.le_iff_toNat_le.2 q.1, UInt8.lt_iff_toNat_lt.2 q.2⟩
      have b := at_lt x p
      rw [Paint.past, Paint.num, rd_u x (sb (by omega)), show (48 : UInt64) = u 48 from rfl, show (58 : UInt64) = u 58 from rfl]
      simp only [u_le (show 48 < BIG by decide) (sb (show at' x p < 2 ^ 62 by omega)), u_lt (sb (show at' x p < 2 ^ 62 by omega)) (show 58 < BIG by decide), Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg no, if_neg no]; exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    intro n p r k h hd hn hp hr hk; rw [List.length_cons] at hk; have r5 : r < 10 ^ 5 := Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega)); cases n with
    | zero => simp at hn
    | succ n =>
      have a : at' x p = d.toNat := h.get 0 (by simp)
      have b := hd d (by simp); have yes : 48 ≤ at' x p ∧ at' x p < 58 := by rw [a]; exact ⟨UInt8.le_iff_toNat_le.1 b.1, UInt8.lt_iff_toNat_lt.1 b.2⟩
      rw [Paint.past, Paint.num, rd_u x (sb (by omega)), show (48 : UInt64) = u 48 from rfl, show (58 : UInt64) = u 58 from rfl]
      simp only [u_le (show 48 < BIG by decide) (sb (show at' x p < 2 ^ 62 by omega)), u_lt (sb (show at' x p < 2 ^ 62 by omega)) (show 58 < BIG by decide), Bool.and_eq_true, decide_eq_true_eq]
      rw [if_pos yes, if_pos yes, show (1 : UInt64) = u 1 from rfl, show (10 : UInt64) = u 10 from rfl, u_mul, u_add, u_add, u_sub (sb (by omega)) (by omega)]
      have e1 : value r (d :: ds) = value (r * 10 + at' x p - 48) ds := by unfold value; rw [List.foldl_cons, a]; congr 1; omega
      have next : r * 10 + at' x p - 48 < 10 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have := ih n (p + 1) (r * 10 + at' x p - 48) (k + 1) (At.right (l := [d]) h) (fun d hd' => hd d (by simp [hd'])) (by simpa using hn) (by omega) next (by omega)
      rw [e1, List.length_cons, show p + (ds.length + 1) = p + 1 + ds.length by omega]; exact this
/-- the bytes of file `i` -/
def bytesOf (x : List UInt8) (i : Nat) : Text := slice x (four x (four x 516 + 20 * i + 12)) (four x (four x 516 + 20 * i + 16))
theorem picture_eq (x : List UInt8) (D n w h : Nat) (data : Text) (z W H a b : Nat) (P : IsPicture (slice x D n) w h data) (hD : D < 2 ^ 32) (hz : 0 < z ∧ z ≤ 65536) (hW : W < 65536) (hH : H < 65536) (ha : a < 65536) (hb : b < 65536) :
    pictureAt x (u D) (u z) (u W) (u H) (u b) (u a) = picturePane w h data z W H a b := by
  obtain ⟨ds, es, ⟨e, dl⟩, ⟨⟨⟨d1, d2⟩, d3⟩, wv⟩, ⟨⟨e1, e2⟩, e3⟩, hv⟩ := P
  have A : At x D ([80, 54, 10] ++ (ds ++ (32 :: (es ++ (10 :: 50 :: 53 :: 53 :: 10 :: data))))) := by unfold At; rw [← e, slice_len]
  have a0 : at' x D = 80 := A.get 0 (by simp); have a1 : at' x (D + 1) = 54 := A.get 1 (by simp)
  have A1 := A.right; have A2 : At x (D + 3) ((ds ++ [32]) ++ (es ++ (10 :: 50 :: 53 :: 53 :: 10 :: data))) := by simpa using A1
  have A3 := A2.right; rw [List.length_append] at A3
  have A4 : At x (D + 3 + (ds.length + 1)) ((es ++ [10]) ++ ([50, 53, 53, 10] ++ data)) := by simpa using A3
  have A5 := A4.right.right; rw [List.length_append] at A5; change At x (D + 3 + (ds.length + 1) + (es.length + 1) + 4) data at A5
  obtain ⟨⟨p1, p2⟩, p3⟩ := number x 32 (by decide) ds 5 (D + 3) 0 0 A2.left d3 d2 (by omega) (by decide) (by omega)
  obtain ⟨⟨q1, q2⟩, q3⟩ := number x 10 (by decide) es 5 (D + 3 + (ds.length + 1)) 0 0 A4.left e3 e2 (by omega) (by decide) (by omega)
  rw [wv] at p2 p3; rw [hv] at q2 q3
  have w1 : w * z ≤ 100000 * 65536 := Nat.mul_le_mul (by omega) hz.2; have h1 : h * z ≤ 100000 * 65536 := Nat.mul_le_mul (by omega) hz.2
  unfold pictureAt picturePane; dsimp only
  rw [show (3 : UInt64) = u 3 from rfl, show (1 : UInt64) = u 1 from rfl, show (5 : UInt64) = u 5 from rfl, u_add D 1, u_add D 3, show (0 : UInt64) = u 0 from rfl, p1, p2, u_add (D + 3 + ds.length) 1, show D + 3 + ds.length + 1 = D + 3 + (ds.length + 1) from rfl, q1, q2, u_mul, u_mul, u_mul, u_add, mid_eq _ _ _ (by omega) (by omega), mid_eq _ _ _ (by omega) (by omega), rd_u x (sb (by omega)), rd_u x (sb (by omega)), a0, a1]
  have t1 : middle (h * z) H ≤ H := by unfold middle; omega
  have t2 : middle (w * z) W ≤ W := by unfold middle; omega
  generalize middle (h * z) H = T at *; generalize middle (w * z) W = L at *
  simp only [u_le (sb (show T < 2 ^ 62 by omega)) (sb (show b < 2 ^ 62 by omega)), show (u 80 == 80) = true from rfl, show (u 54 == 54) = true from rfl, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  by_cases c1 : T ≤ b
  · rw [u_sub (sb (by omega)) c1, u_div (sb (by omega)) (sb (by omega))]
    have j1 : (b - T) / z ≤ b - T := Nat.div_le_self ..; generalize (b - T) / z = j at *
    simp only [u_lt (sb (show j < 2 ^ 62 by omega)) (sb (show h < 2 ^ 62 by omega))]
    by_cases c2 : j < h
    · rw [if_pos ⟨c1, c2⟩]; unfold Paint.pix
      rw [if_neg (by decide)]; simp only [u_lt (sb (show a < 2 ^ 62 by omega)) (sb (show L < 2 ^ 62 by omega))]
      by_cases c3 : L ≤ a
      · rw [if_neg (by omega), if_pos (by decide)]
        rw [u_sub (sb (by omega)) c3, u_div (sb (by omega)) (sb (by omega))]
        have i1 : (a - L) / z ≤ a - L := Nat.div_le_self ..; generalize (a - L) / z = i at *
        simp only [u_lt (sb (show i < 2 ^ 62 by omega)) (sb (show w < 2 ^ 62 by omega))]
        by_cases c4 : i < w
        · rw [if_pos c4, if_pos ⟨⟨c1, c2⟩, c3, c4⟩]
          have r1 : w * (j + 1) ≤ w * h := Nat.mul_le_mul_left _ c2
          have r2 : w * j ≤ 100000 * 65536 := Nat.mul_le_mul (by omega) (by omega)
          rw [Nat.mul_add, Nat.mul_one] at r1
          have g : ∀ k < 3, rd x (u (D + 3 + (ds.length + 1) + es.length + 5 + 3 * w * j + 3 * i + k)) = UInt64.ofNat (data.getD (3 * (w * j + i) + k) 0).toNat := fun k hk => by
            have m : 3 * w * j = 3 * (w * j) := Nat.mul_assoc ..
            rw [← A5.get _ (by rw [dl]; omega), rd_u x (sb (by omega))]; exact congrArg (fun n => u (at' x n)) (by omega)
          have g0 := g 0 (by decide); rw [Nat.add_zero] at g0
          simp only [show (3 : UInt64) = u 3 from rfl, show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl, u_mul, u_add]; rw [g0, g 1 (by decide), g 2 (by decide)]; rfl
        · rw [if_neg c4, if_neg fun q => c4 q.2.2]; rfl
      · rw [if_pos (by omega), if_neg fun q => c3 q.2.1]; rfl
    · rw [if_neg fun q => c2 q.2, if_neg fun q => c2 q.1.2]
  · rw [if_neg fun q => c1 q.1, if_neg fun q => c1 q.1.1]
theorem edge_eq (x : List UInt8) (D n w h : Nat) (data : Text) (z W H a b : Nat) (P : IsPicture (slice x D n) w h data) (hD : D < 2 ^ 32) (hz : 0 < z ∧ z ≤ 65536) (hW : W < 65536) (hH : H < 65536) (haW : a < W) (hb : b < 65536) :
    edgeAt x (u D) (u z) (u W) (u H) (u b) (u a) = markedPane w h data z W H a b := by
  have ha : a < 65536 := by omega
  have E := picture_eq x D n w h data z W H a b P hD hz hW hH ha hb
  obtain ⟨ds, es, ⟨e, dl⟩, ⟨⟨⟨d1, d2⟩, d3⟩, wv⟩, ⟨⟨e1, e2⟩, e3⟩, hv⟩ := P
  have A : At x D ([80, 54, 10] ++ (ds ++ (32 :: (es ++ (10 :: 50 :: 53 :: 53 :: 10 :: data))))) := by unfold At; rw [← e, slice_len]
  have a0 : at' x D = 80 := A.get 0 (by simp); have a1 : at' x (D + 1) = 54 := A.get 1 (by simp)
  have A1 := A.right; have A2 : At x (D + 3) ((ds ++ [32]) ++ (es ++ (10 :: 50 :: 53 :: 53 :: 10 :: data))) := by simpa using A1
  have A3 := A2.right; rw [List.length_append] at A3
  have A4 : At x (D + 3 + (ds.length + 1)) ((es ++ [10]) ++ ([50, 53, 53, 10] ++ data)) := by simpa using A3
  have A5 := A4.right.right; rw [List.length_append] at A5; change At x (D + 3 + (ds.length + 1) + (es.length + 1) + 4) data at A5
  obtain ⟨⟨p1, p2⟩, p3⟩ := number x 32 (by decide) ds 5 (D + 3) 0 0 A2.left d3 d2 (by omega) (by decide) (by omega)
  obtain ⟨⟨q1, q2⟩, q3⟩ := number x 10 (by decide) es 5 (D + 3 + (ds.length + 1)) 0 0 A4.left e3 e2 (by omega) (by decide) (by omega)
  rw [wv] at p2 p3; rw [hv] at q2 q3
  have w1 : w * z ≤ 100000 * 65536 := Nat.mul_le_mul (by omega) hz.2; have h1 : h * z ≤ 100000 * 65536 := Nat.mul_le_mul (by omega) hz.2
  unfold edgeAt markedPane; dsimp only
  rw [E, show (3 : UInt64) = u 3 from rfl, show (1 : UInt64) = u 1 from rfl, u_add D 1, u_add D 3, show (0 : UInt64) = u 0 from rfl, p1, p2, u_add (D + 3 + ds.length) 1, show D + 3 + ds.length + 1 = D + 3 + (ds.length + 1) from rfl, q2, u_mul, u_mul, u_add b 3, mid_eq _ _ _ (by omega) (by omega), rd_u x (sb (by omega)), rd_u x (sb (by omega)), a0, a1]
  have t1 : middle (h * z) H ≤ H := by unfold middle; omega
  generalize middle (h * z) H = T at *
  have v : (if (u W < u (w * z) && 2 ≤ u W) = true then u W - 2 else u W) = u (if W < w * z ∧ 2 ≤ W then W - 2 else W) := by
    simp only [show (2 : UInt64) = u 2 from rfl, u_lt (sb (show W < 2 ^ 62 by omega)) (sb (show w * z < 2 ^ 62 by omega)), u_le (show 2 < BIG by decide) (sb (show W < 2 ^ 62 by omega)), Bool.and_eq_true, decide_eq_true_eq]
    split
    · next q => rw [u_sub (sb (by omega)) q.2]
    · rfl
  rw [v]
  have vs : (if W < w * z ∧ 2 ≤ W then W - 2 else W) < 2 ^ 62 := by split <;> omega
  simp only [u_le (sb (show T < 2 ^ 62 by omega)) (sb (show b < 2 ^ 62 by omega)), u_lt (sb (show H < 2 ^ 62 by omega)) (sb (show h * z < 2 ^ 62 by omega)), u_lt (sb (show H < 2 ^ 62 by omega)) (sb (show b + 3 < 2 ^ 62 by omega)), u_lt (sb (show a < 2 ^ 62 by omega)) (sb vs),
    show (u 80 == 80) = true from rfl, show (u 54 == 54) = true from rfl, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rfl
  by_cases c1 : T ≤ b
  · rw [u_sub (sb (by omega)) c1, u_div (sb (by omega)) (sb (by omega))]
    have j1 : (b - T) / z ≤ b - T := Nat.div_le_self ..; generalize (b - T) / z = j at *
    simp only [u_lt (sb (show j < 2 ^ 62 by omega)) (sb (show h < 2 ^ 62 by omega))]
    by_cases cw : W < w * z ∧ 2 ≤ W
    · rw [if_pos cw]; by_cases q : (T ≤ b ∧ j < h) ∧ ¬ a < W - 2
      · rw [if_pos q, if_pos ⟨q.1, cw, by omega⟩]
      · rw [if_neg q, if_neg fun k => q ⟨k.1, by omega⟩]
    · rw [if_neg cw]; rw [if_neg fun q => q.2 haW, if_neg fun k => cw k.2.1]
  · rw [if_neg fun q => c1 q.1.1, if_neg fun q => c1 q.1.1]
/-- **a pane with a picture draws `markedPane`**: `z` is 1 at first and changes by one with + and -. If the file is no whole picture (`IsPicture`), nothing is said -/
theorem picture_shown (x : List UInt8) (p : Pane) (k : (filesOf x).kind p.what = 2) (few : four x 520 ≤ 256) (pp : p.pos < 65535) {w h : Nat} {data : Text} (P : IsPicture (bytesOf x p.what) w h data) (W H a b : Nat) (hW : W < 65536) (hH : H < 65536) (ha : a < W) (hb : b < 65536) :
    inner x p W H a b = markedPane w h data (p.pos + 1) W H a b := by
  have hp : p.what < four x 520 := Classical.byContradiction fun c => by have : (filesOf x).kind p.what = 0 := if_neg c; rw [this] at k; cases k
  have K : (filesOf x).kind p.what = four x (four x 516 + 20 * p.what) := if_pos hp
  have t := four_lt x 516
  unfold inner; dsimp only; rw [ent_eq x _ (by omega), l4_u x (small_big (by omega)), ← K, k, if_neg (by decide), if_neg (by decide), if_pos (by decide), show (12 : UInt64) = u 12 from rfl, u_add, l4_u x (small_big (by omega))]
  exact edge_eq x _ _ w h data _ W H a b P (four_lt ..) ⟨Nat.succ_pos _, by omega⟩ hW hH ha hb
instance (ds : Text) : Decidable (Digits ds) := inferInstanceAs (Decidable (_ ∧ _))
/-- computed for the pictures in the image by desk/test/Table.lean: width and height, if these bytes are a picture -/
def sizeOf? (t : Text) : Option (Nat × Nat) :=
  let digit := fun d : UInt8 => decide (48 ≤ d ∧ d < 58); let ds := (t.drop 3).takeWhile digit; let es := (t.drop (4 + ds.length)).takeWhile digit; let data := t.drop (9 + ds.length + es.length)
  if (t = [80, 54, 10] ++ (ds ++ (32 :: (es ++ (10 :: 50 :: 53 :: 53 :: 10 :: data)))) ∧ data.length = 3 * (value 0 ds * value 0 es)) ∧ (Digits ds ∧ Digits es) then some (value 0 ds, value 0 es) else none
theorem size_right {t : Text} {w h : Nat} (q : sizeOf? t = some (w, h)) : ∃ data, IsPicture t w h data := by
  unfold sizeOf? at q; dsimp only at q; split at q
  · next c => cases q; exact ⟨_, _, _, c.1, ⟨c.2.1, rfl⟩, c.2.2, rfl⟩
  · cases q
/-- it can be so, and a file that is cut off is none -/
theorem size_example : sizeOf? [80, 54, 10, 50, 32, 49, 10, 50, 53, 53, 10, 1, 2, 3, 4, 5, 6] = some (2, 1) ∧ sizeOf? [80, 54, 10, 50, 32, 49, 10, 50, 53, 53, 10, 1, 2, 3, 4, 5] = none := by decide
/-- a viewer shows a picture as it is if, when it has room, each pixel is a square of `z` by `z` in its place, and all around is black -/
def Faithful (view : Nat → Nat → Text → Nat → Drawing) : Prop := ∀ (w h : Nat) (data : Text) (z W H : Nat), 0 < z → (w * z ≤ W ∧ h * z ≤ H) →
  (∀ i < w, ∀ j < h, ∀ a < z, ∀ b < z, view w h data z W H (middle (w * z) W + (z * i + a)) (middle (h * z) H + (z * j + b)) = pixel w data i j) ∧
  ∀ a b, (a < middle (w * z) W ∨ middle (w * z) W + w * z ≤ a) ∨ (b < middle (h * z) H ∨ middle (h * z) H + h * z ≤ b) → view w h data z W H a b = 0
theorem pictures_faithful : Faithful picturePane := by
  intro w h data z W H hz _; refine ⟨fun i hi j hj a ha b hb => ?_, fun a b o => ?_⟩
  · have d : ∀ i a, a < z → (z * i + a) / z = i := fun i a q => by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt q, Nat.add_zero]
    unfold picturePane; dsimp only; rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, d i a ha, d j b hb, if_pos ⟨⟨Nat.le_add_right .., hj⟩, Nat.le_add_right .., hi⟩]
  · unfold picturePane; dsimp only; refine if_neg fun q => ?_
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := q
    rw [Nat.div_lt_iff_lt_mul hz] at q2 q4; omega
/-- so is the one with the mark: where nothing is cut, there is none -/
theorem marked_faithful : Faithful markedPane := by
  intro w h data z W H hz fit
  have e : ∀ a b, markedPane w h data z W H a b = picturePane w h data z W H a b := fun a b => by
    unfold markedPane; dsimp only; rw [if_neg (by omega), if_neg fun q => absurd q.2.1.1 (by omega)]
  have f := pictures_faithful w h data z W H hz fit
  exact ⟨fun i hi j hj a ha b hb => (e _ _).trans (f.1 i hi j hj a ha b hb), fun a b o => (e _ _).trans (f.2 a b o)⟩
/-- a viewer says when something is missing if the last pixel of each line of a picture that is too wide, and the whole last line below one that is too high, is red -/
def SaysCut (view : Nat → Nat → Text → Nat → Drawing) : Prop := ∀ (w h : Nat) (data : Text) (z W H : Nat), 0 < z → (2 ≤ W ∧ 1 ≤ H) →
  (W < w * z → ∀ b < H, (middle (h * z) H ≤ b ∧ b < middle (h * z) H + h * z) → view w h data z W H (W - 1) b = 16711680) ∧ (H < h * z → ∀ a < W, view w h data z W H a (H - 1) = 16711680)
theorem marked_says : SaysCut markedPane := by
  intro w h data z W H hz ⟨hW, hH⟩; refine ⟨fun cut b hb inn => ?_, fun cut a ha => ?_⟩
  · unfold markedPane; dsimp only; split; rfl
    rw [if_pos ⟨⟨inn.1, by rw [Nat.div_lt_iff_lt_mul hz]; omega⟩, ⟨cut, hW⟩, by omega⟩]
  · unfold markedPane; dsimp only; rw [if_pos ⟨cut, by omega⟩]
/-- a mistake, and how it was before: the picture is cut without a word -/
theorem unmarked_does_not : ¬ SaysCut picturePane := fun q => by
  have := (q 3 1 [0, 0, 1, 0, 0, 2, 0, 0, 3] 1 2 1 (by decide) (by decide)).1 (by decide) 0 (by decide) (by decide); revert this; decide
/-- a mistake: rows and columns exchanged -/
theorem turned_is_not : ¬ Faithful fun w h data z W H a b => picturePane h w data z H W b a := fun q => by
  have := (q 2 2 [0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4] 1 2 2 (by decide) (by decide)).1 1 (by decide) 0 (by decide) 0 (by decide) 0 (by decide); revert this; decide
/-- a mistake: the zoom is forgotten -/
theorem unzoomed_is_not : ¬ Faithful fun w h data _ => picturePane w h data 1 := fun q => by
  have := (q 1 1 [0, 0, 1] 2 2 2 (by decide) (by decide)).1 0 (by decide) 0 (by decide) 1 (by decide) 1 (by decide); revert this; decide
end Desk
