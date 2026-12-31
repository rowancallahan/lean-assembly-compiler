-- SPDX-License-Identifier: GPL-2.0-only
import Clock
/-! # A picture depends on the files, the state and the time in it only
So it stays the same when the bytes for events and for `paint`'s question change; and after a tick only the digits of the clocks can change. -/
namespace Desk
/-- the same files -/
def Alike (x y : List UInt8) : Prop := ∀ p, 512 ≤ p → at' x p = at' y p
/-- every place that the table names lies behind 512, also the lines of a text -/
structure Fit (x : List UInt8) : Prop where
  font : 512 ≤ four x 512
  table : 512 ≤ four x 516
  count : four x 520 ≤ 256
  name : ∀ i < four x 520, 512 ≤ four x (four x 516 + 20 * i + 4)
  data : ∀ i < four x 520, (filesOf x).kind i ≠ 0 → (filesOf x).kind i ≠ 1 → 512 ≤ four x (four x 516 + 20 * i + 12)
  line : ∀ i < four x 520, (filesOf x).kind i ≠ 0 → (filesOf x).kind i ≠ 1 → (filesOf x).kind i ≠ 2 → let d := four x (four x 516 + 20 * i + 12); ∀ j < four x d, 512 ≤ four x (d + 4 + 4 * j)
theorem small_big {n : Nat} (h : n < 2 ^ 62) : n < BIG - 8 := by unfold BIG; omega
theorem sb {n : Nat} (h : n < 2 ^ 62) : n < BIG := by unfold BIG; omega
theorem ent_eq (z : List UInt8) (i : Nat) (hi : i < 300) : ent z (u i) = u (four z 516 + 20 * i) := by
  have := four_lt z 516; rw [ent, show (516 : UInt64) = u 516 from rfl, l4_u z (by decide), show (20 : UInt64) = u 20 from rfl, u_mul, u_add]
section
variable {x y : List UInt8} (A : Alike x y)
include A
theorem rd_alike {p : Nat} (h : 512 ≤ p) (hp : p < 2 ^ 62) : rd x (u p) = rd y (u p) := by rw [rd_u x (sb hp), rd_u y (sb hp), A p h]
theorem four_alike {p : Nat} (h : 512 ≤ p) : four x p = four y p := by unfold four two; rw [A p h, A (p + 1) (by omega), A (p + 2) (by omega), A (p + 2 + 1) (by omega)]
theorem font_alike {f : Nat} (h : 512 ≤ f) : fontOf x f = fontOf y f := by
  unfold fontOf; rw [A f h, A (f + 1) (by omega)]; congr 1; funext c i j; split
  · exact A _ (by omega)
  · rfl
theorem files_alike (F : Fit x) : filesOf x = filesOf y := by
  have h := F.table; have e0 := four_alike A (p := 520) (by decide); have e1 := four_alike A (p := 516) (by decide)
  have k : (filesOf x).kind = (filesOf y).kind := by
    funext i; show (if i < four x 520 then four x (four x 516 + 20 * i) else 0) = if i < four y 520 then four y (four y 516 + 20 * i) else 0; rw [← e0, ← e1, four_alike A (p := four x 516 + 20 * i) (by omega)]
  have l : (filesOf x).lines = (filesOf y).lines := by
    funext i; show (if (filesOf x).kind i = 3 then four x (four x (four x 516 + 20 * i + 12)) else 0) = if (filesOf y).kind i = 3 then four y (four y (four y 516 + 20 * i + 12)) else 0
    rw [← k]; split
    · next c =>
      have ic : i < four x 520 := by by_cases c' : i < four x 520; exact c'; have : (filesOf x).kind i = 0 := if_neg c'; rw [this] at c; cases c
      rw [← e1, ← four_alike A (p := four x 516 + 20 * i + 12) (by omega), four_alike A (F.data i ic (by rw [c]; decide) (by rw [c]; decide))]
    · rfl
  have c : (filesOf x).count = (filesOf y).count := e0
  generalize filesOf x = f at *; generalize filesOf y = g at *; obtain ⟨_, _, _⟩ := f; obtain ⟨_, _, _⟩ := g; dsimp only at k l c; subst k l c; rfl
theorem mark_alike (c i s : Nat) (hc : c < 256) (hs : s < 65536) (hi : i < 65536) : Paint.ink x (u 528) (u c) (u i) (u s) = Paint.ink y (u 528) (u c) (u i) (u s) := by
  rw [ink_eq x 528 _ _ _ (by decide) hc hi hs, ink_eq y 528 _ _ _ (by decide) hc hi hs, font_alike A (by decide)]
/-- letters -/
theorem letters_alike (k : UInt64) (hk : k = 1 ∨ k = 5) (a b s i e : Nat) (c : UInt64) (ha : 512 ≤ a) (ha' : a < 2 ^ 40) (hs : s < 65536) (hi : i < 65536) : Paint.pix x k (u a) (u b) (u s) c (u e) (u i) = Paint.pix y k (u a) (u b) (u s) c (u e) (u i) := by
  have w := at_lt x 528
  have kk : (k == 1 || k == 5) = true := by rcases hk with rfl | rfl <;> rfl
  unfold Paint.pix; simp only [kk, if_true]
  rw [show (528 : UInt64) = u 528 from rfl, ← rd_alike A (p := 528) (by decide) (by decide), rd_u x (by decide), u_div (sb (show i < 2 ^ 62 by omega)) (sb (by omega)), u_mod (sb (show i < 2 ^ 62 by omega)) (sb (by omega)), u_add]
  have d : i / at' x 528 ≤ i := Nat.div_le_self ..; have m : i % at' x 528 ≤ i := Nat.mod_le ..
  generalize i / at' x 528 = z at *; generalize i % at' x 528 = z' at *
  rw [← rd_alike A (p := a + z) (by omega) (by omega), rd_u x (p := a + z) (sb (by omega)), show (60 : UInt64) = u 60 from rfl, show (62 : UInt64) = u 62 from rfl, mark_alike A _ _ _ (by decide) hs hi, mark_alike A _ _ _ (by decide) hs (by omega), mark_alike A _ _ _ (at_lt ..) hs (by omega)]
theorem title_alike (F : Fit x) (p : Pane) (hp : p.what < four x 520) (w a b : Nat) (ha : a < 65536) (hb : b < 65536) : title x p w a b = title y p w a b := by
  have h := F.table; have c := F.count; have t := four_lt x 516; have n := F.name _ hp; have nl := four_lt x (four x 516 + 20 * p.what + 4)
  unfold title; dsimp only; rw [ent_eq x _ (by omega), ent_eq y _ (by omega), ← four_alike A (p := 516) (by decide), show (4 : UInt64) = u 4 from rfl, show (8 : UInt64) = u 8 from rfl, u_add, u_add,
    l4_u x (small_big (by omega)), l4_u x (small_big (by omega)), l4_u y (small_big (by omega)), l4_u y (small_big (by omega)), ← four_alike A (by omega), ← four_alike A (by omega), u_add]
  exact letters_alike A 1 (.inl rfl) _ _ _ _ _ _ n (by omega) hb ha
theorem names_alike (F : Fit x) (s w h a b : Nat) (hs : s < 65536) (hh : h < 65536) (ha : a < 65536) (hb : b < 65536) : namesAt x (u s) (u w) (u h) (u b) (u a) = namesAt y (u s) (u w) (u h) (u b) (u a) := by
  have tb := F.table; have c := F.count; have t := four_lt x 516; have g := at_lt x 529
  unfold namesAt; dsimp only
  rw [show (529 : UInt64) = u 529 from rfl, ← rd_alike A (p := 529) (by decide) (by decide), rd_u x (by decide), show (1 : UInt64) = u 1 from rfl, show (0 : UInt64) = u 0 from rfl, u_div (sb (by omega)) (sb (by omega)), u_div (sb (by omega)) (sb (by omega)), u_mod (sb (by omega)) (sb (by omega)), u_add]
  have d1 : h / at' x 529 ≤ h := Nat.div_le_self ..; have d2 : b / at' x 529 ≤ b := Nat.div_le_self ..; have d3 : b % at' x 529 ≤ b := Nat.mod_le ..
  generalize h / at' x 529 = c1 at *; generalize b / at' x 529 = b1 at *; generalize b % at' x 529 = b2 at *
  obtain ⟨j, hj, e⟩ : ∃ j, j < 200000 ∧ u b1 + (if u s < u c1 then u 0 else u (s + 1) - u c1) + u 1 = u j := by
    simp only [u_lt (sb (show s < 2 ^ 62 by omega)) (sb (show c1 < 2 ^ 62 by omega))]; split
    · exact ⟨b1 + 0 + 1, by omega, by rw [u_add, u_add]⟩
    · exact ⟨b1 + (s + 1 - c1) + 1, by omega, by rw [u_sub (sb (by omega)) (by omega), u_add, u_add]⟩
  rw [e, show (520 : UInt64) = u 520 from rfl, l4_u x (by decide), l4_u y (by decide), ← four_alike A (p := 520) (by decide)]
  simp only [u_lt (sb (show j < 2 ^ 62 by omega)) (sb (show four x 520 < 2 ^ 62 by omega))]
  split
  · next q =>
    have nl := four_lt x (four x 516 + 20 * j + 4)
    rw [ent_eq x _ (by omega), ent_eq y _ (by omega), ← four_alike A (p := 516) (by decide), show (4 : UInt64) = u 4 from rfl, show (8 : UInt64) = u 8 from rfl, u_add, u_add,
      l4_u x (small_big (by omega)), l4_u x (small_big (by omega)), l4_u y (small_big (by omega)), l4_u y (small_big (by omega)), ← four_alike A (by omega), ← four_alike A (by omega), u_add]
    exact letters_alike A 1 (.inl rfl) _ _ _ _ _ _ (F.name j q) (by omega) (by omega) ha
  · rfl
theorem text_alike (d s w a b : Nat) (hd : 512 ≤ d) (hd' : d < 4294967296) (line : ∀ j < four x d, 512 ≤ four x (d + 4 + 4 * j)) (hs : s < 65536) (ha : a < 65536) (hb : b < 65536) : textAt x (u d) (u s) (u w) (u b) (u a) = textAt y (u d) (u s) (u w) (u b) (u a) := by
  have g := at_lt x 529
  unfold textAt; dsimp only
  rw [show (529 : UInt64) = u 529 from rfl, ← rd_alike A (p := 529) (by decide) (by decide), rd_u x (by decide), show (4096 : UInt64) = u 4096 from rfl, show (40 : UInt64) = u 40 from rfl, u_div (sb (show b < 2 ^ 62 by omega)) (sb (show at' x 529 < 2 ^ 62 by omega)), u_div (sb (show s < 2 ^ 62 by omega)) (by decide), u_mod (sb (show b < 2 ^ 62 by omega)) (sb (show at' x 529 < 2 ^ 62 by omega)), u_mod (sb (show s < 2 ^ 62 by omega)) (by decide), u_add, u_mul]
  have d2 : b / at' x 529 ≤ b := Nat.div_le_self ..; have d3 : b % at' x 529 ≤ b := Nat.mod_le ..
  generalize b / at' x 529 = b1 at *; generalize b % at' x 529 = b2 at *
  rw [l4_u x (small_big (by omega)), l4_u y (small_big (by omega)), ← four_alike A hd]; have q := four_lt x d
  simp only [u_lt (sb (show s % 4096 + b1 < 2 ^ 62 by omega)) (sb (show four x d < 2 ^ 62 by omega))]; split
  · next j =>
    have l1 := line _ j; have l2 := four_lt x (d + 4 + 4 * (s % 4096 + b1))
    rw [show (4 : UInt64) = u 4 from rfl, show (8 : UInt64) = u 8 from rfl, u_mul, u_add, u_add, u_add, u_add, l4_u x (small_big (by omega)), l4_u y (small_big (by omega)), l4_u x (small_big (by omega)), l4_u y (small_big (by omega)), ← four_alike A (by omega), ← four_alike A (by omega)]
    -- the end of a line is any number here
    rw [u_add]; rw [← nat_u (u (four x (d + 8 + 4 * (s % 4096 + b1))) - 1)]; exact letters_alike A _ (by split; exact .inl rfl; exact .inr rfl) _ _ _ _ _ _ (by omega) (by omega) (by omega) ha
  · rfl
theorem past_alike : ∀ n p, 512 ≤ p → p + n < 2 ^ 40 → n ≤ 5 → ∃ q, Paint.past n x (u p) = u q ∧ (Paint.past n y (u p) = u q ∧ (p ≤ q ∧ q ≤ p + n)) := by
  intro n; induction n with
  | zero => intro p _ _ _; exact ⟨p, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    intro p h h' hn; rw [Paint.past, Paint.past, rd_alike A h (by omega)]; split
    · rw [show (1 : UInt64) = u 1 from rfl, u_add]; obtain ⟨q, a, b, c⟩ := ih (p + 1) (by omega) (by omega) (by omega); exact ⟨q, a, b, by omega, by omega⟩
    · exact ⟨p, rfl, rfl, by omega, by omega⟩
theorem num_alike : ∀ n p r, 512 ≤ p → p + n < 2 ^ 40 → n ≤ 5 → r < 10 ^ (5 - n) → ∃ q, Paint.num n x (u p) (u r) = u q ∧ (Paint.num n y (u p) (u r) = u q ∧ q < 100000) := by
  intro n; induction n with
  | zero => intro p r _ _ _ h; exact ⟨r, rfl, rfl, h⟩
  | succ n ih =>
    intro p r h h' hn hr; have t : 10 ^ (5 - n) = 10 ^ (5 - (n + 1)) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
    have t' : 10 ^ (5 - (n + 1)) ≤ 10 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Paint.num, Paint.num, ← rd_alike A h (by omega), rd_u x (sb (by omega)), show (48 : UInt64) = u 48 from rfl, show (58 : UInt64) = u 58 from rfl]; have b := at_lt x p
    simp only [u_le (show 48 < BIG by decide) (sb (show at' x p < 2 ^ 62 by omega)), u_lt (sb (show at' x p < 2 ^ 62 by omega)) (show 58 < BIG by decide), Bool.and_eq_true, decide_eq_true_eq]; split
    · rw [show (1 : UInt64) = u 1 from rfl, show (10 : UInt64) = u 10 from rfl, u_mul, u_add, u_add, u_sub (sb (by omega)) (by omega)]; exact ih _ _ (by omega) (by omega) (by omega) (by omega)
    · exact ⟨r, rfl, rfl, by omega⟩
theorem picture_alike (d s w h a b : Nat) (hd : 512 ≤ d) (hd' : d < 4294967296) : pictureAt x (u d) (u s) (u w) (u h) (u b) (u a) = pictureAt y (u d) (u s) (u w) (u h) (u b) (u a) := by
  unfold pictureAt; dsimp only; rw [show (3 : UInt64) = u 3 from rfl, show (1 : UInt64) = u 1 from rfl, u_add, u_add]
  obtain ⟨p, p1, p2, p3⟩ := past_alike A 5 (d + 3) (by omega) (by omega) (by omega); rw [p1, p2, u_add]
  obtain ⟨n, n1, n2, n3⟩ := num_alike A 5 (d + 3) 0 (by omega) (by omega) (by omega) (by decide); obtain ⟨c, c1, c2, c3⟩ := num_alike A 5 (p + 1) 0 (by omega) (by omega) (by omega) (by decide)
  obtain ⟨q, q1, q2, q3⟩ := past_alike A 5 (p + 1) (by omega) (by omega) (by omega)
  rw [show (0 : UInt64) = u 0 from rfl, n1, n2, c1, c2, q1, q2, ← rd_alike A hd (by omega), ← rd_alike A (p := d + 1) (by omega) (by omega)]
  have m : ∀ g e, mid x g e = mid y g e := fun _ _ => rfl
  rw [m, m]; split
  · next k =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k; have k := k.2; generalize (u b - mid y (u c * u s) (u h)) / u s = z at *
    have zz : z.toNat < c := by have := UInt64.lt_iff_toNat_lt.1 k; rwa [u_nat (sb (by omega))] at this
    rw [← nat_u z, show (5 : UInt64) = u 5 from rfl, u_mul, u_mul, u_add, u_add]; generalize z.toNat = z at *
    have mm : 3 * n * z ≤ 300000 * 100000 := Nat.mul_le_mul (by omega) (by omega)
    unfold Paint.pix; simp only [show ((2 : UInt64) == 1 || (2 : UInt64) == 5) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, Bool.false_eq_true, if_false, if_true]; split
    · rfl
    · split
      · next j =>
        generalize (u a - mid y (u n * u s) (u w)) / u s = i at *
        have ii : i.toNat < n := by have := UInt64.lt_iff_toNat_lt.1 j; rwa [u_nat (sb (by omega))] at this
        rw [← nat_u i, show (3 : UInt64) = u 3 from rfl, show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl, u_mul, u_add, u_add, u_add, rd_alike A (by omega) (by omega), rd_alike A (by omega) (by omega), rd_alike A (by omega) (by omega)]
      · rfl
  · rfl
/-- the inside of a pane that is no clock -/
theorem inner_alike (F : Fit x) (p : Pane) (hp : p.what < four x 520) (pp : p.pos < 65535) (no : (filesOf x).kind p.what ≠ 1) (w h a b : Nat) (hh : h < 65536) (ha : a < 65536) (hb : b < 65536) : inner x p w h a b = inner y p w h a b := by
  have tb := F.table; have c := F.count; have t := four_lt x 516; have k0 := four_lt x (four x 516 + 20 * p.what); have d0 := four_lt x (four x 516 + 20 * p.what + 12)
  have K : (filesOf x).kind p.what = four x (four x 516 + 20 * p.what) := if_pos hp
  have F2 := F.data _ hp; have F3 := F.line _ hp; rw [K] at no F2 F3
  unfold inner; dsimp only; rw [ent_eq x _ (by omega), ent_eq y _ (by omega), ← four_alike A (p := 516) (by decide), show (12 : UInt64) = u 12 from rfl, u_add, l4_u x (small_big (by omega)), l4_u x (small_big (by omega)), l4_u y (small_big (by omega)), l4_u y (small_big (by omega)), ← four_alike A (by omega), ← four_alike A (by omega)]
  generalize four x (four x 516 + 20 * p.what) = k at *; generalize four x (four x 516 + 20 * p.what + 12) = d at *
  simp only [show (0 : UInt64) = u 0 from rfl, show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl, u_beq (sb (show k < 2 ^ 62 by omega)) (show 0 < BIG by decide), u_beq (sb (show k < 2 ^ 62 by omega)) (show 1 < BIG by decide), u_beq (sb (show k < 2 ^ 62 by omega)) (show 2 < BIG by decide), decide_eq_true_eq]
  by_cases c0 : k = 0
  · rw [if_pos c0, if_pos c0]; exact names_alike A F _ _ _ _ _ (by omega) hh ha hb
  rw [if_neg c0, if_neg c0, if_neg no, if_neg no]
  by_cases c2 : k = 2
  · rw [if_pos c2, if_pos c2]; exact picture_alike A d _ _ _ _ _ (F2 c0 no) d0
  · rw [if_neg c2, if_neg c2]; exact text_alike A d _ _ _ _ (F2 c0 no) d0 (F3 c0 no c2) (by omega) ha hb
end
/-- the lines in which a clock has its digits, in a pane whose rectangle begins at line `y` and has `h` lines: the first one, and the first one behind them -/
def digitLines (g high y h : Nat) : Nat × Nat := let H := h - (g + 4) - 2; let t := middle (3 * high) H; if h < g + 4 + 2 then (0, 0) else (y + (g + 4) + t, y + (g + 4) + t + min (3 * high) H)
/-- **after a tick**: a pixel of a line in which no clock has its digits is as it was. `s` and `t` differ in the time only -/
theorem quiet (x y : List UInt8) (A : Alike x y) (F : Fit x) (w h : Nat) (hw : w < 65536) (hh : h < 65536) (s : State) (ok : s.Ok (filesOf x)) (t : List UInt8) (b : Nat)
    (out : ∀ i (hi : i < (s.tree.rects ⟨0, 0, w, h⟩).length), (filesOf x).kind (s.tree.panes.getD i list).what = 1 → let r := (s.tree.rects ⟨0, 0, w, h⟩)[i]
      let l := digitLines (at' x 529) (at' x (four x 512 + 1)) r.y r.h; ¬(l.1 ≤ b ∧ b < l.2)) (a : Nat) (ha : a < w) (hb : b < h) :
    shown x w h s a b = shown y w h { s with time := t } a b := by
  unfold shown; have T := rects_tiled s.tree ⟨0, 0, w, h⟩; have one := T.1 a b; rw [if_pos (by rw [has_iff]; dsimp only; omega)] at one
  have R := rects_count s.tree ⟨0, 0, w, h⟩
  obtain ⟨r, hr, has⟩ : ∃ r ∈ s.tree.rects ⟨0, 0, w, h⟩, r.has a b = true := by
    have : 0 < ((s.tree.rects ⟨0, 0, w, h⟩).filter (·.has a b)).length := by unfold owners at one; omega
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos this; exact ⟨r, (List.mem_filter.1 hr).1, (List.mem_filter.1 hr).2⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  rw [picture_is _ _ i _ _ hi has one, picture_is _ _ i _ _ hi has one]
  have B := T.2 _ hr; dsimp only at B; have O := out i hi; rw [has_iff] at has
  generalize (s.tree.rects ⟨0, 0, w, h⟩)[i] = r at *
  have ph := ok.small _ (getD_mem s.tree.panes i (by rw [R] at hi; exact hi))
  unfold draws window; try dsimp only
  rw [← A 529 (by decide), ← title_alike A F _ ph.1 _ _ _ (by omega) (by omega)]
  split; rfl
  split; rfl
  split; rfl
  next c1 c2 c3 =>
  by_cases k : (filesOf x).kind (s.tree.panes.getD i list).what = 1
  · have k' := k; rw [files_alike A F] at k'
    have c' : four y 520 ≤ 256 := by rw [← four_alike A (by decide)]; exact F.count
    rw [inner_clock x _ _ _ _ _ F.count k (by omega) (by omega) (by omega) (by omega), inner_clock y _ _ _ _ _ c' k' (by omega) (by omega) (by omega) (by omega)]
    have O := O k; unfold digitLines at O; dsimp only at O; rw [if_neg (by omega)] at O; dsimp only at O
    rw [← four_alike A (p := 512) (by decide), ← font_alike A F.font]
    unfold clock; dsimp only; rw [show (fontOf x (four x 512)).high = at' x (four x 512 + 1) from rfl, show r.h - 4 - at' x 529 - 2 = r.h - (at' x 529 + 4) - 2 by omega]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · exact inner_alike A F _ ph.1 ph.2.1 k _ _ _ _ (by omega) (by omega) (by omega)
/-- the same picture, if the files and the time are the same -/
theorem shown_alike (x y : List UInt8) (A : Alike x y) (F : Fit x) (w h : Nat) (hw : w < 65536) (hh : h < 65536) (s : State) (ok : s.Ok (filesOf x)) (tm : slice x 128 16 = slice y 128 16) (a b : Nat) (ha : a < w) (hb : b < h) :
    shown x w h s a b = shown y w h s a b := by
  unfold shown; have T := rects_tiled s.tree ⟨0, 0, w, h⟩; have R := rects_count s.tree ⟨0, 0, w, h⟩
  unfold picture; cases e : (s.tree.rects ⟨0, 0, w, h⟩).findIdx? (·.has a b) with
  | none => rfl
  | some i =>
    obtain ⟨hi, has, _⟩ := List.findIdx?_eq_some_iff_getElem.1 e; have B := T.2 _ (List.getElem_mem hi); dsimp only at B
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; rw [has_iff] at has
    generalize (s.tree.rects ⟨0, 0, w, h⟩)[i] = r at *
    have ph := ok.small _ (getD_mem s.tree.panes i (by rw [R] at hi; exact hi))
    unfold draws window; (try dsimp only); rw [← A 529 (by decide), ← title_alike A F _ ph.1 _ _ _ (by omega) (by omega)]
    split; rfl
    split; rfl
    split; rfl
    next c1 c2 c3 =>
    by_cases k : (filesOf x).kind (s.tree.panes.getD i list).what = 1
    · have k' := k; rw [files_alike A F] at k'
      have c' : four y 520 ≤ 256 := by rw [← four_alike A (by decide)]; exact F.count
      rw [inner_clock x _ _ _ _ _ F.count k (by omega) (by omega) (by omega) (by omega), inner_clock y _ _ _ _ _ c' k' (by omega) (by omega) (by omega) (by omega), ← four_alike A (p := 512) (by decide), ← font_alike A F.font, tm]
    · exact inner_alike A F _ ph.1 ph.2.1 k _ _ _ _ (by omega) (by omega) (by omega)
end Desk
