-- SPDX-License-Identifier: GPL-2.0-only
import Rows
/-! # (d) The clock pane shows the time of the last tick, and two times never look the same -/
namespace Desk
theorem digit_eq (n : Nat) (h : n < 100000) : Paint.digit (u n) = u (48 + n % 10) := by
  unfold Paint.digit; rw [show (48 : UInt64) = u 48 from rfl, show (10 : UInt64) = u 10 from rfl, u_mod (by unfold BIG; omega) (by decide), u_add]
theorem lt_eight {j : Nat} (h : j < 8) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
theorem lt_ten {j : Nat} (h : j < 10) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
theorem time_len (t) : (showTime t).length = 8 := by unfold showTime; dsimp only; split <;> rfl
theorem date_len (t) : (showDate t).length = 10 := by unfold showDate; dsimp only; split <;> rfl
theorem sane_eq (x : List UInt8) : (Paint.sane x == 0) = decide (¬ Sane (slice x 128 16)) := by
  have T : ∀ i, i < 16 → ((slice x 128 16).getD i 0).toNat = at' x (128 + i) := fun i h => by rw [slice_get _ _ _ _ h]; rfl
  have Y : l2 x 128 = u (at' x 128 + 256 * at' x 129) := by rw [show (128 : UInt64) = u 128 from rfl, l2_u x (by decide)]; unfold two; rw [Nat.mul_comm 256]
  have b := fun p => at_lt x p; have K : ∀ n, n < 100000 → n < BIG := fun n h => by unfold BIG; omega
  have b0 := b 128; have b1 := b 129; have b2 := b 130; have b3 := b 131; have b4 := b 132; have b5 := b 133; have b6 := b 134
  unfold Paint.sane Sane; dsimp only; rw [Y]
  simp only [T 0 (by decide), T 1 (by decide), T 2 (by decide), T 3 (by decide), T 4 (by decide), T 5 (by decide), T 6 (by decide), Nat.reduceAdd,
    show rd x 130 = u (at' x 130) from rd_u x (p := 130) (by decide), show rd x 131 = u (at' x 131) from rd_u x (p := 131) (by decide), show rd x 132 = u (at' x 132) from rd_u x (p := 132) (by decide), show rd x 133 = u (at' x 133) from rd_u x (p := 133) (by decide), show rd x 134 = u (at' x 134) from rd_u x (p := 134) (by decide),
    show (1900 : UInt64) = u 1900 from rfl, show (9999 : UInt64) = u 9999 from rfl, show (12 : UInt64) = u 12 from rfl, show (31 : UInt64) = u 31 from rfl, show (24 : UInt64) = u 24 from rfl, show (60 : UInt64) = u 60 from rfl]
  have hy : at' x 128 + 256 * at' x 129 < 100000 := by omega
  generalize at' x 128 + 256 * at' x 129 = y at *
  have o : ∀ n, (1 ≤ u n) = (u 1 ≤ u n) := fun _ => rfl
  simp only [o, u_le (K 1900 (by omega)) (K y hy), u_le (K y hy) (K 9999 (by omega)), u_le (K 1 (by omega)) (K _ (Nat.lt_trans b2 (by decide))), u_le (K 1 (by omega)) (K _ (Nat.lt_trans b3 (by decide))), u_le (K _ (Nat.lt_trans b2 (by decide))) (K 12 (by omega)), u_le (K _ (Nat.lt_trans b3 (by decide))) (K 31 (by omega)),
    u_lt (K _ (Nat.lt_trans b4 (by decide))) (K 24 (by omega)), u_lt (K _ (Nat.lt_trans b5 (by decide))) (K 60 (by omega)), u_lt (K _ (Nat.lt_trans b6 (by decide))) (K 60 (by omega)), Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h => rw [show ((1 : UInt64) == 0) = false from rfl]; exact (decide_eq_false (by omega)).symm
  · next h => rw [show ((0 : UInt64) == 0) = true from rfl]; exact (decide_eq_true (by omega)).symm
/-- letter `j` of the time -/
theorem tim_eq (x : List UInt8) (t : List UInt8) (ht : slice x 128 16 = t) (j : Nat) (hj : j < 8) : Paint.tim x (u j) = u ((showTime t).getD j 0) := by
  subst ht; have T : ∀ i, i < 16 → ((slice x 128 16).getD i 0).toNat = at' x (128 + i) := fun i h => by rw [slice_get _ _ _ _ h]; rfl
  have b := fun p => at_lt x p
  have D : ∀ p, Paint.digit (u (at' x p)) = u (48 + at' x p % 10) := fun p => digit_eq _ (by have := b p; omega)
  have E : ∀ p, Paint.digit (u (at' x p) / 10) = u (48 + at' x p / 10 % 10) := fun p => by have := b p; rw [show (10 : UInt64) = u 10 from rfl, u_div (by unfold BIG; omega) (by decide), digit_eq _ (by omega)]
  have M := sane_eq x
  unfold Paint.tim showTime; dsimp only; rw [M]; simp only [T 2 (by decide), T 4 (by decide), T 5 (by decide), T 6 (by decide), Nat.reduceAdd]
  by_cases m : ¬ Sane (slice x 128 16)
  · simp only [decide_eq_true m, if_neg m, if_true]; rcases lt_eight hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [decide_eq_false m, if_pos (Decidable.not_not.1 m), Bool.false_eq_true, if_false, digits2, List.cons_append, List.nil_append]
    have r : ∀ k q, rd x (u k) = q → rd x (u k) = q := fun _ _ h => h
    rcases lt_eight hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show Paint.digit (rd x (u 132) / 10) = _; rw [rd_u x (by decide), E]; rfl
    · show Paint.digit (rd x (u 132)) = _; rw [rd_u x (by decide), D]; rfl
    · rfl
    · show Paint.digit (rd x (u 133) / 10) = _; rw [rd_u x (by decide), E]; rfl
    · show Paint.digit (rd x (u 133)) = _; rw [rd_u x (by decide), D]; rfl
    · rfl
    · show Paint.digit (rd x (u 134) / 10) = _; rw [rd_u x (by decide), E]; rfl
    · show Paint.digit (rd x (u 134)) = _; rw [rd_u x (by decide), D]; rfl
theorem dat_eq (x : List UInt8) (t : List UInt8) (ht : slice x 128 16 = t) (j : Nat) (hj : j < 10) : Paint.dat x (u j) = u ((showDate t).getD j 0) := by
  subst ht; have T : ∀ i, i < 16 → ((slice x 128 16).getD i 0).toNat = at' x (128 + i) := fun i h => by rw [slice_get _ _ _ _ h]; rfl
  have b := fun p => at_lt x p
  have D : ∀ n, n < 100000 → Paint.digit (u n) = u (48 + n % 10) := digit_eq
  have E : ∀ n k, 0 < k → n < 100000 → k < 100000 → Paint.digit (u n / u k) = u (48 + n / k % 10) := fun n k h0 h1 h2 => by rw [u_div (by unfold BIG; omega) (by unfold BIG; omega), digit_eq _ (Nat.lt_of_le_of_lt (Nat.div_le_self ..) h1)]
  have M := sane_eq x
  have Y : l2 x 128 = u (at' x 128 + 256 * at' x 129) := by rw [show (128 : UInt64) = u 128 from rfl, l2_u x (by decide)]; unfold two; rw [Nat.mul_comm 256]
  have y1 := b 128; have y2 := b 129; have y3 := b 130; have y4 := b 131
  unfold Paint.dat showDate; dsimp only; rw [M, Y]; simp only [T 0 (by decide), T 1 (by decide), T 2 (by decide), T 3 (by decide), Nat.reduceAdd]
  have hy : at' x 128 + 256 * at' x 129 < 100000 := by omega
  generalize at' x 128 + 256 * at' x 129 = y at *
  by_cases m : ¬ Sane (slice x 128 16)
  · simp only [decide_eq_true m, if_neg m, if_true, Bool.or_true]; rcases lt_ten hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [decide_eq_false m, if_pos (Decidable.not_not.1 m), Bool.false_eq_true, if_false, Bool.or_false, digits2, List.cons_append, List.nil_append]
    rcases lt_ten hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact E y 1000 (by decide) hy (by decide)
    · exact E y 100 (by decide) hy (by decide)
    · exact E y 10 (by decide) hy (by decide)
    · exact D y hy
    · rfl
    · show Paint.digit (rd x (u 130) / u 10) = _; rw [rd_u x (by decide)]; exact E _ 10 (by decide) (by omega) (by decide)
    · show Paint.digit (rd x (u 130)) = _; rw [rd_u x (by decide)]; exact D _ (by omega)
    · rfl
    · show Paint.digit (rd x (u 131) / u 10) = _; rw [rd_u x (by decide)]; exact E _ 10 (by decide) (by omega) (by decide)
    · show Paint.digit (rd x (u 131)) = _; rw [rd_u x (by decide)]; exact D _ (by omega)
theorem letter_small (l : List Nat) (h : ∀ c ∈ l, c < 256) (j : Nat) : l.getD j 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]; cases e : l[j]? with | none => exact Nat.zero_lt_succ _ | some c => exact h c (List.mem_of_getElem? e)
theorem time_small (t) : ∀ c ∈ showTime t, c < 256 := by
  unfold showTime digits2; dsimp only; split <;> simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] <;> intro c h <;> omega
theorem date_small (t) : ∀ c ∈ showDate t, c < 256 := by
  unfold showDate digits2; dsimp only; split
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]; intro c h; omega
  · intro c h; rw [List.eq_of_mem_replicate h]; decide
theorem mid_eq (x : List UInt8) (a b : Nat) (ha : a < 2 ^ 40) (hb : b < 2 ^ 40) : mid x (u a) (u b) = u (middle a b) := by
  unfold mid middle; simp only [u_lt (show a < BIG by unfold BIG; omega) (show b < BIG by unfold BIG; omega)]; split
  · rw [u_sub (by unfold BIG; omega) (by omega), show (2 : UInt64) = u 2 from rfl, u_div (by unfold BIG; omega) (by decide)]
  · rw [show (b - a) / 2 = 0 by omega]; rfl
/-- **the pane of the clock draws `clock`**, for the time in the state, with the large font -/
theorem inner_clock (x : List UInt8) (p : Pane) (w h a b : Nat) (count : four x 520 ≤ 256) (is : (filesOf x).kind p.what = 1) (hw : w < 65536) (hh : h < 65536) (ha : a < w) (hb : b < h) :
    inner x p w h a b = clock (fontOf x (four x 512)) (slice x 128 16) w h a b := by
  have K : ∀ q, q < 100000 → q < BIG := fun n h => by unfold BIG; omega
  have pw : p.what < four x 520 := by by_cases c : p.what < four x 520; exact c; have : (filesOf x).kind p.what = 0 := if_neg c; rw [this] at is; cases is
  have k1 : l4 x (ent x (u p.what)) = 1 := by
    have b0 := four_lt x 516; rw [ent, show (516 : UInt64) = u 516 from rfl, l4_u x (by decide), show (20 : UInt64) = u 20 from rfl, u_mul, u_add, l4_u x (by unfold BIG; omega)]
    have : (if p.what < four x 520 then four x (four x 516 + 20 * p.what) else 0) = 1 := is; rw [if_pos pw] at this; rw [this]; rfl
  unfold inner; dsimp only; rw [k1, if_neg (by decide), if_pos (by decide)]
  have f0 := four_lt x 512; generalize hf : four x 512 = f at *
  have g0 := at_lt x f; have g1 := at_lt x (f + 1)
  have L : l4 x 512 = u f := by rw [show (512 : UInt64) = u 512 from rfl, l4_u x (by decide), hf]
  unfold clockAt clock; dsimp only; rw [L, show (1 : UInt64) = u 1 from rfl, u_add, rd_u x (by unfold BIG; omega), rd_u x (by unfold BIG; omega)]
  simp only [show (3 : UInt64) = u 3 from rfl, show (2 : UInt64) = u 2 from rfl, show (16 : UInt64) = u 16 from rfl, show (10 : UInt64) = u 10 from rfl, u_mul]
  rw [mid_eq x _ h (by omega) (by omega), mid_eq x _ w (by omega) (by omega), mid_eq x _ w (by omega) (by omega)]
  show _ = (if middle (3 * at' x (f + 1)) h ≤ b ∧ b < middle (3 * at' x (f + 1)) h + 2 * at' x (f + 1) then (if a < middle (16 * at' x f) w then (0 : UInt64) else u (lineInk (fontOf x f) 2 (showTime (slice x 128 16)) (a - middle (16 * at' x f) w) (b - middle (3 * at' x (f + 1)) h)) * 0x010100)
    else if middle (3 * at' x (f + 1)) h ≤ b ∧ b < middle (3 * at' x (f + 1)) h + 3 * at' x (f + 1) then (if a < middle (10 * at' x f) w then (0 : UInt64) else u (lineInk (fontOf x f) 1 (showDate (slice x 128 16)) (a - middle (10 * at' x f) w) (b - middle (3 * at' x (f + 1)) h - 2 * at' x (f + 1))) * 0x010101) else 0)
  have m1 : middle (3 * at' x (f + 1)) h < 65536 := by unfold middle; omega
  have m2 : middle (16 * at' x f) w < 65536 := by unfold middle; omega
  have m3 : middle (10 * at' x f) w < 65536 := by unfold middle; omega
  generalize middle (3 * at' x (f + 1)) h = y at *; generalize middle (16 * at' x f) w = l at *; generalize middle (10 * at' x f) w = r at *
  simp only [u_add, u_le (K y (by omega)) (K b (by omega)), u_lt (K b (by omega)) (K (y + 2 * at' x (f + 1)) (by omega)), u_lt (K b (by omega)) (K (y + 3 * at' x (f + 1)) (by omega)), Bool.and_eq_true, decide_eq_true_eq]
  by_cases c1 : y ≤ b ∧ b < y + 2 * at' x (f + 1)
  · rw [if_pos c1, if_pos c1, u_sub (K b (by omega)) c1.1, u_div (K _ (by omega)) (by decide)]
    unfold Paint.pix; rw [if_neg (by decide)]; simp only [u_lt (K a (by omega)) (K l (by omega))]
    by_cases c2 : a < l
    · rw [if_pos c2, if_pos c2]
    rw [if_neg c2, if_neg c2, if_neg (by decide), if_pos (by decide)]; try dsimp only
    rw [rd_u x (by unfold BIG; omega), show (2 : UInt64) = u 2 from rfl, u_mul, u_sub (K a (by omega)) (by omega), u_div (K _ (by omega)) (K _ (by omega)), show (8 : UInt64) = u 8 from rfl]
    have q : (a - l) / (2 * at' x f) ≤ a - l := Nat.div_le_self ..
    have q2 : (a - l) % (2 * at' x f) ≤ a - l := Nat.mod_le ..
    simp only [u_lt (K ((a - l) / (2 * at' x f)) (by omega)) (show 8 < BIG by decide)]
    unfold lineInk; rw [time_len, show (fontOf x f).wide = at' x f from rfl]
    by_cases c3 : (a - l) / (2 * at' x f) < 8
    · rw [if_pos c3, if_pos c3, tim_eq x _ rfl _ c3, u_mod (K _ (by omega)) (K _ (by omega)), u_div (K _ (by omega)) (by decide), ink_eq x f _ _ _ f0 (letter_small _ (time_small _) _) (by omega) (by omega), Nat.mod_mul_right_div_self]
    · rw [if_neg c3, if_neg c3]; rfl
  rw [if_neg c1, if_neg c1]
  by_cases c4 : y ≤ b ∧ b < y + 3 * at' x (f + 1)
  · rw [if_pos c4, if_pos c4, u_sub (K b (by omega)) c4.1, u_sub (K _ (by omega)) (by omega)]
    unfold Paint.pix; rw [if_neg (by decide)]; simp only [u_lt (K a (by omega)) (K r (by omega))]
    by_cases c2 : a < r
    · rw [if_pos c2, if_pos c2]
    rw [if_neg c2, if_neg c2, if_neg (by decide), if_neg (by decide), if_pos (by decide)]; try dsimp only
    rw [rd_u x (by unfold BIG; omega), u_sub (K a (by omega)) (by omega), u_div (K _ (by omega)) (K _ (by omega)), show (10 : UInt64) = u 10 from rfl]
    have q : (a - r) / at' x f ≤ a - r := Nat.div_le_self ..
    have q2 : (a - r) % at' x f ≤ a - r := Nat.mod_le ..
    simp only [u_lt (K ((a - r) / at' x f) (by omega)) (show 10 < BIG by decide)]
    unfold lineInk; rw [date_len, show (fontOf x f).wide = at' x f from rfl, Nat.one_mul, Nat.div_one, Nat.div_one]
    by_cases c3 : (a - r) / at' x f < 10
    · rw [if_pos c3, if_pos c3, dat_eq x _ rfl _ c3, u_mod (K _ (by omega)) (K _ (by omega)), ink_eq x f _ _ _ f0 (letter_small _ (date_small _) _) (by omega) (by omega)]
    · rw [if_neg c3, if_neg c3]; rfl
  · rw [if_neg c4, if_neg c4]

/-! ## From the ticks to the pixels -/
/-- the time of the last tick; `t` if there was none -/
def lastTick (t : List UInt8) : List Event → List UInt8
  | [] => t
  | .tick t' :: es => lastTick t' es
  | .key _ :: es => lastTick t es
/-- a way to go on that keeps the time: after any events the state has the time of the last tick -/
def KeepsTime (go : Files → Nat → Nat → State → Event → State) : Prop := ∀ (F : Files) (w h : Nat) (es : List Event) (s : State), (es.foldl (go F w h) s).time = lastTick s.time es
theorem key_time (F : Files) (w h : Nat) (s : State) (k : Nat) : (next F w h s (.key k)).time = s.time := by unfold next; dsimp only; (repeat' split) <;> rfl
theorem keeps_time : KeepsTime next := by
  intro F w h es; induction es with
  | nil => intro s; rfl
  | cons e es ih => intro s; rw [List.foldl_cons, ih]; cases e with | tick t => rfl | key k => rw [key_time]; rfl
/-- a mistake: a clock that shows the tick before the last one, which it keeps in the second half of its 16 bytes -/
theorem one_behind_does_not : ¬ KeepsTime fun F w h s e => match e with | .tick t => { s with time := s.time.drop 8 ++ t.take 8 } | .key k => next F w h s (.key k) := fun h =>
  absurd (h ⟨0, fun _ => 0, fun _ => 0⟩ 0 0 [.tick (List.replicate 16 1), .tick (List.replicate 16 2)] ⟨List.replicate 16 0, 0, .pane list⟩) (by decide)
/-- **(d) a pane that shows the clock shows `showTime` of the last tick**, in large letters, `showDate` below it. `r` is the rectangle of pane `i`, and (`a`, `b`) a place in it behind the frame and the title -/
theorem clock_shows (x : List UInt8) (w h : Nat) (s : State) (es : List Event) (few : four x 520 ≤ 256) (hw : w < 65536) (hh : h < 65536) :
    let s' := after (filesOf x) w h s es; slice x 128 16 = s'.time →
    ∀ (i : Nat) (hi : i < (s'.tree.rects ⟨0, 0, w, h⟩).length), (filesOf x).kind (s'.tree.panes.getD i list).what = 1 → let r := (s'.tree.rects ⟨0, 0, w, h⟩)[i]
    ∀ a b, a < r.w - 4 → b < r.h - 4 - at' x 529 - 2 → shown x w h s' (r.x + 2 + a) (r.y + 2 + at' x 529 + 2 + b) = clock (fontOf x (four x 512)) (lastTick s.time es) (r.w - 4) (r.h - 4 - at' x 529 - 2) a b := by
  intro s' ht i hi kind r a b ha hb
  have T := rects_tiled s'.tree ⟨0, 0, w, h⟩; have R := T.2 r (List.getElem_mem hi); dsimp only at R
  have inn : r.has (r.x + 2 + a) (r.y + 2 + at' x 529 + 2 + b) = true := by rw [has_iff]; omega
  have one := T.1 (r.x + 2 + a) (r.y + 2 + at' x 529 + 2 + b); rw [if_pos (by rw [has_iff]; dsimp only; omega)] at one
  unfold shown; rw [picture_is _ _ i _ _ hi inn one]; unfold draws window; try dsimp only
  rw [show (s'.tree.rects ⟨0, 0, w, h⟩)[i] = r from rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega), show r.x + 2 + a - r.x - 2 = a by omega, show r.y + 2 + at' x 529 + 2 + b - r.y - 2 - at' x 529 - 2 = b by omega,
    inner_clock x _ _ _ a b few kind (by omega) (by omega) ha hb, ht, show s'.time = lastTick s.time es from keeps_time _ _ _ es s]

/-! ## Two times look different -/
/-- letters of a time -/
def ofTime : List Nat := [45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58]
/-- any two of these letters differ in a pixel, and no pixel is more than 255. desk/test/Table.lean computes it for the font in the image -/
def Font.Reads (f : Font) : Prop := (∀ c i j, f.ink c i j < 256) ∧ ∀ c ∈ ofTime, ∀ d ∈ ofTime, c ≠ d → ∃ i < f.wide, ∃ j < f.high, f.ink c i j ≠ f.ink d i j
theorem time_letters (t) : ∀ c ∈ showTime t, c ∈ ofTime := by
  have d : ∀ n, 48 + n % 10 ∈ ofTime := fun n => by have : n % 10 < 10 := Nat.mod_lt _ (by decide); generalize n % 10 = k at *; rcases lt_ten this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold showTime digits2; dsimp only; split <;> simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] <;> intro c h
  all_goals (repeat' (rcases h with h | h)) <;> (try subst h) <;> first | exact d _ | decide
/-- **if two times are written differently, their pictures differ**, in every pane that has room for them -/
theorem times_differ (f : Font) (reads : f.Reads) (t t' : List UInt8) (w h : Nat) (hw : 16 * f.wide ≤ w) (hh : 3 * f.high ≤ h) (ne : showTime t ≠ showTime t') : ∃ a < w, ∃ b < h, clock f t w h a b ≠ clock f t' w h a b := by
  obtain ⟨j, hj, e⟩ : ∃ j, ∃ _ : j < 8, (showTime t).getD j 0 ≠ (showTime t').getD j 0 := by
    refine Classical.byContradiction fun c => ne (List.ext_getElem (by rw [time_len, time_len]) fun j h1 h2 => ?_)
    rw [time_len] at h1; have := Classical.byContradiction fun c' => c ⟨j, h1, c'⟩; simpa [List.getD_eq_getElem?_getD, time_len, h1] using this
  have M : ∀ t, (showTime t).getD j 0 ∈ ofTime := fun t => time_letters t _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [time_len]; exact hj)]; exact List.getElem_mem _)
  obtain ⟨i, hi, k, hk, d⟩ := reads.2 _ (M t) _ (M t') e
  have j16 : 2 * f.wide * j + 2 * f.wide ≤ 16 * f.wide := by have : 2 * f.wide * (j + 1) ≤ 2 * f.wide * 8 := Nat.mul_le_mul_left _ hj; rw [Nat.mul_add] at this; omega
  have L : ∀ t, lineInk f 2 (showTime t) (2 * f.wide * j + 2 * i) (2 * k) = f.ink ((showTime t).getD j 0) i k := by
    intro t; have e1 : (2 * f.wide * j + 2 * i) / (2 * f.wide) = j := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    unfold lineInk; rw [e1, if_pos (by rw [time_len]; exact hj), Nat.mul_assoc 2, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide), Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_div_cancel_left _ (by decide)]
  have x1 : middle (16 * f.wide) w + 16 * f.wide ≤ w := by unfold middle; omega
  have x2 : middle (3 * f.high) h + 3 * f.high ≤ h := by unfold middle; omega
  refine ⟨middle (16 * f.wide) w + (2 * f.wide * j + 2 * i), by omega, middle (3 * f.high) h + 2 * k, by omega, ?_⟩
  have C : ∀ t, clock f t w h (middle (16 * f.wide) w + (2 * f.wide * j + 2 * i)) (middle (3 * f.high) h + 2 * k) = u (f.ink ((showTime t).getD j 0) i k * 65792) := by
    intro t; unfold clock; dsimp only; rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, L, ← u_mul]; rfl
  have b1 := reads.1 ((showTime t).getD j 0) i k; have b2 := reads.1 ((showTime t').getD j 0) i k
  rw [C, C]; intro q; rw [u_inj (by unfold BIG; omega) (by unfold BIG; omega)] at q; omega
/-- and two times of a day are written differently -/
theorem written (t t' : List UInt8) (h : Sane t ∧ Sane t') (same : showTime t = showTime t') :
    (t.getD 4 0).toNat = (t'.getD 4 0).toNat ∧ ((t.getD 5 0).toNat = (t'.getD 5 0).toNat ∧ (t.getD 6 0).toNat = (t'.getD 6 0).toNat) := by
  have a := h.1.2; have b := h.2.2
  unfold showTime digits2 at same; dsimp only at same a b; rw [if_pos h.1, if_pos h.2] at same
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at same; omega
/-- **what is no time is never shown as one**: dashes, for the 0 of a clock that failed, for hour 24, for month 13 -/
def NoFalseTime (show' : List UInt8 → List Nat) : Prop := ∀ t, ¬ Sane t → ∀ c ∈ show' t, c = 45 ∨ c = 58
theorem no_false_time : NoFalseTime showTime ∧ NoFalseTime showDate := by
  constructor <;> intro t h c hc
  · unfold showTime at hc; dsimp only at hc; rw [if_neg h] at hc; simp at hc; omega
  · unfold showDate at hc; dsimp only at hc; rw [if_neg h] at hc; exact .inl (List.eq_of_mem_replicate hc)
/-- a mistake, and how it was before: only the month is looked at -/
theorem month_only_does_not : ¬ NoFalseTime fun t => if (t.getD 2 0).toNat = 0 then [45] else digits2 (t.getD 4 0).toNat := fun h =>
  absurd (h [234, 7, 13, 1, 24] (by decide) 50 (by decide)) (by decide)
/-- `Font.Reads` as something that can be computed -/
def reads (f : Font) : Bool := ofTime.all fun c => ofTime.all fun d => c == d || (List.range f.wide).any fun i => (List.range f.high).any fun j => f.ink c i j != f.ink d i j
theorem reads_is (x : List UInt8) (p : Nat) (h : reads (fontOf x p) = true) : (fontOf x p).Reads := by
  refine ⟨fun c i j => ?_, fun c hc d hd ne => ?_⟩
  · unfold fontOf; dsimp only; split; exact at_lt ..; decide
  · unfold reads at h; have := List.all_eq_true.1 (List.all_eq_true.1 h c hc) d hd
    simp only [Bool.or_eq_true, beq_iff_eq, ne, false_or, List.any_eq_true, List.mem_range, bne_iff_ne] at this; exact this
end Desk
