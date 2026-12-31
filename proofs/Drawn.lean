-- SPDX-License-Identifier: GPL-2.0-only
import Pixels
import Fonts
/-! # Theorem 1: after any keys the two programs together give the pixels of `picture` for the lines of `shown` -/
namespace Step
/-- a row of the screen as cells: the bar, `n` cells, the mark -/
def duos (n : Nat) : Option Row → List Duo
  | none => List.replicate (n + 2) (0, 0)
  | some r => (0, r.bar.look) :: r.cells.map Cell.duo ++ if r.broken then [(43, 2)] else List.replicate (n - r.cells.length + 1) (0, 0)
def two (d : Duo) : List UInt8 := [d.1, d.2]
def entryBytes (n : Nat) (e : Option Row) : List UInt8 := (duos n e).flatMap two
theorem zeros (k : Nat) : (List.replicate k ((0, 0) : Duo)).flatMap two = List.replicate (2 * k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]; rfl
theorem entry_some (n : Nat) (r : Row) : entryBytes n (some r) = r.bytes n := by
  unfold entryBytes duos Row.bytes; dsimp only; rw [List.cons_append, List.flatMap_cons, List.flatMap_append, ← List.append_assoc]
  congr 1; cases r.broken
  · simp only [Bool.false_eq_true, if_false]; rw [zeros]; congr 1
  · rfl
theorem duos_len (n : Nat) (e : Option Row) (h : EntryOk n e) : (duos n e).length = n + 2 := by
  cases e with
  | none => simp [duos]
  | some r =>
    have o := h r rfl; have o1 := o.short; have o2 := o.full
    cases q : r.broken
    · simp [duos, q]; omega
    · simp [duos, q, o2 q]
/-! ## Blocks of the same size -/
theorem flat_len {A : Type} (f : A → List UInt8) (z : Nat) (l : List A) (h : ∀ a ∈ l, (f a).length = z) : (l.flatMap f).length = z * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb]), List.length_cons, Nat.mul_add]; omega
theorem flat_drop {A : Type} (f : A → List UInt8) (z : Nat) (l : List A) (h : ∀ a ∈ l, (f a).length = z) (i : Nat) (hi : i ≤ l.length) : (l.flatMap f).drop (z * i) = (l.drop i).flatMap f := by
  have e : l.flatMap f = (l.take i).flatMap f ++ (l.drop i).flatMap f := by rw [← List.flatMap_append, List.take_append_drop]
  rw [e, List.drop_left' (by rw [flat_len f z _ fun a ha => h a (List.mem_of_mem_take ha)]; simp [Nat.min_eq_left hi])]
theorem flat_get {A : Type} (f : A → List UInt8) (z : Nat) (l : List A) (h : ∀ a ∈ l, (f a).length = z) (i p : Nat) (hi : i < l.length) (hp : p < z) : (l.flatMap f).getD (z * i + p) 0 = (f l[i]).getD p 0 := by
  have e := flat_drop f z l h i (by omega)
  rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, e, List.drop_eq_getElem_cons hi, List.flatMap_cons, List.getElem?_append_left (by rw [h _ (List.getElem_mem _)]; exact hp), List.getD_eq_getElem?_getD]
/-- the grid is the rows of the screen, one after the other -/
theorem grid_visible (s : Screen) (hn : 0 < s.cols) (ls : List Line) : gridOf s ls = (visible s ls).flatMap (entryBytes s.cols) := by
  have len : ∀ e ∈ List.replicate s.rows none ++ (flat s ls).map some, (entryBytes s.cols e).length = 2 * s.cols + 4 := by
    intro e he
    have ok : EntryOk s.cols e := by
      intro r hr; subst hr
      rcases List.mem_append.1 he with h | h
      · simp at h
      · obtain ⟨q, h1, h2⟩ := List.mem_map.1 h; cases h2; exact flat_ok s hn ls r h1
    rw [entryBytes, flat_len two 2 _ (fun _ _ => rfl), duos_len _ _ ok]; omega
  have e1 : blank s = (List.replicate s.rows none).flatMap (entryBytes s.cols) := by
    unfold blank; generalize s.rows = k; induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.flatMap_cons, ← ih, entryBytes, duos, zeros, List.replicate_append_replicate]; congr 1; rw [Nat.add_mul]; omega
  have e2 : rowsBytes s.cols ls = ((flat s ls).map some).flatMap (entryBytes s.cols) := by
    rw [List.flatMap_map, flat, rowsBytes, List.flatMap_assoc]
    refine Pixels.flat_congr fun l _ => ?_
    exact Pixels.flat_congr fun r _ => (entry_some s.cols r).symm
  unfold gridOf last; rw [e1, e2, ← List.flatMap_append, flat_len _ _ _ len]
  have : (2 * s.cols + 4) * (List.replicate s.rows none ++ (flat s ls).map some).length - s.rows * (2 * s.cols + 4) = (2 * s.cols + 4) * (flat s ls).length := by
    simp only [List.length_append, List.length_replicate, List.length_map]; rw [Nat.mul_add, Nat.mul_comm s.rows]; omega
  rw [this, flat_drop _ _ _ len _ (by simp)]; rfl
/-! ## A cell -/
/-- the font as bytes: letters 32 to 126, line by line, as nano/pixels.lean gets it -/
structure FontIs (f : List UInt8) (s : Screen) : Prop where
  len : f.length = 95 * s.w * s.h
  same : ∀ l : UInt8, 32 ≤ l → l < 127 → ∀ x < s.w, ∀ y < s.h, (f.getD (((l.toNat - 32) * s.h + y) * s.w + x) 0).toNat = s.font l x y
def Drawable (d : Duo) : Prop := (d.2 = 1 ∨ d.2 = 2) → 32 ≤ d.1 ∧ d.1 < 127
theorem cell_drawable (c : Cell) (h : c = space ∨ Good c) : 32 ≤ c.letter ∧ c.letter < 127 := by
  rcases h with rfl | h
  · decide
  · exact ⟨UInt8.le_of_lt h.1, h.2⟩
theorem duos_get (n : Nat) (r : Row) (h : r.Ok n) (q : Nat) (hq : q < n + 2) : (duos n (some r))[q]? = some (if q = 0 then (0, r.bar.look) else match r.cells[q - 1]? with | some c => c.duo | none => if r.broken then (43, 2) else (0, 0)) := by
  have o1 := h.short; have o2 := h.full
  cases q with
  | zero => rfl
  | succ q =>
    rw [duos, List.cons_append, List.getElem?_cons_succ, if_neg (Nat.succ_ne_zero q), Nat.add_sub_cancel]
    by_cases k : q < r.cells.length
    · rw [List.getElem?_append_left (by simpa using k), List.getElem?_map, List.getElem?_eq_getElem k]; rfl
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_eq_none (l := r.cells) (by omega), List.length_map]
      cases b : r.broken
      · simp only [Bool.false_eq_true, if_false]; rw [List.getElem?_replicate, if_pos (by omega)]
      · have := o2 b; simp only [if_true]; rw [show q - r.cells.length = 0 by omega]; rfl
theorem duos_drawable (n : Nat) (e : Option Row) (h : EntryOk n e) (q : Nat) (hq : q < n + 2) (d : Duo) (hd : (duos n e)[q]? = some d) : Drawable d := by
  cases e with
  | none => rw [duos, List.getElem?_replicate, if_pos hq] at hd; cases hd; intro k; revert k; decide
  | some r =>
    rw [duos_get n r (h r rfl) q hq] at hd; cases hd
    split
    · intro k; exfalso; revert k; cases r.bar <;> decide
    · split
      · rename_i c hc; intro _; exact cell_drawable c ((h r rfl).cells c (List.mem_of_getElem? hc))
      · split <;> (intro k; revert k; decide)
theorem letter_dot {f : List UInt8} {s : Screen} (hf : FontIs f s) (c : Cell) (hc : 32 ≤ c.letter ∧ c.letter < 127) (x y : Nat) (hx : x < s.w) (hy : y < s.h) : Pixels.dotOf f s.w s.h c.duo.1 c.duo.2 x y = ink s (some c) x y := by
  have := hf.same c.letter hc.1 hc.2 x hx y hy
  unfold Pixels.dotOf ink Cell.duo; simp only [this]; cases c.dim <;> rfl
/-- the two bars of Prompt.lean are in no line of Session.lean, and this pixel program does not know them -/
def OldBar (e : Option Row) : Prop := ∀ r, e = some r → r.bar ≠ .ran ∧ r.bar ≠ .goesOn
theorem fold_bars (n : Nat) (bar : Bar) (c : List Cell) : ∀ r ∈ fold n bar c, r.bar = bar := by
  fun_induction fold n bar c with
  | case1 c h ih => intro r hr; rcases List.mem_cons.1 hr with rfl | hr; rfl; exact ih r hr
  | case2 c h => intro r hr; rw [List.mem_singleton.1 hr]
theorem visible_old (s : Screen) (ls : List Line) : ∀ e ∈ visible s ls, OldBar e := by
  intro e he r er; subst er
  have he := List.mem_of_mem_drop (by unfold visible at he; exact he)
  rcases List.mem_append.1 he with he | he
  · have := (List.mem_replicate.1 he).2; cases this
  · obtain ⟨r', h1, h2⟩ := List.mem_map.1 he; cases h2
    unfold flat at h1; obtain ⟨l, -, h3⟩ := List.mem_flatMap.1 h1
    rw [fold_bars _ _ _ r h3]; cases l <;> exact ⟨by simp [Line.bar], by simp [Line.bar]⟩
theorem entry_dot {f : List UInt8} {s : Screen} (hf : FontIs f s) (e : Option Row) (h : EntryOk s.cols e) (old : OldBar e) (q x y : Nat) (hq : q < s.cols + 2) (hx : x < s.w) (hy : y < s.h) (d : Duo) (hd : (duos s.cols e)[q]? = some d) :
    Pixels.dotOf f s.w s.h d.1 d.2 x y = entry s e (s.w * q + x) y := by
  have e1 : (s.w * q + x) / s.w = q := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx]; rfl
  have e2 : (s.w * q + x) % s.w = x := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  cases e with
  | none => rw [duos, List.getElem?_replicate, if_pos hq] at hd; cases hd; rfl
  | some r =>
    have o := h r rfl
    rw [duos_get _ r o q hq] at hd; cases hd
    simp only [entry, e1, e2]
    by_cases q0 : q = 0
    · subst q0; rw [if_pos rfl, if_pos rfl, Nat.mul_zero, Nat.zero_add]; have := old r rfl; revert this; cases r.bar <;> intro this <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2
    rw [if_neg q0, if_neg q0]
    cases hc : r.cells[q - 1]? with
    | some c =>
      have k := (List.getElem?_eq_some_iff.1 hc).1
      rw [if_neg (c := q = s.cols + 1 ∧ r.broken = true) (by rintro ⟨h1, h2⟩; have := o.short; omega)]
      exact letter_dot hf c (cell_drawable c (o.cells c (List.mem_of_getElem? hc))) x y hx hy
    | none =>
      have k := List.getElem?_eq_none_iff.1 hc
      by_cases b : r.broken = true
      · have := o.full b
        rw [if_pos (c := q = s.cols + 1 ∧ r.broken = true) ⟨by omega, b⟩]; simp only [b, if_true]; exact letter_dot hf ⟨43, true⟩ (by decide) x y hx hy
      · rw [if_neg (c := q = s.cols + 1 ∧ r.broken = true) (fun h => b h.2)]; simp only [b, if_false]; rfl
/-- a cell of the grid, at row `k` and column `q` -/
theorem grid_get (s : Screen) (hn : 0 < s.cols) (ls : List Line) (k q : Nat) (hk : k < s.rows) (hq : q < s.cols + 2) :
    ∃ d, (duos s.cols ((visible s ls)[k]'(by rw [visible_length]; exact hk)))[q]? = some d ∧ (gridOf s ls).getD (2 * (k * (s.cols + 2) + q)) 0 = d.1 ∧ (gridOf s ls).getD (2 * (k * (s.cols + 2) + q) + 1) 0 = d.2 := by
  have hk' : k < (visible s ls).length := by rw [visible_length]; exact hk
  have ok := visible_ok s hn ls
  have L : ∀ e ∈ visible s ls, (entryBytes s.cols e).length = 2 * (s.cols + 2) := fun e he => by rw [entryBytes, flat_len two 2 _ (fun _ _ => rfl), duos_len _ _ (ok e he)]
  have hq' : q < (duos s.cols (visible s ls)[k]).length := by rw [duos_len _ _ (ok _ (List.getElem_mem _))]; exact hq
  have a : 2 * (k * (s.cols + 2) + q) = 2 * (s.cols + 2) * k + (2 * q) := by rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm k]
  refine ⟨_, List.getElem?_eq_getElem hq', ?_, ?_⟩
  · rw [grid_visible s hn, a, flat_get _ _ _ L k (2 * q) hk' (by omega)]; exact flat_get two 2 _ (fun _ _ => rfl) q 0 hq' (by omega)
  · rw [grid_visible s hn, a, Nat.add_assoc, flat_get _ _ _ L k (2 * q + 1) hk' (by omega)]; exact flat_get two 2 _ (fun _ _ => rfl) q 1 hq' (by omega)
/-- one point of the cells is the one of the picture -/
theorem point_shows {f : List UInt8} {s : Screen} (hf : FontIs f s) (h0 : 0 < s.cols) (h1 : 0 < s.w) (h2 : 0 < s.h) (ls : List Line) (X Y : Nat) (hY : Y < s.rows * s.h) (hX : X < (s.cols + 2) * s.w) :
    Pixels.cellsPixel f (gridOf s ls) (s.cols + 2) s.w s.h X Y = picture s ls X Y := by
  have k1 : Y / s.h < s.rows := (Nat.div_lt_iff_lt_mul h2).2 hY
  have k2 : X / s.w < s.cols + 2 := (Nat.div_lt_iff_lt_mul h1).2 hX
  obtain ⟨d, d1, d2, d3⟩ := grid_get s h0 ls (Y / s.h) (X / s.w) k1 k2
  unfold Pixels.cellsPixel; rw [d2, d3, entry_dot hf _ (visible_ok s h0 ls _ (List.getElem_mem _)) (visible_old s ls _ (List.getElem_mem _)) (X / s.w) _ _ k2 (Nat.mod_lt _ h1) (Nat.mod_lt _ h2) d d1, Nat.div_add_mod, ← picture_entry s ls X _ _ (Nat.mod_lt _ h2) k1, Nat.div_add_mod']
theorem grid_len (s : Screen) (ls : List Line) : (gridOf s ls).length = s.rows * (2 * (s.cols + 2)) := by unfold gridOf; rw [last_len _ _ (by simp [blank])]; congr 1
/-- the letters in the cells are ones that the font has -/
theorem grid_letters (s : Screen) (h0 : 0 < s.cols) (ls : List Line) (i : Nat) (hi : 2 * i + 1 < (gridOf s ls).length) (h : (gridOf s ls).getD (2 * i + 1) 0 = 1 ∨ (gridOf s ls).getD (2 * i + 1) 0 = 2) : 32 ≤ (gridOf s ls).getD (2 * i) 0 ∧ (gridOf s ls).getD (2 * i) 0 < 127 := by
  have hi : i < s.rows * (s.cols + 2) := by rw [grid_len, Nat.mul_left_comm] at hi; omega
  have k1 : i / (s.cols + 2) < s.rows := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
  obtain ⟨d, d1, d2, d3⟩ := grid_get s h0 ls (i / (s.cols + 2)) (i % (s.cols + 2)) k1 (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod'] at d2 d3; rw [d3] at h; rw [d2]
  exact duos_drawable _ _ (visible_ok s h0 ls _ (List.getElem_mem _)) _ (Nat.mod_lt _ (by omega)) d d1 h
/-- **The pixel program draws the picture of the specification**, for every list of lines: `n` lines of pixels from line `y` on. -/
theorem pixels_show {f : List UInt8} {s : Screen} (hf : FontIs f s) (c w h : UInt8) (hc : c.toNat = s.cols + 2) (hw : s.w = w.toNat) (hh : s.h = h.toNat) (h0 : 0 < s.cols) (h1 : 0 < s.w) (h2 : 0 < s.h) (hr : s.rows < 256) (ls : List Line) (y n : Nat) (hy : y + n ≤ s.rows * s.h) :
    Pixels.m (Pixels.ask c w h y n f (gridOf s ls)) = (List.range' y n).flatMap fun y => (List.range' 0 ((s.cols + 2) * s.w)).flatMap fun x => Pixels.bgr (picture s ls x y) := by
  rw [Pixels.draws c w h y n s.rows f _ (by omega) (by omega) (by omega) (by rw [← hw, ← hh]; exact hf.len) (by rw [grid_len, hc]) hr (by rw [← hh]; exact hy) (grid_letters s h0 ls), hc, ← hw, ← hh]
  exact Pixels.flat_congr fun Y hY => Pixels.flat_congr fun X hX => by
    rw [point_shows hf h0 h1 h2 ls X Y (by have := (List.mem_range'_1.1 hY).2; omega) (by have := (List.mem_range'_1.1 hX).2; omega)]
/-- **Theorem 1.** For every disk `D` and all keys `ks`: with at least 1210 rounds for each key, the loop waits for the next key, and the pixel program, given the cells that the loop shows, gives the pixels of `picture` for the lines of the session. -/
theorem screen_shows (D : Disk) {f : List UInt8} {s : Screen} (hf : FontIs f s) (c r w h : UInt8) (hc : s.cols = c.toNat) (hr : s.rows = r.toNat) (hw : s.w = w.toNat) (hh : s.h = h.toNat) (h1 : 45 ≤ c.toNat) (h2 : c.toNat ≤ 253) (h3 : 6 ≤ r.toNat) (hz : s.rows * (2 * s.cols + 4) ≤ 60000) (h4 : 0 < s.w) (h5 : 0 < s.h) (ks : List Event) :
    ∀ i ≥ 1210, kind (play D i c r ks) = 0 ∧ ∀ y n, y + n ≤ s.rows * s.h →
      Pixels.m (Pixels.ask (c + 2) w h y n f (payload (play D i c r ks))) = (List.range' y n).flatMap fun y => (List.range' 0 ((s.cols + 2) * s.w)).flatMap fun x => Pixels.bgr (picture s (shown s D ks) x y) := by
  have H := loop_shows D s c r hc hr h1 h2 h3 hz ks
  refine fun i hi => ⟨(H i hi).1, fun y n hy => ?_⟩
  have := r.toNat_lt
  rw [(H i hi).2]; exact pixels_show hf (c + 2) w h (by rw [UInt8.toNat_add, hc]; exact Nat.mod_eq_of_lt (by simp; omega)) hw hh (by omega) h4 h5 (by omega) _ y n hy
/-! ## The three fonts -/
def fontBytes (s : Screen) : List UInt8 := (List.range (95 * s.w * s.h)).map fun i => (s.font (i / s.w / s.h + 32).toUInt8 (i % s.w) (i / s.w % s.h)).toUInt8
theorem font_is (s : Screen) (hs : ∀ l x y, s.font l x y < 256) : FontIs (fontBytes s) s := by
  refine ⟨by simp [fontBytes], fun l l1 l2 x hx y hy => ?_⟩
  have l1 := UInt8.le_iff_toNat_le.1 l1; have l2 := UInt8.lt_iff_toNat_lt.1 l2; simp only [UInt8.reduceToNat] at l1 l2
  have a1 : (((l.toNat - 32) * s.h + y) * s.w + x) / s.w = (l.toNat - 32) * s.h + y := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx]; rfl
  have a2 : (((l.toNat - 32) * s.h + y) * s.w + x) % s.w = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have a3 : ((l.toNat - 32) * s.h + y) / s.h = l.toNat - 32 := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy]; rfl
  have a4 : ((l.toNat - 32) * s.h + y) % s.h = y := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  have b1 : (l.toNat - 32) * s.h + y < 95 * s.h := by
    have : (l.toNat - 32 + 1) * s.h ≤ 95 * s.h := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this; omega
  have b2 : ((l.toNat - 32) * s.h + y) * s.w + x < 95 * s.w * s.h := by
    have : ((l.toNat - 32) * s.h + y + 1) * s.w ≤ 95 * s.h * s.w := Nat.mul_le_mul_right _ b1
    rw [Nat.add_mul] at this; rw [Nat.mul_right_comm]; omega
  have b3 : (l.toNat - 32 + 32).toUInt8 = l := by rw [Nat.sub_add_cancel l1]; simp
  rw [fontBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range b2, Option.map_some, Option.getD_some, a1, a2, a3, a4, b3]
  exact Nat.mod_eq_of_lt (hs l x y)
theorem small_font (c r : Nat) : FontIs (fontBytes (small c r)) (small c r) := font_is _ fun _ _ _ => Nat.mod_lt _ (by decide)
theorem medium_font (c r : Nat) : FontIs (fontBytes (medium c r)) (medium c r) := font_is _ fun _ _ _ => Nat.mod_lt _ (by decide)
theorem large_font (c r : Nat) : FontIs (fontBytes (large c r)) (large c r) := font_is _ fun _ _ _ => Nat.mod_lt _ (by decide)
end Step
