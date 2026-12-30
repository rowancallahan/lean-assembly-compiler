-- SPDX-License-Identifier: GPL-2.0-only
import Driven
import Swap
/-! # `drive` shows the picture: only rows that changed are drawn, and then all of the screen is right -/
namespace Base
/-- the byte `X` of line `Y` of the screen: the newest piece that covers it, or none was drawn there. A piece: bytes in a line, the first line, the bytes -/
def lit : List (Nat × Nat × List UInt8) → Nat → Nat → Option UInt8
  | [], _, _ => none
  | (z, y, l) :: d, Y, X => if y ≤ Y ∧ X < z ∧ (Y - y) * z + X < l.length then some (l.getD ((Y - y) * z + X) 0) else lit d Y X
/-- the screen: columns for text, rows, the size of a letter; the font's bytes; is red the first colour? the bytes in a line, and how many lines -/
structure Look where
  (c r w h : UInt8)
  font : List UInt8
  red : Bool
  (wide high : Nat)
namespace Look
variable (L : Look)
/-- cells in a row, with the two for the bar -/
def cells : Nat := L.c.toNat + 2
/-- bytes for a row in the memory; bytes for a line on the screen -/
def row : Nat := 2 * L.cells
def line : Nat := L.cells * L.w.toNat * 4
structure Ok : Prop where
  cols : L.c.toNat ≤ 253
  w : 0 < L.w.toNat
  h : 0 < L.h.toNat
  font : L.font.length = 95 * L.w.toNat * L.h.toNat
  small : L.font.length + 2 ≤ 65536
  wide : L.line ≤ L.wide
  wide' : L.wide ≤ 65536
  high : L.r.toNat * L.h.toNat ≤ L.high
  grid : L.r.toNat * L.row ≤ 60000
/-- the four bytes of a pixel -/
def dot (c : Colour) : List UInt8 := if L.red then [c.1.toUInt8, c.2.1.toUInt8, c.2.2.toUInt8, 0] else Pixels.bgr c
/-- line `Y` of the picture of the cells `g` -/
def dots (g : List UInt8) (Y : Nat) : List UInt8 := (List.range' 0 (L.cells * L.w.toNat)).flatMap fun x => L.dot (Pixels.cellsPixel L.font g L.cells L.w.toNat L.h.toNat x Y)
/-- what byte `X` of line `Y` of the whole screen must be: outside the rows it is black -/
def full (g : List UInt8) (Y X : Nat) : UInt8 := if Y < L.r.toNat * L.h.toNat ∧ X < L.line then (L.dots g Y).getD X 0 else 0
/-- row `i` of the cells -/
def rowOf (g : List UInt8) (i : Nat) : List UInt8 := (g.drop (i * L.row)).take L.row
end Look
theorem dot_len (L : Look) (c : Colour) : (L.dot c).length = 4 := by unfold Look.dot; split <;> rfl
theorem dots_len (L : Look) (g : List UInt8) (Y : Nat) : (L.dots g Y).length = L.line := by
  unfold Look.dots Look.line; rw [Step.flat_len _ 4 _ fun _ _ => dot_len L _]; simp [Nat.mul_comm]
/-- a line depends on its row only -/
theorem dots_row (L : Look) (hw : 0 < L.w.toNat) (hh : 0 < L.h.toNat) (g g' : List UInt8) (Y : Nat) (h : L.rowOf g (Y / L.h.toNat) = L.rowOf g' (Y / L.h.toNat)) : L.dots g Y = L.dots g' Y := by
  unfold Look.dots; refine Pixels.flat_congr fun x hx => ?_
  have hx : x / L.w.toNat < L.cells := (Nat.div_lt_iff_lt_mul hw).2 (by have := (List.mem_range'_1.1 hx).2; omega)
  have get : ∀ (l : List UInt8) (j : Nat), j < L.row → l.getD (Y / L.h.toNat * L.row + j) 0 = (L.rowOf l (Y / L.h.toNat)).getD j 0 := fun l j hj => by
    rw [Look.rowOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj, List.getElem?_drop]
  have a : 2 * (Y / L.h.toNat * L.cells + x / L.w.toNat) = Y / L.h.toNat * L.row + 2 * (x / L.w.toNat) := by unfold Look.row; rw [Nat.mul_add, Nat.mul_left_comm]
  congr 1; unfold Pixels.cellsPixel
  rw [a, Nat.add_assoc, get g _ (by unfold Look.row; omega), get g _ (by unfold Look.row; omega), get g' _ (by unfold Look.row; omega), get g' _ (by unfold Look.row; omega), h]
/-- `swap` makes the lines for a screen with red first -/
theorem turn_flat {A : Type} (l : List A) (F : A → Colour) : Swap.turn (l.flatMap fun a => Pixels.bgr (F a)) = l.flatMap fun a => [(F a).1.toUInt8, (F a).2.1.toUInt8, (F a).2.2.toUInt8, 0] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, ← ih]; rfl
theorem bgr_len {A : Type} (l : List A) (F : A → Colour) : (l.flatMap fun a => Pixels.bgr (F a)).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; show 4 + _ = _; omega
/-- lines `y` to `y + n - 1` in one piece -/
def Look.piece (L : Look) (g : List UInt8) (y n : Nat) : List UInt8 := (List.range' y n).flatMap (L.dots g)
theorem piece_len (L : Look) (g : List UInt8) (y n : Nat) : (L.piece g y n).length = n * L.line := by
  unfold Look.piece; rw [Step.flat_len _ L.line _ fun _ _ => dots_len ..]; simp [Nat.mul_comm]
/-- what a piece shows -/
theorem lit_piece (L : Look) (hl : 0 < L.line) (g : List UInt8) (y n Y X : Nat) (d) : lit ((L.line, y, L.piece g y n) :: d) Y X = if y ≤ Y ∧ Y < y + n ∧ X < L.line then some ((L.dots g Y).getD X 0) else lit d Y X := by
  rw [lit, piece_len]
  by_cases h : y ≤ Y ∧ X < L.line
  · have e : ((Y - y) * L.line + X < n * L.line) ↔ Y < y + n := by
      constructor
      · intro q; have : (Y - y) < n := by
          refine Nat.lt_of_not_le fun z => ?_
          have := Nat.mul_le_mul_right L.line z; omega
        omega
      · intro q; have := Nat.mul_le_mul_right L.line (show Y - y + 1 ≤ n by omega); rw [Nat.add_mul] at this; omega
    by_cases q : Y < y + n
    · rw [if_pos ⟨h.1, h.2, e.2 q⟩, if_pos ⟨h.1, q, h.2⟩]; congr 1
      have := Step.flat_get (L.dots g) L.line (List.range' y n) (fun _ _ => dots_len ..) (Y - y) X (by simp; omega) h.2
      unfold Look.piece; rw [Nat.mul_comm, this, List.getElem_range']; congr 2; omega
    · rw [if_neg (fun z => q (e.1 z.2.2)), if_neg (fun z => q z.2.1)]
  · rw [if_neg (fun z => h ⟨z.1, z.2.1⟩), if_neg (fun z => h ⟨z.1, z.2.2⟩)]
/-! ## What the programs make of a question -/
/-- the cells of a grid: as many as the screen has, and a letter where one is to be drawn -/
structure Grid (L : Look) (g : List UInt8) : Prop where
  long : g.length = L.r.toNat * L.row
  letters : ∀ i, 2 * i + 1 < g.length → (g.getD (2 * i + 1) 0 = 1 ∨ g.getD (2 * i + 1) 0 = 2) → 32 ≤ g.getD (2 * i) 0 ∧ g.getD (2 * i) 0 < 127
def Look.raw (L : Look) (g : List UInt8) (y n : Nat) : List UInt8 := (List.range' y n).flatMap fun y => (List.range' 0 (L.cells * L.w.toNat)).flatMap fun p => Pixels.bgr (Pixels.cellsPixel L.font g L.cells L.w.toNat L.h.toNat p y)
theorem raw_eq (L : Look) (K : L.Ok) {g} (G : Grid L g) (y n : Nat) (hy : y + n ≤ L.r.toNat * L.h.toNat) : Pixels.m (Pixels.ask (L.c + 2) L.w L.h y n L.font g) = L.raw g y n := by
  have c2 : (L.c + 2).toNat = L.cells := by rw [UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by have := K.cols; simp; omega)
  rw [Pixels.draws (L.c + 2) L.w L.h y n L.r.toNat L.font g (by rw [c2]; unfold Look.cells; omega) K.w K.h K.font (by rw [c2]; exact G.long) L.r.toNat_lt hy G.letters, c2]; rfl
theorem raw_flat (L : Look) (g : List UInt8) (y n : Nat) : L.raw g y n = ((List.range' y n).flatMap fun y => (List.range' 0 (L.cells * L.w.toNat)).map fun p => (y, p)).flatMap fun a => Pixels.bgr (Pixels.cellsPixel L.font g L.cells L.w.toNat L.h.toNat a.2 a.1) := by
  rw [List.flatMap_assoc]; exact Pixels.flat_congr fun y _ => by rw [List.flatMap_map]
theorem raw_piece (L : Look) (g : List UInt8) (y n : Nat) : L.piece g y n = if L.red then Swap.turn (L.raw g y n) else L.raw g y n := by
  split
  · rename_i h; rw [raw_flat, turn_flat, List.flatMap_assoc]; exact Pixels.flat_congr fun y _ => by rw [List.flatMap_map]; unfold Look.dots Look.dot; simp only [if_pos h]
  · rename_i h; exact Pixels.flat_congr fun y _ => by unfold Look.dots Look.dot; simp only [if_neg h]
theorem raw_len (L : Look) (g : List UInt8) (y n : Nat) : (L.raw g y n).length = n * L.line := by
  have : ∀ y, ((List.range' 0 (L.cells * L.w.toNat)).flatMap fun p => Pixels.bgr (Pixels.cellsPixel L.font g L.cells L.w.toNat L.h.toNat p y)).length = L.line := fun y => by rw [bgr_len]; simp [Look.line, Nat.mul_comm]
  unfold Look.raw; rw [Step.flat_len _ L.line _ fun _ _ => this _]; simp [Nat.mul_comm]
/-- the seven bytes in front of the font, and one that the font overwrites -/
theorem head_word (a b c d e f g : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) (he : e < 256) (hf : f < 256) (hg : g < 256) (x : UInt64)
    (hx : x.toNat = a + b * 256 + c * 65536 + d * 16777216 + e * 4294967296 + f * 1099511627776 + g * 281474976710656) : word x = [a.toUInt8, b.toUInt8, c.toUInt8, d.toUInt8, e.toUInt8, f.toUInt8, g.toUInt8, 0] := by
  have t : ∀ m : Nat, m.toUInt8.toNat = m % 256 := fun m => by simp [Nat.toUInt8]
  have h32 : ∀ k : UInt64, k.toNat < 32 → ((x >>> 32) >>> k).toUInt8.toNat = x.toNat / 4294967296 / 2 ^ k.toNat % 256 := by
    intro k hk; rw [byte_nat _ k (by omega), UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have b1 := byte_nat x 8 (by decide); have b2 := byte_nat x 16 (by decide); have b3 := byte_nat x 24 (by decide)
  have b5 := h32 8 (by decide); have b6 := h32 16 (by decide); have b7 := h32 24 (by decide)
  have b0 : x.toUInt8.toNat = x.toNat % 256 := by simp
  have b4 : (x >>> 32).toUInt8.toNat = x.toNat / 4294967296 % 256 := by rw [byte_nat x 32 (by decide)]; rfl
  simp only [UInt64.reduceToNat, Nat.reducePow] at b1 b2 b3 b5 b6 b7
  unfold word four; simp only [List.cons_append, List.nil_append]
  congr 1; · exact UInt8.toNat_inj.1 (by rw [b0, t, hx]; omega)
  congr 1; · exact UInt8.toNat_inj.1 (by rw [b1, t, hx]; omega)
  congr 1; · exact UInt8.toNat_inj.1 (by rw [b2, t, hx]; omega)
  congr 1; · exact UInt8.toNat_inj.1 (by rw [b3, t, hx]; omega)
  congr 1; · exact UInt8.toNat_inj.1 (by rw [b4, t, hx]; omega)
  congr 1; · exact UInt8.toNat_inj.1 (by rw [b5, t, hx]; omega)
  congr 1; · exact UInt8.toNat_inj.1 (by rw [b6, t, hx]; omega)
  congr 1; · exact UInt8.toNat_inj.1 (by rw [b7, hx]; show _ = 0; omega)
/-! ## Which rows changed -/
theorem same_eq (x : List UInt8) (n : Nat) : ∀ (i e : UInt64), i.toNat ≤ e.toNat → e.toNat < 2 ^ 32 → e.toNat - i.toNat ≤ n → Drive.same n x i e ≠ 0 → ∀ j, i.toNat ≤ j → j < e.toNat → x.getD j 0 = x.getD (j + 65536) 0 := by
  induction n with
  | zero => intro i e _ _ _ _ j _ _; omega
  | succ n ih =>
    intro i e h1 h2 h3 h j j1 j2
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have i6 : (i + 65536).toNat = i.toNat + 65536 := by rw [UInt64.toNat_add, show UInt64.toNat 65536 = 65536 from rfl]; omega
    rw [Drive.same, if_pos (by rw [lt64]; omega)] at h; split at h
    · rename_i q; simp only [beq_iff_eq] at q
      by_cases z : j = i.toNat
      · have : (x.getD i.toNat 0).toUInt64 = (x.getD (i + 65536).toNat 0).toUInt64 := q
        rw [z, ← i6]; exact (u8c _ _).mp this
      · exact ih (i + 1) e (by omega) h2 (by omega) h j (by omega) j2
    · exact absurd rfl h
/-- the rows before the one that `row` finds are not of the kind `y` -/
theorem row_eq (x : List UInt8) (n : Nat) : ∀ (a e r y : UInt64), a.toNat ≤ e.toNat → e.toNat < 1000 → e.toNat - a.toNat ≤ n → ∃ b, Drive.row n x a e r y = b ∧ a.toNat ≤ b.toNat ∧ b.toNat ≤ e.toNat ∧
    ∀ i : UInt64, a.toNat ≤ i.toNat → i.toNat < b.toNat → ((if Drive.g x 37 == 0 then 0 else Drive.same (len' x) x (384 + i * r) (384 + i * r + r)) == y) = false := by
  induction n with
  | zero => intro a e r y h1 _ h3; exact ⟨a, rfl, Nat.le_refl _, h1, fun i _ _ => by omega⟩
  | succ n ih =>
    intro a e r y h1 h2 h3; rw [Drive.row]; split
    · rename_i q; rw [lt64] at q
      by_cases z : ((if Drive.g x 37 == 0 then 0 else Drive.same (len' x) x (384 + a * r) (384 + a * r + r)) == y) = true
      · rw [if_pos z]; exact ⟨a, rfl, Nat.le_refl _, h1, fun i _ _ => by omega⟩
      · rw [if_neg z]
        have i1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
        obtain ⟨b, b1, b2, b3, b4⟩ := ih (a + 1) e r y (by omega) h2 (by omega)
        refine ⟨b, b1, by omega, b3, fun i i2 i3 => ?_⟩
        by_cases w : i.toNat = a.toNat
        · rw [UInt64.toNat_inj.1 w]; exact Bool.eq_false_iff.2 z
        · exact b4 i (by omega) i3
    · exact ⟨a, rfl, Nat.le_refl _, h1, fun i _ _ => by omega⟩
/-! ## The invariant -/
def FONT : Nat := 0x1340000
def OLD : Nat := 0x1350000
def NEW : Nat := 0x1360000
/-- what the start left: the look of the screen in the cells, and the font -/
structure Looks (L : Look) (w : Mem) (c : Cells) : Prop where
  cols : c 5 = L.c.toUInt64
  rows : c 6 = L.r.toUInt64
  w1 : c 33 = L.w.toUInt64
  h1 : c 34 = L.h.toUInt64
  red : c 36 = if L.red then 1 else 0
  font : slice w (FONT + 2) L.font.length = L.font
theorem Looks.stay {L w c w' c'} (H : Looks L w c) (hf : L.font.length + 2 ≤ 65536) (h5 : c' 5 = c 5) (h6 : c' 6 = c 6) (h33 : c' 33 = c 33) (h34 : c' 34 = c 34) (h36 : c' 36 = c 36) (hw : ∀ i, FONT ≤ i → i < OLD → w' i = w i) : Looks L w' c' :=
  ⟨h5.trans H.cols, h6.trans H.rows, h33.trans H.w1, h34.trans H.h1, h36.trans H.red, by rw [slice_congr (w := w) fun i i1 i2 => hw i (by omega) (by simp only [FONT, OLD] at *; omega)]; exact H.font⟩
/-- `drive` is at row `a`: above it the screen shows the new cells `g`, from there on still the old ones, if there are some; around the rows it is black -/
structure Painting (L : Look) (g old : List UInt8) (d : List (Nat × Nat × List UInt8)) (a : Nat) (w : Mem) (c : Cells) : Prop where
  looks : Looks L w c
  news : slice w NEW g.length = g
  olds : slice w OLD old.length = old
  same : old.length = g.length
  above : ∀ Y X, Y / L.h.toNat < a → Y < L.r.toNat * L.h.toNat → X < L.line → lit d Y X = some ((L.dots g Y).getD X 0)
  below : c 37 ≠ 0 → ∀ Y X, a ≤ Y / L.h.toNat → Y < L.r.toNat * L.h.toNat → X < L.line → lit d Y X = some ((L.dots old Y).getD X 0)
  around : ∀ Y X, Y < L.high → X < L.wide → ¬(Y < L.r.toNat * L.h.toNat ∧ X < L.line) → lit d Y X = some 0
theorem m_show (c : Cells) (v : List UInt8) (h : c 4 = 7) : Drive.m (seen c v) = Drive.show' (seen c v) [] := by phase h
theorem m_key (c : Cells) (v : List UInt8) (h : c 4 = 8) : Drive.m (seen c v) = if Drive.g (seen c v) 3 == 0 || 255 < Drive.g (seen c v) 3 then Drive.key (seen c v) [] else Drive.tell (seen c v) (Drive.g (seen c v) 3) [] := by phase h
theorem m_around (c : Cells) (v : List UInt8) (h : c 4 = 9) : Drive.m (seen c v) = Drive.around (seen c v) [] := by phase h
theorem m_paint (c : Cells) (v : List UInt8) (h : c 4 = 20) : Drive.m (seen c v) = Drive.paint (seen c v) [] := by phase h
/-- the pieces of the view: the old rows, and 65536 bytes behind them the new ones -/
theorem view_rows {L g old d a w c} (P : Painting L g old d a w c) (hg : g.length ≤ 60000) (c' : Cells) (v : List UInt8) (hv : v = slice w OLD (65536 + g.length)) (j : Nat) (hj : j < g.length) :
    (seen c' v).getD (384 + j) 0 = old.getD j 0 ∧ (seen c' v).getD (384 + j + 65536) 0 = g.getD j 0 := by
  have e : ∀ k, (seen c' v).getD (384 + k) 0 = v.getD k 0 := fun k => by
    rw [seen, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bytes_len]; omega), bytes_len, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  have s := P.same
  refine ⟨?_, ?_⟩
  · rw [e, hv, slice_get _ _ _ _ (by omega)]; conv => rhs; rw [← P.olds, slice_get _ _ _ _ (by omega)]
  · rw [Nat.add_assoc, e, hv, slice_get _ _ _ _ (by omega)]; conv => rhs; rw [← P.news, slice_get _ _ _ _ hj]
    congr 1; simp only [OLD, NEW]; omega
/-- what the picture's rounds may change, and no more: the input and the output, the old rows, and these cells -/
structure Frame (w : Mem) (c : Cells) (w' : Mem) (c' : Cells) : Prop where
  mem : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < OLD ∨ NEW ≤ i → w' i = w i
  cell : ∀ i, i ∉ [0, 1, 4, 30, 37, 38, 40] → c' i = c i
theorem Frame.refl (w c) : Frame w c w c := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem Frame.trans {a b c d e f} (h : Frame a b c d) (h' : Frame c d e f) : Frame a b e f := ⟨fun i h1 h2 h3 => (h'.mem i h1 h2 h3).trans (h.mem i h1 h2 h3), fun i hi => (h'.cell i hi).trans (h.cell i hi)⟩
/-- the lines `y` to `y + n - 1` of the new cells are ready at the output -/
structure Ready (w : Mem) (c : Cells) (l : List UInt8) (y n e : Nat) : Prop where
  good : c 0 = 0
  long : (c 1).toNat = l.length
  out : slice w OUT l.length = l
  first : (c 30).toNat = y
  many : (c 40).toNat = n
  next : (c 38).toNat = e
/-- what is so where a key is wanted: the screen is right, and the rows are kept -/
structure Shows (L : Look) (g : List UInt8) (d : List (Nat × Nat × List UInt8)) (w : Mem) (c : Cells) : Prop where
  looks : Looks L w c
  olds : slice w OLD g.length = g
  drawn : c 37 ≠ 0
  right : ∀ Y X, Y < L.high → X < L.wide → lit d Y X = some (L.full g Y X)
theorem full_in (L : Look) (g) {Y X} (h : Y < L.r.toNat * L.h.toNat ∧ X < L.line) : L.full g Y X = (L.dots g Y).getD X 0 := if_pos h
theorem full_out (L : Look) (g) {Y X} (h : ¬(Y < L.r.toNat * L.h.toNat ∧ X < L.line)) : L.full g Y X = 0 := if_neg h
/-- rows that `row` passed over are the same in the old and the new cells -/
theorem passed {L g old d a w c} (P : Painting L g old d a w c) (hg : g.length ≤ 60000) (hr : g.length = L.r.toNat * L.row) (hc : L.c.toNat ≤ 253) {c' : Cells} {v : List UInt8} (hv : v = slice w OLD (65536 + g.length)) (i r : UInt64) (hi : i.toNat < L.r.toNat) (rr : r.toNat = L.row)
    (h : ((if Drive.g (seen c' v) 37 == 0 then 0 else Drive.same (len' (seen c' v)) (seen c' v) (384 + i * r) (384 + i * r + r)) == 0) = false) : Drive.g (seen c' v) 37 ≠ 0 ∧ L.rowOf old i.toNat = L.rowOf g i.toNat := by
  by_cases z : (Drive.g (seen c' v) 37 == 0) = true
  · rw [if_pos z] at h; exact absurd h (by decide)
  rw [if_neg z] at h
  refine ⟨by simpa using z, ?_⟩
  have rs : L.row ≤ 510 := by unfold Look.row Look.cells; omega
  have b := Nat.mul_le_mul_right L.row (show i.toNat + 1 ≤ L.r.toNat by omega); rw [Nat.add_mul] at b
  have m1 : (i * r).toNat = i.toNat * L.row := by rw [UInt64.toNat_mul, rr]; exact Nat.mod_eq_of_lt (by omega)
  have m2 : (384 + i * r).toNat = 384 + i.toNat * L.row := by rw [UInt64.toNat_add, m1, show UInt64.toNat 384 = 384 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have m3 : (384 + i * r + r).toNat = 384 + i.toNat * L.row + L.row := by rw [UInt64.toNat_add, m2, rr]; exact Nat.mod_eq_of_lt (by omega)
  have sl : (seen c' v).length = 384 + (65536 + g.length) := by rw [seen_len, hv, slice_len]
  have E := same_eq (seen c' v) (len' (seen c' v)) (384 + i * r) (384 + i * r + r) (by omega) (by omega) (by rw [m2, m3]; show _ ≤ (seen c' v).length; rw [sl]; omega) (fun y => by rw [y] at h; exact absurd h (by decide))
  have hs := P.same
  apply List.ext_getElem (by unfold Look.rowOf; rw [List.length_take, List.length_take, List.length_drop, List.length_drop, hs])
  intro j j1 _
  have j2 : j < L.row := by unfold Look.rowOf at j1; rw [List.length_take] at j1; omega
  have := E (384 + (i.toNat * L.row + j)) (by omega) (by omega)
  obtain ⟨v1, v2⟩ := view_rows P hg c' v hv (i.toNat * L.row + j) (by omega)
  rw [v1, v2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
  simp only [Look.rowOf, List.getElem_take, List.getElem_drop]; exact this
theorem nil_app' {A : Type} (l : List A) : [] ++ l = l := rfl
/-- three pieces, one behind the other; the second one covers the last byte of the first -/
theorem three (w : Mem) (h f g : List UInt8) (hh : h.length = 8) : slice (write (write (write w 0 h) 7 f) (7 + f.length) g) 0 (7 + f.length + g.length) = h.take 7 ++ f ++ g := by
  have e1 : slice (write (write (write w 0 h) 7 f) (7 + f.length) g) 0 7 = h.take 7 := by
    rw [slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inl (by omega))]; have := slice_part w 0 0 7 h (by omega); simpa using this
  have e2 : slice (write (write (write w 0 h) 7 f) (7 + f.length) g) 7 f.length = f := by rw [slice_other _ _ _ _ _ (.inl (by omega)), slice_write]
  rw [slice_append, slice_append, Nat.zero_add, Nat.zero_add, slice_write, e1, e2]
theorem Painting.stay {L g old d a w c w' c'} (K : L.Ok) (hg : g.length ≤ 60000) (P : Painting L g old d a w c) (F : Frame w c w' c') (ho : ∀ i, OLD ≤ i → i < NEW → w' i = w i) (h37 : c' 37 = c 37) : Painting L g old d a w' c' := by
  have s := P.same
  refine ⟨P.looks.stay K.small (F.cell 5 (by decide)) (F.cell 6 (by decide)) (F.cell 33 (by decide)) (F.cell 34 (by decide)) (F.cell 36 (by decide)) (fun i h1 h2 => F.mem i (by simp only [FONT] at h1; omega) (by simp only [FONT, CELLS] at *; omega) (.inl h2)), ?_, ?_, s, P.above, by rw [h37]; exact P.below, P.around⟩
  · rw [slice_congr (w := w) fun i h1 h2 => F.mem i (by simp only [NEW] at h1; omega) (by simp only [NEW, CELLS] at *; omega) (.inr h1)]; exact P.news
  · rw [slice_congr (w := w) fun i h1 h2 => ho i h1 (by simp only [OLD, NEW] at *; omega)]; exact P.olds
/-- **the picture, first half**: either all rows are done and a key is wanted, or the next lines are made -/
theorem show_ok {O L g n s c v out old d a} (R : Ours O) (K : L.Ok) (G : Grid L g) (hr : Goes O n out s c v) (h4 : c 4 = 7) (h00 : c 0 = 0) (P : Painting L g old d a s.mem c) (hd : s.drawn = d) (h38 : (c 38).toNat = a) (ha : a ≤ L.r.toNat) (hv : v = slice s.mem OLD (65536 + g.length)) :
    (∃ s' c' x, out = some (s', Drive.nxt x 8 0 0 []) ∧ s'.drawn = d ∧ Holds s'.mem c' ∧ Shows L g d s'.mem c' ∧ Frame s.mem c s'.mem c') ∨
    (∃ k < n, ∃ s1 c1 v1 a1 e, Goes O k out s1 c1 v1 ∧ c1 4 = (if L.red then 9 else 20) ∧ s1.drawn = d ∧ Painting L g old d a1 s1.mem c1 ∧ Frame s.mem c s1.mem c1 ∧ a ≤ a1 ∧ a1 < e ∧ e ≤ L.r.toNat ∧
      Ready s1.mem c1 (L.raw g (a1 * L.h.toNat) ((e - a1) * L.h.toNat)) (a1 * L.h.toNat) ((e - a1) * L.h.toNat) e ∧ (e - a1) * (L.line * L.h.toNat) ≤ 1048576) := by
  obtain ⟨H, hr⟩ := hr
  have g6 : g.length ≤ 60000 := by rw [G.long]; exact K.grid
  have u : ∀ b : UInt8, b.toUInt64.toNat = b.toNat := fun b => UInt8.toNat_toUInt64 b
  have cb := K.cols; have rb := L.r.toNat_lt; have wb := L.w.toNat_lt; have hb := L.h.toNat_lt; have w0 := K.w; have h0 := K.h
  rw [m_show _ _ h4] at hr; unfold Drive.show' at hr; dsimp only at hr
  rw [g_seen c v 5 (by decide), g_seen c v 6 (by decide), g_seen c v 33 (by decide), g_seen c v 34 (by decide), g_seen c v 38 (by decide), g_seen c v 0 (by decide), g_seen c v 36 (by decide)] at hr
  simp only [show UInt64.toNat 5 = 5 from rfl, show UInt64.toNat 6 = 6 from rfl, show UInt64.toNat 33 = 33 from rfl, show UInt64.toNat 34 = 34 from rfl, show UInt64.toNat 38 = 38 from rfl, show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 36 = 36 from rfl, P.looks.cols, P.looks.rows, P.looks.w1, P.looks.h1] at hr
  have nC : (L.c.toUInt64 + 2).toNat = L.cells := by rw [UInt64.toNat_add, u]; unfold Look.cells; simp; omega
  have Cb : L.cells ≤ 255 := by unfold Look.cells; omega
  have nz : (L.r.toUInt64 * (L.c.toUInt64 + 2) * 2).toNat = g.length := by
    have := Nat.mul_le_mul (show L.r.toNat ≤ 255 by omega) Cb
    rw [G.long, UInt64.toNat_mul, UInt64.toNat_mul, nC, u, show UInt64.toNat 2 = 2 from rfl, Look.row]; rw [Nat.mod_eq_of_lt (a := L.r.toNat * L.cells) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_assoc, Nat.mul_comm L.cells]
  have n2 : (2 * (L.c.toUInt64 + 2)).toNat = L.row := by rw [UInt64.toNat_mul, nC]; unfold Look.row; simp; omega
  have nw : ((L.c.toUInt64 + 2) * L.w.toUInt64 * 4).toNat = L.line := by
    have := Nat.mul_le_mul Cb (show L.w.toNat ≤ 255 by omega)
    rw [UInt64.toNat_mul, UInt64.toNat_mul, nC, u, show UInt64.toNat 4 = 4 from rfl]; unfold Look.line; omega
  have lp : 0 < L.line := by unfold Look.line Look.cells; exact Nat.mul_pos (Nat.mul_pos (by omega) w0) (by omega)
  have lb : L.line ≤ 65536 := Nat.le_trans K.wide K.wide'
  have nwh : ((L.c.toUInt64 + 2) * L.w.toUInt64 * 4 * L.h.toUInt64).toNat = L.line * L.h.toNat := by
    have := Nat.mul_le_mul lb (show L.h.toNat ≤ 255 by omega); rw [UInt64.toNat_mul, nw, u]; omega
  have wh1 : L.line * L.h.toNat ≤ 1048576 := by
    have f1 := K.font; have f2 := K.small
    have e1 : L.line * L.h.toNat = L.cells * (4 * (L.w.toNat * L.h.toNat)) := by unfold Look.line; rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm L.w.toNat 4]
    rw [Nat.mul_assoc] at f1; rw [e1]
    exact Nat.le_trans (Nat.mul_le_mul Cb (show 4 * (L.w.toNat * L.h.toNat) ≤ 2756 by omega)) (by decide)
  rw [if_neg (by rw [h00]; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, lt64, nwh, show UInt64.toNat 1048576 = 1048576 from rfl]; exact ⟨by decide, by omega⟩)] at hr
  have wh0 : 0 < L.line * L.h.toNat := Nat.mul_pos lp h0
  obtain ⟨b, hb1, b2, b3, b4⟩ := row_eq (seen c v) 256 (c 38) L.r.toUInt64 (2 * (L.c.toUInt64 + 2)) 0 (by rw [u]; omega) (by rw [u]; omega) (by rw [u]; omega)
  rw [hb1] at hr; rw [u] at b3
  -- above row `b` the screen shows the new cells
  have up : ∀ Y X, Y / L.h.toNat < b.toNat → Y < L.r.toNat * L.h.toNat → X < L.line → lit d Y X = some ((L.dots g Y).getD X 0) := by
    intro Y X y1 y2 y3
    by_cases z : Y / L.h.toNat < a
    · exact P.above Y X z y2 y3
    · have i1 : (UInt64.ofNat (Y / L.h.toNat)).toNat = Y / L.h.toNat := by simp; omega
      obtain ⟨p1, p2⟩ := passed P g6 G.long cb (c' := c) hv (UInt64.ofNat (Y / L.h.toNat)) _ (by rw [i1]; omega) n2 (b4 _ (by rw [i1]; omega) (by rw [i1]; omega))
      rw [i1] at p2; rw [P.below (by rw [g_seen c v 37 (by decide)] at p1; exact p1) Y X (by omega) y2 y3, dots_row L w0 h0 old g Y p2]
  split at hr
  · -- all rows are done
    rename_i q; have q : b = L.r.toUInt64 := by simpa using q
    left
    rw [key_app, nEW_eq, oLD_eq, cp_0, ce_b, Drive.key, nxt_app, rcd_eq, nil_app] at hr
    have aN : low 0x1360000 = NEW := rfl
    have aO : low 0x1350000 = OLD := rfl
    have az : low (L.r.toUInt64 * (L.c.toUInt64 + 2) * 2) = g.length := by rw [low_of _ (by omega), nz]
    obtain ⟨h1, k, hk, hr⟩ := run_more (d := s.drawn) R.short (.cp 0x1360000 0x1350000 (L.r.toUInt64 * (L.c.toUInt64 + 2) * 2)) [.ce 37 1] H
      ⟨⟨.inl (by rw [aO]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [aN, aO, az]; simp only [NEW, OLD, size]; omega⟩, ⟨by show UInt64.toNat 37 < 48; decide, trivial⟩, trivial⟩ hr
    have e : effect O (s.mem, c) [.cp 0x1360000 0x1350000 (L.r.toUInt64 * (L.c.toUInt64 + 2) * 2), .ce 37 1] = (write (write s.mem OLD g) (CELLS + 296) (word 1), set c 37 1) := by
      rw [act2, Act.on, Act.on, aN, aO, az, P.news]; rfl
    rw [e] at h1 hr; dsimp only at h1 hr
    have o := run_key hr
    have F : Frame s.mem c (write (write s.mem OLD g) (CELLS + 296) (word 1)) (set c 37 1) := ⟨fun i _ i2 i3 => by
      rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by simp only [OLD, NEW] at *; omega)], fun i hi => set_other _ _ _ _ fun z => hi (by rw [z]; decide)⟩
    refine ⟨_, _, _, o, hd, h1, ⟨P.looks.stay K.small rfl rfl rfl rfl rfl (fun i i1 i2 => F.mem i (by simp only [FONT] at i1; omega) (by simp only [FONT, CELLS] at *; omega) (.inl i2)), ?_, by rw [set_same]; decide, fun Y X y1 x1 => ?_⟩, F⟩
    · rw [slice_other _ _ _ _ _ (.inr (by rw [word_len]; decide)), slice_write]
    · by_cases z : Y < L.r.toNat * L.h.toNat ∧ X < L.line
      · rw [full_in L g z]; exact up Y X (by rw [q, u]; exact (Nat.div_lt_iff_lt_mul h0).2 z.1) z.1 z.2
      · rw [full_out L g z]; exact P.around Y X y1 x1 z
  · -- the next lines
    rename_i q; have q : b.toNat ≠ L.r.toNat := fun z => q (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 (by rw [z, u]))
    right
    generalize hlim : Drive.least (seen c v) L.r.toUInt64 (b + 1048576 / ((L.c.toUInt64 + 2) * L.w.toUInt64 * 4 * L.h.toUInt64)) = lim at hr
    have nd : (1048576 / ((L.c.toUInt64 + 2) * L.w.toUInt64 * 4 * L.h.toUInt64)).toNat = 1048576 / (L.line * L.h.toNat) := by rw [UInt64.toNat_div, nwh]; rfl
    have d1 : 1 ≤ 1048576 / (L.line * L.h.toNat) := (Nat.le_div_iff_mul_le wh0).2 (by omega)
    have d2 : 1048576 / (L.line * L.h.toNat) ≤ 1048576 := Nat.div_le_self _ _
    have nl : lim.toNat ≤ L.r.toNat ∧ lim.toNat ≤ b.toNat + 1048576 / (L.line * L.h.toNat) ∧ b.toNat + 1 ≤ lim.toNat := by
      have s1 : (b + 1048576 / ((L.c.toUInt64 + 2) * L.w.toUInt64 * 4 * L.h.toUInt64)).toNat = b.toNat + 1048576 / (L.line * L.h.toNat) := by rw [UInt64.toNat_add, nd]; omega
      rw [← hlim, Drive.least]; split <;> rename_i z <;> rw [lt64, u, s1] at z
      · rw [u]; omega
      · rw [s1]; omega
    have nb1 : (b + 1).toNat = b.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    obtain ⟨e, he1, e2, e3, -⟩ := row_eq (seen c v) 256 (b + 1) lim (2 * (L.c.toUInt64 + 2)) 1 (by omega) (by omega) (by omega)
    rw [he1] at hr; rw [nb1] at e2
    have m1 : (e.toNat - b.toNat) * (L.line * L.h.toNat) ≤ 1048576 := Nat.le_trans (Nat.mul_le_mul_right _ (show e.toNat - b.toNat ≤ 1048576 / (L.line * L.h.toNat) by omega)) (Nat.div_mul_le_self _ _)
    have m2 : (e.toNat - b.toNat) * L.h.toNat ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
    have m3 : b.toNat * L.h.toNat ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
    have ny : (b * L.h.toUInt64).toNat = b.toNat * L.h.toNat := by rw [UInt64.toNat_mul, u]; omega
    have nn : ((e - b) * L.h.toUInt64).toNat = (e.toNat - b.toNat) * L.h.toNat := by rw [UInt64.toNat_mul, u, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
    have nf : (95 * L.w.toUInt64 * L.h.toUInt64).toNat = L.font.length := by
      have := K.small; have f1 := K.font; rw [UInt64.toNat_mul, UInt64.toNat_mul, u, u, show UInt64.toNat 95 = 95 from rfl, Nat.mod_eq_of_lt (a := 95 * L.w.toNat) (by omega)]; omega
    have fs := K.small
    generalize hy : b * L.h.toUInt64 = y at *; generalize hm : (e - b) * L.h.toUInt64 = m at *; generalize hf : 95 * L.w.toUInt64 * L.h.toUInt64 = f at *
    generalize hz : L.r.toUInt64 * (L.c.toUInt64 + 2) * 2 = z at *
    have hd1 := head_word L.cells L.w.toNat L.h.toNat (y.toNat / 256) (y.toNat % 256) (m.toNat / 256) (m.toNat % 256) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (L.c.toUInt64 + 2 + L.w.toUInt64 * 256 + L.h.toUInt64 * 65536 + y / 256 * 16777216 + y % 256 * 4294967296 + m / 256 * 1099511627776 + m % 256 * 281474976710656)
      (by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, u] at nC ⊢; unfold Look.cells at *; omega)
    generalize L.c.toUInt64 + 2 + L.w.toUInt64 * 256 + L.h.toUInt64 * 65536 + y / 256 * 16777216 + y % 256 * 4294967296 + m / 256 * 1099511627776 + m % 256 * 281474976710656 = hd8 at *
    rw [nxt_app, nEW_eq, fNT_eq, pk_0, cp_b, cp_b, run_b, ce_b, ce_b, ce_b] at hr
    simp only [List.cons_append, nil_app'] at hr
    have l0 : low 0 = 0 := rfl
    have l7 : low 7 = 7 := rfl
    have l9 : low 9 = 9 := rfl
    have lF : low (0x1340000 + 2) = FONT + 2 := rfl
    have lN : low 0x1360000 = NEW := rfl
    have lf : low f = L.font.length := by rw [low_of _ (by omega), nf]
    have lz : low z = g.length := by rw [low_of _ (by omega), nz]
    have n7 : (7 + f).toNat = 7 + L.font.length := by rw [UInt64.toNat_add, nf]; simp; omega
    have l7f : low (7 + f) = 7 + L.font.length := by rw [low_of _ (by omega), n7]
    have l7z : low (7 + f + z) = 7 + L.font.length + g.length := by rw [low_of _ (by rw [UInt64.toNat_add]; omega), UInt64.toNat_add, n7, nz]; omega
    have wl := word_len hd8
    have sf : slice (write s.mem 0 (word hd8)) (FONT + 2) L.font.length = L.font := by rw [slice_other _ _ _ _ _ (.inr (by rw [wl]; decide)), P.looks.font]
    have sg : slice (write (write s.mem 0 (word hd8)) 7 L.font) NEW g.length = g := by rw [slice_other _ _ _ _ _ (.inr (by simp only [NEW]; omega)), slice_other _ _ _ _ _ (.inr (by rw [wl]; decide)), P.news]
    have ha7 : (word hd8).take 7 ++ L.font ++ g = Pixels.ask (L.c + 2) L.w L.h y.toNat m.toNat L.font g := by
      have t0 : ∀ a : UInt8, a.toNat.toUInt8 = a := fun a => by simp
      have t1 : ∀ k : Nat, (k % 256).toUInt8 = k.toUInt8 := fun k => UInt8.toNat_inj.1 (by simp [Nat.toUInt8])
      have t2 : L.cells.toUInt8 = L.c + 2 := UInt8.toNat_inj.1 (by unfold Look.cells; simp [Nat.toUInt8])
      rw [hd1, Pixels.ask, t0, t0, t1, t1, t2]; rfl
    have hy2 : y.toNat + m.toNat ≤ L.r.toNat * L.h.toNat := by
      rw [ny, nn, ← Nat.add_mul, show b.toNat + (e.toNat - b.toNat) = e.toNat by omega]; exact Nat.mul_le_mul_right _ (by omega)
    generalize hw3 : write (write (write s.mem 0 (word hd8)) 7 L.font) (7 + L.font.length) g = w3
    have k3 : ∀ i, 2097152 ≤ i → w3 i = s.mem i := fun i hi => by rw [← hw3, write_off _ _ _ _ (by omega), write_off _ _ _ _ (by omega), write_off _ _ _ _ (by rw [wl]; omega)]
    have q3 : slice w3 0 (7 + L.font.length + g.length) = Pixels.ask (L.c + 2) L.w L.h y.toNat m.toNat L.font g := by rw [← hw3, three _ _ _ _ wl, ha7]
    have ef : effect O (s.mem, c) [.pk 0 hd8, .cp (0x1340000 + 2) 7 f, .cp 0x1360000 (7 + f) z, .prog 9 (7 + f + z), .ce 38 e, .ce 30 y, .ce 40 m] =
        (write (write (write (after w3 (O.program 9 (Pixels.ask (L.c + 2) L.w L.h y.toNat m.toNat L.font g))) (CELLS + 304) (word e)) (CELLS + 240) (word y)) (CELLS + 320) (word m),
         set (set (set (ran c (O.program 9 (Pixels.ask (L.c + 2) L.w L.h y.toNat m.toNat L.font g))) 38 e) 30 y) 40 m) := by
      simp only [effect, Act.on, l0, l7, l9, lF, lN, lf, lz, l7f, l7z, sf, sg, hw3, q3]; rfl
    have fine : allFine O (s.mem, c) [.pk 0 hd8, .cp (0x1340000 + 2) 7 f, .cp 0x1360000 (7 + f) z, .prog 9 (7 + f + z), .ce 38 e, .ce 30 y, .ce 40 m] :=
      ⟨⟨.inr (by rw [l0]; decide), by show low 0 + 8 ≤ _; decide⟩, ⟨.inr (by rw [l7, lf]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lF, l7, lf]; simp only [FONT, size]; omega⟩,
        ⟨.inr (by rw [l7f, lz]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lN, l7f, lz]; simp only [NEW, size]; omega⟩, ⟨by show low 9 ≠ 15 ∧ low 9 < MANY; rw [l9]; decide, by show low _ ≤ _; rw [l7z]; omega⟩,
        ⟨by show UInt64.toNat 38 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 30 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 40 < 48; decide, trivial⟩, trivial⟩
    obtain ⟨k, hk, s1, g1, g3, g4⟩ := run_part (d := s.drawn) R _ H fine (seen c v) _ 0 0 (by decide) (by decide) (.inl rfl) (.inl rfl) hr
    rw [ef] at g1 g3; dsimp only at g1 g3
    have hr3 : Holds w3 c := fun j hj => by rw [slice_congr (w := s.mem) fun i i1 _ => k3 i (by simp only [CELLS] at i1; omega)]; exact H j hj
    have never := R.pixels' (Pixels.ask (L.c + 2) L.w L.h y.toNat m.toNat L.font g) (by rw [← q3, slice_len]; omega) (by
      rw [raw_eq L K G _ _ hy2, raw_len, nn, Nat.mul_assoc, Nat.mul_comm L.h.toNat]; omega)
    have pr := R.pixels (Pixels.ask (L.c + 2) L.w L.h y.toNat m.toNat L.font g)
    have sh := R.short 9 (Pixels.ask (L.c + 2) L.w L.h y.toNat m.toNat L.font g)
    obtain ⟨-, a2, a3⟩ := after_holds hr3 (O.program 9 (Pixels.ask (L.c + 2) L.w L.h y.toNat m.toNat L.font g)) sh
    generalize O.program 9 (Pixels.ask (L.c + 2) L.w L.h y.toNat m.toNat L.font g) = res at *
    have red : (((if L.red then (1 : UInt64) else 0) == 0) = true) = (L.red = false) := by cases L.red <;> simp
    rw [P.looks.red] at g1; simp only [red] at g1
    have h0' : ∀ j, j ∉ [0, 1, 4, 30, 37, 38, 40] → set (set (set (set (ran c res) 38 e) 30 y) 40 m) 4 (if L.red = false then 20 else 9) j = c j := fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      rw [set_other _ _ _ _ hj.2.2.1, set_other _ _ _ _ hj.2.2.2.2.2.2, set_other _ _ _ _ hj.2.2.2.1, set_other _ _ _ _ hj.2.2.2.2.2.1]
      cases res <;> (rw [ran, set_other _ _ _ _ hj.2.1, set_other _ _ _ _ hj.1])
    cases res with
    | none => exact absurd rfl never
    | some l =>
      have hl := pr l rfl; have hl2 := sh l rfl; have hl3 := a3 l rfl
      rw [raw_eq L K G _ _ hy2] at hl
      have M : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i := fun i i1 i2 => by
        have q1 := congrArg (fun l => l.getD 0 0) (g3 i 1 (by omega) (by omega)); have q2 := congrArg (fun l => l.getD 0 0) (a2 i 1 (by omega) (by omega))
        simp only [slice, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.add_zero] at q1 q2
        rw [q1, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), q2, k3 i (by omega)]
      have F : Frame s.mem c s1.mem (set (set (set (set (ran c (some l)) 38 e) 30 y) 40 m) 4 (if L.red = false then 20 else 9)) := ⟨fun i i1 i2 _ => M i i1 i2, h0'⟩
      have P1 : Painting L g old d b.toNat s.mem c := { P with
        above := up, below := fun p Y X y1 y2 y3 => P.below p Y X (by omega) y2 y3 }
      refine ⟨k, hk, s1, _, _, b.toNat, e.toNat, g1, by rw [set_same]; cases L.red <;> rfl, by rw [g4]; exact hd, P1.stay K g6 F (fun i i1 i2 => M i (by simp only [OLD] at i1; omega) (.inr (by simp only [OLD, CELLS] at *; omega))) ?_, F, by omega, by omega, by omega, ?_, m1⟩
      · rw [set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), ran, set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide)]
      · rw [← ny, ← nn, ← hl]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), ran, set_other _ _ _ _ (by decide), set_same]
        · rw [set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), ran, set_same]; simp; omega
        · rw [g3 _ _ (by decide) (.inl (by simp only [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), hl3]
        · rw [set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_same]
        · rw [set_other _ _ _ _ (by decide), set_same]
        · rw [set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_same]
/-- red first: the lines are turned around -/
theorem around_ok {O n s c v out l y m e} (R : Ours O) (hr : Goes O n out s c v) (h4 : c 4 = 9) (A : Ready s.mem c l y m e) (h : l.length % 4 = 0) (hl : l.length ≤ 1048576) :
    ∃ k < n, ∃ s1 c1 v1, Goes O k out s1 c1 v1 ∧ c1 4 = 20 ∧ s1.drawn = s.drawn ∧ Frame s.mem c s1.mem c1 ∧ (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i) ∧ c1 37 = c 37 ∧ Ready s1.mem c1 (Swap.turn l) y m e := by
  obtain ⟨H, hr⟩ := hr
  rw [m_around _ _ h4, Drive.around, g_seen _ _ 0 (by decide), g_seen _ _ 1 (by decide)] at hr
  simp only [show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl, A.good] at hr
  rw [if_neg (by decide), nxt_app, oUT_eq, cp_0, run_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  have l0 : low 0 = 0 := rfl
  have l16 : low 16 = 16 := rfl
  have lO : low 0x200000 = OUT := rfl
  have l1 : low (c 1) = l.length := by rw [low_of _ (by rw [A.long]; omega), A.long]
  have ef : effect O (s.mem, c) [.cp 0x200000 0 (c 1), .prog 16 (c 1)] = (after (write s.mem 0 l) (O.program 16 l), ran c (O.program 16 l)) := by
    rw [act2, Act.on, Act.on, l0, lO, l1, l16, A.out]; dsimp only; rw [show slice (write s.mem 0 l) 0 l.length = l from slice_write ..]
  obtain ⟨k, hk, s1, g1, g3, g4⟩ := run_part (d := s.drawn) R [.cp 0x200000 0 (c 1), .prog 16 (c 1)] H
    ⟨⟨.inr (by rw [l0, l1]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lO, l0, l1]; simp only [OUT, size]; omega⟩, ⟨by show low 16 ≠ 15 ∧ low 16 < MANY; rw [l16]; decide, by show low _ ≤ _; rw [l1]; exact hl⟩, trivial⟩ (seen c v) _ 0 0 (by decide) (by decide) (.inl rfl) (.inl rfl) hr
  rw [ef] at g1 g3; dsimp only at g1 g3
  have sh := R.short 16 l
  have never := R.swap' l hl
  have pr := R.swap l
  obtain ⟨-, a2, a3⟩ := after_holds (H.other 0 l (.inr (by simp only [CELLS]; omega))) (O.program 16 l) sh
  generalize O.program 16 l = res at *
  cases res with
  | none => exact absurd rfl never
  | some l' =>
    have hl1 := pr l' rfl; have hl2 := sh l' rfl; have hl3 := a3 l' rfl
    rw [Swap.swap_eq l (by omega) h] at hl1
    have M : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i := fun i i1 i2 => by
      have q1 := congrArg (fun l => l.getD 0 0) (g3 i 1 (by omega) (by omega)); have q2 := congrArg (fun l => l.getD 0 0) (a2 i 1 (by omega) (by omega))
      simp only [slice, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.add_zero] at q1 q2
      rw [q1, q2, write_off _ _ _ _ (by omega)]
    refine ⟨k, hk, s1, _, _, g1, set_same .., g4, ⟨fun i i1 i2 _ => M i i1 i2, fun j hj => ?_⟩, M, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      rw [set_other _ _ _ _ hj.2.2.1, ran, set_other _ _ _ _ hj.2.1, set_other _ _ _ _ hj.1]
    · rw [set_other _ _ _ _ (by decide), ran, set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide)]
    · rw [← hl1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [set_other _ _ _ _ (by decide), ran, set_other _ _ _ _ (by decide), set_same]
      · rw [set_other _ _ _ _ (by decide), ran, set_same]; simp; omega
      · rw [g3 _ _ (by decide) (.inl (by simp only [OUT, CELLS]; omega)), hl3]
      all_goals rw [set_other _ _ _ _ (by decide), ran, set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide)]
      · exact A.first
      · exact A.many
      · exact A.next
/-- the screen of the machine is at least as large as the one that `drive` divided -/
def On (O : Outside) (L : Look) : Prop := L.wide ≤ O.wide ∧ L.high ≤ O.high
theorem draw_0 (x : List UInt8) (z a y n : UInt64) : Drive.rcd x (6 + 256 * z) a y n [] = bytes [.draw z a y n] := draw_b x z a y n []
/-- **the picture, second half**: the lines go to the screen -/
theorem paint_ok {O L g n s c v out old a e} (R : Ours O) (K : L.Ok) (G : Grid L g) (hr : Goes O n out s c v) (h4 : c 4 = 20) (P : Painting L g old s.drawn a s.mem c) (E : On O L) (hae : a < e) (he : e ≤ L.r.toNat) (big : (e - a) * (L.line * L.h.toNat) ≤ 1048576)
    (A : Ready s.mem c (L.piece g (a * L.h.toNat) ((e - a) * L.h.toNat)) (a * L.h.toNat) ((e - a) * L.h.toNat) e) :
    ∃ k < n, ∃ s1 c1 v1, Goes O k out s1 c1 v1 ∧ c1 4 = 7 ∧ s1.drawn = (L.line, a * L.h.toNat, L.piece g (a * L.h.toNat) ((e - a) * L.h.toNat)) :: s.drawn ∧ Painting L g old s1.drawn e s1.mem c1 ∧ Frame s.mem c s1.mem c1 ∧ (c1 38).toNat = e ∧ v1 = slice s1.mem OLD (65536 + g.length) ∧ c1 0 = 0 := by
  obtain ⟨H, hr⟩ := hr
  have u : ∀ b : UInt8, b.toUInt64.toNat = b.toNat := fun b => UInt8.toNat_toUInt64 b
  have cb := K.cols; have rb := L.r.toNat_lt; have wb := L.w.toNat_lt; have hb := L.h.toNat_lt; have h0 := K.h
  have g6 : g.length ≤ 60000 := by rw [G.long]; exact K.grid
  rw [m_paint _ _ h4, Drive.paint] at hr
  rw [g_seen _ _ 0 (by decide), g_seen _ _ 5 (by decide), g_seen _ _ 6 (by decide), g_seen _ _ 33 (by decide), g_seen _ _ 30 (by decide), g_seen _ _ 40 (by decide)] at hr
  simp only [show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 5 = 5 from rfl, show UInt64.toNat 6 = 6 from rfl, show UInt64.toNat 33 = 33 from rfl, show UInt64.toNat 30 = 30 from rfl, show UInt64.toNat 40 = 40 from rfl, P.looks.cols, P.looks.rows, P.looks.w1, A.good] at hr
  have nC : (L.c.toUInt64 + 2).toNat = L.cells := by rw [UInt64.toNat_add, u]; unfold Look.cells; simp; omega
  have Cb : L.cells ≤ 255 := by unfold Look.cells; omega
  have nz : (L.r.toUInt64 * (L.c.toUInt64 + 2) * 2).toNat = g.length := by
    have := Nat.mul_le_mul (show L.r.toNat ≤ 255 by omega) Cb
    rw [G.long, UInt64.toNat_mul, UInt64.toNat_mul, nC, u, show UInt64.toNat 2 = 2 from rfl, Look.row]; rw [Nat.mod_eq_of_lt (a := L.r.toNat * L.cells) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_assoc, Nat.mul_comm L.cells]
  have nw : ((L.c.toUInt64 + 2) * L.w.toUInt64 * 4).toNat = L.line := by
    have := Nat.mul_le_mul Cb (show L.w.toNat ≤ 255 by omega)
    rw [UInt64.toNat_mul, UInt64.toNat_mul, nC, u, show UInt64.toNat 4 = 4 from rfl]; unfold Look.line; omega
  have lp : 0 < L.line := by unfold Look.line Look.cells; exact Nat.mul_pos (Nat.mul_pos (by omega) K.w) (by omega)
  have lb : L.line ≤ 65536 := Nat.le_trans K.wide K.wide'
  have sum : a * L.h.toNat + (e - a) * L.h.toNat = e * L.h.toNat := by rw [← Nat.add_mul, show a + (e - a) = e by omega]
  have eb : e * L.h.toNat ≤ L.r.toNat * L.h.toNat := Nat.mul_le_mul_right _ he
  have eb2 : L.r.toNat * L.h.toNat ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have vl : (65536 + L.r.toUInt64 * (L.c.toUInt64 + 2) * 2).toNat = 65536 + g.length := by rw [UInt64.toNat_add, nz, show UInt64.toNat 65536 = 65536 from rfl]; omega
  rw [if_neg (by decide), nxt_app, oUT_eq, oLD_eq, draw_0] at hr
  generalize hW : (L.c.toUInt64 + 2) * L.w.toUInt64 * 4 = W at *; generalize 65536 + L.r.toUInt64 * (L.c.toUInt64 + 2) * 2 = V at *
  have oN : UInt64.toNat 0x1350000 = OLD := rfl
  obtain ⟨k, hk, s1, g1, g3, g4⟩ := run_part (d := s.drawn) R [.draw W 0x200000 (c 30) (c 40)] H ⟨⟨by show W.toNat < _ ∧ W.toNat ≤ _ ∧ low _ + low _ ≤ _; rw [low_of (c 30) (by rw [A.first]; omega), low_of (c 40) (by rw [A.many]; omega), A.first, A.many, nw]; have := E.1; have := E.2; have := K.wide; have := K.high; omega, by
    show low _ + low _ * W.toNat ≤ _; rw [show low 0x200000 = OUT from rfl, low_of (c 40) (by rw [A.many]; omega), A.many, nw, Nat.mul_assoc, Nat.mul_comm L.h.toNat]; simp only [OUT, size]; omega⟩, trivial⟩ (seen c v) 7 0x1350000 V (by rw [show UInt64.toNat 0x1350000 = OLD from rfl, vl]; simp only [OLD, size]; omega) (by omega) (.inr (by decide)) (.inr (.inr (by decide))) hr
  have lO : low 0x200000 = OUT := rfl
  have l30 : low (c 30) = a * L.h.toNat := by rw [low_of _ (by rw [A.first]; omega), A.first]
  have l40 : low (c 40) = (e - a) * L.h.toNat := by rw [low_of _ (by rw [A.many]; omega), A.many]
  have dr : s1.drawn = (L.line, a * L.h.toNat, L.piece g (a * L.h.toNat) ((e - a) * L.h.toNat)) :: s.drawn := by
    rw [g4]; simp only [drew, Act.drawn, lO, l30, l40, nw]
    have := A.out; rw [piece_len] at this; rw [this]; rfl
  have g3 : Keep s.mem s1.mem := g3
  have M : ∀ i, 2097152 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i := fun i i1 i2 => by
    have q1 := congrArg (fun l => l.getD 0 0) (g3 i 1 (by omega) (by omega)); simpa [slice] using q1
  have F : Frame s.mem c s1.mem (set c 4 7) := ⟨fun i i1 i2 _ => M i (by omega) i2, fun j hj => set_other _ _ _ _ fun z => hj (by rw [z]; decide)⟩
  have P1 := P.stay K g6 F (fun i i1 i2 => M i (by simp only [OLD] at i1; omega) (.inr (by simp only [OLD, CELLS] at *; omega))) (set_other _ _ _ _ (by decide))
  refine ⟨k, hk, s1, _, _, g1, set_same .., dr, { P1 with above := ?_, below := ?_, around := ?_ }, F, by rw [set_other _ _ _ _ (by decide)]; exact A.next, ?_, by rw [set_other _ _ _ _ (by decide)]; exact A.good⟩
  · intro Y X y1 y2 y3; rw [dr, lit_piece L lp]; split
    · rfl
    · rename_i q; have : Y < e * L.h.toNat := (Nat.div_lt_iff_lt_mul h0).1 y1
      exact P.above Y X ((Nat.div_lt_iff_lt_mul h0).2 (Nat.lt_of_not_le fun z => q ⟨z, by omega, y3⟩)) y2 y3
  · intro p Y X y1 y2 y3; rw [dr, lit_piece L lp, if_neg]
    · exact P1.below p Y X (by omega) y2 y3
    · intro q; have := (Nat.div_lt_iff_lt_mul h0).2 (show Y < e * L.h.toNat by omega); omega
  · intro Y X y1 x1 q; rw [dr, lit_piece L lp, if_neg]
    · exact P.around Y X y1 x1 q
    · intro z; exact q ⟨by omega, z.2.2⟩
  · rw [oN, vl]; exact (g3 _ _ (by decide) (.inr (by decide))).symm
theorem painted {O L g} (E : On O L) (R : Ours O) (K : L.Ok) (G : Grid L g) (m : Nat) : ∀ {n s c v out old a}, L.r.toNat - a = m → Goes O n out s c v → c 4 = 7 → c 0 = 0 → Painting L g old s.drawn a s.mem c → (c 38).toNat = a → a ≤ L.r.toNat → v = slice s.mem OLD (65536 + g.length) →
    ∃ s' c' x, out = some (s', Drive.nxt x 8 0 0 []) ∧ Holds s'.mem c' ∧ Shows L g s'.drawn s'.mem c' ∧ Frame s.mem c s'.mem c' := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro n s c v out old a hm hr h4 h00 P h38 ha hv
    have lp : 0 < L.line := by unfold Look.line Look.cells; exact Nat.mul_pos (Nat.mul_pos (by omega) K.w) (by omega)
    rcases show_ok R K G hr h4 h00 P rfl h38 ha hv with ⟨s', c', x, h1, h2, h3, h4, h5⟩ | ⟨k, hk, s1, c1, v1, a1, e, r1, p4, d1, P1, F1, aa, ae, eR, A1, big⟩
    · exact ⟨s', c', x, h1, h3, by rw [h2]; exact h4, h5⟩
    have last : ∀ {k' s2 c2 v2}, k' ≤ k → Goes O k' out s2 c2 v2 → c2 4 = 20 → Painting L g old s2.drawn a1 s2.mem c2 → Frame s.mem c s2.mem c2 → Ready s2.mem c2 (L.piece g (a1 * L.h.toNat) ((e - a1) * L.h.toNat)) (a1 * L.h.toNat) ((e - a1) * L.h.toNat) e →
        ∃ s' c' x, out = some (s', Drive.nxt x 8 0 0 []) ∧ Holds s'.mem c' ∧ Shows L g s'.drawn s'.mem c' ∧ Frame s.mem c s'.mem c' := by
      intro k' s2 c2 v2 hk' r2 p2 P2 F2 A2
      obtain ⟨k3, hk3, s3, c3, v3, r3, p3, -, P3, F3, h3, hv3, z3⟩ := paint_ok R K G r2 p2 P2 E ae eR big A2
      obtain ⟨s', c', x, q1, q2, q3, q4⟩ := ih (L.r.toNat - e) (by omega) rfl r3 p3 z3 P3 h3 eR hv3
      exact ⟨s', c', x, q1, q2, q3, (F2.trans F3).trans q4⟩
    have pe := raw_piece L g (a1 * L.h.toNat) ((e - a1) * L.h.toNat)
    cases hred : L.red
    · rw [hred] at pe p4; simp only [Bool.false_eq_true, if_false] at pe p4
      rw [← d1] at P1; rw [← pe] at A1; exact last (Int.le_refl _) r1 p4 P1 F1 A1
    · rw [hred] at pe p4; simp only [if_true] at pe p4
      have rl := raw_len L g (a1 * L.h.toNat) ((e - a1) * L.h.toNat)
      have r4 : (L.raw g (a1 * L.h.toNat) ((e - a1) * L.h.toNat)).length % 4 = 0 := by rw [rl]; unfold Look.line; rw [← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
      have rb : (L.raw g (a1 * L.h.toNat) ((e - a1) * L.h.toNat)).length ≤ 1048576 := by rw [rl, Nat.mul_assoc, Nat.mul_comm L.h.toNat]; exact big
      obtain ⟨k2, hk2, s2, c2, v2, r2, p2, d2, F2, M2, h37, A2⟩ := around_ok R r1 p4 A1 r4 rb
      rw [← pe] at A2
      exact last (Int.le_of_lt hk2) r2 p2 (by rw [d2, d1]; exact P1.stay K (by rw [G.long]; exact K.grid) F2 (fun i i1 i2 => M2 i (by simp only [OLD] at i1; omega) (.inr (by simp only [OLD, CELLS] at *; omega))) h37) (F1.trans F2) A2
/-- what `drive` remembers of the screen while it does other things: the old rows, if there are some, are on it, and around them it is black -/
structure Kept' (L : Look) (d : List (Nat × Nat × List UInt8)) (w : Mem) (c : Cells) : Prop where
  looks : Looks L w c
  below : c 37 ≠ 0 → ∀ Y X, Y < L.r.toNat * L.h.toNat → X < L.line → lit d Y X = some ((L.dots (slice w OLD (L.r.toNat * L.row)) Y).getD X 0)
  around : ∀ Y X, Y < L.high → X < L.wide → ¬(Y < L.r.toNat * L.h.toNat ∧ X < L.line) → lit d Y X = some 0
theorem Shows.kept {L g d w c} (K : L.Ok) (G : Grid L g) (S : Shows L g d w c) : Kept' L d w c :=
  ⟨S.looks, fun _ Y X y1 x1 => by rw [← G.long, S.olds, S.right Y X (by have := K.high; omega) (by have := K.wide; omega), full_in L g ⟨y1, x1⟩], fun Y X y1 x1 h => by rw [S.right Y X y1 x1, full_out L g h]⟩
/-- all that the picture's rounds leave alone, seen from outside -/
def Aside (w : Mem) (c : Cells) (w' : Mem) (c' : Cells) : Prop := (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < OLD ∨ ST ≤ i → w' i = w i) ∧ ∀ i, i ∉ [0, 1, 4, 30, 37, 38, 40] → c' i = c i
open Step (kind payload state) in
/-- **the picture**: when `step` wants to show the cells `g`, then after fewer rounds `drive` wants a key, and every byte of the screen is as it should be -/
theorem shown_ok {O L D} (E : On O L) {Q : Mem → Cells → Prop} {n s c v o out} (W : Step.Takes D o) (R : Ours O) (K : L.Ok) (hP : Calm fun w c => Kept' L s.drawn w c ∧ Q w c) (hQ : ∀ w c w' c', Aside w c w' c' → Q w c → Q w' c')
    (A : Answered (fun w c => Kept' L s.drawn w c ∧ Q w c) s c v o) (hr : Goes O n out s c v) (hk : kind o = 0) (G : Grid L (payload o)) :
    ∃ s' c' x, out = some (s', Drive.nxt x 8 0 0 []) ∧ Holds s'.mem c' ∧ Shows L (payload o) s'.drawn s'.mem c' ∧ Holding (fun w c => Kept' L s'.drawn w c ∧ Q w c) (state o) s'.mem c' := by
  obtain ⟨k, hn, s1, c1, N, S, T, h7, d1, K1, hx⟩ := taken R hP W (fun _ => by
    have lk := A.rest.1.looks; have cb := K.cols; have rb := L.r.toNat_lt
    rw [G.long, lk.cols, lk.rows, UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_add, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, show UInt64.toNat 2 = 2 from rfl, Nat.mod_eq_of_lt (a := L.c.toNat + 2) (by omega)]
    have := Nat.mul_le_mul (show L.r.toNat ≤ 255 by omega) (show L.c.toNat + 2 ≤ 255 by omega)
    unfold Look.row Look.cells; rw [Nat.mod_eq_of_lt (a := L.r.toNat * (L.c.toNat + 2)) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_assoc, Nat.mul_comm 2]) A hr
  rcases hx with ⟨-, -, hr⟩ | ⟨z, _⟩ | ⟨z, _⟩ | ⟨z, _⟩
  rotate_left
  · rw [hk] at z; exact absurd z (by decide)
  · rw [hk] at z; exact absurd z (by decide)
  · rw [hk] at z; exact absurd z (by decide)
  obtain ⟨old, q⟩ := T.holding.rest
  have g6 : (payload o).length ≤ 60000 := by rw [G.long]; exact K.grid
  have hN := T.long
  unfold Drive.draw at hr
  rw [nxt_app, oLD_eq, cp_0, ce_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  have lN : low 0x1360000 = NEW := rfl
  have lO : low (0x200000 + 5) = OUT + 5 := rfl
  have lz : low N = (payload o).length := by rw [low_of _ (by omega), hN]
  have sp : slice s1.mem (OUT + 5) (payload o).length = payload o := by have := T.payload 0 (payload o).length (by omega); simpa using this
  have ef : effect O (s1.mem, c1) [.cp (0x200000 + 5) 0x1360000 N, .ce 38 0] = (write (write s1.mem NEW (payload o)) (CELLS + 304) (word 0), set c1 38 0) := by
    rw [act2, Act.on, Act.on, lO, lN, lz, sp]; rfl
  have vl : (65536 + N).toNat = 65536 + (payload o).length := by rw [UInt64.toNat_add, show UInt64.toNat 65536 = 65536 from rfl]; omega
  have oN : UInt64.toNat 0x1350000 = OLD := rfl
  obtain ⟨k2, hk2, s2, g1, g3, g4⟩ := run_part (d := s1.drawn) R [.cp (0x200000 + 5) 0x1360000 N, .ce 38 0] T.holds
    ⟨⟨.inl (by rw [lN]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lO, lN, lz]; simp only [OUT, NEW, size]; omega⟩, ⟨by show UInt64.toNat 38 < 48; decide, trivial⟩, trivial⟩ (seen c v) 7 0x1350000 (65536 + N) (by rw [oN, vl]; simp only [OLD, size]; omega) (by omega) (.inr (by decide)) (.inr (.inr (by decide))) hr
  rw [ef] at g1 g3; dsimp only at g1 g3
  have M : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < NEW ∨ ST ≤ i → s2.mem i = s1.mem i := fun i i1 i2 i3 => by
    have q1 := congrArg (fun l => l.getD 0 0) (g3 i 1 (by omega) (by omega)); simp only [slice, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.add_zero] at q1
    rw [q1, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by simp only [NEW, ST] at *; omega)]
  have c4 : ∀ j, j ≠ 4 → j ≠ 38 → set (set c1 38 0) 4 7 j = c1 j := fun j j1 j2 => by rw [set_other _ _ _ _ j1, set_other _ _ _ _ j2]
  have hd2 : s2.drawn = s.drawn := by rw [show s2.drawn = s1.drawn from g4, d1]
  have LK : Looks L s2.mem (set (set c1 38 0) 4 7) := old.looks.stay K.small (c4 5 (by decide) (by decide)) (c4 6 (by decide) (by decide)) (c4 33 (by decide) (by decide)) (c4 34 (by decide) (by decide)) (c4 36 (by decide) (by decide)) fun i i1 i2 => M i (by simp only [FONT] at i1; omega) (.inr (by simp only [FONT, CELLS] at *; omega)) (.inl (by simp only [OLD, NEW] at *; omega))
  have so : slice s2.mem OLD (payload o).length = slice s1.mem OLD (payload o).length := slice_congr fun i i1 i2 => M i (by simp only [OLD] at i1; omega) (.inr (by simp only [OLD, CELLS] at *; omega)) (.inl (by simp only [OLD, NEW] at *; omega))
  have P0 : Painting L (payload o) (slice s2.mem OLD (payload o).length) s2.drawn 0 s2.mem (set (set c1 38 0) 4 7) := by
    refine ⟨LK, ?_, by rw [slice_len], by rw [slice_len], fun Y X y1 => absurd y1 (Nat.not_lt_zero _), fun p Y X _ y2 y3 => ?_, fun Y X y1 x1 h => by rw [hd2]; exact old.around Y X y1 x1 h⟩
    · rw [g3 _ _ (by decide) (.inr (by decide)), slice_other _ _ _ _ _ (.inr (by rw [word_len]; decide)), slice_write]
    · rw [hd2, so, G.long]; exact old.below (by rw [← c4 37 (by decide) (by decide)]; exact p) Y X y2 y3
  obtain ⟨s', c', x, r1, r2, r3, F⟩ := painted E R K G _ rfl g1 (set_same ..) (by rw [set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), T.same 0 (by decide)]; exact A.good) P0 (by rw [set_other _ _ _ _ (by decide), set_same]; rfl) (Nat.zero_le _) (by rw [oN, vl]; exact (g3 _ _ (by decide) (.inr (by decide))).symm)
  refine ⟨s', c', x, r1, r2, r3, ?_, T.holding.room, ?_, r3.kept K G, ?_⟩
  · rw [F.cell 7 (by decide), c4 7 (by decide) (by decide)]; exact T.holding.long
  · have := T.holding.room
    rw [slice_congr (w := s1.mem) fun i i1 i2 => ?_]
    · exact T.holding.state
    · rw [F.mem i (by simp only [ST] at i1; omega) (.inr (by simp only [ST, CELLS] at *; omega)) (.inr (by simp only [ST, NEW] at *; omega)), M i (by simp only [ST] at i1; omega) (.inr (by simp only [ST, CELLS] at *; omega)) (.inr i1)]
  · refine hQ _ _ _ _ ⟨fun i i1 i2 i3 => ?_, fun i hi => ?_⟩ q
    · rw [F.mem i i1 i2 (by simp only [OLD, NEW, ST] at *; omega), M i i1 i2 (by simp only [OLD, NEW, ST] at *; omega)]
    · rw [F.cell i hi, c4 i (fun z => hi (by rw [z]; decide)) (fun z => hi (by rw [z]; decide))]
end Base
