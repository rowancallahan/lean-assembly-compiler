import Cache
import PageProof

/-! A moved letter's picture is the moved picture, and drawing from the cache
gives the pixels of the definition. -/

namespace Paint.Quick
open Paint

/-! ### Moving -/

theorem ceilDiv_add (p c q : Int) (hq : 0 < q) : ceilDiv (p + c * q) q = ceilDiv p q + c := by
  unfold ceilDiv
  have e : -(p + c * q) = -p + (-c) * q := by rw [Int.neg_mul]; omega
  rw [e, Int.add_mul_ediv_right _ _ (by omega)]
  omega

def move (dx dy : Int) (q : Q) : Q := ⟨q.x + 256 * dx, q.y + 256 * dy⟩

theorem qcross_move (dx dy Y : Int) (a b : Q) :
    qcross (Y + 256 * dy) (move dx dy a, move dx dy b)
      = (qcross Y (a, b)).map fun c => (c.1 + 16 * dx, c.2) := by
  unfold qcross move
  simp only
  have d : b.y + 256 * dy - (a.y + 256 * dy) = b.y - a.y := by omega
  have t : Y + 256 * dy - (a.y + 256 * dy) = Y - a.y := by omega
  have u : b.x + 256 * dx - (a.x + 256 * dx) = b.x - a.x := by omega
  have h1 : (a.y + 256 * dy ≤ Y + 256 * dy ∧ Y + 256 * dy < b.y + 256 * dy)
      ↔ (a.y ≤ Y ∧ Y < b.y) := by omega
  have h2 : (b.y + 256 * dy ≤ Y + 256 * dy ∧ Y + 256 * dy < a.y + 256 * dy)
      ↔ (b.y ≤ Y ∧ Y < a.y) := by omega
  simp only [d, t, u, h1, h2]
  have num : (a.x + 256 * dx) * (b.y - a.y) + (Y - a.y) * (b.x - a.x)
      = a.x * (b.y - a.y) + (Y - a.y) * (b.x - a.x) + 256 * dx * (b.y - a.y) := by grind
  by_cases up : a.y ≤ Y ∧ Y < b.y
  · rw [ite_eq_left up, ite_eq_left up, num]
    have e : a.x * (b.y - a.y) + (Y - a.y) * (b.x - a.x) + 256 * dx * (b.y - a.y)
          - 8 * (b.y - a.y)
        = (a.x * (b.y - a.y) + (Y - a.y) * (b.x - a.x) - 8 * (b.y - a.y))
          + (16 * dx) * (16 * (b.y - a.y)) := by grind
    rw [e, ceilDiv_add _ _ _ (by omega)]
    rfl
  · rw [ite_eq_right up, ite_eq_right up]
    by_cases down : b.y ≤ Y ∧ Y < a.y
    · rw [ite_eq_left down, ite_eq_left down, num]
      have e : -(a.x * (b.y - a.y) + (Y - a.y) * (b.x - a.x) + 256 * dx * (b.y - a.y))
            - 8 * -(b.y - a.y)
          = (-(a.x * (b.y - a.y) + (Y - a.y) * (b.x - a.x)) - 8 * -(b.y - a.y))
            + (16 * dx) * (16 * -(b.y - a.y)) := by grind
      rw [e, ceilDiv_add _ _ _ (by omega)]
      rfl
    · rw [ite_eq_right down, ite_eq_right down]
      rfl

theorem qedges_shift (dx dy : Int) (s : QShape) :
    qedges (shift dx dy s) = (qedges s).map fun e => (move dx dy e.1, move dx dy e.2) := by
  have : shift dx dy s = s.map fun c => c.map (move dx dy) := rfl
  rw [this]
  unfold qedges
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext c
  rw [← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]
  rfl

theorem cols_shift (dx dy Y : Int) (x0 : Int) (n : Nat) (es : List (Q × Q)) :
    ((es.map fun e => (move dx dy e.1, move dx dy e.2)).filterMap (qcross (Y + 256 * dy))).map
        (colOf x0 n)
      = (es.filterMap (qcross Y)).map (colOf (x0 - dx) n) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, qcross_move]
    cases qcross Y (a, b) with
    | none => exact ih
    | some c =>
      simp only [Option.map_some, List.map_cons, ih]
      congr 1
      unfold colOf
      have : c.1 + 16 * dx - 16 * x0 = c.1 - 16 * (x0 - dx) := by omega
      rw [this]

/-- **A shape moved by whole pixels has the moved picture.** -/
theorem picture_shift (r : Rule) (s : QShape) (dx dy i j : Int) :
    picture r (toShape (shift dx dy s)) 16 16 i j
      = picture r (toShape s) 16 16 (i - dx) (j - dy) := by
  have w : ∀ a b, a < 16 →
      winding (toShape (shift dx dy s)) ⟨sample i 16 a, sample j 16 b⟩
        = winding (toShape s) ⟨sample (i - dx) 16 a, sample (j - dy) 16 b⟩ := by
    intro a b ha
    have l := winding_row (shift dx dy s) (qedges (shift dx dy s)) i j 1 0 a b (by omega) ha rfl
    have m := winding_row s (qedges s) (i - dx) (j - dy) 1 0 a b (by omega) ha rfl
    have z : ∀ x : Int, x + ((0 : Nat) : Int) = x := by intro x; simp
    rw [z] at l m
    rw [← l, ← m, windAt_perm (rowList_perm ..), windAt_perm (rowList_perm ..), qedges_shift]
    have y : rowY j b = rowY (j - dy) b + 256 * dy := by unfold rowY; omega
    rw [y, cols_shift]
  have c : covered r (toShape (shift dx dy s)) 16 16 i j
      = covered r (toShape s) 16 16 (i - dx) (j - dy) := by
    rw [covered_eq, covered_eq]
    congr 1
    apply List.map_congr_left
    intro b _
    unfold inRow
    apply List.countP_congr
    intro a ha
    rw [List.mem_range] at ha
    rw [w a b ha]
  unfold picture
  rw [c]

/-! ### Blitting -/

/-- What a byte `u` becomes under coverage `a`. -/
def over (colour : Nat) (u : UInt8) (a : Nat) : UInt8 := (blend u.toNat colour a).toUInt8

theorem over_zero (colour : Nat) (u : UInt8) : over colour u 0 = u := by
  unfold over
  rw [blend_none _ _ u.toNat_lt]
  simp

theorem blitRow_get (colour : Nat) (cov : ByteArray) (k c b : Nat) (pic : ByteArray)
    (m : Nat) (u : UInt8) (hm : pic.data[m]? = some u) :
    (blitRow colour cov k c b pic).data[m]?
      = some (if b ≤ m ∧ m < b + k then over colour u (cov.get! (c + (m - b))).toNat else u) := by
  induction k generalizing c b pic u with
  | zero =>
    have : ¬ (b ≤ m ∧ m < b + 0) := by omega
    rw [blitRow, ite_eq_right this, hm]
  | succ k ih =>
    have hlt : m < pic.data.size := by
      rcases Nat.lt_or_ge m pic.data.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hm; cases hm
    -- the byte at `m` after this step
    have step : (if (cov.get! c).toNat == 0 then pic
          else pic.set! b (blend (pic.get! b).toNat colour (cov.get! c).toNat).toUInt8).data[m]?
        = some (if b = m then over colour u (cov.get! c).toNat else u) := by
      split
      · rename_i z
        have z' : (cov.get! c).toNat = 0 := by simpa using z
        rw [hm, z', over_zero]
        simp
      · rw [set_get _ _ _ _ hlt]
        by_cases h : b = m
        · subst h
          rw [ite_eq_left rfl, ite_eq_left rfl, get_data _ _ _ hm]
          rfl
        · rw [ite_eq_right h, ite_eq_right h, hm]
    rw [blitRow]
    rw [ih (c + 1) (b + 1) _ _ step]
    by_cases h : b = m
    · subst h
      have n : ¬ (b + 1 ≤ b ∧ b < b + 1 + k) := by omega
      have y : b ≤ b ∧ b < b + (k + 1) := by omega
      rw [ite_eq_right n, ite_eq_left rfl, ite_eq_left y, Nat.sub_self, Nat.add_zero]
    · rw [ite_eq_right h]
      have e : (b + 1 ≤ m ∧ m < b + 1 + k) ↔ (b ≤ m ∧ m < b + (k + 1)) := by omega
      simp only [e]
      by_cases in_ : b ≤ m ∧ m < b + (k + 1)
      · have : c + 1 + (m - (b + 1)) = c + (m - b) := by omega
        rw [ite_eq_left in_, ite_eq_left in_, this]
      · rw [ite_eq_right in_, ite_eq_right in_]

theorem blitRows_get (colour w : Nat) (st : Stamp) (left top : Int) (xa n k j : Nat)
    (pic : ByteArray) (i y : Nat) (u : UInt8) (hi : i < w) (hbox : xa + n ≤ w)
    (hm : pic.data[y * w + i]? = some u) :
    (blitRows colour w st left top xa n k j pic).data[y * w + i]?
      = some (if j ≤ y ∧ y < j + k ∧ xa ≤ i ∧ i < xa + n
          then over colour u (st.cov.get!
            (((y : Int) - top).toNat * st.bw + ((xa : Int) - left).toNat + (i - xa))).toNat
          else u) := by
  induction k generalizing j pic u with
  | zero =>
    have : ¬ (j ≤ y ∧ y < j + 0 ∧ xa ≤ i ∧ i < xa + n) := by omega
    rw [blitRows, ite_eq_right this, hm]
  | succ k ih =>
    rw [blitRows]
    have here : (j * w + xa ≤ y * w + i ∧ y * w + i < j * w + xa + n)
        ↔ (y = j ∧ xa ≤ i ∧ i < xa + n) := by
      constructor
      · intro h
        have hc : y * w + i - j * w < w := by omega
        have := row_unique w i (y * w + i - j * w) y j hi hc (by omega)
        omega
      · rintro ⟨rfl, h1, h2⟩; omega
    have step := blitRow_get colour st.cov n
      (((j : Int) - top).toNat * st.bw + ((xa : Int) - left).toNat) (j * w + xa) pic _ u hm
    simp only [here] at step
    by_cases h : y = j ∧ xa ≤ i ∧ i < xa + n
    · obtain ⟨rfl, h1, h2⟩ := h
      rw [ite_eq_left ⟨rfl, h1, h2⟩] at step
      rw [ih (y + 1) _ _ step]
      have no : ¬ (y + 1 ≤ y ∧ y < y + 1 + k ∧ xa ≤ i ∧ i < xa + n) := by omega
      have yes : y ≤ y ∧ y < y + (k + 1) ∧ xa ≤ i ∧ i < xa + n := by omega
      have off : y * w + i - (y * w + xa) = i - xa := by omega
      rw [ite_eq_right no, ite_eq_left yes, off]
    · rw [ite_eq_right h] at step
      rw [ih (j + 1) _ _ step]
      have : (j + 1 ≤ y ∧ y < j + 1 + k ∧ xa ≤ i ∧ i < xa + n)
          ↔ (j ≤ y ∧ y < j + (k + 1) ∧ xa ≤ i ∧ i < xa + n) := by omega
      simp only [this]

/-! ### A stamp holds the picture -/

/-- What a stamp of `s` must be: its pixels are the shape's, and outside its
box the shape covers nothing. -/
structure Good (r : Rule) (s : QShape) (st : Stamp) : Prop where
  inside : ∀ p q, p < st.bw → q < st.bh →
    (st.cov.get! (q * st.bw + p)).toNat
      = (picture r (toShape s) 16 16 (st.x0 + p) (st.y0 + q)).toUInt8.toNat
  outside : ∀ i j : Int, i < st.x0 ∨ st.x0 + st.bw ≤ i ∨ j < st.y0 ∨ st.y0 + st.bh ≤ j →
    covered r (toShape s) 16 16 i j = 0

theorem good_empty (r : Rule) (s : QShape) (h : s.flatMap id = []) : Good r s emptyStamp := by
  constructor
  · intro p q hp; simp [emptyStamp] at hp
  · intro i j _
    have empty : ∀ c ∈ s, ∀ q ∈ c, False := by
      intro c hc q hq
      have : q ∈ s.flatMap id := List.mem_flatMap.mpr ⟨c, hc, hq⟩
      rw [h] at this
      cases this
    exact outside_box r s i j (256 * i + 256) 0 0 0
      (fun c hc q hq => (empty c hc q hq).elim) (Or.inl (by omega))

theorem good_stamp (r : Rule) (s : QShape) : Good r s (stamp r s) := by
  unfold stamp
  split
  · rename_i h; exact good_empty r s h
  · rename_i q rest _
    have lx := minOf_le Q.x s q.x
    have hx := le_maxOf Q.x s q.x
    have ly := minOf_le Q.y s q.y
    have hy := le_maxOf Q.y s q.y
    have corners : ∀ c ∈ s, ∀ p ∈ c, minOf Q.x s q.x ≤ p.x ∧ p.x ≤ maxOf Q.x s q.x ∧
        minOf Q.y s q.y ≤ p.y ∧ p.y ≤ maxOf Q.y s q.y :=
      fun c hc p hp => ⟨lx.2 c hc p hp, hx.2 c hc p hp, ly.2 c hc p hp, hy.2 c hc p hp⟩
    have cx := (ceilDiv_le (maxOf Q.x s q.x) 256 (ceilDiv (maxOf Q.x s q.x) 256) (by omega)).mp
      (Int.le_refl _)
    have cy := (ceilDiv_le (maxOf Q.y s q.y) 256 (ceilDiv (maxOf Q.y s q.y) 256) (by omega)).mp
      (Int.le_refl _)
    simp only
    constructor
    · intro p k hp hk
      simp only at hp hk ⊢
      generalize ex : minOf Q.x s q.x / 256 = x0 at hp hk ⊢
      generalize ey : minOf Q.y s q.y / 256 = y0 at hp hk ⊢
      generalize ew : (ceilDiv (maxOf Q.x s q.x) 256 - x0).toNat = bw at hp hk ⊢
      generalize eh : (ceilDiv (maxOf Q.y s q.y) 256 - y0).toNat = bh at hp hk ⊢
      have get := rows_get (fun (j : Nat) (i : Nat) =>
        (grey ((pixelRow r (active (qedges s) (y0 + j)) x0 bw (y0 + j)).getD i 0) 256).toUInt8)
        bw bh p k hp hk
      rw [get_data _ _ _ (by simp only; rw [List.getElem?_toArray]; exact get)]
      rw [row_covered r s x0 (y0 + k) bw p hp]
      rfl
    · intro i j out
      simp only at out
      refine outside_box r s i j _ _ _ _ corners ?_
      omega

/-- **Drawing a good stamp moved by `(dx, dy)` paints the moved shape.** -/
theorem draw_get (r : Rule) (s : QShape) (st : Stamp) (g : Good r s st) (dx dy : Int)
    (colour w h : Nat) (pic : ByteArray) (i j : Nat) (u : UInt8) (hi : i < w) (hj : j < h)
    (hm : pic.data[j * w + i]? = some u) :
    (draw st dx dy colour w h pic).data[j * w + i]?
      = some (over colour u (picture r (toShape (shift dx dy s)) 16 16 i j)) := by
  rw [picture_shift]
  unfold draw
  simp only
  generalize exa : hold (st.x0 + dx) w = xa
  generalize exb : hold (st.x0 + dx + st.bw) w = xb
  generalize eya : hold (st.y0 + dy) h = ya
  generalize eyb : hold (st.y0 + dy + st.bh) h = yb
  unfold hold at exa exb eya eyb
  have xaw : xa ≤ w := by omega
  have xbw : xb ≤ w := by omega
  have le : xa ≤ xb := by omega
  rw [blitRows_get colour w st _ _ xa (xb - xa) (yb - ya) ya pic i j u hi (by omega) hm]
  congr 1
  split
  · rename_i box
    have p : ((i : Int) - (st.x0 + dx)).toNat < st.bw := by omega
    have q : ((j : Int) - (st.y0 + dy)).toNat < st.bh := by omega
    have at_ : ((j : Int) - (st.y0 + dy)).toNat * st.bw + ((xa : Int) - (st.x0 + dx)).toNat
          + (i - xa)
        = ((j : Int) - (st.y0 + dy)).toNat * st.bw + ((i : Int) - (st.x0 + dx)).toNat := by
      omega
    rw [at_, g.inside _ _ p q]
    have ei : st.x0 + (((i : Int) - (st.x0 + dx)).toNat : Int) = (i : Int) - dx := by omega
    have ej : st.y0 + (((j : Int) - (st.y0 + dy)).toNat : Int) = (j : Int) - dy := by omega
    rw [ei, ej]
    -- a grey is below 256
    have small : picture r (toShape s) 16 16 ((i : Int) - dx) ((j : Int) - dy) < 256 := by
      have bound : covered r (toShape s) 16 16 ((i : Int) - dx) ((j : Int) - dy) ≤ 256 := by
        rw [covered_eq]
        have each : ∀ l : List Nat, (l.map (inRow r s ((i : Int) - dx) ((j : Int) - dy))).sum
            ≤ 16 * l.length := by
          intro l
          induction l with
          | nil => simp
          | cons b l ih =>
            have : inRow r s ((i : Int) - dx) ((j : Int) - dy) b ≤ 16 := by
              unfold inRow
              exact Nat.le_trans (List.countP_le_length) (by simp)
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
        exact Nat.le_trans (each _) (by simp)
      unfold picture grey
      omega
    have : (picture r (toShape s) 16 16 ((i : Int) - dx) ((j : Int) - dy)).toUInt8.toNat
        = picture r (toShape s) 16 16 ((i : Int) - dx) ((j : Int) - dy) := by
      simp; omega
    rw [this]
  · rename_i box
    have zero : covered r (toShape s) 16 16 ((i : Int) - dx) ((j : Int) - dy) = 0 := by
      apply g.outside
      omega
    have : picture r (toShape s) 16 16 ((i : Int) - dx) ((j : Int) - dy) = 0 := by
      unfold picture; rw [zero]; rfl
    rw [this, over_zero]

/-! ### A page of letters -/

/-- The letters a page uses, each moved to its place. -/
def placed (letters : Array (Rule × QShape)) (u : Use) : Placed :=
  let l := letters.getD u.letter (.nonzero, [])
  ⟨u.grey, l.1, shift u.dx u.dy l.2⟩

theorem blitRow_size (colour : Nat) (cov : ByteArray) (k c b : Nat) (pic : ByteArray) :
    (blitRow colour cov k c b pic).data.size = pic.data.size := by
  induction k generalizing c b pic with
  | zero => rfl
  | succ k ih => rw [blitRow, ih]; split <;> simp [set_size]

theorem blitRows_size (colour w : Nat) (st : Stamp) (left top : Int) (xa n k j : Nat)
    (pic : ByteArray) : (blitRows colour w st left top xa n k j pic).data.size = pic.data.size := by
  induction k generalizing j pic with
  | zero => rfl
  | succ k ih => rw [blitRows, ih, blitRow_size]

/-- Drawing never changes the size of the picture. -/
theorem drawUses_size (stamps : Array Stamp) (w h : Nat) (uses : List Use) (pic : ByteArray) :
    (drawUses stamps w h uses pic).data.size = pic.data.size := by
  unfold drawUses
  induction uses generalizing pic with
  | nil => rfl
  | cons v l ih => rw [List.foldl_cons, ih]; exact blitRows_size ..

/-- The definition: grey `u` with each use's shape blended over it in order. -/
def over_uses (letters : Array (Rule × QShape)) (uses : List Use) (i j : Nat) (u : Nat) : Nat :=
  uses.foldl (fun g v => (blend g (placed letters v).grey
    (picture (placed letters v).rule (toShape (placed letters v).shape) 16 16 i j)).toUInt8.toNat) u

/-- **Drawing from the cache over any picture**: each pixel of the `w * h`
picture gets the definition's blending of the moved shapes over what was there. -/
theorem drawUses_get (w h : Nat) (letters : Array (Rule × QShape)) (uses : List Use)
    (pic : ByteArray) (i j : Nat) (u : UInt8) (hi : i < w) (hj : j < h)
    (hm : pic.data[j * w + i]? = some u) :
    (drawUses (stampsOf letters) w h uses pic).data[j * w + i]?
      = some (over_uses letters uses i j u.toNat).toUInt8 := by
  have stamp_of : ∀ n, Good (letters.getD n (.nonzero, [])).1 (letters.getD n (.nonzero, [])).2
      ((stampsOf letters).getD n emptyStamp) := by
    intro n
    simp only [stampsOf, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases letters[n]? with
    | none => exact good_empty _ _ rfl
    | some l => exact good_stamp _ _
  unfold drawUses over_uses
  induction uses generalizing pic u with
  | nil => simpa using hm
  | cons v l ih =>
    exact ih _ _ (draw_get _ _ _ (stamp_of v.letter) v.dx v.dy v.grey w h pic i j u hi hj hm)

/-- **The page drawn from the cache is the definition's page.** -/
theorem paintUses_eq (w h : Nat) (letters : Array (Rule × QShape)) (uses : List Use)
    (i j : Nat) (hi : i < w) (hj : j < h) :
    (paintUses w h letters uses).data[j * w + i]?
      = some (pageGrey (uses.map (placed letters)) i j).toUInt8 := by
  have inside : j * w + i < w * h := by
    have := Nat.mul_le_mul_right w (show j + 1 ≤ h by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h w] at this
    omega
  unfold paintUses
  rw [drawUses_get w h letters uses _ i j 255 hi hj (by simp [inside])]
  unfold over_uses pageGrey
  rw [List.foldl_map]
  rfl

end Paint.Quick
