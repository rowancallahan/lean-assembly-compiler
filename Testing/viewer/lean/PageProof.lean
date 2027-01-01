import Proof

/-! The painting of shapes onto a page, in place and only inside each shape's
box, gives the pixels of the definition. -/

namespace Paint.Quick
open Paint

/-! ### Writing into the picture -/

theorem set_size (pic : ByteArray) (n : Nat) (v : UInt8) :
    (pic.set! n v).data.size = pic.data.size := by
  cases pic; simp [ByteArray.set!]

theorem set_get (pic : ByteArray) (n m : Nat) (v : UInt8) (hm : m < pic.data.size) :
    (pic.set! n v).data[m]? = if n = m then some v else pic.data[m]? := by
  cases pic
  simp only at hm
  simp [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hm]
  split <;> simp [Array.getElem_setIfInBounds, *]

theorem get_data (pic : ByteArray) (m : Nat) (v : UInt8) (h : pic.data[m]? = some v) :
    pic.get! m = v := by
  cases pic with
  | mk d => simp only at h; simp [ByteArray.get!, getElem!_def, h]

/-- The new byte at `m`, which holds `u`, when `row[q]` is blended into it. -/
def blended (colour : Nat) (row : Array Nat) (q : Nat) (u : UInt8) : UInt8 :=
  (blend u.toNat colour (grey (row.getD q 0) 256)).toUInt8

theorem blendRow_size (colour : Nat) (row : Array Nat) (base k p : Nat) (pic : ByteArray) :
    (blendRow colour row base k p pic).data.size = pic.data.size := by
  induction k generalizing p pic with
  | zero => rfl
  | succ k ih => rw [blendRow, ih, set_size]

theorem blendRow_get (colour : Nat) (row : Array Nat) (base k p : Nat) (pic : ByteArray)
    (m : Nat) (u : UInt8) (hm : pic.data[m]? = some u) :
    (blendRow colour row base k p pic).data[m]?
      = some (if base + p ≤ m ∧ m < base + p + k then blended colour row (m - base) u else u) := by
  induction k generalizing p pic u with
  | zero =>
    have : ¬ (base + p ≤ m ∧ m < base + p + 0) := by omega
    rw [blendRow, ite_eq_right this, hm]
  | succ k ih =>
    have hlt : m < pic.data.size := by
      rcases Nat.lt_or_ge m pic.data.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hm; cases hm
    rw [blendRow]
    by_cases h : base + p = m
    · subst h
      rw [ih (p + 1) _ (blended colour row p u)
        (by rw [set_get _ _ _ _ hlt, ite_eq_left rfl, get_data _ _ _ hm]; rfl)]
      have h1 : ¬ (base + (p + 1) ≤ base + p ∧ base + p < base + (p + 1) + k) := by omega
      have h2 : base + p ≤ base + p ∧ base + p < base + p + (k + 1) := by omega
      rw [ite_eq_right h1, ite_eq_left h2, Nat.add_sub_cancel_left]
    · rw [ih (p + 1) _ u (by rw [set_get _ _ _ _ hlt, ite_eq_right h]; exact hm)]
      have : (base + (p + 1) ≤ m ∧ m < base + (p + 1) + k)
          ↔ (base + p ≤ m ∧ m < base + p + (k + 1)) := by omega
      simp only [this]

theorem blendRows_size (r : Rule) (es : List (Q × Q)) (colour w x0 bw k j : Nat) (pic : ByteArray) :
    (blendRows r es colour w x0 bw k j pic).data.size = pic.data.size := by
  induction k generalizing j pic with
  | zero => rfl
  | succ k ih => rw [blendRows, ih, blendRow_size]

theorem row_unique (w i i' j j' : Nat) (hi : i < w) (hi' : i' < w)
    (h : j * w + i = j' * w + i') : j = j' ∧ i = i' := by
  have hw : 0 < w := by omega
  have d : ∀ a b, b < w → (a * w + b) / w = a := by
    intro a b hb
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hb, Nat.add_zero]
  have e : j = j' := by rw [← d j i hi, h, d j' i' hi']
  subst e
  exact ⟨rfl, by omega⟩

theorem blendRows_get (r : Rule) (es : List (Q × Q)) (colour w x0 bw k j : Nat) (pic : ByteArray)
    (i y : Nat) (u : UInt8) (hi : i < w) (hbox : x0 + bw ≤ w)
    (hm : pic.data[y * w + i]? = some u) :
    (blendRows r es colour w x0 bw k j pic).data[y * w + i]?
      = some (if j ≤ y ∧ y < j + k ∧ x0 ≤ i ∧ i < x0 + bw
          then blended colour (pixelRow r (active es (y : Int)) (x0 : Int) bw (y : Int)) (i - x0) u
          else u) := by
  induction k generalizing j pic u with
  | zero =>
    have : ¬ (j ≤ y ∧ y < j + 0 ∧ x0 ≤ i ∧ i < x0 + bw) := by omega
    rw [blendRows, ite_eq_right this, hm]
  | succ k ih =>
    rw [blendRows]
    -- is the pixel in the row being written now?
    have here : (j * w + x0 + 0 ≤ y * w + i ∧ y * w + i < j * w + x0 + 0 + bw)
        ↔ (y = j ∧ x0 ≤ i ∧ i < x0 + bw) := by
      constructor
      · intro h
        have hc : y * w + i - (j * w) < w := by omega
        have := row_unique w i (y * w + i - j * w) y j hi hc (by omega)
        omega
      · rintro ⟨rfl, h1, h2⟩; omega
    have step := blendRow_get colour
      (pixelRow r (active es (j : Int)) (x0 : Int) bw (j : Int)) (j * w + x0) bw 0 pic _ u hm
    simp only [here] at step
    by_cases h : y = j ∧ x0 ≤ i ∧ i < x0 + bw
    · obtain ⟨rfl, h1, h2⟩ := h
      rw [ite_eq_left ⟨rfl, h1, h2⟩] at step
      rw [ih (y + 1) _ _ step]
      have n : ¬ (y + 1 ≤ y ∧ y < y + 1 + k ∧ x0 ≤ i ∧ i < x0 + bw) := by omega
      have yes : y ≤ y ∧ y < y + (k + 1) ∧ x0 ≤ i ∧ i < x0 + bw := by omega
      have off : y * w + i - (y * w + x0) = i - x0 := by omega
      rw [ite_eq_right n, ite_eq_left yes, off]
    · rw [ite_eq_right h] at step
      rw [ih (j + 1) _ _ step]
      have : (j + 1 ≤ y ∧ y < j + 1 + k ∧ x0 ≤ i ∧ i < x0 + bw)
          ↔ (j ≤ y ∧ y < j + (k + 1) ∧ x0 ≤ i ∧ i < x0 + bw) := by omega
      simp only [this]

/-! ### Nothing outside the box -/

theorem foldl_min (f : Q → Int) (c : List Q) (m : Int) :
    c.foldl (fun m q => min m (f q)) m ≤ m ∧ ∀ q ∈ c, c.foldl (fun m q => min m (f q)) m ≤ f q := by
  induction c generalizing m with
  | nil => simp
  | cons x c ih =>
    have ⟨h1, h2⟩ := ih (min m (f x))
    rw [List.foldl_cons]
    refine ⟨by omega, fun q hq => ?_⟩
    cases List.mem_cons.mp hq with
    | inl e => subst e; omega
    | inr e => exact h2 q e

theorem foldl_max (f : Q → Int) (c : List Q) (m : Int) :
    m ≤ c.foldl (fun m q => max m (f q)) m ∧ ∀ q ∈ c, f q ≤ c.foldl (fun m q => max m (f q)) m := by
  induction c generalizing m with
  | nil => simp
  | cons x c ih =>
    have ⟨h1, h2⟩ := ih (max m (f x))
    rw [List.foldl_cons]
    refine ⟨by omega, fun q hq => ?_⟩
    cases List.mem_cons.mp hq with
    | inl e => subst e; omega
    | inr e => exact h2 q e

theorem minOf_le (f : Q → Int) (s : QShape) (m : Int) :
    minOf f s m ≤ m ∧ ∀ c ∈ s, ∀ q ∈ c, minOf f s m ≤ f q := by
  induction s generalizing m with
  | nil => simp [minOf]
  | cons c s ih =>
    have ⟨h1, h2⟩ := ih (c.foldl (fun m q => min m (f q)) m)
    have ⟨h3, h4⟩ := foldl_min f c m
    rw [minOf]
    refine ⟨by omega, fun d hd q hq => ?_⟩
    cases List.mem_cons.mp hd with
    | inl e => subst e; have := h4 q hq; omega
    | inr e => exact h2 d e q hq

theorem le_maxOf (f : Q → Int) (s : QShape) (m : Int) :
    m ≤ maxOf f s m ∧ ∀ c ∈ s, ∀ q ∈ c, f q ≤ maxOf f s m := by
  induction s generalizing m with
  | nil => simp [maxOf]
  | cons c s ih =>
    have ⟨h1, h2⟩ := ih (c.foldl (fun m q => max m (f q)) m)
    have ⟨h3, h4⟩ := foldl_max f c m
    rw [maxOf]
    refine ⟨by omega, fun d hd q hq => ?_⟩
    cases List.mem_cons.mp hd with
    | inl e => subst e; have := h4 q hq; omega
    | inr e => exact h2 d e q hq

/-- Both ends of every edge are corners of the shape. -/
theorem edge_corners (s : QShape) (e : Q × Q) (h : e ∈ qedges s) :
    ∃ c ∈ s, e.1 ∈ c ∧ e.2 ∈ c := by
  unfold qedges at h
  rw [List.mem_flatMap] at h
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨a, b⟩ := e
  have := List.of_mem_zip he
  refine ⟨c, hc, this.1, ?_⟩
  rcases List.mem_append.mp this.2 with h | h
  · exact List.mem_of_mem_drop h
  · exact List.mem_of_mem_take h

/-- A crossing lies between the ends of its edge. -/
theorem cross_between (a b : Q) (Y k d lo hi c : Int) (h : qcross Y (a, b) = some (k, d))
    (ha : lo ≤ a.x ∧ a.x ≤ hi) (hb : lo ≤ b.x ∧ b.x ≤ hi) :
    (16 * c + 8 < lo → c < k) ∧ (hi ≤ 16 * c + 8 → k ≤ c) := by
  -- `num` over `den` is a weighted mean of the two x
  have mean : ∀ (p q t den : Int), 0 ≤ t → t ≤ den → lo ≤ p → p ≤ hi → lo ≤ q → q ≤ hi →
      lo * den ≤ p * den + t * (q - p) ∧ p * den + t * (q - p) ≤ hi * den := by
    intro p q t den t0 t1 p0 p1 q0 q1
    have e : p * den + t * (q - p) = p * (den - t) + q * t := by grind
    have u : 0 ≤ den - t := by omega
    have e1 : lo * den = lo * (den - t) + lo * t := by grind
    have e2 : hi * den = hi * (den - t) + hi * t := by grind
    have a1 := Int.mul_le_mul_of_nonneg_right p0 u
    have a2 := Int.mul_le_mul_of_nonneg_right q0 t0
    have a3 := Int.mul_le_mul_of_nonneg_right p1 u
    have a4 := Int.mul_le_mul_of_nonneg_right q1 t0
    omega
  have finish : ∀ (num den : Int), 0 < den → lo * den ≤ num → num ≤ hi * den →
      k = ceilDiv (num - 8 * den) (16 * den) →
      (16 * c + 8 < lo → c < k) ∧ (hi ≤ 16 * c + 8 → k ≤ c) := by
    intro num den hden h1 h2 hk
    have key : k ≤ c ↔ num ≤ (16 * c + 8) * den := by
      rw [hk, ceilDiv_le _ _ _ (by omega)]
      have : (16 * c + 8) * den = c * (16 * den) + 8 * den := by grind
      omega
    constructor
    · intro hc
      have := Int.mul_lt_mul_of_pos_right hc hden
      have : ¬ k ≤ c := by rw [key]; omega
      omega
    · intro hc
      have := Int.mul_le_mul_of_nonneg_right hc (Int.le_of_lt hden)
      rw [key]; omega
  unfold qcross at h
  simp only at h
  split at h
  · rename_i hy
    have m := mean a.x b.x (Y - a.y) (b.y - a.y) (by omega) (by omega) ha.1 ha.2 hb.1 hb.2
    injection h with h
    injection h with hk hd
    exact finish _ _ (by omega) m.1 m.2 hk.symm
  · split at h
    · rename_i hy
      have m := mean b.x a.x (Y - b.y) (a.y - b.y) (by omega) (by omega) hb.1 hb.2 ha.1 ha.2
      have e : -(a.x * (b.y - a.y) + (Y - a.y) * (b.x - a.x))
          = b.x * (a.y - b.y) + (Y - b.y) * (a.x - b.x) := by grind
      have e' : -(b.y - a.y) = a.y - b.y := by omega
      injection h with h
      injection h with hk hd
      rw [e, e'] at hk
      exact finish _ _ (by omega) m.1 m.2 hk.symm
    · cases h

/-- Is a corner above the sample row? -/
def above (Y : Int) (q : Q) : Int := if q.y ≤ Y then 1 else 0

theorem crossing_dir (Y : Int) (e : Q × Q) :
    ((qcross Y e).map (·.2)).getD 0 = above Y e.1 - above Y e.2 := by
  obtain ⟨a, b⟩ := e
  unfold qcross above
  simp only
  by_cases h1 : a.y ≤ Y ∧ Y < b.y
  · have : ¬ b.y ≤ Y := by omega
    rw [ite_eq_left h1]; simp [h1.1, this]
  · rw [ite_eq_right h1]
    by_cases h2 : b.y ≤ Y ∧ Y < a.y
    · have : ¬ a.y ≤ Y := by omega
      rw [ite_eq_left h2]; simp [h2.1, this]
    · rw [ite_eq_right h2]
      by_cases ha : a.y ≤ Y <;> by_cases hb : b.y ≤ Y <;> simp [ha, hb] <;> omega

theorem sum_zip (g : Q → Int) (l m : List Q) (h : l.length = m.length) :
    ((l.zip m).map fun e => g e.1 - g e.2).sum = (l.map g).sum - (m.map g).sum := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ih m (by simpa using h)]
      omega

/-- Closed contours go down as often as they go up. -/
theorem dirs_sum_zero (s : QShape) (Y : Int) :
    (((qedges s).filterMap (qcross Y)).map (·.2)).sum = 0 := by
  have each : ∀ es : List (Q × Q), ((es.filterMap (qcross Y)).map (·.2)).sum
      = (es.map fun e => above Y e.1 - above Y e.2).sum := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      have := crossing_dir Y e
      rw [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases h : qcross Y e with
      | none => rw [h] at this; simp only [Option.map_none, Option.getD_none] at this; simp only; omega
      | some c =>
        rw [h] at this
        simp only [Option.map_some, Option.getD_some] at this
        simp only [List.map_cons, List.sum_cons]
        omega
  rw [each]
  unfold qedges
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append_int, ih, Int.add_zero,
      sum_zip _ _ _ (by simp; omega)]
    have perm : (c.drop 1 ++ c.take 1).Perm c := by
      have := List.perm_append_comm (l₁ := c.drop 1) (l₂ := c.take 1)
      rwa [List.take_append_drop] at this
    rw [sum_perm (perm.map (above Y))]
    omega

/-- A sample column `c` of pixel row `j` that no edge reaches, or that all
edges are left or right of, has winding 0. -/
theorem winding_zero (s : QShape) (i j : Int) (a b : Nat) (ha : a < 16)
    (h : (∀ e ∈ qedges s, qcross (rowY j b) e = none)
       ∨ (∀ e ∈ qedges s, ∀ k d, qcross (rowY j b) e = some (k, d) → 16 * i + a < k)
       ∨ (∀ e ∈ qedges s, ∀ k d, qcross (rowY j b) e = some (k, d) → k ≤ 16 * i + a)) :
    winding (toShape s) ⟨sample i 16 a, sample j 16 b⟩ = 0 := by
  have w := winding_row s (qedges s) i j 1 0 a b (by omega) ha rfl
  have e0 : i + ((0 : Nat) : Int) = i := by simp
  rw [e0] at w
  rw [← w, windAt_perm (rowList_perm ..)]
  have mem : ∀ c ∈ (qedges s).filterMap (qcross (rowY j b)),
      ∃ e ∈ qedges s, qcross (rowY j b) e = some c := by
    intro c hc; rwa [List.mem_filterMap] at hc
  unfold windAt
  rcases h with h | h | h
  · have : (qedges s).filterMap (qcross (rowY j b)) = [] := by
      rw [List.filterMap_eq_nil_iff]; exact h
    simp [this]
  · have : (((qedges s).filterMap (qcross (rowY j b))).map (colOf i (16 * 1))).filter
        (fun c => c.1 ≤ 16 * 0 + a) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      obtain ⟨e, he, heq⟩ := mem d hd
      have := h e he d.1 d.2 heq
      simp [colOf]; omega
    rw [this]; rfl
  · have : (((qedges s).filterMap (qcross (rowY j b))).map (colOf i (16 * 1))).filter
        (fun c => c.1 ≤ 16 * 0 + a)
        = ((qedges s).filterMap (qcross (rowY j b))).map (colOf i (16 * 1)) := by
      rw [List.filter_eq_self]
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      obtain ⟨e, he, heq⟩ := mem d hd
      have := h e he d.1 d.2 heq
      simp [colOf]; omega
    rw [this, List.map_map]
    exact dirs_sum_zero s _

theorem covered_zero (r : Rule) (s : QShape) (i j : Int)
    (h : ∀ a b, a < 16 → b < 16 → winding (toShape s) ⟨sample i 16 a, sample j 16 b⟩ = 0) :
    covered r (toShape s) 16 16 i j = 0 := by
  rw [covered_eq]
  have : ∀ b ∈ List.range 16, inRow r s i j b = 0 := by
    intro b hb
    rw [List.mem_range] at hb
    unfold inRow
    rw [List.countP_eq_zero]
    intro a ha
    rw [List.mem_range] at ha
    rw [h a b ha hb]
    cases r <;> simp [inside]
  rw [List.map_congr_left this]
  rfl

theorem outside_box (r : Rule) (s : QShape) (i j : Int) (lox hix loy hiy : Int)
    (corners : ∀ c ∈ s, ∀ q ∈ c, lox ≤ q.x ∧ q.x ≤ hix ∧ loy ≤ q.y ∧ q.y ≤ hiy)
    (out : 256 * i + 256 ≤ lox ∨ hix ≤ 256 * i ∨ 256 * j + 256 ≤ loy ∨ hiy ≤ 256 * j) :
    covered r (toShape s) 16 16 i j = 0 := by
  apply covered_zero
  intro a b ha hb
  apply winding_zero s i j a b ha
  have ends : ∀ e ∈ qedges s, (lox ≤ e.1.x ∧ e.1.x ≤ hix ∧ loy ≤ e.1.y ∧ e.1.y ≤ hiy) ∧
      (lox ≤ e.2.x ∧ e.2.x ≤ hix ∧ loy ≤ e.2.y ∧ e.2.y ≤ hiy) := by
    intro e he
    obtain ⟨c, hc, h1, h2⟩ := edge_corners s e he
    exact ⟨corners c hc _ h1, corners c hc _ h2⟩
  rcases out with h | h | h | h
  · right; left
    intro e he k d hk
    have ⟨p, q⟩ := ends e he
    exact (cross_between e.1 e.2 _ k d lox hix (16 * i + a) hk ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩).1 (by omega)
  · right; right
    intro e he k d hk
    have ⟨p, q⟩ := ends e he
    exact (cross_between e.1 e.2 _ k d lox hix (16 * i + a) hk ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩).2 (by omega)
  · left
    intro e he
    have ⟨p, q⟩ := ends e he
    unfold qcross rowY
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · left
    intro e he
    have ⟨p, q⟩ := ends e he
    unfold qcross rowY
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### One shape, then a page -/

theorem blend_none (u colour : Nat) (h : u < 256) : blend u colour 0 = u := by
  unfold blend
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
  omega

theorem paint_size (r : Rule) (s : QShape) (colour w h : Nat) (pic : ByteArray) :
    (paint r s colour w h pic).data.size = pic.data.size := by
  unfold paint
  split
  · rfl
  · rw [blendRows_size]

/-- **Painting one shape changes every pixel as the definition says**, inside
its box and outside it. -/
theorem paint_get (r : Rule) (s : QShape) (colour w h : Nat) (pic : ByteArray)
    (i j : Nat) (u : UInt8) (hi : i < w) (hj : j < h) (hm : pic.data[j * w + i]? = some u) :
    (paint r s colour w h pic).data[j * w + i]?
      = some (blend u.toNat colour (picture r (toShape s) 16 16 i j)).toUInt8 := by
  have untouched : covered r (toShape s) 16 16 i j = 0 →
      u = (blend u.toNat colour (picture r (toShape s) 16 16 i j)).toUInt8 := by
    intro hc
    have : picture r (toShape s) 16 16 i j = 0 := by unfold picture; rw [hc]; rfl
    rw [this, blend_none _ _ u.toNat_lt]
    simp
  unfold paint
  split
  · rename_i hnone
    rw [hm]
    congr 1
    apply untouched
    have empty : ∀ c ∈ s, ∀ q ∈ c, False := by
      intro c hc q hq
      have : q ∈ s.flatMap id := List.mem_flatMap.mpr ⟨c, hc, hq⟩
      rw [hnone] at this
      cases this
    exact outside_box r s i j (256 * i + 256) 0 0 0
      (fun c hc q hq => (empty c hc q hq).elim) (Or.inl (by omega))
  · rename_i q rest _
    have lx := minOf_le Q.x s q.x
    have hx := le_maxOf Q.x s q.x
    have ly := minOf_le Q.y s q.y
    have hy := le_maxOf Q.y s q.y
    have corners : ∀ c ∈ s, ∀ p ∈ c, minOf Q.x s q.x ≤ p.x ∧ p.x ≤ maxOf Q.x s q.x ∧
        minOf Q.y s q.y ≤ p.y ∧ p.y ≤ maxOf Q.y s q.y :=
      fun c hc p hp => ⟨lx.2 c hc p hp, hx.2 c hc p hp, ly.2 c hc p hp, hy.2 c hc p hp⟩
    simp only
    generalize hx0 : hold (minOf Q.x s q.x / 256) w = x0
    generalize hx1 : hold (ceilDiv (maxOf Q.x s q.x) 256) w = x1
    generalize hy0 : hold (minOf Q.y s q.y / 256) h = y0
    generalize hy1 : hold (ceilDiv (maxOf Q.y s q.y) 256) h = y1
    have cx := (ceilDiv_le (maxOf Q.x s q.x) 256 (ceilDiv (maxOf Q.x s q.x) 256) (by omega)).mp
      (Int.le_refl _)
    have cy := (ceilDiv_le (maxOf Q.y s q.y) 256 (ceilDiv (maxOf Q.y s q.y) 256) (by omega)).mp
      (Int.le_refl _)
    unfold hold at hx0 hx1 hy0 hy1
    have x1w : x1 ≤ w := by omega
    have x0w : x0 ≤ w := by omega
    by_cases hbox : x0 ≤ i ∧ i < x0 + (x1 - x0) ∧ y0 ≤ j ∧ j < y0 + (y1 - y0)
    · rw [blendRows_get r (qedges s) colour w x0 (x1 - x0) (y1 - y0) y0 pic i j u hi (by omega) hm,
        ite_eq_left ⟨hbox.2.2.1, hbox.2.2.2, hbox.1, hbox.2.1⟩]
      unfold blended picture
      rw [row_covered r s x0 j (x1 - x0) (i - x0) (by omega)]
      have : (x0 : Int) + ((i - x0 : Nat) : Int) = (i : Int) := by omega
      rw [this]
    · -- outside the box: nothing is written, and nothing is covered
      have zero : covered r (toShape s) 16 16 i j = 0 := by
        refine outside_box r s i j _ _ _ _ corners ?_
        omega
      have kept : (blendRows r (qedges s) colour w x0 (x1 - x0) (y1 - y0) y0 pic).data[j * w + i]?
          = some u := by
        by_cases hx : x0 ≤ x1
        · rw [blendRows_get r (qedges s) colour w x0 (x1 - x0) (y1 - y0) y0 pic i j u hi
            (by omega) hm, ite_eq_right (by omega)]
        · have e : x1 - x0 = 0 := by omega
          have : ∀ k y pic, blendRows r (qedges s) colour w x0 0 k y pic = pic := by
            intro k
            induction k with
            | zero => intros; rfl
            | succ k ih => intro y pic; rw [blendRows, blendRow, ih]
          rw [e, this]; exact hm
      rw [kept]
      congr 1
      exact untouched zero

/-- The page by the definition: white, then each shape over it. -/
def pageGrey (shapes : List Placed) (i j : Nat) : Nat :=
  shapes.foldl (fun g s => (blend g s.grey
    (picture s.rule (toShape s.shape) 16 16 i j)).toUInt8.toNat) 255

/-- **Every pixel of the painted page is the definition's.** -/
theorem paintAll_eq (w h : Nat) (shapes : List Placed) (i j : Nat) (hi : i < w) (hj : j < h) :
    (paintAll w h shapes).data[j * w + i]? = some (pageGrey shapes i j).toUInt8 := by
  have inside : j * w + i < w * h := by
    have := Nat.mul_le_mul_right w (show j + 1 ≤ h by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h w] at this
    omega
  have main : ∀ (l : List Placed) (pic : ByteArray) (u : UInt8), pic.data[j * w + i]? = some u →
      (l.foldl (fun pic s => paint s.rule s.shape s.grey w h pic) pic).data[j * w + i]?
        = some (l.foldl (fun g s => (blend g s.grey
            (picture s.rule (toShape s.shape) 16 16 i j)).toUInt8.toNat) u.toNat).toUInt8 := by
    intro l
    induction l with
    | nil => intro pic u h; simpa using h
    | cons s l ih =>
      intro pic u hu
      exact ih _ _ (paint_get s.rule s.shape s.grey w h pic i j u hi hj hu)
  exact main shapes _ 255 (by simp [inside])

end Paint.Quick
