import Quick

/-! `Quick` gives the pictures of `Paint`. -/

namespace Paint.Quick
open Paint

/-! ### Counting -/

theorem countP_split (l : List Nat) (p q s : Nat → Bool)
    (h : ∀ a ∈ l, p a = (q a || s a)) (hd : ∀ a ∈ l, ¬ (q a = true ∧ s a = true)) :
    l.countP p = l.countP q + l.countP s := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := hd x (by simp)
    rw [List.countP_cons, List.countP_cons, List.countP_cons,
      ih (fun a ha => h a (by simp [ha])) (fun a ha => hd a (by simp [ha]))]
    cases hq : q x <;> cases hs : s x <;> simp_all <;> omega

theorem count_between (lo len u v : Nat) :
    (List.range' lo len).countP (fun a => decide (u ≤ a) && decide (a < v))
      = min v (lo + len) - max u lo := by
  induction len with
  | zero => simp; omega
  | succ len ih =>
    rw [List.range'_1_concat, List.countP_append, ih]
    by_cases h : u ≤ lo + len ∧ lo + len < v
    · simp [h.1, h.2]; omega
    · have : (decide (u ≤ lo + len) && decide (lo + len < v)) = false := by
        simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
        omega
      simp only [List.countP_cons, List.countP_nil, this]
      simp; omega

/-! ### Spans into pixels -/

theorem getD_modify (acc : Array Nat) (p i : Nat) (f : Nat → Nat) (h : i < acc.size) :
    (acc.modify p f).getD i 0 = if p = i then f (acc.getD i 0) else acc.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split <;> simp [h]

theorem addPix_size (u v p k : Nat) (acc : Array Nat) : (addPix u v p k acc).size = acc.size := by
  induction k generalizing p acc with
  | zero => rfl
  | succ k ih => rw [addPix, ih, Array.size_modify]

theorem addPix_get (u v p k : Nat) (acc : Array Nat) (i : Nat) (hi : i < acc.size) :
    (addPix u v p k acc).getD i 0
      = acc.getD i 0 + if p ≤ i ∧ i < p + k then min v (16 * i + 16) - max u (16 * i) else 0 := by
  induction k generalizing p acc with
  | zero =>
    have : ¬ (p ≤ i ∧ i < p + 0) := by omega
    rw [addPix, ite_eq_right this, Nat.add_zero]
  | succ k ih =>
    rw [addPix, ih (p + 1) _ (by simpa using hi), getD_modify _ _ _ _ hi]
    by_cases h : p = i
    · subst h
      have h1 : ¬ (p + 1 ≤ p ∧ p < p + 1 + k) := by omega
      have h2 : p ≤ p ∧ p < p + (k + 1) := by omega
      rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_left h2]; omega
    · rw [ite_eq_right h]
      have : (p + 1 ≤ i ∧ i < p + 1 + k) ↔ (p ≤ i ∧ i < p + (k + 1)) := by omega
      simp only [this]

theorem addSpan_size (u v : Nat) (acc : Array Nat) : (addSpan u v acc).size = acc.size :=
  addPix_size ..

theorem addSpan_get (u v : Nat) (acc : Array Nat) (i : Nat) (hi : i < acc.size) :
    (addSpan u v acc).getD i 0
      = acc.getD i 0 + (List.range' (16 * i) 16).countP
          (fun a => decide (u ≤ a) && decide (a < v)) := by
  rw [count_between, addSpan, addPix_get _ _ _ _ _ _ hi]
  split <;> omega

theorem walkAdd_size (r : Rule) (n : Nat) (ts : List (Nat × Int)) (w : Int) (prev : Nat)
    (acc : Array Nat) : (walkAdd r n ts w prev acc).size = acc.size := by
  induction ts generalizing w prev acc with
  | nil => simp only [walkAdd]; split <;> simp [addSpan_size]
  | cons c rest ih =>
    obtain ⟨t, d⟩ := c
    rw [walkAdd, ih]; split <;> simp [addSpan_size]

theorem walkAdd_get (r : Rule) (n : Nat) (ts : List (Nat × Int)) (w : Int) (prev : Nat)
    (acc : Array Nat) (i : Nat) (hi : i < acc.size) (hn : 16 * i + 16 ≤ n)
    (sorted : ts.Pairwise fun a b => a.1 ≤ b.1)
    (bounds : ∀ c ∈ ts, prev ≤ c.1 ∧ c.1 ≤ n) :
    (walkAdd r n ts w prev acc).getD i 0
      = acc.getD i 0 + (List.range' (16 * i) 16).countP
          (fun a => decide (prev ≤ a) && inside r (w + windAt ts a)) := by
  have below : ∀ a ∈ List.range' (16 * i) 16, a < n := by
    intro a ha; rw [List.mem_range'_1] at ha; omega
  induction ts generalizing w prev acc with
  | nil =>
    have e : ∀ a, windAt [] a = 0 := fun a => rfl
    simp only [walkAdd, e, Int.add_zero]
    cases h : inside r w
    · simp
    · rw [ite_eq_left rfl, addSpan_get _ _ _ _ hi]
      congr 1
      apply List.countP_congr
      intro a ha
      simp [below a ha]
  | cons c rest ih =>
    obtain ⟨t, d⟩ := c
    have ⟨h1, h2⟩ := bounds (t, d) (by simp)
    simp only at h1 h2
    rw [List.pairwise_cons] at sorted
    have hacc : (if inside r w then addSpan prev t acc else acc).getD i 0
        = acc.getD i 0 + (List.range' (16 * i) 16).countP
            (fun a => inside r w && (decide (prev ≤ a) && decide (a < t))) := by
      cases h : inside r w
      · simp
      · rw [ite_eq_left rfl, addSpan_get _ _ _ _ hi]; simp
    have hi' : i < (if inside r w then addSpan prev t acc else acc).size := by
      split <;> simpa [addSpan_size] using hi
    have before : ∀ a, a < t → windAt ((t, d) :: rest) a = 0 := by
      intro a ha
      have : ((t, d) :: rest).filter (fun c => c.1 ≤ a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc
        have htc : t ≤ c.1 := by
          cases List.mem_cons.mp hc with
          | inl h => subst h; exact Nat.le_refl _
          | inr h => exact sorted.1 c h
        simp only [decide_eq_true_eq]; omega
      simp [windAt, this]
    have after : ∀ a, t ≤ a → windAt ((t, d) :: rest) a = d + windAt rest a := by
      intro a ha; simp [windAt, ha]
    rw [walkAdd, ih (w + d) t _ hi' sorted.2
      (fun c hc => ⟨sorted.1 c hc, (bounds c (List.mem_cons_of_mem _ hc)).2⟩), hacc,
      Nat.add_assoc]
    congr 1
    refine (countP_split _ _ _ _ ?_ ?_).symm
    · intro a _
      by_cases hat : a < t
      · have h3 : ¬ t ≤ a := by omega
        rw [before a hat, Int.add_zero]
        simp [hat, h3, Bool.and_comm]
      · have h3 : t ≤ a := by omega
        have h4 : prev ≤ a := by omega
        rw [after a h3, ← Int.add_assoc]
        simp [hat, h3, h4]
    · intro a _ ⟨x, y⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at x y
      omega

/-! ### The crossing list -/

theorem insert_perm (c : Nat × Int) (l : List (Nat × Int)) : (insert c l).Perm (c :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons d rest ih =>
    rw [insert]; split
    · exact List.Perm.refl _
    · exact (List.Perm.cons d ih).trans (List.Perm.swap c d rest)

theorem insert_sorted (c : Nat × Int) (l : List (Nat × Int))
    (h : l.Pairwise fun a b => a.1 ≤ b.1) : (insert c l).Pairwise fun a b => a.1 ≤ b.1 := by
  induction l with
  | nil => simp [insert]
  | cons d rest ih =>
    rw [insert]
    rw [List.pairwise_cons] at h
    split
    · rename_i hcd
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr h⟩
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact hcd
      | inr e => exact Nat.le_trans hcd (h.1 x e)
    · rename_i hcd
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih h.2⟩
      cases List.mem_cons.mp ((insert_perm c rest).mem_iff.mp hx) with
      | inl e => subst e; omega
      | inr e => exact h.1 x e

/-- The list `rowList` builds, before sorting. -/
def colOf (x0 : Int) (n : Nat) (c : Int × Int) : Nat × Int := (min n (c.1 - 16 * x0).toNat, c.2)

theorem rowList_perm (x0 : Int) (n : Nat) (Y : Int) (es : List (Q × Q)) :
    (rowList x0 n Y es).Perm ((es.filterMap (qcross Y)).map (colOf x0 n)) := by
  induction es with
  | nil => exact List.Perm.refl _
  | cons e rest ih =>
    rw [rowList, List.filterMap_cons]
    cases h : qcross Y e with
    | none => exact ih
    | some c =>
      obtain ⟨c, d⟩ := c
      exact (insert_perm _ _).trans (List.Perm.cons _ ih)

theorem rowList_sorted (x0 : Int) (n : Nat) (Y : Int) (es : List (Q × Q)) :
    (rowList x0 n Y es).Pairwise fun a b => a.1 ≤ b.1 := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    rw [rowList]
    cases qcross Y e with
    | none => exact ih
    | some c => exact insert_sorted _ _ ih

theorem rowList_bound (x0 : Int) (n : Nat) (Y : Int) (es : List (Q × Q)) :
    ∀ c ∈ rowList x0 n Y es, c.1 ≤ n := by
  intro c hc
  rw [(rowList_perm x0 n Y es).mem_iff, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  exact Nat.min_le_left _ _

/-! ### Whole numbers against rational ones -/

theorem ceilDiv_le (p q c : Int) (hq : 0 < q) : ceilDiv p q ≤ c ↔ p ≤ c * q := by
  have h := @Int.le_ediv_iff_mul_le (-c) (-p) q hq
  have e : -c * q = -(c * q) := Int.neg_mul ..
  unfold ceilDiv
  omega

/-- The height of sample row `b` is the definition's. -/
theorem sample_rowY (j : Int) (b : Nat) : sample j 16 b = (rowY j b : Rat) / 256 := by
  unfold sample rowY
  have e1 : ((2 * b + 1 : Nat) : Rat) = 2 * (b : Rat) + 1 := by simp
  have e2 : ((2 * 16 : Nat) : Rat) = 32 := by simp
  have e3 : ((256 * j + 16 * (b : Int) + 8 : Int) : Rat)
      = 256 * (j : Rat) + 16 * (b : Rat) + 8 := by
    simp [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
  rw [e1, e2, e3]
  grind

theorem cross_le (ax num den c : Int) (x : Rat) (hden : 0 < den)
    (hx : x * (256 * (den : Rat)) = (num : Rat)) (s : Rat)
    (hs : s * 256 = 16 * (c : Rat) + 8) :
    x ≤ s ↔ ceilDiv (num - 8 * den) (16 * den) ≤ c := by
  rw [ceilDiv_le _ _ _ (by omega)]
  have hd : (0 : Rat) < 256 * (den : Rat) := by
    have : (0 : Rat) < (den : Rat) := Rat.intCast_pos.mpr hden
    grind
  have key : num - 8 * den ≤ c * (16 * den) ↔ (num : Rat) ≤ s * (256 * (den : Rat)) := by
    have e : s * (256 * (den : Rat)) = (((16 * c + 8) * den : Int) : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_mul]
      grind
    rw [e, Rat.intCast_le_intCast]
    have : (16 * c + 8) * den = c * (16 * den) + 8 * den := by grind
    omega
  rw [key, ← hx]
  constructor
  · intro h
    exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
  · intro h
    have : ¬ s < x := by
      intro hlt
      have := Rat.mul_lt_mul_of_pos_right hlt hd
      grind
    grind

/-- The definition's crossing of an edge, against the whole-number one. -/
theorem crossing_spec (a b : Q) (Y : Int) :
    (qcross Y (a, b) = none ∧ crossing ((Y : Rat) / 256) (toPt a, toPt b) = none) ∨
    (∃ k d x, qcross Y (a, b) = some (k, d) ∧
      crossing ((Y : Rat) / 256) (toPt a, toPt b) = some (x, d) ∧
      ∀ (c : Int) (s : Rat), s * 256 = 16 * (c : Rat) + 8 → (x ≤ s ↔ k ≤ c)) := by
  have le_iff : ∀ p q : Int, (p : Rat) / 256 ≤ (q : Rat) / 256 ↔ p ≤ q := by
    intro p q
    rw [← @Rat.intCast_le_intCast p q]
    grind
  have lt_iff : ∀ p q : Int, (p : Rat) / 256 < (q : Rat) / 256 ↔ p < q := by
    intro p q
    rw [← @Rat.intCast_lt_intCast p q]
    grind
  -- the crossing point times 256 den is the whole number `num`
  have point : ∀ (_ : b.y - a.y ≠ 0),
      ((a.x : Rat) / 256 + ((Y : Rat) / 256 - (a.y : Rat) / 256)
          * ((b.x : Rat) / 256 - (a.x : Rat) / 256) / ((b.y : Rat) / 256 - (a.y : Rat) / 256))
        * (256 * ((b.y - a.y : Int) : Rat))
      = ((a.x * (b.y - a.y) + (Y - a.y) * (b.x - a.x) : Int) : Rat) := by
    intro hne
    have hne' : (b.y : Rat) - (a.y : Rat) ≠ 0 := by
      intro h
      have : ((b.y - a.y : Int) : Rat) = ((0 : Int) : Rat) := by
        rw [Rat.intCast_sub]; simpa using h
      exact hne (Rat.intCast_inj.mp this)
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub]
    grind
  unfold qcross crossing toPt
  simp only [le_iff, lt_iff]
  by_cases h1 : a.y ≤ Y ∧ Y < b.y
  · right
    rw [ite_eq_left h1, ite_eq_left h1]
    refine ⟨_, _, _, rfl, rfl, fun c s hs => ?_⟩
    exact cross_le a.x _ _ c _ (by omega) (point (by omega)) s hs
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : b.y ≤ Y ∧ Y < a.y
    · right
      rw [ite_eq_left h2, ite_eq_left h2]
      refine ⟨_, _, _, rfl, rfl, fun c s hs => ?_⟩
      refine cross_le a.x _ _ c _ (by omega) ?_ s hs
      rw [Rat.intCast_neg, Rat.intCast_neg, ← point (by omega)]
      grind
    · left
      rw [ite_eq_right h2, ite_eq_right h2]
      exact ⟨rfl, rfl⟩

/-! ### The winding of a sample -/

theorem edges_toShape (s : QShape) :
    edges (toShape s) = (qedges s).map fun e => (toPt e.1, toPt e.2) := by
  unfold edges qedges toShape
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext c
  rw [← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]
  rfl

theorem windAt_cons (c : Nat × Int) (l : List (Nat × Int)) (a : Nat) :
    windAt (c :: l) a = (if c.1 ≤ a then c.2 else 0) + windAt l a := by
  unfold windAt
  rw [List.filter_cons]
  by_cases h : c.1 ≤ a <;> simp [h]

theorem winding_eq (es : List (Q × Q)) (x0 : Int) (n Y : _) (k : Nat) (hk : k < n) (s : Rat)
    (hs : s * 256 = 16 * ((16 * x0 + (k : Int) : Int) : Rat) + 8) :
    windAt ((es.filterMap (qcross Y)).map (colOf x0 n)) k
      = (((((es.map fun e => (toPt e.1, toPt e.2)).filterMap
            (crossing ((Y : Rat) / 256))).filter fun c => c.1 ≤ s).map (·.2))).sum := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    rcases crossing_spec a b Y with ⟨h1, h2⟩ | ⟨c, d, x, h1, h2, h3⟩
    · rw [h1, h2]; exact ih
    · rw [h1, h2]
      have hle : x ≤ s ↔ min n (c - 16 * x0).toNat ≤ k := by
        rw [h3 _ s hs]; omega
      simp only [List.map_cons, windAt_cons, colOf, List.filter_cons]
      by_cases h : x ≤ s
      · rw [ite_eq_left (hle.mp h)]
        simp [h, ih]
      · rw [ite_eq_right (fun h' => h (hle.mpr h'))]
        simp [h, ih]

/-! ### One pixel row -/

/-- The samples of sample row `b` of pixel `i` that are in the shape. -/
def inRow (r : Rule) (s : QShape) (i j : Int) (b : Nat) : Nat :=
  (List.range 16).countP fun a => inside r (winding (toShape s) ⟨sample i 16 a, sample j 16 b⟩)

theorem covered_eq (r : Rule) (s : QShape) (i j : Int) :
    covered r (toShape s) 16 16 i j = ((List.range 16).map (inRow r s i j)).sum := rfl

theorem sample_col (x0 : Int) (p a : Nat) :
    sample (x0 + (p : Int)) 16 a * 256 = 16 * ((16 * x0 + ((16 * p + a : Nat) : Int) : Int) : Rat) + 8 := by
  have e : sample (x0 + (p : Int)) 16 a = (rowY (x0 + (p : Int)) a : Rat) / 256 := sample_rowY _ _
  rw [e]
  unfold rowY
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_add,
    Rat.natCast_mul]
  grind

/-- The winding of sample `a` of pixel `x0 + p`, from the sorted list. -/
theorem winding_row (s : QShape) (es : List (Q × Q)) (x0 j : Int) (bw p a b : Nat)
    (hp : p < bw) (ha : a < 16)
    (hes : es.filterMap (qcross (rowY j b)) = (qedges s).filterMap (qcross (rowY j b))) :
    windAt (rowList x0 (16 * bw) (rowY j b) es) (16 * p + a)
      = winding (toShape s) ⟨sample (x0 + p) 16 a, sample j 16 b⟩ := by
  rw [windAt_perm (rowList_perm ..), hes,
    winding_eq _ x0 (16 * bw) _ (16 * p + a) (by omega) _ (sample_col x0 p a)]
  unfold winding crossings
  rw [edges_toShape, sample_rowY j b]

theorem range_shift (p : Nat) (f : Nat → Bool) :
    (List.range' (16 * p) 16).countP f = (List.range 16).countP (fun a => f (16 * p + a)) := by
  rw [List.range'_eq_map_range, List.countP_map]
  rfl

theorem pixelRow_get (r : Rule) (s : QShape) (es : List (Q × Q)) (x0 j : Int) (bw p : Nat)
    (hp : p < bw)
    (hes : ∀ b, b < 16 →
      es.filterMap (qcross (rowY j b)) = (qedges s).filterMap (qcross (rowY j b))) :
    (pixelRow r es x0 bw j).getD p 0 = covered r (toShape s) 16 16 (x0 + p) j := by
  rw [covered_eq]
  unfold pixelRow
  have main : ∀ (bs : List Nat) (acc : Array Nat), acc.size = bw → (∀ b ∈ bs, b < 16) →
      (bs.foldl (fun acc b => walkAdd r (16 * bw) (rowList x0 (16 * bw) (rowY j b) es) 0 0 acc)
        acc).getD p 0 = acc.getD p 0 + (bs.map (inRow r s (x0 + p) j)).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      intro acc hsize hb
      have hb16 := hb b (by simp)
      rw [List.foldl_cons, ih _ (by rw [walkAdd_size]; exact hsize)
        (fun x hx => hb x (by simp [hx])),
        walkAdd_get r _ _ _ _ _ p (by omega) (by omega) (rowList_sorted ..)
          (fun c hc => ⟨Nat.zero_le _, rowList_bound _ _ _ _ c hc⟩),
        List.map_cons, List.sum_cons, Nat.add_assoc]
      congr 2
      unfold inRow
      rw [range_shift]
      apply List.countP_congr
      intro a ha
      rw [List.mem_range] at ha
      rw [winding_row s es x0 j bw p a b hp ha (hes b hb16), Int.zero_add]
      simp
  rw [main _ _ (by simp) (fun b hb => List.mem_range.mp hb)]
  simp [Array.getD_eq_getD_getElem?, hp]

/-- Edges that do not reach into the row do not cross its sample rows. -/
theorem active_eq (es : List (Q × Q)) (j : Int) (b : Nat) (hb : b < 16) :
    (active es j).filterMap (qcross (rowY j b)) = es.filterMap (qcross (rowY j b)) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    unfold active at ih ⊢
    rw [List.filter_cons]
    split
    · rw [List.filterMap_cons, List.filterMap_cons, ih]
    · rename_i h
      have : qcross (rowY j b) e = none := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        unfold qcross rowY
        simp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [List.filterMap_cons, this, ih]

theorem row_covered (r : Rule) (s : QShape) (x0 j : Int) (bw p : Nat) (hp : p < bw) :
    (pixelRow r (active (qedges s) j) x0 bw j).getD p 0
      = covered r (toShape s) 16 16 (x0 + p) j :=
  pixelRow_get r s _ x0 j bw p hp fun b hb => active_eq _ _ b hb

/-! ### The whole picture -/

theorem rows_get {α} (f : Nat → Nat → α) (w h i j : Nat) (hi : i < w) (hj : j < h) :
    ((List.range h).flatMap fun j => (List.range w).map (f j))[j * w + i]? = some (f j i) := by
  induction h with
  | zero => omega
  | succ h ih =>
    have len : ((List.range h).flatMap fun j => (List.range w).map (f j)).length = h * w := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate_nat]
    rw [List.range_succ, List.flatMap_append]
    by_cases hlt : j < h
    · have : j * w + i < h * w := by
        have := Nat.mul_le_mul_right w (show j + 1 ≤ h by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      rw [List.getElem?_append_left (by omega)]
      exact ih hlt
    · have e : j = h := by omega
      subst e
      rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
      simp [hi]

theorem render_size (r : Rule) (s : QShape) (w h : Nat) : (render r s w h).size = w * h := by
  simp [render, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

/-- **Every pixel of `render` is the definition's.** -/
theorem render_eq (r : Rule) (s : QShape) (w h i j : Nat) (hi : i < w) (hj : j < h) :
    (render r s w h)[j * w + i]? = some (picture r (toShape s) 16 16 i j).toUInt8 := by
  unfold render
  rw [List.getElem?_toArray, rows_get _ _ _ _ _ hi hj]
  have := row_covered r s 0 j w i hi
  rw [Int.zero_add] at this
  rw [this]
  rfl

end Paint.Quick
