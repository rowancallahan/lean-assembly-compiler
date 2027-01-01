/-! The painter: what the right picture is, a faster way to get it, and the
proof that both give the same grey.  Lean core only.  Read `PAINT.md` first. -/

namespace Paint

/-! ## The definition -/

/-- A point, in pixel units: x to the right, y down. -/
structure Pt where
  x : Rat
  y : Rat

/-- Closed polygons.  The last point of each joins its first. -/
abbrev Shape := List (List Pt)

def edges (s : Shape) : List (Pt × Pt) :=
  s.flatMap fun c => c.zip (c.drop 1 ++ c.take 1)

/-- Where an edge meets the horizontal line at height `y`, and which way it
goes there (+1 down, -1 up).  An edge has its upper end, not its lower one. -/
def crossing (y : Rat) (e : Pt × Pt) : Option (Rat × Int) :=
  let a := e.1
  let b := e.2
  let x := a.x + (y - a.y) * (b.x - a.x) / (b.y - a.y)
  if a.y ≤ y ∧ y < b.y then some (x, 1)
  else if b.y ≤ y ∧ y < a.y then some (x, -1)
  else none

def crossings (s : Shape) (y : Rat) : List (Rat × Int) :=
  (edges s).filterMap (crossing y)

/-- How often the shape goes around the point: the crossings at or left of it. -/
def winding (s : Shape) (p : Pt) : Int :=
  (((crossings s p.y).filter fun c => c.1 ≤ p.x).map (·.2)).sum

inductive Rule | nonzero | evenodd

def inside : Rule → Int → Bool
  | .nonzero, w => w != 0
  | .evenodd, w => w % 2 != 0

/-- The `a`-th of `n` evenly spread places in the pixel that starts at `i`. -/
def sample (i : Int) (n a : Nat) : Rat :=
  (i : Rat) + ((2 * a + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)

/-- How many of the `nx * ny` sample points of pixel `(i, j)` are in the shape. -/
def covered (r : Rule) (s : Shape) (nx ny : Nat) (i j : Int) : Nat :=
  ((List.range ny).map fun b =>
    (List.range nx).countP fun a =>
      inside r (winding s ⟨sample i nx a, sample j ny b⟩)).sum

/-- `count / total` as one of the greys 0..255, halves up. -/
def grey (count total : Nat) : Nat := (510 * count + total) / (2 * total)

def picture (r : Rule) (s : Shape) (nx ny : Nat) (i j : Int) : Nat :=
  grey (covered r s nx ny i j) (nx * ny)

/-! ## The faster way

On one sample row, each crossing matters only through the first sample at or
right of it.  Sorted by that number, the samples between two of them are all in
or all out, so they are added at once. -/

/-- The first sample of the pixel at or right of `x` (`n` if none). -/
def threshold (i : Int) (n : Nat) (x : Rat) : Nat :=
  min n (-(((1 : Rat) / 2 - (x - (i : Rat)) * (n : Rat)).floor)).toNat

/-- `ts`: thresholds with directions, sorted; `w`: the winding before them;
`prev`: samples already counted; `n`: all samples. -/
def walk (r : Rule) (n : Nat) : List (Nat × Int) → Int → Nat → Nat
  | [], w, prev => if inside r w then n - prev else 0
  | (t, d) :: rest, w, prev =>
    (if inside r w then t - prev else 0) + walk r n rest (w + d) t

def byThreshold (a b : Nat × Int) : Bool := a.1 ≤ b.1

def rowCount (r : Rule) (n : Nat) (i : Int) (cs : List (Rat × Int)) : Nat :=
  walk r n ((cs.map fun c => (threshold i n c.1, c.2)).mergeSort byThreshold) 0 0

def coveredFast (r : Rule) (s : Shape) (nx ny : Nat) (i j : Int) : Nat :=
  ((List.range ny).map fun b => rowCount r nx i (crossings s (sample j ny b))).sum

def pictureFast (r : Rule) (s : Shape) (nx ny : Nat) (i j : Int) : Nat :=
  grey (coveredFast r s nx ny i j) (nx * ny)

/-! ## The proof -/

/-- The winding at sample `a`, from thresholds alone. -/
def windAt (ts : List (Nat × Int)) (a : Nat) : Int :=
  ((ts.filter fun c => c.1 ≤ a).map (·.2)).sum

theorem walk_eq (r : Rule) (n : Nat) (ts : List (Nat × Int)) (w : Int) (prev : Nat)
    (sorted : ts.Pairwise fun a b => a.1 ≤ b.1)
    (bounds : ∀ c ∈ ts, prev ≤ c.1 ∧ c.1 ≤ n) (hp : prev ≤ n) :
    walk r n ts w prev =
      (List.range' prev (n - prev)).countP fun a => inside r (w + windAt ts a) := by
  induction ts generalizing w prev with
  | nil =>
    simp only [walk, windAt, List.filter_nil, List.map_nil, List.sum_nil, Int.add_zero]
    cases h : inside r w <;> simp
  | cons c rest ih =>
    obtain ⟨t, d⟩ := c
    have ⟨h1, h2⟩ := bounds (t, d) (by simp)
    simp only at h1 h2
    rw [List.pairwise_cons] at sorted
    have hsplit : n - prev = (t - prev) + (n - t) := by omega
    have hcat : List.range' prev (n - prev) =
        List.range' prev (t - prev) ++ List.range' t (n - t) := by
      rw [hsplit]
      have : t = prev + (t - prev) := by omega
      conv => rhs; arg 2; rw [this]
      rw [List.range'_append_1]
      congr 1; omega
    rw [hcat, List.countP_append, walk]
    congr 1
    · -- before `t` nothing has been crossed
      have : ∀ a ∈ List.range' prev (t - prev), windAt ((t, d) :: rest) a = 0 := by
        intro a ha
        rw [List.mem_range'_1] at ha
        have : ((t, d) :: rest).filter (fun c => c.1 ≤ a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          have htc : t ≤ c.1 := by
            cases List.mem_cons.mp hc with
            | inl h => subst h; exact Nat.le_refl _
            | inr h => exact sorted.1 c h
          simp only [decide_eq_true_eq]; omega
        simp [windAt, this]
      rw [List.countP_congr (q := fun _ => inside r w)
        (fun a ha => by rw [this a ha, Int.add_zero])]
      cases h : inside r w <;> simp
    · -- from `t` on, this crossing counts
      rw [ih (w + d) t sorted.2
        (fun c hc => ⟨sorted.1 c hc, (bounds c (List.mem_cons_of_mem _ hc)).2⟩) h2]
      apply List.countP_congr
      intro a ha
      rw [List.mem_range'_1] at ha
      have hta : t ≤ a := ha.1
      have : windAt ((t, d) :: rest) a = d + windAt rest a := by
        simp [windAt, hta]
      rw [this, Int.add_assoc]

theorem sum_perm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem windAt_perm {a b : List (Nat × Int)} (h : a.Perm b) (x : Nat) :
    windAt a x = windAt b x :=
  sum_perm ((h.filter fun c => c.1 ≤ x).map (·.2))

theorem threshold_spec (i : Int) (n a : Nat) (x : Rat) (hn : 0 < n) (ha : a < n) :
    x ≤ sample i n a ↔ threshold i n x ≤ a := by
  have hn' : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  -- both sides say: (x - i) * n - 1/2 ≤ a
  have h1 : x ≤ sample i n a ↔ (x - (i : Rat)) * (n : Rat) - 1 / 2 ≤ (a : Rat) := by
    unfold sample
    have hq : ((2 * a + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat) * (n : Rat)
        = (a : Rat) + 1 / 2 := by
      have e1 : ((2 * a + 1 : Nat) : Rat) = 2 * (a : Rat) + 1 := by simp
      have e2 : ((2 * n : Nat) : Rat) = 2 * (n : Rat) := by simp
      rw [e1, e2]
      grind
    generalize ((2 * a + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat) = q at hq ⊢
    constructor
    · intro h
      have := Rat.mul_le_mul_of_nonneg_right (show x - (i : Rat) ≤ q by grind)
        (Rat.le_of_lt hn')
      grind
    · intro h
      have : ¬ q < x - (i : Rat) := by
        intro hlt
        have := Rat.mul_lt_mul_of_pos_right hlt hn'
        grind
      grind
  have h2 : (x - (i : Rat)) * (n : Rat) - 1 / 2 ≤ (a : Rat) ↔
      -(((1 : Rat) / 2 - (x - (i : Rat)) * (n : Rat)).floor) ≤ (a : Int) := by
    have key := @Rat.le_floor_iff (-(a : Int)) ((1 : Rat) / 2 - (x - (i : Rat)) * (n : Rat))
    have e : ((-(a : Int) : Int) : Rat) = -(a : Rat) := by
      rw [Rat.intCast_neg, Rat.intCast_natCast]
    rw [e] at key
    constructor
    · intro h
      have := key.mpr (by grind)
      omega
    · intro h
      have := key.mp (by omega)
      grind
  rw [h1, h2]
  unfold threshold
  omega

theorem rowCount_eq (r : Rule) (n : Nat) (hn : 0 < n) (i : Int) (s : Shape) (y : Rat) :
    rowCount r n i (crossings s y) =
      (List.range n).countP fun a => inside r (winding s ⟨sample i n a, y⟩) := by
  unfold rowCount
  have hp := List.mergeSort_perm
    ((crossings s y).map fun c => (threshold i n c.1, c.2)) byThreshold
  rw [walk_eq]
  · rw [Nat.sub_zero, ← List.range_eq_range']
    apply List.countP_congr
    intro a ha
    rw [List.mem_range] at ha
    have : (0 : Int) + windAt (((crossings s y).map fun c => (threshold i n c.1, c.2)).mergeSort
        byThreshold) a = winding s ⟨sample i n a, y⟩ := by
      rw [Int.zero_add, windAt_perm hp]
      unfold windAt winding
      rw [List.filter_map, List.map_map]
      congr 2
      apply List.filter_congr
      intro c _
      simp only [Function.comp, decide_eq_decide]
      exact (threshold_spec i n a c.1 hn ha).symm
    rw [this]
  · have := List.pairwise_mergeSort (le := byThreshold)
      (fun a b c hab hbc => by simp [byThreshold] at *; omega)
      (fun a b => by simp [byThreshold]; omega)
      ((crossings s y).map fun c => (threshold i n c.1, c.2))
    exact this.imp fun h => by simpa [byThreshold] using h
  · intro c hc
    rw [hp.mem_iff, List.mem_map] at hc
    obtain ⟨d, _, rfl⟩ := hc
    exact ⟨Nat.zero_le _, Nat.min_le_left _ _⟩
  · exact Nat.zero_le _

theorem coveredFast_eq (r : Rule) (s : Shape) (nx ny : Nat) (hx : 0 < nx) (i j : Int) :
    coveredFast r s nx ny i j = covered r s nx ny i j := by
  unfold coveredFast covered
  congr 1
  apply List.map_congr_left
  intro b _
  exact rowCount_eq r nx hx i s _

/-- The two pictures are the same, pixel for pixel. -/
theorem pictureFast_eq (r : Rule) (s : Shape) (nx ny : Nat) (hx : 0 < nx) (i j : Int) :
    pictureFast r s nx ny i j = picture r s nx ny i j := by
  unfold pictureFast picture
  rw [coveredFast_eq r s nx ny hx]

end Paint
