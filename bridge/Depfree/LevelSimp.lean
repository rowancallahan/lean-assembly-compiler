import Depfree.LevelSubst

/-! DEPFREE M1: `Level.simplify` on the arena.

Like `z3`, the result is built in a second arena `d`; `o[k]` is the `d`-node of `simplify (node k)` or `U`.
`combining x y` (on `d`-nodes): `y4` peels the common `succ`s, the base case applies `combining`'s zero / `max`
rules, `y5` re-wraps the peeled `succ`s.
Overflow guard: a node met when `d` already has `2^60` nodes gets `U` (so every index computation stays exact). -/

set_option linter.unusedVariables false

-- nk:begin
def y4 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 × UInt64 × UInt64
  | 0, d, x, y, c => (18446744073709551615, y, c)
  | n + 1, d, x, y, c =>
    if bget d (3 * x) == 1 then
      (if bget d (3 * y) == 1 then y4 n d (bget d (3 * x + 1)) (bget d (3 * y + 1)) (c + 1) else (x, y, c))
    else (x, y, c)

def y5 : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf × UInt64 × UInt64
  | 0, d, x, c, u => (d, 18446744073709551615, u)
  | n + 1, d, x, c, u =>
    if c == 0 then (d, x, u) else y5 n (bpush (bpush (bpush d 1) x) 0) u (c - 1) (u + 1)

def g6 (d : Buf) (x y u : UInt64) : Buf × UInt64 × UInt64 :=
  let (f, q) := y4 4294967296 d x y 0;
  let (g, c) := q;
  if f == 18446744073709551615 then (d, 18446744073709551615, u) else
  if bget d (3 * f) == 0 then y5 4294967296 d g c u else
  if bget d (3 * g) == 0 then y5 4294967296 d f c u else
  y5 4294967296 (bpush (bpush (bpush d 2) f) g) u c (u + 1)

def z6 : Nat → Buf → Buf → Buf → UInt64 → UInt64 → Buf × Buf
  | 0, s, o, d, u, p => (o, d)
  | n + 1, s, o, d, u, p =>
    if p < bsize s then
      if u < 1152921504606846976 then
      let t := bget s p;
      let c := bget o (bget s (p + 1));
      let h := bget o (bget s (p + 2));
      if t == 0 then z6 n s (bpush o u) (bpush (bpush (bpush d 0) 0) 0) (u + 1) (p + 3) else
      if t == 4 then z6 n s (bpush o u) (bpush (bpush (bpush d 4) (bget s (p + 1))) 0) (u + 1) (p + 3) else
      if c == 18446744073709551615 then z6 n s (bpush o c) d u (p + 3) else
      if t == 1 then z6 n s (bpush o u) (bpush (bpush (bpush d 1) c) 0) (u + 1) (p + 3) else
      if h == 18446744073709551615 then z6 n s (bpush o h) d u (p + 3) else
      if t == 2 then (let (f, q) := g6 d c h u; let (g, v) := q; z6 n s (bpush o g) f v (p + 3)) else
      if bget d (3 * c) == 0 then z6 n s (bpush o h) d u (p + 3) else
      if bget d (3 * c) == 1 then
        (if bget d (3 * bget d (3 * c + 1)) == 0 then z6 n s (bpush o h) d u (p + 3) else
          if bget d (3 * h) == 0 then z6 n s (bpush o h) d u (p + 3) else
          if bget d (3 * h) == 1 then (let (f, q) := g6 d c h u; let (g, v) := q; z6 n s (bpush o g) f v (p + 3)) else
          z6 n s (bpush o u) (bpush (bpush (bpush d 3) c) h) (u + 1) (p + 3))
      else
        (if bget d (3 * h) == 0 then z6 n s (bpush o h) d u (p + 3) else
          if bget d (3 * h) == 1 then (let (f, q) := g6 d c h u; let (g, v) := q; z6 n s (bpush o g) f v (p + 3)) else
          z6 n s (bpush o u) (bpush (bpush (bpush d 3) c) h) (u + 1) (p + 3))
      else z6 n s (bpush o 18446744073709551615) d u (p + 3)
    else (o, d)
-- nk:end

namespace Depfree
open ConLeche

/-! ### level-side facts -/

def succPow : Nat → Level → Level
  | 0, l => l
  | m + 1, l => .succ (succPow m l)

theorem comb_succPow (a b : Level) : ∀ m, Level.combining (succPow m a) (succPow m b) =
    succPow m (Level.combining a b)
  | 0 => rfl
  | m + 1 => by simp only [succPow, Level.combining, comb_succPow a b m]

def IsSucc : Level → Prop
  | .succ _ => True
  | _ => False

theorem comb_base (a b : Level) (h : ¬ (IsSucc a ∧ IsSucc b)) :
    Level.combining a b = if a = .zero then b else if b = .zero then a else .max a b := by
  cases a <;> cases b <;> simp_all [Level.combining, IsSucc]

/-! ### reading nodes of `d` by `UInt64` index -/

def tagOf : Level → UInt64
  | .zero => 0
  | .succ _ => 1
  | .max _ _ => 2
  | .imax _ _ => 3
  | .param _ => 4

theorem mul3 {x : UInt64} (h : 3 * x.toNat + 3 ≤ 2 ^ 64) : (3 * x).toNat = 3 * x.toNat := by
  simp [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega : 3 * x.toNat < 2 ^ 64)]

theorem mul3p1 {x : UInt64} (h : 3 * x.toNat + 3 ≤ 2 ^ 64) : (3 * x + 1).toNat = 3 * x.toNat + 1 := by
  simp [UInt64.toNat_add, mul3 h, Nat.mod_eq_of_lt (by omega : 3 * x.toNat + 1 < 2 ^ 64)]

theorem rd_tag {nms : List Name} {d : Buf} {x : UInt64} {l : Level} (h : LvIn nms d x.toNat l)
    (hd : d.length < 2 ^ 64) : bget d (3 * x) = tagOf l := by
  have h2 := h.2
  have e : (bget d (3 * x)).toNat = w d (3 * x.toNat) := by simp [bget, w, mul3 (by omega : 3 * x.toNat + 3 ≤ 2 ^ 64)]
  apply UInt64.toNat_inj.mp
  rw [e]
  cases h.1 <;> simp_all [tagOf]

theorem tagOf_zero {l : Level} (h : tagOf l = 0) : l = .zero := by cases l <;> simp_all [tagOf] <;> contradiction
theorem tagOf_succ {l : Level} (h : tagOf l = 1) : ∃ l', l = .succ l' := by
  cases l <;> simp_all [tagOf] <;> contradiction

/-- the child of a `succ` node -/
theorem rd_succ {nms : List Name} {d : Buf} {x : UInt64} {l : Level} (h : LvIn nms d x.toNat (.succ l))
    (hd : d.length < 2 ^ 64) : LvIn nms d (bget d (3 * x + 1)).toNat l := by
  have h2 := h.2
  have e : (bget d (3 * x + 1)).toNat = w d (3 * x.toNat + 1) := by
    simp [bget, w, mul3p1 (by omega : 3 * x.toNat + 3 ≤ 2 ^ 64)]
  rw [e]
  cases h.1 with
  | succ _ hc d1 => exact ⟨d1, by omega⟩

theorem isSucc_iff {l : Level} : IsSucc l ↔ tagOf l = 1 := by cases l <;> simp [IsSucc, tagOf]

theorem succPow_succ (l : Level) : ∀ m, succPow m (.succ l) = succPow (m + 1) l
  | 0 => rfl
  | m + 1 => by simp only [succPow, succPow_succ l m]

/-! ### the peel loop `y4` -/

theorem y4_ok {nms : List Name} {d : Buf} (hd : d.length < 2 ^ 64) :
    ∀ n (x y c : UInt64) (a b : Level), LvIn nms d x.toNat a → LvIn nms d y.toNat b → c.toNat + n < 2 ^ 64 →
      (y4 n d x y c).1 = U ∨ ∃ m a' b', a = succPow m a' ∧ b = succPow m b' ∧ ¬ (IsSucc a' ∧ IsSucc b') ∧
        LvIn nms d (y4 n d x y c).1.toNat a' ∧ LvIn nms d (y4 n d x y c).2.1.toNat b' ∧
        (y4 n d x y c).2.2.toNat = c.toNat + m := by
  intro n
  induction n with
  | zero => intro x y c a b _ _ _; left; rfl
  | succ n ih =>
    intro x y c a b ha hb hc
    have ta := rd_tag ha hd
    have tb := rd_tag hb hd
    simp only [y4]
    by_cases h1 : tagOf a = 1
    · obtain ⟨a1, rfl⟩ := tagOf_succ h1
      by_cases h2 : tagOf b = 1
      · obtain ⟨b1, rfl⟩ := tagOf_succ h2
        simp only [ta, tb, tagOf, beq_self_eq_true, ↓reduceIte]
        have hc1 : (c + 1).toNat = c.toNat + 1 := by
          simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : c.toNat + 1 < 2 ^ 64)]
        rcases ih _ _ (c + 1) a1 b1 (rd_succ ha hd) (rd_succ hb hd) (by omega) with h | ⟨m, a', b', e1, e2, e3, e4, e5, e6⟩
        · left; exact h
        · right
          refine ⟨m + 1, a', b', by rw [e1]; rfl, by rw [e2]; rfl, e3, e4, e5, by rw [e6, hc1]; omega⟩
      · have : (bget d (3 * y) == 1) = false := by rw [tb]; simpa using h2
        simp only [ta, tagOf, beq_self_eq_true, ↓reduceIte, this, Bool.false_eq_true]
        right; exact ⟨0, .succ a1, b, rfl, rfl, fun h => h2 (isSucc_iff.mp h.2), ha, hb, by simp⟩
    · have : (bget d (3 * x) == 1) = false := by rw [ta]; simpa using h1
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      right; exact ⟨0, a, b, rfl, rfl, fun h => h1 (isSucc_iff.mp h.1), ha, hb, by simp⟩

/-! ### the wrap loop `y5` -/

theorem y5_ok {nms : List Name} :
    ∀ n (d : Buf) (x c u : UInt64) (l : Level), LvIn nms d x.toNat l → d.length = 3 * u.toNat →
      u.toNat + n < 2 ^ 62 →
      (∃ ext, (y5 n d x c u).1 = d ++ ext) ∧ (y5 n d x c u).1.length = 3 * (y5 n d x c u).2.2.toNat ∧
        (y5 n d x c u).2.2.toNat ≤ u.toNat + n ∧
        ((y5 n d x c u).2.1 = U ∨ LvIn nms (y5 n d x c u).1 (y5 n d x c u).2.1.toNat (succPow c.toNat l)) := by
  intro n
  induction n with
  | zero => intro d x c u l _ hd _; exact ⟨⟨[], by simp [y5]⟩, hd, by simp [y5], Or.inl rfl⟩
  | succ n ih =>
    intro d x c u l hx hd hu
    simp only [y5]
    by_cases h0 : c = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨⟨[], by simp⟩, hd, by omega, Or.inr hx⟩
    · have hne : (c == 0) = false := by simpa using h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, bpush3]
      have hu1 : (u + 1).toNat = u.toNat + 1 := by
        simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : u.toNat + 1 < 2 ^ 64)]
      have hc1 : (c - 1).toNat + 1 = c.toNat := by
        have hne : c.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by simpa using h))
        have hle : (1 : UInt64) ≤ c := by rw [UInt64.le_iff_toNat_le]; simp; omega
        rw [UInt64.toNat_sub_of_le _ _ hle]; simp; omega
      obtain ⟨w0, w1, -⟩ := w_new hd 1 x 0
      have node : LvIn nms (d ++ [1, x, 0]) u.toNat (.succ l) :=
        ⟨.succ (by rw [w0]; rfl) (by rw [w1]; exact LvIn.lt hd hx) (by rw [w1]; exact (hx.mono _).1),
          by simp; omega⟩
      obtain ⟨⟨ext, he⟩, hl, hb, hr⟩ := ih (d ++ [1, x, 0]) u (c - 1) (u + 1) (.succ l) node
        (by simp [hd, hu1]; omega) (by omega)
      refine ⟨⟨[1, x, 0] ++ ext, by rw [he, List.append_assoc]⟩, hl, by omega, ?_⟩
      rw [succPow_succ, hc1] at hr; exact hr

/-! ### `combining` on the arena -/

/-- what `g6` returns: `d` extended, its node count, and the top node (or `U`) -/
def CombOk (nms : List Name) (d : Buf) (u : UInt64) (lv : Level) (r : Buf × UInt64 × UInt64) : Prop :=
  (∃ ext, r.1 = d ++ ext) ∧ r.1.length = 3 * r.2.2.toNat ∧ r.2.2.toNat ≤ u.toNat + 4294967297 ∧
    (r.2.1 = U ∨ LvIn nms r.1 r.2.1.toNat lv)

theorem g6_ok {nms : List Name} {d : Buf} {x y u : UInt64} {a b : Level}
    (ha : LvIn nms d x.toNat a) (hb : LvIn nms d y.toNat b) (hd : d.length = 3 * u.toNat)
    (hu : u.toNat < 2 ^ 61) : CombOk nms d u (Level.combining a b) (g6 d x y u) := by
  have hd64 : d.length < 2 ^ 64 := by omega
  simp only [g6]
  have pk := y4_ok hd64 4294967296 x y 0 a b ha hb (by simp)
  generalize y4 4294967296 d x y 0 = r4 at pk
  obtain ⟨f, g, c⟩ := r4
  simp only at pk ⊢
  by_cases hfU : f = U
  · simp only [show (f == 18446744073709551615) = true by simp [hfU, U], ↓reduceIte]
    exact ⟨⟨[], by simp⟩, hd, show u.toNat ≤ _ by omega, Or.inl rfl⟩
  have hfU' : (f == 18446744073709551615) = false := by simpa [U] using hfU
  simp only [hfU', Bool.false_eq_true, ↓reduceIte]
  rcases pk with h | ⟨m, a', b', rfl, rfl, hns, hf, hg, hc⟩
  · exact absurd h hfU
  simp only [UInt64.toNat_zero, Nat.zero_add] at hc
  rw [comb_succPow, comb_base a' b' hns]
  have tf := rd_tag hf hd64
  have tg := rd_tag hg hd64
  have wrap := fun (d' : Buf) (z u' : UInt64) (lv : Level) (hz : LvIn nms d' z.toNat lv)
      (hd' : d'.length = 3 * u'.toNat) (hu' : u'.toNat + 4294967296 < 2 ^ 62) =>
    y5_ok 4294967296 d' z c u' lv hz hd' hu'
  by_cases h0 : tagOf a' = 0
  · have := tagOf_zero h0; subst this
    simp only [tf, tagOf, beq_self_eq_true, ↓reduceIte]
    obtain ⟨e1, e2, e3, e4⟩ := wrap d g u b' hg hd (by omega)
    exact ⟨e1, e2, by omega, by rw [← hc]; exact e4⟩
  have hf0 : (bget d (3 * f) == 0) = false := by rw [tf]; simpa using h0
  have ha0 : a' ≠ .zero := by intro h; subst h; exact h0 rfl
  simp only [hf0, Bool.false_eq_true, ↓reduceIte, ha0]
  by_cases h0' : tagOf b' = 0
  · have := tagOf_zero h0'; subst this
    simp only [tg, tagOf, beq_self_eq_true, ↓reduceIte]
    obtain ⟨e1, e2, e3, e4⟩ := wrap d f u a' hf hd (by omega)
    exact ⟨e1, e2, by omega, by rw [← hc]; exact e4⟩
  have hg0 : (bget d (3 * g) == 0) = false := by rw [tg]; simpa using h0'
  have hb0 : b' ≠ .zero := by intro h; subst h; exact h0' rfl
  simp only [hg0, Bool.false_eq_true, ↓reduceIte, hb0, bpush3]
  have hu1 : (u + 1).toNat = u.toNat + 1 := by
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : u.toNat + 1 < 2 ^ 64)]
  obtain ⟨w0, w1, w2⟩ := w_new hd 2 f g
  have node : LvIn nms (d ++ [2, f, g]) u.toNat (.max a' b') :=
    ⟨.max (by rw [w0]; rfl) (by rw [w1]; exact LvIn.lt hd hf) (by rw [w2]; exact LvIn.lt hd hg)
      (by rw [w1]; exact (hf.mono _).1) (by rw [w2]; exact (hg.mono _).1), by simp; omega⟩
  obtain ⟨⟨ext, he⟩, e2, e3, e4⟩ := wrap _ u (u + 1) _ node (by simp [hd, hu1]; omega) (by omega)
  exact ⟨⟨[2, f, g] ++ ext, by rw [he, List.append_assoc]⟩, e2, by omega, by rw [← hc]; exact e4⟩

/-! ### shapes (no node validity needed) -/

def Grows (d : Buf) (u : UInt64) (B : Nat) (r : Buf × UInt64 × UInt64) : Prop :=
  (∃ ext, r.1 = d ++ ext) ∧ r.1.length = 3 * r.2.2.toNat ∧ r.2.2.toNat ≤ u.toNat + B

theorem y5_shape : ∀ n (d : Buf) (x c u : UInt64), d.length = 3 * u.toNat → u.toNat + n < 2 ^ 62 →
    Grows d u n (y5 n d x c u) := by
  intro n
  induction n with
  | zero => intro d x c u hd _; exact ⟨⟨[], by simp [y5]⟩, hd, by simp [y5]⟩
  | succ n ih =>
    intro d x c u hd hu
    simp only [y5]
    split
    · exact ⟨⟨[], by simp⟩, hd, by simp⟩
    · simp only [bpush3]
      have hu1 : (u + 1).toNat = u.toNat + 1 := by
        simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : u.toNat + 1 < 2 ^ 64)]
      obtain ⟨⟨ext, he⟩, e2, e3⟩ := ih (d ++ [1, x, 0]) u (c - 1) (u + 1) (by simp [hd, hu1]; omega) (by omega)
      exact ⟨⟨[1, x, 0] ++ ext, by rw [he, List.append_assoc]⟩, e2, by omega⟩

theorem g6_shape {d : Buf} {x y u : UInt64} (hd : d.length = 3 * u.toNat) (hu : u.toNat < 2 ^ 61) :
    Grows d u 4294967297 (g6 d x y u) := by
  simp only [g6]
  generalize y4 4294967296 d x y 0 = r4
  obtain ⟨f, g, c⟩ := r4
  simp only
  have hu1 : (u + 1).toNat = u.toNat + 1 := by
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : u.toNat + 1 < 2 ^ 64)]
  split
  · exact ⟨⟨[], by simp⟩, hd, show u.toNat ≤ _ by omega⟩
  split
  · obtain ⟨e1, e2, e3⟩ := y5_shape 4294967296 d g c u hd (by omega); exact ⟨e1, e2, by omega⟩
  split
  · obtain ⟨e1, e2, e3⟩ := y5_shape 4294967296 d f c u hd (by omega); exact ⟨e1, e2, by omega⟩
  · simp only [bpush3]
    obtain ⟨⟨ext, he⟩, e2, e3⟩ := y5_shape 4294967296 (d ++ [2, f, g]) u c (u + 1) (by simp [hd, hu1]; omega)
      (by omega)
    exact ⟨⟨[2, f, g] ++ ext, by rw [he, List.append_assoc]⟩, e2, by omega⟩

/-! ### the table loop `z6` -/

def F6 (s : Buf) (st : Buf × Buf × UInt64) (p : UInt64) : Buf × Buf × UInt64 :=
  let o := st.1; let d := st.2.1; let u := st.2.2
  if u < 1152921504606846976 then
  let t := bget s p
  let c := bget o (bget s (p + 1))
  let h := bget o (bget s (p + 2))
  if t == 0 then (bpush o u, bpush (bpush (bpush d 0) 0) 0, u + 1) else
  if t == 4 then (bpush o u, bpush (bpush (bpush d 4) (bget s (p + 1))) 0, u + 1) else
  if c == 18446744073709551615 then (bpush o c, d, u) else
  if t == 1 then (bpush o u, bpush (bpush (bpush d 1) c) 0, u + 1) else
  if h == 18446744073709551615 then (bpush o h, d, u) else
  if t == 2 then (bpush o (g6 d c h u).2.1, (g6 d c h u).1, (g6 d c h u).2.2) else
  if bget d (3 * c) == 0 then (bpush o h, d, u) else
  if bget d (3 * c) == 1 then
    (if bget d (3 * bget d (3 * c + 1)) == 0 then (bpush o h, d, u) else
      if bget d (3 * h) == 0 then (bpush o h, d, u) else
      if bget d (3 * h) == 1 then (bpush o (g6 d c h u).2.1, (g6 d c h u).1, (g6 d c h u).2.2) else
      (bpush o u, bpush (bpush (bpush d 3) c) h, u + 1))
  else
    (if bget d (3 * h) == 0 then (bpush o h, d, u) else
      if bget d (3 * h) == 1 then (bpush o (g6 d c h u).2.1, (g6 d c h u).1, (g6 d c h u).2.2) else
      (bpush o u, bpush (bpush (bpush d 3) c) h, u + 1))
  else (bpush o 18446744073709551615, d, u)

set_option hygiene false in
/-- resolve one `if` on both sides of the `z6_eq` goal; the `then` side is a leaf closed by `ih` -/
local macro "both " c:term : tactic =>
  `(tactic| (by_cases hb : $c
             · rw [iteT hb, iteT hb]; rw [ih]
             rw [iteF hb, iteF hb]))

theorem z6_eq (s : Buf) : ∀ n o d u p,
    z6 n s o d u p = ((tabS s (F6 s) n (o, d, u) p).1, (tabS s (F6 s) n (o, d, u) p).2.1) := by
  intro n; induction n with
  | zero => intro o d u p; rfl
  | succ n ih =>
    intro o d u p
    rw [z6, tabS]
    by_cases hp : p < bsize s
    · rw [iteT hp, iteT hp]
      by_cases hu : u < 1152921504606846976
      · rw [iteT hu, F6]
        dsimp only
        rw [iteT hu]
        generalize bget s p = t
        generalize bget o (bget s (p + 1)) = c
        generalize bget o (bget s (p + 2)) = h
        generalize g6 d c h u = r
        both (t == 0) = true
        both (t == 4) = true
        both (c == 18446744073709551615) = true
        both (t == 1) = true
        both (h == 18446744073709551615) = true
        both (t == 2) = true
        both (bget d (3 * c) == 0) = true
        by_cases b8 : (bget d (3 * c) == 1) = true
        · rw [iteT b8, iteT b8]
          both (bget d (3 * bget d (3 * c + 1)) == 0) = true
          both (bget d (3 * h) == 0) = true
          both (bget d (3 * h) == 1) = true
          rw [ih]
        · rw [iteF b8, iteF b8]
          both (bget d (3 * h) == 0) = true
          both (bget d (3 * h) == 1) = true
          rw [ih]
      · rw [iteF hu, F6]; dsimp only; rw [iteF hu, ih]
    · rw [iteF hp, iteF hp]

theorem ite_P {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (ha : P a) (hb : P b) :
    P (if c then a else b) := by by_cases h : c <;> simp [h, ha, hb]

theorem ite_P' {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (ha : c → P a) (hb : ¬c → P b) :
    P (if c then a else b) := by by_cases h : c <;> simp [h, ha, hb]

/-- the shape of one `z6` step from `(o, d, u)` -/
def ShapeQ (o d : Buf) (st : Buf × Buf × UInt64) : Prop :=
  (∃ e, st.1 = o ++ [e]) ∧ (∃ ext, st.2.1 = d ++ ext) ∧ st.2.1.length = 3 * st.2.2.toNat ∧ st.2.2.toNat < 2 ^ 61

/-- one step of `z6`: one entry pushed, `d` extended by whole nodes, the node count stays `< 2^61` -/
theorem F6_shape {s o d : Buf} {u p : UInt64} (hd : d.length = 3 * u.toNat) (hu : u.toNat < 2 ^ 61) :
    ShapeQ o d (F6 s (o, d, u) p) := by
  rw [F6]; dsimp only
  refine ite_P' (P := ShapeQ o d) (fun hg => ?_) (fun _ => ⟨⟨_, rfl⟩, ⟨[], by simp⟩, hd, hu⟩)
  have hg' : u.toNat < 1152921504606846976 := by simpa [UInt64.lt_iff_toNat_lt] using hg
  have hu1 : (u + 1).toNat = u.toNat + 1 := by
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : u.toNat + 1 < 2 ^ 64)]
  generalize bget s p = t
  generalize bget o (bget s (p + 1)) = c
  generalize bget o (bget s (p + 2)) = h
  have gs := g6_shape (x := c) (y := h) hd hu
  generalize g6 d c h u = r at gs
  obtain ⟨⟨ext, he⟩, gl, gb⟩ := gs
  repeat' apply ite_P (P := ShapeQ o d)
  all_goals first
    | exact ⟨⟨_, rfl⟩, ⟨[], by simp⟩, hd, hu⟩
    | exact ⟨⟨_, rfl⟩, ⟨_, bpush3 _ _ _ _⟩, by simp [bpush, hd, hu1]; omega, by simp only [hu1]; omega⟩
    | exact ⟨⟨_, rfl⟩, ⟨ext, he⟩, gl, by simp only; omega⟩

/-! ### `simplify` at `imax`, case by case -/

theorem simp_imax_eq (a b : Level) (h : Level.simplify a = .zero ∨ Level.simplify a = .succ .zero) :
    Level.simplify (.imax a b) = Level.simplify b := by
  rcases h with h | h <;> simp [Level.simplify, h]

theorem simp_imax_z (a b : Level) (h0 : Level.simplify a ≠ .zero) (h1 : Level.simplify a ≠ .succ .zero)
    (hb : Level.simplify b = .zero) : Level.simplify (.imax a b) = .zero := by
  simp [Level.simplify, h0, h1, hb]

theorem simp_imax_s (a b : Level) (h0 : Level.simplify a ≠ .zero) (h1 : Level.simplify a ≠ .succ .zero)
    {x : Level} (hb : Level.simplify b = .succ x) :
    Level.simplify (.imax a b) = Level.combining (Level.simplify a) (Level.simplify b) := by
  simp [Level.simplify, h0, h1, hb]

theorem simp_imax_o (a b : Level) (h0 : Level.simplify a ≠ .zero) (h1 : Level.simplify a ≠ .succ .zero)
    (hb0 : Level.simplify b ≠ .zero) (hbs : ¬ IsSucc (Level.simplify b)) :
    Level.simplify (.imax a b) = .imax (Level.simplify a) (Level.simplify b) := by
  have e : ∀ r, Level.simplify b = r → Level.simplify (.imax a b) = .imax (Level.simplify a) r := by
    intro r hr
    cases r <;> simp_all [Level.simplify, IsSucc]
  exact e _ rfl

/-! ### the new entry -/

def I6 (nms : List Name) (s : Buf) (k : Nat) (st : Buf × Buf × UInt64) : Prop :=
  st.1.length = k ∧ 3 * k ≤ s.length + 3 ∧ st.2.1.length = 3 * st.2.2.toNat ∧ st.2.2.toNat < 2 ^ 61 ∧
  ∀ j l, j < k → LvAt nms s j l → st.1.getD j 0 = U ∨ LvIn nms st.2.1 (st.1.getD j 0).toNat l.simplify

/-- the `imax` tail: the tests on the simplified right side -/
theorem imaxR {nms : List Name} {o d : Buf} {u c h : UInt64} {k : Nat} {l1 l2 : Level}
    (ho : o.length = k) (hd : d.length = 3 * u.toNat) (hu : u.toNat < 2 ^ 61)
    (hin1 : LvIn nms d c.toNat l1.simplify) (hin2 : LvIn nms d h.toNat l2.simplify)
    (h0 : l1.simplify ≠ .zero) (h1 : l1.simplify ≠ .succ .zero) :
    (if (bget d (3 * h) == 0) = true then (bpush o h, d, u) else
      if (bget d (3 * h) == 1) = true then (bpush o (g6 d c h u).2.1, (g6 d c h u).1, (g6 d c h u).2.2) else
      (bpush o u, bpush (bpush (bpush d 3) c) h, u + 1)).1.getD k 0 = U ∨
    LvIn nms (if (bget d (3 * h) == 0) = true then (bpush o h, d, u) else
      if (bget d (3 * h) == 1) = true then (bpush o (g6 d c h u).2.1, (g6 d c h u).1, (g6 d c h u).2.2) else
      (bpush o u, bpush (bpush (bpush d 3) c) h, u + 1)).2.1
      ((if (bget d (3 * h) == 0) = true then (bpush o h, d, u) else
      if (bget d (3 * h) == 1) = true then (bpush o (g6 d c h u).2.1, (g6 d c h u).1, (g6 d c h u).2.2) else
      (bpush o u, bpush (bpush (bpush d 3) c) h, u + 1)).1.getD k 0).toNat (Level.imax l1 l2).simplify := by
  have hd64 : d.length < 2 ^ 64 := by omega
  have th := rd_tag hin2 hd64
  rw [th]
  by_cases z : tagOf l2.simplify = 0
  · rw [iteT (by rw [z]; rfl)]
    right; simp only [bpush, entry ho]
    rw [simp_imax_z _ _ h0 h1 (tagOf_zero z)]
    rw [tagOf_zero z] at hin2; exact hin2
  rw [iteF (by rw [beq_iff_eq]; exact z)]
  by_cases sc : tagOf l2.simplify = 1
  · rw [iteT (by rw [sc]; rfl)]
    obtain ⟨x, hx⟩ := tagOf_succ sc
    have cb := g6_ok hin1 hin2 hd hu
    obtain ⟨-, -, -, hr⟩ := cb
    simp only [bpush, entry ho]
    rw [simp_imax_s _ _ h0 h1 hx]
    exact hr
  rw [iteF (by rw [beq_iff_eq]; exact sc)]
  right
  have hu1 : (u + 1).toNat = u.toNat + 1 := by
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : u.toNat + 1 < 2 ^ 64)]
  simp only [bpush3]; simp only [bpush, entry ho]
  rw [simp_imax_o _ _ h0 h1 (fun e => z (by rw [e]; rfl)) (fun e => sc (isSucc_iff.mp e))]
  obtain ⟨w0, w1, w2⟩ := w_new hd 3 c h
  exact ⟨.imax (by rw [w0]; rfl) (by rw [w1]; exact LvIn.lt hd hin1) (by rw [w2]; exact LvIn.lt hd hin2)
    (by rw [w1]; exact (hin1.mono _).1) (by rw [w2]; exact (hin2.mono _).1), by simp; omega⟩

theorem new6 {nms : List Name} {s o d : Buf} {u p : UInt64} {k : Nat}
    (hs : s.length + 3 < 2 ^ 64) (hI : I6 nms s k (o, d, u)) (hp : p.toNat = 3 * k) (hlt : p.toNat < s.length)
    {l : Level} (hl : LvAt nms s k l) :
    (F6 s (o, d, u) p).1.getD k 0 = U ∨
      LvIn nms (F6 s (o, d, u) p).2.1 ((F6 s (o, d, u) p).1.getD k 0).toNat l.simplify := by
  simp only [I6] at hI
  obtain ⟨ho, hk3, hd, hu, hg⟩ := hI
  have hd64 : d.length < 2 ^ 64 := by omega
  rw [F6]; dsimp only
  by_cases hgd : u < 1152921504606846976
  case neg => rw [iteF hgd]; left; simp only [bpush, entry ho]; rfl
  rw [iteT hgd]
  have hu' : u.toNat < 1152921504606846976 := by simpa [UInt64.lt_iff_toNat_lt] using hgd
  have hu1 : (u + 1).toNat = u.toNat + 1 := by
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : u.toNat + 1 < 2 ^ 64)]
  have e1 : (bget s (p + 1)).toNat = w s (3 * k + 1) := rdi (i := 1) hp (by omega)
  have e2 : (bget s (p + 2)).toNat = w s (3 * k + 2) := rdi (i := 2) hp (by omega)
  have c1 : bget o (bget s (p + 1)) = o.getD (w s (3 * k + 1)) 0 := by rw [bget_toNat, e1]
  have c2 : bget o (bget s (p + 2)) = o.getD (w s (3 * k + 2)) 0 := by rw [bget_toNat, e2]
  have fresh : ∀ t x y : UInt64, 3 * u.toNat + 3 ≤ (d ++ [t, x, y]).length := by intro t x y; simp; omega
  cases hl with
  | zero h0 =>
    rw [tagEq hp h0 (by decide), iteT (by decide : (UInt64.ofNat 0 == 0) = true)]
    right; simp only [bpush3]; simp only [bpush, entry ho, Level.simplify]
    obtain ⟨w0, -, -⟩ := w_new hd 0 0 0
    exact ⟨.zero (by rw [w0]; rfl), fresh 0 0 0⟩
  | @param _ n h0 hn =>
    rw [tagEq hp h0 (by decide), iteF (by decide : ¬ (UInt64.ofNat 4 == 0) = true),
      iteT (by decide : (UInt64.ofNat 4 == 4) = true)]
    right; simp only [bpush3]; simp only [bpush, entry ho, Level.simplify]
    rw [← e1] at hn
    obtain ⟨w0, w1, -⟩ := w_new hd 4 (bget s (p + 1)) 0
    exact ⟨.param (by rw [w0]; rfl) (by rw [w1]; exact hn), fresh _ _ _⟩
  | @succ _ l0 h0 hc d1 =>
    rw [tagEq hp h0 (by decide), iteF (by decide : ¬ (UInt64.ofNat 1 == 0) = true),
      iteF (by decide : ¬ (UInt64.ofNat 1 == 4) = true)]
    by_cases hcU : bget o (bget s (p + 1)) = U
    · rw [iteT (by rw [hcU]; rfl)]; left; simp only [bpush, entry ho, hcU]
    rw [iteF (by rw [beq_iff_eq]; exact hcU), iteT (by decide : (UInt64.ofNat 1 == 1) = true)]
    right; simp only [bpush3]; simp only [bpush, entry ho, Level.simplify]
    rcases hg _ _ hc d1 with hU | hin
    · exact absurd (by rw [c1, hU]) hcU
    rw [← c1] at hin
    obtain ⟨w0, w1, -⟩ := w_new hd 1 (bget o (bget s (p + 1))) 0
    exact ⟨.succ (by rw [w0]; rfl) (by rw [w1]; exact hin.lt hd) (by rw [w1]; exact (hin.mono _).1), fresh _ _ _⟩
  | @max _ l1 l2 h0 hc1 hc2 d1 d2 =>
    rw [tagEq hp h0 (by decide), iteF (by decide : ¬ (UInt64.ofNat 2 == 0) = true),
      iteF (by decide : ¬ (UInt64.ofNat 2 == 4) = true)]
    by_cases hcU : bget o (bget s (p + 1)) = U
    · rw [iteT (by rw [hcU]; rfl)]; left; simp only [bpush, entry ho, hcU]
    rw [iteF (by rw [beq_iff_eq]; exact hcU), iteF (by decide : ¬ (UInt64.ofNat 2 == 1) = true)]
    by_cases hhU : bget o (bget s (p + 2)) = U
    · rw [iteT (by rw [hhU]; rfl)]; left; simp only [bpush, entry ho, hhU]
    rw [iteF (by rw [beq_iff_eq]; exact hhU), iteT (by decide : (UInt64.ofNat 2 == 2) = true)]
    rcases hg _ _ hc1 d1 with hU | hin1
    · exact absurd (by rw [c1, hU]) hcU
    rcases hg _ _ hc2 d2 with hU | hin2
    · exact absurd (by rw [c2, hU]) hhU
    rw [← c1] at hin1; rw [← c2] at hin2
    obtain ⟨-, -, -, hr⟩ := g6_ok hin1 hin2 hd hu
    simp only [bpush, entry ho, Level.simplify]
    exact hr
  | @imax _ l1 l2 h0 hc1 hc2 d1 d2 =>
    rw [tagEq hp h0 (by decide), iteF (by decide : ¬ (UInt64.ofNat 3 == 0) = true),
      iteF (by decide : ¬ (UInt64.ofNat 3 == 4) = true)]
    by_cases hcU : bget o (bget s (p + 1)) = U
    · rw [iteT (by rw [hcU]; rfl)]; left; simp only [bpush, entry ho, hcU]
    rw [iteF (by rw [beq_iff_eq]; exact hcU), iteF (by decide : ¬ (UInt64.ofNat 3 == 1) = true)]
    by_cases hhU : bget o (bget s (p + 2)) = U
    · rw [iteT (by rw [hhU]; rfl)]; left; simp only [bpush, entry ho, hhU]
    rw [iteF (by rw [beq_iff_eq]; exact hhU), iteF (by decide : ¬ (UInt64.ofNat 3 == 2) = true)]
    rcases hg _ _ hc1 d1 with hU | hin1
    · exact absurd (by rw [c1, hU]) hcU
    rcases hg _ _ hc2 d2 with hU | hin2
    · exact absurd (by rw [c2, hU]) hhU
    rw [← c1] at hin1; rw [← c2] at hin2
    have tc := rd_tag hin1 hd64
    rw [tc]
    by_cases z : tagOf l1.simplify = 0
    · rw [iteT (by rw [z]; rfl)]
      right; simp only [bpush, entry ho]
      rw [simp_imax_eq _ _ (Or.inl (tagOf_zero z))]; exact hin2
    rw [iteF (by rw [beq_iff_eq]; exact z)]
    by_cases sc : tagOf l1.simplify = 1
    · rw [iteT (by rw [sc]; rfl)]
      obtain ⟨x, hx⟩ := tagOf_succ sc
      have hcc := rd_succ (hx ▸ hin1) hd64
      rw [rd_tag hcc hd64]
      by_cases z1 : tagOf x = 0
      · rw [iteT (by rw [z1]; rfl)]
        right; simp only [bpush, entry ho]
        rw [simp_imax_eq _ _ (Or.inr (by rw [hx, tagOf_zero z1]))]; exact hin2
      rw [iteF (by rw [beq_iff_eq]; exact z1)]
      exact imaxR ho hd hu hin1 hin2 (by rw [hx]; exact Level.noConfusion)
        (by rw [hx]; intro e; exact z1 (by cases e; rfl))
    rw [iteF (by rw [beq_iff_eq]; exact sc)]
    exact imaxR ho hd hu hin1 hin2 (fun e => z (by rw [e]; rfl)) (fun e => sc (by rw [e]; rfl))

/-! ### the loop -/

theorem step6 {nms : List Name} {s : Buf} (hs : s.length + 3 < 2 ^ 64) :
    ∀ k st p, I6 nms s k st → p.toNat = 3 * k → p.toNat < s.length → I6 nms s (k + 1) (F6 s st p) := by
  intro k st p hI hp hlt
  obtain ⟨o, d, u⟩ := st
  have new := fun l (hl : LvAt nms s k l) => new6 hs hI hp hlt hl
  simp only [I6] at hI
  obtain ⟨ho, hk3, hd, hu, hg⟩ := hI
  obtain ⟨⟨e, he⟩, ⟨ext, hext⟩, hl', hb'⟩ := F6_shape (s := s) (o := o) (p := p) hd hu
  generalize F6 s (o, d, u) p = r at new he hext hl' hb'
  obtain ⟨o', d', u'⟩ := r
  simp only at he hext hl' hb' new ⊢
  subst he; subst hext
  simp only [I6]
  refine ⟨by simp [ho], by omega, hl', hb', ?_⟩
  intro j l hj hl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · rw [getD_append_lt (by omega)]
    rcases hg j l hj hl with h | h
    · exact Or.inl h
    · exact Or.inr (h.mono _)
  · exact new l hl

/-- **`nk`'s `simplify` is sound**: every entry `z6` reports is undetermined (`U`) or a `d`-node encoding
`Level.simplify l`, for every level `l` the source node encodes. Starts from an empty result arena. -/
theorem z6_sound {nms : List Name} {s : Buf} (hs : s.length + 3 < 2 ^ 64) (n j : Nat) {l : Level}
    (hj : j < (z6 n s bnew bnew 0 0).1.length) (hl : LvAt nms s j l) :
    bget (z6 n s bnew bnew 0 0).1 (UInt64.ofNat j) = U ∨
      LvIn nms (z6 n s bnew bnew 0 0).2 (bget (z6 n s bnew bnew 0 0).1 (UInt64.ofNat j)).toNat l.simplify := by
  rw [z6_eq] at hj ⊢
  have init : I6 nms s 0 (bnew, bnew, 0) := by
    simp only [I6]; refine ⟨rfl, by omega, rfl, by decide, fun j l h => absurd h (by omega)⟩
  obtain ⟨k', hI⟩ := tabS_inv hs (step6 hs) n (bnew, bnew, 0) 0 0 init (by simp)
  generalize tabS s (F6 s) n (bnew, bnew, 0) 0 = r at hI hj ⊢
  obtain ⟨o, d, u⟩ := r
  simp only [I6] at hI
  obtain ⟨ho, hk3, -, -, hg⟩ := hI
  simp only at hj ⊢
  have hj64 : j < 2 ^ 64 := by omega
  simp only [bget, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj64]
  exact hg j l (by omega) hl

end Depfree
