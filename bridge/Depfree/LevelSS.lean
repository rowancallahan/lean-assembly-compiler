import Depfree.LevelEq

/-! DEPFREE M1, `imax` arms part 2: `ss` = `simplify (subst [p] [v] x)` placed into the SAME (growing) arena, for
`byCases` (v = `zero` or `succ (param p)`).

`s11 a na x p c` (arena `a` with `na` nodes, node `x`, param id `p`, `c` = 0 for `zero` / 1 for `succ (param p)`):
`z3` (subst) and `z6` (simplify) run into scratch arenas; `c10` then appends the whole simplified arena to `a`,
shifting child indices by `na`. Result `(a', na', y)`: `y` is the new node, or `U` (fuel, overflow, or a guard).
Guards: `a` and the simplified arena below 2^40 words, so every index sum is exact. -/

set_option linter.unusedVariables false

-- nk:begin
def y16 : Nat → Buf → UInt64 → Buf
  | 0, mk, c => mk
  | n + 1, mk, c => if c == 0 then mk else y16 n (bpush mk 0) (c - 1)

def y14 : Nat → Buf → Buf → UInt64 → Buf
  | 0, a, mk, k => bnew
  | n + 1, a, mk, k =>
    let t := bget a (3 * k);
    let g := (if bget mk k == 1 then
        (if t == 1 then bset mk (bget a (3 * k + 1)) 1
        else if t == 2 then bset (bset mk (bget a (3 * k + 1)) 1) (bget a (3 * k + 2)) 1
        else if t == 3 then bset (bset mk (bget a (3 * k + 1)) 1) (bget a (3 * k + 2)) 1
        else mk)
      else mk);
    if k == 0 then g else y14 n a g (k - 1)

def y15 : Nat → Buf → Buf → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf × Buf
  | 0, a, mk, rm, b, c, k, x => (rm, b)
  | n + 1, a, mk, rm, b, c, k, x =>
    let rk := bget rm (bget a (3 * k + 2));
    if k < x + 1 then
      (if bget mk k == 1 then
        (let t := bget a (3 * k);
          let p := (if t == 4 then bget a (3 * k + 1) else bget rm (bget a (3 * k + 1)));
          y15 n a mk (bpush rm c) (bpush (bpush (bpush b t) p) rk) (c + 1) (k + 1) x)
      else y15 n a mk (bpush rm 0) b c (k + 1) x)
    else (rm, b)

def e14 (a : Buf) (na x : UInt64) : Buf × UInt64 :=
  let z := y16 4294967296 bnew na;
  if x < na then
  (if bsize z == na then
    (let mk := y14 4294967296 a (bset z x 1) x;
      if bsize mk == na then
        (let (rm, b) := y15 4294967296 a mk bnew bnew 0 0 x;
          if bsize rm == x + 1 then (b, bget rm x) else (bnew, 18446744073709551615))
      else (bnew, 18446744073709551615))
  else (bnew, 18446744073709551615))
  else (bnew, 18446744073709551615)

def c10 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf × UInt64
  | 0, a, d, f, p, u => (a, u)
  | n + 1, a, d, f, p, u =>
    if p < bsize d then
      (let t := bget d p;
        let x := (if t == 4 then bget d (p + 1) else bget d (p + 1) + f);
        c10 n (bpush (bpush (bpush a t) x) (bget d (p + 2) + f)) d f (p + 3) (u + 1))
    else (a, u)

def s11 (a : Buf) (na x p c : UInt64) : Buf × UInt64 × UInt64 :=
  let w := (if c == 0 then bpush (bpush (bpush bnew 0) 0) 0
    else bpush (bpush (bpush (bpush (bpush (bpush bnew 4) p) 0) 1) 0) 0);
  let sa := bsize a;
  if sa < 1099511627776 then
  (let (a1, x1) := e14 a na x;
  if x1 == 18446744073709551615 then (a, na, 18446744073709551615) else
  let (o, d) := z3 4294967296 a1 (bpush bnew p) (bpush bnew c) bnew w (c + 1) 0;
  if x1 < bsize o then
    (let h := bget o x1;
      if h == 18446744073709551615 then (a, na, 18446744073709551615) else
      let (q, g) := z6 4294967296 d bnew bnew 0 0;
      if h < bsize q then
        (let y := bget q h;
          if y == 18446744073709551615 then (a, na, 18446744073709551615) else
          if bsize g < 1099511627776 then
            (let (b, u) := c10 4294967296 a g na 0 na;
              if bsize b == sa + bsize g then (b, u, na + y) else (b, na, 18446744073709551615))
          else (a, na, 18446744073709551615))
      else (a, na, 18446744073709551615))
  else (a, na, 18446744073709551615))
  else (a, na, 18446744073709551615)
-- nk:end

/-! ## Proof: `s11` places `simplify (subst [p] [v] x)` into the arena -/

namespace Depfree
open ConLeche

/-- `z3_sound`, with the result arena's length bound exported -/
theorem z3_all {nms : List Name} {s kb vb d0 : Buf} {u0 : UInt64} {ks : List Name} {vs : List Level}
    (hs : s.length + 3 < 2 ^ 64) (HB : d0.length + s.length + 6 < 2 ^ 64) (hd0 : d0.length = 3 * u0.toNat)
    (hK : KRel nms kb ks) (hkl : kb.length + 1 < 2 ^ 64) (hinj : Inj nms) (hlen : ks.length = vs.length)
    (hv : VRel nms d0 vb vs) (n : Nat) :
    (z3 n s kb vb bnew d0 u0 0).2.length ≤ d0.length + s.length + 3 ∧
    ∀ j l, j < (z3 n s kb vb bnew d0 u0 0).1.length → LvAt nms s j l →
      bget (z3 n s kb vb bnew d0 u0 0).1 (UInt64.ofNat j) = U ∨
      LvIn nms (z3 n s kb vb bnew d0 u0 0).2 (bget (z3 n s kb vb bnew d0 u0 0).1 (UInt64.ofNat j)).toNat
        (l.subst ks vs) := by
  rw [z3_eq]
  have init : I3 nms s vb ks vs d0.length 0 (bnew, d0, u0) := by
    simp only [I3]; refine ⟨rfl, by omega, hd0, by omega, hv, fun j l h => absurd h (by omega)⟩
  obtain ⟨k', hI⟩ := tabS_inv hs (step3 HB hK hkl hinj hlen) n (bnew, d0, u0) 0 0 init (by simp)
  generalize tabS s (F3 s kb vb) n (bnew, d0, u0) 0 = r at hI ⊢
  obtain ⟨o, d, u⟩ := r
  simp only [I3] at hI
  obtain ⟨ho, hk3, -, hdl, -, hg⟩ := hI
  refine ⟨by simp only; omega, fun j l hj hl => ?_⟩
  simp only at hj ⊢
  have hj64 : j < 2 ^ 64 := by omega
  simp only [bget, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj64]
  exact hg j l (by omega) hl

/-- `z6_sound`, with the result arena's shape exported -/
theorem z6_all {nms : List Name} {s : Buf} (hs : s.length + 3 < 2 ^ 64) (n : Nat) :
    (∃ u : Nat, (z6 n s bnew bnew 0 0).2.length = 3 * u ∧ u < 2 ^ 61) ∧
    ∀ j l, j < (z6 n s bnew bnew 0 0).1.length → LvAt nms s j l →
      bget (z6 n s bnew bnew 0 0).1 (UInt64.ofNat j) = U ∨
      LvIn nms (z6 n s bnew bnew 0 0).2 (bget (z6 n s bnew bnew 0 0).1 (UInt64.ofNat j)).toNat l.simplify := by
  rw [z6_eq]
  have init : I6 nms s 0 (bnew, bnew, 0) := by
    simp only [I6]; refine ⟨rfl, by omega, rfl, by decide, fun j l h => absurd h (by omega)⟩
  obtain ⟨k', hI⟩ := tabS_inv hs (step6 hs) n (bnew, bnew, 0) 0 0 init (by simp)
  generalize tabS s (F6 s) n (bnew, bnew, 0) 0 = r at hI ⊢
  obtain ⟨o, d, u⟩ := r
  simp only [I6] at hI
  obtain ⟨ho, hk3, hdu, hu, hg⟩ := hI
  refine ⟨⟨u.toNat, hdu, hu⟩, fun j l hj hl => ?_⟩
  simp only at hj ⊢
  have hj64 : j < 2 ^ 64 := by omega
  simp only [bget, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj64]
  exact hg j l (by omega) hl

/-- node `t` of `g`, shifted by `f` (as `c10` writes it) -/
def sh (g : Buf) (f : UInt64) (t : Nat) : List UInt64 :=
  [g.getD (3 * t) 0, if g.getD (3 * t) 0 == 4 then g.getD (3 * t + 1) 0 else g.getD (3 * t + 1) 0 + f,
    g.getD (3 * t + 2) 0 + f]

/-- nodes `i … i+m-1` of `g`, shifted -/
def cp (g : Buf) (f : UInt64) (i m : Nat) : Buf := (List.range' i m).flatMap (sh g f)

theorem cp_succ (g : Buf) (f : UInt64) (i m : Nat) : cp g f i (m + 1) = cp g f i m ++ sh g f (i + m) := by
  simp [cp, List.range'_concat]

theorem cp_len (g : Buf) (f : UInt64) (i m : Nat) : (cp g f i m).length = 3 * m := by
  induction m with
  | zero => simp [cp]
  | succ m ih => rw [cp_succ]; simp [ih, sh]; omega

theorem c10_eq (g : Buf) (f : UInt64) (hg : g.length + 3 < 2 ^ 64) :
    ∀ n (acc : Buf) (i : Nat) (p u : UInt64), p.toNat = 3 * i → u.toNat + n < 2 ^ 64 →
      ∃ m, c10 n acc g f p u = (acc ++ cp g f i m, u + UInt64.ofNat m) ∧ m ≤ n ∧ (m = 0 ∨ 3 * (i + m) ≤ g.length + 2) := by
  intro n
  induction n with
  | zero => intro acc i p u _ _; exact ⟨0, by simp [c10, cp], Nat.le_refl _, .inl rfl⟩
  | succ n ih =>
    intro acc i p u hp hu
    simp only [c10]
    by_cases hlt : p < bsize g
    · have hlt' := lt_bsize (by omega) hlt
      rw [iteT hlt]
      obtain ⟨m, hm, hmn, hm3⟩ := ih (acc ++ sh g f i) (i + 1) (p + 3) (u + 1)
        (by simpa [bpush] using toNat_add3 hp (by omega)) (by simp [UInt64.toNat_add]; omega)
      refine ⟨m + 1, ?_, by omega, .inr (by rcases hm3 with h | h <;> omega)⟩
      have e1 : bpush (bpush (bpush acc (bget g p)) (if bget g p == 4 then bget g (p + 1) else bget g (p + 1) + f))
          (bget g (p + 2) + f) = acc ++ sh g f i := by
        have r1 : bget g (p + 1) = g.getD (3 * i + 1) 0 := by
          simp [bget, UInt64.toNat_add, hp, Nat.mod_eq_of_lt (show 3 * i + 1 < 2 ^ 64 by omega)]
        have r2 : bget g (p + 2) = g.getD (3 * i + 2) 0 := by
          simp [bget, UInt64.toNat_add, hp, Nat.mod_eq_of_lt (show 3 * i + 2 < 2 ^ 64 by omega)]
        have r0 : bget g p = g.getD (3 * i) 0 := by simp [bget, hp]
        rw [r0, r1, r2]; simp [bpush, sh]
      rw [e1, hm]
      refine Prod.ext ?_ ?_
      · have : cp g f i (m + 1) = sh g f i ++ cp g f (i + 1) m := by
          simp [cp, List.range'_succ]
        simp only; rw [this]; simp
      · simp only; rw [UInt64.add_assoc]; congr 1
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; omega
    · rw [iteF hlt]; exact ⟨0, by simp [cp], by omega, .inl rfl⟩

theorem cp_get (g : Buf) (f : UInt64) : ∀ M t i, t < M → i < 3 →
    (cp g f 0 M).getD (3 * t + i) 0 = (sh g f t).getD i 0 := by
  intro M
  induction M with
  | zero => intro t i h; omega
  | succ M ih =>
    intro t i ht hi
    rw [cp_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · rw [getD_append_lt (by rw [cp_len]; omega)]; exact ih t i h hi
    · subst h
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [cp_len]; omega), cp_len]
      simp [List.getD_eq_getElem?_getD]

theorem LvAt.copy {nms : List Name} {g : Buf} {f : UInt64} (a : Buf) (ha : a.length = 3 * f.toNat) {M : Nat}
    (hb : f.toNat + M < 2 ^ 62) {t : Nat} {l : Level} (h : LvAt nms g t l) :
    t < M → LvAt nms (a ++ cp g f 0 M) (f.toNat + t) l := by
  have wb : ∀ t i, t < M → i < 3 → w (a ++ cp g f 0 M) (3 * (f.toNat + t) + i) = ((sh g f t).getD i 0).toNat := by
    intro t i ht hi
    simp only [w]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
    rw [show 3 * (f.toNat + t) + i - a.length = 3 * t + i by omega, cp_get g f M t i ht hi]
  have sh0 : ∀ t, ((sh g f t).getD 0 0).toNat = w g (3 * t) := fun t => by simp [sh, w]
  have shc : ∀ t i, (i = 1 ∧ w g (3 * t) ≠ 4 ∨ i = 2) → w g (3 * t + i) < 2 ^ 62 →
      ((sh g f t).getD i 0).toNat = w g (3 * t + i) + f.toNat := by
    intro t i hi hlt
    rcases hi with ⟨rfl, h4⟩ | rfl
    · have : (g.getD (3 * t) 0 == 4) = false := by
        rw [beq_eq_false_iff_ne]; intro e; apply h4; simp only [w, e]; rfl
      simp only [sh, this, Bool.false_eq_true, ↓reduceIte]
      simp [UInt64.toNat_add, w] at hlt ⊢; omega
    · simp [sh, UInt64.toNat_add, w] at hlt ⊢; omega
  have shp : ∀ t, w g (3 * t) = 4 → ((sh g f t).getD 1 0).toNat = w g (3 * t + 1) := by
    intro t h4
    have : (g.getD (3 * t) 0 == 4) = true := by
      simp only [w] at h4; rw [beq_iff_eq]; apply UInt64.toNat_inj.mp; simpa using h4
    simp only [sh, this, ↓reduceIte]; rfl
  induction h with
  | @zero k h0 =>
    intro hk; exact .zero (by have := wb k 0 hk (by omega); simp only [Nat.add_zero] at this; rw [this, sh0, h0])
  | @succ k l h0 hc _ ih =>
    intro hk
    have e1 : w (a ++ cp g f 0 M) (3 * (f.toNat + k) + 1) = f.toNat + w g (3 * k + 1) := by
      rw [wb k 1 hk (by omega), shc k 1 (.inl ⟨rfl, by omega⟩) (by omega)]; omega
    refine .succ (by have := wb k 0 hk (by omega); simp only [Nat.add_zero] at this; rw [this, sh0, h0])
      (by rw [e1]; omega) ?_
    rw [e1]; exact ih (by omega)
  | @max k l r h0 hc1 hc2 _ _ ih1 ih2 =>
    intro hk
    have e1 : w (a ++ cp g f 0 M) (3 * (f.toNat + k) + 1) = f.toNat + w g (3 * k + 1) := by
      rw [wb k 1 hk (by omega), shc k 1 (.inl ⟨rfl, by omega⟩) (by omega)]; omega
    have e2 : w (a ++ cp g f 0 M) (3 * (f.toNat + k) + 2) = f.toNat + w g (3 * k + 2) := by
      rw [wb k 2 hk (by omega), shc k 2 (.inr rfl) (by omega)]; omega
    refine .max (by have := wb k 0 hk (by omega); simp only [Nat.add_zero] at this; rw [this, sh0, h0])
      (by rw [e1]; omega) (by rw [e2]; omega) ?_ ?_
    · rw [e1]; exact ih1 (by omega)
    · rw [e2]; exact ih2 (by omega)
  | @imax k l r h0 hc1 hc2 _ _ ih1 ih2 =>
    intro hk
    have e1 : w (a ++ cp g f 0 M) (3 * (f.toNat + k) + 1) = f.toNat + w g (3 * k + 1) := by
      rw [wb k 1 hk (by omega), shc k 1 (.inl ⟨rfl, by omega⟩) (by omega)]; omega
    have e2 : w (a ++ cp g f 0 M) (3 * (f.toNat + k) + 2) = f.toNat + w g (3 * k + 2) := by
      rw [wb k 2 hk (by omega), shc k 2 (.inr rfl) (by omega)]; omega
    refine .imax (by have := wb k 0 hk (by omega); simp only [Nat.add_zero] at this; rw [this, sh0, h0])
      (by rw [e1]; omega) (by rw [e2]; omega) ?_ ?_
    · rw [e1]; exact ih1 (by omega)
    · rw [e2]; exact ih2 (by omega)
  | @param k n h0 hn =>
    intro hk
    refine .param (by have := wb k 0 hk (by omega); simp only [Nat.add_zero] at this; rw [this, sh0, h0]) ?_
    rw [wb k 1 hk (by omega), shp k h0]; exact hn


/-! ### subtree extraction (`e14`) -/

/-- the nodes of `x`'s tree (`x` encodes `l0`), with the levels they encode -/
inductive Sub (nms : List Name) (a : Buf) (x : Nat) (l0 : Level) : Nat → Level → Prop
  | root : LvAt nms a x l0 → Sub nms a x l0 x l0
  | succ {j l} : Sub nms a x l0 j (.succ l) → Sub nms a x l0 (w a (3 * j + 1)) l
  | max1 {j l r} : Sub nms a x l0 j (.max l r) → Sub nms a x l0 (w a (3 * j + 1)) l
  | max2 {j l r} : Sub nms a x l0 j (.max l r) → Sub nms a x l0 (w a (3 * j + 2)) r
  | imax1 {j l r} : Sub nms a x l0 j (.imax l r) → Sub nms a x l0 (w a (3 * j + 1)) l
  | imax2 {j l r} : Sub nms a x l0 j (.imax l r) → Sub nms a x l0 (w a (3 * j + 2)) r

theorem Sub.lvAt {nms : List Name} {a : Buf} {x : Nat} {l0 : Level} {j : Nat} {l : Level}
    (h : Sub nms a x l0 j l) : LvAt nms a j l := by
  induction h with
  | root h => exact h
  | succ _ ih => cases ih with | succ _ _ d => exact d
  | max1 _ ih => cases ih with | max _ _ _ d _ => exact d
  | max2 _ ih => cases ih with | max _ _ _ _ d => exact d
  | imax1 _ ih => cases ih with | imax _ _ _ d _ => exact d
  | imax2 _ ih => cases ih with | imax _ _ _ _ d => exact d

theorem Sub.le {nms : List Name} {a : Buf} {x : Nat} {l0 : Level} {j : Nat} {l : Level}
    (h : Sub nms a x l0 j l) : j ≤ x := by
  induction h with
  | root _ => exact Nat.le_refl _
  | succ h ih => cases h.lvAt with | succ _ c _ => omega
  | max1 h ih => cases h.lvAt with | max _ c _ _ _ => omega
  | max2 h ih => cases h.lvAt with | max _ _ c _ _ => omega
  | imax1 h ih => cases h.lvAt with | imax _ c _ _ _ => omega
  | imax2 h ih => cases h.lvAt with | imax _ _ c _ _ => omega

/-- a marked buffer entry -/
def Mk (mk : Buf) (j : Nat) : Prop := mk.getD j 0 = 1

/-- the children (per the level `l` node `j` encodes) are marked -/
def KidsMk (a mk : Buf) (j : Nat) : Level → Prop
  | .succ _ => Mk mk (w a (3 * j + 1))
  | .max _ _ | .imax _ _ => Mk mk (w a (3 * j + 1)) ∧ Mk mk (w a (3 * j + 2))
  | _ => True

/-- a non-root tree node's parent is a tree node above it, whose marked children include it -/
theorem Sub.parent {nms : List Name} {a mk : Buf} {x : Nat} {l0 : Level} {j : Nat} {l : Level}
    (h : Sub nms a x l0 j l) : j = x ∨ ∃ p lp, Sub nms a x l0 p lp ∧ j < p ∧ (KidsMk a mk p lp → Mk mk j) := by
  cases h with
  | root _ => exact .inl rfl
  | succ h' => exact .inr ⟨_, _, h', by cases h'.lvAt with | succ _ c _ => omega, fun k => k⟩
  | max1 h' => exact .inr ⟨_, _, h', by cases h'.lvAt with | max _ c _ _ _ => omega, fun k => k.1⟩
  | max2 h' => exact .inr ⟨_, _, h', by cases h'.lvAt with | max _ _ c _ _ => omega, fun k => k.2⟩
  | imax1 h' => exact .inr ⟨_, _, h', by cases h'.lvAt with | imax _ c _ _ _ => omega, fun k => k.1⟩
  | imax2 h' => exact .inr ⟨_, _, h', by cases h'.lvAt with | imax _ _ c _ _ => omega, fun k => k.2⟩

theorem bset_len (mk : Buf) (c v : UInt64) : (bset mk c v).length = mk.length := by simp [bset]

theorem Mk_bset {mk : Buf} {i : Nat} (h : Mk mk i) (c : UInt64) : Mk (bset mk c 1) i := by
  have hi : i < mk.length := by
    rcases Nat.lt_or_ge i mk.length with hi | hi
    · exact hi
    · simp [Mk, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi] at h
  simp only [Mk, bset, List.getD_eq_getElem?_getD, List.getElem?_set] at h ⊢
  split <;> simp_all

theorem Mk_bset_self {mk : Buf} {c : UInt64} (h : c.toNat < mk.length) : Mk (bset mk c 1) c.toNat := by
  simp [Mk, bset, List.getD_eq_getElem?_getD, h]

/-- the marking step of `y14` at node `k` -/
def M14 (a mk : Buf) (k : UInt64) : Buf :=
  let t := bget a (3 * k);
  if bget mk k == 1 then
    (if t == 1 then bset mk (bget a (3 * k + 1)) 1
    else if t == 2 then bset (bset mk (bget a (3 * k + 1)) 1) (bget a (3 * k + 2)) 1
    else if t == 3 then bset (bset mk (bget a (3 * k + 1)) 1) (bget a (3 * k + 2)) 1
    else mk)
  else mk

theorem y14_succ (n : Nat) (a mk : Buf) (k : UInt64) :
    y14 (n + 1) a mk k = if k == 0 then M14 a mk k else y14 n a (M14 a mk k) (k - 1) := rfl

theorem M14_len (a mk : Buf) (k : UInt64) : (M14 a mk k).length = mk.length := by
  simp only [M14]; repeat' (first | split | simp only [bset_len])

theorem M14_mono (a mk : Buf) (k : UInt64) {i : Nat} (h : Mk mk i) : Mk (M14 a mk k) i := by
  simp only [M14]
  repeat' (first | split | exact Mk_bset (Mk_bset h _) _ | exact Mk_bset h _ | exact h)

/-- marked tree nodes at or above `lo` have marked children -/
def MI (nms : List Name) (a : Buf) (x : Nat) (l0 : Level) (lo : Nat) (mk : Buf) : Prop :=
  Mk mk x ∧ ∀ j l, Sub nms a x l0 j l → lo ≤ j → Mk mk j ∧ KidsMk a mk j l

theorem MI.mono {nms : List Name} {a : Buf} {x : Nat} {l0 : Level} {lo : Nat} {mk : Buf}
    (h : MI nms a x l0 lo mk) (k : UInt64) : MI nms a x l0 lo (M14 a mk k) := by
  refine ⟨M14_mono a mk k h.1, fun j l hs hj => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 j l hs hj
  refine ⟨M14_mono a mk k h1, ?_⟩
  cases l <;> simp only [KidsMk] at h2 ⊢
  all_goals first | trivial | exact M14_mono a mk k h2 | exact ⟨M14_mono a mk k h2.1, M14_mono a mk k h2.2⟩

/-- processing node `k` extends the invariant to `k` -/
theorem MI.step {nms : List Name} {a : Buf} {x : Nat} {l0 : Level} {mk : Buf} {k : UInt64}
    (ha : 3 * x + 3 ≤ a.length) (ha64 : a.length < 2 ^ 64) (hL : x < mk.length) (hk : k.toNat ≤ x)
    (h : MI nms a x l0 (k.toNat + 1) mk) : MI nms a x l0 k.toNat (M14 a mk k) := by
  refine ⟨M14_mono a mk k h.1, fun j l hs hj => ?_⟩
  rcases Nat.lt_or_ge (k.toNat) j with hlt | hge
  · exact (h.mono k).2 j l hs (by omega)
  have hjk : j = k.toNat := by omega
  subst hjk
  have hmk : Mk mk k.toNat := by
    rcases hs.parent (mk := mk) with e | ⟨p, lp, hp, hlt, hk'⟩
    · rw [e]; exact h.1
    · exact hk' (h.2 p lp hp (by omega)).2
  refine ⟨M14_mono a mk k hmk, ?_⟩
  have hb : (bget mk k == 1) = true := by simp only [Mk] at hmk; simp only [bget]; rw [hmk]; rfl
  have hx3 : 3 * k.toNat + 3 ≤ a.length := by omega
  have hin : LvIn nms a k.toNat l := ⟨hs.lvAt, hx3⟩
  have r0 := rd_tag hin ha64
  have r1 := rd_w (d := a) (x := k) 1 (by omega) hx3 ha64
  have r2 := rd_w (d := a) (x := k) 2 (by omega) hx3 ha64
  simp only [UInt64.reduceOfNat] at r1 r2
  have c1 : ∀ c : UInt64, c.toNat < k.toNat → Mk (bset mk c 1) c.toNat := fun c hc => Mk_bset_self (by omega)
  cases hl : l <;> rw [hl] at hs r0 hin <;> simp only [KidsMk, M14, hb, r0, tagOf, ↓reduceIte] <;>
    (try trivial) <;> simp (config := {decide := true}) only [↓reduceIte]
  · cases hs.lvAt with
    | succ _ hc _ => rw [← r1]; exact c1 _ (by omega)
  · cases hs.lvAt with
    | max _ hc1 hc2 _ _ =>
      exact ⟨Mk_bset (by rw [← r1]; exact c1 _ (by omega)) _, by rw [← r2]; exact Mk_bset_self (by rw [bset_len]; omega)⟩
  · cases hs.lvAt with
    | imax _ hc1 hc2 _ _ =>
      exact ⟨Mk_bset (by rw [← r1]; exact c1 _ (by omega)) _, by rw [← r2]; exact Mk_bset_self (by rw [bset_len]; omega)⟩

theorem y14_ok {nms : List Name} {a : Buf} {x : Nat} {l0 : Level} {L : Nat}
    (ha : 3 * x + 3 ≤ a.length) (ha64 : a.length < 2 ^ 64) (hL : x < L) :
    ∀ n (mk : Buf) (k : UInt64), k.toNat ≤ x → mk.length = L → MI nms a x l0 (k.toNat + 1) mk →
      y14 n a mk k = bnew ∨ (MI nms a x l0 0 (y14 n a mk k) ∧ (y14 n a mk k).length = L) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact .inl rfl
  | succ n ih =>
    intro mk k hk hl hm
    have hs := MI.step (k := k) ha ha64 (by omega) hk hm
    rw [y14_succ]
    by_cases k0 : k = 0
    · subst k0; simp only [beq_self_eq_true, ↓reduceIte]; exact .inr ⟨hs, by rw [M14_len, hl]⟩
    · have hk0 : (k == 0) = false := by simpa using k0
      have e : (k - 1).toNat + 1 = k.toNat := by
        have : k.toNat ≠ 0 := fun h => k0 (UInt64.toNat_inj.mp (by simpa using h))
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
      simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ (by omega) (by rw [M14_len, hl]) (by rw [e]; exact hs)

/-- the compaction invariant after nodes `0 … k-1`: each tree node below `k` has its copy in `b` -/
def CI (nms : List Name) (a : Buf) (x : Nat) (l0 : Level) (k : Nat) (rm b : Buf) (c : UInt64) : Prop :=
  rm.length = k ∧ b.length = 3 * c.toNat ∧ c.toNat ≤ k ∧
    ∀ j l, Sub nms a x l0 j l → j < k → (rm.getD j 0).toNat < c.toNat ∧ LvAt nms b (rm.getD j 0).toNat l

/-- the compaction step of `y15` at node `k` -/
def P15 (a mk rm b : Buf) (c k : UInt64) : Buf × Buf × UInt64 :=
  if bget mk k == 1 then
    (let t := bget a (3 * k);
      let p := (if t == 4 then bget a (3 * k + 1) else bget rm (bget a (3 * k + 1)));
      (bpush rm c, bpush (bpush (bpush b t) p) (bget rm (bget a (3 * k + 2))), c + 1))
  else (bpush rm 0, b, c)

theorem y15_succ (n : Nat) (a mk rm b : Buf) (c k x : UInt64) : y15 (n + 1) a mk rm b c k x =
    if k < x + 1 then y15 n a mk (P15 a mk rm b c k).1 (P15 a mk rm b c k).2.1 (P15 a mk rm b c k).2.2 (k + 1) x
    else (rm, b) := by
  simp only [y15, P15]
  split
  · split <;> rfl
  · rfl

theorem CI.step {nms : List Name} {a mk rm b : Buf} {x : Nat} {l0 : Level} {c k : UInt64}
    (ha : 3 * x + 3 ≤ a.length) (ha64 : a.length < 2 ^ 64) (hk : k.toNat ≤ x)
    (hmk : ∀ j l, Sub nms a x l0 j l → Mk mk j) (h : CI nms a x l0 k.toNat rm b c) :
    CI nms a x l0 (k.toNat + 1) (P15 a mk rm b c k).1 (P15 a mk rm b c k).2.1 (P15 a mk rm b c k).2.2 := by
  obtain ⟨hrm, hb, hck, hg⟩ := h
  have hc1 : (c + 1).toNat = c.toNat + 1 := by simp [UInt64.toNat_add]; omega
  have old : ∀ (rm' b' : Buf) (c' : UInt64) (v : UInt64) (tl : Buf), rm' = rm ++ [v] → b' = b ++ tl →
      c.toNat ≤ c'.toNat → ∀ j l, Sub nms a x l0 j l → j < k.toNat →
        (rm'.getD j 0).toNat < c'.toNat ∧ LvAt nms b' (rm'.getD j 0).toNat l := by
    intro rm' b' c' v tl e1 e2 hc j l hs hj
    subst e1 e2
    rw [getD_append_lt (by omega)]
    obtain ⟨h1, h2⟩ := hg j l hs hj
    exact ⟨by omega, h2.mono tl (by omega)⟩
  by_cases hm : Mk mk k.toNat
  · have hb1 : (bget mk k == 1) = true := by simp only [Mk] at hm; simp only [bget]; rw [hm]; rfl
    simp only [P15, hb1, ↓reduceIte]
    have nb : bpush (bpush (bpush b (bget a (3 * k))) (if bget a (3 * k) == 4 then bget a (3 * k + 1)
        else bget rm (bget a (3 * k + 1)))) (bget rm (bget a (3 * k + 2))) =
        b ++ [bget a (3 * k), (if bget a (3 * k) == 4 then bget a (3 * k + 1) else bget rm (bget a (3 * k + 1))),
          bget rm (bget a (3 * k + 2))] := by simp [bpush]
    rw [nb]
    refine ⟨by simp [bpush, hrm], by simp [hb, hc1]; omega, by omega, fun j l hs hj => ?_⟩
    rcases Nat.lt_or_ge j k.toNat with hjk | hjk
    · exact old _ _ (c + 1) c _ (by simp [bpush]) rfl (by omega) j l hs hjk
    have e : j = k.toNat := by omega
    subst e
    have ec : ((bpush rm c).getD k.toNat 0) = c := by simp [bpush, ← hrm]
    rw [ec]
    refine ⟨by omega, ?_⟩
    have hx3 : 3 * k.toNat + 3 ≤ a.length := by omega
    have r0 := rd_tag ⟨hs.lvAt, hx3⟩ ha64
    have r1 := rd_w (d := a) (x := k) 1 (by omega) hx3 ha64
    have r2 := rd_w (d := a) (x := k) 2 (by omega) hx3 ha64
    simp only [UInt64.reduceOfNat] at r1 r2
    obtain ⟨w0, w1, w2⟩ := w_new (u := c.toNat) hb (bget a (3 * k))
      (if bget a (3 * k) == 4 then bget a (3 * k + 1) else bget rm (bget a (3 * k + 1))) (bget rm (bget a (3 * k + 2)))
    -- a child `ch` of tree node `k`: its copy, read through `rm`
    have kid : ∀ (ch : UInt64) l', ch.toNat < k.toNat → Sub nms a x l0 ch.toNat l' →
        (bget rm ch).toNat < c.toNat ∧ LvAt nms (b ++ [bget a (3 * k), (if bget a (3 * k) == 4 then bget a (3 * k + 1)
          else bget rm (bget a (3 * k + 1))), bget rm (bget a (3 * k + 2))]) (bget rm ch).toNat l' := by
      intro ch l' hch hs'
      obtain ⟨h1, h2⟩ := hg _ _ hs' hch
      exact ⟨h1, h2.mono _ (by omega)⟩
    cases hl : l with
    | zero => exact .zero (by rw [w0, r0, hl]; rfl)
    | param n =>
      rw [hl] at r0 hs
      have t4 : (bget a (3 * k) == 4) = true := by rw [r0]; rfl
      rw [show (if bget a (3 * k) == 4 then bget a (3 * k + 1) else bget rm (bget a (3 * k + 1))) = bget a (3 * k + 1) by rw [t4]; rfl] at w0 w1 ⊢
      cases hs.lvAt with
      | param _ hn => exact .param (by rw [w0, r0]; rfl) (by rw [w1, r1]; exact hn)
    | succ l1 =>
      rw [hl] at r0 hs
      have t4 : (bget a (3 * k) == 4) = false := by rw [r0]; rfl
      rw [show (if bget a (3 * k) == 4 then bget a (3 * k + 1) else bget rm (bget a (3 * k + 1))) = bget rm (bget a (3 * k + 1)) by rw [t4]; rfl] at kid w0 w1 w2 ⊢
      have hk1 := hs.lvAt
      cases hk1 with
      | succ _ hc _ =>
        have hs1 := Sub.succ hs
        rw [← r1] at hc hs1
        obtain ⟨q1, q2⟩ := kid _ _ hc hs1
        exact .succ (by rw [w0, r0]; rfl) (by rw [w1]; exact q1) (by rw [w1]; exact q2)
    | max l1 l2 =>
      rw [hl] at r0 hs
      have t4 : (bget a (3 * k) == 4) = false := by rw [r0]; rfl
      rw [show (if bget a (3 * k) == 4 then bget a (3 * k + 1) else bget rm (bget a (3 * k + 1))) = bget rm (bget a (3 * k + 1)) by rw [t4]; rfl] at kid w0 w1 w2 ⊢
      cases hs.lvAt with
      | max _ hc1 hc2 _ _ =>
        have hs1 := Sub.max1 hs
        have hs2 := Sub.max2 hs
        rw [← r1] at hc1 hs1; rw [← r2] at hc2 hs2
        obtain ⟨q1, q2⟩ := kid _ _ hc1 hs1
        obtain ⟨q3, q4⟩ := kid _ _ hc2 hs2
        exact .max (by rw [w0, r0]; rfl) (by rw [w1]; exact q1) (by rw [w2]; exact q3)
          (by rw [w1]; exact q2) (by rw [w2]; exact q4)
    | imax l1 l2 =>
      rw [hl] at r0 hs
      have t4 : (bget a (3 * k) == 4) = false := by rw [r0]; rfl
      rw [show (if bget a (3 * k) == 4 then bget a (3 * k + 1) else bget rm (bget a (3 * k + 1))) = bget rm (bget a (3 * k + 1)) by rw [t4]; rfl] at kid w0 w1 w2 ⊢
      cases hs.lvAt with
      | imax _ hc1 hc2 _ _ =>
        have hs1 := Sub.imax1 hs
        have hs2 := Sub.imax2 hs
        rw [← r1] at hc1 hs1; rw [← r2] at hc2 hs2
        obtain ⟨q1, q2⟩ := kid _ _ hc1 hs1
        obtain ⟨q3, q4⟩ := kid _ _ hc2 hs2
        exact .imax (by rw [w0, r0]; rfl) (by rw [w1]; exact q1) (by rw [w2]; exact q3)
          (by rw [w1]; exact q2) (by rw [w2]; exact q4)
  · have hb1 : (bget mk k == 1) = false := by
      simp only [Mk] at hm; simp only [bget, beq_eq_false_iff_ne]; exact hm
    simp only [P15, hb1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp [bpush, hrm], hb, by omega, fun j l hs hj => ?_⟩
    rcases Nat.lt_or_ge j k.toNat with hjk | hjk
    · exact old _ b c 0 [] (by simp [bpush]) (by simp) (Nat.le_refl _) j l hs hjk
    · exact absurd (show j = k.toNat by omega ▸ hmk j l hs) hm

theorem y15_ok {nms : List Name} {a mk : Buf} {x : Nat} {l0 : Level} (ha : 3 * x + 3 ≤ a.length)
    (ha64 : a.length < 2 ^ 64) (hmk : ∀ j l, Sub nms a x l0 j l → Mk mk j) :
    ∀ n (rm b : Buf) (c k : UInt64), CI nms a x l0 k.toNat rm b c → k.toNat ≤ x + 1 →
      ∃ k' c', k' ≤ x + 1 ∧
        CI nms a x l0 k' (y15 n a mk rm b c k (UInt64.ofNat x)).1 (y15 n a mk rm b c k (UInt64.ofNat x)).2 c' := by
  intro n
  induction n with
  | zero => intro rm b c k h hk; exact ⟨_, _, hk, h⟩
  | succ n ih =>
    intro rm b c k h hk
    rw [y15_succ]
    have hx : (UInt64.ofNat x).toNat = x := by simp; omega
    by_cases hlt : k < UInt64.ofNat x + 1
    · rw [iteT hlt]
      have hk' : k.toNat ≤ x := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hx] at hlt; simp at hlt; omega
      have hs := CI.step ha ha64 hk' hmk h
      have e : (k + 1).toNat = k.toNat + 1 := by simp [UInt64.toNat_add]; omega
      exact ih _ _ _ _ (by rw [e]; exact hs) (by omega)
    · rw [iteF hlt]; exact ⟨_, _, hk, h⟩

/-- `e14` with its loop fuels abstracted -/
def e14F (n : Nat) (a : Buf) (na x : UInt64) : Buf × UInt64 :=
  let z := y16 n bnew na;
  if x < na then
  (if bsize z == na then
    (let mk := y14 n a (bset z x 1) x;
      if bsize mk == na then
        (let (rm, b) := y15 n a mk bnew bnew 0 0 x;
          if bsize rm == x + 1 then (b, bget rm x) else (bnew, 18446744073709551615))
      else (bnew, 18446744073709551615))
  else (bnew, 18446744073709551615))
  else (bnew, 18446744073709551615)

theorem e14_F (a : Buf) (na x : UInt64) : e14 a na x = e14F 4294967296 a na x := rfl

theorem bsize_toNat {g : Buf} (hg : g.length < 2 ^ 64) : (bsize g).toNat = g.length := by
  simp [bsize, Nat.mod_eq_of_lt hg]

theorem y16_len : ∀ n (mk : Buf) (c : UInt64), (y16 n mk c).length ≤ mk.length + n
  | 0, mk, c => by simp [y16]
  | n + 1, mk, c => by
    simp only [y16]; split
    · omega
    · have := y16_len n (bpush mk 0) (c - 1); simp only [bpush, List.length_append, List.length_singleton] at this ⊢
      omega

/-- **subtree extraction**: the copy of `x`'s tree in a fresh arena `b` (no larger than `a`) -/
theorem e14_ok {nms : List Name} {a : Buf} {na x : UInt64} {l : Level} (ha : a.length = 3 * na.toNat)
    (ha64 : a.length < 2 ^ 62) (hx : LvIn nms a x.toNat l) {b : Buf} {x' : UInt64} (n : Nat) (hn : n = 4294967296)
    (h : e14F n a na x = (b, x')) (hU : x' ≠ U) : LvIn nms b x'.toNat l ∧ b.length ≤ a.length := by
  have hxa := hx.2
  simp only [e14F] at h
  by_cases g0 : x < na
  case neg => rw [iteF g0] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.symm hU
  rw [iteT g0] at h
  have g0' : x.toNat < na.toNat := UInt64.lt_iff_toNat_lt.mp g0
  have hz := y16_len n bnew na
  generalize y16 n bnew na = z at h hz
  simp only [bnew, List.length_nil, Nat.zero_add] at hz
  by_cases g1 : (bsize z == na) = true
  case neg => rw [iteF g1] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.symm hU
  rw [iteT g1] at h
  have hzl : z.length = na.toNat := by
    have := congrArg UInt64.toNat (beq_iff_eq.mp g1); rwa [bsize_toNat (by omega)] at this
  have hL : x.toNat < (bset z x 1).length := by rw [bset_len]; omega
  have m0 : MI nms a x.toNat l (x.toNat + 1) (bset z x 1) :=
    ⟨Mk_bset_self (by omega), fun j l' hs hj => absurd hs.le (by omega)⟩
  have hy14 := y14_ok (l0 := l) (L := na.toNat) (by omega) (by omega) (by omega) n (bset z x 1) x (Nat.le_refl _)
    (by rw [bset_len]; exact hzl) m0
  generalize y14 n a (bset z x 1) x = mk at h hy14
  by_cases g2 : (bsize mk == na) = true
  case neg => rw [iteF g2] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.symm hU
  rw [iteT g2] at h
  have hmi : MI nms a x.toNat l 0 mk := by
    rcases hy14 with e | ⟨hm, -⟩
    · subst e
      have := congrArg UInt64.toNat (beq_iff_eq.mp g2); simp [bsize, bnew] at this; omega
    · exact hm
  have hmk : ∀ j l', Sub nms a x.toNat l j l' → Mk mk j := fun j l' hs => (hmi.2 j l' hs (Nat.zero_le _)).1
  have hx' : UInt64.ofNat x.toNat = x := by simp
  obtain ⟨k', c', hk', hci⟩ := y15_ok (by omega) (by omega) hmk n bnew bnew 0 0
    ⟨rfl, rfl, Nat.le_refl _, fun j l' _ hj => absurd hj (by simp)⟩ (by simp)
  rw [hx'] at hci
  generalize y15 n a mk bnew bnew 0 0 x = R at h hci
  obtain ⟨rm, b'⟩ := R
  simp only at h hci
  by_cases g3 : (bsize rm == x + 1) = true
  case neg => rw [iteF g3] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.symm hU
  rw [iteT g3] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hrm, hb, hck, hg⟩ := hci
  have hrm' : rm.length = x.toNat + 1 := by
    have := congrArg UInt64.toNat (beq_iff_eq.mp g3)
    rw [bsize_toNat (by omega), UInt64.toNat_add] at this; simp at this; omega
  obtain ⟨h1, h2⟩ := hg x.toNat l (.root hx.1) (by omega)
  exact ⟨⟨h2, by simp only [bget]; omega⟩, by omega⟩

/-- `s11` with its loop fuels abstracted (so no proof step can unfold the 2^32 literal) -/
def s11F (n : Nat) (a : Buf) (na x p c : UInt64) : Buf × UInt64 × UInt64 :=
  let w := (if c == 0 then bpush (bpush (bpush bnew 0) 0) 0
    else bpush (bpush (bpush (bpush (bpush (bpush bnew 4) p) 0) 1) 0) 0);
  let sa := bsize a;
  if sa < 1099511627776 then
  (let (a1, x1) := e14 a na x;
  if x1 == 18446744073709551615 then (a, na, 18446744073709551615) else
  let (o, d) := z3 n a1 (bpush bnew p) (bpush bnew c) bnew w (c + 1) 0;
  if x1 < bsize o then
    (let h := bget o x1;
      if h == 18446744073709551615 then (a, na, 18446744073709551615) else
      let (q, g) := z6 n d bnew bnew 0 0;
      if h < bsize q then
        (let y := bget q h;
          if y == 18446744073709551615 then (a, na, 18446744073709551615) else
          if bsize g < 1099511627776 then
            (let (b, u) := c10 n a g na 0 na;
              if bsize b == sa + bsize g then (b, u, na + y) else (b, na, 18446744073709551615))
          else (a, na, 18446744073709551615))
      else (a, na, 18446744073709551615))
  else (a, na, 18446744073709551615))
  else (a, na, 18446744073709551615)

theorem s11_F (a : Buf) (na x p c : UInt64) : s11 a na x p c = s11F 4294967296 a na x p c := rfl

/-- the substituted value: `c = 0` → `zero`, else `succ (param p)` -/
def vOf (c : UInt64) (pn : Name) : Level := if c = 0 then .zero else .succ (.param pn)

/-- the scratch arena holding the value -/
def W0 (c p : UInt64) : Buf := if (c == 0) = true then bpush (bpush (bpush bnew 0) 0) 0
  else bpush (bpush (bpush (bpush (bpush (bpush bnew 4) p) 0) 1) 0) 0

theorem W0_ok {nms : List Name} {c p : UInt64} {pn : Name} (hc : c = 0 ∨ c = 1) (hp : nms[p.toNat]? = some pn) :
    (W0 c p).length = 3 * (c + 1).toNat ∧ VRel nms (W0 c p) (bpush bnew c) [vOf c pn] := by
  rcases hc with rfl | rfl
  · refine ⟨by simp [W0, bpush, bnew], by simp [bpush, bnew], fun m v hm => ?_⟩
    have : m = 0 := by cases m <;> simp_all
    subst this; simp [vOf] at hm; subst hm
    show LvIn nms (W0 0 p) 0 .zero
    exact ⟨.zero (by simp [w, W0, bpush, bnew]), by simp [W0, bpush, bnew]⟩
  · refine ⟨by simp [W0, bpush, bnew], by simp [bpush, bnew], fun m v hm => ?_⟩
    have : m = 0 := by cases m <;> simp_all
    subst this; simp [vOf] at hm; subst hm
    show LvIn nms (W0 1 p) 1 (.succ (.param pn))
    refine ⟨.succ (by simp [w, W0, bpush, bnew]) (by simp [w, W0, bpush, bnew]) ?_, by simp [W0, bpush, bnew]⟩
    have e : w (W0 1 p) (3 * 1 + 1) = 0 := by simp [w, W0, bpush, bnew]
    rw [e]
    exact .param (by simp [w, W0, bpush, bnew]) (by simpa [w, W0, bpush, bnew] using hp)

theorem lt_bsize' {o : Buf} {x : UInt64} (h : x < bsize o) : x.toNat < o.length := by
  have := UInt64.lt_iff_toNat_lt.mp h
  simp [bsize] at this; omega

theorem bsize_lt {g : Buf} (hg : g.length < 2 ^ 64) {b : UInt64} (h : bsize g < b) : g.length < b.toNat := by
  have := UInt64.lt_iff_toNat_lt.mp h
  rwa [bsize_toNat hg] at this

/-- **`s11` is `simplify (subst [p] [v] ·)` into the growing arena.** The old arena is a prefix of the new one, the
node count stays exact, and the result node encodes `simplify (subst [p] [v] l)`. -/
theorem s11_sound {nms : List Name} {a : Buf} {na x p c : UInt64} {l : Level} {pn : Name} (hI : Inj nms)
    (hp : nms[p.toNat]? = some pn) (hc : c = 0 ∨ c = 1) (ha : a.length = 3 * na.toNat) (ha64 : a.length < 2 ^ 64)
    (hx : LvIn nms a x.toNat l) {b : Buf} {nb y : UInt64} (n : Nat) (hn : n = 4294967296) (h : s11F n a na x p c = (b, nb, y)) (hU : y ≠ U) :
    (∃ t, b = a ++ t) ∧ b.length = 3 * nb.toNat ∧ b.length < 2 ^ 41 ∧
      LvIn nms b y.toNat (Level.simplify (l.subst [pn] [vOf c pn])) := by
  obtain ⟨hW, hV⟩ := W0_ok (nms := nms) hc hp
  have hc1 : (c + 1).toNat = c.toNat + 1 := by rcases hc with rfl | rfl <;> decide
  simp only [s11F] at h
  rw [show (if (c == 0) = true then bpush (bpush (bpush bnew 0) 0) 0
    else bpush (bpush (bpush (bpush (bpush (bpush bnew 4) p) 0) 1) 0) 0) = W0 c p from rfl] at h
  by_cases g1 : bsize a < 1099511627776
  case neg => rw [iteF g1] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g1] at h
  have ha40 : a.length < 1099511627776 := bsize_lt ha64 g1
  have hcl : c.toNat ≤ 1 := by rcases hc with rfl | rfl <;> decide
  rcases he : e14 a na x with ⟨a1, x1⟩
  rw [he] at h
  simp only at h
  by_cases g0 : (x1 == 18446744073709551615) = true
  case pos => rw [iteT g0] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteF g0] at h
  obtain ⟨hx1, ha1⟩ := e14_ok ha (by omega) hx 4294967296 rfl (e14_F a na x ▸ he)
    (fun e => by subst e; exact g0 rfl)
  obtain ⟨hdl, h3⟩ := z3_all (nms := nms) (s := a1) (kb := bpush bnew p) (vb := bpush bnew c) (d0 := W0 c p)
    (u0 := c + 1) (ks := [pn]) (vs := [vOf c pn]) (by omega) (by omega) hW
    ⟨by simp [bpush, bnew], fun m hm => by
      have : m = 0 := by simp [bpush, bnew] at hm; omega
      subst this; simpa [bpush, bnew] using hp⟩
    (by simp [bpush, bnew]) hI rfl hV n
  rcases hz : z3 n a1 (bpush bnew p) (bpush bnew c) bnew (W0 c p) (c + 1) 0 with ⟨o, d⟩
  rw [hz] at h hdl h3
  simp only at h hdl h3
  by_cases g2 : x1 < bsize o
  case neg => rw [iteF g2] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g2] at h
  have hxo := lt_bsize' g2
  by_cases g3 : (bget o x1 == 18446744073709551615) = true
  case pos => rw [iteT g3] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteF g3] at h
  have hd : LvIn nms d (bget o x1).toNat (l.subst [pn] [vOf c pn]) := by
    have := h3 x1.toNat l hxo hx1.1
    simp only [UInt64.ofNat_toNat] at this
    rcases this with e | e
    · exact absurd (by simp [e, U]) g3
    · exact e
  obtain ⟨⟨un, hgu, hun⟩, h6⟩ := z6_all (nms := nms) (s := d) (by rw [hW] at hdl; omega) n
  rcases hz6 : z6 n d bnew bnew 0 0 with ⟨q, g⟩
  rw [hz6] at h hgu h6
  simp only at h hgu h6
  by_cases g4 : bget o x1 < bsize q
  case neg => rw [iteF g4] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g4] at h
  by_cases g5 : (bget q (bget o x1) == 18446744073709551615) = true
  case pos => rw [iteT g5] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteF g5] at h
  have hg : LvIn nms g (bget q (bget o x1)).toNat (Level.simplify (l.subst [pn] [vOf c pn])) := by
    have := h6 (bget o x1).toNat _ (lt_bsize' g4) hd.1
    simp only [UInt64.ofNat_toNat] at this
    rcases this with e | e
    · exact absurd (by simp [e, U]) g5
    · exact e
  by_cases g6 : bsize g < 1099511627776
  case neg => rw [iteF g6] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g6] at h
  have hg40 : g.length < 1099511627776 := bsize_lt (by omega) g6
  obtain ⟨m, hm, hmn, -⟩ := c10_eq g na (by omega) n a 0 0 na (by simp) (by subst hn; omega)
  rw [hm] at h
  simp only at h
  by_cases g7 : (bsize (a ++ cp g na 0 m) == bsize a + bsize g) = true
  case neg => rw [iteF g7] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g7] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hb, hnb, hy⟩ := h
  subst hb hnb hy
  have hlen : (a ++ cp g na 0 m).length = a.length + g.length := by
    have hl : (a ++ cp g na 0 m).length = a.length + 3 * m := by rw [List.length_append, cp_len]
    have e := congrArg UInt64.toNat (beq_iff_eq.mp g7)
    have b1 : (bsize (a ++ cp g na 0 m)).toNat = a.length + 3 * m := by
      have h64 : (a ++ cp g na 0 m).length < 2 ^ 64 := by rw [hl]; subst hn; omega
      rw [bsize_toNat h64, hl]
    have b2 : (bsize a).toNat = a.length := bsize_toNat ha64
    have b3 : (bsize g).toNat = g.length := bsize_toNat (show g.length < 2 ^ 64 by omega)
    have hh : a.length + g.length < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, b1, b2, b3, Nat.mod_eq_of_lt hh] at e
    omega
  have hm3 : 3 * m = g.length := by rw [List.length_append, cp_len] at hlen; omega
  have hy3 := hg.2
  refine ⟨⟨_, rfl⟩, ?_, by omega, ?_⟩
  · rw [hlen]; simp [UInt64.toNat_add]; omega
  · have e : (na + bget q (bget o x1)).toNat = na.toNat + (bget q (bget o x1)).toNat := by
      simp [UInt64.toNat_add]; omega
    rw [e]
    exact ⟨LvAt.copy a ha (by omega) hg.1 (by omega), by rw [hlen]; omega⟩

/-- the headline form, for `s11` itself -/
theorem s11_ok {nms : List Name} {a : Buf} {na x p c : UInt64} {l : Level} {pn : Name} (hI : Inj nms)
    (hp : nms[p.toNat]? = some pn) (hc : c = 0 ∨ c = 1) (ha : a.length = 3 * na.toNat) (ha64 : a.length < 2 ^ 64)
    (hx : LvIn nms a x.toNat l) {b : Buf} {nb y : UInt64} (h : s11 a na x p c = (b, nb, y)) (hU : y ≠ U) :
    (∃ t, b = a ++ t) ∧ b.length = 3 * nb.toNat ∧ b.length < 2 ^ 41 ∧
      LvIn nms b y.toNat (Level.simplify (l.subst [pn] [vOf c pn])) :=
  s11_sound hI hp hc ha ha64 hx 4294967296 rfl (s11_F a na x p c ▸ h) hU

end Depfree
