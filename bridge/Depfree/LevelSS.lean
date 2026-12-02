import Depfree.LevelEq

/-! DEPFREE M1, `imax` arms part 2: `ss` = `simplify (subst [p] [v] x)` placed into the SAME (growing) arena, for
`byCases` (v = `zero` or `succ (param p)`).

`s11 a na x p c` (arena `a` with `na` nodes, node `x`, param id `p`, `c` = 0 for `zero` / 1 for `succ (param p)`):
`z3` (subst) and `z6` (simplify) run into scratch arenas; `c10` then appends the whole simplified arena to `a`,
shifting child indices by `na`. Result `(a', na', y)`: `y` is the new node, or `U` (fuel, overflow, or a guard).
Guards: `a` and the simplified arena below 2^40 words, so every index sum is exact. -/

set_option linter.unusedVariables false

-- nk:begin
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
  if bsize a < 1099511627776 then
  (let (o, d) := z3 4294967296 a (bpush bnew p) (bpush bnew c) bnew w (c + 1) 0;
  if x < bsize o then
    (let h := bget o x;
      if h == 18446744073709551615 then (a, na, 18446744073709551615) else
      let (q, g) := z6 4294967296 d bnew bnew 0 0;
      if h < bsize q then
        (let y := bget q h;
          if y == 18446744073709551615 then (a, na, 18446744073709551615) else
          if bsize g < 1099511627776 then
            (let (b, u) := c10 4294967296 a g na 0 na;
              if bsize b == bsize a + bsize g then (b, u, na + y) else (a, na, 18446744073709551615))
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

/-- `s11` with its loop fuels abstracted (so no proof step can unfold the 2^32 literal) -/
def s11F (n : Nat) (a : Buf) (na x p c : UInt64) : Buf × UInt64 × UInt64 :=
  let w := (if c == 0 then bpush (bpush (bpush bnew 0) 0) 0
    else bpush (bpush (bpush (bpush (bpush (bpush bnew 4) p) 0) 1) 0) 0);
  if bsize a < 1099511627776 then
  (let (o, d) := z3 n a (bpush bnew p) (bpush bnew c) bnew w (c + 1) 0;
  if x < bsize o then
    (let h := bget o x;
      if h == 18446744073709551615 then (a, na, 18446744073709551615) else
      let (q, g) := z6 n d bnew bnew 0 0;
      if h < bsize q then
        (let y := bget q h;
          if y == 18446744073709551615 then (a, na, 18446744073709551615) else
          if bsize g < 1099511627776 then
            (let (b, u) := c10 n a g na 0 na;
              if bsize b == bsize a + bsize g then (b, u, na + y) else (a, na, 18446744073709551615))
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

theorem bsize_toNat {g : Buf} (hg : g.length < 2 ^ 64) : (bsize g).toNat = g.length := by
  simp [bsize, Nat.mod_eq_of_lt hg]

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
  obtain ⟨hdl, h3⟩ := z3_all (nms := nms) (s := a) (kb := bpush bnew p) (vb := bpush bnew c) (d0 := W0 c p)
    (u0 := c + 1) (ks := [pn]) (vs := [vOf c pn]) (by omega) (by omega) hW
    ⟨by simp [bpush, bnew], fun m hm => by
      have : m = 0 := by simp [bpush, bnew] at hm; omega
      subst this; simpa [bpush, bnew] using hp⟩
    (by simp [bpush, bnew]) hI rfl hV n
  rcases hz : z3 n a (bpush bnew p) (bpush bnew c) bnew (W0 c p) (c + 1) 0 with ⟨o, d⟩
  rw [hz] at h hdl h3
  simp only at h hdl h3
  by_cases g2 : x < bsize o
  case neg => rw [iteF g2] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g2] at h
  have hxo := lt_bsize' g2
  by_cases g3 : (bget o x == 18446744073709551615) = true
  case pos => rw [iteT g3] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteF g3] at h
  have hd : LvIn nms d (bget o x).toNat (l.subst [pn] [vOf c pn]) := by
    have := h3 x.toNat l hxo hx.1
    simp only [UInt64.ofNat_toNat] at this
    rcases this with e | e
    · exact absurd (by simp [e, U]) g3
    · exact e
  obtain ⟨⟨un, hgu, hun⟩, h6⟩ := z6_all (nms := nms) (s := d) (by rw [hW] at hdl; omega) n
  rcases hz6 : z6 n d bnew bnew 0 0 with ⟨q, g⟩
  rw [hz6] at h hgu h6
  simp only at h hgu h6
  by_cases g4 : bget o x < bsize q
  case neg => rw [iteF g4] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteT g4] at h
  by_cases g5 : (bget q (bget o x) == 18446744073709551615) = true
  case pos => rw [iteT g5] at h; simp only [Prod.mk.injEq] at h; exact absurd h.2.2.symm hU
  rw [iteF g5] at h
  have hg : LvIn nms g (bget q (bget o x)).toNat (Level.simplify (l.subst [pn] [vOf c pn])) := by
    have := h6 (bget o x).toNat _ (lt_bsize' g4) hd.1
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
  · have e : (na + bget q (bget o x)).toNat = na.toNat + (bget q (bget o x)).toNat := by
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
