/- Nano/Lexer/TypEnum: types with constructors in the types stage: which kind they are (`t311`), a constructor's name (`t312`), the constructors of an arm
(`t313`: their bits; `t316`, `t317`: the test written for them), Typ.lean, against `isM`, `isE`, `ctr?`, `arm`, `armW` (TypSpec.lean). -/
import Nano.Lexer.TypRead
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### the kinds of types -/
theorem isE_lt {c : Nat} (h : isE ss c = true) : 5 ≤ c := by
  rcases Nat.lt_or_ge c 5 with h' | h'
  · simp [isE, row, h'] at h
  · exact h'
/-- where the type template stands: before 24 for the plain types and the enums, at 1 for `UInt64` and the enums -/
theorem word_ok2 (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) :
    (bget u (p + 6) = 1 ↔ c = 1 ∨ isE ss c = true) ∧ (c ≠ 4 → (bget u (p + 6) < 24 ↔ norm c = 1 ∨ isE ss c = true)) := by
  rcases Nat.lt_or_ge c 5 with hc | hc
  · have e0 : isE ss c = false := by simp [isE, row, hc]
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨h, _⟩
    · have : bget u (0 + 16) = 1 := Wd.base.rd (r := 0) hu 16 (by simp)
      rw [show (10 : UInt64) + 6 = 0 + 16 by decide, this, e0]; decide
    · have : bget u (0 + 33) = 20 := Wd.base.rd (r := 0) hu 33 (by simp)
      rw [show (27 : UInt64) + 6 = 0 + 33 by decide, this, e0]; decide
    · have : bget u (0 + 43) = 23 := Wd.base.rd (r := 0) hu 43 (by simp)
      rw [show (37 : UInt64) + 6 = 0 + 43 by decide, this, e0]; decide
    · have : bget u (0 + 53) = 57 := Wd.base.rd (r := 0) hu 53 (by simp)
      rw [show (47 : UInt64) + 6 = 0 + 53 by decide, this, e0]; decide
    · omega
  · obtain ⟨s, -, -, r, a, a0, f, e, -, h3, -, -, -, -, E, -⟩ := h.en Wd hc
    have n1 : ¬ norm c = 1 := by rw [norm_eq (by omega)]; omega
    have := At.rdo (k := 6) h3 hu (by simp)
    rw [this]; simp only [List.getD_cons_zero]
    by_cases h1 : s.flds = []
    · rw [ite_eq_left h1] at E; simp [isE, r, h1, E]
    · rw [ite_eq_right h1] at E
      have a1 : a0 ≠ 1 := fun e => by rw [e] at E; simp at E
      have a2 : ¬ a0 < 24 := by rw [UInt64.lt_iff_toNat_lt]; simpa using E
      simp [isE, r, h1, a1, a2, n1]; omega
/-- the types that are a word for the parser -/
theorem word_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) : bget u (p + 6) = 1 ↔ c = 1 ∨ isE ss c = true := (word_ok2 hu Wd h).1
theorem word_okE (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) : bget u (p + 6) = 1 ↔ c = 1 ∨ isE ss c = true := by
  rcases h with ⟨rfl, rfl⟩ | h
  · have : bget u (0 + 6) = 0 := Wd.base.rd (r := 0) hu 6 (by simp)
    rw [this]; simp [isE, row]
  · exact word_ok hu Wd h
/-- the kinds, by the words of the rules -/
theorem kd_o (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) : kd ss c = 2 ↔ isO ss c = true := by
  rcases Nat.lt_or_ge c 5 with hc | hc
  · simp [kd, isO, row, hc]
  · obtain ⟨s, -, -, r, _, _, _, _, -, -, -, -, -, -, -, -, -, O⟩ := (h.get (by omega)).en Wd hc
    simp only [kd, isO, r, knd]
    constructor
    · intro h; split at h
      · cases h
      · split at h
        · split at h <;> cases h
        · split at h
          · assumption
          · cases h
    · intro h; simp [O h, h]
theorem kd_q (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) : kd ss c = 4 ↔ isQ ss c = true := by
  rcases Nat.lt_or_ge c 5 with hc | hc
  · simp [kd, isQ, row, hc]
  · obtain ⟨s, -, -, r, _, _, _, _, -, -, -, -, -, -, -, -, Q, -⟩ := (h.get (by omega)).en Wd hc
    simp only [kd, isQ, r, knd]
    by_cases h1 : s.ctrs = []
    · simp [h1]
    · by_cases h2 : s.eq = true
      · simp [h1, h2, Q h2]
      · simp only [h1, h2, ite_false, Bool.false_eq_true, Bool.and_false]
        split
        · simp
        · split <;> simp
theorem isO_isM (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) (hO : isO ss c = true) : isM ss c = true := by
  have := (kd_o Wd h).2 hO
  cases e : isM ss c with
  | true => rfl
  | false => rw [kd0.2 e] at this; cases this
/-- `t322` recognises the enum `%` -/
theorem t322_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) : t322 t u p = if isB ss c then 1 else 0 := by
  unfold t322; rw [t311_ok hu Wd h]
  cases hM : isM ss c with
  | false =>
    have : isB ss c = false := by
      unfold isM at hM; unfold isB; split at hM <;> simp_all
    simp [kd0.2 hM, this]
  | true =>
  have hk : kd ss c ≠ 0 := fun h => by rw [kd0.1 h] at hM; cases hM
  have hc := isM_lt hM
  obtain ⟨s, hP, e, r, -⟩ := (h.get (by omega)).en Wd hc
  obtain ⟨q, x, A, -, m, r', hn, hi, -⟩ := Wd.nam _ _ _ hP e
  have x1 : bget u (p + 1) = x := A.rd hu 1 (by simp)
  have eB : isB ss c = (m == [1, 37, 0]) := by
    have := hM; simp only [isM, r] at this
    simp only [isB, r, this, hn, Bool.true_and]; simp
  simp only [hk, ite_false, x1, eB, beq_iff_eq]
  obtain ⟨-, ⟨b0, rfl⟩ | ⟨b, m', b1, b2, rfl, i2, -, h2⟩⟩ := name_cases ht hi
  · simp [b0]
  simp only [b1, b2, ite_true]
  obtain ⟨-, ⟨b0, rfl⟩ | ⟨b', m'', b3, -, rfl, -⟩⟩ := name_cases ht h2
  · by_cases a : b = 37 <;> simp [b0, a]
  · by_cases a : b = 37 <;> simp [b3, a]
theorem nc_le (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (he : isM ss c = true) : nc ss c ≤ 244 := by
  obtain ⟨_, _, _, _, _, _, _, _, n, _, _, _, _, _, _, h62, _⟩ := h.ctr Wd he; omega

/-! ### a constructor's name -/
/-- the constructor after the dot: `ps` are the pieces there -/
def ctrT (ss : List S) (c : Nat) : List W → Option (Nat × Nat)
  | [y] => (row ss c).bind fun s => (s.ctrs.findIdx? fun x => x == y).map fun i => (c, i)
  | _ => none
theorem cends_find (p : W) (b : Nat) (cs : List W) (ar : List Nat) : (cends b cs ar).findIdx? (fun f => f.1 == p) = cs.findIdx? fun f => f == p := by
  induction cs generalizing b ar with
  | nil => rfl
  | cons c cs ih => simp only [cends, List.findIdx?_cons, ih]
/-- what `t312` finds -/
def CtrOk (ss : List S) (P : List UInt64) (res : Option (Nat × Nat)) (p : UInt64 × UInt64) : Prop :=
  match res with
  | none => p.1 = 0
  | some (c, k) => p.1 ≠ 0 ∧ TyR P c p.1 ∧ p.2 = UInt64.ofNat k ∧ k < nc ss c ∧ isM ss c = true
theorem ctrT_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {d x : UInt64} (hd : ExR P c d) {ps : List W}
    (hx : isM ss c = true → PathAt t x ps) (f : UInt64) (hf : f = if t311 u d == 0 then 0 else if bget t x == 0 then 0 else if t201 16777216 t (x + 2) == 0 then 0
      else t203 16777216 t u (x + 2) (bget u (d + 10)) (bget u (d + 11))) :
    CtrOk ss P (ctrT ss c ps) (if f == 0 then (0, 0) else (d, (f - bget u (d + 10)) >>> 1)) := by
  have T := t311_ok hu Wd hd
  have no : f = 0 → ctrT ss c ps = none → CtrOk ss P (ctrT ss c ps) (if f == 0 then (0, 0) else (d, (f - bget u (d + 10)) >>> 1)) := fun h1 h2 => by
    rw [h1, h2]; simp [CtrOk]
  by_cases he : isM ss c = true
  rotate_left
  · have he : isM ss c = false := by simpa using he
    refine no (by rw [hf, T]; simp [kd0.2 he]) ?_
    rcases ps with _ | ⟨y, _ | ⟨_, _⟩⟩
    · rfl
    · simp only [ctrT]
      cases r : row ss c with
      | none => rfl
      | some s =>
        have : s.ctrs = [] := by simpa [isM, r] using he
        simp [this]
    · rfl
  have hk : kd ss c ≠ 0 := fun h => by rw [kd0.1 h] at he; cases he
  have hd' : TyR P c d := hd.get (by have := isM_lt he; omega)
  obtain ⟨s, fa, _, a, b, r, -, -, n1, -, -, -, A, ha, R, n2, -⟩ := hd'.ctr Wd he
  have d10 : bget u (d + 10) = a := by simpa using At.rdo (k := 10) A hu (by simp)
  have d11 : bget u (d + 11) = b := by
    have := At.rdo (k := 11) (At.right (a := [a]) A) hu (by simp); simpa using this
  simp only [T, hk, beq_iff_eq, d10, d11, ite_false] at hf ⊢
  obtain ⟨x0, xl, X⟩ := hx he
  rcases X with ⟨h1, rfl⟩ | ⟨m, rr, h1, h2, h3, rfl⟩
  · have := no (by rw [hf, h1]; rfl) rfl; simp only [d10, beq_iff_eq] at this; exact this
  have x2 : (x + 2).toNat = x.toNat + 2 := add2 (by omega)
  have T2 := t201_ok ht 16777216 (x + 2) m rr (by omega) h3
  by_cases hp : (pieces m).length = 1
  rotate_left
  · have := no (by rw [hf, h1, T2]; simp [hp])
    simp only [d10, beq_iff_eq] at this; refine this ?_
    rcases e : pieces m with _ | ⟨y, _ | ⟨_, _⟩⟩
    · rfl
    · rw [e] at hp; exact absurd rfl hp
    · rfl
  have e := pieces_one h3 hp
  simp only [h1, T2, hp, ite_true, show ¬ ((1 : UInt64) = 0) by decide, ite_false] at hf
  have G := t203_gen (key := Prod.fst) (fun _ _ _ h => h.2.1) ht hu (i := x + 2) (by omega) h3 e _ 16777216 a b (by rw [cends_len]; omega) (by omega) R
  rw [← hf, cends_find] at G
  rw [e]; simp only [ctrT, r, Option.bind_some]
  cases ef : s.ctrs.findIdx? (fun f => f == 14 :: m) with
  | none => rw [ef] at G; simp only at G; simp [G, CtrOk]
  | some k =>
    rw [ef] at G; obtain ⟨y, z, q, g1, g2, g3, -⟩ := G
    have kl : k < s.ctrs.length := by rw [← cends_len]; exact (List.getElem?_eq_some_iff.1 g1).1
    simp only [Option.map_some, CtrOk, beq_iff_eq, g2, ite_false]
    refine ⟨?_, hd', ?_, by omega, he⟩
    · intro h; have := (hd'.pos Wd).2.1; rw [h] at this; simp at this
    · apply UInt64.toNat_inj.1
      have : a ≤ f := by rw [UInt64.le_iff_toNat_le]; omega
      rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ this, g3]
      simp [Nat.shiftRight_eq_div_pow]; omega

/-- `%o.` in front of a name -/
theorem on_iff (ht : Txt t) {i : UInt64} {m r : W} (H : identTok (t.drop i.toNat) = some (m, r)) :
    if t258 3 t i 0 = 2453294 then ∃ m', m = 1 :: 37 :: 1 :: 111 :: 1 :: 46 :: m' ∧ (i + 4).toNat = i.toNat + 4 ∧ PathAt t (i + 4) (pieces m') else ∀ y ys, pieces m ≠ DotSpec.ON :: y :: ys := by
  have L := ht.1
  have step : ∀ (n : Nat) (i a : UInt64), bget t i = 1 → t258 (n + 1) t i a = t258 n t (i + 2) (a * 256 + bget t (i + 1)) := fun n i a h => by simp [t258, h]
  have stop : ∀ (n : Nat) (i a : UInt64), bget t i = 0 → t258 n t i a = a := fun n i a h => by cases n <;> simp [t258, h]
  have hB : ∀ {i : UInt64}, i.toNat < t.length → (bget t i).toNat < 256 := fun h => by
    rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact ht.2.1 _ (List.getElem_mem h)
  obtain ⟨-, C⟩ := name_cases L H
  rcases C with ⟨c0, rfl⟩ | ⟨b1, m1, c1, c2, rfl, c3, c4, h4⟩
  · rw [stop _ _ _ c0, ite_eq_right (by decide)]; intro y ys h; rw [pieces_end] at h; injection h with _ h; cases h
  have B1 := hB (i := i + 1) (by rw [add1 (by omega)]; omega); rw [c2] at B1
  rw [step 2 _ _ c1, c2]
  obtain ⟨-, C⟩ := name_cases L h4
  rcases C with ⟨d0, rfl⟩ | ⟨b2, m2, d1, d2, rfl, d3, d4, h5⟩
  · rw [stop _ _ _ d0, ite_eq_right (by intro e; have := congrArg UInt64.toNat e; simp [UInt64.toNat_add, UInt64.toNat_mul] at this; omega)]
    intro y ys h
    by_cases e : b1 = 46
    · rw [e, pieces_dot] at h; injection h with h _; cases h
    · obtain ⟨p, ps, e1, e2⟩ := pieces_ch e [0]; rw [pieces_end] at e1; injection e1 with _ e1; rw [e2, ← e1] at h; injection h with _ h; cases h
  have B2 := hB (i := i + 2 + 1) (by rw [add1 (by omega)]; omega); rw [d2] at B2
  rw [step 1 _ _ d1, d2]
  obtain ⟨l3, C⟩ := name_cases L h5
  -- the shape of a name with this first piece
  have sh : ∀ y ys, pieces (1 :: b1 :: 1 :: b2 :: m2) = DotSpec.ON :: y :: ys → b1 = 37 ∧ b2 = 111 ∧ ∃ ps, pieces m2 = [14, 0] :: ps := by
    intro y ys h
    have n1 : b1 ≠ 46 := by intro e; rw [e, pieces_dot] at h; injection h with h _; cases h
    obtain ⟨p, ps, e1, e2⟩ := pieces_ch n1 (1 :: b2 :: m2)
    rw [e2] at h; injection h with h h'; subst h'
    have n2 : b2 ≠ 46 := by intro e; rw [e, pieces_dot] at e1; injection e1 with e1 _; rw [← e1] at h; cases h
    obtain ⟨p', ps', e3, e4⟩ := pieces_ch n2 m2
    rw [e4] at e1; injection e1 with e1 e5; subst e1
    simp only [DotSpec.ON, List.drop_succ_cons, List.drop_zero, List.cons.injEq, true_and] at h
    refine ⟨h.1, h.2.1, ps', ?_⟩
    rw [e3, pieces_head e3, h.2.2]
  rcases C with ⟨e0, rfl⟩ | ⟨b3, m3, e1, e2, rfl, e3, e4, h6⟩
  · rw [stop _ _ _ e0, ite_eq_right (by intro e; have := congrArg UInt64.toNat e; simp [UInt64.toNat_add, UInt64.toNat_mul] at this; omega)]
    intro y ys h
    have n1 : b1 ≠ 46 := by intro e; rw [e, pieces_dot] at h; injection h with h _; cases h
    obtain ⟨p, ps, e1, e2⟩ := pieces_ch n1 [1, b2, 0]
    rw [e2] at h; injection h with h h'; subst h'
    have n2 : b2 ≠ 46 := by intro e; rw [e, pieces_dot] at e1; injection e1 with e1 _; rw [← e1] at h; cases h
    obtain ⟨p', ps', e3, e4⟩ := pieces_ch n2 [0]
    rw [e4] at e1; rw [pieces_end] at e3; injection e3 with _ e3; subst e3; injection e1 with _ e1; cases e1
  have B3 := hB (i := i + 2 + 2 + 1) (by rw [add1 (by omega)]; omega); rw [e2] at B3
  rw [step 0 _ _ e1, e2]
  have i4 : i + 2 + 2 = i + 4 := by rw [UInt64.add_assoc]; rfl
  rw [i4] at e1 e2 e3 h6 d3
  show if ((0 * 256 + b1) * 256 + b2) * 256 + b3 = 2453294 then _ else _
  by_cases hb : b1 = 37 ∧ b2 = 111 ∧ b3 = 46
  · obtain ⟨rfl, rfl, rfl⟩ := hb
    rw [ite_eq_left (by decide)]
    exact ⟨m3, rfl, by omega, by omega, by omega, .inr ⟨m3, r, e1, e2, h6, rfl⟩⟩
  · rw [ite_eq_right]
    · intro y ys h
      obtain ⟨g1, g2, ps, g3⟩ := sh y ys h
      refine hb ⟨g1, g2, ?_⟩
      refine Classical.byContradiction fun e => ?_
      obtain ⟨p', ps', _, e4⟩ := pieces_ch e m3
      rw [e4] at g3; injection g3 with g3 _; cases g3
    · intro e; have := congrArg UInt64.toNat e; simp [UInt64.toNat_add, UInt64.toNat_mul] at this
      exact hb ⟨UInt64.toNat_inj.1 (by simp; omega), UInt64.toNat_inj.1 (by simp; omega), UInt64.toNat_inj.1 (by simp; omega)⟩
theorem t312_ok (htx : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {h ep i : UInt64} {env : List (W × Nat)} (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432)
    {e : Nat} (he : ExR P e ep) {m r : W} (hi : 0 < i.toNat) (H : identTok (t.drop i.toNat) = some (m, r)) : CtrOk ss P (ctr? ss env e (14 :: m)) (t312 t u h ep i) := by
  have ht := htx.1
  have E0 : ExR P 0 0 := .inl ⟨rfl, rfl⟩
  have i00 : ¬ i = 0 := fun e => by rw [e] at hi; simp at hi
  have OI := on_iff htx H
  obtain ⟨li, C⟩ := name_cases ht H
  have d0 : t311 u 0 = 0 := rfl
  by_cases hon : t258 3 t i 0 = 2453294
  · rw [ite_eq_left hon] at OI
    obtain ⟨m', rfl, i4, PA⟩ := OI
    have g0 : ¬ i + 4 = 0 := fun e => by rw [e] at i4; simp at i4
    have gi : ¬ i + 4 = i := fun e => by have := congrArg UInt64.toNat e; omega
    have spec : ctr? ss env e (14 :: 1 :: 37 :: 1 :: 111 :: 1 :: 46 :: m') = if isO ss e = true then ctrT ss e (pieces m') else none := by
      have : pieces (1 :: 37 :: 1 :: 111 :: 1 :: 46 :: m') = DotSpec.ON :: pieces m' := by
        rw [pieces, ite_eq_right (by decide), pieces, ite_eq_right (by decide), pieces_dot]; rfl
      simp only [ctr?, List.tail_cons, this]
      rcases pieces m' with _ | ⟨y, _ | ⟨_, _⟩⟩
      · simp [ctrT]
      · simp only [show ¬ DotSpec.ON = [14, 0] by decide, ite_false, ite_true]; cases isO ss e <;> rfl
      · simp [ctrT]
    rw [spec]
    simp only [t312, hon, beq_self_eq_true, ite_true, beq_iff_eq, g0, gi, ite_false, t311_ok hu Wd he, kd_o Wd he]
    cases hO : isO ss e with
    | false => simp [d0, CtrOk]
    | true =>
      have := ctrT_ok ht hu Wd (d := ep) (x := i + 4) he (fun _ => PA) _ rfl
      simpa only [ite_true, beq_iff_eq] using this
  rw [ite_eq_right hon] at OI
  -- a name that does not start with a dot
  have other : (if bget t i == 1 then bget t (i + 1) else 0) ≠ 46 → (∀ n ps, pieces m = n :: ps → ps = [] ∨ n ≠ [14, 0]) → CtrOk ss P (ctr? ss env e (14 :: m)) (t312 t u h ep i) := by
    intro hb hn
    rcases ep : pieces m with _ | ⟨n, ps⟩
    · exact absurd ep (pieces_ne m)
    have hn := hn n ps ep
    have hon' : ps = [] ∨ n ≠ DotSpec.ON := by
      rcases ps with _ | ⟨y, ys⟩
      · exact .inl rfl
      · exact .inr fun e => OI y ys (by rw [ep, e])
    have SC := scope_ok ht hu hi H ep Sc hh
    simp only [t312, beq_iff_eq] at hb ⊢
    simp only [hon, hb, ite_false, ite_true, show ¬ (0 : UInt64) = i from fun e => i00 e.symm]
    generalize t202 16777216 t u i h = q at SC ⊢
    cases el : env.lookup n with
    | some c =>
      rw [el] at SC; obtain ⟨-, q', x', pt, S1, S2, -⟩ := SC
      have k2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at k2
      simp only [S1, k2, ite_false, show ¬ ((0 : UInt64) = 2) by decide, d0, ite_true]
      have : ctr? ss env e (14 :: m) = none := by
        simp only [ctr?, List.tail_cons, ep]
        rcases ps with _ | ⟨y, _ | ⟨_, _⟩⟩
        · rfl
        · simp only [hn.resolve_left (by simp), hon'.resolve_left (by simp), ite_false, el, Option.isSome_some, ite_true, Option.bind_none]
        · rfl
      rw [this]; simp [CtrOk]
    | none =>
      rw [el] at SC; simp only at SC
      have spec : ctr? ss env e (14 :: m) = (codeOf ss n).bind fun c => ctrT ss c ps := by
        simp only [ctr?, List.tail_cons, ep]
        rcases ps with _ | ⟨y, _ | ⟨_, _⟩⟩
        · cases codeOf ss n <;> rfl
        · simp only [hn.resolve_left (by simp), hon'.resolve_left (by simp), ite_false, el, Option.isSome_none, Bool.false_eq_true]; rfl
        · cases codeOf ss n <;> rfl
      cases ec : codeOf ss n with
      | some c =>
        rw [ec] at SC; obtain ⟨q', x', pt, S1, S2, S3, S4, S5, -⟩ := SC
        have k2 := S2.rd hu 2 (by simp); have k1 := S2.rd hu 1 (by simp)
        simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at k1 k2
        rw [spec, ec]
        simp only [S1, k2, k1, ite_false, ite_true, Option.bind_some]
        have := ctrT_ok ht hu Wd (d := q) (x := t200 16777216 t i x') (.inr S3) (fun _ => S5) _ rfl
        simpa only [beq_iff_eq] using this
      | none =>
        have K : ¬ q = 0 → ¬ bget u (q + 2) = 2 := by
          intro q0; rw [ec] at SC; simp only at SC
          split at SC
          · obtain ⟨S1, _, _, _, _, _, S2, -⟩ := SC
            have k2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at k2
            rw [k2]; decide
          · exact absurd SC q0
        have : (if q = 0 then (0 : UInt64) else if bget u (q + 2) = 2 then q else 0) = 0 := by
          split
          · rfl
          · rename_i h; rw [ite_eq_right (K h)]
        rw [spec, ec, this]; simp [CtrOk, d0]
  rcases C with ⟨i0, rfl⟩ | ⟨c, m', i1, i2, rfl, i3, i4, i5⟩
  · exact other (by simp [i0]) (fun n ps h => by rw [pieces_end] at h; injection h with _ h; exact .inl h.symm)
  by_cases hc : c = 46
  rotate_left
  · refine other (by simp [i1, i2, hc]) (fun n ps h => .inr ?_)
    obtain ⟨p, ps', e1, e2⟩ := pieces_ch hc m'
    rw [e2] at h; injection h with h _; rw [← h]; simp
  subst hc
  have spec : ctr? ss env e (14 :: 1 :: 46 :: m') = ctrT ss e (pieces m') := by
    simp only [ctr?, List.tail_cons, pieces_dot]
    rcases pieces m' with _ | ⟨y, _ | ⟨_, _⟩⟩
    · rfl
    · simp only [ite_true, Option.bind_some]; rfl
    · rfl
  rw [spec]
  have := ctrT_ok ht hu Wd (d := ep) (x := i) he (ps := pieces m') (fun _ => ⟨hi, li, .inr ⟨m', r, i1, i2, i5, rfl⟩⟩) _ rfl
  simpa only [t312, hon, i1, i2, beq_self_eq_true, ite_true, beq_iff_eq, ite_false, i00] using this

/-! ### the bits of the constructors -/
theorem mask0 (N : Nat) : MaskR 0 [] N := by
  refine ⟨fun k h => ?_, ?_⟩
  · cases h
  · split <;> simp
theorem bits_full {m : UInt64} {l : List Nat} {N : Nat} (h : (∀ k, m.toNat.testBit k = l.contains k) ∧ ∀ k ∈ l, k < N) (hN : N ≤ 62) : m = (1 <<< UInt64.ofNat N) - 1 ↔ (List.range N).all l.contains = true := by
  have e : ((1 : UInt64) <<< UInt64.ofNat N - 1).toNat = 2 ^ N - 1 := by
    have p : 2 ^ N ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) hN
    have p0 : 0 < 2 ^ N := Nat.two_pow_pos N
    have s : ((1 : UInt64) <<< UInt64.ofNat N).toNat = 2 ^ N := by
      rw [UInt64.toNat_shiftLeft]; simp only [UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.one_shiftLeft]
      rw [show N % 2 ^ 64 % 64 = N by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, s]; simp; omega), s]; rfl
  rw [← UInt64.toNat_inj, e, List.all_eq_true]
  constructor
  · intro h' k hk; rw [← h.1 k, h', Nat.testBit_two_pow_sub_one]; simpa using hk
  · intro h'; apply Nat.eq_of_testBit_eq; intro k
    rw [h.1 k, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < N
    · rw [h' k (by simpa using hk)]; simp [hk]
    · have : l.contains k = false := by
        cases c : l.contains k with
        | false => rfl
        | true => exact absurd (h.2 k (by simpa using c)) hk
      rw [this]; simp [hk]
theorem bits_bit {m : UInt64} {l : List Nat} {N k : Nat} (h : (∀ k, m.toNat.testBit k = l.contains k) ∧ ∀ k ∈ l, k < N) (hk : k < N) (hN : N ≤ 62) : (m >>> UInt64.ofNat k) &&& 1 = 0 ↔ l.contains k = false := by
  rw [← h.1 k, ← UInt64.toNat_inj]
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.testBit]
  rw [show k % 2 ^ 64 % 64 = k by omega, Nat.and_comm]
  have := Nat.one_and_eq_mod_two (m.toNat >>> k)
  rw [this]; rcases Nat.mod_two_eq_zero_or_one (m.toNat >>> k) with h | h <;> simp [h]
theorem bits_add {m : UInt64} {l : List Nat} {N k : Nat} (h : (∀ k, m.toNat.testBit k = l.contains k) ∧ ∀ k ∈ l, k < N) (hk : k < N) (hN : N ≤ 62) : (∀ j, (m ||| (1 <<< UInt64.ofNat k)).toNat.testBit j = (k :: l).contains j) ∧ ∀ j ∈ k :: l, j < N := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · have s : ((1 : UInt64) <<< UInt64.ofNat k).toNat = 2 ^ k := by
      have p : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [UInt64.toNat_shiftLeft]; simp only [UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.one_shiftLeft]
      rw [show k % 2 ^ 64 % 64 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_or, Nat.testBit_or, s, h.1 j, Nat.testBit_two_pow, List.contains_cons]
    by_cases e : k = j
    · simp [e]
    · simp [e, Ne.symm e]
  · rcases List.mem_cons.1 hj with rfl | hj
    · exact hk
    · exact h.2 j hj

theorem lt63 {N : Nat} (hN : N ≤ 244) : UInt64.ofNat N < 63 ↔ N ≤ 62 := by
  rw [UInt64.lt_iff_toNat_lt]; simp only [UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
/-- the constructors `l` of a type with more than 62 are the first ones, and there is none twice -/
theorem firsts {l : List Nat} {N : Nat} (h1 : ∀ k ∈ l, k < N) (h2 : ∀ k, l.contains k = decide (k < l.length)) : l.length ≤ N := by
  by_cases h : l.length = 0
  · omega
  have : l.contains (l.length - 1) = true := by rw [h2]; simp; omega
  have := h1 _ (by simpa using this); omega
theorem mask_full {m : UInt64} {l : List Nat} {N : Nat} (h : MaskR m l N) (hN : N ≤ 244) : m = i26 (UInt64.ofNat N) ↔ (List.range N).all l.contains = true := by
  obtain ⟨h1, h2⟩ := h
  unfold i26
  by_cases c : N ≤ 62
  · rw [if_pos c] at h2; rw [ite_eq_left ((lt63 hN).2 c)]; exact bits_full ⟨h2, h1⟩ c
  rw [if_neg c] at h2; rw [ite_eq_right (fun x => c ((lt63 hN).1 x)), ← UInt64.toNat_inj, h2.1, List.all_eq_true]
  have := firsts h1 h2.2
  rw [show (UInt64.ofNat N).toNat = N by simp; omega]
  constructor
  · intro e k hk; rw [h2.2, e]; simpa using hk
  · intro e; have := e (N - 1) (by simp; omega); rw [h2.2] at this; simp at this; omega
/-- the arm of `k` may come behind `m` -/
theorem mask_bit {m : UInt64} {l : List Nat} {N k : Nat} (h : MaskR m l N) (hk : k < N) (hN : N ≤ 244) : i24 (UInt64.ofNat N) (UInt64.ofNat k) m = 0 ↔ ¬ (l.contains k = true ∨ (62 < N ∧ k ≠ l.length)) := by
  obtain ⟨h1, h2⟩ := h
  unfold i24
  by_cases c : N ≤ 62
  · rw [if_pos c] at h2; rw [ite_eq_left ((lt63 hN).2 c), bits_bit ⟨h2, h1⟩ hk c]; simp; omega
  rw [if_neg c] at h2; rw [ite_eq_right (fun x => c ((lt63 hN).1 x))]
  have := firsts h1 h2.2
  have e : (UInt64.ofNat k == m) = decide (k = l.length) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, h2.1]; simp; omega
  rw [e, h2.2]; by_cases a : k = l.length <;> simp [a]; omega
theorem mask_add {m : UInt64} {l : List Nat} {N k : Nat} (h : MaskR m l N) (hk : k < N) (hN : N ≤ 244) (hs : ¬ (l.contains k = true ∨ (62 < N ∧ k ≠ l.length))) :
    MaskR (i25 (UInt64.ofNat N) (UInt64.ofNat k) m) (k :: l) N := by
  obtain ⟨h1, h2⟩ := h
  unfold i25
  by_cases c : N ≤ 62
  · rw [if_pos c] at h2; rw [ite_eq_left ((lt63 hN).2 c)]
    have := bits_add ⟨h2, h1⟩ hk c
    exact ⟨this.2, by rw [if_pos c]; exact this.1⟩
  rw [if_neg c] at h2; rw [ite_eq_right (fun x => c ((lt63 hN).1 x))]
  have := firsts h1 h2.2
  have a : k = l.length := by omega
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases List.mem_cons.1 hj with rfl | hj
    · exact hk
    · exact h1 j hj
  rw [if_neg c]
  refine ⟨by rw [UInt64.toNat_add, h2.1]; simp; omega, fun j => ?_⟩
  rw [List.contains_cons, h2.2, a, List.length_cons, Bool.eq_iff_iff]; simp; omega

/-! ### the constructors of an arm -/
/-- `i23`: the number of constructors -/
theorem i23_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {cp : UInt64} (hc : TyR P c cp) (hE : isM ss c = true) : i23 u cp = UInt64.ofNat (nc ss c) := by
  obtain ⟨sr, _, _, ra, rb, n0, -, -, n1, -, -, -, R1, R2, R3, R4, -⟩ := hc.ctr Wd hE
  have d10 : bget u (cp + 10) = ra := by simpa using At.rdo (k := 10) R1 (by omega) (by simp)
  have d11 : bget u (cp + 11) = rb := by simpa using At.rdo (k := 11) (At.right (a := [ra]) R1) (by omega) (by simp)
  have := (R3.lt (by omega)).1; rw [cends_len] at this
  unfold i23; rw [d10, d11]
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), this, n1]
  simp [Nat.shiftRight_eq_div_pow]; omega
/-- `t381`: the words 8 from `i` on -/
theorem t381_ok (L : t.length < 16777216) : ∀ (n : Nat) (i : UInt64), t.length - i.toNat < n → i.toNat ≤ t.length →
    (t381 n t i).toNat = i.toNat + ((t.drop i.toNat).takeWhile (· == 8)).length ∧ t.drop (t381 n t i).toNat = (t.drop i.toNat).dropWhile (· == 8) ∧ (t381 n t i).toNat ≤ t.length
  | 0, _, h, _ => by omega
  | n + 1, i, h, hi => by
    by_cases h8 : bget t i = 8
    · obtain ⟨x1, x2, x3⟩ := word_at h8 (by decide) L
      obtain ⟨a, b, c⟩ := t381_ok L n (i + 1) (by omega) (by omega)
      simp only [t381, h8, beq_self_eq_true, ite_true, x3, List.takeWhile_cons, List.dropWhile_cons, List.length_cons]
      exact ⟨by omega, b, c⟩
    · simp only [t381, beq_iff_eq, h8, ite_false]
      rcases Nat.lt_or_ge i.toNat t.length with h' | h'
      · rw [drop_cons' h', ← BufL.bget_eq_getD]
        simp [List.takeWhile_cons, List.dropWhile_cons, h8, hi]
      · rw [List.drop_eq_nil_of_le h']; simp [hi]
/-- `t382`: the constructor of an arm at `i` with its words 8 -/
theorem t382_ok (L : t.length < 16777216) {i : UInt64} (hj : (t0 t i).toNat ≤ t.length) : (t382 t i).toNat = (t0 t i).toNat + ((t.drop (t0 t i).toNat).takeWhile (· == 8)).length ∧
    t.drop (t382 t i).toNat = (t.drop (t0 t i).toNat).dropWhile (· == 8) ∧ (t382 t i).toNat ≤ t.length := t381_ok L 16777216 _ (by omega) hj
/-- there are as many words 8 as the constructor `k` has fields -/
theorem ar_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hM : isM ss c = true) {k n : Nat} (hk : k < nc ss c) {a b : UInt64} (e : b.toNat = a.toNat + n) (hn : n < 16777216) :
    t372 u p (UInt64.ofNat k) + (b - a) * 2 = t372 u p (UInt64.ofNat k + 1) ↔ n = arity ss c k := by
  obtain ⟨s, _, _, _, _, r, -⟩ := h.ctr Wd hM
  have T0 := t372_ok hu Wd h hM r (Nat.le_of_lt hk)
  have T1 := t372_ok hu Wd h hM r (x := k + 1) hk
  rw [show UInt64.ofNat (k + 1) = UInt64.ofNat k + 1 by simp, at_sum] at T1
  have := (t372 u p (UInt64.ofNat k + 1)).toNat_lt
  rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), T0, T1]
  simp only [arity, r, UInt64.reduceToNat]; omega
/-- the constructors `l` of the type `c` stand from `i` up to `then` -/
inductive ArmAt (t u : Buf) (h c : UInt64) : UInt64 → List Nat → Prop
  | one {i k} : (t312 t u h c (i + 1)).2 = UInt64.ofNat k → k ≤ 244 → bget t (t382 t i) = 33 → i.toNat + 1 < (t382 t i).toNat → (t382 t i).toNat < t.length → ArmAt t u h c i [k]
  | more {i k l} : (t312 t u h c (i + 1)).2 = UInt64.ofNat k → k ≤ 244 → bget t (t382 t i) = 18 → i.toNat + 1 < (t382 t i).toNat → (t382 t i + 1).toNat = (t382 t i).toNat + 1 → l ≠ [] →
      ArmAt t u h c (t382 t i + 1) l → ArmAt t u h c i (k :: l)
theorem ArmAt.len {h c i l} (H : ArmAt t u h c i l) : i.toNat + l.length < t.length ∧ l ≠ [] := by
  induction H with
  | one _ _ _ h1 h2 => exact ⟨by simp; omega, by simp⟩
  | more _ _ _ h1 h2 _ _ ih => exact ⟨by simp only [List.length_cons]; omega, by simp⟩
theorem ctr?_nc {env : List (W × Nat)} {e c k : Nat} {a : W} {p} (h : ctr? ss env e a = some (c, k)) (H : CtrOk ss P (ctr? ss env e a) p) : k < nc ss c := by rw [h] at H; exact H.2.2.2.1
theorem t313_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {h cp : UInt64} {env : List (W × Nat)} (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432)
    {c : Nat} (hc : TyR P c cp) (hE : isM ss c = true) : ∀ (n f : Nat) (i m : UInt64) (seen : List Nat), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length → MaskR m seen (nc ss c) →
    match arm ss env c f seen (t.drop i.toNat) with
    | none => (t313 n t u h cp i m).1 = 0
    | some (l, r) => r = t.drop (t313 n t u h cp i m).1.toNat ∧ i.toNat < (t313 n t u h cp i m).1.toNat ∧ (t313 n t u h cp i m).1.toNat ≤ t.length ∧ MaskR (t313 n t u h cp i m).2 l (nc ss c) ∧
        ∃ l', l = l'.reverse ++ seen ∧ ArmAt t u h cp i l'
  | 0, _, _, _, _, h, _, _, _ => by omega
  | _ + 1, 0, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, i, m, seen, hn, hf, hi, M => by
    have L := ht.1
    have N62 := nc_le Wd hc hE
    simp only [arm, t313, i23_ok hu Wd hc hE]
    by_cases h14 : bget t i = 14
    rotate_left
    · simp only [name_no h14, Option.bind_none, beq_iff_eq, h14, ite_false, show ¬ ((0 : UInt64) = 33) by decide, show ¬ ((0 : UInt64) = 18) by decide]
    rcases name_ok ht h14 with ⟨h0, hnm⟩ | ⟨h0, g1, g2, g3, nm, hnm, hsl, hm⟩
    · have : t382 t i = 0 := by rw [t382, h0, show (16777216 : Nat) = 16777215 + 1 from rfl, t381, ht.zero]; rfl
      simp only [hnm, Option.bind_none, beq_iff_eq, h14, ite_true, this, ht.zero, ite_self, show ¬ ((0 : UInt64) = 33) by decide, show ¬ ((0 : UInt64) = 18) by decide, ite_false]
    obtain ⟨J1, J2, J3⟩ := t382_ok L g2
    simp only [hnm, Option.bind_some, beq_iff_eq, h14, ite_true]
    have T := t312_ok ht hu Wd Sc hh (.inr hc) (i := i + 1) (by omega) hm
    have T' := T
    cases ec : ctr? ss env c (14 :: nm) with
    | none =>
      rw [ec] at T; simp only [CtrOk] at T
      simp only [T, ite_true, Option.bind_none, show ¬ ((0 : UInt64) = 33) by decide, show ¬ ((0 : UInt64) = 18) by decide, ite_false]
    | some q =>
      obtain ⟨c', k⟩ := q
      rw [ec] at T; obtain ⟨T1, T2, T3, T4, T5⟩ := T
      have E := T2.eq_iff Wd hc
      simp only [Option.bind_some, T1, ite_false, E, T3]
      by_cases ecc : c' = c
      rotate_left
      · simp only [ecc, ne_eq, not_false_eq_true, true_or, ite_true, ite_false, show ¬ ((0 : UInt64) = 33) by decide, show ¬ ((0 : UInt64) = 18) by decide]
      subst ecc
      have B := mask_bit M T4 N62
      have Q := ar_ok hu Wd hc hE T4 J1 (by have := congrArg List.length J2; rw [List.length_drop] at this; omega)
      simp only [B, Q, ne_eq, not_true_eq_false, false_or, ite_true]
      by_cases hs : seen.contains k = true ∨ (62 < nc ss c' ∧ ¬ k = seen.length)
      · simp only [hs, not_true_eq_false, true_or, ite_true, ite_false, show ¬ ((0 : UInt64) = 33) by decide, show ¬ ((0 : UInt64) = 18) by decide]
      by_cases ha : ((t.drop (t0 t i).toNat).takeWhile (· == 8)).length = arity ss c' k
      rotate_left
      · simp only [ha, not_false_eq_true, or_true, ite_true, ite_false, ite_self, show ¬ ((0 : UInt64) = 33) by decide, show ¬ ((0 : UInt64) = 18) by decide]
      simp only [ha, hs, not_false_eq_true, not_true_eq_false, or_false, ite_false, ite_true, ← J2]
      have M' := mask_add M T4 N62 hs
      by_cases k33 : bget t (t382 t i) = 33
      · obtain ⟨x1, x2, x3⟩ := word_at k33 (by decide) L
        rw [x3]; simp only [k33, ite_true]
        exact ⟨trivial, by omega, by omega, M', [k], rfl, .one T3 (by omega) k33 (by omega) x1⟩
      by_cases k18 : bget t (t382 t i) = 18
      · obtain ⟨x1, x2, x3⟩ := word_at k18 (by decide) L
        rw [x3]; simp only [k18, ite_true, show ¬ ((18 : UInt64) = 33) by decide, ite_false]
        have IH := t313_ok ht hu Wd Sc hh hc hE n f (t382 t i + 1) _ (k :: seen) (by omega) (by omega) (by omega) M'
        split at IH
        · exact IH
        · rename_i l r _; obtain ⟨a1, a2, a3, a4, l', a5, a6⟩ := IH
          exact ⟨a1, by omega, a3, a4, k :: l', by rw [a5]; simp, .more T3 (by omega) k18 (by omega) x2 a6.len.2 a6⟩
      · split
        · rename_i e; split at e
          · rename_i r1 e'; exact absurd e' (word_no k33)
          · rename_i r1 e'; exact absurd e' (word_no k18)
          · simp only [k33, k18, ite_false]
        · rename_i e; split at e
          · rename_i r1 e'; exact absurd e' (word_no k33)
          · rename_i r1 e'; exact absurd e' (word_no k18)
          · cases e

/-! ### the test of an arm -/
/-- `t383`: the number of the scrutinee's constructor -/
theorem t383_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hM : isM ss c = true) (o : W) : t383 t u p o = o ++ tagW ss c := by
  have pk : ∀ o : W, t260 3 9437710 o = o ++ [14, 1, 36] := fun o => by simp [t260, bpush]; decide
  obtain ⟨s, hP, e, r, -⟩ := h.en Wd (isM_lt hM)
  obtain ⟨q, x, A, x0, N⟩ := Wd.nam _ _ _ hP e
  have x1 : bget u (p + 1) = x := A.rd hu 1 (by simp)
  have K : kd ss c < 3 ↔ isSum ss c = true := by
    have := kd_gt hM
    rw [← Bool.not_eq_false, ← this, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]; show _ < 3 ↔ ¬ 2 < _; omega
  simp only [t383, t311_ok hu Wd (.inr h), K, x1, pk, tagW, r]
  cases hs : isSum ss c with
  | false => simp [t204, bpush, MUW]
  | true =>
    obtain ⟨d1, d2⟩ := dot_hole (N.nam ht)
    obtain ⟨m', hn', h1, h2, h3⟩ := N.nam ht
    have b : ∀ w ∈ (s.name.drop 1).dropLast ++ [0], w ≠ 256 := by rw [hn']; simpa [h2] using h3
    simp only [ite_true, t204_eq ht.1 (s := some s.name) ⟨x0, N⟩]
    rw [sub_eq, ← d2, d1, List.append_assoc [H], fill_app, show suf (some s.name) ++ [0] = [1, 46] ++ ((s.name.drop 1).dropLast ++ [0]) by simp [suf], fill_app (a := [1, 46]), fill_id b]
    simp [fill, H, hole, suf, MUW, bpush]
theorem pk4 (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hM : isM ss c = true) (o : W) : t384 t u p o = o ++ ([23] ++ tagW ss c ++ [33]) := by
  simp [t384, t383_ok ht hu Wd h hM, bpush]
theorem t316_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {h c : UInt64} {cn : Nat} (hc : TyR P cn c) (hM : isM ss cn = true) :
    ∀ {i : UInt64} {l : List Nat}, ArmAt t u h c i l → ∀ (n : Nat) (o : W), l.length < n → t316 n t u h c i o = o ++ orW (tagW ss cn) l := by
  intro i l H
  induction H with
  | one h1 h2 h3 _ _ =>
    intro n o hn; obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [t316, h1, h3, t314_ok h2, orW]; rfl
  | @more i k l h1 h2 h3 _ _ h5 _ ih =>
    intro n o hn; obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [List.length_cons] at hn
    simp only [t316, h1, h3, beq_self_eq_true, ite_true, t314_ok h2, pk4 ht hu Wd hc hM, t383_ok ht hu Wd hc hM, ih n _ (by omega)]
    cases l with
    | nil => exact absurd rfl h5
    | cons a l => simp [orW, bpush]
theorem t317_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {h c i : UInt64} {cn : Nat} (hc : TyR P cn c) (hM : isM ss cn = true) {l : List Nat} (H : ArmAt t u h c i l) (o : W) :
    t317 t u h c i o = o ++ armW (tagW ss cn) l := by
  have ln := H.len.1
  have T := fun o => t316_ok ht hu Wd hc hM H 16777216 o (by have := ht.1; omega)
  cases H with
  | one _ _ h3 _ _ => simp only [t317, h3, T, pk4 ht hu Wd hc hM]; simp [armW, bpush, k0, k1]
  | @more _ k l _ _ h3 _ _ h5 _ =>
    have : ¬ (k :: l).length = 1 := by have := List.length_pos_iff.2 h5; simp only [List.length_cons]; omega
    simp only [t317, h3, T, pk4 ht hu Wd hc hM]; simp [armW, bpush, k0, k1, h5]
end TypSound
