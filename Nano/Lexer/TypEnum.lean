/- Nano/Lexer/TypEnum: enums in the types stage: which types they are (`t311`), a constructor's name (`t312`), the constructors of an arm
(`t313`: their bits; `t316`, `t317`: the test written for them), Typ.lean, against `isE`, `ctr?`, `arm`, `armW` (TypSpec.lean). -/
import Nano.Lexer.TypRead
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### the types that are enums -/
theorem At.rdo {u : Buf} {p k : UInt64} {ws : W} (h : At u (p.toNat + k.toNat) ws) (hu : u.length < 33554432) (hw : 0 < ws.length) : bget u (p + k) = ws.getD 0 0 := by
  have := h.lt
  rw [BufL.bget_eq_getD, toU (by omega)]; exact h.get 0 hw
theorem TyR.en (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hc : 4 ≤ c) : ∃ s, row ss c = some s ∧ flds ss c = s.flds ∧ EnR t u p s := by
  rcases h with h | ⟨_, h⟩
  · have := h.lt; omega
  · have : c - 4 < P.length := (List.getElem?_eq_some_iff.1 h).1
    rw [Wd.len] at this
    have e : ss[c - 4]? = some ss[c - 4] := List.getElem?_eq_getElem this
    have r : row ss c = some ss[c - 4] := by simp [row, show ¬ c < 4 by omega, e]
    exact ⟨_, r, by simp [flds, r], Wd.en _ _ _ h e⟩
theorem isE_lt {c : Nat} (h : isE ss c = true) : 4 ≤ c := by
  rcases Nat.lt_or_ge c 4 with h' | h'
  · simp [isE, row, h'] at h
  · exact h'
/-- where the type template stands: before 24 for the plain types and the enums, at 1 for `UInt64` and the enums -/
theorem word_ok2 (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) :
    (bget u (p + 6) = 1 ↔ c = 1 ∨ isE ss c = true) ∧ (bget u (p + 6) < 24 ↔ norm c = 1 ∨ isE ss c = true) := by
  rcases Nat.lt_or_ge c 4 with hc | hc
  · have e0 : isE ss c = false := by simp [isE, row, hc]
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨h, _⟩
    · have : bget u (0 + 16) = 1 := Wd.base.rd (r := 0) hu 16 (by decide)
      rw [show (10 : UInt64) + 6 = 0 + 16 by decide, this, e0]; decide
    · have : bget u (0 + 33) = 20 := Wd.base.rd (r := 0) hu 33 (by decide)
      rw [show (27 : UInt64) + 6 = 0 + 33 by decide, this, e0]; decide
    · have : bget u (0 + 43) = 23 := Wd.base.rd (r := 0) hu 43 (by decide)
      rw [show (37 : UInt64) + 6 = 0 + 43 by decide, this, e0]; decide
    · omega
  · obtain ⟨s, r, -, E⟩ := h.en Wd hc
    have n1 : ¬ norm c = 1 := by rw [norm_eq (by omega)]; omega
    rcases E with ⟨h1, -, a, h3, h4⟩ | ⟨h1, -, h3, -⟩
    · have := At.rdo (k := 6) h3 hu (by simp)
      have a1 : a ≠ 1 := fun e => by rw [e] at h4; simp at h4
      have a2 : ¬ a < 24 := by rw [UInt64.lt_iff_toNat_lt]; simpa using h4
      rw [this]; simp only [List.getD_cons_zero]; simp [isE, r, h1, a1, a2, n1]; omega
    · have := At.rdo (k := 6) h3 hu (by simp)
      rw [this]; simp [isE, r, h1]
/-- the types that are a word for the parser -/
theorem word_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) : bget u (p + 6) = 1 ↔ c = 1 ∨ isE ss c = true := (word_ok2 hu Wd h).1
theorem word_okE (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) : bget u (p + 6) = 1 ↔ c = 1 ∨ isE ss c = true := by
  rcases h with ⟨rfl, rfl⟩ | h
  · have : bget u (0 + 6) = 0 := Wd.base.rd (r := 0) hu 6 (by decide)
    rw [this]; simp [isE, row]
  · exact word_ok hu Wd h
theorem t311_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) : t311 u p = if isE ss c then 1 else 0 := by
  rcases h with ⟨rfl, rfl⟩ | h
  · have : bget u (0 + 6) = 0 := Wd.base.rd (r := 0) hu 6 (by decide)
    have e : isE ss 0 = false := by simp [isE, row]
    simp only [t311, this, e]; decide
  · have W := word_ok hu Wd h
    have T : p = 10 ↔ c = 1 := h.eq_iff Wd (.inl (.inl ⟨rfl, rfl⟩))
    simp only [t311, beq_iff_eq, W, T]
    by_cases c1 : c = 1
    · subst c1; simp [isE, row]
    · simp [c1]
/-- `t322` recognises the enum `%` -/
theorem t322_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) : t322 t u p = if isB ss c then 1 else 0 := by
  have E := t311_ok hu Wd h
  unfold t322; rw [E]
  by_cases hE : isE ss c = true
  rotate_left
  · have : isB ss c = false := by
      unfold isE at hE; unfold isB; split at hE <;> simp_all
    simp [hE, this]
  have hc := isE_lt hE
  have T : TyR P c p := h.resolve_left (by omega)
  have hP : P[c - 4]? = some p := by rcases T with h | ⟨_, h⟩; have := h.lt; omega; exact h
  have lt : c - 4 < ss.length := by rw [← Wd.len]; exact (List.getElem?_eq_some_iff.1 hP).1
  have e : ss[c - 4]? = some ss[c - 4] := List.getElem?_eq_getElem lt
  have r : row ss c = some ss[c - 4] := by simp [row, show ¬ c < 4 by omega, e]
  obtain ⟨q, x, A, m, r', hn, hi, -⟩ := Wd.nam _ _ _ hP e
  have x1 : bget u (p + 1) = x := A.rd hu 1 (by simp)
  have eB : isB ss c = (m == [1, 37, 0]) := by
    have := hE; simp only [isE, r] at this
    simp only [isB, r, this, hn, Bool.true_and]; simp
  simp only [hE, ite_true, beq_self_eq_true, x1, eB, beq_iff_eq]
  obtain ⟨-, ⟨b0, rfl⟩ | ⟨b, m', b1, b2, rfl, i2, -, h2⟩⟩ := name_cases ht hi
  · simp [b0]
  simp only [b1, b2, ite_true]
  obtain ⟨-, ⟨b0, rfl⟩ | ⟨b', m'', b3, -, rfl, -⟩⟩ := name_cases ht h2
  · by_cases a : b = 37 <;> simp [b0, a]
  · by_cases a : b = 37 <;> simp [b3, a]
/-- `t325`: an enum with `==` -/
theorem t325_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : ExR P c p) : t325 u p = if isQ ss c then 1 else 0 := by
  have E := t311_ok hu Wd h
  unfold t325; rw [E]
  by_cases hE : isE ss c = true
  rotate_left
  · have : isQ ss c = false := by unfold isE at hE; unfold isQ; split at hE <;> simp_all
    simp [hE, this]
  have hc := isE_lt hE
  have T : TyR P c p := h.resolve_left (by omega)
  have hP : P[c - 4]? = some p := by rcases T with h | ⟨_, h⟩; have := h.lt; omega; exact h
  have lt : c - 4 < ss.length := by rw [← Wd.len]; exact (List.getElem?_eq_some_iff.1 hP).1
  have e : ss[c - 4]? = some ss[c - 4] := List.getElem?_eq_getElem lt
  have r : row ss c = some ss[c - 4] := by simp [row, show ¬ c < 4 by omega, e]
  have hE' := hE; simp only [isE, r] at hE'
  have A := Wd.qf _ _ _ hP e (by simpa using hE')
  have := At.rdo (k := 4) A hu (by simp)
  have eB : isQ ss c = (ss[c - 4]).eq := by simp only [isQ, r, hE', Bool.true_and]
  rw [this, eB]; cases (ss[c - 4]).eq <;> simp [hE]
theorem nc_en (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (he : isE ss c = true) : ∃ s a b, row ss c = some s ∧ nc ss c = s.ctrs.length ∧ s.flds = [] ∧
    At u (p.toNat + 10) [a, b] ∧ 10 ≤ a.toNat ∧ Rows (CtrR t) u a b s.ctrs ∧ s.ctrs.length ≤ 62 := by
  obtain ⟨s, r, -, E⟩ := h.en Wd (isE_lt he)
  rcases E with ⟨h1, -⟩ | ⟨h1, h2, h3, a, b, h4, h5, h6, h7⟩
  · simp [isE, r, h1] at he
  · exact ⟨s, a, b, r, by simp [nc, r], h2, h4, h5, h6, h7⟩
theorem nc_le (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (he : isE ss c = true) : nc ss c ≤ 62 := by
  obtain ⟨s, a, b, -, h1, -, -, -, -, h2⟩ := nc_en Wd h he; omega

/-! ### a constructor's name -/
/-- the constructor after the dot: `ps` are the pieces there -/
def ctrT (ss : List S) (c : Nat) : List W → Option (Nat × Nat)
  | [y] => (row ss c).bind fun s => (s.ctrs.findIdx? fun x => x == y).map fun i => (c, i)
  | _ => none
/-- what `t312` finds -/
def CtrOk (ss : List S) (P : List UInt64) (res : Option (Nat × Nat)) (p : UInt64 × UInt64) : Prop :=
  match res with
  | none => p.1 = 0
  | some (c, k) => p.1 ≠ 0 ∧ TyR P c p.1 ∧ p.2 = UInt64.ofNat k ∧ k < nc ss c ∧ isE ss c = true
theorem ctrT_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {d x : UInt64} (hd : ExR P c d) {ps : List W}
    (hx : isE ss c = true → PathAt t x ps) (f : UInt64) (hf : f = if t311 u d == 0 then 0 else if bget t x == 0 then 0 else if t201 16777216 t (x + 2) == 0 then 0
      else t203 16777216 t u (x + 2) (bget u (d + 10)) (bget u (d + 11))) :
    CtrOk ss P (ctrT ss c ps) (if f == 0 then (0, 0) else (d, (f - bget u (d + 10)) >>> 1)) := by
  have T := t311_ok hu Wd hd
  have no : f = 0 → ctrT ss c ps = none → CtrOk ss P (ctrT ss c ps) (if f == 0 then (0, 0) else (d, (f - bget u (d + 10)) >>> 1)) := fun h1 h2 => by
    rw [h1, h2]; simp [CtrOk]
  by_cases he : isE ss c = true
  rotate_left
  · refine no (by rw [hf, T]; simp [he]) ?_
    rcases ps with _ | ⟨y, _ | ⟨_, _⟩⟩
    · rfl
    · simp only [ctrT]
      cases r : row ss c with
      | none => rfl
      | some s =>
        have : s.ctrs = [] := by simpa [isE, r] using he
        simp [this]
    · rfl
  have hd' : TyR P c d := hd.get (by have := isE_lt he; omega)
  obtain ⟨s, a, b, r, n1, -, A, ha, R, n2⟩ := nc_en Wd hd' he
  obtain ⟨x0, xl, X⟩ := hx he
  have d10 : bget u (d + 10) = a := by simpa using At.rdo (k := 10) A hu (by simp)
  have d11 : bget u (d + 11) = b := by
    have := At.rdo (k := 11) (At.right (a := [a]) A) hu (by simp); simpa using this
  simp only [T, he, ite_true, d10, d11, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false] at hf ⊢
  rcases X with ⟨h1, rfl⟩ | ⟨m, rr, h1, h2, h3, rfl⟩
  · have := no (by rw [hf, h1]; rfl) rfl; rw [d10] at this; exact this
  have x2 : (x + 2).toNat = x.toNat + 2 := add2 (by omega)
  have T2 := t201_ok ht 16777216 (x + 2) m rr (by omega) h3
  by_cases hp : (pieces m).length = 1
  rotate_left
  · have := no (by rw [hf, h1, T2]; simp [hp])
    rw [d10] at this; refine this ?_
    rcases e : pieces m with _ | ⟨y, _ | ⟨_, _⟩⟩
    · rfl
    · rw [e] at hp; exact absurd rfl hp
    · rfl
  have e := pieces_one h3 hp
  simp only [h1, T2, hp, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false] at hf
  have G := t203_gen (key := id) (fun _ _ _ h => h.2) ht hu (i := x + 2) (by omega) h3 e s.ctrs 16777216 a b (by omega) (by omega) R
  rw [← hf] at G
  rw [e]; simp only [ctrT, r, Option.bind_some]
  simp only [id] at G
  cases ef : s.ctrs.findIdx? (fun f => f == 14 :: m) with
  | none => rw [ef] at G; simp only at G; simp [G, CtrOk]
  | some k =>
    rw [ef] at G; obtain ⟨y, z, q, g1, g2, g3, -⟩ := G
    have kl : k < s.ctrs.length := (List.getElem?_eq_some_iff.1 g1).1
    simp only [Option.map_some, CtrOk, beq_iff_eq, g2, ite_false]
    refine ⟨?_, hd', ?_, by omega, he⟩
    · intro h; have := (hd'.pos Wd).2.1; rw [h] at this; simp at this
    · apply UInt64.toNat_inj.1
      have : a ≤ f := by rw [UInt64.le_iff_toNat_le]; omega
      rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ this, g3]
      simp [Nat.shiftRight_eq_div_pow]; omega

theorem t312_ok (ht : t.length < 16777216) (hu : u.length < 33554432) (Wd : World t ss P u) {h ep i : UInt64} {env : List (W × Nat)} (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432)
    {e : Nat} (he : ExR P e ep) {m r : W} (hi : 0 < i.toNat) (H : identTok (t.drop i.toNat) = some (m, r)) : CtrOk ss P (ctr? ss env e (14 :: m)) (t312 t u h ep i) := by
  have E0 : ExR P 0 0 := .inl ⟨rfl, rfl⟩
  obtain ⟨li, C⟩ := name_cases ht H
  -- a name that does not start with a dot
  have other : (if bget t i == 1 then bget t (i + 1) else 0) ≠ 46 → (∀ n ps, pieces m = n :: ps → ps = [] ∨ n ≠ [14, 0]) → CtrOk ss P (ctr? ss env e (14 :: m)) (t312 t u h ep i) := by
    intro hb hn
    rcases ep : pieces m with _ | ⟨n, ps⟩
    · exact absurd ep (pieces_ne m)
    have hn := hn n ps ep
    have SC := scope_ok ht hu hi H ep Sc hh
    have zero : ctr? ss env e (14 :: m) = none → CtrOk ss P (ctr? ss env e (14 :: m)) (if (0 : UInt64) == 0 then (0, 0) else (0, ((0 : UInt64) - bget u (0 + 10)) >>> 1)) := fun h => by
      rw [h]; simp [CtrOk]
    have d0 := t311_ok hu Wd E0
    have i0 : isE ss 0 = false := by simp [isE, row]
    simp only [t312, beq_iff_eq] at hb ⊢
    simp only [hb, ite_false]
    generalize t202 16777216 t u i h = q at SC ⊢
    cases el : env.lookup n with
    | some c =>
      rw [el] at SC; obtain ⟨-, q', x', pt, S1, S2, -⟩ := SC
      have k2 := S2.rd hu 2 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at k2
      simp only [S1, k2, ite_false, show ¬ ((0 : UInt64) = 2) by decide, d0, i0, Bool.false_eq_true, ite_true]
      have : ctr? ss env e (14 :: m) = none := by
        simp only [ctr?, List.tail_cons, ep]
        rcases ps with _ | ⟨y, _ | ⟨_, _⟩⟩
        · rfl
        · simp only [hn.resolve_left (by simp), ite_false, el, Option.isSome_some, ite_true, Option.bind_none]
        · rfl
      rw [this]; simp [CtrOk]
    | none =>
      rw [el] at SC; simp only at SC
      have spec : ctr? ss env e (14 :: m) = (codeOf ss n).bind fun c => ctrT ss c ps := by
        simp only [ctr?, List.tail_cons, ep]
        rcases ps with _ | ⟨y, _ | ⟨_, _⟩⟩
        · cases codeOf ss n <;> rfl
        · simp only [hn.resolve_left (by simp), ite_false, el, Option.isSome_none, Bool.false_eq_true]; rfl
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
        rw [spec, ec, this]; simp [CtrOk, d0, i0]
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
  simpa only [t312, i1, i2, beq_self_eq_true, ite_true] using this

/-! ### the bits of the constructors -/
theorem mask0 (N : Nat) : MaskR 0 [] N := ⟨fun k => by simp, fun k h => by cases h⟩
theorem mask_full {m : UInt64} {l : List Nat} {N : Nat} (h : MaskR m l N) (hN : N ≤ 62) : m = (1 <<< UInt64.ofNat N) - 1 ↔ (List.range N).all l.contains = true := by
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
theorem mask_bit {m : UInt64} {l : List Nat} {N k : Nat} (h : MaskR m l N) (hk : k < N) (hN : N ≤ 62) : (m >>> UInt64.ofNat k) &&& 1 = 0 ↔ l.contains k = false := by
  rw [← h.1 k, ← UInt64.toNat_inj]
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.testBit]
  rw [show k % 2 ^ 64 % 64 = k by omega, Nat.and_comm]
  have := Nat.one_and_eq_mod_two (m.toNat >>> k)
  rw [this]; rcases Nat.mod_two_eq_zero_or_one (m.toNat >>> k) with h | h <;> simp [h]
theorem mask_add {m : UInt64} {l : List Nat} {N k : Nat} (h : MaskR m l N) (hk : k < N) (hN : N ≤ 62) : MaskR (m ||| (1 <<< UInt64.ofNat k)) (k :: l) N := by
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

/-! ### the constructors of an arm -/
/-- the constructors `l` of the enum `c` stand from `i` up to `then` -/
inductive ArmAt (t u : Buf) (h c : UInt64) : UInt64 → List Nat → Prop
  | one {i k} : (t312 t u h c (i + 1)).2 = UInt64.ofNat k → k ≤ 62 → bget t (t0 t i) = 33 → i.toNat + 1 < (t0 t i).toNat → (t0 t i).toNat < t.length → ArmAt t u h c i [k]
  | more {i k l} : (t312 t u h c (i + 1)).2 = UInt64.ofNat k → k ≤ 62 → bget t (t0 t i) = 18 → i.toNat + 1 < (t0 t i).toNat → (t0 t i + 1).toNat = (t0 t i).toNat + 1 → l ≠ [] →
      ArmAt t u h c (t0 t i + 1) l → ArmAt t u h c i (k :: l)
theorem ArmAt.len {h c i l} (H : ArmAt t u h c i l) : i.toNat + l.length < t.length ∧ l ≠ [] := by
  induction H with
  | one _ _ _ h1 h2 => exact ⟨by simp; omega, by simp⟩
  | more _ _ _ h1 h2 _ _ ih => exact ⟨by simp only [List.length_cons]; omega, by simp⟩
theorem ctr?_nc {env : List (W × Nat)} {e c k : Nat} {a : W} {p} (h : ctr? ss env e a = some (c, k)) (H : CtrOk ss P (ctr? ss env e a) p) : k < nc ss c := by rw [h] at H; exact H.2.2.2.1
theorem t313_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {h cp : UInt64} {env : List (W × Nat)} (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432)
    {c : Nat} (hc : TyR P c cp) (hE : isE ss c = true) : ∀ (n f : Nat) (i m : UInt64) (seen : List Nat), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length → MaskR m seen (nc ss c) →
    match arm ss env c f seen (t.drop i.toNat) with
    | none => (t313 n t u h cp i m).1 = 0
    | some (l, r) => r = t.drop (t313 n t u h cp i m).1.toNat ∧ i.toNat < (t313 n t u h cp i m).1.toNat ∧ (t313 n t u h cp i m).1.toNat ≤ t.length ∧ MaskR (t313 n t u h cp i m).2 l (nc ss c) ∧
        ∃ l', l = l'.reverse ++ seen ∧ ArmAt t u h cp i l'
  | 0, _, _, _, _, h, _, _, _ => by omega
  | _ + 1, 0, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, i, m, seen, hn, hf, hi, M => by
    have L := ht.1
    have N62 := nc_le Wd hc hE
    simp only [arm, t313]
    by_cases h14 : bget t i = 14
    rotate_left
    · simp only [name_no h14, Option.bind_none, beq_iff_eq, h14, ite_false, show ¬ ((0 : UInt64) = 33) by decide, show ¬ ((0 : UInt64) = 18) by decide]
    rcases name_ok ht h14 with ⟨h0, hnm⟩ | ⟨h0, g1, g2, g3, nm, hnm, hsl, hm⟩
    · simp only [hnm, Option.bind_none, beq_iff_eq, h14, ite_true, h0, ht.zero, ite_self, show ¬ ((0 : UInt64) = 33) by decide, show ¬ ((0 : UInt64) = 18) by decide, ite_false]
    simp only [hnm, Option.bind_some, beq_iff_eq, h14, ite_true]
    have T := t312_ok L hu Wd Sc hh (.inr hc) (i := i + 1) (by omega) hm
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
      simp only [B, ne_eq, not_true_eq_false, false_or, ite_true]
      cases hs : seen.contains k with
      | true => simp only [ite_true, Bool.true_eq_false, ite_false, show ¬ ((0 : UInt64) = 33) by decide, show ¬ ((0 : UInt64) = 18) by decide]
      | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true, show k1 = 1 from rfl]
      have M' := mask_add M T4 N62
      by_cases k33 : bget t (t0 t i) = 33
      · obtain ⟨x1, x2, x3⟩ := word_at k33 (by decide) L
        rw [x3]; simp only [k33, ite_true]
        exact ⟨trivial, by omega, by omega, M', [k], rfl, .one T3 (by omega) k33 g1 x1⟩
      by_cases k18 : bget t (t0 t i) = 18
      · obtain ⟨x1, x2, x3⟩ := word_at k18 (by decide) L
        rw [x3]; simp only [k18, ite_true, show ¬ ((18 : UInt64) = 33) by decide, ite_false]
        have IH := t313_ok ht hu Wd Sc hh hc hE n f (t0 t i + 1) _ (k :: seen) (by omega) (by omega) (by omega) M'
        split at IH
        · exact IH
        · rename_i l r _; obtain ⟨a1, a2, a3, a4, l', a5, a6⟩ := IH
          exact ⟨a1, by omega, a3, a4, k :: l', by rw [a5]; simp, .more T3 (by omega) k18 g1 x2 a6.len.2 a6⟩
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
theorem t314_ok {k : Nat} (hk : k ≤ 62) (o : W) : t314 (UInt64.ofNat k) o = o ++ 5 :: LexSpec.le8 k := by
  have e : LexSpec.le8 k = [UInt64.ofNat k, 0, 0, 0, 0, 0, 0, 0] := by
    have : ∀ k ≤ 62, LexSpec.le8 k = [UInt64.ofNat k, 0, 0, 0, 0, 0, 0, 0] := by decide
    exact this k hk
  rw [e]; simp [t314, t260, bpush]
theorem t315_ok {k : Nat} (hk : k ≤ 62) (o : W) : t315 (UInt64.ofNat k) o = o ++ ctrW k := by
  have : ∀ o : W, t260 6 211114822736902 o = o ++ ([6] ++ UID ++ [6]) := fun o => by simp [t260, bpush]; decide
  simp [t315, this, t314_ok hk, ctrW, bpush, UID]
theorem pk6 (o : W) : t260 6 1161089111038999 o = o ++ ([23] ++ MUW ++ [33]) := by simp [t260, bpush]; decide
theorem pk5 (o : W) : t260 5 2336471646734 o = o ++ (MUW ++ [34]) := by simp [t260, bpush]; decide
theorem t316_ok {h c : UInt64} : ∀ {i : UInt64} {l : List Nat}, ArmAt t u h c i l → ∀ (n : Nat) (o : W), l.length < n → t316 n t u h c i o = o ++ orW l := by
  intro i l H
  induction H with
  | one h1 h2 h3 _ _ =>
    intro n o hn; obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [t316, h1, h3, t314_ok h2, orW]; rfl
  | @more i k l h1 h2 h3 _ _ h5 _ ih =>
    intro n o hn; obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [List.length_cons] at hn
    simp only [t316, h1, h3, beq_self_eq_true, ite_true, t314_ok h2, pk6, pk5, ih n _ (by omega)]
    cases l with
    | nil => exact absurd rfl h5
    | cons a l => simp [orW, bpush]
theorem t317_ok {h c i : UInt64} {l : List Nat} (H : ArmAt t u h c i l) (hl : t.length < 16777216) (o : W) : t317 t u h c i o = o ++ armW l := by
  have ln := H.len.1
  have T := fun o => t316_ok H 16777216 o (by omega)
  cases H with
  | one _ _ h3 _ _ => simp only [t317, h3, T, pk6]; simp [armW, bpush, k0, k1]
  | @more _ k l _ _ h3 _ _ h5 _ =>
    have : ¬ (k :: l).length = 1 := by have := List.length_pos_iff.2 h5; simp only [List.length_cons]; omega
    simp only [t317, h3, T, pk6]; simp [armW, bpush, k0, k1, h5]
end TypSound
