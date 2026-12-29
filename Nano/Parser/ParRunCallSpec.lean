/- Nano/Parser/ParRunCallSpec: Layer 2 → ParSpec for CALL arguments.
`InpPair ps vs`: the input rule, position by position (argument is the input local ⇔ parameter is the input: the deferred
validation v210); read by `InpPair.get`, built by `inpPair_of`, `prim_inpPair`, `def_inpPair`.  `argsMatch_of`: a pointwise
`tyMatch` gives `ArgsMatch`.  `toNdL_dropInp`: the flattener's "skip input locals" is ParSpec's `dropInp`. -/
import Nano.Parser.ParRunArgs
set_option backward.isDefEq.respectTransparency false
namespace ParRun
open ParSpec

/-- the input rule, position by position: the parameter is the input iff the argument is the input local -/
inductive InpPair : List Ps → List RN → Prop
  | nil : InpPair [] []
  | cons {p ps v vs} : (p = .inp ↔ v.isInp = true) → InpPair ps vs → InpPair (p :: ps) (v :: vs)

theorem toNdL_dropInp : ∀ {ps : List Ps} {vs : List RN}, InpPair ps vs → RN.toNdL vs = dropInp ps (vs.map RN.toNd) := by
  intro ps vs h
  induction h with
  | nil => simp [RN.toNdL, dropInp]
  | @cons p ps v vs hp _ ih =>
    rw [RN.toNdL_cons, ih]
    by_cases hv : v.isInp = true
    · have := hp.mpr hv; subst this
      simp [hv, dropInp]
    · have hne : p ≠ .inp := fun e => hv (hp.mp e)
      simp only [hv, Bool.false_eq_true, ite_false]
      cases p with
      | inp => exact absurd rfl hne
      | fuel => simp [dropInp]
      | sh s => simp [dropInp]

theorem InpPair.get {ps : List Ps} {vs : List RN} (h : InpPair ps vs) :
    ∀ (i : Nat) (h1 : i < ps.length) (h2 : i < vs.length), (ps[i] = .inp ↔ vs[i].isInp = true) := by
  induction h with
  | nil => intro i h1; simp at h1
  | cons hp _ ih =>
    intro i h1 h2
    cases i with
    | zero => exact hp
    | succ i => exact ih i (by simpa using h1) (by simpa using h2)

theorem argsMatch_of : ∀ (ps : List Ps) (vs : List (RN × Ty)), ps.length = vs.length →
    (∀ (i : Nat) (h1 : i < ps.length) (h2 : i < vs.length), tyMatch ps[i] vs[i].2 = true) → ArgsMatch ps vs
  | [], [], _, _ => .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | p :: ps, v :: vs, hl, h =>
    .cons (h 0 (by simp) (by simp)) (argsMatch_of ps vs (by simpa using hl) fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2))

theorem ArgsMatch.split : ∀ {a b : List (RN × Ty)} {ps : List Ps}, ArgsMatch ps (a ++ b) →
    ArgsMatch (ps.take a.length) a ∧ ArgsMatch (ps.drop a.length) b
  | [], _, _, h => ⟨by simpa using .nil, by simpa using h⟩
  | _ :: a, _, _, h => by
    cases h with
    | cons h1 h2 => obtain ⟨h3, h4⟩ := ArgsMatch.split h2; exact ⟨.cons h1 h3, h4⟩

theorem ArgsMatch.append {a b : List (RN × Ty)} {ps qs : List Ps} (h1 : ArgsMatch ps a) (h2 : ArgsMatch qs b) : ArgsMatch (ps ++ qs) (a ++ b) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem ArgsMatch.length {a : List (RN × Ty)} {ps : List Ps} (h : ArgsMatch ps a) : ps.length = a.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- the arguments as written match the parameters as written, when they match with the counter first -/
theorem ArgsMatch.mv {j : Nat} {a : List (RN × Ty)} {ps : List Ps} (h : ArgsMatch ps a) : ArgsMatch (ParSpec.mv j ps) (ParSpec.mv j a) := by
  cases h with
  | nil => exact .nil
  | @cons p ps v vs h1 h2 =>
    have hl := h2.length
    have h2' : ArgsMatch ps (vs.take j ++ vs.drop j) := by rw [List.take_append_drop]; exact h2
    obtain ⟨h3, h4⟩ := h2'.split
    have e1 : ps.take (vs.take j).length = ps.take j := by rw [List.length_take, ← hl, ← List.take_eq_take_min]
    have e2 : ps.drop (vs.take j).length = ps.drop j := by rw [List.length_take, ← hl]; simp [List.drop_eq_drop_iff]
    rw [e1] at h3; rw [e2] at h4
    exact h3.append (.cons h1 h4)

/-- operand `i` (0 = top) of `as.reverse ++ base` is argument `k − 1 − i` -/
theorem operand_idx {α : Type} (l base : List α) (idx : Nat) (h : idx < l.length) :
    (l.reverse ++ base)[l.length - 1 - idx]? = some l[idx] := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega)]
  rw [show l.length - 1 - (l.length - 1 - idx) = idx by omega]
  exact List.getElem?_eq_getElem h

/-! ## prims -/
theorem primPar_ne_nt (p i : Nat) : primPar p i ≠ .nt := by
  unfold primPar; split <;> (try split) <;> simp

theorem toNd_prim1 (p b : Nat) (sh : Option Sh) (pe : Bool) (kids : List RN) (hp : p < 4) :
    (RN.mk 9 p b sh pe kids).toNd = .prim p (RN.toNdL kids.tail) := by
  rw [RN.toNd.eq_def]
  simp only [hp, and_self, ite_true]
  cases kids <;> simp [RN.toNdL]

theorem toNd_prim2 (p b : Nat) (sh : Option Sh) (pe : Bool) (kids : List RN) (hp : ¬ p < 4) :
    (RN.mk 9 p b sh pe kids).toNd = .prim p (RN.toNdL kids) := by
  rw [RN.toNd.eq_def]
  simp only [hp, and_false, ite_false]
  simp

theorem prim_toNd {p : Nat} {sh : Option Sh} {ps : List Ps} {kids : List RN} (hi : InpPair ps kids)
    (h4 : p < 4 → ps.head? = some .inp) :
    (RN.mk 9 p 0 sh false kids).toNd = .prim p (dropInp ps (kids.map RN.toNd)) := by
  rw [← toNdL_dropInp hi]
  by_cases hp : p < 4
  · rw [toNd_prim1 _ _ _ _ _ hp]
    cases hi with
    | nil => rfl
    | @cons q qs v vs hq _ =>
      have hq' : q = .inp := by simpa using h4 hp
      have hv : v.isInp = true := hq.mp hq'
      simp [RN.toNdL_cons, hv]
  · rw [toNd_prim2 _ _ _ _ _ hp]

/-! ## the input rule from the deferred validation (`nodeOK`, v209) — prims -/
theorem inpPair_of : ∀ (ps : List Ps) (vs : List RN), ps.length = vs.length →
    (∀ (i : Nat) (h1 : i < ps.length) (h2 : i < vs.length), (ps[i] = .inp ↔ vs[i].isInp = true)) → InpPair ps vs
  | [], [], _, _ => .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | p :: ps, v :: vs, hl, h =>
    .cons (h 0 (by simp) (by simp)) (inpPair_of ps vs (by simpa using hl) fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2))

theorem filter_inp0 {ks : List RN} (h : (ks.filter RN.isInp).length = 0) : ∀ k ∈ ks, k.isInp = false := by
  intro k hk
  cases hi : k.isInp with
  | false => rfl
  | true =>
    have : k ∈ ks.filter RN.isInp := List.mem_filter.mpr ⟨hk, hi⟩
    rw [List.length_eq_zero_iff.mp h] at this; cases this

/-- a validated PRIM node satisfies the input rule of its signature: rd / len / len' have the input local as first operand and
nowhere else, the other prims have no input operand -/
theorem prim_inpPair {t : Nat} (h1 : 38 < t) (h2 : t < 48) {ps : List Ps} {rs : Sh} (hsig : primSig t = some (t - 38, ps, rs))
    {ds : List DefR} {b : Nat} {sh : Option Sh} {pe : Bool} {kids : List RN} (hl : kids.length = ps.length)
    (hok : nodeOK ds (RN.mk 9 (t - 38) b sh pe kids) = true) : InpPair ps kids := by
  obtain ⟨ps', hsig', _, _, hinpi, _⟩ := prim_sig h1 h2
  rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hsig'
  obtain ⟨rfl, _⟩ := hsig'
  refine inpPair_of _ _ hl.symm fun i i1 i2 => ?_
  have hget := hinpi i
  rw [List.getElem?_eq_getElem i1] at hget
  simp only [Option.some.injEq] at hget
  rw [hget]
  simp only [nodeOK, RN.kids, RN.tag, RN.a, RN.sh] at hok
  by_cases h4 : t - 38 < 4
  · by_cases hm : (kids.filter RN.isInp).length = 0
    · simp [hm, h4] at hok
    · simp only [hm, ite_false, h4, ite_true, show ¬ (9 : Nat) = 8 from by decide, show ¬ (9 : Nat) = 6 from by decide, show ¬ (9 : Nat) = 11 from by decide,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hm1, hp0⟩ := hok
      cases kids with
      | nil => simp at hm
      | cons k0 r =>
        simp only at hp0
        have hr : (r.filter RN.isInp).length = 0 := by
          simp only [List.filter_cons, hp0, ite_true, List.length_cons] at hm1; omega
        cases i with
        | zero => simp [h4, hp0]
        | succ i =>
          have hi : i < r.length := by simpa using i2
          have := filter_inp0 hr r[i] (List.getElem_mem hi)
          simp [this]
  · by_cases hm : (kids.filter RN.isInp).length = 0
    · have := filter_inp0 hm kids[i] (List.getElem_mem i2)
      simp [this, h4]
    · simp [hm, h4] at hok

/-! ## the input rule from the deferred validation (`inpMatch`, v210) — def CALLs -/
theorem inpMatch_get : ∀ (ws : List Sh) (g : Bool) (ks : List RN), inpMatch ws g ks = true →
    ∀ (i : Nat) (hi : i < ks.length), (ks[i].isInp = true ↔ (g = false ∧ FirstLs ws i))
  | _, _, [], _, i, hi => absurd hi (by simp)
  | [], _, _ :: _, h, _, _ => by simp [inpMatch] at h
  | w :: ws, g, k :: ks, h, i, hi => by
    simp only [inpMatch, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, ← h1, FirstLs, List.getElem?_cons_zero, Option.some.injEq]
      cases g <;> cases hw : (w == Sh.ls) <;> simp_all
    | succ i =>
      have ih := inpMatch_get ws (g || w == .ls) ks h2 i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      rw [ih]
      simp only [FirstLs, List.getElem?_cons_succ, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      constructor
      · rintro ⟨⟨hg, hw⟩, hl, hf⟩
        refine ⟨hg, hl, fun j hj => ?_⟩
        cases j with
        | zero => simpa using hw
        | succ j => simpa using hf j (by omega)
      · rintro ⟨hg, hl, hf⟩
        refine ⟨⟨hg, by simpa using hf 0 (by omega)⟩, hl, fun j hj => ?_⟩
        simpa using hf (j + 1) (by omega)

/-- a validated CALL node satisfies the input rule of its callee, when the callee's row marks its input as the first List code -/
theorem def_inpPair {u : Bool} {ps : List Ps} {ws : List Sh} {kids : List RN} (hinv : ∀ (i : Nat) (h : i < ps.length), (ps[i] = .inp ↔ (u = false ∧ FirstLs ws i)))
    (hl : kids.length = ps.length) (hok : inpMatch ws u kids = true) : InpPair ps kids :=
  inpPair_of _ _ hl.symm fun i i1 i2 => by
    rw [hinv i i1, inpMatch_get ws u kids hok i i2]

end ParRun
