/- Bridge.Close.Kinds (CLOSE-B): the three kinds of record pair, each with ONE Bool check and its step.

* `aux t k`: a let/ite aux def `k := λ Ts. rhs` and its equation `t` (`aux_stepB`);
* `cs …`: a `Prod.casesOn` aux def and its ι-equation at `Prod.mk` (`cases_step`);
* `pd …`: a program def `n := λ ps. tr b` (its ORIGINAL value) and `n.eq` (`pdef_step`).

`kindB` is the check at the table `tab` of the names present; `kind_step` turns it into `StepOut`. -/
import Bridge.Close.Base
import Bridge.Close.Loop

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

universe w
variable {V : Type w} [SetTheory V]

/-- the terms of a loop equation's substitution -/
theorem mem_ctrSub {fi m : Nat} {e a : Expr} (h : a ∈ ctrSub fi m e) : a = e ∨ ∃ i, i < m ∧ a = .bvar i := by
  simp only [ctrSub, mv_mem, List.mem_cons, List.mem_map, List.mem_range] at h
  rcases h with h | ⟨i, hi, rfl⟩
  · exact .inl h
  · exact .inr ⟨i, hi, rfl⟩

/-- the parameters of a loop without its counter, which is `fi` from the inside -/
abbrev restOf (ps : List Sh) (fi : Nat) : List Sh := ps.eraseIdx (Gen.placeOf ps fi)

inductive RK where
  | aux (t : Thm) (k : Name) (hint : ReducibilityHint)
  | cs (envTs : List Expr) (A B S rhs a0 b0 : Expr) (k n : Name) (hint : ReducibilityHint)
  | pd (ps : List Sh) (res : Sh) (b : X) (n en : Name) (hint : ReducibilityHint)
  /-- the six `ite` equations at a result shape the prelude lacks (`Close.Ite`) -/
  | it (s : Sh)
  /-- a loop `nS` (`Close.Loop`) with its counter at place `cj`, `rest` the other parameters: its def, the aux records of its succ body `sAux`, then `n.zero`, `n.succ` -/
  | lp (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z s : X) (iz isu : Nat) (sAux : List RK) (hint : ReducibilityHint)

def csStmt (envTs : List Expr) (A B S rhs : Expr) (k : Name) : Expr :=
  piV (envTs ++ [A, B]) (eqE L1 S (apps (.const k []) (GenNorm.bvarsE2 envTs.length ++ [mkTe A B (.bvar 1) (.bvar 0)])) rhs)
def pdStmt (ps : List Sh) (res : Sh) (b : X) (n : Name) : Expr :=
  piV (ps.map trS) (eqE L1 (trS res) (apps (.const n []) (bvarsE ps.length)) (N n 0 ps.reverse b))

/-- the def and theorem of a pair kind (the theorem's proof term is not read: its truth is proved) -/
def RK.toG : RK → List Ent
  | .aux t k hint => [.d k (piV t.Ts t.S) (Gen.lamV t.Ts t.rhs) hint, .t t.n t.stmt (.bvar 0)]
  | .cs envTs A B S rhs _ _ k n hint =>
    [.d k (piV (envTs ++ [PTe A B]) S) (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) hint,
     .t n (csStmt envTs A B S rhs k) (.bvar 0)]
  | .pd ps res b n en hint =>
    [.d n (piV (ps.map trS) (trS res)) (Gen.lamV (ps.map trS) (tr b)) hint, .t en (pdStmt ps res b n) (.bvar 0)]
  | .it s => (iteRecs s).map fun p => .t p.1 p.2 (.bvar 0)
  | .lp nS cj rest res z s iz isu sAux hint =>
    .d (trName nS) (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) (loopValX nS cj rest res z s) hint ::
      ((sAux.map RK.toG).flatten ++
        [.t ((trName nS).str "zero") (stmtZ nS cj rest res z iz) (.bvar 0),
         .t ((trName nS).str "succ") (stmtS nS cj rest res s isu) (.bvar 0)])

/-- `deq_u64_eq` / `deq_nat_eq` typed at `tab` (the `==` instances, `Close.Ite`) -/
def deqB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) : Bool :=
  deqThms.all fun t => tyOk tab eqs t.Ts.reverse K t.S (.sort t.u) && tyOk tab eqs t.Ts.reverse K t.lhs t.S &&
    tyOk tab eqs t.Ts.reverse K t.rhs t.S

/-- the side conditions of `cases_step` -/
def csB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (envTs : List Expr) (A B S rhs a0 b0 : Expr)
    (k n : Name) : Bool :=
  tab (nm "Prod") == some GenIte.prodHead && tab (nm2 "Prod" "mk") == some GenIte.prodMkHead &&
  n != k && k != falseName && k != eqName && n != falseName && n != eqName &&
  (envTs ++ [A, B]).all (sc 0) && (envTs ++ [A, B]).all (sortTyB tab eqs K) &&
  tyOk tab eqs [] K A (.sort L1) && tyOk tab eqs [] K B (.sort L1) &&
  tyOk tab eqs [] K a0 A && tyOk tab eqs [] K b0 B && tyOk tab eqs [] K S (.sort L1) &&
  tyOk tab eqs (envTs ++ [A, B]).reverse K S (.sort L1) && tyOk tab eqs (envTs ++ [A, B]).reverse K rhs S &&
  sc 0 S && lf rhs &&
  EngineLam.wfk 0 (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) &&
  EngineLam.wfk 0 (piV (envTs ++ [PTe A B]) S) && EngineLam.wfk 0 (csStmt envTs A B S rhs k) &&
  ecl (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) && ecl (piV (envTs ++ [PTe A B]) S) &&
  ecl (csStmt envTs A B S rhs k) && eqs.all (fun p => noC k p.1 && noC n p.1)

/-- the side conditions of `pdef_step`; the aux defs of `b` must be records of `L0` whose heads are in `tab` -/
def pdB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) (ps : List Sh) (res : Sh) (b : X) (n en : Name) : Bool :=
  tab (nm "Prod") == some GenIte.prodHead && deqB tab eqs K &&
  en != n && n != falseName && n != eqName && en != falseName && en != eqName &&
  nok sig kf K tab eqs n 0 ps.reverse b &&
  (auxRecs sig kf n 0 ps.reverse b).all (fun p => p.1 != n &&
    (match tab p.1 with | some h => h.ps.isEmpty | none => false) && L0.any (fun g => (defsOf g).contains p)) &&
  tyOk tab eqs (ps.reverse.map trS) K (N n 0 ps.reverse b) (trS res) &&
  ps.all (fun s => tyOk tab eqs [] K (trS s) (.sort L1)) && tyOk tab eqs [] K (trS res) (.sort L1) &&
  EngineLam.wfk 0 (Gen.lamV (ps.map trS) (tr b)) && EngineLam.wfk 0 (piV (ps.map trS) (trS res)) &&
  EngineLam.wfk 0 (pdStmt ps res b n) &&
  ecl (Gen.lamV (ps.map trS) (tr b)) && ecl (piV (ps.map trS) (trS res)) && ecl (pdStmt ps res b n) &&
  eqs.all (fun p => noC n p.1 && noC en p.1)

/-- the side conditions of `iteThms_step` -/
def itB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (s : Sh) : Bool :=
  deqB tab eqs K && tab (nm2 "UInt64" "ofNat") == some ⟨[], [Real.Tiny.natC], Real.NanoDen.u64C⟩ &&
  tyOk tab eqs [] K (trS s) (.sort L1) &&
  (iteRecs s).all (fun p => p.1 != falseName && p.1 != eqName && EngineLam.wfk 0 p.2 && ecl p.2 &&
    eqs.all fun q => noC p.1 q.1) &&
  decide ((iteRecs s).map (·.1)).Nodup

def kindB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List (List Ent)) : RK → Bool
  | .aux t k _ => auxStepB tab eqs K t k
  | .cs envTs A B S rhs a0 b0 k n _ => csB tab eqs K envTs A B S rhs a0 b0 k n
  | .pd ps res b n en _ => pdB tab eqs K sig kf L0 ps res b n en
  | .it s => itB tab eqs K s
  | .lp _ _ _ _ _ _ _ _ _ _ => false

theorem ne_found {env : Env} {a b : Name} {c : ConstantInfo} (ha : env.find? a = some c) (hb : env.find? b = none) :
    a ≠ b := by rintro rfl; rw [ha] at hb; cases hb

theorem extG_thms (pf : Expr) : ∀ (L : List (Name × Expr)) (env : Env),
    extG env (L.map fun p => Ent.t p.1 p.2 pf) = extThms env L
  | [], _ => rfl
  | p :: L, env => extG_thms pf L (ext env (.thmInfo ⟨p.1, [], p.2⟩))

/-- a def + theorem pair's step conclusion, as `StepOut` -/
theorem pairOut {tab : Tab} {eqs : List (Expr × Expr)} {env : Env} {M : Model V env} {k n : Name} {T v stmt pf : Expr}
    {hint : ReducibilityHint}
    (h : ∃ M2 : Model V (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)),
      CvalParams M2 ∧ natLitSupported (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)) = true ∧
      TabOk M2 tab ∧ EqsOk M2 eqs ∧ (∀ m, m ≠ k → m ≠ n → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x →
        Denotes M2.cval (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)) φ ρ e x) ∧
      ∀ φ ρ, Denotes M2.cval (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)) φ ρ v (M2.cval k φ)) :
    StepOut tab eqs M [.d k T v hint, .t n stmt pf] := by
  obtain ⟨M2, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨M2, h1, h2, h3, h4, fun m hm => ?_, h6, fun p hp => ?_⟩
  · simp only [gNames, List.map_cons, List.map_nil, List.mem_cons, Ent.name, not_or] at hm
    exact h5 m hm.1 hm.2.1
  · simp only [defsOf, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact h7

theorem kind_step {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat}
    {L0 : List (List Ent)} (x : RK) (hx : kindB tab eqs K sig kf L0 x = true) {env : Env} {M : Model V env}
    {ds : Array Declaration} (hst : Stores ds env)
    (hdeq : ∀ t ∈ deqThms, ∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ ds)
    (hB : BB eqs L0 M) (htab : TabOk M tab) (hfr : ∀ n ∈ gNames x.toG, env.find? n = none) :
    StepOut tab eqs M x.toG := by
  obtain ⟨hb, hd⟩ := hB
  obtain ⟨cC, hfC, hrC, hlC⟩ := hb.fC
  obtain ⟨cM, hfM, hrM⟩ := hb.fM
  match x, hx, hfr with
  | .aux t k hint, hx, hfr =>
    have hk := hfr k (by simp [RK.toG, gNames, Ent.name])
    have hn := hfr t.n (by simp [RK.toG, gNames, Ent.name])
    rw [RK.toG]; exact pairOut (aux_stepB hb.hP hb.hnat htab hb.heqs t k hint hx hk hn)
  | .cs envTs A B S rhs a0 b0 k n hint, hx, hfr =>
    have hk := hfr k (by simp [RK.toG, gNames, Ent.name])
    have hn := hfr n (by simp [RK.toG, gNames, Ent.name])
    simp only [kindB, csB, Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hx
    obtain ⟨hPr, hMk, hkn, hkF, hkE, hnF, hnE, hTs, hTy, hA1, hB1, ha0, hb0, hSc, hS, hr, hS0, hlf, hw, hwT, hwS,
      he, heT, heS, hno⟩ := hx
    rw [RK.toG]; exact pairOut (cases_step hb.hP hb.hnat htab hb.heqs hPr hMk hfC hrC hlC hfM hrM
      hb.hEq envTs A B S rhs a0 b0 k n hint hk hn hkn hkF hkE hnF hnE (ne_found hfC hk) (ne_found hfC hn)
      (ne_found hfM hk) (ne_found hfM hn) (List.all_eq_true.mpr hTs) (fun T hT => sortTy_of (hTy T hT))
      (tyOk_sound hA1) (tyOk_sound hB1) (tyOk_sound ha0) (tyOk_sound hb0) (tyOk_sound hSc) (tyOk_sound hS)
      (tyOk_sound hr) hS0 hlf hw hwT hwS he heT heS (fun p hp => by simpa using hno p hp))
  | .pd ps res b n en hint, hx, hfr =>
    have hk := hfr n (by simp [RK.toG, gNames, Ent.name])
    have hn := hfr en (by simp [RK.toG, gNames, Ent.name])
    simp only [kindB, pdB, Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hx
    obtain ⟨hPr, hdq, hne, hnF, hnE, heF, heE, hok, hdel, hty, hT, hres, hw, hwT, hwS, he, heT, heS, hno⟩ := hx
    have hthms : DeqOk ds tab eqs := fun t ht => by
      have := List.all_eq_true.mp hdq t ht
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨h1, h2⟩, h3⟩ := this
      exact ⟨hdeq t ht, tyOk_sound h1, tyOk_sound h2, tyOk_sound h3⟩
    have hadel : ADel M sig kf n 0 ps.reverse b := by
      intro p hp
      obtain ⟨-, hh, hr⟩ := hdel p hp
      cases ht : tab p.1 with
      | none => rw [ht] at hh; cases hh
      | some h =>
        rw [ht] at hh
        have hps : h.ps = [] := List.isEmpty_iff.mp hh
        have hs := htab _ _ ht
        have dC : ∀ φ ρ, Denotes M.cval env φ ρ (.const p.1 []) (M.cval p.1 φ) := fun φ ρ => by
          have := hs.den φ ρ [] (by rw [hps]; rfl)
          rwa [hps] at this
        obtain ⟨g, hgL, hpg⟩ := List.any_eq_true.mp hr
        refine ⟨dC, fun φ ρ => hd g hgL p (List.elem_iff.mp hpg) (const_found (dC φ ρ)) φ ρ⟩
    rw [RK.toG]; exact pairOut (pdef_step hb.hP hb.hnat htab hb.heqs hst hthms hPr hfC hlC hb.hEq sig kf K
      ps res b n en hint n 0 hk hn hne hnF hnE heF heE (ne_found hfC hk) hok hadel (fun p hp => (hdel p hp).1) hty hT hres
      hw hwT hwS he heT heS (fun p hp => by simpa using hno p hp))
  | .lp nS cj rest res z s iz isu sAux hint, hx, _ => simp [kindB] at hx
  | .it s, hx, hfr =>
    simp only [kindB, itB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hx
    obtain ⟨⟨⟨⟨hdq, hU⟩, hSty⟩, hrec⟩, hnd⟩ := hx
    have hthms : DeqOk ds tab eqs := fun t ht => by
      have := List.all_eq_true.mp hdq t ht
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨h1, h2⟩, h3⟩ := this
      exact ⟨hdeq t ht, tyOk_sound h1, tyOk_sound h2, tyOk_sound h3⟩
    have hfr' : ∀ p ∈ iteRecs s, env.find? p.1 = none := fun p hp =>
      hfr p.1 (by simp only [RK.toG, gNames, List.map_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
    obtain ⟨M2, h1, h2, h3, h4, h5, h6⟩ := iteThms_step hst hb.hP hb.hnat htab hb.heqs hthms hU hb.gen
      (tyOk_sound hSty) hfr' (of_decide_eq_true hnd) (fun p hp => by
        obtain ⟨⟨⟨⟨hF, hE⟩, hw⟩, he⟩, hno⟩ := hrec p hp
        exact ⟨hF, hE, hw, he, fun q hq => hno q hq⟩)
    unfold StepOut
    rw [show RK.toG (.it s) = (iteRecs s).map (fun p => Ent.t p.1 p.2 (.bvar 0)) by rw [RK.toG], extG_thms]
    refine ⟨M2, h1, h2, h3, h4, fun m hm => h5 m (by simpa [gNames, List.map_map, Ent.name] using hm), h6,
      fun p hp => ?_⟩
    simp [defsOf, List.filterMap_map] at hp

end Bridge.Close
