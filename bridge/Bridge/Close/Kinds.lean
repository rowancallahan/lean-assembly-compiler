/- Bridge.Close.Kinds (CLOSE-B): the three kinds of record pair, each with ONE Bool check and its step.

* `aux t k`: a let/ite aux def `k := λ Ts. rhs` and its equation `t` (`aux_stepB`);
* `cs …`: a `Prod.casesOn` aux def and its ι-equation at `Prod.mk` (`cases_step`);
* `pd …`: a program def `n := λ ps. tr b` (its ORIGINAL value) and `n.eq` (`pdef_step`).

`kindB` is the check at the table `tab` of the names present; `kind_step` turns it into `StepOut`. -/
import Bridge.Close.Base

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

universe w
variable {V : Type w} [SetTheory V]

inductive RK where
  | aux (t : Thm) (k : Name) (hint : ReducibilityHint)
  | cs (envTs : List Expr) (A B S rhs a0 b0 : Expr) (k n : Name) (hint : ReducibilityHint)
  | pd (ps : List Sh) (res : Sh) (b : X) (n en : Name) (hint : ReducibilityHint)

def csStmt (envTs : List Expr) (A B S rhs : Expr) (k : Name) : Expr :=
  piV (envTs ++ [A, B]) (eqE L1 S (apps (.const k []) (GenNorm.bvarsE2 envTs.length ++ [mkTe A B (.bvar 1) (.bvar 0)])) rhs)
def pdStmt (ps : List Sh) (res : Sh) (b : X) (n : Name) : Expr :=
  piV (ps.map trS) (eqE L1 (trS res) (apps (.const n []) (bvarsE ps.length)) (N ps.reverse b))

/-- the record pair of a kind (the theorem's proof term is not read: its truth is proved) -/
def RK.toRec : RK → Rec
  | .aux t k hint => ⟨k, piV t.Ts t.S, Gen.lamV t.Ts t.rhs, hint, t.n, t.stmt, .bvar 0⟩
  | .cs envTs A B S rhs _ _ k n hint =>
    ⟨k, piV (envTs ++ [PTe A B]) S, Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs), hint, n,
      csStmt envTs A B S rhs k, .bvar 0⟩
  | .pd ps res b n en hint =>
    ⟨n, piV (ps.map trS) (trS res), Gen.lamV (ps.map trS) (tr b), hint, en, pdStmt ps res b n, .bvar 0⟩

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
    (L0 : List Rec) (ps : List Sh) (res : Sh) (b : X) (n en : Name) : Bool :=
  tab (nm "Prod") == some GenIte.prodHead &&
  en != n && n != falseName && n != eqName && en != falseName && en != eqName &&
  nok sig kf K tab eqs ps.reverse b &&
  (auxRecs sig kf ps.reverse b).all (fun p => p.1 != n &&
    (match tab p.1 with | some h => h.ps.isEmpty | none => false) && L0.any (fun r => r.k == p.1 && r.v == p.2)) &&
  tyOk tab eqs (ps.reverse.map trS) K (N ps.reverse b) (trS res) &&
  ps.all (fun s => tyOk tab eqs [] K (trS s) (.sort L1)) && tyOk tab eqs [] K (trS res) (.sort L1) &&
  EngineLam.wfk 0 (Gen.lamV (ps.map trS) (tr b)) && EngineLam.wfk 0 (piV (ps.map trS) (trS res)) &&
  EngineLam.wfk 0 (pdStmt ps res b n) &&
  ecl (Gen.lamV (ps.map trS) (tr b)) && ecl (piV (ps.map trS) (trS res)) && ecl (pdStmt ps res b n) &&
  eqs.all (fun p => noC n p.1 && noC en p.1)

def kindB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat)
    (L0 : List Rec) : RK → Bool
  | .aux t k _ => auxStepB tab eqs K t k
  | .cs envTs A B S rhs a0 b0 k n _ => csB tab eqs K envTs A B S rhs a0 b0 k n
  | .pd ps res b n en _ => pdB tab eqs K sig kf L0 ps res b n en

theorem ne_found {env : Env} {a b : Name} {c : ConstantInfo} (ha : env.find? a = some c) (hb : env.find? b = none) :
    a ≠ b := by rintro rfl; rw [ha] at hb; cases hb

theorem kind_step {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat}
    {L0 : List Rec} (x : RK) (hx : kindB tab eqs K sig kf L0 x = true) {env : Env} {M : Model V env}
    (hB : BB eqs L0 M) (htab : TabOk M tab) (hk : env.find? x.toRec.k = none) (hn : env.find? x.toRec.n = none) :
    StepOut tab eqs M x.toRec := by
  obtain ⟨hb, hd⟩ := hB
  obtain ⟨cC, hfC, hrC, hlC⟩ := hb.fC
  obtain ⟨cM, hfM, hrM⟩ := hb.fM
  match x, hx, hk, hn with
  | .aux t k hint, hx, hk, hn =>
    obtain ⟨M2, h1, h2, h3, h4, h5, h6, h7⟩ := aux_stepB hb.hP hb.hnat htab hb.heqs t k hint hx hk hn
    exact ⟨M2, h1, h2, h3, h4, h5, h6, h7⟩
  | .cs envTs A B S rhs a0 b0 k n hint, hx, hk, hn =>
    simp only [kindB, csB, Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hx
    obtain ⟨hPr, hMk, hkn, hkF, hkE, hnF, hnE, hTs, hTy, hA1, hB1, ha0, hb0, hSc, hS, hr, hS0, hlf, hw, hwT, hwS,
      he, heT, heS, hno⟩ := hx
    obtain ⟨M2, h1, h2, h3, h4, h5, h6, h7⟩ := cases_step hb.hP hb.hnat htab hb.heqs hPr hMk hfC hrC hlC hfM hrM
      hb.hEq envTs A B S rhs a0 b0 k n hint hk hn hkn hkF hkE hnF hnE (ne_found hfC hk) (ne_found hfC hn)
      (ne_found hfM hk) (ne_found hfM hn) (List.all_eq_true.mpr hTs) (fun T hT => sortTy_of (hTy T hT))
      (tyOk_sound hA1) (tyOk_sound hB1) (tyOk_sound ha0) (tyOk_sound hb0) (tyOk_sound hSc) (tyOk_sound hS)
      (tyOk_sound hr) hS0 hlf hw hwT hwS he heT heS (fun p hp => by simpa using hno p hp)
    exact ⟨M2, h1, h2, h3, h4, h5, h6, h7⟩
  | .pd ps res b n en hint, hx, hk, hn =>
    simp only [kindB, pdB, Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hx
    obtain ⟨hPr, hne, hnF, hnE, heF, heE, hok, hdel, hty, hT, hres, hw, hwT, hwS, he, heT, heS, hno⟩ := hx
    have hadel : ADel M sig kf ps.reverse b := by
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
        obtain ⟨r, hrL, hre⟩ := List.any_eq_true.mp hr
        simp only [Bool.and_eq_true, beq_iff_eq] at hre
        refine ⟨dC, fun φ ρ => ?_⟩
        rw [← hre.1, ← hre.2]
        exact hd r hrL (by rw [hre.1]; exact const_found (dC φ ρ)) φ ρ
    obtain ⟨M2, h1, h2, h3, h4, h5, h6, h7⟩ := pdef_step hb.hP hb.hnat htab hb.heqs hPr hfC hlC hb.hEq sig kf K
      ps res b n en hint hk hn hne hnF hnE heF heE (ne_found hfC hk) hok hadel (fun p hp => (hdel p hp).1) hty hT hres
      hw hwT hwS he heT heS (fun p hp => by simpa using hno p hp)
    exact ⟨M2, h1, h2, h3, h4, h5, h6, h7⟩

end Bridge.Close
