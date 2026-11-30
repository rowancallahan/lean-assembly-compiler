/- Bridge.Close.FullAuxK (EXPR-1, FullOk assembly): `auxStepB` from its parts. -/
import Bridge.Close.FullAux
import Bridge.Close.FullSide
import Bridge.Close.FullWf
import Bridge.Close.StepB

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec Bridge.GenNorm

theorem auxStepB_of {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat} {t : Thm} {k : Name}
    (hok : t.ok tab eqs K = true) (hlhs : t.lhs = Engine.apps (.const k []) (bvarsE t.Ts.length))
    (hT : ∀ T ∈ t.Ts, EngineLam.wfk 0 T = true ∧ sortTyB tab eqs K T = true)
    (hS : EngineLam.wfk 0 t.S = true) (hlam : EngineLam.wfk 0 (Gen.lamV t.Ts t.rhs) = true)
    (hst : EngineLam.wfk 0 t.stmt = true) (he1 : ecl (Gen.lamV t.Ts t.rhs) = true) (he2 : ecl (piV t.Ts t.S) = true)
    (he3 : ecl t.stmt = true) (hnc : eqs.all (fun p => noC k p.1 && noC t.n p.1) = true)
    (hn : t.n = k.str "eq") (hk : closeName k = true)
    (heq : (match tab eqName with | some h => h.ps.length == 1 | none => false) = true) :
    auxStepB tab eqs K t k = true := by
  obtain ⟨h1, h2, h3⟩ := thmOk_parts hok
  have hkn := closeName_ne hk
  have htn : (t.n != falseName) = true ∧ (t.n != eqName) = true := by
    rw [hn]; constructor <;> (simp only [bne_iff_ne, ne_eq]; intro h; injection h with _ h2; revert h2; decide)
  have hne : (t.n != k) = true := by rw [hn]; exact eq_ne_self k
  unfold auxStepB
  simp only [h1, h2, h3, hS, hlam, hst, he1, he2, he3, hnc, hne, hkn.1, hkn.2, htn.1, htn.2, heq, hlhs, beq_self_eq_true,
    Bool.and_true, Bool.true_and, List.all_eq_true]
  have hall : (t.Ts.all fun T => EngineLam.wfk 0 T && sortTyB tab eqs K T) = true :=
    List.all_eq_true.2 fun T hTm => by simp [(hT T hTm).1, (hT T hTm).2]
  rw [hall, Bool.true_and]
  cases hq : tab eqName with
  | none => rw [hq] at heq; cases heq
  | some h => rw [hq] at heq; exact heq

end Bridge.Close
