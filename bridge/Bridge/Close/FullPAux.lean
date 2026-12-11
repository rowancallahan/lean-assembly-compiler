/- Bridge.Close.FullPAux (FullOk, the `.aux` / `.cs` half): the side conditions `auxStepB` / `csB` of an aux record
at the FULL program table, from the equation's `Thm.ok` there (`ProgCkFacts.emitXs_progCk_facts_ev`), the syntactic
facts of `NGood`, and the telescope's sorts. -/
import Bridge.Close.ProgCkSplit
import Bridge.Close.NGood
import Bridge.Close.ItTab
import Bridge.Close.ItClosed
import Bridge.Close.Stored
import Bridge.Close.Hd
import Bridge.Real.TySubst

namespace Bridge.Close.P
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem str_ne (n : Name) (s : String) : n.str s ≠ n := fun h => by
  have := congrArg sizeOf h
  simp at this
  omega

/-- scope of a λ-telescope over closed binder types -/
theorem wfk_lamV' : ∀ (Ts : List Expr) (k : Nat) {B : Expr}, (∀ T ∈ Ts, ∀ j, EngineLam.wfk j T = true) →
    EngineLam.wfk (k + Ts.length) B = true → EngineLam.wfk k (Gen.lamV Ts B) = true
  | [], k, _, _, hB => by rw [List.length_nil, Nat.add_zero] at hB; exact hB
  | T :: Ts, k, B, hT, hB => by
    have hB' : EngineLam.wfk (k + 1 + Ts.length) B = true := by
      rw [← hB]; congr 1; simp only [List.length_cons]; omega
    show (EngineLam.wfk k T && EngineLam.wfk (k + 1) (Gen.lamV Ts B)) = true
    rw [hT T List.mem_cons_self k, wfk_lamV' Ts (k + 1) (fun T h => hT T (List.mem_cons_of_mem _ h)) hB']
    rfl

/-- scope of a Π-telescope over closed binder types -/
theorem wfk_piV' : ∀ (Ts : List Expr) (k : Nat) {B : Expr}, (∀ T ∈ Ts, ∀ j, EngineLam.wfk j T = true) →
    EngineLam.wfk (k + Ts.length) B = true → EngineLam.wfk k (piV Ts B) = true
  | [], k, _, _, hB => by rw [List.length_nil, Nat.add_zero] at hB; exact hB
  | T :: Ts, k, B, hT, hB => by
    have hB' : EngineLam.wfk (k + 1 + Ts.length) B = true := by
      rw [← hB]; congr 1; simp only [List.length_cons]; omega
    show (EngineLam.wfk k T && EngineLam.wfk (k + 1) (piV Ts B)) = true
    rw [hT T List.mem_cons_self k, wfk_piV' Ts (k + 1) (fun T h => hT T (List.mem_cons_of_mem _ h)) hB']
    rfl

/-- **`auxStepB` of a `let` / `ite`-branch aux equation** `auxThm name Δ S rhs` at a table where it passes `Thm.ok` -/
theorem auxStepB_of {tab : Tab} {K : Nat} {name : Name} {Δ : List Sh} {S : Sh} {rhs : Expr}
    (hok : (auxThm name Δ S rhs).ok tab Gen.fragEqs K = true) (hgp : GP rhs)
    (hsort : ∀ s ∈ Δ, sortTyB tab Gen.fragEqs K (trS s) = true)
    (hnoC : ∀ q ∈ Gen.fragEqs, noC name q.1 = true ∧ noC (name.str "eq") q.1 = true)
    (hne : name ≠ falseName ∧ name ≠ eqName ∧ name.str "eq" ≠ falseName ∧ name.str "eq" ≠ eqName)
    (heq : (match tab eqName with | some h => h.ps.length == 1 | none => false) = true) :
    auxStepB tab Gen.fragEqs K (auxThm name Δ S rhs) name = true := by
  simp only [Thm.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
  have hTs : (auxThm name Δ S rhs).Ts = (Δ.map trS).reverse := rfl
  have hlen : (auxThm name Δ S rhs).Ts.length = Δ.length := by simp [hTs]
  have hT : ∀ T ∈ (auxThm name Δ S rhs).Ts, ∃ s ∈ Δ, T = trS s := by
    intro T h; rw [hTs] at h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    exact ⟨s, hs, rfl⟩
  have hwT : ∀ T ∈ (auxThm name Δ S rhs).Ts, ∀ j, EngineLam.wfk j T = true := by
    intro T h j; obtain ⟨s, -, rfl⟩ := hT T h; exact wfk_trS j s
  have hgT : ∀ T ∈ (auxThm name Δ S rhs).Ts, GP T := by
    intro T h; obtain ⟨s, -, rfl⟩ := hT T h; exact GP_trS s
  have hqt : QT (auxThm name Δ S rhs) := QT_auxThm name Δ S hgp
  have hwr : EngineLam.wfk (0 + (auxThm name Δ S rhs).Ts.length) rhs = true := by
    rw [Nat.zero_add]; exact Bridge.Real.TySubst.sc_wfk h4
  simp only [auxStepB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact List.all_eq_true.mp h1
  · exact h5
  · exact h7
  · rw [hlen]; rfl
  · intro T h
    obtain ⟨s, hs, rfl⟩ := hT T h
    exact ⟨wfk_trS 0 s, hsort s hs⟩
  · exact wfk_trS 0 S
  · exact wfk_lamV' _ 0 hwT hwr
  · show EngineLam.wfk 0 (piV _ (eqE _ (trS S) _ rhs)) = true
    refine wfk_piV' _ 0 hwT ?_
    have hl := Bridge.Real.TySubst.sc_wfk h3
    rw [Nat.zero_add]
    simp only [eqE, EngineLam.wfk, Bool.and_eq_true]
    exact ⟨⟨⟨trivial, wfk_trS _ S⟩, hl⟩, Bridge.Real.TySubst.sc_wfk h4⟩
  · exact ((GP_lamV _ _).mpr ⟨hgT, hgp⟩).1
  · exact ((GP_piV _ _).mpr ⟨hgT, GP_trS S⟩).1
  · exact hqt.2.2.2.1
  · intro q hq; exact hnoC q hq
  · exact str_ne name "eq"
  · exact hne.1
  · exact hne.2.1
  · exact hne.2.2.1
  · exact hne.2.2.2
  · exact heq

end Bridge.Close.P
