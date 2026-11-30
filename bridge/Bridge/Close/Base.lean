/- Bridge.Close.Base (CLOSE-B): the invariant the record fold carries besides `Stores` and the table.

`Base`: the model facts every step needs (`CvalParams`, `natLitSupported`, `EqsOk`), the prelude's stored
`Prod.casesOn` and `pcases_mk`, and `Eq`'s denotation. `BB L0`: `Base` plus δ for every record of `L0` already in
the env. A step that adds one record pair and proves its own δ keeps `BB` (`bb_step`). -/
import Bridge.Close.RecFold
import Bridge.Close.PDef

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open Bridge.Real.NanoDen (nm nm2)

universe w
variable {V : Type w} [SetTheory V]

structure Base (eqs : List (Expr × Expr)) {env : Env} (M : Model V env) : Prop where
  hP : CvalParams M
  hnat : natLitSupported env = true
  heqs : EqsOk M eqs
  fC : ∃ cC : ConstantInfo, env.find? (nm2 "Prod" "casesOn") = some cC ∧
    cC.toConstantVal.type.resetMeta = pcasesTyD ∧ cC.toConstantVal.levelParams = pcN
  fM : ∃ cM : ConstantInfo, env.find? (nm "pcases_mk") = some cM ∧ cM.toConstantVal.type.resetMeta = pcasesMkStmt
  hEq : ∀ φ ρ, ∃ E, Denotes M.cval env φ ρ (.const eqName [L1]) E

/-- `Base` and δ for the records of `L0` present in the env -/
def BB (eqs : List (Expr × Expr)) (L0 : List Rec) {env : Env} (M : Model V env) : Prop :=
  Base eqs M ∧ ∀ r ∈ L0, env.find? r.k ≠ none → ∀ φ ρ, Denotes M.cval env φ ρ r.v (M.cval r.k φ)

theorem find_extR {env : Env} {r : Rec} (hn : env.find? r.n = none) {m : Name} {c : ConstantInfo}
    (hk : env.find? r.k = none) (hm : env.find? m = some c) : (extR env r).find? m = some c := by
  have h1 : m ≠ r.n := ne_of_find (c := r.tC) hn hm
  have h2 : m ≠ r.k := ne_of_find (c := r.dC) hk hm
  simp only [extR]
  rw [find_ext_ne (show m ≠ r.tC.name from h1), find_ext_ne (show m ≠ r.dC.name from h2)]; exact hm

theorem find_extR_ne {env : Env} {r : Rec} {m : Name} (h1 : m ≠ r.k) (h2 : m ≠ r.n) :
    (extR env r).find? m = env.find? m := by
  simp only [extR]
  rw [find_ext_ne (show m ≠ r.tC.name from h2), find_ext_ne (show m ≠ r.dC.name from h1)]

/-- what a step proves, at the record `r` -/
def StepOut (tab : Tab) (eqs : List (Expr × Expr)) {env : Env} (M : Model V env) (r : Rec) : Prop :=
  ∃ M2 : Model V (extR env r), CvalParams M2 ∧ natLitSupported (extR env r) = true ∧ TabOk M2 tab ∧
    EqsOk M2 eqs ∧ (∀ m, m ≠ r.k → m ≠ r.n → M2.cval m = M.cval m) ∧
    (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (extR env r) φ ρ e x) ∧
    ∀ φ ρ, Denotes M2.cval (extR env r) φ ρ r.v (M2.cval r.k φ)

/-- a step keeps `BB` -/
theorem bb_step {tab : Tab} {eqs : List (Expr × Expr)} {L0 : List Rec}
    (hkey : ∀ r1 ∈ L0, ∀ r2 ∈ L0, r1.k = r2.k → r1 = r2) (hkn : ∀ r1 ∈ L0, ∀ r2 ∈ L0, r1.k ≠ r2.n)
    {r : Rec} (hr : r ∈ L0) {env : Env} {M : Model V env} (hB : BB eqs L0 M)
    (hk : env.find? r.k = none) (hn : env.find? r.n = none) (h : StepOut tab eqs M r) :
    ∃ M2 : Model V (extR env r), BB eqs L0 M2 ∧ TabOk M2 tab ∧
      (∀ m, m ≠ r.k → m ≠ r.n → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (extR env r) φ ρ e x) ∧
      ∀ φ ρ, Denotes M2.cval (extR env r) φ ρ r.v (M2.cval r.k φ) := by
  obtain ⟨M2, hP2, hnat2, htab2, heqs2, hsame, htr, hδ⟩ := h
  obtain ⟨hb, hd⟩ := hB
  obtain ⟨cC, hfC, hrC, hlC⟩ := hb.fC
  obtain ⟨cM, hfM, hrM⟩ := hb.fM
  refine ⟨M2, ⟨⟨hP2, hnat2, heqs2, ⟨cC, find_extR hn hk hfC, hrC, hlC⟩, ⟨cM, find_extR hn hk hfM, hrM⟩,
    fun φ ρ => ?_⟩, fun r' hr' hf φ ρ => ?_⟩, htab2, hsame, htr, hδ⟩
  · obtain ⟨E, dE⟩ := hb.hEq φ ρ; exact ⟨E, htr φ ρ _ _ dE⟩
  · by_cases e1 : r'.k = r.k
    · rw [hkey r' hr' r hr e1]; exact hδ φ ρ
    · have e2 : r'.k ≠ r.n := hkn r' hr' r hr
      rw [find_extR_ne e1 e2] at hf
      rw [hsame _ e1 e2]; exact htr φ ρ _ _ (hd r' hr' hf φ ρ)

end Bridge.Close
