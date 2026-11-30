/- Bridge.Close.Base (CLOSE-B): the invariant the record fold carries besides `Stores` and the table.

`Base`: the model facts every step needs (`CvalParams`, `natLitSupported`, `EqsOk`), the prelude's stored
`Prod.casesOn` and `pcases_mk`, and `Eq`'s denotation. `BB L0`: `Base` plus δ for every record of `L0` already in
the env. A step that adds one record pair and proves its own δ keeps `BB` (`bb_step`). -/
import Bridge.Close.RecFold
import Bridge.Close.PDef
import Bridge.Close.Ite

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
  gen : GenStored env

/-- `Base` and δ for the defs of `L0` present in the env -/
def BB (eqs : List (Expr × Expr)) (L0 : List (List Ent)) {env : Env} (M : Model V env) : Prop :=
  Base eqs M ∧ ∀ g ∈ L0, ∀ p ∈ defsOf g, env.find? p.1 ≠ none → ∀ φ ρ, Denotes M.cval env φ ρ p.2 (M.cval p.1 φ)

theorem find_extG {env : Env} {g : List Ent} (hfr : ∀ n ∈ gNames g, env.find? n = none) {m : Name}
    {c : ConstantInfo} (hm : env.find? m = some c) : (extG env g).find? m = some c := by
  rw [find_extG_ne (fun h => by rw [hfr m h] at hm; cases hm)]; exact hm

/-- what a step proves, at the group `g` -/
def StepOut (tab : Tab) (eqs : List (Expr × Expr)) {env : Env} (M : Model V env) (g : List Ent) : Prop :=
  ∃ M2 : Model V (extG env g), CvalParams M2 ∧ natLitSupported (extG env g) = true ∧ TabOk M2 tab ∧
    EqsOk M2 eqs ∧ (∀ m, m ∉ gNames g → M2.cval m = M.cval m) ∧
    (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (extG env g) φ ρ e x) ∧
    ∀ p ∈ defsOf g, ∀ φ ρ, Denotes M2.cval (extG env g) φ ρ p.2 (M2.cval p.1 φ)

/-- records are determined by their names across `L0` (from `Nodup (recNames L0)`) -/
def KeyUniq (L0 : List (List Ent)) : Prop :=
  ∀ g ∈ L0, ∀ p ∈ defsOf g, ∀ g' ∈ L0, ∀ e ∈ g', e.name = p.1 → p ∈ defsOf g'

/-- a step keeps `BB` -/
theorem bb_step {tab : Tab} {eqs : List (Expr × Expr)} {L0 : List (List Ent)} (hkey : KeyUniq L0)
    {g : List Ent} (hg : g ∈ L0) {env : Env} {M : Model V env} (hB : BB eqs L0 M)
    (hfr : ∀ n ∈ gNames g, env.find? n = none) (h : StepOut tab eqs M g) :
    ∃ M2 : Model V (extG env g), BB eqs L0 M2 ∧ TabOk M2 tab ∧
      (∀ m, m ∉ gNames g → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (extG env g) φ ρ e x) ∧
      ∀ p ∈ defsOf g, ∀ φ ρ, Denotes M2.cval (extG env g) φ ρ p.2 (M2.cval p.1 φ) := by
  obtain ⟨M2, hP2, hnat2, htab2, heqs2, hsame, htr, hδ⟩ := h
  obtain ⟨hb, hd⟩ := hB
  obtain ⟨cC, hfC, hrC, hlC⟩ := hb.fC
  obtain ⟨cM, hfM, hrM⟩ := hb.fM
  have G := hb.gen
  have hG : GenStored (extG env g) := by
    obtain ⟨⟨c1, f1, r1⟩, ⟨c2, f2, r2⟩, ⟨c3, f3, r3⟩, ⟨c4, f4, r4⟩, ⟨c5, f5, r5⟩, ⟨c6, f6, r6⟩⟩ := G
    exact ⟨⟨c1, find_extG hfr f1, r1⟩, ⟨c2, find_extG hfr f2, r2⟩, ⟨c3, find_extG hfr f3, r3⟩,
      ⟨c4, find_extG hfr f4, r4⟩, ⟨c5, find_extG hfr f5, r5⟩, ⟨c6, find_extG hfr f6, r6⟩⟩
  refine ⟨M2, ⟨⟨hP2, hnat2, heqs2, ⟨cC, find_extG hfr hfC, hrC, hlC⟩, ⟨cM, find_extG hfr hfM, hrM⟩,
    fun φ ρ => ?_, hG⟩, fun g' hg' p hp hf φ ρ => ?_⟩, htab2, hsame, htr, hδ⟩
  · obtain ⟨E, dE⟩ := hb.hEq φ ρ; exact ⟨E, htr φ ρ _ _ dE⟩
  · by_cases e1 : p.1 ∈ gNames g
    · obtain ⟨e, he, hen⟩ := List.mem_map.mp e1
      exact hδ p (hkey g' hg' p hp g hg e he hen) φ ρ
    · rw [find_extG_ne e1] at hf
      rw [hsame _ e1]; exact htr φ ρ _ _ (hd g' hg' p hp hf φ ρ)

end Bridge.Close
