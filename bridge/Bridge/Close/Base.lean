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

theorem recNames_eq (L : List (List Ent)) : recNames L = L.flatten.map Ent.name := by
  induction L with
  | nil => rfl
  | cons g gs ih => simp [recNames, gNames] at ih ⊢; rw [ih]

theorem inj_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, h, _, _ => by simp at h
  | a :: l, hnd, x, y, hx, hy, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · rw [ex, ey]
    · subst ex; exact absurd e.symm (hnd.1 y hy')
    · subst ey; exact absurd e (hnd.1 x hx')
    · exact inj_of_nodup_map hnd.2 hx' hy' e

theorem keyUniq_of {L : List (List Ent)} (hnd : (recNames L).Nodup) : KeyUniq L := by
  intro g hg p hp g' hg' e he hen
  obtain ⟨e1, he1, hep⟩ := List.mem_filterMap.mp hp
  cases e1 with
  | t n s pf => simp at hep
  | d k T v hint =>
    simp only [Option.some.injEq] at hep
    subst hep
    rw [recNames_eq] at hnd
    have : e = .d k T v hint := inj_of_nodup_map hnd (List.mem_flatten.mpr ⟨g', hg', he⟩)
      (List.mem_flatten.mpr ⟨g, hg, he1⟩) (by simpa [Ent.name] using hen)
    subst this
    exact List.mem_filterMap.mpr ⟨_, he, rfl⟩


/-- a table's sub-table is backed -/
theorem tabOk_sub {env : Env} {M : Model V env} {T1 T2 : Tab} (h : TabOk M T1)
    (hs : ∀ n hd, T2 n = some hd → T1 n = some hd) : TabOk M T2 := fun n hd hn => h n hd (hs n hd hn)

/-- `Base` along a step that adds fresh names -/
theorem base_ext {eqs : List (Expr × Expr)} {env : Env} {M : Model V env} (hb : Base eqs M) {g : List Ent}
    (hfr : ∀ n ∈ gNames g, env.find? n = none) {M2 : Model V (extG env g)} (hP2 : CvalParams M2)
    (hnat2 : natLitSupported (extG env g) = true) (heqs2 : EqsOk M2 eqs)
    (htr : ∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (extG env g) φ ρ e x) : Base eqs M2 := by
  obtain ⟨cC, hfC, hrC, hlC⟩ := hb.fC
  obtain ⟨cM, hfM, hrM⟩ := hb.fM
  obtain ⟨⟨c1, f1, r1⟩, ⟨c2, f2, r2⟩, ⟨c3, f3, r3⟩, ⟨c4, f4, r4⟩, ⟨c5, f5, r5⟩, ⟨c6, f6, r6⟩⟩ := hb.gen
  exact ⟨hP2, hnat2, heqs2, ⟨cC, find_extG hfr hfC, hrC, hlC⟩, ⟨cM, find_extG hfr hfM, hrM⟩,
    fun φ ρ => (hb.hEq φ ρ).elim fun E h => ⟨E, htr φ ρ _ _ h⟩,
    ⟨⟨c1, find_extG hfr f1, r1⟩, ⟨c2, find_extG hfr f2, r2⟩, ⟨c3, find_extG hfr f3, r3⟩,
      ⟨c4, find_extG hfr f4, r4⟩, ⟨c5, find_extG hfr f5, r5⟩, ⟨c6, find_extG hfr f6, r6⟩⟩⟩

end Bridge.Close
