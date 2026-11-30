/- Bridge.Close.Fold (CLOSE-B): `aux_stepB` folded over a list of aux equations. Every aux def and aux equation
record of a stream (those passing `auxStepB`, with fresh and distinct names) is added to a model with no checker
run, δ-faithfully, keeping the engine's hypotheses. -/
import Bridge.Close.StepB

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V]

/-- the env after the aux records of `L` (each: the def, then its equation) -/
def extAux (env : Env) : List (Thm × Name × ReducibilityHint) → Env
  | [] => env
  | (t, k, h) :: r => extAux (ext (ext env (auxDefC t k h)) (auxThmC t)) r

def auxNames (L : List (Thm × Name × ReducibilityHint)) : List Name := L.flatMap fun x => [x.2.1, x.1.n]

theorem aux_fold {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat} :
    ∀ (L : List (Thm × Name × ReducibilityHint)) {env : Env} {M : Model V env}, CvalParams M →
      natLitSupported env = true → TabOk M tab → EqsOk M eqs →
      (∀ x ∈ L, auxStepB tab eqs K x.1 x.2.1 = true) →
      (∀ n ∈ auxNames L, env.find? n = none) → (auxNames L).Nodup →
      ∃ M' : Model V (extAux env L), CvalParams M' ∧ natLitSupported (extAux env L) = true ∧
        TabOk M' tab ∧ EqsOk M' eqs ∧
        (∀ n, n ∉ auxNames L → M'.cval n = M.cval n) ∧
        (∀ φ ρ e v, Denotes M.cval env φ ρ e v → Denotes M'.cval (extAux env L) φ ρ e v) ∧
        ∀ x ∈ L, ∀ φ ρ, Denotes M'.cval (extAux env L) φ ρ (Gen.lamV x.1.Ts x.1.rhs) (M'.cval x.2.1 φ)
  | [], env, M, hP, hnat, htab, heqs, _, _, _ =>
    ⟨M, hP, hnat, htab, heqs, fun _ _ => rfl, fun _ _ _ _ h => h, fun _ h => by simp at h⟩
  | (t, k, h) :: r, env, M, hP, hnat, htab, heqs, hB, hfr, hnd => by
    have hnames : auxNames ((t, k, h) :: r) = k :: t.n :: auxNames r := by simp [auxNames]
    rw [hnames] at hfr hnd
    obtain ⟨hk_notin, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨ht_notin, hnd''⟩ := List.nodup_cons.mp hnd'
    obtain ⟨M2, hP2, hnat2, htab2, heqs2, hsame2, htr2, hδ2⟩ :=
      aux_stepB hP hnat htab heqs t k h (hB _ List.mem_cons_self) (hfr k List.mem_cons_self)
        (hfr t.n (List.mem_cons_of_mem _ List.mem_cons_self))
    have hfr' : ∀ n ∈ auxNames r, (ext (ext env (auxDefC t k h)) (auxThmC t)).find? n = none := by
      intro n hn
      have h1 : n ≠ t.n := fun e => ht_notin (e ▸ hn)
      have h2 : n ≠ k := fun e => hk_notin (List.mem_cons_of_mem _ (e ▸ hn))
      rw [find_ext_ne (show n ≠ (auxThmC t).name from h1), find_ext_ne (show n ≠ (auxDefC t k h).name from h2)]
      exact hfr n (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn))
    obtain ⟨M', hP', hnat', htab', heqs', hsame', htr', hδ'⟩ :=
      aux_fold r hP2 hnat2 htab2 heqs2 (fun x hx => hB x (List.mem_cons_of_mem _ hx)) hfr' hnd''
    refine ⟨M', hP', hnat', htab', heqs', fun n hn => ?_, fun φ ρ e v hd => htr' φ ρ e v (htr2 φ ρ e v hd),
      fun x hx φ ρ => ?_⟩
    · rw [hnames] at hn
      simp only [List.mem_cons, not_or] at hn
      rw [hsame' n hn.2.2, hsame2 n hn.1 hn.2.1]
    · rcases List.mem_cons.mp hx with rfl | hx
      · have e : M'.cval k = M2.cval k := hsame' k (fun h' => hk_notin (List.mem_cons_of_mem _ h'))
        show Denotes M'.cval _ φ ρ _ (M'.cval k φ)
        rw [e]; exact htr' φ ρ _ _ (hδ2 φ ρ)
      · exact hδ' x hx φ ρ

end Bridge.Close
