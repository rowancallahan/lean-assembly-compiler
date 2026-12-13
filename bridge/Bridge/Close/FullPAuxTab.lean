/- Bridge.Close.FullPAuxTab (FullOk, the `.aux` half at `closeTab ph`): the table, fuel and name side conditions
of `auxStepB_of` discharged at the full program table, for an aux name (`d.k.<i>` / `d.kbt.<i>` / `d.kbe.<i>`). -/
import Bridge.Close.FullPAux
import Bridge.Gen.Local
import Bridge.GenNames

namespace Bridge.Close.P
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem closeTab_good (ph : List (Name × Head)) {n : Name} (hn : goodN n = true) : closeTab ph n = closeTab [] n := by
  simp only [goodN, Bool.and_eq_true] at hn
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn.2
  rw [closeTab_pre ph hv, closeTab_pre [] hv]

theorem eq_tab (ph : List (Name × Head)) :
    (match closeTab ph eqName with | some h => h.ps.length == 1 | none => false) = true := by
  have h : ∃ v, (Gen.fragPre ++ deqHeads).lookup eqName = some v ∧ (v.ps.length == 1) = true := by
    decide +kernel
  obtain ⟨v, hv, h1⟩ := h
  rw [closeTab_pre ph hv]; exact h1

/-- a shape's type is a sort at the full table -/
theorem sortTyB_trS (ph : List (Name × Head)) (s : Sh) (K : Nat) (hK : 3 * pc s + 4 ≤ K) :
    sortTyB (closeTab ph) Gen.fragEqs K (trS s) = true := by
  have h := Bridge.Gen.InferN.infer_tab_local (tab' := closeTab ph) K _ _ (infer_trS s K hK)
    (fun n hn => closeTab_good ph (goodN_trS s n hn))
  unfold sortTyB; rw [h]; cases s <;> rfl

theorem fragEqs_noC_aux (n : Name) (hn : auxLike n = true) : ∀ q ∈ Gen.fragEqs, noC n q.1 = true := by
  intro q hq
  apply noC_of_allC' (P := auxLike) hn
  simp only [Gen.fragEqs, GenTabs.eqsG, NanoLDen.eqs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl)
  all_goals decide +kernel

theorem aux_ne {name : Name} (hn : Bridge.GenNorm.isAuxName name = true) :
    name ≠ falseName ∧ name ≠ eqName ∧ name.str "eq" ≠ falseName ∧ name.str "eq" ≠ eqName := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; revert hn; decide
  · rintro rfl; revert hn; decide
  · intro h; injection h with _ h2; revert h2; decide
  · intro h; injection h with _ h2; revert h2; decide

/-- **`auxStepB` of a `let` / `ite`-branch aux equation at the full program table**, from its `Thm.ok` there, at
every fuel that types its telescope's shapes -/
theorem auxStepB_tab (ph : List (Name × Head)) {K : Nat} {name : Name} {Δ : List Sh} {S : Sh} {rhs : Expr}
    (hn : Bridge.GenNorm.isAuxName name = true)
    (hok : (auxThm name Δ S rhs).ok (closeTab ph) Gen.fragEqs K = true) (hgp : GP rhs)
    (hK : ∀ s ∈ Δ, 3 * pc s + 4 ≤ K) :
    auxStepB (closeTab ph) Gen.fragEqs K (auxThm name Δ S rhs) name = true :=
  auxStepB_of hok hgp (fun s hs => sortTyB_trS ph s K (hK s hs))
    (fun q hq => ⟨fragEqs_noC_aux name (by simp [auxLike, hn]) q hq,
      fragEqs_noC_aux (name.str "eq") (by simp [auxLike, Bridge.GenNorm.auxNameOf?, hn]) q hq⟩)
    (aux_ne hn) (eq_tab ph)

end Bridge.Close.P
