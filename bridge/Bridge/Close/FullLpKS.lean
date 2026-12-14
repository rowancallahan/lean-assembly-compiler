/- Bridge.Close.FullLpKS (CLOSE-PORT): `hkS` of ALT-C's `lpPartsK_full` — the succ arm's aux / cases records of a loop
def pass `kindB` at the full table, at all large `K`. -/
import Bridge.Close.FullPCs
import Bridge.Close.FullLpCtx
import Bridge.Gen.ProgCkFacts

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

namespace P

/-- **`kindB` of the `thmRK` record of an aux equation of the program**, at the full table -/
theorem kind_thmRK {kf K : Nat} {o : List (String × X × X)} (hK : fuelCs (allEqs kf o) ≤ K)
    (hok : (Gen.fragThms kf o).all (fun t => t.ok (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K) = true)
    {sig : String → Option (List Sh × Sh)} {k : Nat} {d : Name} {i : Nat} {Γ : List Sh} {b : X} {u : Thm}
    (hu : u ∈ auxEqs sig k d i Γ b) (hall : u ∈ allEqs kf o) {x : RK} (hrk : thmRK u = some x)
    (sg : String → Option (List Sh × Sh)) (kf' : Nat) (R : List (List Ent)) :
    kindB (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K sg kf' R x = true := by
  have hok' := List.all_eq_true.mp hok u (List.mem_append_right _ hall)
  have hgood := auxEqs_good _ _ _ _ _ _ u hu
  rcases aux_form _ _ _ _ _ _ u hu with ⟨s, hs⟩ | ⟨name, Ts, S', rhs', hk0, -, rfl⟩ |
    ⟨name, Γ', l, r, S', rhs', hk0, -, rfl⟩
  · exfalso
    have hn : Gen.auxName? u.n = none := by
      simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact auxName_ite s
    unfold thmRK at hrk; rw [hn] at hrk; cases hrk
  · have hp := pmk_aux name Ts.length
    unfold thmRK at hrk
    rw [show Gen.auxName? (auxThm name Ts S' rhs').n = some name from hk0] at hrk
    simp only at hrk
    rw [show (auxThm name Ts S' rhs').lhs = Engine.apps (.const name []) (bvarsE Ts.length) from rfl, hp] at hrk
    simp only [Option.some.injEq] at hrk
    subst hrk
    exact auxStepB_tab _ (isAux_of_eq hk0) hok' ⟨hgood.1, hgood.2.1, hgood.2.2.1⟩
      (fun s hs => Nat.le_trans (fuelOf_le hall (show trS s ∈ (Ts.map trS).reverse from
        List.mem_reverse.mpr (List.mem_map_of_mem hs))) (Nat.le_trans (fuelOf_le_cs _) hK))
  · have hp : (Gen.lastArg (casesThm name Γ' l r S' rhs').lhs).bind Gen.pmkArgs? = some (trS l, trS r) := by
      show (Gen.lastArg (Engine.apps (.const name []) (bvarsE2 Γ'.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind
        Gen.pmkArgs? = _
      rw [apps_snoc]; rfl
    unfold thmRK at hrk
    rw [show Gen.auxName? (casesThm name Γ' l r S' rhs').n = some name from hk0] at hrk
    simp only at hrk
    rw [hp] at hrk
    simp only [Option.some.injEq] at hrk
    subst hrk
    have hT := casesThm_Ts name Γ' l r S' rhs'
    have e1 : (casesThm name Γ' l r S' rhs').Ts.take ((casesThm name Γ' l r S' rhs').Ts.length - 2) =
        (Γ'.map trS).reverse := by rw [hT]; simp
    have e2 : inhE (trS l) = inhS l := by simp [inhE, shOfE_trS]
    have e3 : inhE (trS r) = inhS r := by simp [inhE, shOfE_trS]
    show csB _ _ _ _ _ _ _ _ _ _ _ _ = true
    rw [e1, e2, e3]
    refine csB_tab _ (isAux_of_eq hk0) hok' ⟨hgood.1, hgood.2.1, hgood.2.2.1⟩ (fun s hs => ?_)
    refine Nat.le_trans (fuelCs_le hall (s := s) ?_) hK
    rw [hT]
    simp only [List.mem_cons] at hs
    rcases hs with rfl | rfl | rfl | hs
    · exact List.mem_cons_self
    · simp
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map_of_mem hs)))

end P

open Bridge.Gen Bridge.Gen.ProgCkFacts in
/-- **`hkS`**: the succ arm's aux records of a loop def pass `kindB` at the full table, at all large `K` -/
theorem lp_hkS {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ∃ K0, ∀ K, K0 ≤ K → ∀ x ∈ lpSAux o kf e ps ls Mo fi z T0 s,
      kindB (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) x = true := by
  obtain ⟨src, h⟩ := hc.emit
  obtain ⟨hnd, hres⟩ := ProgAll.emitXs_names h
  obtain ⟨kf1, -, hf⟩ := RenProg.emitXs_ren_prog h
  obtain ⟨K1, hK1⟩ := ProgAll.progOnly_names (namesOk_ren hnd hres) (RenProg.emitXs_main_ren h)
    (RenProg.emitXs_sig_res_ren h) hc.prog hf
  obtain ⟨-, -, -, h4⟩ := close_of_progOnly (heads_deq hres) hK1
  refine ⟨max K1 (P.fuelCs (allEqs kf (renameProg o))), fun K hK x hx => ?_⟩
  have hok : (Gen.fragThms kf (renameProg o)).all
      (fun t => t.ok (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs K) = true :=
    List.all_eq_true.2 fun t ht => InferN.thmOk_fuel_mono (by omega) (List.all_eq_true.1 h4 t ht)
  obtain ⟨u, hu, hrk⟩ := List.mem_filterMap.mp hx
  have hu' := List.mem_reverse.mp hu
  have hue : u ∈ defEqs (sigOf (renameProg o)) kf e := by
    have hs := hc.sig; have hb := hc.body; have hsh := hc.shape
    obtain ⟨n, ty, val⟩ := e
    simp only at hs hb
    unfold defEqs
    simp only [hs, hb, hsh, and_self, ite_true]
    exact List.mem_append_right _ hu'
  exact P.kind_thmRK (by omega) hok hu' (List.mem_flatMap.mpr ⟨e, hc.mem, hue⟩) hrk _ _ _

end Bridge.Close
