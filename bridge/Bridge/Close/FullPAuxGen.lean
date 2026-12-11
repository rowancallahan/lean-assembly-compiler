/- Bridge.Close.FullPAuxGen (FullOk, the `.aux` half): every `.aux` record of `genClose kf o` passes `auxStepB` at
the full program table, at every large fuel at which the program's equations pass `Thm.ok` there. -/
import Bridge.Close.FullPAuxTab
import Bridge.Close.Heads

namespace Bridge.Close.P
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem genClose_sub {kf : Nat} {o : List (String × X × X)} {x : RK} (h : x ∈ genClose kf o) :
    x ∈ o.flatMap (defRecs (sigOf o) kf) := by
  rcases dfold_elems _ [] x h with h | h
  · cases h
  · exact h

theorem itRK_it {u : Thm} {x : RK} (h : itRK u = some x) : ∃ s, x = .it s := by
  unfold itRK at h
  split at h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  · cases h

/-- a top-level record of a def that is not an `.it` / `.pd` / `.lp` record is the `thmRK` record of one of the
def's aux equations -/
theorem thm_of_defRecs {sig : String → Option (List Sh × Sh)} {kf : Nat} {e : String × X × X} {x : RK}
    (h : x ∈ defRecs sig kf e) (hit : ∀ s, x ≠ .it s) (hpd : ∀ ps res b n en hint, x ≠ .pd ps res b n en hint)
    (hlp : ∀ nS rest res z s iz isu sAux hint, x ≠ .lp nS rest res z s iz isu sAux hint) :
    ∃ d i Γ b u, u ∈ auxEqs sig kf d i Γ b ∧ u ∈ defEqs sig kf e ∧ thmRK u = some x := by
  obtain ⟨n, ty, val⟩ := e
  unfold defRecs at h
  unfold defEqs
  simp only at h ⊢
  split at h
  · rename_i ps res hs
    simp only [hs]
    split at h
    · rename_i b hb
      simp only [hb]
      split at h
      · rename_i ls Mo fi z T0 s
        split at h
        · rename_i hc
          simp only [hc, and_self, ite_true]
          simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_cons, List.not_mem_nil,
            or_false] at h
          rcases h with (⟨u, -, hu⟩ | ⟨u, hu, hx⟩) | rfl
          · obtain ⟨s', rfl⟩ := itRK_it hu; exact absurd rfl (hit s')
          · exact ⟨_, _, _, _, u, hu, by
              simp only [List.mem_append, List.mem_cons]; exact .inl (.inr hu), hx⟩
          · exact absurd rfl (hlp _ _ _ _ _ _ _ _ _)
        · cases h
      · rename_i hnl
        simp only [List.mem_append, List.mem_filterMap, List.mem_reverse, List.mem_cons, List.not_mem_nil,
          or_false] at h
        rcases h with (⟨u, -, hu⟩ | ⟨u, hu, hx⟩) | rfl
        · obtain ⟨s', rfl⟩ := itRK_it hu; exact absurd rfl (hit s')
        · refine ⟨_, _, _, _, u, hu, ?_, hx⟩
          split
          · rename_i ls Mo fi z T0 s
            exact absurd rfl (hnl ls Mo fi z T0 s)
          · exact List.mem_cons_of_mem _ hu
        · exact absurd rfl (hpd _ _ _ _ _ _)
    · cases h
  · cases h

/-- the fuel that types a telescope entry's shape -/
def needT (T : Expr) : Nat := match shOfE T with | some s => 3 * pc s + 4 | none => 0

/-- a fuel that types every telescope of `L` -/
def fuelOf (L : List Thm) : Nat := (L.flatMap (·.Ts)).foldl (fun m T => max m (needT T)) 0

theorem le_foldl_max {α : Type} (f : α → Nat) : ∀ (l : List α) (m : Nat), m ≤ l.foldl (fun m x => max m (f x)) m ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun m x => max m (f x)) m
  | [], m => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | a :: l, m => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max m (f a))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx

theorem fuelOf_le {L : List Thm} {t : Thm} (ht : t ∈ L) {s : Sh} (hs : trS s ∈ t.Ts) : 3 * pc s + 4 ≤ fuelOf L := by
  have h := (le_foldl_max needT (L.flatMap (·.Ts)) 0).2 (trS s) (List.mem_flatMap.mpr ⟨t, ht, hs⟩)
  have e : needT (trS s) = 3 * pc s + 4 := by simp [needT, shOfE_trS]
  rw [e] at h; exact h

theorem isAux_of_eq {name : Name} (h : Gen.auxName? (name.str "eq") = some name) : isAuxName name = true := by
  have h' : auxNameOf? (name.str "eq") = some name := h
  unfold auxNameOf? at h'
  split at h'
  · rename_i n hn
    split at h'
    · rename_i hi; cases h'; exact hi
    · cases h'
  · cases h'

/-- **every `.aux` record of `genClose kf o` passes `auxStepB` at the full program table**, at every fuel `K` that
types the telescopes and at which the program's equations pass `Thm.ok` there -/
theorem aux_full {kf K : Nat} {o : List (String × X × X)} (hK : fuelOf (allEqs kf o) ≤ K)
    (hok : (Gen.fragThms kf o).all (fun t => t.ok (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K) = true)
    {t : Thm} {k : Name} {hint : ReducibilityHint} (hx : RK.aux t k hint ∈ genClose kf o) :
    auxStepB (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K t k = true := by
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp (genClose_sub hx)
  obtain ⟨d, i, Γ, b, u, hu, hue, hrk⟩ := thm_of_defRecs hxe nofun nofun nofun
  have hall : u ∈ allEqs kf o := List.mem_flatMap.mpr ⟨e, he, hue⟩
  have hok' := List.all_eq_true.mp hok u (List.mem_append_right _ hall)
  have hgood := auxEqs_good _ _ _ _ _ _ u hu
  rcases aux_form _ _ _ _ _ _ u hu with ⟨s, hs⟩ | ⟨name, Ts, S, rhs, hk0, -, rfl⟩ |
    ⟨name, Γ', l, r, S, rhs, hk0, -, rfl⟩
  · exfalso
    have hn : Gen.auxName? u.n = none := by
      simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact auxName_ite s
    unfold thmRK at hrk; rw [hn] at hrk; cases hrk
  · have hp := pmk_aux name Ts.length
    unfold thmRK at hrk
    rw [show Gen.auxName? (auxThm name Ts S rhs).n = some name from hk0] at hrk
    simp only at hrk
    rw [show (auxThm name Ts S rhs).lhs = Engine.apps (.const name []) (bvarsE Ts.length) from rfl, hp] at hrk
    simp only [Option.some.injEq, RK.aux.injEq] at hrk
    obtain ⟨rfl, rfl, -⟩ := hrk
    exact auxStepB_tab _ (isAux_of_eq hk0) hok' ⟨hgood.1, hgood.2.1, hgood.2.2.1⟩
      (fun s hs => Nat.le_trans (fuelOf_le hall (show trS s ∈ (Ts.map trS).reverse from
        List.mem_reverse.mpr (List.mem_map_of_mem hs))) hK)
  · exfalso
    have hp : (Gen.lastArg (casesThm name Γ' l r S rhs).lhs).bind Gen.pmkArgs? = some (trS l, trS r) := by
      show (Gen.lastArg (Engine.apps (.const name []) (bvarsE2 Γ'.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind
        Gen.pmkArgs? = _
      rw [apps_snoc]; rfl
    unfold thmRK at hrk
    rw [show Gen.auxName? (casesThm name Γ' l r S rhs).n = some name from hk0] at hrk
    simp only at hrk
    rw [hp] at hrk
    simp only [Option.some.injEq] at hrk
    cases hrk

end Bridge.Close.P
