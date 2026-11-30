/- Bridge.Close.FullAux (EXPR-1, FullOk assembly): the `Thm.ok`-derived conjuncts of the aux / pair kinds at the
full table `closeTab`, from `progOnlyB` (Gen/MidTab `progOnly_mid` with `D = deqHeads`). -/
import Bridge.Close.Gen
import Bridge.Gen.MidTab
import Bridge.Gen.NamesOk

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec Bridge.GenNorm

theorem closeTab_mid (ph : List (Name × Head)) : closeTab ph = Gen.midTab deqHeads ph := rfl

theorem deqHeads_aux : ∀ p ∈ deqHeads, isAuxName p.1 = false := by decide

/-- every program equation is `ok` at the full table -/
theorem thmOk_close {K kf : Nat} {o : List (String × X × X)} (h : Gen.progOnlyB K kf o = true)
    (hD : ∀ e ∈ o, deqHeads.lookup (trName e.1) = none) {t : Thm} (ht : t ∈ allEqs kf o) :
    t.ok (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K = true := by
  have := (Gen.progOnly_mid (D := deqHeads) h hD deqHeads_aux).2
  rw [closeTab_mid]
  exact List.all_eq_true.1 this t (List.mem_append_right _ ht)

/-- the three `auxStepB` / `csB` conjuncts `Thm.ok` carries -/
theorem thmOk_parts {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat} {t : Thm} (h : t.ok tab eqs K = true) :
    t.Ts.all (sc 0) = true ∧ tyOk tab eqs t.Ts.reverse K t.S (.sort t.u) = true ∧
      tyOk tab eqs t.Ts.reverse K t.rhs t.S = true := by
  simp only [Thm.ok, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.2, h.2⟩

end Bridge.Close

namespace Bridge.Close
open ConLeche Bridge Bridge.Real ExprSpec Bridge.GenNorm

theorem renN_renS {o : List (String × X × X)} {n : String} (hn : n ∈ o.map (·.1)) :
    renN (renDom o) n = Gen.renS n := by
  unfold renN Gen.renS renDom
  by_cases hm : n = "m"
  · subst hm; simp
  · have : ((o.map (·.1)).filter (· != "m")).contains n = true := by
      simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hn, hm⟩
    rw [if_pos this, if_neg hm]

theorem renameProg_names (o : List (String × X × X)) :
    (renameProg o).map (·.1) = (o.map (·.1)).map Gen.renS := by
  unfold renameProg
  simp only [List.map_map]
  exact List.map_congr_left fun e he => renN_renS (List.mem_map_of_mem he)

/-- `NamesOk` of the renamed program (one-component, distinct original names) -/
theorem namesOk_renameProg {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup)
    (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) : Gen.NamesOk (renameProg o) := by
  unfold Gen.NamesOk
  rw [renameProg_names]
  exact Gen.namesOk_ren hnd fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha; exact hdot e he

/-- no renamed def name is a `deqHeads` name -/
theorem deqHeads_ren {o : List (String × X × X)} (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ e ∈ renameProg o, deqHeads.lookup (trName e.1) = none := by
  intro e he
  have hn : e.1 ∈ (renameProg o).map (·.1) := List.mem_map_of_mem he
  rw [renameProg_names] at hn
  obtain ⟨a, ha, hea⟩ := List.mem_map.1 hn
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ha
  rw [← hea, Gen.trName_renS (hdot e0 he0)]
  split
  · rename_i h; rw [h]; decide
  · rfl

end Bridge.Close

namespace Bridge.Close
open ConLeche Bridge Bridge.Real ExprSpec Bridge.GenNorm

theorem closeName_root {n : Name} {r : String} (h : nameRoot n = some r)
    (hr : r = "nanoProg" ∨ r = "m") : closeName n = true := by
  unfold closeName; rw [h]; rcases hr with rfl | rfl <;> simp

theorem nameRoot_str {d : Name} (s : String) (hd : d ≠ .anonymous) : nameRoot (d.str s) = nameRoot d := by
  cases d with
  | anonymous => exact absurd rfl hd
  | str p q => rfl
  | num p q => rfl

/-- the renamed defs' names have root `nanoProg` or `m` -/
theorem root_ren {a : String} (h : '.' ∉ a.toList) :
    ∃ r, nameRoot (trName (Gen.renS a)) = some r ∧ (r = "nanoProg" ∨ r = "m") := by
  rw [Gen.trName_renS h]
  split
  · rename_i hm; exact ⟨a, rfl, Or.inr hm⟩
  · exact ⟨"nanoProg", rfl, Or.inl rfl⟩

/-- an aux name at a renamed def is a record name -/
theorem closeName_isAt {a : String} (h : '.' ∉ a.toList) {j : Nat} {m : Name}
    (hm : IsAt (trName (Gen.renS a)) j m) : closeName m = true := by
  obtain ⟨r, hr, hr'⟩ := root_ren h
  have hd : trName (Gen.renS a) ≠ .anonymous := by
    rw [Gen.trName_renS h]; split <;> exact Name.noConfusion
  refine closeName_root (r := r) ?_ hr'
  unfold IsAt kname kbname at hm
  rcases hm with rfl | rfl | rfl <;>
    rw [nameRoot_str _ (Name.noConfusion), nameRoot_str _ hd, hr]

end Bridge.Close
