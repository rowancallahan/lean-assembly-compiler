/- Bridge.Close.FullAux (EXPR-1, FullOk assembly): the `Thm.ok`-derived conjuncts of the aux / pair kinds at the
full table `closeTab`, from `progOnlyB` (Gen/MidTab `progOnly_mid` with `D = deqHeads`). -/
import Bridge.Close.Gen
import Bridge.Gen.MidTab
import Bridge.Gen.NamesOk
import Bridge.Common.Ren

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec Bridge.GenNorm

theorem closeTab_mid (ph : List (Name × Head)) : closeTab ph = Gen.midTab deqHeads ph := rfl

theorem deqHeads_aux : ∀ p ∈ deqHeads, isAuxName p.1 = false := by decide

end Bridge.Close

namespace Bridge.Close
open ConLeche Bridge Bridge.Real ExprSpec Bridge.GenNorm

/-- `NamesOk` of the renamed program (one-component, distinct original names) -/
theorem namesOk_renameProg {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup)
    (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) : Gen.NamesOk (renameProg o) := by
  unfold Gen.NamesOk
  rw [Gen.renameProg_names]
  exact Gen.namesOk_ren hnd fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha; exact hdot e he

/-- no renamed def name is a `deqHeads` name -/
theorem deqHeads_ren {o : List (String × X × X)} (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    ∀ e ∈ renameProg o, deqHeads.lookup (trName e.1) = none := by
  intro e he
  have hn : e.1 ∈ (renameProg o).map (·.1) := List.mem_map_of_mem he
  rw [Gen.renameProg_names] at hn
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

/-- the renamed defs' names have root `nanoProg` or `m` -/
theorem root_ren {a : String} (h : '.' ∉ a.toList) :
    ∃ r, nameRoot (trName (Gen.renS a)) = some r ∧ (r = "nanoProg" ∨ r = "m") := by
  rw [Gen.trName_renS h]
  split
  · rename_i hm; exact ⟨a, rfl, Or.inr hm⟩
  · exact ⟨"nanoProg", rfl, Or.inl rfl⟩

end Bridge.Close
