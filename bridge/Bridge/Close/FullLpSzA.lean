/- Bridge.Close.FullLpSzA: `lpCtx_hz`: the zero arm's read-set `RDn` avoids the loop group's names (`lpParts_ctx`'s `hz`). -/
import Bridge.Close.FullLpCtx
import Bridge.Close.Prefix
import Bridge.Close.FullLpK2
import Bridge.Close.LoopAvoid
import Bridge.Close.LoopSuf

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem lpCtx_hz {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ∀ n, RDn (trName e.1) (loopZPos ls Mo fi) z n →
      (gNames (RK.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
        (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG).contains n = false := by
  intro n hn
  cases hcn : (gNames (RK.lp e.1 (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
        (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG).contains n with
  | false => rfl
  | true =>
  exfalso
  have hc0 := hc
  obtain ⟨⟨src, h⟩, -, he, hs, hb, -⟩ := hc0
  obtain ⟨hzA, hzL⟩ := hz_emitXs h (Bridge.Gen.Calls.emitXs_FL h) (Bridge.Gen.Calls.emitXs_hdef h) e he ps res ls Mo fi z T0 s hs hb
  obtain ⟨-, hres⟩ := Gen.ProgAll.emitXs_names h
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
  have hD := hD_ren hdot e he
  have hm' := List.contains_iff_mem.mp hcn
  have hgn : n = (trName e.1) ∨ (∃ y ∈ lpSAux o kf e ps ls Mo fi z T0 s, n ∈ gNames y.toG) ∨
      n = (trName e.1).str "zero" ∨ n = (trName e.1).str "succ" := by
    simp only [RK.toG, gNames, List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, Ent.name] at hm'
    rcases hm' with h0 | h0 | h0 | h0
    · exact .inl h0
    · rw [flat_names] at h0; exact .inr (.inl (List.mem_flatMap.mp h0))
    · exact .inr (.inr (.inl h0))
    · exact .inr (.inr (.inr h0))
  have hmc : closeName n = true := by
    rcases hgn with h0 | ⟨y, hy, hny⟩ | h0 | h0
    · rw [h0]; exact closeName_of hD
    · exact lpCtx_cl hc n (mem_recNames_map.mpr ⟨y, hy, hny⟩)
    · rw [h0]; exact closeName_of (progRoot_str hD _)
    · rw [h0]; exact closeName_of (progRoot_str hD _)
  rcases hn with hu | hf | ⟨j, hj1, hj2, hj⟩
  · obtain ⟨c, hcy, rfl⟩ := List.mem_map.mp hu
    have a1 := avoidX_xcs hzA c hcy
    have a2 := avoidX_xcs hzL c hcy
    simp only [lpL, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at a2
    rcases hgn with h0 | ⟨y, hy, hny⟩ | h0 | h0
    · exact a2.1.1 h0
    · obtain ⟨t, ht, k, hk, hk'⟩ := lp_thm_names _ _ (List.mem_flatMap.mpr ⟨y, by simpa [lpSAux] using hy, hny⟩)
      have : auxLike (trName c) = true := by
        rcases hk' with h0 | h0
        · rw [h0]; simp [auxLike, (auxNameOf_eq hk).2]
        · rw [h0]; simp [auxLike, auxNameOf?, (auxNameOf_eq hk).2]
      rw [a1] at this; cases this
    · exact a2.1.2 h0
    · exact a2.2 h0
  · have := List.all_eq_true.mp fixedN_not_close n hf
    rw [hmc] at this; cases this
  · have hjz : loopZPos ls Mo fi ≤ j ∧ j < loopZPos ls Mo fi + size z := ⟨hj1, hj2⟩
    have hj' : IsAt (trName e.1) j n := hj
    obtain ⟨X, rfl, hX⟩ := isAt_form hj'
    rcases hgn with h0 | ⟨y, hy, hny⟩ | h0 | h0
    · exact strNe2 _ _ _ h0
    · obtain ⟨t', ht', k, hk, hk'⟩ := lp_thm_names _ _ (List.mem_flatMap.mpr ⟨y, by simpa [lpSAux] using hy, hny⟩)
      obtain ⟨j', hj1', hj2', hj''⟩ := (auxNames_spec (sigOf (renameProg o)) kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).2 k
        (List.mem_filterMap.mpr ⟨t', ht', hk⟩)
      rcases hk' with h0 | h0
      · have := isAt_inj (h0 ▸ hj') hj''
        simp only [loopZPos, loopSPos, size] at hjz hj1'
        omega
      · injection h0 with _ h0'; exact toString_ne_eq j h0'
    · injection h0 with h0'; exact str_ne_self _ _ h0'
    · injection h0 with h0'; exact str_ne_self _ _ h0'

end Bridge.Close
