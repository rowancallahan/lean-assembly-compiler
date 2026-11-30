/- Bridge.Gen.ProgAll: `progOnlyB` (GenOkF's program-only conjuncts) for EVERY program the front end accepts. -/
import Bridge.Gen.XshProg
import Bridge.Gen.KProg
import Bridge.Gen.DefTab

namespace Bridge.Gen.ProgAll
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg

/-- the names `emitXs` accepts: distinct and not reserved (hence dot-free) -/
theorem emitXs_names {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    (o.map (·.1)).Nodup ∧ ∀ e ∈ o, reserved e.1 = false := by
  unfold emitXs at h
  rcases h1 : lexAll (src.length + 1) src with _ | ws <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : tokens ws with _ | toks <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases hpd : pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with _ | ⟨ds, as⟩ <;> rw [hpd] at h <;>
    simp only at h
  · cases h
  by_cases hn : NumSpec.numOkP as = true
  · simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false] at h
    rcases he : emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) with _ | o' <;>
      rw [he] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rename_i hnm
    cases h
    simp only [not_or, Decidable.not_not, Bool.not_eq_true] at hnm
    obtain ⟨hdup, hres⟩ := hnm
    refine ⟨nodup_of_eraseDups _ _ (Nat.le_refl _) hdup, fun e hm => ?_⟩
    simp only [List.any_eq_false] at hres
    simpa using hres e.1 (List.mem_map.mpr ⟨e, hm, rfl⟩)
  · simp only [hn, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h

theorem nodot_of_reserved {s : String} (h : reserved s = false) : '.' ∉ s.toList := by
  intro hd
  simp only [reserved, Bool.or_eq_false_iff, List.any_eq_false] at h
  exact h.1 '.' hd (by decide)

theorem sigOf_reserved {o : List (String × X × X)} (hr : ∀ e ∈ o, reserved e.1 = false) {n : String}
    (hn : reserved n = true) : sigOf o n = none := by
  unfold sigOf
  cases hl : o.lookup n with
  | none => rfl
  | some p =>
    have := hr _ (Bridge.GenCases.lookup_mem hl)
    simp only at this; rw [hn] at this; cases this

theorem sig_res {o : List (String × X × X)} (hr : ∀ e ∈ o, reserved e.1 = false) :
    sigOf o "Prod.casesOn" = none ∧ sigOf o "ite" = none :=
  ⟨sigOf_reserved hr (by decide), sigOf_reserved hr (by decide)⟩

end Bridge.Gen.ProgAll
