/- Bridge.Gen.DefTab: the program-head table gives every def its own head, for every program whose def names are
distinct, dot-free, not reserved (as `emitXs` accepts), and not the test leftovers `f` / `lp`; `m` (the main) may
coincide with the prelude's `m` entry, which has main's head. -/
import Bridge.Gen.AuxTab
import Bridge.Gen.InferN.Main

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2 LU8c)

/-- every one-component prelude name is reserved, or one of the test program's `m`, `f`, `lp` -/
theorem fragPre_names : fragPre.all (fun p => match p.1 with
    | .str .anonymous s => reserved s || s == "m" || s == "f" || s == "lp"
    | _ => true) = true := by decide +kernel

theorem fragPre_m : fragPre.lookup (nm "m") = some ⟨[], [LU8c], LU8c⟩ := by decide +kernel

theorem fragPre_lookup_user {s : String} (hr : reserved s = false) (hm : s ≠ "m") (hf : s ≠ "f") (hl : s ≠ "lp") :
    fragPre.lookup (.str .anonymous s) = none :=
  lookup_none_of fun p hp e => by
    have := List.all_eq_true.1 fragPre_names p hp
    rw [e] at this
    simp [hr, hm, hf, hl] at this

theorem defKeys_sub (o : List (String × X × X)) :
    ((o.filterMap (fun e => (sigTy e.2.1).map fun (ps, res) => (trName e.1, (⟨[], ps.map trS, trS res⟩ : Head)))).map
      Prod.fst).Sublist (o.map fun e => trName e.1) := by
  induction o with
  | nil => simp
  | cons e o ih =>
    simp only [List.filterMap_cons, List.map_cons]
    cases hs : sigTy e.2.1 with
    | none => exact ih.cons _
    | some q => simp only [Option.map_some, List.map_cons]; exact ih.cons₂ _

theorem trNames_nodup {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup) (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) :
    (o.map fun e => trName e.1).Nodup := by
  have : (o.map fun e => trName e.1) = (o.map (·.1)).map (fun s => Name.str .anonymous s) := by
    rw [List.map_map]; exact List.map_congr_left fun e he => trName_nodot (hdot e he)
  rw [this]
  exact List.pairwise_map.2 (hnd.imp fun h e => h (by simpa using e))

/-- **each def's head** -/
theorem defTab_prog {kf : Nat} {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup)
    (hdot : ∀ e ∈ o, '.' ∉ e.1.toList) (hres : ∀ e ∈ o, reserved e.1 = false)
    (hfl : ∀ e ∈ o, e.1 ≠ "f" ∧ e.1 ≠ "lp") (hm : ∀ p, sigOf o "m" = some p → p = ([.ls], .ls)) :
    InferN.DefTab (sigOf o) (progHeadsF kf o) := by
  intro n ps res hs
  unfold sigOf at hs
  cases hl : o.lookup n with
  | none => simp [hl] at hs
  | some q =>
    obtain ⟨ty, v⟩ := q
    simp only [hl, Option.bind_some] at hs
    have hmem : (n, ty, v) ∈ o := Bridge.GenCases.lookup_mem hl
    have hd := trName_nodot (hdot _ hmem)
    simp only at hd
    rw [hd]
    by_cases hnm : n = "m"
    · subst hnm
      have := hm (ps, res) (by unfold sigOf; rw [hl]; exact hs)
      cases this
      unfold fragTab fragTabL
      exact lookup_append_some _ fragPre_m
    · unfold fragTab fragTabL progHeadsF
      rw [GenNorm.lookup_append_none (fragPre_lookup_user (hres _ hmem) hnm (hfl _ hmem).1 (hfl _ hmem).2)]
      refine lookup_append_some _ (GenNorm.lookup_of_nodup ?_ ?_)
      · exact (defKeys_sub o).nodup (trNames_nodup hnd hdot)
      · exact List.mem_filterMap.2 ⟨(n, ty, v), hmem, by simp [hs, hd]⟩

end Bridge.Gen
