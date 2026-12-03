/- Bridge.Gen.NamesOk: the def-name facts the program-only proofs use, as one predicate on the name list.
`emitXs` names satisfy it (one-component, not reserved), and so do CLOSE-B's renamed names (`nanoProg.n`). -/
import Bridge.Gen.DefTab

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real ExprSpec Bridge.GenNorm
open Bridge.Real.NanoDen (nm)

/-- distinct, `trName`-injective, no aux-shaped name, and only `m` may be a prelude name -/
def NamesOkL (ns : List String) : Prop :=
  ns.Nodup ∧ (∀ a ∈ ns, ∀ b ∈ ns, trName a = trName b → a = b) ∧
  (∀ a ∈ ns, isAuxName (trName a) = false) ∧ (∀ a ∈ ns, a ≠ "m" → fragPre.lookup (trName a) = none)

def NamesOk (o : List (String × X × X)) : Prop := NamesOkL (o.map (·.1))

theorem NamesOk.parts {o : List (String × X × X)} (h : NamesOk o) :
    (o.map (·.1)).Nodup ∧ (∀ a ∈ o, ∀ b ∈ o, trName a.1 = trName b.1 → a.1 = b.1) ∧
    (∀ e ∈ o, isAuxName (trName e.1) = false) ∧ (∀ e ∈ o, e.1 ≠ "m" → fragPre.lookup (trName e.1) = none) :=
  ⟨h.1, fun a ha b hb => h.2.1 a.1 (List.mem_map_of_mem ha) b.1 (List.mem_map_of_mem hb),
   fun e he => h.2.2.1 e.1 (List.mem_map_of_mem he), fun e he => h.2.2.2 e.1 (List.mem_map_of_mem he)⟩

/-- one-component, non-reserved names (what `emitXs` accepts) -/
theorem namesOkL_plain {ns : List String} (hnd : ns.Nodup) (hres : ∀ a ∈ ns, reserved a = false)
    (hdot : ∀ a ∈ ns, '.' ∉ a.toList) : NamesOkL ns := by
  refine ⟨hnd, fun a ha b hb e => ?_, fun a ha => ?_, fun a ha hm => ?_⟩
  · rw [trName_nodot (hdot a ha), trName_nodot (hdot b hb)] at e; simpa using e
  · rw [trName_nodot (hdot a ha)]; exact isAux_one a
  · rw [trName_nodot (hdot a ha)]; exact fragPre_lookup_user (hres a ha) hm

theorem splitDots_app : ∀ (acc cs ds : List Char), '.' ∉ cs →
    splitDots acc (cs ++ '.' :: ds) = String.ofList (acc.reverse ++ cs) :: splitDots [] ds
  | acc, [], ds, _ => by simp [splitDots]
  | acc, c :: cs, ds, h => by
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self ..)
    have hcs : '.' ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    rw [List.cons_append, show splitDots acc (c :: (cs ++ '.' :: ds)) = splitDots (c :: acc) (cs ++ '.' :: ds) from
      splitDots.eq_3 acc c _ (fun e => hc e)]
    rw [splitDots_app (c :: acc) cs ds hcs]; simp

theorem trName_ren {s : String} (h : '.' ∉ s.toList) :
    trName ("nanoProg." ++ s) = .str (.str .anonymous "nanoProg") s := by
  unfold trName
  rw [String.toList_append, show "nanoProg.".toList = "nanoProg".toList ++ ['.'] from rfl, List.append_assoc,
    List.singleton_append, splitDots_app [] _ _ (by decide), splitDots_nodot [] _ h]
  simp [trComp, rootStr]

theorem fragPre_noProg : fragPre.all (fun p => match p.1 with
    | .str (.str .anonymous "nanoProg") _ => false
    | _ => true) = true := by decide +kernel

theorem fragPre_lookup_ren (s : String) : fragPre.lookup (.str (.str .anonymous "nanoProg") s) = none :=
  lookup_none_of fun p hp e => by
    have := List.all_eq_true.1 fragPre_noProg p hp
    rw [e] at this; cases this

/-- CLOSE-B's renaming of a def name (`m` stays) -/
def renS (n : String) : String := if n = "m" then n else "nanoProg." ++ n

theorem renS_inj {a b : String} (h : renS a = renS b) : a = b := by
  unfold renS at h
  have e2 : "nanoProg.".length = 9 := rfl
  by_cases ha : a = "m" <;> by_cases hb : b = "m" <;> simp only [ha, hb, ite_true, ite_false] at h
  · rw [ha, hb]
  · exact absurd (congrArg String.length h) (by simp only [String.length_append, e2]; have : "m".length = 1 := rfl; omega)
  · exact absurd (congrArg String.length h) (by simp only [String.length_append, e2]; have : "m".length = 1 := rfl; omega)
  · exact (String.append_right_inj "nanoProg.").mp h

theorem trName_renS {a : String} (h : '.' ∉ a.toList) :
    trName (renS a) = if a = "m" then .str .anonymous a else .str (.str .anonymous "nanoProg") a := by
  unfold renS; split
  · exact trName_nodot h
  · exact trName_ren h

/-- **the renamed names** of a plain, non-reserved name list -/
theorem namesOk_ren {ns : List String} (hnd : ns.Nodup)
    (hdot : ∀ a ∈ ns, '.' ∉ a.toList) : NamesOkL (ns.map renS) := by
  have hT : ∀ a ∈ ns, trName (renS a) = if a = "m" then .str .anonymous a
      else .str (.str .anonymous "nanoProg") a := fun a ha => by
    unfold renS; split
    · exact trName_nodot (hdot a ha)
    · exact trName_ren (hdot a ha)
  refine ⟨List.pairwise_map.2 (hnd.imp fun h e => h (renS_inj e)), ?_, ?_, ?_⟩
  · intro a' ha' b' hb' e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rw [hT a ha, hT b hb] at e
    congr 1
    by_cases h1 : a = "m" <;> by_cases h2 : b = "m" <;> simp only [h1, h2, ite_true, ite_false] at e <;>
      first | (rw [h1, h2]) | (cases e; rfl) | (simp at e) | skip
    all_goals (injection e with e1 e2; first | exact e2 | (subst e2; rfl) | skip)
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    rw [hT a ha]; split
    · exact isAux_one a
    · simp [isAuxName]
  · intro a' ha' hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    have ham : a ≠ "m" := fun e => hm (by rw [e]; rfl)
    rw [hT a ha, ite_eq_right_iff.2 (fun h => absurd h ham)]; exact fragPre_lookup_ren a

theorem trNames_nodup' {o : List (String × X × X)} (h : NamesOk o) : (o.map fun e => trName e.1).Nodup :=
  List.pairwise_map.2 ((List.pairwise_map.1 h.1).imp_of_mem fun ha hb hne e => hne (h.parts.2.1 _ ha _ hb e))

/-- **each def's head**, from `NamesOk` (`defTab_prog` without the one-component assumption) -/
theorem defTab_names {kf : Nat} {o : List (String × X × X)} (hN : NamesOk o)
    (hm : ∀ p, sigOf o "m" = some p → p = ([.ls], .ls)) :
    InferN.DefTab (sigOf o) (progHeadsF kf o) := by
  intro n ps res hs
  unfold sigOf at hs
  cases hl : o.lookup n with
  | none => simp [hl] at hs
  | some q =>
    obtain ⟨ty, v⟩ := q
    simp only [hl, Option.bind_some] at hs
    have hmem : (n, ty, v) ∈ o := Bridge.GenCases.lookup_mem hl
    by_cases hnm : n = "m"
    · subst hnm
      have := hm (ps, res) (by unfold sigOf; rw [hl]; exact hs)
      cases this
      rw [show trName "m" = nm "m" from rfl]
      unfold fragTab fragTabL
      exact lookup_append_some _ fragPre_m
    · unfold fragTab fragTabL progHeadsF
      rw [GenNorm.lookup_append_none (hN.parts.2.2.2 _ hmem hnm)]
      refine lookup_append_some _ (GenNorm.lookup_of_nodup ?_ ?_)
      · exact (defKeys_sub o).nodup (trNames_nodup' hN)
      · exact List.mem_filterMap.2 ⟨(n, ty, v), hmem, by simp [hs]⟩

end Bridge.Gen
