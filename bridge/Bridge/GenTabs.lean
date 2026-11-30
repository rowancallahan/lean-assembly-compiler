/- Bridge.GenTabs: one prelude table `tabG` (NanoLDen.tab ∪ `len'` ∪ GenBits.headsB) and one stored-equation list
`thmsAll`, with the subset lemmas that give each case file's hypotheses from `htabG : tabG ⊆ tab`, `hGall : thmsAll ⊆ thms`. -/
import Bridge.GenIte
import Bridge.GenLenN
import Bridge.GenBits

namespace Bridge.GenTabs
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC)

def lenNHead : Head := ⟨[], [LU8c], natC⟩

/-- the heads beyond `NanoLDen.tab`, as a list (the export check reads it) -/
def headsX : List (Name × Head) := (nm "len'", lenNHead) :: GenBits.headsB

def tabG : Tab := fun n => match NanoLDen.tab n with | some h => some h | none => headsX.lookup n

def thmsAll : List Thm := GenIte.thmsI ++ GenLenN.thmsN ++ GenBits.thmsB

theorem tabE_sub : ∀ n hd, NanoLDen.tab n = some hd → tabG n = some hd := fun n hd h => by simp [tabG, h]

theorem tabN_sub : ∀ n hd, GenLenN.tabN n = some hd → tabG n = some hd := by
  intro n hd h
  unfold GenLenN.tabN at h
  split at h
  · subst_vars
    have h0 : NanoLDen.tab (nm "len'") = none := by decide +kernel
    cases h; simp [tabG, h0, headsX, lenNHead]
  · exact tabE_sub n hd h

theorem tabB_sub : ∀ n hd, GenBits.tabB n = some hd → tabG n = some hd := by
  intro n hd h
  unfold GenBits.tabB at h
  unfold tabG
  split at h
  · rename_i h' he; simp [he] at h ⊢; exact h
  · rename_i he
    by_cases hne : n = nm "len'"
    · subst hne
      have h0 : GenBits.headsB.lookup (nm "len'") = none := by decide +kernel
      simp [h0] at h
    · have hb : (n == nm "len'") = false := beq_false_of_ne hne
      simp [he, headsX, List.lookup, hb]
      exact h

section
variable {tab : Tab} {thms : List Thm} (htabG : ∀ n hd, tabG n = some hd → tab n = some hd)
  (hGall : ∀ t ∈ thmsAll, t ∈ thms)
include htabG
theorem htabE_of : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd := fun n hd h => htabG n hd (tabE_sub n hd h)
theorem htabN_of : ∀ n hd, GenLenN.tabN n = some hd → tab n = some hd := fun n hd h => htabG n hd (tabN_sub n hd h)
theorem htabB_of : ∀ n hd, GenBits.tabB n = some hd → tab n = some hd := fun n hd h => htabG n hd (tabB_sub n hd h)
omit htabG
include hGall
theorem hGI_of : ∀ t ∈ GenIte.thmsI, t ∈ thms := fun t ht => hGall t (by simp [thmsAll, ht])
theorem hGN_of : ∀ t ∈ GenLenN.thmsN, t ∈ thms := fun t ht => hGall t (by simp [thmsAll, ht])
theorem hGB_of : ∀ t ∈ GenBits.thmsB, t ∈ thms := fun t ht => hGall t (by simp [thmsAll, ht])
end

end Bridge.GenTabs
