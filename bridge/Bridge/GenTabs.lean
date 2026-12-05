/- Bridge.GenTabs: one prelude table `tabG` (NanoLDen.tab ∪ `len'` ∪ GenBits.headsB) and one stored-equation list
`thmsAll`, with the subset lemmas that give each case file's hypotheses from `htabG : tabG ⊆ tab`, `hGall : thmsAll ⊆ thms`. -/
import Bridge.GenIte
import Bridge.GenLenN
import Bridge.GenBits
import Bridge.GenBuf

namespace Bridge.GenTabs
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC)

def lenNHead : Head := ⟨[], [LU8c], natC⟩

/-- the heads beyond `NanoLDen.tab`, as a list (the export check reads it) -/
def headsX : List (Name × Head) := (nm "len'", lenNHead) :: GenBits.headsB ++ GenIte.headsI ++ GenBuf.headsU

def tabG : Tab := fun n => match NanoLDen.tab n with | some h => some h | none => headsX.lookup n

/-- the type equations the general theorem uses: the prelude's, `List UInt64 ↔ Buf`, and the level equation -/
def eqsG : List (Expr × Expr) :=
  NanoLDen.eqs ++ [(GenBuf.LU64C, Bridge.GenNorm.trS .bf), (Bridge.GenNorm.trS .bf, GenBuf.LU64C), GenIte.levEq]

section
variable {eqs : List (Expr × Expr)} (h : ∀ p ∈ eqsG, p ∈ eqs)
include h
theorem heqsE_of : ∀ p ∈ NanoLDen.eqs, p ∈ eqs := fun p hp => h p (List.mem_append_left _ hp)
theorem hbuf_of : (GenBuf.LU64C, Bridge.GenNorm.trS .bf) ∈ eqs := h _ (by simp [eqsG])
theorem hbuf2_of : (Bridge.GenNorm.trS .bf, GenBuf.LU64C) ∈ eqs := h _ (by simp [eqsG])
theorem hlev_of : GenIte.levEq ∈ eqs := h _ (by simp [eqsG])
end

def thmsAll : List Thm := GenIte.thmsI ++ GenLenN.thmsN ++ GenBits.thmsB ++ GenBuf.thmsBuf

theorem tabE_sub : ∀ n hd, NanoLDen.tab n = some hd → tabG n = some hd := fun n hd h => by simp [tabG, h]

theorem tabN_sub : ∀ n hd, GenLenN.tabN n = some hd → tabG n = some hd := by
  intro n hd h
  unfold GenLenN.tabN at h
  split at h
  · subst_vars
    have h0 : NanoLDen.tab (nm "len'") = none := by decide +kernel
    cases h; simp [tabG, h0, headsX, lenNHead]
  · exact tabE_sub n hd h

theorem lookup_app {α β : Type} [BEq α] : ∀ {l1 l2 : List (α × β)} {a : α} {b : β},
    l1.lookup a = some b → (l1 ++ l2).lookup a = some b
  | [], _, _, _, h => by simp at h
  | (a', b') :: l, l2, a, b, h => by
    simp only [List.lookup, List.cons_append] at h ⊢
    split at h
    · exact h
    · exact lookup_app h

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
      exact lookup_app h

theorem lookup_mem' {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he; cases h; simp at he; subst he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

theorem headsI_ok : GenIte.headsI.all (fun p => tabG p.1 == some p.2) = true := by decide +kernel

theorem tabI_sub : ∀ n hd, GenIte.headsI.lookup n = some hd → tabG n = some hd := fun n hd h => by
  have := List.all_eq_true.1 headsI_ok _ (lookup_mem' h)
  simpa using this

theorem headsU_ok : GenBuf.headsU.all (fun p => tabG p.1 == some p.2) = true := by decide +kernel

theorem tabU_sub : ∀ n hd, GenBuf.tabU n = some hd → tabG n = some hd := by
  intro n hd h
  unfold GenBuf.tabU at h
  split at h
  · rename_i h' he; cases h; exact tabE_sub n _ he
  · rcases List.mem_append.1 (lookup_mem' h) with hm | hm
    · simpa using List.all_eq_true.1 headsI_ok _ hm
    · simpa using List.all_eq_true.1 headsU_ok _ hm

section
variable {tab : Tab} {thms : List Thm} (htabG : ∀ n hd, tabG n = some hd → tab n = some hd)
  (hGall : ∀ t ∈ thmsAll, t ∈ thms)
include htabG
theorem htabE_of : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd := fun n hd h => htabG n hd (tabE_sub n hd h)
theorem htabN_of : ∀ n hd, GenLenN.tabN n = some hd → tab n = some hd := fun n hd h => htabG n hd (tabN_sub n hd h)
theorem htabB_of : ∀ n hd, GenBits.tabB n = some hd → tab n = some hd := fun n hd h => htabG n hd (tabB_sub n hd h)
theorem htabU_of : ∀ n hd, GenBuf.tabU n = some hd → tab n = some hd := fun n hd h => htabG n hd (tabU_sub n hd h)
theorem htabI_of : ∀ n hd, GenIte.headsI.lookup n = some hd → tab n = some hd := fun n hd h => htabG n hd (tabI_sub n hd h)
omit htabG
include hGall
theorem hGI_of : ∀ t ∈ GenIte.thmsI, t ∈ thms := fun t ht => hGall t (by simp [thmsAll, ht])
theorem hGN_of : ∀ t ∈ GenLenN.thmsN, t ∈ thms := fun t ht => hGall t (by simp [thmsAll, ht])
theorem hGU_of : ∀ t ∈ GenBuf.thmsU, t ∈ thms := fun t ht => hGall t (by
  simp only [GenBuf.thmsU, List.mem_append] at ht
  rcases ht with ht | ht
  · simp [thmsAll, ht]
  · simp [thmsAll, GenBits.thmsB, ht])
theorem hGB_of : ∀ t ∈ GenBits.thmsB, t ∈ thms := fun t ht => hGall t (by simp [thmsAll, ht])
end

end Bridge.GenTabs
