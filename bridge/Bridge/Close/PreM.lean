/- Bridge.Close.PreM (CLOSE-B): the prelude facts of `Gen.Frag` (`fragPreSem`, `eqsOk_frag`) for a prelude that
does NOT define `m`: here `m` is the program's own record, added by the checker-free fold. `preOkM` is `preOkF`
without the def check for `m`; the type equations are proved at tables without `m`. -/
import Bridge.Close.Kinds
import Bridge.Gen.Frag

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.ModelExists2 Bridge.Real.Engine
open Bridge.Gen
open Bridge.Real.NanoDen (nm nm2 IndStored headSem_ind)

universe w

def mOff : Name → Bool := (· == nm "m")
def preDefsM : List (Name × Head) := (NanoDen.defHeads ++ NanoLDen.defHeadsL ++ fragPreDefs).filter (·.1 != nm "m")

def preOkM (ds : Array Declaration) : Bool :=
  preDefsM.all (hasDefn ds) &&
  (NanoRDen.opEqT :: bufEqT :: GenTabs.thmsAll).all (hasThm ds) && natPin ds && IndHeads.blocksOk ds fragBlocks &&
  eqPin ds && eqHeadOk

section
variable {V : Type w} [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Cached.checkDecls .verified pins ds = .ok env) (hnat : natLitSupported env = true)
  (M : Model V env)
include acc hnat

theorem fragPreSemM (hpre : preOkM ds = true) : ∀ p ∈ fragPre, p.1 ≠ nm "m" → HeadSem M p.1 p.2 := by
  simp only [preOkM, Bool.and_eq_true, List.all_eq_true] at hpre
  obtain ⟨⟨⟨⟨⟨hd, -⟩, -⟩, hbl⟩, hep⟩, heh⟩ := hpre
  have hind : IndStored env (IndHeads.blockHeads fragBlocks) :=
    IndHeads.indStored_blocks V acc hbl (by decide +kernel)
  have hindI : ∀ p ∈ IndHeads.blockHeads fragBlocks, HeadSem M p.1 p.2 := fun p hp =>
    headSem_ind M (hind p hp)
      (List.all_eq_true.mp (show (IndHeads.blockHeads fragBlocks).all (fun p => headSc p.2) = true by
        decide +kernel) p hp)
  have hdefs : ∀ p ∈ NanoDen.defHeads ++ NanoLDen.defHeadsL ++ fragPreDefs, p.1 ≠ nm "m" → HeadSem M p.1 p.2 :=
    fun p hp hm => headSem_defn (stores_of_accepted V acc) M
      (of_hasDefn (hd p (List.mem_filter.mpr ⟨hp, by simpa using hm⟩)))
      (List.all_eq_true.mp (show (NanoDen.defHeads ++ NanoLDen.defHeadsL ++ fragPreDefs).all
        (fun p => headSc p.2) = true by decide +kernel) p hp)
  have hEq : HeadSem M (nm "Eq") eqHead :=
    headSem_ind M (eq_stored V acc hep _ List.mem_cons_self) (by decide +kernel)
  have hprod : ∀ p ∈ GenTabs.headsX, (p.1 = nm "Prod" ∨ p.1 = nm2 "Prod" "mk") →
      p ∈ IndHeads.blockHeads fragBlocks := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := headSem_nat M hnat
  intro p hp hm
  simp only [fragPre, NanoLDen.tabL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((rfl | rfl | rfl) | hp) | hp) | hp) | hp
  · exact h1
  · exact h2
  · exact h3
  · exact hdefs p (by simp [hp]) hm
  · exact hdefs p (by simp [hp]) hm
  · exact hindI p (by simp only [fragBlocks, IndHeads.blockHeads, List.flatMap_append, List.mem_append] at hp ⊢; exact .inl hp)
  · by_cases he : p.1 = nm "Eq"
    · have := List.all_eq_true.mp heh p hp
      simp only [he, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
      obtain ⟨n, h⟩ := p; simp only at he this; subst he this; exact hEq
    · by_cases hpr : p.1 = nm "Prod" ∨ p.1 = nm2 "Prod" "mk"
      · exact hindI p (hprod p hp hpr)
      · refine hdefs p (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, ?_⟩)) hm
        simp only [special, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true',
          Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨he, fun h => hpr (.inl h), fun h => hpr (.inr h)⟩

theorem tabOk_preM (hpre : preOkM ds = true) (L : List (Name × Head)) (hL : ∀ p ∈ L, p ∈ fragPre) :
    TabOk M (tabOff (fun n => L.lookup n) mOff) := by
  intro n hd hn
  simp only [tabOff] at hn
  by_cases hm : mOff n = true
  · rw [ite_eq_left hm] at hn; cases hn
  · rw [ite_eq_right hm] at hn
    simp only [mOff] at hm
    exact lookup_sem (P := fun n h => n ≠ nm "m" → HeadSem M n h)
      (fun p hp hm' => fragPreSemM acc hnat M hpre p (hL p hp) hm') hn (by simpa using hm)

theorem eqsOk_preM (hP : CvalParams M) (hpre : preOkM ds = true) : EqsOk M fragEqs := by
  have ht : TabOk M (tabOff (fragTab []) mOff) := tabOk_preM acc hnat M hpre (fragTabL []) (fun p hp => by
    simpa [fragTabL] using hp)
  have ht0 : TabOk M (tabOff NanoLDen.tab mOff) := tabOk_preM acc hnat M hpre NanoLDen.tabL (fun p hp => by
    simp [fragPre, hp])
  have h0 : EqsOk M ([] : List (Expr × Expr)) := fun _ h => by cases h
  simp only [preOkM, Bool.and_eq_true, List.all_eq_true] at hpre
  intro p hp
  simp only [fragEqs, GenTabs.eqsG, NanoLDen.eqs, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨rfl, rfl, fun φ ρ X hX => ?_⟩
    have tyA : HasTy (tabOff NanoLDen.tab mOff) [] [] (.app (.const AddOne.outParamN [AddOne.L2]) (.sort AddOne.L1))
        (.sort AddOne.L2) := infer_sound 40 _ _ (by decide +kernel)
    obtain ⟨Y, -, dY, -, -⟩ := sound hP hnat ht0 h0 (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) tyA
    have hrec3 := of_hasThm (hpre.1.1.1.1.2 NanoRDen.opEqT List.mem_cons_self)
    have := etransfer (stores_of_accepted V acc) hP hnat ht0 h0 (Ts := []) hrec3 (by decide) (by decide)
      (infer_sound 40 _ _ (by decide +kernel)) tyA (infer_sound 40 _ _ (by decide +kernel))
      φ ρ .nil dY hX
    rw [← this]; exact dY
  · refine ⟨by decide +kernel, by decide +kernel, fun φ ρ X hX => ?_⟩
    have tyB : HasTy (tabOff (fragTab []) mOff) [] [] bufC (.sort AddOne.L1) := infer_sound 40 _ _ (by decide +kernel)
    obtain ⟨Y, -, dY, -, -⟩ := sound hP hnat ht h0 (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) tyB
    have hrec := of_hasThm (hpre.1.1.1.1.2 bufEqT (List.mem_cons_of_mem _ List.mem_cons_self))
    have := etransfer (stores_of_accepted V acc) hP hnat ht h0 (Ts := []) hrec (by decide) (by decide +kernel)
      (infer_sound 40 _ _ (by decide +kernel)) tyB (infer_sound 40 _ _ (by decide +kernel))
      φ ρ .nil dY hX
    have e : GenNorm.trS .bf = bufC := by decide +kernel
    show Denotes M.cval env φ ρ (GenNorm.trS .bf) X
    rw [e, ← this]; exact dY
  · refine ⟨by decide +kernel, by decide +kernel, fun φ ρ X hX => ?_⟩
    have tyL : HasTy (tabOff (fragTab []) mOff) [] [] GenBuf.LU64C (.sort AddOne.L1) :=
      infer_sound 40 _ _ (by decide +kernel)
    obtain ⟨Y, -, dY, -, -⟩ := sound hP hnat ht h0 (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) tyL
    have hrec := of_hasThm (hpre.1.1.1.1.2 bufEqT (List.mem_cons_of_mem _ List.mem_cons_self))
    have e : GenNorm.trS .bf = bufC := by decide +kernel
    have hX' : Denotes M.cval env φ ρ bufC X := e ▸ hX
    have := etransfer (stores_of_accepted V acc) hP hnat ht h0 (Ts := []) hrec (by decide) (by decide +kernel)
      (infer_sound 40 _ _ (by decide +kernel)) (infer_sound 40 _ _ (by decide +kernel)) tyL
      φ ρ .nil hX' dY
    show Denotes M.cval env φ ρ GenBuf.LU64C X
    rw [this]; exact dY
  · exact GenIte.levEq_ok M
end

end Bridge.Close
